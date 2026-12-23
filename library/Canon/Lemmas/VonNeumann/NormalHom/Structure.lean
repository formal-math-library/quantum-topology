import Canon.Lemmas.VonNeumann.Comparison
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.UltrastrongDensity
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The structure of normal representations

A normal representation of a von Neumann algebra `M` on `H` is unitarily equivalent to a reduction
of an amplification of the defining representation.

A normal representation is completely additive, so the ranges of the intertwiners from `H` are
total; the gap projections of `T* T` turn intertwiners into partial isometries, and a maximal
orthogonal family of their final projections gives the embedding into `ℓ²(κ, H)`.

## Main results

* `VonNeumannAlgebra.IsNormalMap.isCompletelyAdditive`: normality gives complete additivity.
* `VonNeumannAlgebra.IsNormalMap.exists_intertwiner_inner_ne_zero`: intertwiners are total.
* `VonNeumannAlgebra.IsNormalMap.exists_isometry_amplification`: the structure theorem.
* `VonNeumannAlgebra.IsNormalMap.exists_vecSum_eq_inner`: vector functionals of a normal
  representation are functionals of square-summable families.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H}

/-- A normal representation is completely additive. -/
theorem IsNormalMap.isCompletelyAdditive (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) : IsCompletelyAdditive f := by
  classical
  intro P e hP horth he η ε hε
  have hP' : ∀ p ∈ Subtype.val '' P, IsStarProjection (p : H →L[ℂ] H) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hP p hp).map M.toStarSubalgebra.subtype
  have horth' : ∀ p ∈ Subtype.val '' P, ∀ q ∈ Subtype.val '' P, p ≠ q →
      (p : H →L[ℂ] H) * q = 0 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact congrArg Subtype.val (horth p hp q hq fun h => hne (by rw [h]))
  -- the finite partial sums, as a directed family
  let l : Filter (Finset P) := atTop
  let Q : Finset P → M.toStarSubalgebra := fun F => ∑ p ∈ F, (p : M.toStarSubalgebra)
  have hQe : ∀ F : Finset P, IsStarProjection (e - Q F) ∧
      ‖(Q F : H →L[ℂ] H)‖ ≤ 1 := by
    intro F
    have hsub : ↑(F.image fun p : P => ((p : M.toStarSubalgebra) : H →L[ℂ] H)) ⊆
        Subtype.val '' P := by
      rintro _ hp
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨p, p.2, rfl⟩
    have hco : (Q F : H →L[ℂ] H) =
        ∑ g ∈ F.image (fun p : P => ((p : M.toStarSubalgebra) : H →L[ℂ] H)), g := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_image]
      exact fun a _ b _ h => Subtype.ext (Subtype.ext h)
    refine ⟨?_, hco ▸ IsStarProjection.norm_le _ (isStarProjection_sum
      (fun p hp => hP' p (hsub hp)) fun p hp q hq => horth' p (hsub hp) q (hsub hq)).1⟩
    have h := he.isStarProjection_sub_sum hP' horth' hsub
    rw [← hco] at h
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  have hlim : Tendsto (fun F => toWOT (Q F)) l (𝓝 (toWOT e)) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    refine Tendsto.inner tendsto_const_nhds ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨G, hG, hG'⟩ := exists_finset_norm_apply_sub_sum_lt he hP' horth' v hδ
    obtain ⟨G₀, hG₀, rfl⟩ := Finset.subset_set_image_iff.1 hG
    refine ⟨G₀.subtype (· ∈ P), fun F hF => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have h := hG' (F.image fun p : P => ((p : M.toStarSubalgebra) : H →L[ℂ] H)) (by
      rintro _ hp
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨p, p.2, rfl⟩) (by
      intro g hg
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hg
      exact Finset.mem_image.2 ⟨⟨p, hG₀ hp⟩, hF (Finset.mem_subtype.2 hp), rfl⟩)
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (Subtype.ext h)),
      ← AddSubmonoidClass.coe_finsetSum] at h
    exact h
  have h := IsNormalMap.tendsto f hf (r := 1) (.of_forall fun F => (hQe F).2) hlim η η
  have h0 : Tendsto (fun F => (⟪η, f e η⟫_ℂ - ⟪η, f (Q F) η⟫_ℂ).re) l (𝓝 0) := by
    have h2 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := ⟪η, f e η⟫_ℂ)).sub h)
    simpa [Function.comp_def] using h2
  obtain ⟨F, hF⟩ := ((tendsto_order.1 h0).2 (ε ^ 2) (by positivity)).exists
  refine ⟨F.map (Function.Embedding.subtype _), fun p hp => ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp
    exact q.2
  · have hsq : (⟪η, f e η⟫_ℂ - ⟪η, f (Q F) η⟫_ℂ).re = ‖f (e - Q F) η‖ ^ 2 := by
      rw [← inner_sub_right, ← sub_apply, ← map_sub]
      have hE := ((hQe F).1.map f)
      conv_lhs => rw [← hE.isIdempotentElem.eq, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hE.isSelfAdjoint.star_eq, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hsq, pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero, map_sub, map_sum, sub_apply,
      sum_apply] at hF
    rwa [Finset.sum_map]

/-- **Intertwiners from the defining space are total** in a normal representation. -/
theorem IsNormalMap.exists_intertwiner_inner_ne_zero (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) {η : K} (hη : η ≠ 0) :
    ∃ (T : H →L[ℂ] K) (v : H),
      (∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = f x ∘L T) ∧ ⟪η, T v⟫_ℂ ≠ 0 := by
  obtain ⟨P, hP, horth, hsup, hdom⟩ := exists_family_norm_apply_le f η
  obtain ⟨F, hFP, hF⟩ := IsNormalMap.isCompletelyAdditive f hf P 1 hP horth hsup η ‖η‖
    (norm_pos_iff.2 hη)
  obtain ⟨g, hg, hgη⟩ : ∃ g ∈ F, f g η ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc, map_one, one_apply_eq_self, sub_zero] at hF
    exact hF.false
  obtain ⟨v, hv⟩ := hdom g (hFP hg)
  obtain ⟨T, hTv, hT⟩ := exists_intertwiner_of_norm_apply_le f (v := v) (w := f g η)
    fun y => by rw [← mul_apply_eq_comp, ← map_mul]; exact hv y
  refine ⟨T, v, hT, ?_⟩
  have hE := (hP g (hFP hg)).map f
  rw [hTv, ← hE.isIdempotentElem.eq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hE.isSelfAdjoint.star_eq]
  exact inner_self_ne_zero.2 hgη

/-- The adjoint of an intertwiner intertwines in the other direction. -/
private theorem comp_adjoint_eq (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) {T : H →L[ℂ] K}
    (hT : ∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = f x ∘L T) (x : M.toStarSubalgebra) :
    (x : H →L[ℂ] H) ∘L T.adjoint = T.adjoint ∘L f x := by
  have h := congrArg (fun A : H →L[ℂ] K => A.adjoint) (hT (star x))
  rw [map_star f x, StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint] at h
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using h

/-- An intertwiner that is not killed by a projection of the commutant gives a partial isometry
intertwiner with final projection under it. -/
private theorem exists_partialIsometry_intertwiner (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    {r : K →L[ℂ] K} (hr : IsStarProjection r) (hrc : ∀ x, Commute (f x) r) {T : H →L[ℂ] K}
    (hT : ∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = f x ∘L T) (hrT : r ∘L T ≠ 0) :
    ∃ V : H →L[ℂ] K, (∀ x : M.toStarSubalgebra, V ∘L (x : H →L[ℂ] H) = f x ∘L V) ∧
      IsStarProjection (V ∘L V.adjoint) ∧ V ∘L V.adjoint ≠ 0 ∧
      r * (V ∘L V.adjoint) = V ∘L V.adjoint := by
  set T' := r ∘L T
  have hT' : ∀ x : M.toStarSubalgebra, T' ∘L (x : H →L[ℂ] H) = f x ∘L T' := fun x => by
    rw [ContinuousLinearMap.comp_assoc, hT, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc]
    exact congrArg (· ∘L T) (hrc x).eq.symm
  set a := T'.adjoint ∘L T' with ha
  have haM : a ∈ M.commutant := by
    refine mem_commutant_iff.2 fun g hg => ?_
    have h1 := comp_adjoint_eq f hT' ⟨g, hg⟩
    calc g * a = (g ∘L T'.adjoint) ∘L T' := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (T'.adjoint ∘L f ⟨g, hg⟩) ∘L T' := congrArg (· ∘L T') h1
      _ = T'.adjoint ∘L (f ⟨g, hg⟩ ∘L T') := ContinuousLinearMap.comp_assoc _ _ _
      _ = T'.adjoint ∘L (T' ∘L g) := congrArg (T'.adjoint ∘L ·) (hT' ⟨g, hg⟩).symm
      _ = a * g := (ContinuousLinearMap.comp_assoc _ _ _).symm
  have hapos : 0 ≤ a :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).2 T'.isPositive_adjoint_comp_self
  have ha0 : a ≠ 0 := fun h0 => hrT <| ContinuousLinearMap.ext fun u => by
    have h1 : ⟪u, a u⟫_ℂ = ⟪T' u, T' u⟫_ℂ := by
      rw [ha, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [h0, zero_apply, inner_zero_right] at h1
    exact inner_self_eq_zero.1 h1.symm
  obtain ⟨e, k, heM, hkM, he, he0, hk, -, hfix⟩ := exists_gap_projection M.commutant haM hapos ha0
  set V := T' ∘L (k * e)
  have hVx : ∀ x : M.toStarSubalgebra, V ∘L (x : H →L[ℂ] H) = f x ∘L V := fun x => by
    have h1 : (k * e) ∘L (x : H →L[ℂ] H) = (x : H →L[ℂ] H) ∘L (k * e) :=
      (mem_commutant_iff.1 (mul_mem hkM heM) _ x.2).symm
    rw [ContinuousLinearMap.comp_assoc, h1, ← ContinuousLinearMap.comp_assoc, hT',
      ContinuousLinearMap.comp_assoc]
  have hVV : V.adjoint ∘L V = e := by
    have h0 : (k * e).adjoint = e * k := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, he.isSelfAdjoint.star_eq, hk.star_eq]
    calc V.adjoint ∘L V = ((k * e).adjoint ∘L T'.adjoint) ∘L (T' ∘L (k * e)) := by
          rw [ContinuousLinearMap.adjoint_comp]
      _ = (e * k) * a * (k * e) := by rw [h0]; rfl
      _ = e * (k * a * k * e) := by simp only [mul_assoc]
      _ = e := by rw [hfix, he.isIdempotentElem.eq]
  have hVe : V ∘L e = V := by
    show T' ∘L (k * e) ∘L e = T' ∘L (k * e)
    exact congrArg (T' ∘L ·)
      (show k * e * e = k * e by rw [mul_assoc, he.isIdempotentElem.eq])
  refine ⟨V, hVx, ⟨?_, ?_⟩, ?_, ?_⟩
  · show (V ∘L V.adjoint) ∘L (V ∘L V.adjoint) = V ∘L V.adjoint
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc V.adjoint, hVV,
      ← ContinuousLinearMap.comp_assoc, hVe]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · intro h0
    refine he0 ?_
    calc e = e * e := he.isIdempotentElem.eq.symm
      _ = (V.adjoint ∘L V) ∘L (V.adjoint ∘L V) := by rw [hVV]; rfl
      _ = V.adjoint ∘L ((V ∘L V.adjoint) ∘L V) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [h0]; simp
  · show r ∘L (V ∘L V.adjoint) = V ∘L V.adjoint
    rw [← ContinuousLinearMap.comp_assoc]
    refine congrArg (· ∘L V.adjoint) ?_
    show r ∘L ((r ∘L T) ∘L (k * e)) = (r ∘L T) ∘L (k * e)
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc]
    exact congrArg (fun q => (q ∘L T) ∘L (k * e)) hr.isIdempotentElem.eq

/-- **The structure theorem**: a normal representation embeds isometrically and equivariantly
into an amplification of the defining representation. -/
theorem IsNormalMap.exists_isometry_amplification (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) :
    ∃ (κ : Type u) (U : K →ₗᵢ[ℂ] lp (fun _ : κ => H) 2),
      ∀ (x : M.toStarSubalgebra) v, U (f x v) = ampCLM (x : H →L[ℂ] H) (U v) := by
  classical
  let R : (K →L[ℂ] K) → Prop := fun E => ∃ V : H →L[ℂ] K,
    (∀ x : M.toStarSubalgebra, V ∘L (x : H →L[ℂ] H) = f x ∘L V) ∧ V ∘L V.adjoint = E
  obtain ⟨S, hS, horth, hmax⟩ := exists_isStarProjection_maximal R
  choose V hV hVE using fun E : S => (hS E E.2).2
  have hadj : ∀ (E : S) (x : M.toStarSubalgebra),
      (x : H →L[ℂ] H) ∘L (V E).adjoint = (V E).adjoint ∘L f x :=
    fun E => comp_adjoint_eq f (hV E)
  set C := (IsNormalMap.range f hf).commutant
  have hSC : ∀ E ∈ S, E ∈ C := by
    intro E hE
    refine mem_commutant_iff.2 ?_
    rintro g ⟨x, rfl⟩
    show f x * E = E * f x
    have hE' : V ⟨E, hE⟩ ∘L (V ⟨E, hE⟩).adjoint = E := hVE ⟨E, hE⟩
    rw [← hE', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, ← hV, ContinuousLinearMap.comp_assoc, hadj,
      ContinuousLinearMap.comp_assoc]
  obtain ⟨e, heC, he⟩ := exists_supProjection C hSC
  have he1 : e = 1 := by
    by_contra hne
    set r := 1 - e
    have hr : IsStarProjection r := he.isStarProjection.one_sub
    have hrc : ∀ x, Commute (f x) r := fun x =>
      mem_commutant_iff.1 (sub_mem (one_mem C) heC) (f x) ⟨x, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, r η ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (sub_eq_zero.1 (ContinuousLinearMap.ext hc : r = 0)).symm
    obtain ⟨T, v, hT, hTv⟩ := IsNormalMap.exists_intertwiner_inner_ne_zero f hf hη
    have hrT : r ∘L T ≠ 0 := fun h0 => hTv <| by
      rw [← hr.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, h0]
      simp
    obtain ⟨W, hW, hWp, hW0, hrW⟩ := exists_partialIsometry_intertwiner f hr hrc hT hrT
    refine hW0 (hmax _ hWp ⟨W, hW, rfl⟩ fun E hE => ?_)
    have hre : r * E = 0 := by rw [sub_mul, one_mul, he.mul_eq E hE, sub_self]
    have h2 := congrArg star hrW
    rw [star_mul, hr.isSelfAdjoint.star_eq, hWp.isSelfAdjoint.star_eq] at h2
    rw [← h2, mul_assoc, hre, mul_zero]
  -- the coordinates of a vector
  have hnorm : ∀ (E : S) (u : K), ‖(V E).adjoint u‖ ^ 2 = ‖(E : K →L[ℂ] K) u‖ ^ 2 := by
    intro E u
    have hE := (hS E E.2).1
    have h1 : ⟪(V E).adjoint u, (V E).adjoint u⟫_ℂ =
        ⟪(E : K →L[ℂ] K) u, (E : K →L[ℂ] K) u⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hVE,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hE.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hE.isIdempotentElem.eq]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  have hpart : ∀ (u : K) (G : Finset S), ∑ E ∈ G, ‖(V E).adjoint u‖ ^ 2 =
      ‖(∑ p ∈ G.image Subtype.val, p) u‖ ^ 2 := by
    intro u G
    have hproj := isStarProjection_sum (F := G.image Subtype.val)
      (fun p hp => by obtain ⟨E, -, rfl⟩ := Finset.mem_image.1 hp; exact (hS E E.2).1)
      (fun p hp q hq hne => by
        obtain ⟨E, -, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hq
        exact horth E E.2 E' E'.2 hne)
    have hsq : ∀ {p : K →L[ℂ] K}, IsStarProjection p → (⟪u, p u⟫_ℂ).re = ‖p u‖ ^ 2 := by
      intro p hp
      conv_lhs => rw [← hp.isIdempotentElem.eq, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hp.isSelfAdjoint.star_eq, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hsq hproj.1, sum_apply, inner_sum, Complex.re_sum,
      Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    exact Finset.sum_congr rfl fun E _ => by rw [hnorm, hsq (hS E E.2).1]
  have hsum : ∀ u : K, HasSum (fun E : S => ‖(V E).adjoint u‖ ^ 2) (‖u‖ ^ 2) := by
    intro u
    have hconv : Tendsto (fun G : Finset S => (∑ p ∈ G.image Subtype.val, p) u) atTop (𝓝 u) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨G, hG, hG'⟩ :=
        exists_finset_norm_apply_sub_sum_lt he (fun p hp => (hS p hp).1) horth u hδ
      refine ⟨G.subtype (· ∈ S), fun F hF => ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have h := hG' (F.image Subtype.val)
        (fun p hp => by obtain ⟨E, -, rfl⟩ := Finset.mem_image.1 hp; exact E.2)
        (fun p hp => Finset.mem_image.2 ⟨⟨p, hG hp⟩, hF (Finset.mem_subtype.2 hp), rfl⟩)
      rwa [he1, one_apply_eq_self] at h
    show Tendsto (fun G : Finset S => ∑ E ∈ G, ‖(V E).adjoint u‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2))
    simp only [hpart]
    exact hconv.norm.pow 2
  have hmem : ∀ u : K, Memℓp (fun E : S => (V E).adjoint u) 2 := fun u =>
    memℓp_gen <| by simpa using (hsum u).summable
  let U₀ : K →ₗ[ℂ] lp (fun _ : S => H) 2 :=
    { toFun := fun u => ⟨fun E => (V E).adjoint u, hmem u⟩
      map_add' := fun u w => lp.ext (funext fun E => map_add _ u w)
      map_smul' := fun c u => lp.ext (funext fun E => map_smul _ c u) }
  refine ⟨S, ⟨U₀, fun u => ?_⟩, fun x u => lp.ext (funext fun E => ?_)⟩
  · have h1 : HasSum (fun E : S => ‖U₀ u E‖ ^ 2) (‖U₀ u‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num) (U₀ u)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique (hsum u))
  · exact (congrArg (fun R : K →L[ℂ] H => R u) (hadj E x)).symm

/-- A vector functional of a normal representation is the functional of a square-summable family
of vectors of the defining space. -/
theorem IsNormalMap.exists_vecSum_eq_inner (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) (η : K) :
    ∃ (κ : Type u) (ξ : lp (fun _ : κ => H) 2),
      ∀ x : M.toStarSubalgebra, vecSum ξ (x : H →L[ℂ] H) = ⟪η, f x η⟫_ℂ := by
  obtain ⟨κ, U, hU⟩ := IsNormalMap.exists_isometry_amplification f hf
  refine ⟨κ, U η, fun x => ?_⟩
  rw [← U.inner_map_map η, hU]
  rfl

end VonNeumannAlgebra
