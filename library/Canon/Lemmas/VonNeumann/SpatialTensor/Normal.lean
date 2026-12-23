import Canon.Lemmas.VonNeumann.NormalHom.Structure
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra

/-!
# Normal homomorphisms of spatial tensor products

A normal representation is determined by its values on a generating set, and a family of
intertwiners extends a representation of generators to a normal representation of the algebra
they generate. With the structure theorem this gives the tensor product of normal homomorphisms.

## Main results

* `VonNeumannAlgebra.IsNormalMap.eq_of_eqOn_generators`: uniqueness on generators.
* `VonNeumannAlgebra.isNormalMap_ampCLM`: the amplification to a Hilbert sum is normal.
* `VonNeumannAlgebra.exists_rep_of_isometry`: compression to an invariant range.
* `VonNeumannAlgebra.spatialTensor_hom_ext`: normal homomorphisms of `M ⊗̄ N` are fixed by their
  values on `x ⊗ 1` and `1 ⊗ y`.
* `VonNeumannAlgebra.NormalStarAlgHom.exists_tensor`: the tensor product of normal homomorphisms.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A `*`-subalgebra of `M` that holds a generating set, is norm closed and is closed under
weak limits of bounded families is everything. -/
theorem mem_of_generators {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)}
    (hS : M ≤ generated S) (E : StarSubalgebra ℂ M.toStarSubalgebra)
    (hE : IsClosed (E : Set M.toStarSubalgebra))
    (hgen : ∀ s ∈ S, ∃ x ∈ E, (x : H →L[ℂ] H) = s)
    (hlim : ∀ (c : Finset H × ℕ → M.toStarSubalgebra) (x : M.toStarSubalgebra), (∀ a, c a ∈ E) →
      (∀ a, ‖(c a : H →L[ℂ] H)‖ ≤ 1) → Tendsto (fun a => toWOT (c a)) atTop (𝓝 (toWOT x)) →
        x ∈ E)
    (x : M.toStarSubalgebra) : x ∈ E := by
  classical
  have hMc := M.isClosed_toStarSubalgebra
  let _ : CStarAlgebra M.toStarSubalgebra := StarSubalgebra.cstarAlgebra M.toStarSubalgebra
  let _ : CStarAlgebra E := StarSubalgebra.cstarAlgebra E
  let ρ : E →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype.comp E.subtype
  have hbi : ∀ x : M.toStarSubalgebra,
      (x : H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer (ρ.range : Set (H →L[ℂ] H))) := by
    intro x z hz
    refine (((StarSubalgebra.mem_centralizer_iff ℂ).1 (hS x.2) z ?_).1)
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun s hs => ?_
    obtain ⟨y, hy, rfl⟩ := hgen s hs
    exact ⟨hz _ ⟨⟨y, hy⟩, rfl⟩, hz _ ⟨⟨star y, star_mem hy⟩, rfl⟩⟩
  have key : ∀ x : M.toStarSubalgebra, IsSelfAdjoint x → ‖(x : H →L[ℂ] H)‖ ≤ 1 → x ∈ E := by
    intro x hxa hx1
    choose b _ hb1 hb using fun a : Finset H × ℕ =>
      ρ.exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt (hbi x)
        (hxa.map M.toStarSubalgebra.subtype) hx1 (fun v : a.1 => (v : H))
        (ε := 1 / ((a.2 : ℝ) + 1)) (by positivity)
    refine hlim (fun a => b a) x (fun a => (b a).2) hb1 ?_
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    refine Tendsto.inner tendsto_const_nhds ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨({v}, n), fun a ha => ?_⟩
    rw [dist_eq_norm]
    refine (hb a ⟨v, ha.1 (Finset.mem_singleton_self v)⟩).trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    have : (n : ℝ) ≤ a.2 := Nat.cast_le.2 ha.2
    nlinarith
  have key' : ∀ x : M.toStarSubalgebra, IsSelfAdjoint x → x ∈ E := by
    intro x hxa
    set r : ℝ := (‖(x : H →L[ℂ] H)‖ + 1)⁻¹
    have hr : 0 < r := by positivity
    have hk := key ((r : ℂ) • x) ((show IsSelfAdjoint (r : ℂ) from Complex.conj_ofReal r).smul hxa)
      (by
        show ‖(r : ℂ) • (x : H →L[ℂ] H)‖ ≤ 1
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀]
        · linarith
        · positivity)
    have hx := E.smul_mem hk (r : ℂ)⁻¹
    rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hr.ne')] at hx
  rw [← realPart_add_I_smul_imaginaryPart x]
  exact add_mem (key' _ (realPart x).2) (E.smul_mem (key' _ (imaginaryPart x).2) _)

/-- Two normal representations that agree on generators are equal. -/
theorem IsNormalMap.eq_of_eqOn_generators {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)}
    (hS : M ≤ generated S) (f g : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) (hg : IsNormalMap fun x => g x)
    (h : ∀ s ∈ S, ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) = s ∧ f x = g x) : f = g := by
  classical
  refine StarAlgHom.ext (mem_of_generators hS (StarAlgHom.equalizer f g) (isClosed_eq
    (AddMonoidHomClass.continuous_of_bound f 1 fun x => by simpa using hf.1 x)
    (AddMonoidHomClass.continuous_of_bound g 1 fun x => by simpa using hg.1 x))
    (fun s hs => (h s hs).imp fun x hx => ⟨hx.2, hx.1⟩) fun c x hc hball hlim => ?_)
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  refine tendsto_nhds_unique
    ((IsNormalMap.tendsto f hf (.of_forall hball) hlim v w).congr fun a => ?_)
    (IsNormalMap.tendsto g hg (.of_forall hball) hlim v w)
  rw [show f (c a) = g (c a) from hc a]

/-- A normal representation maps into a von Neumann algebra that holds the images of generators. -/
theorem IsNormalMap.apply_mem_of_generators {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)}
    (hS : M ≤ generated S) (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) (R : VonNeumannAlgebra K)
    (h : ∀ s ∈ S, ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) = s ∧ f x ∈ R)
    (x : M.toStarSubalgebra) : f x ∈ R := by
  classical
  refine mem_of_generators hS (R.toStarSubalgebra.comap f)
    (R.isClosed_toStarSubalgebra.preimage
      (AddMonoidHomClass.continuous_of_bound f 1 fun x => by simpa using hf.1 x))
    (fun s hs => (h s hs).imp fun x hx => ⟨hx.2, hx.1⟩) (fun c x hc hball hlim => ?_) x
  show f x ∈ R
  rw [← commutant_commutant R, mem_commutant_iff]
  intro z hz
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left z (f x v) w]
  refine tendsto_nhds_unique
    ((IsNormalMap.tendsto f hf (.of_forall hball) hlim v _).congr fun a => ?_)
    (IsNormalMap.tendsto f hf (.of_forall hball) hlim (z v) w)
  have e := congrArg (fun T : K →L[ℂ] K => ⟪w, T v⟫_ℂ) (mem_commutant_iff.1 hz (f (c a)) (hc a))
  simp only [mul_apply_eq_comp] at e
  rw [ContinuousLinearMap.adjoint_inner_left, e]

/-- The amplification to a Hilbert sum of copies is normal. -/
theorem isNormalMap_ampCLM (M : VonNeumannAlgebra H) (κ : Type u) :
    IsNormalMap fun x : M.toStarSubalgebra =>
      (ampCLM (x : H →L[ℂ] H) : lp (fun _ : κ => H) 2 →L[ℂ] lp (fun _ : κ => H) 2) := by
  classical
  refine isNormalMap_of_dense _ (fun x => norm_ampCLM_le _)
    (s := Set.range fun p : κ × H => (lp.single 2 p.1 p.2 : lp (fun _ : κ => H) 2))
    (fun v => mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
      (.of_forall fun F => sum_mem fun i _ => Submodule.subset_span ⟨(i, v i), rfl⟩)) ?_
  rintro x _ _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp only [Bicommutant.ampCLM_single, lp.inner_single_left]
  by_cases h : q.1 = p.1
  · rw [h]
    simp only [lp.single_apply_self]
    exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (tendsto_comap.mono_left inf_le_left) p.2 q.2
  · simp only [lp.single_apply_ne _ _ _ h, inner_zero_right]
    exact tendsto_const_nhds

/-- If the range of an isometry is invariant under an operator, its range projection shows it. -/
theorem rangeProjection_mul_eq {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (W : K →ₗᵢ[ℂ] E) (a : E →L[ℂ] E) (h : ∀ v, ∃ u, W u = a (W v)) :
    (W.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint W.toContinuousLinearMap) * a *
        (W.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint W.toContinuousLinearMap) =
      a * (W.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint W.toContinuousLinearMap) := by
  set w := W.toContinuousLinearMap
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨u, hu⟩ := h (ContinuousLinearMap.adjoint w z)
  have hadj : ContinuousLinearMap.adjoint w (W u) = u := ext_inner_right ℂ fun z => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact W.inner_map_map u z
  show W (ContinuousLinearMap.adjoint w (a (W (ContinuousLinearMap.adjoint w z)))) =
    a (W (ContinuousLinearMap.adjoint w z))
  rw [← hu, hadj]

/-- An isometry whose range is invariant under the values of a normal representation on
generators intertwines it with a normal representation. -/
theorem exists_rep_of_isometry {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} (hS : M ≤ generated S)
    (g : M.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)) (hg : IsNormalMap fun x => g x) (W : K →ₗᵢ[ℂ] E)
    (hW : ∀ s ∈ S, ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) = s ∧
      ∀ v, (∃ u, W u = g x (W v)) ∧ ∃ u, W u = g (star x) (W v)) :
    ∃ f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K), IsNormalMap (fun x => f x) ∧
      ∀ x v, W (f x v) = g x (W v) := by
  set w := W.toContinuousLinearMap
  have hadj : ∀ u, ContinuousLinearMap.adjoint w (W u) = u := fun u => ext_inner_right ℂ fun z => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact W.inner_map_map u z
  set P := w ∘L ContinuousLinearMap.adjoint w with hP
  have hPW : ∀ u, P (W u) = W u := fun u => congrArg W (hadj u)
  have hPs : star P = P := by
    rw [hP, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hcomm : ∀ x, P * g x = g x * P := by
    have h1 : ∀ x, g x ∈ ofCommutant {P} :=
      IsNormalMap.apply_mem_of_generators hS g hg _ fun s hs => by
        obtain ⟨x, hxs, hx⟩ := hW s hs
        refine ⟨x, hxs, (mem_ofCommutant_of_star_mem ?_).2 ?_⟩
        · rintro _ rfl; exact hPs
        · rintro _ rfl
          have h2 := congrArg star (rangeProjection_mul_eq W (g (star x)) fun v => (hx v).2)
          rw [← hP, star_mul, star_mul, star_mul, map_star, star_star, hPs, ← mul_assoc] at h2
          rw [← h2]
          exact rangeProjection_mul_eq W (g x) fun v => (hx v).1
    exact fun x => (mem_ofCommutant.1 (h1 x) P rfl).1
  let c : M.toStarSubalgebra → (K →L[ℂ] K) := fun x => ContinuousLinearMap.adjoint w ∘L g x ∘L w
  have hc : ∀ x v, W (c x v) = g x (W v) := fun x v => by
    show P (g x (W v)) = _
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hPW]
  have hext : ∀ {S T : K →L[ℂ] K}, (∀ v, W (S v) = W (T v)) → S = T := fun h =>
    ContinuousLinearMap.ext fun v => W.injective (h v)
  let f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := c
      map_one' := hext fun v => by rw [hc, map_one, one_apply_eq_self, one_apply_eq_self]
      map_mul' := fun x y => hext fun v => by
        rw [mul_apply_eq_comp, hc, hc, hc, map_mul, mul_apply_eq_comp]
      map_zero' := hext fun v => by rw [hc, map_zero, zero_apply, zero_apply, map_zero]
      map_add' := fun x y => hext fun v => by
        rw [add_apply, map_add, hc, hc, hc, map_add, add_apply]
      commutes' := fun r => hext fun v => by
        rw [hc, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply, one_apply_eq_self,
          one_apply_eq_self, map_smul]
      map_star' := fun x => by
        show ContinuousLinearMap.adjoint w ∘L g (star x) ∘L w =
          ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint w ∘L g x ∘L w)
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.comp_assoc] }
  exact ⟨f, IsNormalMap.compress hg w W.norm_toContinuousLinearMap_le, hc⟩

/-- Normal homomorphisms of `M ⊗̄ N` with the same values on `x ⊗ 1` and `1 ⊗ y` are equal. -/
theorem spatialTensor_hom_ext {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {P : VonNeumannAlgebra L} {Φ Ψ : NormalStarAlgHom (spatialTensor M N) P}
    (hl : ∀ x, Φ (leftFactor N x) = Ψ (leftFactor N x))
    (hr : ∀ y, Φ (rightFactor M y) = Ψ (rightFactor M y)) : Φ = Ψ := by
  refine NormalStarAlgHom.ext fun z => Subtype.ext ?_
  refine congrFun (congrArg DFunLike.coe (IsNormalMap.eq_of_eqOn_generators le_rfl Φ.rep Ψ.rep
    Φ.isNormal Ψ.isNormal ?_)) z
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨leftFactor N ⟨x, hx⟩, rfl, congrArg Subtype.val (hl ⟨x, hx⟩)⟩
  · exact ⟨rightFactor M ⟨y, hy⟩, rfl, congrArg Subtype.val (hr ⟨y, hy⟩)⟩

variable {H' K' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

omit [CompleteSpace H] [CompleteSpace K] in
/-- The square-summable family of the tensor products of two square-summable families. -/
theorem exists_lpPairing (κ μ : Type u) :
    ∃ pair : lp (fun _ : κ => H) 2 →ₗ[ℂ] lp (fun _ : μ => K) 2 →ₗ[ℂ]
        lp (fun _ : κ × μ => HilbertTensor H K) 2,
      (∀ a b (p : κ × μ), pair a b p = tensorVector (a p.1) (b p.2)) ∧
        ∀ a a' b b', ⟪pair a b, pair a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ := by
  have hsum : ∀ (a : lp (fun _ : κ => H) 2) (b : lp (fun _ : μ => K) 2),
      Memℓp (fun p : κ × μ => tensorVector (a p.1) (b p.2)) 2 := by
    intro a b
    refine memℓp_gen ?_
    have ha : Summable fun i => ‖a i‖ ^ (2 : ℕ) := by
      simpa using (lp.memℓp a).summable (by norm_num)
    have hb : Summable fun j => ‖b j‖ ^ (2 : ℕ) := by
      simpa using (lp.memℓp b).summable (by norm_num)
    simpa [mul_pow] using
      (ha.mul_of_nonneg hb (fun i => sq_nonneg _) fun j => sq_nonneg _)
  refine ⟨LinearMap.mk₂ ℂ (fun a b => ⟨_, hsum a b⟩)
      (fun a a' b => lp.ext (funext fun p => add_tensorVector (a p.1) (a' p.1) (b p.2)))
      (fun c a b => lp.ext (funext fun p => smul_tensorVector c (a p.1) (b p.2)))
      (fun a b b' => lp.ext (funext fun p => tensorVector_add (a p.1) (b p.2) (b' p.2)))
      (fun c a b => lp.ext (funext fun p => tensorVector_smul c (a p.1) (b p.2))),
    fun a b p => rfl, fun a a' b b' => ?_⟩
  have ha : Summable fun i => ‖⟪a i, a' i⟫_ℂ‖ := summable_norm_iff.2 (lp.summable_inner a a')
  have hb : Summable fun j => ‖⟪b j, b' j⟫_ℂ‖ := summable_norm_iff.2 (lp.summable_inner b b')
  rw [lp.inner_eq_tsum a a', lp.inner_eq_tsum b b', tsum_mul_tsum_of_summable_norm ha hb]
  refine (lp.inner_eq_tsum _ _).trans (tsum_congr fun p => ?_)
  exact inner_tensorVector (a p.1) (a' p.1) (b p.2) (b' p.2)

/-- Normal representations of two algebras give one of their spatial tensor product. -/
theorem exists_rep_spatialTensor (ρ : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H'))
    (hρ : IsNormalMap fun x => ρ x) (σ : N.toStarSubalgebra →⋆ₐ[ℂ] (K' →L[ℂ] K'))
    (hσ : IsNormalMap fun y => σ y) :
    ∃ f : (spatialTensor M N).toStarSubalgebra →⋆ₐ[ℂ]
        (HilbertTensor H' K' →L[ℂ] HilbertTensor H' K'),
      IsNormalMap (fun z => f z) ∧ (∀ x, f (leftFactor N x) = leftAmp (ρ x)) ∧
        ∀ y, f (rightFactor M y) = rightAmp (σ y) := by
  classical
  obtain ⟨κ, U, hU⟩ := IsNormalMap.exists_isometry_amplification ρ hρ
  obtain ⟨μ, V, hV⟩ := IsNormalMap.exists_isometry_amplification σ hσ
  obtain ⟨pair, hpair, hinner⟩ := exists_lpPairing (H := H) (K := K) κ μ
  obtain ⟨W, hW⟩ := exists_isometry (pair.compl₁₂ U.toLinearMap V.toLinearMap) fun u u' v v' => by
    show ⟪pair (U u) (V v), pair (U u') (V v')⟫_ℂ = _
    rw [hinner, U.inner_map_map, V.inner_map_map]
  have hWl : ∀ (x : M.toStarSubalgebra) z,
      W (leftAmp (ρ x) z) = ampCLM (leftAmp (x : H →L[ℂ] H)) (W z) := fun x => by
    refine congrFun (congrArg DFunLike.coe (HilbertTensor.ext
      (f := W.toContinuousLinearMap ∘L leftAmp (ρ x))
      (g := ampCLM (leftAmp (x : H →L[ℂ] H)) ∘L W.toContinuousLinearMap) fun u v => ?_))
    refine lp.ext (funext fun p => ?_)
    simp only [ContinuousLinearMap.comp_apply, leftAmp_tensorVector,
      LinearIsometry.coe_toContinuousLinearMap, hW, LinearMap.compl₁₂_apply,
      LinearIsometry.coe_toLinearMap, hU, hpair]
    show _ = leftAmp (x : H →L[ℂ] H) (pair (U u) (V v) p)
    rw [hpair]
    exact (leftAmp_tensorVector (x : H →L[ℂ] H) (U u p.1) (V v p.2)).symm
  have hWr : ∀ (y : N.toStarSubalgebra) z,
      W (rightAmp (σ y) z) = ampCLM (rightAmp (y : K →L[ℂ] K)) (W z) := fun y => by
    refine congrFun (congrArg DFunLike.coe (HilbertTensor.ext
      (f := W.toContinuousLinearMap ∘L rightAmp (σ y))
      (g := ampCLM (rightAmp (y : K →L[ℂ] K)) ∘L W.toContinuousLinearMap) fun u v => ?_))
    refine lp.ext (funext fun p => ?_)
    simp only [ContinuousLinearMap.comp_apply, rightAmp_tensorVector,
      LinearIsometry.coe_toContinuousLinearMap, hW, LinearMap.compl₁₂_apply,
      LinearIsometry.coe_toLinearMap, hV, hpair]
    show _ = rightAmp (y : K →L[ℂ] K) (pair (U u) (V v) p)
    rw [hpair]
    exact (rightAmp_tensorVector (y : K →L[ℂ] K) (U u p.1) (V v p.2)).symm
  let g := (Bicommutant.ampStarAlgHom (κ × μ)).comp (spatialTensor M N).toStarSubalgebra.subtype
  obtain ⟨f, hfn, hf⟩ := exists_rep_of_isometry (M := spatialTensor M N) le_rfl g
      (isNormalMap_ampCLM _ _) W <| by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨leftFactor N ⟨x, hx⟩, rfl, fun v => ⟨⟨_, hWl ⟨x, hx⟩ v⟩, _,
        (hWl (star ⟨x, hx⟩) v).trans ?_⟩⟩
      exact congrArg (fun T => (ampCLM T : lp (fun _ : κ × μ => HilbertTensor H K) 2 →L[ℂ] _)
        (W v)) (show leftAmp (star x) = star (leftAmp x : HilbertTensor H K →L[ℂ] _) by
          rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one])
    · refine ⟨rightFactor M ⟨y, hy⟩, rfl, fun v => ⟨⟨_, hWr ⟨y, hy⟩ v⟩, _,
        (hWr (star ⟨y, hy⟩) v).trans ?_⟩⟩
      exact congrArg (fun T => (ampCLM T : lp (fun _ : κ × μ => HilbertTensor H K) 2 →L[ℂ] _)
        (W v)) (show rightAmp (star y) = star (rightAmp y : HilbertTensor H K →L[ℂ] _) by
          rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one])
  exact ⟨f, hfn,
    fun x => ContinuousLinearMap.ext fun z => W.injective ((hf _ z).trans (hWl x z).symm),
    fun y => ContinuousLinearMap.ext fun z => W.injective ((hf _ z).trans (hWr y z).symm)⟩

/-- The tensor product of two normal homomorphisms. -/
theorem NormalStarAlgHom.exists_tensor {M' : VonNeumannAlgebra H'} {N' : VonNeumannAlgebra K'}
    (ρ : NormalStarAlgHom M M') (σ : NormalStarAlgHom N N') :
    ∃ Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N'),
      (∀ x, Φ (leftFactor N x) = leftFactor N' (ρ x)) ∧
        ∀ y, Φ (rightFactor M y) = rightFactor M' (σ y) := by
  obtain ⟨f, hfn, hl, hr⟩ := exists_rep_spatialTensor ρ.rep ρ.isNormal σ.rep σ.isNormal
  have hmem : ∀ z, f z ∈ spatialTensor M' N' :=
    IsNormalMap.apply_mem_of_generators le_rfl f hfn _ <| by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨leftFactor N ⟨x, hx⟩, rfl,
          Eq.mpr (congrArg (· ∈ spatialTensor M' N') (hl ⟨x, hx⟩))
            (leftAmp_mem_spatialTensor (ρ ⟨x, hx⟩).2)⟩
      · exact ⟨rightFactor M ⟨y, hy⟩, rfl,
          Eq.mpr (congrArg (· ∈ spatialTensor M' N') (hr ⟨y, hy⟩))
            (rightAmp_mem_spatialTensor (σ ⟨y, hy⟩).2)⟩
  exact ⟨.ofRep f hfn hmem, fun x => Subtype.ext (hl x),
    fun y => Subtype.ext (hr y)⟩

end VonNeumannAlgebra
