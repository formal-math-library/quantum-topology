/-
The relative coordinates of one block of a stratum at a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Strata
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumNegligible

/-!
# Blocks of a stratum

The points on the seam which have collapsed with one of them form its block.  The relative
coordinates of a stratum are those of the block times those of the other points.  In the block they
are the height of the root and the differences to it, so maps of the space which keep heights act
on them.  A product whose factors read either the block or the other points integrates to zero
over the relative coordinates if the factors of the block do on the coordinates of the block.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.blockRel`: the relative part in the block.
* `QuantisationTheory.BVBFV.ClusterLimit.blockCoords`: its coordinates.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_blockReflection`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_blockShear`
* `QuantisationTheory.BVBFV.ClusterLimit.integral_factorValue_eq_zero_of_block`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function BVBFV Manifold Manifold.WedgeAlgebra

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Split

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {R Q : Z →L[ℝ] Z} {N d : ℕ}

/-- **A product which splits along the relative coordinates integrates to zero** if its factors
on the image of `Q` do, on motions of the kernel of `R` followed by a frame. -/
theorem integral_factorValue_eq_zero_of_split (hR : ∀ w, R (R w) = R w) (hQ : ∀ w, Q (Q w) = Q w)
    (hRQ : ∀ w, R (Q w) = Q w) (hQR : ∀ w, Q (R w) = Q w)
    (ν : Measure (LinearMap.range (R : Z →ₗ[ℝ] Z))) [ν.IsAddHaarMeasure]
    (ν₁ : Measure (LinearMap.range (Q : Z →ₗ[ℝ] Z))) [ν₁.IsAddHaarMeasure]
    (b : Basis (Fin N) ℝ Z) (b₁ : Basis (Fin d) ℝ (LinearMap.range (Q : Z →ₗ[ℝ] Z)))
    {ι : Type} {L L₁ L₂ : List ι} (hperm : L.Perm (L₁ ++ L₂)) (q : ι → ℕ)
    (flat : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (x : Z)
    (h₁ : ∀ i ∈ L₁, ∀ y ∈ LinearMap.range (R : Z →ₗ[ℝ] Z),
      (flat i 1 (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ) =
        ((flat i 1 (x + Q y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
          ).compContinuousLinearMap (ContinuousLinearMap.id ℝ Z - R + Q))
    (h₂ : ∀ i ∈ L₂, ∀ y ∈ LinearMap.range (R : Z →ₗ[ℝ] Z),
      (flat i 1 (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ) =
        ((flat i 1 (x + (R y - Q y))).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
          ).compContinuousLinearMap (ContinuousLinearMap.id ℝ Z - Q))
    (hblock : ∀ k, (L₁.map q).sum = k + d → ∀ c : Fin k → LinearMap.ker (R : Z →ₗ[ℝ] Z),
      Integrable (fun y => factorValue L₁ q flat
        (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1)) ν₁ ∧
      ∫ y, factorValue L₁ q flat
        (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1) ∂ν₁ = 0) :
    ∫ y, factorValue L q flat b 1 (x + y.1) ∂ν = 0 := by
  classical
  let K := LinearMap.ker (R : Z →ₗ[ℝ] Z)
  let Y := LinearMap.range (R : Z →ₗ[ℝ] Z)
  let Y₁ := LinearMap.range (Q : Z →ₗ[ℝ] Z)
  let Y₂ := LinearMap.range ((R - Q : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)
  have hK : ∀ c : K, R c.1 = 0 ∧ Q c.1 = 0 := fun c => by
    have h : R c.1 = 0 := c.2
    exact ⟨h, by rw [← hQR, h, map_zero]⟩
  have hY₁ : ∀ y : Y₁, R y.1 = y.1 ∧ Q y.1 = y.1 := by
    rintro ⟨_, w, rfl⟩
    exact ⟨hRQ w, hQ w⟩
  have hY₂ : ∀ y : Y₂, R y.1 = y.1 ∧ Q y.1 = 0 := by
    rintro ⟨_, w, rfl⟩
    refine ⟨?_, ?_⟩
    · show R (R w - Q w) = R w - Q w
      rw [map_sub, hR, hRQ]
    · show Q (R w - Q w) = 0
      rw [map_sub, hQR, hQ, sub_self]
  -- coordinates of the whole space and of the relative part
  let Φ : ((K × Y₂) × Y₁) ≃L[ℝ] Z := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p.1.1.1 + p.1.2.1 + p.2.1
      map_add' := fun p p' => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by simp [smul_add]
      invFun := fun w => ((⟨w - R w, by simp [K, hR]⟩, ⟨R w - Q w, ⟨w, rfl⟩⟩), ⟨Q w, ⟨w, rfl⟩⟩)
      left_inv := fun p => by
        obtain ⟨⟨c, y₂⟩, y₁⟩ := p
        refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_) <;>
          simp [hK c, hY₁ y₁, hY₂ y₂, add_assoc]
      right_inv := fun w => by simp }
  have hΦ : ∀ p, Φ p = p.1.1.1 + p.1.2.1 + p.2.1 := fun p => rfl
  let P : (Y₁ × Y₂) ≃L[ℝ] Y := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ⟨p.1.1 + p.2.1, p.1.1 + p.2.1, by
        show R (p.1.1 + p.2.1) = _
        rw [map_add, (hY₁ p.1).1, (hY₂ p.2).1]⟩
      map_add' := fun p p' => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel)
      map_smul' := fun c p => Subtype.ext (by simp [smul_add])
      invFun := fun y => (⟨Q y.1, ⟨y.1, rfl⟩⟩, ⟨R y.1 - Q y.1, ⟨y.1, rfl⟩⟩)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [hY₁ p.1, hY₂ p.2]
      right_inv := fun y => Subtype.ext (by
        obtain ⟨_, w, rfl⟩ := y
        simp [hR]) }
  have hP : ∀ p, (P p).1 = p.1.1 + p.2.1 := fun p => rfl
  -- the frames
  set p₀ := finrank ℝ (K × Y₂)
  set bW := Module.finBasis ℝ (K × Y₂)
  set e : Basis (Fin (p₀ + d)) ℝ Z :=
    ((bW.prod b₁).reindex finSumFinEquiv).map Φ.toLinearEquiv
  obtain rfl : N = p₀ + d := by
    simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis e)
  have he : ⇑e = ⇑(Φ : ((K × Y₂) × Y₁) →L[ℝ] Z) ∘
      Fin.append (fun i => ((bW i, 0) : (K × Y₂) × Y₁)) fun j => (0, b₁ j) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [e, Basis.prod_apply]
    · have hj : finSumFinEquiv.symm (Fin.natAdd p₀ j) = Sum.inr j :=
        finSumFinEquiv_symm_apply_natAdd j
      have happ : Fin.append (fun i => ((bW i, 0) : (K × Y₂) × Y₁)) (fun j => (0, b₁ j))
          (Fin.natAdd p₀ j) = (0, b₁ j) := Fin.append_right _ _ j
      simp only [e, Basis.map_apply, Basis.reindex_apply, comp_apply, hj, happ]
      simp [Basis.prod_apply]
  -- the factors on vectors of configurations
  set A : ∀ i, Z → Z [⋀^Fin (q i)]→L[ℝ] ℝ := fun i w =>
    (flat i 1 w).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
  have hval : ∀ (l : List ι) {M : ℕ} (u : Fin M → Z) (w : Z), factorValue l q flat u 1 w =
      wedgeValue (l.map fun i => (⟨q i, A i w⟩ : HomForm Z)) u := fun l M u w => by
    rw [factorValue, show (l.map fun i => (⟨q i, A i w⟩ : HomForm Z)) =
      (l.map fun i => (⟨q i, flat i 1 w⟩ : HomForm (Z × ℝ))).map
        (fun m : HomForm (Z × ℝ) => m.comp (ContinuousLinearMap.inl ℝ Z ℝ)) by
      rw [List.map_map]; rfl, wedgeValue_map_comp]
    rfl
  obtain ⟨s, -, hs⟩ := exists_sign_wedgeValue_perm (V := Z) (hperm.trans List.perm_append_comm) q
  set ι₂ : (K × Y₂) →L[ℝ] Z := (Φ : ((K × Y₂) × Y₁) →L[ℝ] Z).comp (ContinuousLinearMap.inl ℝ _ _)
  set ι₁ : (K × Y₁) →L[ℝ] Z := K.subtypeL.coprod Y₁.subtypeL
  set pr : (K × Y₂) →L[ℝ] K := ContinuousLinearMap.fst ℝ K Y₂
  set B : Y₂ → List (HomForm (K × Y₂)) := fun y =>
    L₂.map fun i => ⟨q i, (A i (x + y.1)).compContinuousLinearMap ι₂⟩
  set A₁ : Y₁ → List (HomForm (K × Y₁)) := fun y =>
    L₁.map fun i => ⟨q i, (A i (x + y.1)).compContinuousLinearMap ι₁⟩
  set u := Fin.append (fun i => ((bW i, 0) : (K × Y₂) × Y₁)) fun j => (0, b₁ j)
  have hsplit : ∀ p : Y₁ × Y₂, factorValue L q flat b 1 (x + (P p).1) =
      e.det b * (s * wedgeValue ((B p.2).map (·.comp (ContinuousLinearMap.fst ℝ (K × Y₂) Y₁)) ++
        (A₁ p.1).map (·.comp ((pr.comp (ContinuousLinearMap.fst ℝ (K × Y₂) Y₁)).prod
          (ContinuousLinearMap.snd ℝ (K × Y₂) Y₁)))) u) := fun p => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
      (L.map fun i => (⟨q i, A i (x + (P p).1)⟩ : HomForm Z)) (p₀ + d)
    have hQP : Q (P p).1 = p.1.1 ∧ R (P p).1 = p.1.1 + p.2.1 := by
      simp [hP, hY₁ p.1, hY₂ p.2]
    rw [hval, ← hΩ, Ω.eq_smul_basis_det e, AlternatingMap.smul_apply, smul_eq_mul, hΩ, hs, he,
      mul_comm]
    congr 2
    rw [← wedgeValue_map_comp]
    congr 1
    simp only [B, A₁, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_)
      (List.map_congr_left fun i hi => ?_)
    · refine congrArg (Sigma.mk (q i)) (ContinuousAlternatingMap.ext fun v => ?_)
      simp only [A]
      rw [h₂ i hi _ (P p).2, hQP.1, hQP.2, add_sub_cancel_left]
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine congrArg _ (funext fun k => ?_)
      simp [ι₂, hΦ, (hK (v k).1.1).2, (hY₁ (v k).2).2, (hY₂ (v k).1.2).2]
    · refine congrArg (Sigma.mk (q i)) (ContinuousAlternatingMap.ext fun v => ?_)
      simp only [A]
      rw [h₁ i hi _ (P p).2, hQP.1]
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine congrArg _ (funext fun k => ?_)
      simp [ι₁, pr, hΦ, (hK (v k).1.1).1, (hK (v k).1.1).2, hY₁ (v k).2, hY₂ (v k).1.2,
        add_assoc]
  -- the measure
  let ν₂ : Measure Y₂ := Measure.addHaar
  have : ν₂.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure Y₂).IsAddHaarMeasure
  have : ((ν₁.prod ν₂).map P).IsAddHaarMeasure := P.isAddHaarMeasure_map _
  rw [Measure.isAddLeftInvariant_eq_smul ν ((ν₁.prod ν₂).map P), integral_smul_nnreal_measure,
    show ∫ y, factorValue L q flat b 1 (x + y.1) ∂(ν₁.prod ν₂).map P =
      ∫ p, factorValue L q flat b 1 (x + (P p).1) ∂ν₁.prod ν₂ from
      P.toHomeomorph.measurableEmbedding.integral_map _]
  refine smul_eq_zero_of_right _ ?_
  simp only [hsplit]
  rw [integral_const_mul, integral_const_mul]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  set dB := (L₂.map q).sum
  have hB : ∀ y, degreeSum (B y) = dB := fun y =>
    degreeSum_map L₂ q fun i => (A i (x + y.1)).compContinuousLinearMap ι₂
  have hA₁ : ∀ y, degreeSum (A₁ y) = (L₁.map q).sum := fun y =>
    degreeSum_map L₁ q fun i => (A i (x + y.1)).compContinuousLinearMap ι₁
  by_cases htot : dB + (L₁.map q).sum = p₀ + d
  swap
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p =>
      wedgeValue_of_degreeSum_ne ?_ _)
    rw [degreeSum_append, degreeSum_map_comp, degreeSum_map_comp, hB, hA₁]
    exact htot
  rcases lt_or_ge p₀ dB with hlt | hge
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p =>
      wedgeValue_append_frame_eq_zero _ _ (by rw [hB]; exact hlt) _ _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
  have hcast : ∀ y (θ : (K × Y₂) [⋀^Fin k]→L[ℝ] ℝ) (h : degreeSum (B y) + k = p₀),
      wedgeAt (wedgeForm (degreeSum (B y)) (B y)) θ (⇑bW ∘ Fin.cast h) =
        wedgeAt (wedgeForm dB (B y)) θ (⇑bW ∘ Fin.cast hk.symm) := fun y θ h => by
    have key : ∀ m, m = degreeSum (B y) → ∀ h' : m + k = p₀,
        wedgeAt (wedgeForm m (B y)) θ (⇑bW ∘ Fin.cast h') =
          wedgeAt (wedgeForm (degreeSum (B y)) (B y)) θ (⇑bW ∘ Fin.cast h) := by
      rintro _ rfl h'
      rfl
    exact (key dB (hB y).symm hk.symm).symm
  set bK := Module.finBasis ℝ K
  choose c hc using fun y => exists_coefficients bK
    (baseProduct (wedgeForm dB (B y)) pr (⇑bW ∘ Fin.cast hk.symm))
  set G : (Fin k → Fin (finrank ℝ K)) → Y₁ → ℝ := fun i y =>
    fibreContraction k b₁ (A₁ y) (⇑bK ∘ i)
  have hterm : ∀ p : Y₁ × Y₂,
      wedgeValue ((B p.2).map (·.comp (ContinuousLinearMap.fst ℝ (K × Y₂) Y₁)) ++
        (A₁ p.1).map (·.comp ((pr.comp (ContinuousLinearMap.fst ℝ (K × Y₂) Y₁)).prod
          (ContinuousLinearMap.snd ℝ (K × Y₂) Y₁)))) u = ∑ i, c p.2 i * G i p.1 := fun p => by
    rw [← hc p.2]
    exact (wedgeValue_append_frame (B p.2) (A₁ p.1) pr (by rw [hB]; exact hk.symm) _ _).trans
      (hcast _ _ _)
  simp only [hterm]
  have hG : ∀ i, Integrable (G i) ν₁ ∧ ∫ y, G i y ∂ν₁ = 0 := fun i => by
    have hfun : G i = fun y => factorValue L₁ q flat
        (Fin.append (fun l => (bK (i l)).1) fun j => (b₁ j).1) 1 (x + y.1) := funext fun y => by
      simp only [G, hval]
      rw [fibreContraction_apply, show A₁ y = (L₁.map fun i =>
        (⟨q i, A i (x + y.1)⟩ : HomForm Z)).map (fun m : HomForm Z => m.comp ι₁) by
          rw [List.map_map]; rfl, wedgeValue_map_comp]
      refine congrArg _ (funext fun l => ?_)
      refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;> simp [ι₁]
    rw [hfun]
    exact hblock k (by omega) fun l => bK (i l)
  by_cases hint : Integrable (fun p : Y₁ × Y₂ => ∑ i, c p.2 i * G i p.1) (ν₁.prod ν₂)
  · rw [integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    show ∫ y₁, ∑ i, c y i * G i y₁ ∂ν₁ = 0
    rw [integral_finsetSum _ fun i _ => (hG i).1.const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hG i).2, mul_zero]
  · exact integral_undef hint

end Split

variable {X E V Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype V] {l : X →L[ℝ] ℝ} {e : X} {cls : V → Q}
  {z : (V → X) × E} {u v v₀ : V}

open Classical in
/-- The points on the seam which have collapsed with `v₀`. -/
def blockSet (l : X →L[ℝ] ℝ) (cls : V → Q) (z : (V → X) × E) (v₀ : V) : Finset V :=
  (seamSet l z).filter fun u => cls u = cls v₀ ∧ z.1 u = z.1 v₀

open Classical in
/-- The relative part supported on the block of `v₀`. -/
def blockRel (l : X →L[ℝ] ℝ) (e : X) (cls : V → Q) (z : (V → X) × E) (v₀ : V) :
    (V → X) × E →L[ℝ] (V → X) × E :=
  ((ContinuousLinearMap.inl ℝ (V → X) E).comp
    ((ContinuousLinearMap.pi fun v => if v ∈ blockSet l cls z v₀ then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => X) v else 0).comp
      (ContinuousLinearMap.fst ℝ (V → X) E))).comp (stratumRel l e cls z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_blockSet :
    u ∈ blockSet l cls z v₀ ↔ u ∈ seamSet l z ∧ cls u = cls v₀ ∧ z.1 u = z.1 v₀ := by
  simp [blockSet]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The root of the block lies in it. -/
theorem blockRoot_mem_blockSet (hv₀ : v₀ ∈ seamSet l z) :
    blockRoot cls z v₀ ∈ blockSet l cls z v₀ := by
  obtain ⟨hc, hp⟩ := cls_blockRoot (cls := cls) (z := z) v₀
  exact mem_blockSet.2 ⟨mem_seamSet.2 (hp ▸ mem_seamSet.1 hv₀), hc, hp⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The points of the block have one root. -/
theorem blockRoot_of_mem_blockSet (hu : u ∈ blockSet l cls z v₀) :
    blockRoot cls z u = blockRoot cls z v₀ :=
  blockRoot_congr (mem_blockSet.1 hu).2.1 (mem_blockSet.1 hu).2.2

open Classical in
theorem blockRel_apply (y : (V → X) × E) (v : V) :
    (blockRel l e cls z v₀ y).1 v =
      if v ∈ blockSet l cls z v₀ then (stratumRel l e cls z y).1 v else 0 := by
  split_ifs with h <;> simp [blockRel, h]

theorem blockRel_snd (y : (V → X) × E) : (blockRel l e cls z v₀ y).2 = 0 := by
  simp [blockRel]

/-- The points off the block are not read. -/
theorem blockRel_of_notMem (y : (V → X) × E) (hv : v ∉ blockSet l cls z v₀) :
    (blockRel l e cls z v₀ y).1 v = 0 := by
  rw [blockRel_apply, if_neg hv]

theorem blockRel_stratumRel (he : l e = 1) (y : (V → X) × E) :
    blockRel l e cls z v₀ (stratumRel l e cls z y) = blockRel l e cls z v₀ y := by
  simp [blockRel, stratumRel_stratumRel he]

theorem stratumRel_blockRel (he : l e = 1) (y : (V → X) × E) :
    stratumRel l e cls z (blockRel l e cls z v₀ y) = blockRel l e cls z v₀ y := by
  classical
  refine Prod.ext (funext fun v => ?_) (by simp only [stratumRel_snd, blockRel_snd])
  by_cases hv : v ∈ seamSet l z
  · rw [stratumRel_apply, if_pos hv]
    have hr : blockRoot cls z v ∈ blockSet l cls z v₀ ↔ v ∈ blockSet l cls z v₀ := by
      obtain ⟨hc, hp⟩ := cls_blockRoot (cls := cls) (z := z) v
      simp [mem_blockSet, mem_seamSet, hc, hp]
    by_cases hb : v ∈ blockSet l cls z v₀
    · rw [blockRel_apply, blockRel_apply, if_pos hb, if_pos (hr.2 hb)]
      conv_rhs => rw [← stratumRel_stratumRel he y, stratumRel_apply, if_pos hv]
    · rw [blockRel_of_notMem _ hb, blockRel_of_notMem _ (mt hr.1 hb)]
      simp
  · rw [stratumRel_of_notMem _ hv,
      blockRel_of_notMem _ fun hb => hv (mem_blockSet.1 hb).1]

theorem blockRel_blockRel (he : l e = 1) (y : (V → X) × E) :
    blockRel l e cls z v₀ (blockRel l e cls z v₀ y) = blockRel l e cls z v₀ y := by
  classical
  refine Prod.ext (funext fun v => ?_) (by simp only [blockRel_snd])
  rw [blockRel_apply, stratumRel_blockRel he]
  split_ifs with h
  · rfl
  · exact (blockRel_of_notMem y h).symm

/-- Heights in the block are read by its part. -/
theorem height_blockRel (he : l e = 1) (y : (V → X) × E) (hv : v ∈ blockSet l cls z v₀) :
    l ((blockRel l e cls z v₀ y).1 v) = l (y.1 v) := by
  rw [blockRel_apply, if_pos hv, height_stratumRel he y (mem_blockSet.1 hv).1]

/-- Differences in the block are read by its part. -/
theorem sub_blockRel (y : (V → X) × E) (hu : u ∈ blockSet l cls z v₀)
    (hv : v ∈ blockSet l cls z v₀) :
    (blockRel l e cls z v₀ y).1 u - (blockRel l e cls z v₀ y).1 v = y.1 u - y.1 v := by
  classical
  rw [blockRel_apply, blockRel_apply, if_pos hu, if_pos hv]
  rcases eq_or_ne u v with rfl | hne
  · simp
  · refine sub_stratumRel y (mem_collapsedPairs.2 ?_)
    obtain ⟨hu, hcu, hpu⟩ := mem_blockSet.1 hu
    obtain ⟨hv, hcv, hpv⟩ := mem_blockSet.1 hv
    exact ⟨hne, hu, hv, hcu.trans hcv.symm, hpu.trans hpv.symm⟩

open Classical in
/-- The differences of the points of the block to its root. -/
abbrev BlockDifferences (l : X →L[ℝ] ℝ) (cls : V → Q) (z : (V → X) × E) (v₀ : V) : Type _ :=
  ↥((blockSet l cls z v₀).erase (blockRoot cls z v₀)) → X

open Classical in
/-- The difference of a point to the root, zero at the root and off the block. -/
def differenceAt (d : BlockDifferences l cls z v₀) (v : V) : X :=
  if h : v ∈ (blockSet l cls z v₀).erase (blockRoot cls z v₀) then d ⟨v, h⟩ else 0

open Classical in
/-- **The coordinates of a block**: the height of the root and the differences to it. -/
def blockCoords (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z) :
    LinearMap.range (blockRel l e cls z v₀).toLinearMap ≃ₗ[ℝ]
      ℝ × BlockDifferences l cls z v₀ where
  toFun y := (l (y.1.1 (blockRoot cls z v₀)), fun v => y.1.1 v.1 - y.1.1 (blockRoot cls z v₀))
  map_add' y y' := Prod.ext (by simp) (funext fun v => by
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel)
  map_smul' c y := Prod.ext (by simp) (funext fun v => by simp [smul_sub])
  invFun p := ⟨(fun v => if v ∈ blockSet l cls z v₀ then differenceAt p.2 v + p.1 • e else 0, 0),
    (fun v => if v ∈ blockSet l cls z v₀ then differenceAt p.2 v + p.1 • e else 0, 0), by
      refine Prod.ext (funext fun v => ?_) (blockRel_snd _)
      show (blockRel l e cls z v₀ _).1 v = _
      rw [blockRel_apply]
      split_ifs with h
      · simp [stratumRel_apply, (mem_blockSet.1 h).1, blockRoot_of_mem_blockSet h, h,
          blockRoot_mem_blockSet hv₀, differenceAt, he]
      · simp [h]⟩
  left_inv y := by
    obtain ⟨_, w, rfl⟩ := y
    refine Subtype.ext (Prod.ext (funext fun v => ?_) (blockRel_snd w).symm)
    simp only [ContinuousLinearMap.coe_coe]
    have hr : (blockRel l e cls z v₀ w).1 (blockRoot cls z v₀) =
        l ((blockRel l e cls z v₀ w).1 (blockRoot cls z v₀)) • e := by
      have hb := blockRoot_mem_blockSet (cls := cls) hv₀
      rw [height_blockRel he w hb, blockRel_apply, if_pos hb, stratumRel_apply,
        if_pos (mem_blockSet.1 hb).1, blockRoot_of_mem_blockSet hb]
      abel
    split_ifs with h
    · rcases eq_or_ne v (blockRoot cls z v₀) with rfl | hv
      · simp [differenceAt, ← hr]
      · rw [differenceAt, dif_pos (Finset.mem_erase.2 ⟨hv, h⟩), ← hr, sub_add_cancel]
    · exact (blockRel_of_notMem w h).symm
  right_inv p := by
    refine Prod.ext ?_ (funext fun v => ?_)
    · simp [blockRoot_mem_blockSet hv₀, differenceAt, he]
    · simp [(Finset.mem_erase.1 v.2).2, blockRoot_mem_blockSet hv₀, differenceAt]

theorem blockCoords_symm_apply (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z)
    (p : ℝ × BlockDifferences l cls z v₀) (hv : v ∈ blockSet l cls z v₀) :
    ((blockCoords he hv₀).symm p).1.1 v = differenceAt p.2 v + p.1 • e := by
  simp [blockCoords, hv]

theorem apply_eq_blockCoords (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z)
    (y : LinearMap.range (blockRel l e cls z v₀).toLinearMap) (hv : v ∈ blockSet l cls z v₀) :
    y.1.1 v = differenceAt (blockCoords he hv₀ y).2 v + (blockCoords he hv₀ y).1 • e := by
  rw [← blockCoords_symm_apply he hv₀ _ hv, LinearEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

/-- **An involution of the space which keeps heights acts on a block**: on the differences, with
determinant a power of its own. -/
theorem exists_blockReflection (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z) (O : X →L[ℝ] X)
    (hO : ∀ x, O (O x) = x) (hOl : ∀ x, l (O x) = l x) :
    ∃ T : LinearMap.range (blockRel l e cls z v₀).toLinearMap ≃L[ℝ]
        LinearMap.range (blockRel l e cls z v₀).toLinearMap,
      (∀ y, ∀ u ∈ blockSet l cls z v₀, ∀ v ∈ blockSet l cls z v₀,
        (T y).1.1 u - (T y).1.1 v = O (y.1.1 u - y.1.1 v)) ∧
      (∀ y, ∀ v ∈ blockSet l cls z v₀, l ((T y).1.1 v) = l (y.1.1 v)) ∧
      LinearMap.det (T : LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ]
          LinearMap.range (blockRel l e cls z v₀).toLinearMap).toLinearMap =
        LinearMap.det O.toLinearMap ^ ((blockSet l cls z v₀).card - 1) := by
  classical
  set C := blockCoords (cls := cls) he hv₀
  let M : BlockDifferences l cls z v₀ ≃ₗ[ℝ] BlockDifferences l cls z v₀ :=
    LinearEquiv.piCongrRight fun _ => LinearEquiv.ofInvolutive O.toLinearMap hO
  let T := (C.trans (((LinearEquiv.refl ℝ ℝ).prodCongr M).trans C.symm)).toContinuousLinearEquiv
  have hd : ∀ y u, u ∈ blockSet l cls z v₀ →
      (T y).1.1 u = O (differenceAt (C y).2 u) + (C y).1 • e := fun y u hu => by
    show (C.symm ((C y).1, M (C y).2)).1.1 u = _
    rw [blockCoords_symm_apply he hv₀ _ hu]
    by_cases h : u ∈ (blockSet l cls z v₀).erase (blockRoot cls z v₀)
    · simp only [differenceAt, dif_pos h]
      rfl
    · simp only [differenceAt, dif_neg h, map_zero]
  refine ⟨T, fun y u hu v hv => ?_, fun y v hv => ?_, ?_⟩
  · rw [hd y u hu, hd y v hv, apply_eq_blockCoords he hv₀ y hu, apply_eq_blockCoords he hv₀ y hv]
    simp only [add_sub_add_right_eq_sub, map_sub, C]
  · rw [hd y v hv, apply_eq_blockCoords he hv₀ y hv]
    simp [hOl, C]
  · have hT : (T : LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ]
        LinearMap.range (blockRel l e cls z v₀).toLinearMap).toLinearMap = C.symm.toLinearMap ∘ₗ
        (LinearMap.id.prodMap (LinearMap.pi fun v => O.toLinearMap ∘ₗ LinearMap.proj v)) ∘ₗ
          C.toLinearMap := rfl
    rw [hT]
    refine (LinearMap.det_conj _ C.symm).trans ?_
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_pi, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (blockRoot_mem_blockSet hv₀)]

omit [FiniteDimensional ℝ E] in
/-- **A bilinear map to the horizontal vectors shears a block**: it changes the differences and
no height. -/
theorem exists_blockShear (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (S : X →L[ℝ] B →L[ℝ] X)
    (hS : ∀ d c, l (S d c) = 0) :
    ∃ Γ : LinearMap.range (blockRel l e cls z v₀).toLinearMap →
        B →L[ℝ] LinearMap.range (blockRel l e cls z v₀).toLinearMap,
      ∀ y c, ∀ u ∈ blockSet l cls z v₀, l ((Γ y c).1.1 u) = 0 ∧
        ∀ v ∈ blockSet l cls z v₀,
          (Γ y c).1.1 u - (Γ y c).1.1 v = S (y.1.1 u - y.1.1 v) c := by
  classical
  set C := blockCoords (cls := cls) he hv₀
  refine ⟨fun y => C.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((0 : B →L[ℝ] ℝ).prod (ContinuousLinearMap.pi fun v => S ((C y).2 v))),
    fun y c u hu => ?_⟩
  have hd : ∀ u, u ∈ blockSet l cls z v₀ →
      (C.symm ((0 : ℝ), fun v => S ((C y).2 v) c)).1.1 u = S (differenceAt (C y).2 u) c :=
    fun u hu => by
    rw [blockCoords_symm_apply he hv₀ _ hu]
    by_cases h : u ∈ (blockSet l cls z v₀).erase (blockRoot cls z v₀)
    · simp only [differenceAt, dif_pos h, zero_smul, add_zero]
    · simp only [differenceAt, dif_neg h, zero_smul, add_zero, map_zero,
        zero_apply]
  refine ⟨?_, fun v hv => ?_⟩
  · show l ((C.symm ((0 : ℝ), fun v => S ((C y).2 v) c)).1.1 u) = 0
    rw [hd u hu, hS]
  · show (C.symm ((0 : ℝ), fun v => S ((C y).2 v) c)).1.1 u -
      (C.symm ((0 : ℝ), fun v => S ((C y).2 v) c)).1.1 v = _
    rw [hd u hu, hd v hv, apply_eq_blockCoords he hv₀ y hu, apply_eq_blockCoords he hv₀ y hv,
      add_sub_add_right_eq_sub, map_sub]
    rfl

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] {N d : ℕ}

/-- **A product over a stratum integrates to zero** if the factors of one block do: those of `L₁`
read the block only and those of `L₂` the other points only. -/
theorem integral_factorValue_eq_zero_of_block (he : l e = 1) (cls : V → Q) (z : (V → X) × E)
    (v₀ : V) (ν : Measure (LinearMap.range (stratumRel l e cls z).toLinearMap))
    [ν.IsAddHaarMeasure]
    (ν₁ : Measure (LinearMap.range (blockRel l e cls z v₀).toLinearMap)) [ν₁.IsAddHaarMeasure]
    (b : Basis (Fin N) ℝ ((V → X) × E))
    (b₁ : Basis (Fin d) ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap))
    {ι : Type} {L L₁ L₂ : List ι} (hperm : L.Perm (L₁ ++ L₂)) (q : ι → ℕ)
    (flat : ∀ i, ℝ → (V → X) × E → (((V → X) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ)
    (x : (V → X) × E)
    (h₁ : ∀ i ∈ L₁, ∀ y ∈ LinearMap.range (stratumRel l e cls z).toLinearMap,
      (flat i 1 (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ) =
        ((flat i 1 (x + blockRel l e cls z v₀ y)).compContinuousLinearMap
          (ContinuousLinearMap.inl ℝ _ ℝ)).compContinuousLinearMap
            (ContinuousLinearMap.id ℝ _ - stratumRel l e cls z + blockRel l e cls z v₀))
    (h₂ : ∀ i ∈ L₂, ∀ y ∈ LinearMap.range (stratumRel l e cls z).toLinearMap,
      (flat i 1 (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ) =
        ((flat i 1 (x + (stratumRel l e cls z y - blockRel l e cls z v₀ y))
          ).compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ)).compContinuousLinearMap
            (ContinuousLinearMap.id ℝ _ - blockRel l e cls z v₀))
    (hblock : ∀ k, (L₁.map q).sum = k + d →
      ∀ c : Fin k → LinearMap.ker (stratumRel l e cls z).toLinearMap,
        Integrable (fun y => factorValue L₁ q flat
          (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1)) ν₁ ∧
        ∫ y, factorValue L₁ q flat
          (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1) ∂ν₁ = 0) :
    ∫ y, factorValue L q flat b 1 (x + y.1) ∂ν = 0 :=
  integral_factorValue_eq_zero_of_split (stratumRel_stratumRel he) (blockRel_blockRel he)
    (stratumRel_blockRel he) (blockRel_stratumRel he) ν ν₁ b b₁ hperm q flat x h₁ h₂ hblock

end QuantisationTheory.BVBFV.ClusterLimit

end
