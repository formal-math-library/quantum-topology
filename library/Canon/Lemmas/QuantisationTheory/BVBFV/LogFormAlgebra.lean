/-
Operations on forms with logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Blowup
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.AmbientForm
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Operations on forms with logarithmic corners

Forms on configurations of a closed manifold which are smooth at distinct points and extend to
the compactified configurations up to logarithms are closed under sums, multiples and products,
pull back along injections of index sets of points, and contain the smooth forms of one point.

## Main definitions

* `QuantisationTheory.BVBFV.pointsPullback`: the pull-back along a map of index sets.
* `QuantisationTheory.BVBFV.pointForm`: a form of the manifold at one of the points.

## Main results

* `QuantisationTheory.BVBFV.IsLogForm.add`, `QuantisationTheory.BVBFV.IsLogForm.smul`
* `QuantisationTheory.BVBFV.IsLogForm.wedge`
* `QuantisationTheory.BVBFV.IsLogForm.pointsPullback`
* `QuantisationTheory.BVBFV.isLogForm_pointForm`
-/

open Module Set Function Filter Manifold
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m l q r D : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The pull-back of a form on configurations of `m` points to configurations of `l` points along
a map of the numbers of the points. -/
def pointsPullback (φ : Fin m → Fin l)
    (γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) (y : Fin l → N) :
    (Fin l → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ :=
  (γ (y ∘ φ)).compContinuousLinearMap
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i))

/-- A form `α` of the manifold at the point with number `i`. -/
def pointForm (i : Fin m) (α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) (y : Fin m → N) :
    (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α (y i)).compContinuousLinearMap
    (ContinuousLinearMap.proj i)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The positions relative to the mean of a cluster, after forgetting points. -/
theorem centredPositions_comp {φ : Fin m → Fin l} (hφ : Injective φ)
    (x : Fin l → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m)) (i : Fin m) :
    centredPositions (x ∘ φ) S i = centredPositions x (S.map ⟨φ, hφ⟩) (φ i) := by
  simp only [centredPositions, Embedding.coeFn_mk, Finset.card_map,
    Finset.sum_map, comp_apply]
  congr 1
  simp

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The scale of a cluster, after forgetting points. -/
theorem clusterScale_comp {φ : Fin m → Fin l} (hφ : Injective φ)
    (x : Fin l → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m)) :
    clusterScale (x ∘ φ) S = clusterScale x (S.map ⟨φ, hφ⟩) := by
  simp only [clusterScale, centredPositions_comp hφ]
  congr 1
  refine Finset.sum_bij_ne_zero (fun i _ _ => φ i) (fun i _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => hφ h) (fun j _ hj => ?_) fun i _ _ => rfl
  by_cases hm : j ∈ S.map ⟨φ, hφ⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hm
    exact ⟨i, Finset.mem_univ _, hj, rfl⟩
  · exact absurd (by simp [centredPositions, hm]) hj

/-- The projection of the blow-up spaces which forgets points. -/
def forgetPoints (φ : Fin m → Fin l) : BlowupSpace D l →L[ℝ] BlowupSpace D m :=
  ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.pi fun S : Finset (Fin m) => ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => EuclideanSpace ℝ (Fin D)) (φ i)).comp
        (ContinuousLinearMap.proj (S.image φ))).comp (ContinuousLinearMap.snd ℝ _ _))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- Forgetting points commutes with the blow-up maps. -/
theorem forgetPoints_blowupMap {φ : Fin m → Fin l} (hφ : Injective φ)
    (x : Fin l → EuclideanSpace ℝ (Fin D)) :
    forgetPoints φ (blowupMap x) = blowupMap (x ∘ φ) := by
  refine Prod.ext rfl (funext fun S => funext fun i => ?_)
  show (clusterScale x (S.image φ))⁻¹ • centredPositions x (S.image φ) (φ i) =
    (clusterScale (x ∘ φ) S)⁻¹ • centredPositions (x ∘ φ) S i
  rw [clusterScale_comp hφ, centredPositions_comp hφ, Finset.map_eq_image]
  rfl

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- A monomial in the logarithms of the scales, after forgetting points. -/
theorem exists_logarithmicMonomial_comp {φ : Fin m → Fin l} (hφ : Injective φ)
    (p : Finset (Fin m) → ℕ) :
    ∃ p' : Finset (Fin l) → ℕ, ∀ x : Fin l → EuclideanSpace ℝ (Fin D),
      logarithmicMonomial (x ∘ φ) p = logarithmicMonomial x p' := by
  classical
  let g : Finset (Fin m) ↪ Finset (Fin l) :=
    ⟨Finset.map ⟨φ, hφ⟩, Finset.map_injective _⟩
  refine ⟨Function.extend g p 0, fun x => ?_⟩
  rw [logarithmicMonomial, logarithmicMonomial]
  refine Finset.prod_bij_ne_one (fun S _ _ => g S) (fun S hS _ => ?_)
    (fun S _ _ T _ _ h => g.injective h) (fun T hT hne => ?_) fun S _ _ => ?_
  · simpa [g] using hS
  · by_cases hr : ∃ S, g S = T
    · obtain ⟨S, rfl⟩ := hr
      have hval : Real.log (clusterScale x (g S)) ^ Function.extend g p 0 (g S) =
          Real.log (clusterScale (x ∘ φ) S) ^ p S := by
        rw [g.injective.extend_apply, clusterScale_comp hφ]
        rfl
      exact ⟨S, by simpa [g] using hT, hval ▸ hne, rfl⟩
    · exact absurd (by rw [Function.extend_apply' _ _ _ hr]; rfl) hne
  · show _ = Real.log (clusterScale x (g S)) ^ Function.extend g p 0 (g S)
    rw [g.injective.extend_apply, clusterScale_comp hφ]
    rfl

/-- A product of monomials in the logarithms is one. -/
theorem logarithmicMonomial_mul (x : Fin m → EuclideanSpace ℝ (Fin D))
    (p p' : Finset (Fin m) → ℕ) :
    logarithmicMonomial x p * logarithmicMonomial x p' = logarithmicMonomial x (p + p') := by
  simp only [logarithmicMonomial, ← Finset.prod_mul_distrib, ← pow_add]
  rfl

variable [IsManifold (𝓡 n) ∞ N]

/-- Sums of forms with logarithmic corners have them. -/
theorem IsLogForm.add {γ δ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (hδ : IsLogForm δ) : IsLogForm (γ + δ) := by
  refine ⟨fun c => ((hγ.1 c).add (hδ.1 c)).congr fun u _ =>
    ContinuousAlternatingMap.ext fun _ => rfl, fun D ε h₁ h₂ h₃ => ?_⟩
  obtain ⟨J, p, Θ, hΘ, hv⟩ := hγ.2 D ε h₁ h₂ h₃
  obtain ⟨K, p', Θ', hΘ', hv'⟩ := hδ.2 D ε h₁ h₂ h₃
  refine ⟨J + K, Fin.addCases p p', Fin.addCases Θ Θ', fun j => ?_, fun y hy w => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hΘ, hΘ']
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    exact congrArg₂ (· + ·) (hv y hy w) (hv' y hy w)

/-- The zero form has logarithmic corners. -/
theorem isLogForm_zero :
    IsLogForm (0 : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) :=
  ⟨fun _ => (contDiffOn_const (c := 0)).congr fun _ _ =>
    ContinuousAlternatingMap.ext fun _ => rfl,
    fun _ _ _ _ _ => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun _ _ _ => by simp⟩⟩

/-- Multiples of forms with logarithmic corners have them. -/
theorem IsLogForm.smul {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (c : ℝ) : IsLogForm (c • γ) := by
  refine ⟨fun e => ((hγ.1 e).const_smul c).congr fun u _ =>
    ContinuousAlternatingMap.ext fun _ => rfl, fun D ε h₁ h₂ h₃ => ?_⟩
  obtain ⟨J, p, Θ, hΘ, hv⟩ := hγ.2 D ε h₁ h₂ h₃
  refine ⟨J, p, fun j => c • Θ j, fun j => (hΘ j).const_smul c, fun y hy w => ?_⟩
  show c * γ y w = _
  rw [hv y hy w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- A finite sum of forms with logarithmic corners has them. -/
theorem isLogForm_sum {α : Type*} (s : Finset α)
    {γ : α → (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ a ∈ s, IsLogForm (γ a)) : IsLogForm (∑ a ∈ s, γ a) :=
  Finset.sum_induction γ IsLogForm (fun _ _ => IsLogForm.add) isLogForm_zero h

/-- **Products of forms with logarithmic corners have them.** -/
theorem IsLogForm.wedge {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ}
    {δ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (hδ : IsLogForm δ) :
    IsLogForm fun y => Manifold.wedgeAt (γ y) (δ y) := by
  refine ⟨fun c => ?_, fun D ε h₁ h₂ h₃ => ?_⟩
  · obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ)
      (E := Fin m → EuclideanSpace ℝ (Fin n)) (p := q) (q := r)
    refine ((B.contDiff.comp_contDiffOn (hγ.1 c)).clm_apply (hδ.1 c)).congr fun u _ => ?_
    show _ = B _ _
    rw [hB, Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap]
  obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ)
    (E := BlowupSpace D m) (p := q) (q := r)
  obtain ⟨J, p, Θ, hΘ, hv⟩ := hγ.2 D ε h₁ h₂ h₃
  obtain ⟨K, p', Θ', hΘ', hv'⟩ := hδ.2 D ε h₁ h₂ h₃
  let e := (finProdFinEquiv (m := J) (n := K)).symm
  refine ⟨J * K, fun j => p (e j).1 + p' (e j).2,
    fun j z => Manifold.wedgeAt (Θ (e j).1 z) (Θ' (e j).2 z), fun j => ?_, fun y hy w => ?_⟩
  · have h := (B.contDiff.comp (hΘ (e j).1)).clm_apply (hΘ' (e j).2)
    simp only [comp_apply, hB] at h
    exact h
  · set x := ε ∘ y
    let T : (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] BlowupSpace D m :=
      (fderiv ℝ blowupMap x).comp (ContinuousLinearMap.pi fun i =>
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) from
          mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i)).comp (ContinuousLinearMap.proj i))
    have eγ : γ y = ∑ j, logarithmicMonomial x (p j) •
        (Θ j (blowupMap x)).compContinuousLinearMap T := by
      ext v
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      exact hv y hy v
    have eδ : δ y = ∑ j, logarithmicMonomial x (p' j) •
        (Θ' j (blowupMap x)).compContinuousLinearMap T := by
      ext v
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      exact hv' y hy v
    obtain ⟨B', hB'⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ)
      (E := Fin m → EuclideanSpace ℝ (Fin n)) (p := q) (q := r)
    have hw : Manifold.wedgeAt (γ y) (δ y) = ∑ ab : Fin J × Fin K,
        logarithmicMonomial x (p ab.1 + p' ab.2) •
          (Manifold.wedgeAt (Θ ab.1 (blowupMap x))
            (Θ' ab.2 (blowupMap x))).compContinuousLinearMap T := by
      rw [← hB', eγ, eδ, Fintype.sum_prod_type]
      simp only [map_sum, sum_apply, map_smul, _root_.smul_apply, hB',
        Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_smul, ← logarithmicMonomial_mul, mul_comm]
    show Manifold.wedgeAt (γ y) (δ y) w = _
    rw [hw, ← e.symm.sum_comp, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [Equiv.apply_symm_apply]
    rfl

/-- **Forms with logarithmic corners pull back along injections of the numbers of the points.** -/
theorem IsLogForm.pointsPullback {φ : Fin m → Fin l} (hφ : Injective φ)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    IsLogForm (pointsPullback φ γ) := by
  let R : (Fin l → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)
  refine ⟨fun c => ?_, fun D ε h₁ h₂ h₃ => ?_⟩
  · refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM R :
      ((Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp_contDiffOn
        ((hγ.1 (c ∘ φ)).comp R.contDiff.contDiffOn fun u hu => ⟨fun i => hu.1 (φ i),
          hu.2.comp hφ⟩)).congr fun u _ => ?_
    exact ContinuousAlternatingMap.ext fun _ => rfl
  obtain ⟨J, p, Θ, hΘ, hv⟩ := hγ.2 D ε h₁ h₂ h₃
  choose p' hp' using fun j => exists_logarithmicMonomial_comp (D := D) hφ (p j)
  refine ⟨J, p', fun j z => (Θ j (forgetPoints φ z)).compContinuousLinearMap (forgetPoints φ),
    fun j => ?_, fun y hy w => ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (forgetPoints φ) :
      (BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp
        ((hΘ j).comp (forgetPoints φ).contDiff)
  · have hx : Injective (ε ∘ y) := h₂.injective.comp hy
    have hxφ : Injective ((ε ∘ y) ∘ φ) := hx.comp hφ
    let P : (Fin l → EuclideanSpace ℝ (Fin D)) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin D) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)
    have hd : (forgetPoints φ).comp (fderiv ℝ blowupMap (ε ∘ y)) =
        (fderiv ℝ blowupMap ((ε ∘ y) ∘ φ)).comp P := by
      have h1 := (forgetPoints (D := D) φ).hasFDerivAt.comp (ε ∘ y)
        ((contDiffAt_blowupMap hx).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((contDiffAt_blowupMap hxφ).differentiableAt (by simp)).hasFDerivAt.comp (ε ∘ y)
        (P.hasFDerivAt (x := ε ∘ y))
      rw [show (⇑(forgetPoints φ) ∘ blowupMap : (Fin l → EuclideanSpace ℝ (Fin D)) → _) =
        blowupMap ∘ ⇑P from funext (forgetPoints_blowupMap hφ)] at h1
      exact h1.unique h2
    show γ (y ∘ φ) (fun a i => w a (φ i)) = _
    refine (hv (y ∘ φ) (hy.comp hφ) fun a i => w a (φ i)).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine congrArg₂ (· * ·) (hp' j (ε ∘ y)) ?_
    show Θ j (blowupMap ((ε ∘ y) ∘ φ)) _ = Θ j (forgetPoints φ (blowupMap (ε ∘ y))) _
    rw [forgetPoints_blowupMap hφ]
    exact congrArg _ (funext fun a => (congrArg (fun T => T fun i => (show EuclideanSpace ℝ (Fin D)
      from mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i) (w a i))) hd).symm)

variable [T2Space N] [CompactSpace N]

/-- **A smooth form of one point is smooth on the compactified configurations.** -/
theorem isSmoothOnCompactification_pointForm (i : Fin m)
    {α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    IsSmoothOnCompactification (pointForm i α) := by
  intro D ε hε hemb hinj
  obtain ⟨Θ, hΘ, h⟩ := exists_ambientForm hε hemb.injective hinj hα
  let L : BlowupSpace D m →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  refine ⟨fun z => (Θ (L z)).compContinuousLinearMap L,
    (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
      (EuclideanSpace ℝ (Fin D) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp (hΘ.comp L.contDiff),
    fun y hy w => (h (y i) fun a => w a i).trans (congrArg (Θ (ε (y i))) (funext fun a => ?_))⟩
  have hL := (L.hasFDerivAt.comp (ε ∘ y) ((contDiffAt_blowupMap
    (hemb.injective.comp hy)).differentiableAt (by simp)).hasFDerivAt).unique
      (hasFDerivAt_apply i (ε ∘ y))
  exact (congrArg (fun T => T fun i => (show EuclideanSpace ℝ (Fin D) from
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i) (w a i))) hL).symm

/-- **A smooth form of one point is a form with logarithmic corners.** -/
theorem isLogForm_pointForm (i : Fin m) {α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 n) α) : IsLogForm (pointForm i α) := by
  suffices h : IsLogForm (pointForm (0 : Fin 1) α) by
    exact h.pointsPullback (φ := fun _ => i) (injective_of_subsingleton _)
  refine ⟨fun c => ?_, fun D ε hε hemb hinj => ?_⟩
  · refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => EuclideanSpace ℝ (Fin n)) 0) :
        (EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp_contDiffOn
          ((hα (c 0)).comp (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) (0 : Fin 1)).contDiffOn
            fun u hu => hu.1 0)).congr fun u _ => ?_
    exact ContinuousAlternatingMap.ext fun _ => rfl
  obtain ⟨Θ, hΘ, hv⟩ := isSmoothOnCompactification_pointForm (0 : Fin 1) hα D ε hε hemb hinj
  refine ⟨1, fun _ => 0, fun _ => Θ, fun _ => hΘ, fun y hy w => ?_⟩
  rw [Fin.sum_univ_one, show logarithmicMonomial (ε ∘ y) 0 = 1 from
    Finset.prod_eq_one fun _ _ => pow_zero _, one_mul]
  exact hv y hy w

end QuantisationTheory.BVBFV

end
