/-
Closed forms on a product of closed manifolds are detected by their periods on products.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ClosedFinite
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Periods on products

Let `X` and `Y` be compact oriented manifolds without boundary.  A closed form `η` on `X × Y`
whose integrals against all the `pr₁*θ ∧ pr₂*φ`, for closed forms `θ` and `φ`, vanish is exact.
The proof is a Mayer-Vietoris induction over the compact subsets of `X`: over the preimage of a
box the form is pulled back from `Y` up to an exact one, and on a union the difference of the
primitives is corrected by external products with the dual families of `Y`.

## Main results

* `Manifold.LocalCohomology.mem_coboundariesOn_of_periods_eq_zero`
* `Manifold.LocalCohomology.exists_externalSpan_sub_mem_coboundariesOn`: Künneth.
* `Manifold.LocalCohomology.indicator_mem_coboundariesOn_of_periods_eq_zero`: the same on a
  product of open and closed parts.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {a b : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin a)) X] [IsManifold (𝓡 a) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin b)) Y] [IsManifold (𝓡 b) ∞ Y]
  (oX : Orientation (𝓡 a) X) (oY : Orientation (𝓡 b) Y)

/-- The dimension of the product. -/
theorem finrank_prod_euclideanSpace :
    finrank ℝ (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) = a + b := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- All integrals of a form against external products of a closed form with compact support in
`U` and a closed form vanish. -/
def HasZeroPeriods (U : Set X) {r : ℕ}
    (η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ) : Prop :=
  ∀ i j, r + (i + j) = a + b → ∀ θ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted U i,
    ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j,
      pairing (oX.prod oY) η (externalWedge θ φ) = 0

/-- Near `K`, after shrinking, closed forms with zero periods are exact over the factor. -/
def IsPeriodDetermined (K : Set X) : Prop :=
  ∀ (r : ℕ) (U : Set X), IsOpen U → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
    ∀ η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted (U ×ˢ (univ : Set Y)) r,
      HasZeroPeriods oX oY U η → η ∈ coboundariesOn unrestricted (V ×ˢ univ) r

/-- A set with period determined sets arbitrarily close above it is period determined. -/
theorem isPeriodDetermined_of_forall_exists_between {K : Set X}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ IsPeriodDetermined oX oY K') :
    IsPeriodDetermined oX oY K := fun r U hU hKU => by
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨V, hV, hK'V, hVU, hI⟩ := hK' r U hU hK'U
  exact ⟨V, hV, hKK'.trans hK'V, hVU, hI⟩

/-- The empty set is period determined. -/
theorem isPeriodDetermined_empty : IsPeriodDetermined oX oY (∅ : Set X) := by
  refine fun r U _ _ => ⟨∅, isOpen_empty, subset_rfl, empty_subset U, fun η _ _ => ?_⟩
  cases r with
  | zero => exact fun z hz => hz.1.elim
  | succ l => exact ⟨0, Submodule.zero_mem _, fun z hz => hz.1.elim⟩

/-- An external product with an exact second factor pairs to zero with a closed form. -/
theorem pairing_externalWedge_coboundary {l i j : ℕ} (hdim : l + (i + j) = a + b) {W : Set X}
    (hW : IsOpen W) {δ : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ}
    (hδ : δ ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted (W ×ˢ (univ : Set Y)) l)
    {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted W i)
    {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ coboundariesOn (I := 𝓡 b) unrestricted univ j) :
    pairing (oX.prod oY) δ (externalWedge θ φ) = 0 := by
  have hdim' := hdim.trans finrank_prod_euclideanSpace.symm
  cases j with
  | zero =>
    rw [show φ = (0 : ℝ) • φ from funext fun y => by
      show φ y = (0 : ℝ) • φ y
      rw [hφ y (mem_univ y), smul_zero], externalWedge_smul_right,
      pairing_smul_right _ hdim', zero_smul]
  | succ j' =>
    obtain ⟨β, hβ, hβd⟩ := hφ
    have hβs : IsSmoothForm (𝓡 b) β :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hβ y (mem_univ y)).1
    have hθs : IsSmoothForm (𝓡 a) θ :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ.1.1 x (mem_univ x)).1
    have hd := extDeriv_externalWedge hθs hβs
    rw [show Manifold.extDeriv (𝓡 a) θ = 0 from funext fun x => hθ.2.2 x (mem_univ x),
      externalWedge_zero_left, show Manifold.extDeriv (𝓡 b) β = φ from
        funext fun y => hβd y (mem_univ y)] at hd
    have hkey : externalWedge θ φ = (-1 : ℝ) ^ i •
        Manifold.extDeriv ((𝓡 a).prod (𝓡 b)) (externalWedge θ β) := by
      rw [hd, ← zero_smul ℝ (0 : (z : X × Y) →
        TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin (i + 1 + j')]→L[ℝ] ℝ), castForm_smul, zero_smul,
        zero_add, smul_smul, ← mul_pow]
      simp
    rw [hkey, pairing_smul_right _ hdim']
    exact smul_eq_zero_of_right _ (pairing_coboundary_eq_zero
      (isStokesPair_unrestricted (oX.prod oY)) hdim' (hW.prod isOpen_univ) hδ
      ⟨_, externalWedge_mem_compactFormsIn hθ.1 hβs, fun _ => rfl⟩)

open Classical in
/-- The preimage of a closed box of a chart is period determined. -/
theorem isPeriodDetermined_closedBox {c : X} {lo hi : Fin a → ℝ}
    (hsub : closedBox lo hi ⊆ (extChartAt (𝓡 a) c).target) :
    IsPeriodDetermined oX oY ((extChartAt (𝓡 a) c).symm '' closedBox lo hi) := by
  rcases (closedBox lo hi).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · rw [he, image_empty]
    exact isPeriodDetermined_empty oX oY
  intro r U hU hCU
  obtain ⟨G, V, hG, hV, hCV, hVU, hGU, hG0, hG1⟩ := exists_contraction (I := 𝓡 a)
    (isCompact_closedBox lo hi) (convex_closedBox lo hi) hz₀ hsub hU hCU
  refine ⟨V, hV, hCV, hVU, fun η hη hper => ?_⟩
  set x₀ := (extChartAt (𝓡 a) c).symm z₀
  have hx₀ : x₀ ∈ V := hCV (mem_image_of_mem _ hz₀)
  set G' : (X × Y) × ℝ → X × Y := fun z => (G (z.1.1, z.2), z.1.2)
  have hG' : ContMDiff (((𝓡 a).prod (𝓡 b)).prod 𝓘(ℝ)) ((𝓡 a).prod (𝓡 b)) ∞ G' :=
    (hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  have hex := pullback_sub_mem_exactForms hη hG' fun z => ⟨hGU _, trivial⟩
  have hι : ContMDiff (𝓡 b) ((𝓡 a).prod (𝓡 b)) ∞ (fun y : Y => (x₀, y)) :=
    contMDiff_const.prodMk contMDiff_id
  set φ₀ := pullback (𝓡 b) ((𝓡 a).prod (𝓡 b)) (fun y : Y => (x₀, y)) η
  obtain ⟨hφs, hφd⟩ := isSmoothForm_pullback_of_mapsTo hη hι fun y => ⟨hVU hx₀, trivial⟩
  set P := pullback ((𝓡 a).prod (𝓡 b)) (𝓡 b) (Prod.snd : X × Y → Y) φ₀
  have h1 : pullback ((𝓡 a).prod (𝓡 b)) ((𝓡 a).prod (𝓡 b)) (fun w => G' (w, 1)) η = P := by
    rw [show (fun w => G' (w, 1)) = (fun y : Y => (x₀, y)) ∘ Prod.snd from
      funext fun w => by simp [G', hG1, x₀]]
    exact pullback_comp (hι.mdifferentiable (by simp)) mdifferentiable_snd η
  rw [h1] at hex
  have h0 : ∀ z ∈ V ×ˢ (univ : Set Y),
      pullback ((𝓡 a).prod (𝓡 b)) ((𝓡 a).prod (𝓡 b)) (fun w => G' (w, 0)) η z = η z := fun z hz =>
    pullback_apply_of_eventuallyEq_id (f := fun w => G' (w, 0))
      (eventually_of_mem ((hV.prod isOpen_univ).mem_nhds hz)
        fun w hw => Prod.ext (hG0 w.1 hw.1) rfl) η
  have hηP : η - P ∈ coboundariesOn unrestricted (V ×ˢ (univ : Set Y)) r := by
    cases r with
    | zero =>
      intro z hz
      have h := congrFun ((Submodule.mem_bot ℝ).1 hex) z
      rw [Pi.sub_apply, h0 z hz] at h
      exact h
    | succ l =>
      obtain ⟨α, hα, hαd⟩ := mem_coboundariesOn_of_mem_exactForms hex (V ×ˢ (univ : Set Y))
      exact ⟨α, hα, fun z hz => (hαd z hz).trans (congrArg (· - P z) (h0 z hz))⟩
  have hPs : IsSmoothForm ((𝓡 a).prod (𝓡 b)) P := hφs.pullback contMDiff_snd
  have hφ : φ₀ ∈ cocyclesOn (I := 𝓡 b) unrestricted univ r :=
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hφs _, fun y _ => congrFun hφd y⟩
  have hφex : φ₀ ∈ coboundariesOn (I := 𝓡 b) unrestricted univ r := by
    by_cases hr : r ≤ b
    swap
    · rw [show φ₀ = 0 from funext fun y => eq_zero_of_finrank_lt (by simp; omega) _]
      exact Submodule.zero_mem _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    refine mem_coboundariesOn_of_pairing_eq_zero (q := j)
      (isDualityDetermined_of_isCompact (o := oY) isCompact_univ)
      finrank_euclideanSpace_fin.symm hφ fun φ hφ' => ?_
    obtain ⟨θ₀, hθ₀, hθ₀i⟩ := exists_compactCocycle_integral_ne_zero_closed (o := oX) hV hx₀
    have hdim : r + (a + j) = finrank ℝ
        (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (r + j))) := by
      rw [finrank_prod_euclideanSpace]; omega
    have hW := externalWedge_mem_compactCocyclesIn hθ₀ hφ'
    have hψ : ContinuousInCharts (𝓡 (r + j)) (wedgeForms φ₀ φ) :=
      (WedgeAlgebra.isSmoothForm_wedgeForms hφs (isSmoothForm_of_forall_contDiffWithinAt fun y =>
        (hφ'.1 y (mem_univ y)).1)).continuousInCharts
    have h := pairing_eq_zero_of_mem_coboundariesOn
      (isStokesPair_unrestricted (oX.prod oY)) hdim (hV.prod isOpen_univ) hηP hW
    rw [pairing_sub_left (oX.prod oY) hdim (hV.prod isOpen_univ)
      (smoothFormsOn_anti (prod_mono hVU subset_rfl) r hη.1)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hPs _) hW.1,
      hper a j (by omega) θ₀ (compactCocyclesIn_mono hVU a hθ₀) φ hφ', zero_sub, neg_eq_zero,
      pairing_pullback_snd oX oY finrank_euclideanSpace_fin.symm
        finrank_euclideanSpace_fin.symm
        (isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ₀.1.1 x (mem_univ x)).1) hψ] at h
    simpa [hθ₀i] using h
  rw [show η = (η - P) + P by abel]
  refine Submodule.add_mem _ hηP ?_
  cases r with
  | zero =>
    intro z _
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hφex z.2 (mem_univ _)]
    rfl
  | succ l =>
    obtain ⟨β, hβ, hβd⟩ := hφex
    have hβs : IsSmoothForm (𝓡 b) β :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hβ y (mem_univ y)).1
    refine ⟨pullback ((𝓡 a).prod (𝓡 b)) (𝓡 b) (Prod.snd : X × Y → Y) β,
      IsSmoothForm.mem_smoothFormsOn_unrestricted (hβs.pullback contMDiff_snd) _, fun z _ => ?_⟩
    rw [extDeriv_pullback hβs contMDiff_snd,
      show Manifold.extDeriv (𝓡 b) β = φ₀ from funext fun y => hβd y (mem_univ y)]

omit [CompactSpace Y] in
/-- The span of the external products, of total degree `l`, of forms closed on `U` and closed
forms on the second factor. -/
def externalSpan (U : Set X) (l : ℕ) :
    Submodule ℝ ((z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ) :=
  Submodule.span ℝ {T | ∃ (p q : ℕ) (h : p + q = l)
    (A : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin p]→L[ℝ] ℝ)
    (ψ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin q]→L[ℝ] ℝ),
    A ∈ cocyclesOn (I := 𝓡 a) unrestricted U p ∧
      ψ ∈ cocyclesOn (I := 𝓡 b) unrestricted univ q ∧ T = castForm h (externalWedge A ψ)}

omit [T2Space Y] [CompactSpace Y] in
/-- External products of closed forms are closed over the set. -/
theorem externalSpan_le_cocyclesOn {U : Set X} (hU : IsOpen U) (l : ℕ) :
    externalSpan (b := b) (Y := Y) U l ≤
      cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted (U ×ˢ (univ : Set Y)) l := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, q, h, A, ψ, hA, hψ, rfl⟩
  exact castForm_mem_cocyclesOn h (externalWedge_mem_cocyclesOn hU hA hψ)

/-- The pairing with an external product is linear in the classes of the second factor. -/
theorem pairing_externalWedge_eq_sum {l i j : ℕ} (hdim : l + (i + j) = a + b) {W : Set X}
    (hW : IsOpen W) {δ : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ}
    (hδ : δ ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted (W ×ˢ (univ : Set Y)) l)
    {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted W i)
    {ι : Type*} [Fintype ι] {φs : ι → (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hφs : ∀ k, φs k ∈ cocyclesOn (I := 𝓡 b) unrestricted univ j)
    {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn (I := 𝓡 b) unrestricted univ j) {c : ι → ℝ}
    (hc : φ - ∑ k, c k • φs k ∈ coboundariesOn (I := 𝓡 b) unrestricted univ j) :
    pairing (oX.prod oY) δ (externalWedge θ φ) =
      ∑ k, c k * pairing (oX.prod oY) δ (externalWedge θ (φs k)) := by
  have hdim' := hdim.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  have hsm : ∀ {α : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ},
      α ∈ cocyclesOn (I := 𝓡 b) unrestricted univ j →
        externalWedge θ α ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted
          (W ×ˢ (univ : Set Y)) (i + j) := fun hα =>
    externalWedge_mem_compactFormsIn hθ.1
      (isSmoothForm_of_forall_contDiffWithinAt fun y => (hα.1 y (mem_univ y)).1)
  let R : cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j →ₗ[ℝ] ℝ :=
    { toFun := fun α => pairing (oX.prod oY) δ (externalWedge θ α.1)
      map_add' := fun α α' => by
        show pairing _ δ (externalWedge θ (α.1 + α'.1)) = _
        rw [externalWedge_add_right]
        exact pairing_add_right _ hdim' (hW.prod isOpen_univ) hδ.1 (hsm α.2) (hsm α'.2)
      map_smul' := fun t α => by
        show pairing _ δ (externalWedge θ (t • α.1)) = _
        rw [externalWedge_smul_right]
        exact pairing_smul_right _ hdim' t δ _ }
  set d : cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j :=
    ⟨φ, hφ⟩ - ∑ k, c k • ⟨φs k, hφs k⟩ with hd
  have hval : d.1 = φ - ∑ k, c k • φs k := by simp [hd]
  have hR : R d = 0 := pairing_externalWedge_coboundary oX oY hdim hW hδ hθ (hval ▸ hc)
  rw [hd, map_sub, map_sum, sub_eq_zero] at hR
  refine hR.trans ?_
  simp only [map_smul, smul_eq_mul]
  rfl

/-- The pairing with a finite sum is the sum of the pairings. -/
theorem pairing_finsetSum_left {l q : ℕ} (hdim : l + q = a + b) {W : Set X} (hW : IsOpen W)
    {ι : Type*} (t : Finset ι)
    {S : ι → (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ}
    (hS : ∀ k ∈ t, S k ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
      (W ×ˢ (univ : Set Y)) l)
    {θ : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted (W ×ˢ (univ : Set Y)) q) :
    pairing (oX.prod oY) (∑ k ∈ t, S k) θ = ∑ k ∈ t, pairing (oX.prod oY) (S k) θ := by
  classical
  have hdim' := hdim.trans finrank_prod_euclideanSpace.symm
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ
      (0 : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ),
      pairing_smul_left _ hdim', zero_smul]
  | insert k u hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      pairing_add_left _ hdim' (hW.prod isOpen_univ) (hS k (Finset.mem_insert_self k u)).1
        (Submodule.sum_mem _ fun i hi => hS i (Finset.mem_insert_of_mem hi)).1 hθ,
      ih fun i hi => hS i (Finset.mem_insert_of_mem hi)]

/-- **Correction in one degree.**  Near two compact sets, a closed form over the intersection
whose pairings vanish on the classes killed in both pieces is matched, on the test forms with
second factor of degree `j`, by the difference of closed forms over the two pieces which pair to
zero with the other test forms. -/
theorem exists_correction {K₁ K₂ V₁ V₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hKV₁ : K₁ ⊆ V₁) (hKV₂ : K₂ ⊆ V₂) (l j : ℕ) :
    ∃ V₁' V₂', IsOpen V₁' ∧ K₁ ⊆ V₁' ∧ V₁' ⊆ V₁ ∧ IsOpen V₂' ∧ K₂ ⊆ V₂' ∧ V₂' ⊆ V₂ ∧
      ∀ δ ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
          ((V₁ ∩ V₂) ×ˢ (univ : Set Y)) l,
        (∀ i, l + (i + j) = a + b → ∀ θ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted (V₁ ∩ V₂) i,
          θ ∈ compactCoboundariesIn (I := 𝓡 a) unrestricted V₁ i →
          θ ∈ compactCoboundariesIn (I := 𝓡 a) unrestricted V₂ i →
          ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j,
            pairing (oX.prod oY) δ (externalWedge θ φ) = 0) →
        ∃ S₁ ∈ externalSpan (b := b) (Y := Y) V₁' l,
          ∃ S₂ ∈ externalSpan (b := b) (Y := Y) V₂' l,
            ∀ i j', l + (i + j') = a + b →
              ∀ θ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted (V₁' ∩ V₂') i,
              ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j',
                pairing (oX.prod oY) S₁ (externalWedge θ φ) -
                    pairing (oX.prod oY) S₂ (externalWedge θ φ) =
                  if j' = j then pairing (oX.prod oY) δ (externalWedge θ φ) else 0 := by
  by_cases hp : ∃ p, p ≤ a ∧ p + (b - j) = l ∧ j ≤ b
  swap
  · refine ⟨V₁, V₂, hV₁, hKV₁, subset_rfl, hV₂, hKV₂, subset_rfl, fun δ _ _ => ⟨0,
      Submodule.zero_mem _, 0, Submodule.zero_mem _, fun i j' hd θ hθ φ hφ => ?_⟩⟩
    rw [sub_self]
    split_ifs with hj
    · subst hj
      have hdim' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
      have hzero : externalWedge θ φ = (0 : ℝ) • externalWedge θ φ := by
        by_cases hi : a < i
        · rw [show θ = (0 : ℝ) • θ from funext fun x =>
            (eq_zero_of_finrank_lt (by simpa using hi) _).trans
              (eq_zero_of_finrank_lt (by simpa using hi) _).symm, externalWedge_smul_left,
            zero_smul, zero_smul]
        · have hj' : b < j' := by
            by_contra h
            exact hp ⟨a - i, by omega, by omega, by omega⟩
          rw [show φ = (0 : ℝ) • φ from funext fun y =>
            (eq_zero_of_finrank_lt (by simpa using hj') _).trans
              (eq_zero_of_finrank_lt (by simpa using hj') _).symm, externalWedge_smul_right,
            zero_smul, zero_smul]
      rw [hzero, pairing_smul_right _ hdim', zero_smul]
    · rfl
  obtain ⟨p, hpa, hpl, hjb⟩ := hp
  set q := b - j with hq
  set i₀ := a - p with hi₀
  have hpa' : p + i₀ = a := by omega
  have hqj : q + j = b := by omega
  have hdimX : p + i₀ = finrank ℝ (EuclideanSpace ℝ (Fin a)) :=
    hpa'.trans finrank_euclideanSpace_fin.symm
  have hdimY : q + j = finrank ℝ (EuclideanSpace ℝ (Fin b)) :=
    hqj.trans finrank_euclideanSpace_fin.symm
  have hdim : l + (i₀ + j) = a + b := by omega
  have hdim' := hdim.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  obtain ⟨V₁', hV₁', hKV₁', hV₁'V, -, hS₁⟩ :=
    isDualityDetermined_of_isCompact (o := oX) hK₁ p i₀ hdimX V₁ hV₁ hKV₁
  obtain ⟨V₂', hV₂', hKV₂', hV₂'V, -, hS₂⟩ :=
    isDualityDetermined_of_isCompact (o := oX) hK₂ p i₀ hdimX V₂ hV₂ hKV₂
  obtain ⟨m, φs, ψs, hφs, hψs, hdual⟩ := exists_dual_family oY hqj
  refine ⟨V₁', V₂', hV₁', hKV₁', hV₁'V, hV₂', hKV₂', hV₂'V, fun δ hδ hker => ?_⟩
  have hV₁₂ : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
  set Z := compactCocyclesIn (I := 𝓡 a) (M := X) unrestricted (V₁ ∩ V₂) i₀
  set B₁ := compactCoboundariesIn (I := 𝓡 a) (M := X) unrestricted V₁ i₀
  set B₂ := compactCoboundariesIn (I := 𝓡 a) (M := X) unrestricted V₂ i₀
  have hφsm : ∀ k, IsSmoothForm (𝓡 b) (φs k) := fun k =>
    isSmoothForm_of_forall_contDiffWithinAt fun y => ((hφs k).1 y (mem_univ y)).1
  let L : Fin m → Z →ₗ[ℝ] ℝ := fun k =>
    { toFun := fun θ => pairing (oX.prod oY) δ (externalWedge θ.1 (φs k))
      map_add' := fun θ θ' => by
        show pairing _ δ (externalWedge (θ.1 + θ'.1) (φs k)) = _
        rw [externalWedge_add_left]
        exact pairing_add_right _ hdim' (hV₁₂.prod isOpen_univ) hδ.1
          (externalWedge_mem_compactFormsIn θ.2.1 (hφsm k))
          (externalWedge_mem_compactFormsIn θ'.2.1 (hφsm k))
      map_smul' := fun t θ => by
        show pairing _ δ (externalWedge (t • θ.1) (φs k)) = _
        rw [externalWedge_smul_left]
        exact pairing_smul_right _ hdim' t δ _ }
  have hg : ∀ k, ∃ g, g ∘ₗ ((B₁.mkQ.prod B₂.mkQ) ∘ₗ Z.subtype) = L k := fun k =>
    LinearMap.exists_comp_eq_of_ker_le _ (L k) fun θ hθ => by
      have hθ' : (B₁.mkQ θ.1, B₂.mkQ θ.1) = 0 := hθ
      exact hker i₀ hdim θ.1 θ.2 ((Submodule.Quotient.mk_eq_zero B₁).1 (congrArg Prod.fst hθ'))
        ((Submodule.Quotient.mk_eq_zero B₂).1 (congrArg Prod.snd hθ')) (φs k) (hφs k)
  choose g hg using hg
  set s : ℝ := (-1 : ℝ) ^ (q * i₀) with hs
  have hss : s * s = 1 := by rw [hs, ← mul_pow]; simp
  have hex₁ := fun k => hS₁ (s • (g k ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ B₁.mkQ)) fun θ hθ => by
    simp [(Submodule.Quotient.mk_eq_zero B₁).2 hθ, Prod.mk_zero_zero]
  have hex₂ := fun k => hS₂ ((-s) • (g k ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ B₂.mkQ)) fun θ hθ => by
    simp [(Submodule.Quotient.mk_eq_zero B₂).2 hθ, Prod.mk_zero_zero]
  choose A hA hAv using hex₁
  choose C hC hCv using hex₂
  have hmem : ∀ {V : Set X}, IsOpen V → ∀ {T}, T ∈ cocyclesOn (I := 𝓡 a) unrestricted V p →
      ∀ k, castForm hpl (externalWedge T (ψs k)) ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b))
        unrestricted (V ×ˢ (univ : Set Y)) l := fun hV T hT k =>
    castForm_mem_cocyclesOn hpl (externalWedge_mem_cocyclesOn hV hT (hψs k))
  refine ⟨∑ k, castForm hpl (externalWedge (A k) (ψs k)),
    Submodule.sum_mem _ fun k _ =>
      Submodule.subset_span ⟨p, q, hpl, A k, ψs k, hA k, hψs k, rfl⟩,
    ∑ k, castForm hpl (externalWedge (C k) (ψs k)),
    Submodule.sum_mem _ fun k _ =>
      Submodule.subset_span ⟨p, q, hpl, C k, ψs k, hC k, hψs k, rfl⟩,
    fun i j' hd θ hθ φ hφ => ?_⟩
  have hφsmooth : IsSmoothForm (𝓡 b) φ :=
    isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
  have hθ₁ := compactCocyclesIn_mono (inter_subset_left : V₁' ∩ V₂' ⊆ V₁') i hθ
  have hθ₂ := compactCocyclesIn_mono (inter_subset_right : V₁' ∩ V₂' ⊆ V₂') i hθ
  rw [pairing_finsetSum_left oX oY hd hV₁' _ (fun k _ => hmem hV₁' (hA k) k)
      (externalWedge_mem_compactFormsIn hθ₁.1 hφsmooth),
    pairing_finsetSum_left oX oY hd hV₂' _ (fun k _ => hmem hV₂' (hC k) k)
      (externalWedge_mem_compactFormsIn hθ₂.1 hφsmooth)]
  have hcast : ∀ T : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin p]→L[ℝ] ℝ, ∀ k,
      pairing (oX.prod oY) (castForm hpl (externalWedge T (ψs k))) (externalWedge θ φ) =
        pairing (oX.prod oY) (externalWedge T (ψs k)) (externalWedge θ φ) := fun T k => by
    rw [pairing, wedgeForms_castForm_left, integral_castForm]
    rfl
  simp only [hcast]
  split_ifs with hj
  swap
  · have hz : ∀ T : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin p]→L[ℝ] ℝ, ∀ k,
        pairing (oX.prod oY) (externalWedge T (ψs k)) (externalWedge θ φ) = 0 := fun T k =>
      pairing_externalWedge_eq_zero oX oY (by simp; omega) (by simp; omega)
    simp [hz]
  subst hj
  obtain rfl : i = i₀ := by omega
  have hsub : V₁' ∩ V₂' ⊆ V₁ ∩ V₂ := inter_subset_inter hV₁'V hV₂'V
  have hθ₁₂ := compactCocyclesIn_mono hsub _ hθ
  have hψc : ∀ k, ContinuousInCharts (𝓡 b) (wedgeForms (ψs k) φ) := fun k =>
    (WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_of_forall_contDiffWithinAt fun y =>
      ((hψs k).1 y (mem_univ y)).1) hφsmooth).continuousInCharts
  have hterm : ∀ k, pairing (oX.prod oY) (externalWedge (A k) (ψs k)) (externalWedge θ φ) -
      pairing (oX.prod oY) (externalWedge (C k) (ψs k)) (externalWedge θ φ) =
        pairing oY (ψs k) φ * L k ⟨θ, hθ₁₂⟩ := fun k => by
    have h := LinearMap.congr_fun (hg k) ⟨θ, hθ₁₂⟩
    have h' : g k (B₁.mkQ θ, B₂.mkQ θ) = L k ⟨θ, hθ₁₂⟩ := h
    rw [pairing_externalWedge oX oY hdimX hdimY
        (continuousInCharts_wedgeForms hV₁' (hA k).1 hθ₁.1) (hψc k),
      pairing_externalWedge oX oY hdimX hdimY
        (continuousInCharts_wedgeForms hV₂' (hC k).1 hθ₂.1) (hψc k),
      hAv k θ hθ₁, hCv k θ hθ₂, ← h']
    simp only [LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, smul_eq_mul]
    have hsum : g k (B₁.mkQ θ, B₂.mkQ θ) =
        g k (B₁.mkQ θ, 0) + g k (0, B₂.mkQ θ) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsum]
    linear_combination (pairing oY (ψs k) φ * (g k (B₁.mkQ θ, 0) + g k (0, B₂.mkQ θ))) * hss
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => hterm k]
  exact (pairing_externalWedge_eq_sum oX oY hdim hV₁₂ hδ hθ₁₂ hφs hφ (hdual φ hφ)).symm

/-- A renamed degree of the second factor does not change a pairing. -/
theorem pairing_castForm_right {l m r : ℕ} (h : m = r)
    (δ : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ)
    (T : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin m]→L[ℝ] ℝ) :
    pairing (oX.prod oY) δ (castForm h T) = pairing (oX.prod oY) δ T := by
  subst h
  rfl

/-- A primitive over a piece pairs with the product of an exact form with compact support in the
piece and a closed form as the form does with the product of the primitives. -/
theorem pairing_primitive_externalWedge {l i j : ℕ} (hdim : l + 1 + (i + j) = a + b) {W : Set X}
    (hW : IsOpen W)
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin (l + 1)]→L[ℝ] ℝ}
    {α : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ}
    (hα : α ∈ smoothFormsOn (I := (𝓡 a).prod (𝓡 b)) unrestricted (W ×ˢ (univ : Set Y)) l)
    (hαd : ∀ z ∈ W ×ˢ (univ : Set Y), Manifold.extDeriv ((𝓡 a).prod (𝓡 b)) α z = η z)
    {τ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
    (hτ : τ ∈ compactFormsIn (I := 𝓡 a) unrestricted W i)
    {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn (I := 𝓡 b) unrestricted univ j) :
    (-1 : ℝ) ^ l * pairing (oX.prod oY) α (externalWedge (Manifold.extDeriv (𝓡 a) τ) φ) =
      -pairing (oX.prod oY) η (externalWedge τ φ) := by
  have hφs : IsSmoothForm (𝓡 b) φ :=
    isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
  have hτs : IsSmoothForm (𝓡 a) τ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hτ.1 x (mem_univ x)).1
  have hd := extDeriv_externalWedge hτs hφs
  rw [show Manifold.extDeriv (𝓡 b) φ = (0 : ℝ) • Manifold.extDeriv (𝓡 b) φ from funext fun y => by
      show Manifold.extDeriv (𝓡 b) φ y = (0 : ℝ) • Manifold.extDeriv (𝓡 b) φ y
      rw [hφ.2 y (mem_univ y), smul_zero],
    externalWedge_smul_right, zero_smul, smul_zero, add_zero] at hd
  have hW' := hW.prod (isOpen_univ (X := Y))
  have hτφ := externalWedge_mem_compactFormsIn hτ hφs
  have h := pairing_extDeriv_left (isStokesPair_unrestricted (oX.prod oY))
    (show l + (i + j) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) by
      rw [finrank_prod_euclideanSpace]; omega) hW' hα hτφ
  rw [hd, pairing_castForm_right] at h
  obtain ⟨K, -, hKW, h0⟩ := hτφ.2
  have hη : pairing (oX.prod oY) (Manifold.extDeriv ((𝓡 a).prod (𝓡 b)) α) (externalWedge τ φ) =
      pairing (oX.prod oY) η (externalWedge τ φ) :=
    congrArg (integral _ _) (wedgeForms_congr fun z => by
      by_cases hz : z ∈ K
      · exact Or.inl (hαd z (hKW hz))
      · exact Or.inr (h0 z hz))
  rw [hη] at h
  linarith

/-- **Mayer-Vietoris for periods.**  A union of two compact period determined sets with period
determined intersection is period determined. -/
theorem IsPeriodDetermined.union {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsPeriodDetermined oX oY K₁) (h₂ : IsPeriodDetermined oX oY K₂)
    (h₁₂ : IsPeriodDetermined oX oY (K₁ ∩ K₂)) : IsPeriodDetermined oX oY (K₁ ∪ K₂) := by
  classical
  intro r U hU hKU
  obtain ⟨V₁, hV₁, hKV₁, hV₁U, hI₁⟩ := h₁ r U hU (subset_union_left.trans hKU)
  obtain ⟨V₂, hV₂, hKV₂, hV₂U, hI₂⟩ := h₂ r U hU (subset_union_right.trans hKU)
  cases r with
  | zero =>
    exact ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, union_subset hV₁U hV₂U,
      fun η hη h0 z hz => hz.1.elim (fun h => hI₁ η hη h0 z ⟨h, trivial⟩)
        fun h => hI₂ η hη h0 z ⟨h, trivial⟩⟩
  | succ l =>
    choose A B hA hKA hAV hB hKB hBV hcorr using fun j : ℕ =>
      exists_correction oX oY hK₁ hK₂ hV₁ hV₂ hKV₁ hKV₂ l j
    set t := Finset.range (b + 1)
    set V₁' := V₁ ∩ ⋂ j ∈ t, A j
    set V₂' := V₂ ∩ ⋂ j ∈ t, B j
    have hV₁' : IsOpen V₁' := hV₁.inter (isOpen_biInter_finset fun j _ => hA j)
    have hV₂' : IsOpen V₂' := hV₂.inter (isOpen_biInter_finset fun j _ => hB j)
    have hAj : ∀ j ∈ t, V₁' ⊆ A j := fun j hj => inter_subset_right.trans (biInter_subset_of_mem hj)
    have hBj : ∀ j ∈ t, V₂' ⊆ B j := fun j hj => inter_subset_right.trans (biInter_subset_of_mem hj)
    obtain ⟨W, hW, hKW, -, hI⟩ := h₁₂ l (V₁' ∩ V₂') (hV₁'.inter hV₂') (inter_subset_inter
      (subset_inter hKV₁ (subset_iInter₂ fun j _ => hKA j))
      (subset_inter hKV₂ (subset_iInter₂ fun j _ => hKB j)))
    obtain ⟨f, hf, hf0, hf1, hfW⟩ := exists_cutoff (I := 𝓡 a) hK₁ hK₂ hW hKW
    refine ⟨V₁' ∩ (interior {x | f x = 0} ∪ W) ∪ V₂' ∩ (interior {x | f x = 1} ∪ W),
      (hV₁'.inter (isOpen_interior.union hW)).union (hV₂'.inter (isOpen_interior.union hW)),
      union_subset_union
        (fun x hx => ⟨⟨hKV₁ hx, mem_iInter₂.2 fun j _ => hKA j hx⟩, hf0 hx⟩)
        (fun x hx => ⟨⟨hKV₂ hx, mem_iInter₂.2 fun j _ => hKB j hx⟩, hf1 hx⟩),
      union_subset (inter_subset_left.trans (inter_subset_left.trans hV₁U))
        (inter_subset_left.trans (inter_subset_left.trans hV₂U)), fun η hη h0 => ?_⟩
    obtain ⟨α₁, hα₁, hα₁d⟩ := hI₁ η hη h0
    obtain ⟨α₂, hα₂, hα₂d⟩ := hI₂ η hη h0
    have hV₁₂ : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
    have hl₁ : (V₁ ∩ V₂) ×ˢ (univ : Set Y) ⊆ V₁ ×ˢ univ := prod_mono inter_subset_left subset_rfl
    have hl₂ : (V₁ ∩ V₂) ×ˢ (univ : Set Y) ⊆ V₂ ×ˢ univ := prod_mono inter_subset_right subset_rfl
    have hδ : α₁ - α₂ ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
        ((V₁ ∩ V₂) ×ˢ (univ : Set Y)) l :=
      ⟨Submodule.sub_mem _ (smoothFormsOn_anti hl₁ l hα₁) (smoothFormsOn_anti hl₂ l hα₂),
        fun z hz => by
          rw [extDeriv_sub_apply (U := (V₁ ∩ V₂) ×ˢ (univ : Set Y)) (smoothFormsOn_anti hl₁ l hα₁)
            (smoothFormsOn_anti hl₂ l hα₂) hz, hα₁d z (hl₁ hz), hα₂d z (hl₂ hz), sub_self]⟩
    -- the difference of the primitives kills what is exact in both pieces
    have hker : ∀ j i, l + (i + j) = a + b →
        ∀ θ ∈ compactCocyclesIn (I := 𝓡 a) (M := X) unrestricted (V₁ ∩ V₂) i,
        θ ∈ compactCoboundariesIn (I := 𝓡 a) unrestricted V₁ i →
        θ ∈ compactCoboundariesIn (I := 𝓡 a) unrestricted V₂ i →
        ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j,
          pairing (oX.prod oY) (α₁ - α₂) (externalWedge θ φ) = 0 := by
      intro j i hd θ hθ hθ₁ hθ₂ φ hφ
      have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
      have hφs : IsSmoothForm (𝓡 b) φ :=
        isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
      cases i with
      | zero =>
        rw [show θ = (0 : ℝ) • θ by rw [show θ = 0 from hθ₁, smul_zero], externalWedge_smul_left,
          pairing_smul_right _ hd', zero_smul]
      | succ i' =>
        obtain ⟨τ₁, hτ₁, hτ₁d⟩ := hθ₁
        obtain ⟨τ₂, hτ₂, hτ₂d⟩ := hθ₂
        rw [pairing_sub_left _ hd' (hV₁₂.prod isOpen_univ) (smoothFormsOn_anti hl₁ l hα₁)
          (smoothFormsOn_anti hl₂ l hα₂) (externalWedge_mem_compactFormsIn hθ.1 hφs)]
        have hd₁ : l + 1 + (i' + j) = a + b := by omega
        have e₁ := pairing_primitive_externalWedge oX oY hd₁ hV₁ hα₁ hα₁d hτ₁ hφ
        have e₂ := pairing_primitive_externalWedge oX oY hd₁ hV₂ hα₂ hα₂d hτ₂ hφ
        rw [show Manifold.extDeriv (𝓡 a) τ₁ = θ from funext hτ₁d] at e₁
        rw [show Manifold.extDeriv (𝓡 a) τ₂ = θ from funext hτ₂d] at e₂
        have hb₁ := compactFormsIn_mono hV₁U i' hτ₁
        have hb₂ := compactFormsIn_mono hV₂U i' hτ₂
        have hρ : τ₁ - τ₂ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted U i' :=
          ⟨Submodule.sub_mem _ hb₁ hb₂, Submodule.sub_mem _ hτ₁.1 hτ₂.1, fun x hx => by
            rw [extDeriv_sub_apply hτ₁.1 hτ₂.1 hx, hτ₁d x, hτ₂d x, sub_self]⟩
        have hp := h0 i' j hd₁ _ hρ φ hφ
        have hsplit : pairing (oX.prod oY) η (externalWedge τ₁ φ) =
            pairing (oX.prod oY) η (externalWedge (τ₁ - τ₂) φ) +
              pairing (oX.prod oY) η (externalWedge τ₂ φ) := by
          rw [← pairing_add_right _ (hd₁.trans finrank_prod_euclideanSpace.symm)
            (hU.prod isOpen_univ) hη.1
            (externalWedge_mem_compactFormsIn (Submodule.sub_mem _ hb₁ hb₂) hφs)
            (externalWedge_mem_compactFormsIn hb₂ hφs), ← externalWedge_add_left, sub_add_cancel]
        rw [hp, zero_add] at hsplit
        rw [hsplit, ← e₂] at e₁
        rw [mul_left_cancel₀ (pow_ne_zero l (by norm_num : (-1 : ℝ) ≠ 0)) e₁, sub_self]
    choose S hS S' hS' hSv using fun j => hcorr j (α₁ - α₂) hδ (hker j)
    have hS₁ : ∀ j ∈ t, S j ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
        (V₁' ×ˢ (univ : Set Y)) l := fun j hj =>
      cocyclesOn_anti (prod_mono (hAj j hj) subset_rfl) l
        (externalSpan_le_cocyclesOn (hA j) l (hS j))
    have hS₂ : ∀ j ∈ t, S' j ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
        (V₂' ×ˢ (univ : Set Y)) l := fun j hj =>
      cocyclesOn_anti (prod_mono (hBj j hj) subset_rfl) l
        (externalSpan_le_cocyclesOn (hB j) l (hS' j))
    set a₁ := α₁ - ∑ j ∈ t, S j
    set a₂ := α₂ - ∑ j ∈ t, S' j
    have hsS₁ := Submodule.sum_mem _ hS₁
    have hsS₂ := Submodule.sum_mem _ hS₂
    have hA₁ : V₁' ×ˢ (univ : Set Y) ⊆ V₁ ×ˢ univ := prod_mono inter_subset_left subset_rfl
    have hA₂ : V₂' ×ˢ (univ : Set Y) ⊆ V₂ ×ˢ univ := prod_mono inter_subset_left subset_rfl
    have ha₁ : a₁ ∈ smoothFormsOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
        (V₁' ×ˢ (univ : Set Y)) l := Submodule.sub_mem _ (smoothFormsOn_anti hA₁ l hα₁) hsS₁.1
    have ha₂ : a₂ ∈ smoothFormsOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
        (V₂' ×ˢ (univ : Set Y)) l := Submodule.sub_mem _ (smoothFormsOn_anti hA₂ l hα₂) hsS₂.1
    have ha₁d : ∀ z ∈ V₁' ×ˢ (univ : Set Y),
        Manifold.extDeriv ((𝓡 a).prod (𝓡 b)) a₁ z = η z := fun z hz => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hA₁ l hα₁) hsS₁.1 hz, hsS₁.2 z hz,
        hα₁d z (hA₁ hz), sub_zero]
    have ha₂d : ∀ z ∈ V₂' ×ˢ (univ : Set Y),
        Manifold.extDeriv ((𝓡 a).prod (𝓡 b)) a₂ z = η z := fun z hz => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hA₂ l hα₂) hsS₂.1 hz, hsS₂.2 z hz,
        hα₂d z (hA₂ hz), sub_zero]
    have hl₁' : (V₁' ∩ V₂') ×ˢ (univ : Set Y) ⊆ V₁' ×ˢ univ :=
      prod_mono inter_subset_left subset_rfl
    have hl₂' : (V₁' ∩ V₂') ×ˢ (univ : Set Y) ⊆ V₂' ×ˢ univ :=
      prod_mono inter_subset_right subset_rfl
    have hex : a₁ - a₂ ∈ coboundariesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
        (W ×ˢ (univ : Set Y)) l := by
      refine hI _ ⟨Submodule.sub_mem _ (smoothFormsOn_anti hl₁' l ha₁)
        (smoothFormsOn_anti hl₂' l ha₂), fun z hz => by
          rw [extDeriv_sub_apply (U := (V₁' ∩ V₂') ×ˢ (univ : Set Y))
            (smoothFormsOn_anti hl₁' l ha₁) (smoothFormsOn_anti hl₂' l ha₂) hz,
            ha₁d z (hl₁' hz), ha₂d z (hl₂' hz), sub_self]⟩ fun i j hd θ hθ φ hφ => ?_
      have hW₁₂ := (hV₁'.inter hV₂').prod (isOpen_univ (X := Y))
      have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
      have hφs : IsSmoothForm (𝓡 b) φ :=
        isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
      have hc := externalWedge_mem_compactFormsIn hθ.1 hφs
      have hsub : (V₁' ∩ V₂') ×ˢ (univ : Set Y) ⊆ (V₁ ∩ V₂) ×ˢ univ :=
        prod_mono (inter_subset_inter inter_subset_left inter_subset_left) subset_rfl
      have h₁ := fun j (hj : j ∈ t) => cocyclesOn_anti hl₁' l (hS₁ j hj)
      have h₂ := fun j (hj : j ∈ t) => cocyclesOn_anti hl₂' l (hS₂ j hj)
      rw [show a₁ - a₂ = (α₁ - α₂) - (∑ j ∈ t, S j - ∑ j ∈ t, S' j) by simp only [a₁, a₂]; abel,
        pairing_sub_left _ hd' hW₁₂ (smoothFormsOn_anti hsub l hδ.1)
          (Submodule.sub_mem _ (Submodule.sum_mem _ h₁).1 (Submodule.sum_mem _ h₂).1) hc,
        pairing_sub_left _ hd' hW₁₂ (Submodule.sum_mem _ h₁).1 (Submodule.sum_mem _ h₂).1 hc,
        pairing_finsetSum_left oX oY hd (hV₁'.inter hV₂') t h₁ hc,
        pairing_finsetSum_left oX oY hd (hV₁'.inter hV₂') t h₂ hc, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun k hk => hSv k i j hd θ
          (compactCocyclesIn_mono (inter_subset_inter (hAj k hk) (hBj k hk)) i hθ) φ hφ,
        Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [show φ = (0 : ℝ) • φ from funext fun y =>
          (eq_zero_of_finrank_lt (by simp [t] at hj ⊢; omega) _).trans
            (eq_zero_of_finrank_lt (by simp [t] at hj ⊢; omega) _).symm, externalWedge_smul_right,
          pairing_smul_right _ hd', zero_smul, sub_zero]
    have hfst : ContMDiff ((𝓡 a).prod (𝓡 b)) 𝓘(ℝ, ℝ) ∞ fun z : X × Y => f z.1 :=
      hf.comp contMDiff_fst
    have hint : ∀ c : ℝ, (interior {x | f x = c} ∪ W) ×ˢ (univ : Set Y) ⊆
        interior {z : X × Y | f z.1 = c} ∪ W ×ˢ univ := fun c z hz => by
      rcases hz.1 with h | h
      · exact Or.inl (preimage_interior_subset_interior_preimage continuous_fst h)
      · exact Or.inr ⟨h, trivial⟩
    rw [union_prod]
    exact exists_glued_primitive isStableUnderExtDeriv_unrestricted
      ((hV₁'.inter (isOpen_interior.union hW)).prod isOpen_univ)
      ((hV₂'.inter (isOpen_interior.union hW)).prod isOpen_univ) (hW.prod isOpen_univ) hfst
      ((prod_mono inter_subset_right subset_rfl).trans (hint 0))
      ((prod_mono inter_subset_right subset_rfl).trans (hint 1))
      (fun z hz => ⟨hfW ⟨hz.1.1.2, hz.2.1.2⟩, trivial⟩)
      (smoothFormsOn_anti (prod_mono inter_subset_left subset_rfl) l ha₁)
      (fun z hz => ha₁d z ⟨hz.1.1, trivial⟩)
      (smoothFormsOn_anti (prod_mono inter_subset_left subset_rfl) l ha₂)
      (fun z hz => ha₂d z ⟨hz.1.1, trivial⟩) hex

/-- **Periods on products detect classes.**  A closed form on the product of two closed oriented
manifolds whose integrals against all external products of closed forms vanish is exact. -/
theorem mem_coboundariesOn_of_periods_eq_zero {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r)
    (h0 : ∀ i j, r + (i + j) = a + b →
      ∀ θ ∈ cocyclesOn (I := 𝓡 a) (M := X) unrestricted univ i,
      ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j,
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) :
    η ∈ coboundariesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r := by
  have h : IsPeriodDetermined oX oY (univ : Set X) :=
    compact_induction (isPeriodDetermined_empty oX oY)
      (fun _ _ h₁ h₂ a b c => IsPeriodDetermined.union oX oY h₁ h₂ a b c)
      (fun _ h => isPeriodDetermined_of_forall_exists_between oX oY h)
      (fun _ _ _ h => isPeriodDetermined_closedBox oX oY h) isCompact_univ
  obtain ⟨V, -, hV, -, hI⟩ := h r univ isOpen_univ subset_rfl
  rw [univ_subset_iff] at hV
  subst hV
  rw [← univ_prod_univ] at hη ⊢
  exact hI η hη fun i j hd θ hθ φ hφ => h0 i j hd θ hθ.2 φ hφ

omit [T2Space X] [CompactSpace X] in
/-- A form cut off to an open and closed set is closed if the form is. -/
theorem piecewise_mem_cocyclesOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} {A : Set M} (hA : IsClopen A)
    [DecidablePred (· ∈ A)] {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := I) unrestricted univ q) :
    (fun x => if x ∈ A then η x else 0) ∈ cocyclesOn (I := I) unrestricted univ q := by
  have hin : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, (if y ∈ A then η y else 0) = η y := fun x hx =>
    eventually_of_mem (hA.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ A, ∀ᶠ y in 𝓝 x, (if y ∈ A then η y else 0) =
      (0 : (y : M) → TangentSpace I y [⋀^Fin q]→L[ℝ] ℝ) y := fun x hx =>
    eventually_of_mem (hA.isClosed.isOpen_compl.mem_nhds hx) fun y hy => if_neg hy
  refine ⟨mem_smoothFormsOn_of_eventuallyEq fun x _ => ?_, fun x _ => ?_⟩
  · by_cases hx : x ∈ A
    · exact ⟨η, (hη.1 x (mem_univ x)).1, trivial, hin x hx⟩
    · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, trivial, hout x hx⟩
  · by_cases hx : x ∈ A
    · rw [extDeriv_congr_of_eventuallyEq (hin x hx), hη.2 x (mem_univ x)]
    · rw [extDeriv_congr_of_eventuallyEq (hout x hx)]
      exact extDeriv_zero_apply x

open Classical in
/-- **Periods on products of parts.**  If the integrals of a closed form against the external
products of closed forms supported in open and closed parts `s` of `X` and `t` of `Y` vanish, the
form cut off to `s × t` is exact. -/
theorem indicator_mem_coboundariesOn_of_periods_eq_zero {s : Set X} {t : Set Y}
    (hs : IsClopen s) (ht : IsClopen t) {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r)
    (h0 : ∀ i j, r + (i + j) = a + b →
      ∀ θ ∈ cocyclesOn (I := 𝓡 a) (M := X) unrestricted univ i, (∀ x ∉ s, θ x = 0) →
      ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j, (∀ y ∉ t, φ y = 0) →
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) :
    (fun z => if z ∈ s ×ˢ t then η z else 0) ∈
      coboundariesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r := by
  refine mem_coboundariesOn_of_periods_eq_zero oX oY
    (piecewise_mem_cocyclesOn (hs.prod ht) hη) fun i j hd θ hθ φ hφ => ?_
  set θ' : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ := fun x => if x ∈ s then θ x else 0
  set φ' : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ := fun y => if y ∈ t then φ y else 0
  refine Eq.trans ?_ (h0 i j hd θ' (piecewise_mem_cocyclesOn hs hθ) (fun x hx => if_neg hx)
    φ' (piecewise_mem_cocyclesOn ht hφ) fun y hy => if_neg hy)
  set η' : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ :=
    fun z => if z ∈ s ×ˢ t then η z else 0
  have hin : ∀ z ∈ s ×ˢ t, externalWedge θ φ z = externalWedge θ' φ' z := fun z hz =>
    (externalWedge_congr (θ := θ) (θ' := θ') (if_pos hz.1).symm).trans
      (externalWedge_congr_right (φ := φ) (φ' := φ') (if_pos hz.2).symm)
  have hout : ∀ z ∉ s ×ˢ t, externalWedge θ' φ' z = 0 := fun z hz => by
    by_cases h1 : z.1 ∈ s
    · have h3 : φ' z.2 = 0 := if_neg fun h => hz ⟨h1, h⟩
      rw [externalWedge_congr_right (φ' := (0 : ℝ) • φ') (by
        show φ' z.2 = (0 : ℝ) • φ' z.2
        rw [h3, smul_zero]), externalWedge_smul_right, zero_smul]
      rfl
    · rw [externalWedge_congr (θ' := (0 : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ))
        (if_neg h1), externalWedge_zero_left]
      rfl
  have hmid : wedgeForms η' (externalWedge θ φ) = wedgeForms η' (externalWedge θ' φ') := by
    funext z
    by_cases hz : z ∈ s ×ˢ t
    · exact wedgeForms_apply_congr rfl (hin z hz)
    · have hl : ∀ T : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin (i + j)]→L[ℝ] ℝ,
          wedgeForms η' T z = 0 := fun T => by
        rw [wedgeForms_apply_congr (α' := (0 : (z : X × Y) →
          TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ)) (β' := T) (if_neg hz) rfl,
          wedgeForms_zero_left]
        rfl
      rw [hl, hl]
  refine congrArg (integral _ _) (hmid.trans (wedgeForms_congr fun z => ?_))
  by_cases hz : z ∈ s ×ˢ t
  · exact Or.inl (if_pos hz)
  · exact Or.inr (hout z hz)

include oX oY in
/-- **Künneth.**  Every closed form on a product of closed oriented manifolds differs by an exact
form from a combination of external products of closed forms. -/
theorem exists_externalSpan_sub_mem_coboundariesOn {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r) :
    ∃ S ∈ externalSpan (b := b) (Y := Y) (univ : Set X) r,
      η - S ∈ coboundariesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r := by
  choose V₁ V₂ hV₁ hKV₁ _ hV₂ hKV₂ _ hcorr using fun j : ℕ => exists_correction oX oY
    (isCompact_univ (X := X)) isCompact_univ isOpen_univ isOpen_univ subset_rfl subset_rfl r j
  simp only [univ_subset_iff] at hKV₁ hKV₂
  have hu : ((univ : Set X) ∩ univ) ×ˢ (univ : Set Y) = univ := by
    rw [inter_univ, univ_prod_univ]
  have hη' : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted
      ((univ ∩ univ : Set X) ×ˢ (univ : Set Y)) r := by rwa [hu]
  have hker : ∀ j i, r + (i + j) = a + b →
      ∀ θ ∈ compactCocyclesIn (I := 𝓡 a) (M := X) unrestricted (univ ∩ univ : Set X) i,
      θ ∈ compactCoboundariesIn (I := 𝓡 a) unrestricted univ i →
      θ ∈ compactCoboundariesIn (I := 𝓡 a) unrestricted univ i →
      ∀ φ ∈ cocyclesOn (I := 𝓡 b) (M := Y) unrestricted univ j,
        pairing (oX.prod oY) η (externalWedge θ φ) = 0 := by
    intro j i hd θ hθ hθ₁ _ φ hφ
    have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
    have hφs : IsSmoothForm (𝓡 b) φ :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
    cases i with
    | zero =>
      rw [show θ = (0 : ℝ) • θ by rw [show θ = 0 from hθ₁, smul_zero], externalWedge_smul_left,
        pairing_smul_right _ hd', zero_smul]
    | succ i' =>
      obtain ⟨τ, hτ, hτd⟩ := hθ₁
      have hτs : IsSmoothForm (𝓡 a) τ :=
        isSmoothForm_of_forall_contDiffWithinAt fun x => (hτ.1 x (mem_univ x)).1
      have hd1 := extDeriv_externalWedge hτs hφs
      rw [show Manifold.extDeriv (𝓡 b) φ = (0 : ℝ) • Manifold.extDeriv (𝓡 b) φ from
          funext fun y => by
            show Manifold.extDeriv (𝓡 b) φ y = (0 : ℝ) • Manifold.extDeriv (𝓡 b) φ y
            rw [hφ.2 y (mem_univ y), smul_zero],
        externalWedge_smul_right, zero_smul, smul_zero, add_zero,
        show Manifold.extDeriv (𝓡 a) τ = θ from funext hτd] at hd1
      have hdim : r + (i' + j + 1) = finrank ℝ
          (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) := by
        rw [finrank_prod_euclideanSpace]; omega
      rw [← pairing_castForm_right oX oY (Nat.add_right_comm i' 1 j), ← hd1]
      exact pairing_coboundary_eq_zero (isStokesPair_unrestricted (oX.prod oY)) hdim
        (U := (univ : Set (X × Y))) isOpen_univ hη
        ⟨_, compactFormsIn_mono (subset_univ _) _
          (externalWedge_mem_compactFormsIn hτ hφs), fun _ => rfl⟩
  choose S hS S' hS' hSv using fun j => hcorr j η hη' (hker j)
  simp only [hKV₁, hKV₂] at hS hS' hSv
  set t := Finset.range (b + 1)
  have hsum : ∑ j ∈ t, (S j - S' j) ∈ externalSpan (b := b) (Y := Y) (univ : Set X) r :=
    Submodule.sum_mem _ fun j _ => Submodule.sub_mem _ (hS j) (hS' j)
  have hle := externalSpan_le_cocyclesOn (a := a) (b := b) (Y := Y) (isOpen_univ (X := X)) r
  rw [univ_prod_univ] at hle
  refine ⟨_, hsum, mem_coboundariesOn_of_periods_eq_zero oX oY
    (Submodule.sub_mem _ hη (hle hsum)) fun i j hd θ hθ φ hφ => ?_⟩
  have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  have hθc : θ ∈ compactCocyclesIn (I := 𝓡 a) unrestricted (univ ∩ univ : Set X) i := by
    rw [inter_univ]
    exact mem_compactCocyclesIn_univ hθ
  have hφs : IsSmoothForm (𝓡 b) φ :=
    isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
  have hc := externalWedge_mem_compactFormsIn (mem_compactCocyclesIn_univ hθ).1 hφs
  have hW := (isOpen_univ (X := X)).prod (isOpen_univ (X := Y))
  have hle' := externalSpan_le_cocyclesOn (a := a) (b := b) (Y := Y) (isOpen_univ (X := X)) r
  have hval : ∀ k, pairing (oX.prod oY) (S k - S' k) (externalWedge θ φ) =
      if j = k then pairing (oX.prod oY) η (externalWedge θ φ) else 0 := fun k => by
    rw [pairing_sub_left _ hd' hW (hle' (hS k)).1 (hle' (hS' k)).1 hc, hSv k i j hd θ hθc φ hφ]
  rw [pairing_sub_left _ hd' hW
      (show η ∈ smoothFormsOn _ ((univ : Set X) ×ˢ (univ : Set Y)) r by
        rw [univ_prod_univ]; exact hη.1)
      (hle' hsum).1 hc,
    pairing_finsetSum_left oX oY hd isOpen_univ t
      (fun k _ => hle' (Submodule.sub_mem _ (hS k) (hS' k))) hc,
    Finset.sum_congr rfl fun k _ => hval k, Finset.sum_ite_eq]
  split_ifs with hj
  · exact sub_self _
  · rw [show φ = (0 : ℝ) • φ from funext fun y =>
      (eq_zero_of_finrank_lt (by simp [t] at hj ⊢; omega) _).trans
        (eq_zero_of_finrank_lt (by simp [t] at hj ⊢; omega) _).symm, externalWedge_smul_right,
      pairing_smul_right _ hd', zero_smul, sub_zero]

end Manifold.LocalCohomology
