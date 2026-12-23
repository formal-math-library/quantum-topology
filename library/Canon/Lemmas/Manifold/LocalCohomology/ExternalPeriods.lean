/-
Periods on products for forms with pointwise conditions.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Periods on products, with conditions

Let `P₁`, `P₂` be conditions on the forms of `X`, `Q₁`, `Q₂` on those of `Y` and `C₁`, `C₂` on
those of `X × Y`, such that external products carry `P₁`, `Q₁` to `C₁` and `P₂`, `Q₂` to `C₂`,
Stokes' theorem holds for `C₁` and `C₂`, the compact subsets of `X` are duality determined and
`Y` has dual families.  A compact subset `K` of `X` is externally determined if over small
neighbourhoods of it a closed `C₁`-form whose integrals against the external products of closed
`P₂`- and `Q₂`-forms vanish is exact for `C₁`.  This passes to unions.

## Main definitions and results

* `Manifold.LocalCohomology.IsExternalPair`: the hypotheses.
* `Manifold.LocalCohomology.IsExternalPair.union`: Mayer-Vietoris.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace G Y]
  [IsManifold J ∞ Y]

/-- The conditions under which periods on external products are used: external products respect
them, Stokes' theorem holds on the product, the compact subsets of the first factor are duality
determined and the second factor has dual families. -/
structure IsExternalPair (oX : Orientation I X) (oY : Orientation J Y)
    (P₁ P₂ : (q : ℕ) → (x : X) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))
    (Q₁ Q₂ : (q : ℕ) → (y : Y) → Submodule ℝ (TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ))
    (C₁ C₂ : (q : ℕ) → (z : X × Y) →
      Submodule ℝ (TangentSpace (I.prod J) z [⋀^Fin q]→L[ℝ] ℝ)) : Prop where
  /-- External products respect the first conditions. -/
  wedge_left : ∀ {i j : ℕ} (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) (z : X × Y),
    θ z.1 ∈ P₁ i z.1 → φ z.2 ∈ Q₁ j z.2 → externalWedge θ φ z ∈ C₁ (i + j) z
  /-- External products respect the second conditions. -/
  wedge_right : ∀ {i j : ℕ} (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) (z : X × Y),
    θ z.1 ∈ P₂ i z.1 → φ z.2 ∈ Q₂ j z.2 → externalWedge θ φ z ∈ C₂ (i + j) z
  /-- The exterior derivative keeps the first condition on the product. -/
  stable : IsStableUnderExtDeriv C₁
  /-- Stokes' theorem holds on the product. -/
  stokes : IsStokesPair C₁ C₂ (oX.prod oY)
  /-- The compact subsets of the first factor are duality determined. -/
  duality : ∀ K : Set X, IsCompact K → IsDualityDetermined oX P₁ P₂ K
  /-- The second factor has dual families. -/
  dual_family : ∀ {j q : ℕ}, q + j = finrank ℝ F →
    ∃ (m : ℕ) (φ : Fin m → (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ)
      (ψ : Fin m → (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ),
      (∀ k, φ k ∈ cocyclesOn Q₂ univ j) ∧ (∀ k, ψ k ∈ cocyclesOn Q₁ univ q) ∧
      ∀ α ∈ cocyclesOn Q₂ univ j,
        α - ∑ k, pairing oY (ψ k) α • φ k ∈ coboundariesOn Q₂ univ j

variable {oX : Orientation I X} {oY : Orientation J Y}
  {P₁ P₂ : (q : ℕ) → (x : X) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}
  {Q₁ Q₂ : (q : ℕ) → (y : Y) → Submodule ℝ (TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ)}
  {C₁ C₂ : (q : ℕ) → (z : X × Y) → Submodule ℝ (TangentSpace (I.prod J) z [⋀^Fin q]→L[ℝ] ℝ)}

variable (oX oY P₂ Q₂ C₁) in
/-- All integrals of a form against external products of a closed `P₂`-form with compact support
in `U` and a closed `Q₂`-form vanish. -/
def HasZeroExternalPeriods (U : Set X) {r : ℕ}
    (η : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin r]→L[ℝ] ℝ) : Prop :=
  ∀ i j, r + (i + j) = finrank ℝ E + finrank ℝ F → ∀ θ ∈ compactCocyclesIn P₂ U i,
    ∀ φ ∈ cocyclesOn Q₂ (univ : Set Y) j, pairing (oX.prod oY) η (externalWedge θ φ) = 0

variable (oX oY P₂ Q₂ C₁) in
/-- Near `K`, after shrinking, closed forms with zero periods are exact over the factor. -/
def IsExternallyDetermined (K : Set X) : Prop :=
  ∀ (r : ℕ) (U : Set X), IsOpen U → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
    ∀ η ∈ cocyclesOn C₁ (U ×ˢ (univ : Set Y)) r,
      HasZeroExternalPeriods oX oY P₂ Q₂ U η → η ∈ coboundariesOn C₁ (V ×ˢ univ) r

/-- A set with externally determined sets arbitrarily close above it is externally determined. -/
theorem isExternallyDetermined_of_forall_exists_between {K : Set X}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧
      IsExternallyDetermined oX oY P₂ Q₂ C₁ K') :
    IsExternallyDetermined oX oY P₂ Q₂ C₁ K := fun r U hU hKU => by
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨V, hV, hK'V, hVU, hI⟩ := hK' r U hU hK'U
  exact ⟨V, hV, hKK'.trans hK'V, hVU, hI⟩

/-- The empty set is externally determined. -/
theorem isExternallyDetermined_empty : IsExternallyDetermined oX oY P₂ Q₂ C₁ (∅ : Set X) := by
  refine fun r U _ _ => ⟨∅, isOpen_empty, subset_rfl, empty_subset U, fun η _ _ => ?_⟩
  cases r with
  | zero => exact fun z hz => hz.1.elim
  | succ l => exact ⟨0, Submodule.zero_mem _, fun z hz => hz.1.elim⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- The dimension of the product. -/
theorem finrank_prod_models : finrank ℝ (E × F) = finrank ℝ E + finrank ℝ F := finrank_prod

variable (oX oY) in
/-- A renamed degree of the second factor does not change a pairing. -/
theorem pairing_castForm_second {l m r : ℕ} (e : m = r)
    (δ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ)
    (T : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin m]→L[ℝ] ℝ) :
    pairing (oX.prod oY) δ (castForm e T) = pairing (oX.prod oY) δ T := by
  subst e
  rfl

namespace IsExternalPair

variable (h : IsExternalPair oX oY P₁ P₂ Q₁ Q₂ C₁ C₂)

include h in
/-- An external product with compact support in the first factor satisfies the second
condition. -/
theorem mem_compactFormsIn {U : Set X} {i j : ℕ}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ} (hθ : θ ∈ compactFormsIn P₂ U i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hφ : φ ∈ smoothFormsOn Q₂ univ j) :
    externalWedge θ φ ∈ compactFormsIn C₂ (U ×ˢ (univ : Set Y)) (i + j) := by
  have h' := externalWedge_mem_compactFormsIn (I := I) (J := J) (U := U) (θ := θ)
    ⟨fun x hx => ⟨(hθ.1 x hx).1, trivial⟩, hθ.2⟩
    (isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ y (mem_univ y)).1)
  exact ⟨fun z hz => ⟨(h'.1 z hz).1,
    h.wedge_right θ φ z (hθ.1 _ (mem_univ _)).2 (hφ _ (mem_univ _)).2⟩, h'.2⟩

include h in
/-- An external product of forms closed over an open set satisfies the first condition. -/
theorem mem_cocyclesOn {U : Set X} (hU : IsOpen U) {i j : ℕ}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ} (hθ : θ ∈ cocyclesOn P₁ U i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hφ : φ ∈ cocyclesOn Q₁ univ j) :
    externalWedge θ φ ∈ cocyclesOn C₁ (U ×ˢ (univ : Set Y)) (i + j) := by
  have h' := externalWedge_mem_cocyclesOn (I := I) (J := J) hU (θ := θ)
    ⟨fun x hx => ⟨(hθ.1 x hx).1, trivial⟩, hθ.2⟩
    (φ := φ) ⟨fun y hy => ⟨(hφ.1 y hy).1, trivial⟩, hφ.2⟩
  exact ⟨fun z hz => ⟨(h'.1 z hz).1,
    h.wedge_left θ φ z (hθ.1 _ hz.1).2 (hφ.1 _ (mem_univ _)).2⟩, h'.2⟩

include h in
/-- An external product with an exact second factor pairs to zero with a closed form. -/
theorem pairing_coboundary {l i j : ℕ} (hdim : l + (i + j) = finrank ℝ E + finrank ℝ F)
    {W : Set X} (hW : IsOpen W) {δ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ}
    (hδ : δ ∈ cocyclesOn C₁ (W ×ˢ (univ : Set Y)) l)
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ} (hθ : θ ∈ compactCocyclesIn P₂ W i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hφ : φ ∈ coboundariesOn Q₂ univ j) :
    pairing (oX.prod oY) δ (externalWedge θ φ) = 0 := by
  have hdim' := hdim.trans (finrank_prod_models (E := E) (F := F)).symm
  cases j with
  | zero =>
    rw [show φ = (0 : ℝ) • φ from funext fun y => by
      show φ y = (0 : ℝ) • φ y
      rw [hφ y (mem_univ y), smul_zero], externalWedge_smul_right,
      pairing_smul_right _ hdim', zero_smul]
  | succ j' =>
    obtain ⟨β, hβ, hβd⟩ := hφ
    have hβs : IsSmoothForm J β :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hβ y (mem_univ y)).1
    have hθs : IsSmoothForm I θ :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ.1.1 x (mem_univ x)).1
    have hd := extDeriv_externalWedge hθs hβs
    rw [show Manifold.extDeriv I θ = 0 from funext fun x => hθ.2.2 x (mem_univ x),
      externalWedge_zero_left, show Manifold.extDeriv J β = φ from
        funext fun y => hβd y (mem_univ y)] at hd
    have hkey : externalWedge θ φ = (-1 : ℝ) ^ i •
        Manifold.extDeriv (I.prod J) (externalWedge θ β) := by
      rw [hd, ← zero_smul ℝ (0 : (z : X × Y) →
        TangentSpace (I.prod J) z [⋀^Fin (i + 1 + j')]→L[ℝ] ℝ), castForm_smul, zero_smul,
        zero_add, smul_smul, ← mul_pow]
      simp
    rw [hkey, pairing_smul_right _ hdim']
    exact smul_eq_zero_of_right _ (pairing_coboundary_eq_zero h.stokes hdim'
      (hW.prod isOpen_univ) hδ ⟨_, h.mem_compactFormsIn hθ.1 hβ, fun _ => rfl⟩)

include h in
/-- An external product with an exact first factor pairs to zero with a closed form. -/
theorem pairing_coboundary_left {l i j : ℕ}
    (hdim : l + (i + 1 + j) = finrank ℝ E + finrank ℝ F) {W : Set X} (hW : IsOpen W)
    {δ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ}
    (hδ : δ ∈ cocyclesOn C₁ (W ×ˢ (univ : Set Y)) l)
    {τ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ} (hτ : τ ∈ compactFormsIn P₂ W i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hφ : φ ∈ cocyclesOn Q₂ univ j) :
    pairing (oX.prod oY) δ (externalWedge (Manifold.extDeriv I τ) φ) = 0 := by
  have hd := extDeriv_externalWedge
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hτ.1 x (mem_univ x)).1)
    (isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1)
  rw [show Manifold.extDeriv J φ = (0 : ℝ) • Manifold.extDeriv J φ from funext fun y => by
      show Manifold.extDeriv J φ y = (0 : ℝ) • Manifold.extDeriv J φ y
      rw [hφ.2 y (mem_univ y), smul_zero],
    externalWedge_smul_right, zero_smul, smul_zero, add_zero] at hd
  rw [← pairing_castForm_second oX oY (Nat.add_right_comm i 1 j), ← hd]
  exact pairing_coboundary_eq_zero h.stokes
    (show l + (i + j + 1) = finrank ℝ (E × F) by rw [finrank_prod_models]; omega)
    (hW.prod isOpen_univ) hδ ⟨_, h.mem_compactFormsIn hτ hφ.1, fun _ => rfl⟩

include h in
/-- The pairing with an external product is linear in the classes of the second factor. -/
theorem pairing_eq_sum {l i j : ℕ} (hdim : l + (i + j) = finrank ℝ E + finrank ℝ F)
    {W : Set X}
    (hW : IsOpen W) {δ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ}
    (hδ : δ ∈ cocyclesOn C₁ (W ×ˢ (univ : Set Y)) l)
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn P₂ W i)
    {ι : Type*} [Fintype ι] {φs : ι → (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hφs : ∀ k, φs k ∈ cocyclesOn Q₂ univ j)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn Q₂ univ j) {c : ι → ℝ}
    (hc : φ - ∑ k, c k • φs k ∈ coboundariesOn Q₂ univ j) :
    pairing (oX.prod oY) δ (externalWedge θ φ) =
      ∑ k, c k * pairing (oX.prod oY) δ (externalWedge θ (φs k)) := by
  have hdim' := hdim.trans (finrank_prod_models (E := E) (F := F)).symm
  have hsm : ∀ {α : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ},
      α ∈ cocyclesOn Q₂ univ j →
        externalWedge θ α ∈ compactFormsIn C₂
          (W ×ˢ (univ : Set Y)) (i + j) := fun hα =>
    h.mem_compactFormsIn hθ.1 hα.1
  let R : cocyclesOn Q₂ univ j →ₗ[ℝ] ℝ :=
    { toFun := fun α => pairing (oX.prod oY) δ (externalWedge θ α.1)
      map_add' := fun α α' => by
        show pairing _ δ (externalWedge θ (α.1 + α'.1)) = _
        rw [externalWedge_add_right]
        exact pairing_add_right _ hdim' (hW.prod isOpen_univ) hδ.1 (hsm α.2) (hsm α'.2)
      map_smul' := fun t α => by
        show pairing _ δ (externalWedge θ (t • α.1)) = _
        rw [externalWedge_smul_right]
        exact pairing_smul_right _ hdim' t δ _ }
  set d : cocyclesOn Q₂ univ j :=
    ⟨φ, hφ⟩ - ∑ k, c k • ⟨φs k, hφs k⟩ with hd
  have hval : d.1 = φ - ∑ k, c k • φs k := by simp [hd]
  have hR : R d = 0 := h.pairing_coboundary hdim hW hδ hθ (hval ▸ hc)
  rw [hd, map_sub, map_sum, sub_eq_zero] at hR
  refine hR.trans ?_
  simp only [map_smul, smul_eq_mul]
  rfl

/-- The pairing with a finite sum is the sum of the pairings. -/
theorem pairing_sum_left {l q : ℕ} (hdim : l + q = finrank ℝ E + finrank ℝ F) {W : Set X}
    (hW : IsOpen W)
    {ι : Type*} (t : Finset ι)
    {S : ι → (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ}
    (hS : ∀ k ∈ t, S k ∈ cocyclesOn C₁
      (W ×ˢ (univ : Set Y)) l)
    {θ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ compactFormsIn C₂ (W ×ˢ (univ : Set Y)) q) :
    pairing (oX.prod oY) (∑ k ∈ t, S k) θ = ∑ k ∈ t, pairing (oX.prod oY) (S k) θ := by
  classical
  have hdim' := hdim.trans finrank_prod_models.symm
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ
      (0 : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ),
      pairing_smul_left _ hdim', zero_smul]
  | insert k u hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      pairing_add_left _ hdim' (hW.prod isOpen_univ) (hS k (Finset.mem_insert_self k u)).1
        (Submodule.sum_mem _ fun i hi => hS i (Finset.mem_insert_of_mem hi)).1 hθ,
      ih fun i hi => hS i (Finset.mem_insert_of_mem hi)]

include h in
/-- **Correction in one degree.**  Near two compact sets, a closed form over the intersection
whose pairings vanish on the classes killed in both pieces is matched, on the test forms with
second factor of degree `j`, by the difference of closed forms over the two pieces which pair to
zero with the other test forms. -/
theorem exists_correction {K₁ K₂ V₁ V₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hKV₁ : K₁ ⊆ V₁) (hKV₂ : K₂ ⊆ V₂) (l j : ℕ) :
    ∃ V₁' V₂', IsOpen V₁' ∧ K₁ ⊆ V₁' ∧ V₁' ⊆ V₁ ∧ IsOpen V₂' ∧ K₂ ⊆ V₂' ∧ V₂' ⊆ V₂ ∧
      ∀ δ ∈ cocyclesOn C₁
          ((V₁ ∩ V₂) ×ˢ (univ : Set Y)) l,
        (∀ i, l + (i + j) = finrank ℝ E + finrank ℝ F → ∀ θ ∈ compactCocyclesIn P₂ (V₁ ∩ V₂) i,
          θ ∈ compactCoboundariesIn P₂ V₁ i →
          θ ∈ compactCoboundariesIn P₂ V₂ i →
          ∀ φ ∈ cocyclesOn Q₂ univ j,
            pairing (oX.prod oY) δ (externalWedge θ φ) = 0) →
        ∃ S₁ ∈ cocyclesOn C₁ (V₁' ×ˢ (univ : Set Y)) l,
          ∃ S₂ ∈ cocyclesOn C₁ (V₂' ×ˢ (univ : Set Y)) l,
            ∀ i j', l + (i + j') = finrank ℝ E + finrank ℝ F →
              ∀ θ ∈ compactCocyclesIn P₂ (V₁' ∩ V₂') i,
              ∀ φ ∈ cocyclesOn Q₂ univ j',
                pairing (oX.prod oY) S₁ (externalWedge θ φ) -
                    pairing (oX.prod oY) S₂ (externalWedge θ φ) =
                  if j' = j then pairing (oX.prod oY) δ (externalWedge θ φ) else 0 := by
  by_cases hp : ∃ p, p ≤ finrank ℝ E ∧ p + (finrank ℝ F - j) = l ∧ j ≤ finrank ℝ F
  swap
  · refine ⟨V₁, V₂, hV₁, hKV₁, subset_rfl, hV₂, hKV₂, subset_rfl, fun δ _ _ => ⟨0,
      Submodule.zero_mem _, 0, Submodule.zero_mem _, fun i j' hd θ hθ φ hφ => ?_⟩⟩
    rw [sub_self]
    split_ifs with hj
    · subst hj
      have hdim' := hd.trans (finrank_prod_models (E := E) (F := F)).symm
      have hzero : externalWedge θ φ = (0 : ℝ) • externalWedge θ φ := by
        by_cases hi : finrank ℝ E < i
        · rw [show θ = (0 : ℝ) • θ from funext fun x =>
            (eq_zero_of_finrank_lt hi _).trans
              (eq_zero_of_finrank_lt hi _).symm, externalWedge_smul_left,
            zero_smul, zero_smul]
        · have hj' : finrank ℝ F < j' := by
            by_contra h
            exact hp ⟨finrank ℝ E - i, by omega, by omega, by omega⟩
          rw [show φ = (0 : ℝ) • φ from funext fun y =>
            (eq_zero_of_finrank_lt hj' _).trans
              (eq_zero_of_finrank_lt hj' _).symm, externalWedge_smul_right,
            zero_smul, zero_smul]
      rw [hzero, pairing_smul_right _ hdim', zero_smul]
    · rfl
  obtain ⟨p, hpa, hpl, hjb⟩ := hp
  set q := finrank ℝ F - j with hq
  set i₀ := finrank ℝ E - p with hi₀
  have hpa' : p + i₀ = finrank ℝ E := by omega
  have hqj : q + j = finrank ℝ F := by omega
  have hdimX : p + i₀ = finrank ℝ (E) :=
    hpa'
  have hdimY : q + j = finrank ℝ (F) :=
    hqj
  have hdim : l + (i₀ + j) = finrank ℝ E + finrank ℝ F := by omega
  have hdim' := hdim.trans (finrank_prod_models (E := E) (F := F)).symm
  obtain ⟨V₁', hV₁', hKV₁', hV₁'V, -, hS₁⟩ :=
    h.duality K₁ hK₁ p i₀ hdimX V₁ hV₁ hKV₁
  obtain ⟨V₂', hV₂', hKV₂', hV₂'V, -, hS₂⟩ :=
    h.duality K₂ hK₂ p i₀ hdimX V₂ hV₂ hKV₂
  obtain ⟨m, φs, ψs, hφs, hψs, hdual⟩ := h.dual_family hqj
  refine ⟨V₁', V₂', hV₁', hKV₁', hV₁'V, hV₂', hKV₂', hV₂'V, fun δ hδ hker => ?_⟩
  have hV₁₂ : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
  set Z := compactCocyclesIn P₂ (V₁ ∩ V₂) i₀
  set B₁ := compactCoboundariesIn P₂ V₁ i₀
  set B₂ := compactCoboundariesIn P₂ V₂ i₀
  let L : Fin m → Z →ₗ[ℝ] ℝ := fun k =>
    { toFun := fun θ => pairing (oX.prod oY) δ (externalWedge θ.1 (φs k))
      map_add' := fun θ θ' => by
        show pairing _ δ (externalWedge (θ.1 + θ'.1) (φs k)) = _
        rw [externalWedge_add_left]
        exact pairing_add_right _ hdim' (hV₁₂.prod isOpen_univ) hδ.1
          (h.mem_compactFormsIn θ.2.1 (hφs k).1)
          (h.mem_compactFormsIn θ'.2.1 (hφs k).1)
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
  have hmem : ∀ {V : Set X}, IsOpen V → ∀ {T}, T ∈ cocyclesOn P₁ V p →
      ∀ k, castForm hpl (externalWedge T (ψs k)) ∈ cocyclesOn C₁
        (V ×ˢ (univ : Set Y)) l := fun hV T hT k =>
    castForm_mem_cocyclesOn hpl (h.mem_cocyclesOn hV hT (hψs k))
  refine ⟨∑ k, castForm hpl (externalWedge (A k) (ψs k)),
    Submodule.sum_mem _ fun k _ => hmem hV₁' (hA k) k,
    ∑ k, castForm hpl (externalWedge (C k) (ψs k)),
    Submodule.sum_mem _ fun k _ => hmem hV₂' (hC k) k,
    fun i j' hd θ hθ φ hφ => ?_⟩
  have hφsmooth : IsSmoothForm J φ :=
    isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
  have hθ₁ := compactCocyclesIn_mono (inter_subset_left : V₁' ∩ V₂' ⊆ V₁') i hθ
  have hθ₂ := compactCocyclesIn_mono (inter_subset_right : V₁' ∩ V₂' ⊆ V₂') i hθ
  rw [pairing_sum_left hd hV₁' _ (fun k _ => hmem hV₁' (hA k) k)
      (h.mem_compactFormsIn hθ₁.1 hφ.1),
    pairing_sum_left hd hV₂' _ (fun k _ => hmem hV₂' (hC k) k)
      (h.mem_compactFormsIn hθ₂.1 hφ.1)]
  have hcast : ∀ T : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ, ∀ k,
      pairing (oX.prod oY) (castForm hpl (externalWedge T (ψs k))) (externalWedge θ φ) =
        pairing (oX.prod oY) (externalWedge T (ψs k)) (externalWedge θ φ) := fun T k => by
    rw [pairing, wedgeForms_castForm_left, integral_castForm]
    rfl
  simp only [hcast]
  split_ifs with hj
  swap
  · have hz : ∀ T : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ, ∀ k,
        pairing (oX.prod oY) (externalWedge T (ψs k)) (externalWedge θ φ) = 0 := fun T k =>
      pairing_externalWedge_eq_zero oX oY (by omega) (by omega)
    simp [hz]
  subst hj
  obtain rfl : i = i₀ := by omega
  have hsub : V₁' ∩ V₂' ⊆ V₁ ∩ V₂ := inter_subset_inter hV₁'V hV₂'V
  have hθ₁₂ := compactCocyclesIn_mono hsub _ hθ
  have hψc : ∀ k, ContinuousInCharts J (wedgeForms (ψs k) φ) := fun k =>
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
  exact (h.pairing_eq_sum hdim hV₁₂ hδ hθ₁₂ hφs hφ (hdual φ hφ)).symm

include h in
/-- A primitive over a piece pairs with the product of an exact form with compact support in the
piece and a closed form as the form does with the product of the primitives. -/
theorem pairing_primitive {l i j : ℕ} (hdim : l + 1 + (i + j) = finrank ℝ E + finrank ℝ F)
    {W : Set X}
    (hW : IsOpen W)
    {η : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin (l + 1)]→L[ℝ] ℝ}
    {α : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin l]→L[ℝ] ℝ}
    (hα : α ∈ smoothFormsOn C₁ (W ×ˢ (univ : Set Y)) l)
    (hαd : ∀ z ∈ W ×ˢ (univ : Set Y), Manifold.extDeriv (I.prod J) α z = η z)
    {τ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    (hτ : τ ∈ compactFormsIn P₂ W i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn Q₂ univ j) :
    (-1 : ℝ) ^ l * pairing (oX.prod oY) α (externalWedge (Manifold.extDeriv I τ) φ) =
      -pairing (oX.prod oY) η (externalWedge τ φ) := by
  have hφs : IsSmoothForm J φ :=
    isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
  have hτs : IsSmoothForm I τ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hτ.1 x (mem_univ x)).1
  have hd := extDeriv_externalWedge hτs hφs
  rw [show Manifold.extDeriv J φ = (0 : ℝ) • Manifold.extDeriv J φ from funext fun y => by
      show Manifold.extDeriv J φ y = (0 : ℝ) • Manifold.extDeriv J φ y
      rw [hφ.2 y (mem_univ y), smul_zero],
    externalWedge_smul_right, zero_smul, smul_zero, add_zero] at hd
  have hW' := hW.prod (isOpen_univ (X := Y))
  have hτφ := h.mem_compactFormsIn hτ hφ.1
  have h := pairing_extDeriv_left h.stokes
    (show l + (i + j) + 1 = finrank ℝ (E × F) by
      rw [finrank_prod_models]; omega) hW' hα hτφ
  rw [hd, pairing_castForm_second oX oY] at h
  obtain ⟨K, -, hKW, h0⟩ := hτφ.2
  have hη : pairing (oX.prod oY) (Manifold.extDeriv (I.prod J) α) (externalWedge τ φ) =
      pairing (oX.prod oY) η (externalWedge τ φ) :=
    congrArg (integral _ _) (wedgeForms_congr fun z => by
      by_cases hz : z ∈ K
      · exact Or.inl (hαd z (hKW hz))
      · exact Or.inr (h0 z hz))
  rw [hη] at h
  linarith

include h in
/-- **Mayer-Vietoris for periods.**  A union of two compact period determined sets with period
determined intersection is period determined. -/
theorem union {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsExternallyDetermined oX oY P₂ Q₂ C₁ K₁) (h₂ : IsExternallyDetermined oX oY P₂ Q₂ C₁ K₂)
    (h₁₂ : IsExternallyDetermined oX oY P₂ Q₂ C₁ (K₁ ∩ K₂)) :
    IsExternallyDetermined oX oY P₂ Q₂ C₁ (K₁ ∪ K₂) := by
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
      h.exists_correction hK₁ hK₂ hV₁ hV₂ hKV₁ hKV₂ l j
    set t := Finset.range (finrank ℝ F + 1)
    set V₁' := V₁ ∩ ⋂ j ∈ t, A j
    set V₂' := V₂ ∩ ⋂ j ∈ t, B j
    have hV₁' : IsOpen V₁' := hV₁.inter (isOpen_biInter_finset fun j _ => hA j)
    have hV₂' : IsOpen V₂' := hV₂.inter (isOpen_biInter_finset fun j _ => hB j)
    have hAj : ∀ j ∈ t, V₁' ⊆ A j := fun j hj => inter_subset_right.trans (biInter_subset_of_mem hj)
    have hBj : ∀ j ∈ t, V₂' ⊆ B j := fun j hj => inter_subset_right.trans (biInter_subset_of_mem hj)
    obtain ⟨W, hW, hKW, -, hI⟩ := h₁₂ l (V₁' ∩ V₂') (hV₁'.inter hV₂') (inter_subset_inter
      (subset_inter hKV₁ (subset_iInter₂ fun j _ => hKA j))
      (subset_inter hKV₂ (subset_iInter₂ fun j _ => hKB j)))
    obtain ⟨f, hf, hf0, hf1, hfW⟩ := exists_cutoff (I := I) hK₁ hK₂ hW hKW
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
    have hδ : α₁ - α₂ ∈ cocyclesOn C₁
        ((V₁ ∩ V₂) ×ˢ (univ : Set Y)) l :=
      ⟨Submodule.sub_mem _ (smoothFormsOn_anti hl₁ l hα₁) (smoothFormsOn_anti hl₂ l hα₂),
        fun z hz => by
          rw [extDeriv_sub_apply (U := (V₁ ∩ V₂) ×ˢ (univ : Set Y)) (smoothFormsOn_anti hl₁ l hα₁)
            (smoothFormsOn_anti hl₂ l hα₂) hz, hα₁d z (hl₁ hz), hα₂d z (hl₂ hz), sub_self]⟩
    -- the difference of the primitives kills what is exact in both pieces
    have hker : ∀ j i, l + (i + j) = finrank ℝ E + finrank ℝ F →
        ∀ θ ∈ compactCocyclesIn P₂ (V₁ ∩ V₂) i,
        θ ∈ compactCoboundariesIn P₂ V₁ i →
        θ ∈ compactCoboundariesIn P₂ V₂ i →
        ∀ φ ∈ cocyclesOn Q₂ univ j,
          pairing (oX.prod oY) (α₁ - α₂) (externalWedge θ φ) = 0 := by
      intro j i hd θ hθ hθ₁ hθ₂ φ hφ
      have hd' := hd.trans (finrank_prod_models (E := E) (F := F)).symm
      have hφs : IsSmoothForm J φ :=
        isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
      cases i with
      | zero =>
        rw [show θ = (0 : ℝ) • θ by rw [show θ = 0 from hθ₁, smul_zero], externalWedge_smul_left,
          pairing_smul_right _ hd', zero_smul]
      | succ i' =>
        obtain ⟨τ₁, hτ₁, hτ₁d⟩ := hθ₁
        obtain ⟨τ₂, hτ₂, hτ₂d⟩ := hθ₂
        rw [pairing_sub_left _ hd' (hV₁₂.prod isOpen_univ) (smoothFormsOn_anti hl₁ l hα₁)
          (smoothFormsOn_anti hl₂ l hα₂) (h.mem_compactFormsIn hθ.1 hφ.1)]
        have hd₁ : l + 1 + (i' + j) = finrank ℝ E + finrank ℝ F := by omega
        have e₁ := h.pairing_primitive hd₁ hV₁ hα₁ hα₁d hτ₁ hφ
        have e₂ := h.pairing_primitive hd₁ hV₂ hα₂ hα₂d hτ₂ hφ
        rw [show Manifold.extDeriv I τ₁ = θ from funext hτ₁d] at e₁
        rw [show Manifold.extDeriv I τ₂ = θ from funext hτ₂d] at e₂
        have hb₁ := compactFormsIn_mono hV₁U i' hτ₁
        have hb₂ := compactFormsIn_mono hV₂U i' hτ₂
        have hρ : τ₁ - τ₂ ∈ compactCocyclesIn P₂ U i' :=
          ⟨Submodule.sub_mem _ hb₁ hb₂, Submodule.sub_mem _ hτ₁.1 hτ₂.1, fun x hx => by
            rw [extDeriv_sub_apply hτ₁.1 hτ₂.1 hx, hτ₁d x, hτ₂d x, sub_self]⟩
        have hp := h0 i' j hd₁ _ hρ φ hφ
        have hsplit : pairing (oX.prod oY) η (externalWedge τ₁ φ) =
            pairing (oX.prod oY) η (externalWedge (τ₁ - τ₂) φ) +
              pairing (oX.prod oY) η (externalWedge τ₂ φ) := by
          rw [← pairing_add_right _ (hd₁.trans finrank_prod_models.symm)
            (hU.prod isOpen_univ) hη.1
            (h.mem_compactFormsIn (Submodule.sub_mem _ hb₁ hb₂) hφ.1)
            (h.mem_compactFormsIn hb₂ hφ.1), ← externalWedge_add_left, sub_add_cancel]
        rw [hp, zero_add] at hsplit
        rw [hsplit, ← e₂] at e₁
        rw [mul_left_cancel₀ (pow_ne_zero l (by norm_num : (-1 : ℝ) ≠ 0)) e₁, sub_self]
    choose S hS S' hS' hSv using fun j => hcorr j (α₁ - α₂) hδ (hker j)
    have hS₁ : ∀ j ∈ t, S j ∈ cocyclesOn C₁
        (V₁' ×ˢ (univ : Set Y)) l := fun j hj =>
      cocyclesOn_anti (prod_mono (hAj j hj) subset_rfl) l
        (hS j)
    have hS₂ : ∀ j ∈ t, S' j ∈ cocyclesOn C₁
        (V₂' ×ˢ (univ : Set Y)) l := fun j hj =>
      cocyclesOn_anti (prod_mono (hBj j hj) subset_rfl) l
        (hS' j)
    set a₁ := α₁ - ∑ j ∈ t, S j
    set a₂ := α₂ - ∑ j ∈ t, S' j
    have hsS₁ := Submodule.sum_mem _ hS₁
    have hsS₂ := Submodule.sum_mem _ hS₂
    have hA₁ : V₁' ×ˢ (univ : Set Y) ⊆ V₁ ×ˢ univ := prod_mono inter_subset_left subset_rfl
    have hA₂ : V₂' ×ˢ (univ : Set Y) ⊆ V₂ ×ˢ univ := prod_mono inter_subset_left subset_rfl
    have ha₁ : a₁ ∈ smoothFormsOn C₁
        (V₁' ×ˢ (univ : Set Y)) l := Submodule.sub_mem _ (smoothFormsOn_anti hA₁ l hα₁) hsS₁.1
    have ha₂ : a₂ ∈ smoothFormsOn C₁
        (V₂' ×ˢ (univ : Set Y)) l := Submodule.sub_mem _ (smoothFormsOn_anti hA₂ l hα₂) hsS₂.1
    have ha₁d : ∀ z ∈ V₁' ×ˢ (univ : Set Y),
        Manifold.extDeriv (I.prod J) a₁ z = η z := fun z hz => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hA₁ l hα₁) hsS₁.1 hz, hsS₁.2 z hz,
        hα₁d z (hA₁ hz), sub_zero]
    have ha₂d : ∀ z ∈ V₂' ×ˢ (univ : Set Y),
        Manifold.extDeriv (I.prod J) a₂ z = η z := fun z hz => by
      rw [extDeriv_sub_apply (smoothFormsOn_anti hA₂ l hα₂) hsS₂.1 hz, hsS₂.2 z hz,
        hα₂d z (hA₂ hz), sub_zero]
    have hl₁' : (V₁' ∩ V₂') ×ˢ (univ : Set Y) ⊆ V₁' ×ˢ univ :=
      prod_mono inter_subset_left subset_rfl
    have hl₂' : (V₁' ∩ V₂') ×ˢ (univ : Set Y) ⊆ V₂' ×ˢ univ :=
      prod_mono inter_subset_right subset_rfl
    have hex : a₁ - a₂ ∈ coboundariesOn C₁
        (W ×ˢ (univ : Set Y)) l := by
      refine hI _ ⟨Submodule.sub_mem _ (smoothFormsOn_anti hl₁' l ha₁)
        (smoothFormsOn_anti hl₂' l ha₂), fun z hz => by
          rw [extDeriv_sub_apply (U := (V₁' ∩ V₂') ×ˢ (univ : Set Y))
            (smoothFormsOn_anti hl₁' l ha₁) (smoothFormsOn_anti hl₂' l ha₂) hz,
            ha₁d z (hl₁' hz), ha₂d z (hl₂' hz), sub_self]⟩ fun i j hd θ hθ φ hφ => ?_
      have hW₁₂ := (hV₁'.inter hV₂').prod (isOpen_univ (X := Y))
      have hd' := hd.trans (finrank_prod_models (E := E) (F := F)).symm
      have hφs : IsSmoothForm J φ :=
        isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
      have hc := h.mem_compactFormsIn hθ.1 hφ.1
      have hsub : (V₁' ∩ V₂') ×ˢ (univ : Set Y) ⊆ (V₁ ∩ V₂) ×ˢ univ :=
        prod_mono (inter_subset_inter inter_subset_left inter_subset_left) subset_rfl
      have h₁ := fun j (hj : j ∈ t) => cocyclesOn_anti hl₁' l (hS₁ j hj)
      have h₂ := fun j (hj : j ∈ t) => cocyclesOn_anti hl₂' l (hS₂ j hj)
      rw [show a₁ - a₂ = (α₁ - α₂) - (∑ j ∈ t, S j - ∑ j ∈ t, S' j) by simp only [a₁, a₂]; abel,
        pairing_sub_left _ hd' hW₁₂ (smoothFormsOn_anti hsub l hδ.1)
          (Submodule.sub_mem _ (Submodule.sum_mem _ h₁).1 (Submodule.sum_mem _ h₂).1) hc,
        pairing_sub_left _ hd' hW₁₂ (Submodule.sum_mem _ h₁).1 (Submodule.sum_mem _ h₂).1 hc,
        pairing_sum_left hd (hV₁'.inter hV₂') t h₁ hc,
        pairing_sum_left hd (hV₁'.inter hV₂') t h₂ hc, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun k hk => hSv k i j hd θ
          (compactCocyclesIn_mono (inter_subset_inter (hAj k hk) (hBj k hk)) i hθ) φ hφ,
        Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [show φ = (0 : ℝ) • φ from funext fun y =>
          (eq_zero_of_finrank_lt (by simp [t] at hj; omega) _).trans
            (eq_zero_of_finrank_lt (by simp [t] at hj; omega) _).symm, externalWedge_smul_right,
          pairing_smul_right _ hd', zero_smul, sub_zero]
    have hfst : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ fun z : X × Y => f z.1 :=
      hf.comp contMDiff_fst
    have hint : ∀ c : ℝ, (interior {x | f x = c} ∪ W) ×ˢ (univ : Set Y) ⊆
        interior {z : X × Y | f z.1 = c} ∪ W ×ˢ univ := fun c z hz => by
      rcases hz.1 with h | h
      · exact Or.inl (preimage_interior_subset_interior_preimage continuous_fst h)
      · exact Or.inr ⟨h, trivial⟩
    rw [union_prod]
    exact exists_glued_primitive h.stable
      ((hV₁'.inter (isOpen_interior.union hW)).prod isOpen_univ)
      ((hV₂'.inter (isOpen_interior.union hW)).prod isOpen_univ) (hW.prod isOpen_univ) hfst
      ((prod_mono inter_subset_right subset_rfl).trans (hint 0))
      ((prod_mono inter_subset_right subset_rfl).trans (hint 1))
      (fun z hz => ⟨hfW ⟨hz.1.1.2, hz.2.1.2⟩, trivial⟩)
      (smoothFormsOn_anti (prod_mono inter_subset_left subset_rfl) l ha₁)
      (fun z hz => ha₁d z ⟨hz.1.1, trivial⟩)
      (smoothFormsOn_anti (prod_mono inter_subset_left subset_rfl) l ha₂)
      (fun z hz => ha₂d z ⟨hz.1.1, trivial⟩) hex


end IsExternalPair

end Manifold.LocalCohomology
