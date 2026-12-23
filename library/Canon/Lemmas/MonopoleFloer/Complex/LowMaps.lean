/-
Maps between graded complexes in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Equivalence

/-!
# Maps between complexes in low degrees

Suppose that two graded complexes are the parts in low degrees of larger ones.  The entries of a
homogeneous map between the larger complexes define a map between the smaller ones, which has the
same properties in low degrees.  If maps there and back lead to still larger complexes and are
inclusions up to homotopies, then their entries define maps which are inverse to each other in low
degrees.

## Main definitions

* `MonopoleFloer.IsLowInclusion`: a complex is the part in low degrees of another one.
* `MonopoleFloer.lowMap`: the entries of a map.

## Main results

* `MonopoleFloer.IsLowInclusion.comp_sub`: inverse maps.
* `MonopoleFloer.IsLowInclusion.lowMap_action`: maps which commute with an action on homology.
* `MonopoleFloer.IsLowInclusion.action_sub_mem_range`: equal actions.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' G₀ G₁ G₂ G₃ : Type*}

/-- The map `i` of the generators makes the complex with the differential `δ` a part of the one with
`δ'` which contains all chains of degree at most `m`. -/
structure IsLowInclusion (m : ℤ) (deg : G → ℤ) (δ : Module.End R (G →₀ R)) (deg' : G' → ℤ)
    (δ' : Module.End R (G' →₀ R)) (i : G → G') : Prop where
  injective : Function.Injective i
  degree_eq (x : G) : deg' (i x) = deg x
  mem_range (y : G') : deg' y ≤ m → y ∈ Set.range i
  map_differential (x : G →₀ R) : lmapDomain R R i (δ x) = δ' (lmapDomain R R i x)

/-- The entries of a linear map at some of the generators. -/
def lowMap (i : G → G₀) {j : G' → G₁} (hj : Function.Injective j)
    (F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)) : (G →₀ R) →ₗ[R] (G' →₀ R) :=
  lcomapDomain j hj ∘ₗ F ∘ₗ lmapDomain R R i

theorem lowMap_single_apply (i : G → G₀) {j : G' → G₁} (hj : Function.Injective j)
    (F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)) (x : G) (y : G') :
    lowMap i hj F (single x 1) y = F (single (i x) 1) (j y) := by
  rw [lowMap, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  rfl

variable {m m' k r : ℤ} {deg : G → ℤ} {δ : Module.End R (G →₀ R)} {deg' : G' → ℤ}
  {δ' : Module.End R (G' →₀ R)} {deg₀ : G₀ → ℤ} {δ₀ : Module.End R (G₀ →₀ R)}
  {deg₁ : G₁ → ℤ} {δ₁ : Module.End R (G₁ →₀ R)} {deg₂ : G₂ → ℤ} {δ₂ : Module.End R (G₂ →₀ R)}
  {deg₃ : G₃ → ℤ} {δ₃ : Module.End R (G₃ →₀ R)} {i₀ : G → G₀} {i₁ : G' → G₁} {i₂ : G → G₂}
  {i₃ : G' → G₃}

private theorem HasDegree.apply_mem_le {F : (G →₀ R) →ₗ[R] (G' →₀ R)} (hF : HasDegree deg deg' r F)
    {l : ℤ} (hl : k + r ≤ l) {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ k}) :
    F x ∈ supported R R {y | deg' y ≤ l} :=
  hF.apply_mem (fun a (ha : deg a ≤ k) b hb => show deg' b ≤ l by omega) hx

/-- In low degrees a homogeneous map is determined by its entries there. -/
theorem IsLowInclusion.lmapDomain_lowMap (h₀ : IsLowInclusion m deg δ deg₀ δ₀ i₀)
    (h₁ : IsLowInclusion m' deg' δ' deg₁ δ₁ i₁) {F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)}
    (hF : HasDegree deg₀ deg₁ r F) {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ k})
    (hk : k + r ≤ m') :
    lmapDomain R R i₁ (lowMap i₀ h₁.injective F x) = F (lmapDomain R R i₀ x) := by
  refine mapDomain_comapDomain _ h₁.injective _ ?_
  have h2 : lmapDomain R R i₀ x ∈ supported R R {y | deg₀ y ≤ k} := by
    refine supported_mono ?_ ((lmapDomain_supported R R i₀ _).le ⟨x, hx, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    exact (h₀.degree_eq a).trans_le ha
  exact hF.apply_mem (fun a (ha : deg₀ a ≤ k) b hb => h₁.mem_range b (by omega)) h2

/-- The entries of a homogeneous map are homogeneous. -/
theorem IsLowInclusion.hasDegree_lowMap (h₀ : IsLowInclusion m deg δ deg₀ δ₀ i₀)
    (h₁ : IsLowInclusion m' deg' δ' deg₁ δ₁ i₁) {F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)}
    (hF : HasDegree deg₀ deg₁ r F) : HasDegree deg deg' r (lowMap i₀ h₁.injective F) := by
  intro x y hy
  rw [Finset.mem_coe, mem_support_iff, lowMap_single_apply] at hy
  have h := hF (i₀ x) (mem_support_iff.2 hy)
  rw [Set.mem_ofPred_eq, h₀.degree_eq, h₁.degree_eq] at h
  exact h

section

variable (h₀ : IsLowInclusion m deg δ deg₀ δ₀ i₀) (h₁ : IsLowInclusion m' deg' δ' deg₁ δ₁ i₁)
  (hδ : HasDegree deg deg (-1) δ) {F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)}
include h₀ hδ

/-- Chain maps in low degrees. -/
theorem IsLowInclusion.lowMap_differential (hk : k ≤ m') (hF : HasDegree deg₀ deg₁ 0 F)
    (hFδ : ∀ x, F (δ₀ x) = δ₁ (F x)) {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ k}) :
    lowMap i₀ h₁.injective F (δ x) = δ' (lowMap i₀ h₁.injective F x) := by
  have hδx := hδ.apply_mem_le (l := k) (by omega) hx
  refine mapDomain_injective h₁.injective ?_
  change lmapDomain R R i₁ _ = lmapDomain R R i₁ _
  rw [h₀.lmapDomain_lowMap h₁ hF hδx (by omega), h₁.map_differential,
    h₀.lmapDomain_lowMap h₁ hF hx (by omega), h₀.map_differential, hFδ]

/-- Homotopies in low degrees. -/
theorem IsLowInclusion.lowMap_homotopy (hk : k < m') {H : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)}
    (hH : HasDegree deg₀ deg₁ 1 H) {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ k})
    {y : G' →₀ R}
    (h : lmapDomain R R i₁ y = δ₁ (H (lmapDomain R R i₀ x)) + H (δ₀ (lmapDomain R R i₀ x))) :
    y = δ' (lowMap i₀ h₁.injective H x) + lowMap i₀ h₁.injective H (δ x) := by
  have hδx := hδ.apply_mem_le (l := k) (by omega) hx
  refine mapDomain_injective h₁.injective (h.trans ?_)
  change _ = lmapDomain R R i₁ _
  rw [map_add, h₁.map_differential, h₀.lmapDomain_lowMap h₁ hH hx (by omega),
    h₀.lmapDomain_lowMap h₁ hH hδx (by omega), h₀.map_differential]

end

/-- The inclusion of the low degrees into a larger complex. -/
private theorem lmapDomain_lmapDomain {e : G₀ → G₂} (he : ∀ x, e (i₀ x) = i₂ x) (x : G →₀ R) :
    lmapDomain R R e (lmapDomain R R i₀ x) = lmapDomain R R i₂ x := by
  simp only [lmapDomain_apply, ← mapDomain_comp]
  exact congrArg (mapDomain · x) (funext he)

/-- **Inverse maps in low degrees.**  The maps `F` and `A` there and back, and `A` and `F'`, are
inclusions up to homotopies. -/
theorem IsLowInclusion.comp_sub (h₀ : IsLowInclusion m deg δ deg₀ δ₀ i₀)
    (h₁ : IsLowInclusion m' deg' δ' deg₁ δ₁ i₁) (h₂ : IsLowInclusion m deg δ deg₂ δ₂ i₂)
    (h₃ : IsLowInclusion m' deg' δ' deg₃ δ₃ i₃) (hδ : HasDegree deg deg (-1) δ)
    (hδ' : HasDegree deg' deg' (-1) δ') (hk : k < m) (hk' : k < m')
    {e : G₀ → G₂} (he : ∀ x, e (i₀ x) = i₂ x) {e' : G₁ → G₃} (he' : ∀ x, e' (i₁ x) = i₃ x)
    {F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)} (hF : HasDegree deg₀ deg₁ 0 F) (hFδ : ∀ x, F (δ₀ x) = δ₁ (F x))
    {A : (G₁ →₀ R) →ₗ[R] (G₂ →₀ R)} (hA : HasDegree deg₁ deg₂ 0 A) (hAδ : ∀ x, A (δ₁ x) = δ₂ (A x))
    {F' : (G₂ →₀ R) →ₗ[R] (G₃ →₀ R)} (hF' : HasDegree deg₂ deg₃ 0 F')
    (hFδ' : ∀ x, F' (δ₂ x) = δ₃ (F' x))
    {H : (G₀ →₀ R) →ₗ[R] (G₂ →₀ R)} (hH : HasDegree deg₀ deg₂ 1 H)
    (hAF : ∀ x, A (F x) - lmapDomain R R e x = δ₂ (H x) + H (δ₀ x))
    {H' : (G₁ →₀ R) →ₗ[R] (G₃ →₀ R)} (hH' : HasDegree deg₁ deg₃ 1 H')
    (hFA : ∀ x, F' (A x) - lmapDomain R R e' x = δ₃ (H' x) + H' (δ₁ x)) :
    let f := lowMap i₀ h₁.injective F
    let g := lowMap i₁ h₂.injective A
    let h := lowMap i₀ h₂.injective H
    let h' := lowMap i₁ h₃.injective H' - lowMap i₀ h₃.injective (H' ∘ₗ F - F' ∘ₗ H) ∘ₗ g
    (∀ x ∈ supported R R {x | deg x ≤ k}, g (f x) - x = δ (h x) + h (δ x)) ∧
      ∀ y ∈ supported R R {y | deg' y ≤ k}, f (g y) - y = δ' (h' y) + h' (δ' y) := by
  intro f g h h'
  refine ⟨fun x hx => h₀.lowMap_homotopy h₂ hδ hk hH hx ?_, fun y hy => ?_⟩
  · have hf := (h₀.hasDegree_lowMap h₁ hF).apply_mem_le (l := k) (by omega) hx
    rw [← hAF, map_sub, h₁.lmapDomain_lowMap h₂ hA hf (by omega),
      h₀.lmapDomain_lowMap h₁ hF hx (by omega), lmapDomain_lmapDomain he]
  · have hg := (h₁.hasDegree_lowMap h₂ hA).apply_mem_le (l := k) (by omega) hy
    have h4 := h₁.lowMap_homotopy h₃ hδ' hk' hH' hy (y := lowMap i₂ h₃.injective F' (g y) - y) (by
      rw [← hFA, map_sub, h₂.lmapDomain_lowMap h₃ hF' hg (by omega),
        h₁.lmapDomain_lowMap h₂ hA hy (by omega), lmapDomain_lmapDomain he'])
    have hH'' : HasDegree deg₀ deg₃ 1 (H' ∘ₗ F - F' ∘ₗ H) := fun x => Submodule.sub_mem _
      (hH'.apply_mem (fun a (ha : deg₁ a = deg₀ x + 0) b hb => show deg₃ b = deg₀ x + 1 by omega)
        (hF x))
      (hF'.apply_mem (fun a (ha : deg₂ a = deg₀ x + 1) b hb => show deg₃ b = deg₀ x + 1 by omega)
        (hH x))
    have hFF (x) : F' (lmapDomain R R e x) - lmapDomain R R e' (F x) =
        δ₃ ((H' ∘ₗ F - F' ∘ₗ H) x) + (H' ∘ₗ F - F' ∘ₗ H) (δ₀ x) := by
      have h6 := congrArg F' (hAF x)
      have h7 := hFA (F x)
      simp only [map_sub, map_add, hFδ', LinearMap.sub_apply, LinearMap.comp_apply, hFδ] at h6 h7 ⊢
      linear_combination (norm := module) h7 - h6
    have h5 := h₀.lowMap_homotopy h₃ hδ hk' hH'' hg
      (y := lowMap i₂ h₃.injective F' (g y) - f (g y)) (by
        rw [← hFF, map_sub, h₂.lmapDomain_lowMap h₃ hF' hg (by omega), ← lmapDomain_lmapDomain he',
          h₀.lmapDomain_lowMap h₁ hF hg (by omega), lmapDomain_lmapDomain he])
    have h6 : δ (g y) = g (δ' y) := (h₁.lowMap_differential h₂ hδ' hk.le hA hAδ hy).symm
    rw [h6] at h5
    simp only [h', LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at h4 h5 ⊢
    linear_combination (norm := module) h4 - h5

/-- Chains of low degree which are boundaries in the larger complex are boundaries. -/
theorem IsLowInclusion.mem_range_of_lmapDomain (h : IsLowInclusion m deg δ deg₀ δ₀ i₀)
    (hδ : HasDegree deg₀ deg₀ (-1) δ₀) {x : G →₀ R} (hx : x ∈ supported R R {x | deg x < m})
    (h0 : lmapDomain R R i₀ x ∈ LinearMap.range δ₀) : x ∈ LinearMap.range δ := by
  obtain ⟨z, hz⟩ := h0
  have h1 : δ₀ z ∈ supported R R {y | deg₀ y ∈ Set.Iio m} := by
    rw [hz]
    refine supported_mono ?_ ((lmapDomain_supported R R i₀ _).le ⟨x, hx, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact (h.degree_eq x).trans_lt hx
  obtain ⟨w, hw, hwz⟩ := hδ.exists_apply_eq h1
  have h2 : w ∈ (supported R R Set.univ).map (lmapDomain R R i₀) := by
    rw [lmapDomain_supported, Set.image_univ]
    exact supported_mono (fun y (hy : deg₀ y + -1 < m) => h.mem_range y (by omega)) hw
  obtain ⟨v, -, rfl⟩ := h2
  exact ⟨v, mapDomain_injective h.injective ((h.map_differential v).trans (hwz.trans hz))⟩

/-- Maps which commute with an action on homology do so in low degrees. -/
theorem IsLowInclusion.lowMap_action (h₀ : IsLowInclusion m deg δ deg₀ δ₀ i₀)
    (h₁ : IsLowInclusion m' deg' δ' deg₁ δ₁ i₁) (hk : k < m') (hδ₁ : HasDegree deg₁ deg₁ (-1) δ₁)
    {V : Module.End R (G →₀ R)} {V₀ : Module.End R (G₀ →₀ R)} (hV : HasDegree deg deg (-2) V)
    (hV₀ : ∀ x, lmapDomain R R i₀ (V x) = V₀ (lmapDomain R R i₀ x))
    {V' : Module.End R (G' →₀ R)} {V₁ : Module.End R (G₁ →₀ R)} (hV' : HasDegree deg' deg' (-2) V')
    (hV₁ : ∀ x, lmapDomain R R i₁ (V' x) = V₁ (lmapDomain R R i₁ x))
    {F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)} (hF : HasDegree deg₀ deg₁ 0 F)
    (h : ∀ x, δ₀ x = 0 → F (V₀ x) - V₁ (F x) ∈ LinearMap.range δ₁) {x : G →₀ R}
    (hx : x ∈ supported R R {x | deg x ≤ k}) (hx0 : δ x = 0) :
    lowMap i₀ h₁.injective F (V x) - V' (lowMap i₀ h₁.injective F x) ∈ LinearMap.range δ' := by
  have hf := h₀.hasDegree_lowMap h₁ hF
  have hVx := hV.apply_mem_le (l := k) (by omega) hx
  have hfx := hf.apply_mem_le (l := k) (by omega) hx
  refine h₁.mem_range_of_lmapDomain hδ₁ (Submodule.sub_mem _ (hf.apply_mem
    (fun a (ha : deg a ≤ k) b hb => show deg' b < m' by omega) hVx) (hV'.apply_mem
      (fun a (ha : deg' a ≤ k) b hb => show deg' b < m' by omega) hfx)) ?_
  rw [map_sub, h₀.lmapDomain_lowMap h₁ hF hVx (by omega), hV₀, hV₁,
    h₀.lmapDomain_lowMap h₁ hF hx (by omega)]
  exact h _ (by rw [← h₀.map_differential, hx0, map_zero])

/-- **Two actions agree** on homology in low degrees if maps there and back commute with both. -/
theorem IsLowInclusion.action_sub_mem_range (h₀ : IsLowInclusion m deg δ deg₀ δ₀ i₀)
    (h₂ : IsLowInclusion m deg δ deg₂ δ₂ i₂) (hδ₂ : HasDegree deg₂ deg₂ (-1) δ₂) {e : G₀ → G₂}
    (he : ∀ x, e (i₀ x) = i₂ x) {F : (G₀ →₀ R) →ₗ[R] (G₁ →₀ R)} {A : (G₁ →₀ R) →ₗ[R] (G₂ →₀ R)}
    (hAδ : ∀ x, A (δ₁ x) = δ₂ (A x)) {H : (G₀ →₀ R) →ₗ[R] (G₂ →₀ R)}
    (hAF : ∀ x, A (F x) - lmapDomain R R e x = δ₂ (H x) + H (δ₀ x)) {V V' : Module.End R (G →₀ R)}
    {V₀ V₀' : Module.End R (G₀ →₀ R)} {V₁ : Module.End R (G₁ →₀ R)}
    (hV : ∀ x, lmapDomain R R i₀ (V x) = V₀ (lmapDomain R R i₀ x))
    (hV' : ∀ x, lmapDomain R R i₀ (V' x) = V₀' (lmapDomain R R i₀ x)) (hVδ : Commute V₀ δ₀)
    (hVδ' : Commute V₀' δ₀) (h : ∀ x, δ₀ x = 0 → F (V₀ x) - V₁ (F x) ∈ LinearMap.range δ₁)
    (h' : ∀ x, δ₀ x = 0 → F (V₀' x) - V₁ (F x) ∈ LinearMap.range δ₁) {x : G →₀ R} (hx0 : δ x = 0)
    (hx : V x ∈ supported R R {x | deg x < m}) (hx' : V' x ∈ supported R R {x | deg x < m}) :
    V x - V' x ∈ LinearMap.range δ := by
  refine h₂.mem_range_of_lmapDomain hδ₂ (Submodule.sub_mem _ hx hx') ?_
  have h1 : δ₀ (lmapDomain R R i₀ x) = 0 := by rw [← h₀.map_differential, hx0, map_zero]
  set y := lmapDomain R R i₀ x
  obtain ⟨z, hz⟩ := Submodule.sub_mem _ (h y h1) (h' y h1)
  rw [sub_sub_sub_cancel_right, ← map_sub] at hz
  have h2 {W : Module.End R (G₀ →₀ R)} (hW : Commute W δ₀) : δ₀ (W y) = 0 :=
    (LinearMap.congr_fun hW y).symm.trans ((congrArg W h1).trans (map_zero W))
  have h3 := hAF (V₀ y - V₀' y)
  rw [map_sub δ₀, h2 hVδ, h2 hVδ', sub_zero, map_zero, add_zero, ← hz, hAδ, sub_eq_iff_eq_add,
    ← sub_eq_iff_eq_add', ← map_sub] at h3
  refine ⟨_, h3.trans ?_⟩
  rw [← lmapDomain_lmapDomain he, map_sub (lmapDomain R R i₀), hV, hV']

end MonopoleFloer
