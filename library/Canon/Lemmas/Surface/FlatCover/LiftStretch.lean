/-
Lifts of stretch maps, and the conditions they force, on the universal cover of a flat model.
-/
import Canon.Lemmas.Surface.FlatCover.Lift
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Surface.FlatCover.Germs

/-!
# Stretch maps on the universal cover

A homeomorphism of the surface lifts to the universal cover and conjugates the deck group by an
automorphism.  A stretch map lifts to a stretch map, and the absence of saddle connections and of
closed leaves on the surface gives it on the cover, for both foliations.

* `IsQuotientCoveringMap.exists_lift_homeomorph`: lifts of homeomorphisms.
* `Surface.FlatModel.cover_isStretch`: lifts of stretch maps.
* `Surface.FlatModel.cover_noSaddle`, `cover_rotate_noSaddle`, `cover_noInvariantLeaf`,
  `cover_rotate_noInvariantLeaf`: the conditions on the cover.
-/

open Complex Filter Topology Set
open scoped Real

/-- A homeomorphism of the base lifts to a simply connected cover and conjugates the deck group by
an automorphism. -/
theorem IsQuotientCoveringMap.exists_lift_homeomorph {X S G : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [Group G] [MulAction G X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {p : X → S} (hp : IsQuotientCoveringMap p G) (φ : S ≃ₜ S) :
    ∃ (Φ : X ≃ₜ X) (θ : G ≃* G), (∀ x, p (Φ x) = φ (p x)) ∧ ∀ γ x, Φ (γ • x) = θ γ • Φ x := by
  have hc := hp.toContinuousConstSMul
  have hcov : IsCoveringMap p := hp.isCoveringMap
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, hb⟩ := hp.surjective (φ (p a))
  obtain ⟨Φ, hΦ, -⟩ := (hcov.homeomorph_comp φ).exists_homeomorph_of_simplyConnected hcov a b hb.symm
  have hpΦ : ∀ x, p (Φ x) = φ (p x) := fun x => congrFun hΦ x
  have hpΨ : ∀ x, φ (p (Φ.symm x)) = p x := fun x => by rw [← hpΦ, Φ.apply_symm_apply]
  have h1 : ∀ γ : G, ∃ δ : G, ∀ x, Φ (γ • x) = δ • Φ x := fun γ => by
    obtain ⟨δ, hδ⟩ := hp.exists_smul_eqOn isPreconnected_univ Φ.continuous.continuousOn
      (Φ.continuous.comp (continuous_const_smul γ)).continuousOn
      (fun x _ => by simp only [Function.comp_apply, hpΦ, hp.map_smul]) (mem_univ a)
    exact ⟨δ, fun x => hδ (mem_univ x)⟩
  have h2 : ∀ γ : G, ∃ δ : G, ∀ x, Φ.symm (γ • x) = δ • Φ.symm x := fun γ => by
    obtain ⟨δ, hδ⟩ := hp.exists_smul_eqOn isPreconnected_univ Φ.symm.continuous.continuousOn
      (Φ.symm.continuous.comp (continuous_const_smul γ)).continuousOn
      (fun x _ => φ.injective (by simp only [Function.comp_apply, hpΨ, hp.map_smul])) (mem_univ a)
    exact ⟨δ, fun x => hδ (mem_univ x)⟩
  choose θ hθ using h1
  choose θ' hθ' using h2
  have := hp.isCancelSMul
  have hleft : ∀ γ, θ' (θ γ) = γ := fun γ => IsCancelSMul.right_cancel _ _ a <| by
    conv_rhs => rw [← Φ.symm_apply_apply (γ • a), hθ, hθ', Φ.symm_apply_apply]
  have hright : ∀ γ, θ (θ' γ) = γ := fun γ => IsCancelSMul.right_cancel _ _ a <| by
    conv_rhs => rw [← Φ.apply_symm_apply (γ • a), hθ', hθ, Φ.apply_symm_apply]
  refine ⟨Φ, ⟨⟨θ, θ', hleft, hright⟩, fun γ γ' => ?_⟩, hpΦ, hθ⟩
  exact IsCancelSMul.right_cancel _ _ (Φ a) (by rw [← hθ, mul_smul, hθ, hθ, mul_smul])

/-- A line whose projection is injective is injective and moved off itself by the deck group. -/
theorem IsQuotientCoveringMap.injective_and_smul_range_ne {X S G : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [Group G] [MulAction G X] {p : X → S} (hp : IsQuotientCoveringMap p G)
    {g : ℝ → X} (h : Function.Injective (p ∘ g)) :
    Function.Injective g ∧ ∀ γ : G, γ ≠ 1 → (γ • ·) '' range g ≠ range g := by
  refine ⟨h.of_comp, fun γ hγ he => hγ ?_⟩
  obtain ⟨t, ht⟩ := he.subset ⟨g 0, mem_range_self 0, rfl⟩
  have h0 : t = 0 := h (by simp only [Function.comp_apply, ht, hp.map_smul])
  exact hp.eq_one_of_smul_eq (h0 ▸ ht).symm

namespace Surface

variable {X S G : Type} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  (M : FlatModel S) {p : X → S} (hp : IsQuotientCoveringMap p G) [SimplyConnectedSpace X]
  [T2Space S] [Countable G] [LocallyCompactSpace X]
  (hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0)

namespace FlatModel

omit [T2Space S] [Countable G] in
/-- A quarter of the turned model is the preceding quarter. -/
theorem rotate_quarter (q : M.Special) (k : ℤ) (z : ℂ) :
    M.rotate.quarter q k z = M.quarter q (k - 1) z := by
  change M.star q ‖z‖ (k * (π / 2) + arg z - π / 2) = M.star q ‖z‖ _
  congr 1
  push_cast
  ring

/-- A lift of a stretch map is a stretch map. -/
theorem cover_isStretch {φ : S ≃ₜ S} {c : ℝ} (hφ : M.IsStretch φ c) {Φ : X ≃ₜ X} {θ : G ≃* G}
    (hΦ : ∀ x, p (Φ x) = φ (p x)) (hθ : ∀ γ x, Φ (γ • x) = θ γ • Φ x) (hc : c ≠ 0) :
    (M.cover hp hδ).IsStretch Φ θ c := by
  refine ⟨hθ, fun f U hf => IsNatural.of_comp hp.isCoveringMap.isLocalHomeomorph ?_ ?_⟩
  · refine Φ.continuous.comp_continuousOn
      (hf.continuousOn.comp (f := fun z : ℂ => (⟨z.re / c, z.im * c⟩ : ℂ)) ?_ ?_)
    · exact (equivRealProdCLM.symm.continuous.comp
        ((continuous_re.div_const c).prodMk (continuous_im.mul continuous_const))).continuousOn
    · rintro _ ⟨z, hz, rfl⟩
      convert hz using 1
      refine Complex.ext ?_ ?_ <;> simp [hc]
  · convert hφ _ U hf.comp using 1
    exact funext fun z => hΦ _

/-- A lift of a stretch map and its inverse stretch by `c` and `c⁻¹`. -/
theorem exists_isStretch_cover [LocallyPathConnectedSpace X] {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0)
    (hφ : M.IsStretch φ c) (hφ' : M.IsStretch φ.symm c⁻¹) :
    ∃ (Φ : X ≃ₜ X) (θ : G ≃* G), (∀ x, p (Φ x) = φ (p x)) ∧
      (M.cover hp hδ).IsStretch Φ θ c ∧ (M.cover hp hδ).IsStretch Φ.symm θ.symm c⁻¹ := by
  obtain ⟨Φ, θ, hΦ, hθ⟩ := hp.exists_lift_homeomorph φ
  refine ⟨Φ, θ, hΦ, M.cover_isStretch hp hδ hφ hΦ hθ hc,
    M.cover_isStretch hp hδ hφ' (fun x => ?_) (fun γ x => ?_) (inv_ne_zero hc)⟩
  · rw [← φ.symm_apply_apply (p (Φ.symm x)), ← hΦ, Φ.apply_symm_apply]
  · apply Φ.injective
    rw [Φ.apply_symm_apply, hθ, MulEquiv.apply_symm_apply, Φ.apply_symm_apply]

/-- The horizontal direction of the lifted model has no saddle connection. -/
theorem cover_noSaddle (h : M.NoSaddle) : (M.cover hp hδ).NoSaddle := by
  intro g a i i' k k' ha hg h1 h2
  refine h (p ∘ g) a i.1 i'.1 k k' ha (IsNatural.comp hg) ?_ ?_
  · filter_upwards [h1, Ioo_mem_nhdsGT M.radius_pos] with t ht htr
    rw [Function.comp_apply, ht]
    exact M.map_liftQuarter hp _ _ (ofReal_mem_quarterDisc htr)
  · filter_upwards [h2, Ioo_mem_nhdsGT M.radius_pos] with t ht htr
    rw [Function.comp_apply, ht]
    exact M.map_liftQuarter hp _ _ (ofReal_mem_quarterDisc htr)

/-- The vertical direction of the lifted model has no saddle connection. -/
theorem cover_rotate_noSaddle (h : M.rotate.NoSaddle) : (M.cover hp hδ).rotate.NoSaddle := by
  intro g a i i' k k' ha hg h1 h2
  refine h (p ∘ g) a i.1 i'.1 k k' ha
    (FlatCover.isNatural_turnChart.2 (IsNatural.comp (FlatCover.isNatural_turnChart.1 hg))) ?_ ?_
  · filter_upwards [h1, Ioo_mem_nhdsGT M.radius_pos] with t ht htr
    rw [Function.comp_apply, ht, M.rotate_quarter]
    exact M.map_liftQuarter hp _ _ (ofReal_mem_quarterDisc htr)
  · filter_upwards [h2, Ioo_mem_nhdsGT M.radius_pos] with t ht htr
    rw [Function.comp_apply, ht, M.rotate_quarter]
    exact M.map_liftQuarter hp _ _ (ofReal_mem_quarterDisc htr)

/-- No horizontal leaf of the lifted model closes up. -/
theorem cover_noInvariantLeaf (h : M.NoClosedLeaf) : (M.cover hp hδ).NoInvariantLeaf :=
  fun g hg => hp.injective_and_smul_range_ne (h (p ∘ g) (IsNatural.comp hg))

/-- No vertical leaf of the lifted model closes up. -/
theorem cover_rotate_noInvariantLeaf (h : M.rotate.NoClosedLeaf) :
    (M.cover hp hδ).rotate.NoInvariantLeaf := fun g hg =>
  hp.injective_and_smul_range_ne (h (p ∘ g)
    (FlatCover.isNatural_turnChart.2 (IsNatural.comp (FlatCover.isNatural_turnChart.1 hg))))

end FlatModel

end Surface
