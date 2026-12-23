import Canon.Lemmas.DecompositionSpace.Quotient

/-!
# Two spaces with a common finite collapse

A map of compact metrisable spaces that collapses finitely many sets, each of which can be made
small by homeomorphisms supported near it, is approximated by homeomorphisms equal to it away
from these sets.  Hence two spaces with such maps onto one Hausdorff space are homeomorphic.

## Main results

* `TopManifold.SphereSurgery.exists_homeomorph_of_finite_collapse`: one map.
* `TopManifold.SphereSurgery.exists_homeomorph_of_common_collapse`: two maps with one target.
-/

open Set Metric Function

namespace TopManifold.SphereSurgery

/-- A set can be shrunk if, in every neighbourhood of it and for every `ε > 0`, a homeomorphism
supported in the neighbourhood makes it have diameter at most `ε`. -/
def IsShrinkable {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∃ h : X ≃ₜ X, EqOn h id Uᶜ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (h x) (h y) ≤ ε

variable {X Q : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Q] [CompactSpace Q]

/-- A map with finitely many non-degenerate fibres, all of which can be shrunk, is near a
homeomorphism which agrees with it off a given neighbourhood of their values. -/
theorem exists_homeomorph_of_finite_collapse {f : X → Q} (hf : Continuous f)
    (hs : Surjective f) {S : Finset Q} (hinj : ∀ x x', f x = f x' → f x ∉ S → x = x')
    (hshr : ∀ y ∈ S, IsShrinkable (f ⁻¹' {y})) {V : Set Q} (hV : IsOpen V) (hSV : ↑S ⊆ V) :
    ∃ g : X ≃ₜ Q, EqOn g f (f ⁻¹' Vᶜ) := by
  classical
  suffices H : ∀ δ > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < δ) ∧
      (∀ y, diam (h '' (f ⁻¹' {y})) < δ) ∧ EqOn h id (f ⁻¹' Vᶜ) by
    obtain ⟨g, -, hg⟩ := ShrinkingCriterion.exists_homeomorph_near_eqOn hf hs H one_pos
    exact ⟨g, hg⟩
  intro δ hδ
  obtain ⟨r, hr, hrV⟩ : ∃ r > 0, ∀ y ∈ S, ball y r ⊆ V ∧
      ∀ z ∈ S, z ≠ y → 2 * r ≤ dist z y := by
    have hex : ∀ y ∈ S, ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        ball y r ⊆ V ∧ ∀ z ∈ S, z ≠ y → 2 * r ≤ dist z y := fun y hy => by
      refine Filter.Eventually.and ?_ ((Finset.eventually_all (p := fun z (r : ℝ) =>
        z ≠ y → 2 * r ≤ dist z y) S).2 fun z _ => ?_)
      · obtain ⟨e, he, hev⟩ := Metric.isOpen_iff.1 hV y (hSV hy)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds he)] with r hr
        exact (ball_subset_ball (le_of_lt hr)).trans hev
      · by_cases hz : z = y
        · exact Filter.Eventually.of_forall fun _ h => absurd hz h
        · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos (dist_pos.2 hz)))] with r hr _
          linarith
    obtain ⟨r, hr, hr0⟩ := (((Finset.eventually_all S).2 hex).and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr⟩
  set ρ := min r (δ / 2)
  have hρ : 0 < ρ := lt_min hr (half_pos hδ)
  have key : ∀ s : Finset Q, s ⊆ S → ∃ h : X ≃ₜ X,
      (∀ x, h x = x ∨ ∃ y ∈ s, f x ∈ ball y ρ ∧ f (h x) ∈ ball y ρ) ∧
      ∀ y ∈ s, ∀ a ∈ f ⁻¹' {y}, ∀ b ∈ f ⁻¹' {y}, dist (h a) (h b) ≤ δ / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨Homeomorph.refl X, fun _ => Or.inl rfl, by simp⟩
    | @insert k s hks ih =>
      intro hsub
      have hkS : k ∈ S := hsub (Finset.mem_insert_self k s)
      obtain ⟨h, hsupp, hsmall⟩ := ih fun y hy => hsub (Finset.mem_insert_of_mem hy)
      have hsep : ∀ y ∈ s, ∀ z, z ∈ ball y ρ → z ∉ ball k ρ := fun y hy z hz hzk => by
        have hyk : y ≠ k := fun e => hks (e ▸ hy)
        have := (hrV k hkS).2 y (hsub (Finset.mem_insert_of_mem hy)) hyk
        linarith [dist_triangle_left y k z, mem_ball.1 hz, mem_ball.1 hzk, min_le_left r (δ / 2)]
      obtain ⟨g, hgU, hgsmall⟩ := hshr k hkS (f ⁻¹' ball k ρ) (isOpen_ball.preimage hf)
        (fun x hx => by simpa [show f x = k from hx] using hρ) (δ / 2) (half_pos hδ)
      have hfix : ∀ x ∈ f ⁻¹' {k}, h x = x := fun x hx => (hsupp x).resolve_right
        fun ⟨y, hy, h1, _⟩ => hsep y hy _ h1 (by simpa [show f x = k from hx] using hρ)
      refine ⟨h.trans g, fun x => ?_, fun y hy a ha b hb => ?_⟩
      · simp only [Homeomorph.trans_apply]
        rcases hsupp x with he | ⟨y, hy, h1, h2⟩
        · rw [he]
          by_cases hx : g x = x
          · exact Or.inl hx
          · exact Or.inr ⟨k, Finset.mem_insert_self k s, by_contra fun h' => hx (hgU h'),
              by_contra fun h' => hx (g.injective (hgU h'))⟩
        · rw [show g (h x) = h x from hgU (hsep y hy _ h2)]
          exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, h1, h2⟩
      · simp only [Homeomorph.trans_apply]
        rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [hfix a ha, hfix b hb]
          exact hgsmall a ha b hb
        · have hout : ∀ x ∈ f ⁻¹' {y}, g (h x) = h x := fun x hx => by
            refine hgU fun hk => ?_
            have hxy : f x = y := hx
            rcases hsupp x with he | ⟨z, hz, -, h2⟩
            · rw [he] at hk
              exact hsep y hy (f x) (by simpa [hxy] using hρ) hk
            · exact hsep z hz _ h2 hk
          rw [hout a ha, hout b hb]
          exact hsmall y hy a ha b hb
  obtain ⟨h, hsupp, hsmall⟩ := key S (Finset.Subset.refl S)
  refine ⟨h, fun x => ?_, fun y => ?_, fun x hx => ?_⟩
  · rcases hsupp x with he | ⟨y, -, h1, h2⟩
    · rwa [he, dist_self]
    · linarith [dist_triangle_right (f (h x)) (f x) y, mem_ball.1 h1, mem_ball.1 h2,
        min_le_right r (δ / 2)]
  · by_cases hy : y ∈ S
    · refine (diam_le_of_forall_dist_le (half_pos hδ).le ?_).trans_lt (half_lt_self hδ)
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hsmall y hy a ha b hb
    · refine lt_of_eq_of_lt (diam_subsingleton (Set.Subsingleton.image (fun a ha b hb => ?_) _)) hδ
      exact hinj a b ((ha : f a = y).trans hb.symm) (fun h' => hy ((ha : f a = y) ▸ h'))
  · exact (hsupp x).resolve_right fun ⟨y, hy, h1, _⟩ =>
      hx ((hrV y hy).1 (ball_subset_ball (min_le_left _ _) h1))

omit [MetricSpace Q] [CompactSpace Q] in
/-- Two compact spaces with maps onto one Hausdorff space which collapse finitely many shrinkable
sets are homeomorphic by a map over the identity of the target off a given neighbourhood of the
values of those sets. -/
theorem exists_homeomorph_of_common_collapse {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [TopologicalSpace Q] [T2Space Q] {p : X → Q} {p' : Y → Q} (hp : Continuous p)
    (hps : Surjective p) (hp' : Continuous p') (hps' : Surjective p') {S : Finset Q}
    (hinj : ∀ x x', p x = p x' → p x ∉ S → x = x')
    (hinj' : ∀ x x', p' x = p' x' → p' x ∉ S → x = x')
    (hshr : ∀ y ∈ S, IsShrinkable (p ⁻¹' {y})) (hshr' : ∀ y ∈ S, IsShrinkable (p' ⁻¹' {y}))
    {V : Set Q} (hV : IsOpen V) (hSV : ↑S ⊆ V) :
    ∃ f : X ≃ₜ Y, ∀ x, p x ∉ V → p' (f x) = p x := by
  have := DecompositionSpace.metrizableSpace_of_surjective hp hps
  let : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric Q
  have : CompactSpace Q := ⟨hps.range_eq ▸ isCompact_range hp⟩
  obtain ⟨G, hG⟩ := exists_homeomorph_of_finite_collapse hp hps hinj hshr hV hSV
  obtain ⟨G', hG'⟩ := exists_homeomorph_of_finite_collapse hp' hps' hinj' hshr' hV hSV
  refine ⟨G.trans G'.symm, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hps' (p x)
  have : G'.symm (G x) = y := by
    rw [G'.symm_apply_eq, hG hx, hG' (show p' y ∉ V by rwa [hy]), hy]
  rw [Homeomorph.trans_apply, this, hy]

end TopManifold.SphereSurgery
