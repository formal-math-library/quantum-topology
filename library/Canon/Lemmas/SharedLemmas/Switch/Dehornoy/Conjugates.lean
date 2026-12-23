import Mathlib.Algebra.Group.Basic
import Mathlib.Order.Defs.Unbundled
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# A left-ordering that is a limit of its conjugates

Let `<` be a left-ordering of a group `G`. For every `g`, the relation `x * g < y * g` is again a
left-ordering, a conjugate of `<`. If the elements of every finite set that are larger than `1` are
also larger than `1` for a conjugate of `<` other than `<` itself, then `G` has uncountably many
left-orderings. The closure of the set of conjugates is compact, it consists of left-orderings, and
it has no isolated point.
-/

namespace SharedLemmas

open Set

/-- A group has uncountably many left-orderings when one of them is a limit of its other
conjugates. -/
theorem not_countable_leftInvariant {G : Type*} [Group G] {lt : G → G → Prop}
    [IsStrictTotalOrder G lt] (hlt : ∀ f g h : G, lt g h → lt (f * g) (f * h))
    (H : ∀ F : Finset G, (∀ x ∈ F, lt 1 x) →
      ∃ g, (∀ x ∈ F, lt g (x * g)) ∧ ∃ x, lt 1 x ∧ ¬lt g (x * g)) :
    ¬{lt : G → G → Prop | IsStrictTotalOrder G lt ∧
      ∀ f g h : G, lt g h → lt (f * g) (f * h)}.Countable := by
  classical
  intro hc
  -- On every finite set, a point of the closure agrees with a conjugate.
  let R : G → G × G → Bool := fun g p => decide (lt (p.1 * g) (p.2 * g))
  have hR : ∀ f ∈ closure (range R), ∀ A : Finset (G × G), ∃ g, ∀ x y, (x, y) ∈ A →
      (f (x, y) = true ↔ lt (x * g) (y * g)) := by
    intro f hf A
    obtain ⟨_, hy, g, rfl⟩ := mem_closure_iff_nhds.1 hf _
      (set_pi_mem_nhds A.finite_toSet fun p _ => mem_nhds_discrete.2 (mem_singleton (f p)))
    exact ⟨g, fun x y hp => by rw [← show _ = f (x, y) from hy _ hp]; exact decide_eq_true_iff⟩
  -- So the closure consists of left-orderings.
  have hmaps : MapsTo (fun (f : G × G → Bool) x y => f (x, y) = true) (closure (range R))
      {lt : G → G → Prop | IsStrictTotalOrder G lt ∧
        ∀ f g h : G, lt g h → lt (f * g) (f * h)} := by
    intro f hf
    refine ⟨{ trichotomous := fun x y h h' => ?_, irrefl := fun x h => ?_,
              trans := fun x y z h h' => ?_ }, fun c x y h => ?_⟩
    · obtain ⟨g, hg⟩ := hR f hf {(x, y), (y, x)}
      exact mul_right_cancel (Std.Trichotomous.trichotomous (r := lt) _ _
        (mt (hg x y (by simp)).2 h) (mt (hg y x (by simp)).2 h'))
    · obtain ⟨g, hg⟩ := hR f hf {(x, x)}
      exact irrefl_of lt _ ((hg x x (by simp)).1 h)
    · obtain ⟨g, hg⟩ := hR f hf {(x, y), (y, z), (x, z)}
      exact (hg x z (by simp)).2 (trans_of lt ((hg x y (by simp)).1 h) ((hg y z (by simp)).1 h'))
    · obtain ⟨g, hg⟩ := hR f hf {(x, y), (c * x, c * y)}
      have := hlt c _ _ ((hg x y (by simp)).1 h)
      rw [← mul_assoc, ← mul_assoc] at this
      exact (hg _ _ (by simp)).2 this
  -- If it were countable, it would have an isolated point, by Baire's theorem.
  have : Countable (closure (range R)) :=
    (hmaps.countable_of_injOn (fun f _ f' _ h => funext fun p =>
      Bool.eq_iff_iff.2 (iff_of_eq (congrFun (congrFun h p.1) p.2))) hc).to_subtype
  have : CompactSpace (closure (range R)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : Nonempty (closure (range R)) := ⟨⟨R 1, subset_closure ⟨1, rfl⟩⟩⟩
  obtain ⟨f, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun f : closure (range R) => {f}) (fun f => isClosed_singleton)
    (iUnion_of_singleton _)
  obtain ⟨U, hU, hUf⟩ := isOpen_induced_iff.1 (isOpen_interior (s := {f}))
  have hf : ∀ g, R g ∈ U → R g = f := fun g hg => by
    have h : ⟨R g, subset_closure ⟨g, rfl⟩⟩ ∈ interior {f} := by rwa [← hUf]
    exact congrArg Subtype.val (mem_singleton_iff.1 (interior_subset h))
  -- This point would be a conjugate, isolated by its values on a finite set `A`.
  obtain ⟨_, hgU, g, rfl⟩ := mem_closure_iff.1 z.2 U hU (by rwa [← hUf] at hz)
  obtain ⟨A, u, hu, hA⟩ := isOpen_pi_iff.1 hU _ hgU
  -- But there is another conjugate with the same values on `A`.
  let F := A.image (fun p => (p.1 * g)⁻¹ * (p.2 * g)) ∪ A.image fun p => (p.2 * g)⁻¹ * (p.1 * g)
  obtain ⟨k, hk, x, hx, hxk⟩ := H (F.filter (lt 1)) fun x hx => (Finset.mem_filter.1 hx).2
  have hF : ∀ a b, a⁻¹ * b ∈ F → lt a b → lt (a * k) (b * k) := by
    intro a b h hab
    have h1 := hlt a⁻¹ a b hab
    rw [inv_mul_cancel] at h1
    have h2 := hlt a _ _ (hk _ (Finset.mem_filter.2 ⟨h, h1⟩))
    rwa [← mul_assoc, mul_inv_cancel_left] at h2
  have hgk : R (g * k) = R g := by
    rw [hf g hgU]
    refine hf _ (hA fun p hp => ?_)
    suffices h : R (g * k) p = R g p from h ▸ (hu p hp).2
    refine decide_eq_decide.2 ?_
    rw [← mul_assoc, ← mul_assoc]
    refine ⟨fun h => ?_, hF _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))⟩
    rcases trichotomous_of lt (p.1 * g) (p.2 * g) with h' | h' | h'
    · exact h'
    · exact absurd (h' ▸ h) (irrefl_of lt _)
    · exact absurd (trans_of lt h (hF _ _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hp)) h')) (irrefl_of lt _)
  have := congrFun hgk (g⁻¹, x * g⁻¹)
  simp [R, hx, hxk] at this

end SharedLemmas
