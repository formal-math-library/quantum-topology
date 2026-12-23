/-
The double of an oriented manifold with boundary as a glued space.
-/
import Canon.Manifold.Double
import Canon.Published2.SpaceDouble

/-!
# The double as a glued space

The double `M ∪ (-M)` of an oriented manifold `M` with boundary is the space obtained from two
copies of `M` by identifying the two copies of each boundary point, oriented so that the first copy
keeps its orientation and the second one has the reversed orientation.

## Main results

* `Manifold.exists_homeomorph_spaceDouble_iff`: spaces that consist of two closed copies.
* `Manifold.isDouble_iff_exists_homeomorph`: **the double of an oriented manifold**.
-/

open Published2 Set Topology

namespace Manifold

section Space

variable {X N : Type*} {A : Set X}

/-- The two copies of a point are identified exactly when it lies in the subspace. -/
private theorem inl_eq_inr_iff {x y : X} :
    SpaceDouble.inl A x = SpaceDouble.inr A y ↔ x = y ∧ x ∈ A := by
  refine ⟨fun h => ?_, fun ⟨hxy, hx⟩ => hxy ▸ Quot.sound ⟨x, hx, rfl, rfl⟩⟩
  have hr : ∀ p q : X ⊕ X, (∃ a ∈ A, p = .inl a ∧ q = .inr a) →
      Sum.elim (fun _ => True) (· ∈ A) p = Sum.elim (fun _ => True) (· ∈ A) q := by
    rintro _ _ ⟨a, ha, rfl, rfl⟩
    exact (eq_true ha).symm
  have hy : y ∈ A := (congrArg (Quot.lift _ hr) h).mp trivial
  have hxy : x = y := congrArg (SpaceDouble.fold A) h
  exact ⟨hxy, hxy ▸ hy⟩

variable [TopologicalSpace X] [TopologicalSpace N]

/-- Gluing two copies along a closed subspace is a closed map. -/
private theorem isClosedMap_mk (hA : IsClosed A) :
    IsClosedMap (Quot.mk _ : X ⊕ X → SpaceDouble A) := fun C hC => by
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
  · convert (hC.preimage continuous_inl).union ((hC.preimage continuous_inr).inter hA) using 1
    ext x
    constructor
    · rintro ⟨y | y, hy, h⟩
      · obtain rfl : y = x := congrArg (SpaceDouble.fold A) h
        exact .inl hy
      · obtain ⟨rfl, hx⟩ := inl_eq_inr_iff.1 h.symm
        exact .inr ⟨hy, hx⟩
    · rintro (h | ⟨h, hx⟩)
      exacts [⟨_, h, rfl⟩, ⟨_, h, (inl_eq_inr_iff.2 ⟨rfl, hx⟩).symm⟩]
  · convert (hC.preimage continuous_inr).union ((hC.preimage continuous_inl).inter hA) using 1
    ext x
    constructor
    · rintro ⟨y | y, hy, h⟩
      · obtain ⟨rfl, hx⟩ := inl_eq_inr_iff.1 h
        exact .inr ⟨hy, hx⟩
      · obtain rfl : y = x := congrArg (SpaceDouble.fold A) h
        exact .inl hy
    · rintro (h | ⟨h, hx⟩)
      exacts [⟨_, h, rfl⟩, ⟨_, h, inl_eq_inr_iff.2 ⟨rfl, hx⟩⟩]

/-- A space consists of two closed copies of `X` that meet exactly in the closed subspace `A`, each
point of it being its own copy, exactly when it is the space glued from two copies of `X` along
`A`. -/
theorem exists_homeomorph_spaceDouble_iff (hA : IsClosed A) {j₀ j₁ : X → N} :
    (∃ e : SpaceDouble A ≃ₜ N, e ∘ SpaceDouble.inl A = j₀ ∧ e ∘ SpaceDouble.inr A = j₁) ↔
      IsClosedEmbedding j₀ ∧ IsClosedEmbedding j₁ ∧ range j₀ ∪ range j₁ = univ ∧
        ∀ x y, j₀ x = j₁ y ↔ x = y ∧ x ∈ A := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    refine ⟨e.isClosedEmbedding.comp (.of_continuous_injective_isClosedMap
        (continuous_quot_mk.comp continuous_inl) (fun x y h => congrArg (SpaceDouble.fold A) h)
        ((isClosedMap_mk hA).comp isClosedMap_inl)),
      e.isClosedEmbedding.comp (.of_continuous_injective_isClosedMap
        (continuous_quot_mk.comp continuous_inr) (fun x y h => congrArg (SpaceDouble.fold A) h)
        ((isClosedMap_mk hA).comp isClosedMap_inr)), eq_univ_of_forall fun p => ?_,
      fun x y => e.injective.eq_iff.trans inl_eq_inr_iff⟩
    obtain ⟨⟨x | x⟩, rfl⟩ := e.surjective p
    exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
  · rintro ⟨h₀, h₁, hN, h⟩
    let k : SpaceDouble A → N := Quot.lift (Sum.elim j₀ j₁) (by
      rintro _ _ ⟨a, ha, rfl, rfl⟩
      exact (h a a).2 ⟨rfl, ha⟩)
    have hk : Function.Bijective k := by
      refine ⟨?_, fun y => ?_⟩
      · rintro ⟨x | x⟩ ⟨y | y⟩ hxy
        · exact congrArg (SpaceDouble.inl A) (h₀.injective hxy)
        · exact inl_eq_inr_iff.2 ((h x y).1 hxy)
        · exact (inl_eq_inr_iff.2 ((h y x).1 hxy.symm)).symm
        · exact congrArg (SpaceDouble.inr A) (h₁.injective hxy)
      · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hN.superset (mem_univ y)
        exacts [⟨SpaceDouble.inl A x, rfl⟩, ⟨SpaceDouble.inr A x, rfl⟩]
    exact ⟨(Equiv.ofBijective k hk).toHomeomorphOfContinuousClosed
      (continuous_quot_lift _ (h₀.continuous.sumElim h₁.continuous))
      (.of_comp_surjective Quot.mk_surjective continuous_quot_mk
        (h₀.isClosedMap.sumElim h₁.isClosedMap)), rfl, rfl⟩

end Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]

/-- **The double of an oriented manifold `M` with boundary is `M ∪ (-M)`**: the space obtained from
two copies of `M` by identifying the two copies of each boundary point, with an orientation that is
the one of `M` on the first copy and the opposite one on the second. -/
theorem isDouble_iff_exists_homeomorph {oM : Orientation I M} {oN : Orientation I' N}
    {j₀ j₁ : M → N} :
    IsDouble oM oN j₀ j₁ ↔
      (∃ e : SpaceDouble (I.boundary M) ≃ₜ N,
        e ∘ SpaceDouble.inl _ = j₀ ∧ e ∘ SpaceDouble.inr _ = j₁) ∧
      oM.Preserves oN j₀ ∧ oM.Reverses oN j₁ :=
  and_congr_left' (exists_homeomorph_spaceDouble_iff (I.isClosed_boundary one_ne_zero)).symm

end Manifold
