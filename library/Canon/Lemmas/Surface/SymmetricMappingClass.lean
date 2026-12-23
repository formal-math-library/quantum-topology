/-
Fibre-preserving homeomorphisms, lifts, and the centraliser of an involution.
-/
import Canon.Surface.SymmetricMappingClass
import Canon.Topology.OrbitMap

/-!
# Symmetric homeomorphisms of a covering

For a covering of surfaces, possibly branched, the symmetric homeomorphisms are the lifts of
homeomorphisms of the base.

When the fibres of a map are the orbits of a homeomorphism `τ`, conjugating `τ` to a generator of
the same cyclic group preserves fibres.  When they are the orbits of an involution of the group,
the fibre-preserving homeomorphisms are those that commute with it, so the symmetric mapping
class group is the image of the centraliser.

## Main results

* `Surface.mem_symmetricMod_iff_exists_homeomorph`: the symmetric classes are those of lifts.
* `Surface.mem_fibrePreserving_of_semiconjBy`: conjugating `τ` to a generator of the same cyclic
  group preserves fibres.
* `Surface.fibrePreserving_eq_centralizer`: for an involution, fibre-preserving is commuting.
* `Surface.symmetricMod_eq_map_centralizer`: the symmetric classes of an involution.
-/

open scoped Manifold

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S} {P : Set S} {X : Type*} {p : S → X}

/-- For a quotient map, such as a covering of surfaces, possibly branched, the fibre-preserving
homeomorphisms are the lifts of homeomorphisms of the base. -/
theorem mem_fibrePreserving_iff_exists_homeomorph [TopologicalSpace X]
    (hp : Topology.IsQuotientMap p) (f : homeoGroup o P) :
    f ∈ fibrePreserving o P p ↔ ∃ h : X ≃ₜ X, ∀ x, h (p x) = p ((f : S ≃ₜ S) x) := by
  refine ⟨fun hf => ?_, fun ⟨h, hh⟩ x y => by rw [← hh, ← hh, h.injective.eq_iff]⟩
  have key : ∀ g ∈ fibrePreserving o P p, ∃ k : C(X, X), ∀ x, k (p x) = p ((g : S ≃ₜ S) x) := by
    intro g hg
    let q : C(S, X) := ⟨p, hp.continuous⟩
    exact ⟨hp.lift (f := q) (q.comp (g : S ≃ₜ S)) fun x y => (hg x y).2,
      DFunLike.congr_fun (hp.lift_comp (f := q) (q.comp (g : S ≃ₜ S)) fun x y => (hg x y).2)⟩
  obtain ⟨k, hk⟩ := key f hf
  obtain ⟨l, hl⟩ := key f⁻¹ (inv_mem hf)
  refine ⟨⟨⟨k, l, hp.surjective.forall.2 fun x => ?_, hp.surjective.forall.2 fun x => ?_⟩,
    k.continuous, l.continuous⟩, hk⟩
  · rw [hk, hl]; simp
  · rw [hl, hk]; simp

/-- For a quotient map, such as a covering of surfaces, possibly branched, the symmetric classes
are those of the lifts of homeomorphisms of the base. -/
theorem mem_symmetricMod_iff_exists_homeomorph [TopologicalSpace X]
    (hp : Topology.IsQuotientMap p) (c : HomeoMod o P) :
    c ∈ symmetricMod o P p ↔ ∃ (f : homeoGroup o P) (h : X ≃ₜ X),
      (∀ x, h (p x) = p ((f : S ≃ₜ S) x)) ∧ QuotientGroup.mk f = c := by
  simp only [symmetricMod, Subgroup.mem_map, mem_fibrePreserving_iff_exists_homeomorph hp,
    QuotientGroup.mk'_apply, exists_and_right]

/-- For an orbit map of `τ`, conjugating `τ` to a generator of the same cyclic group preserves
fibres.  Neither `τ` nor `σ` need keep the marked points or the boundary. -/
theorem mem_fibrePreserving_of_semiconjBy [TopologicalSpace X] {σ τ : S ≃ₜ S}
    (hp : τ.IsOrbitMap p) {f : homeoGroup o P} (h : SemiconjBy (f : S ≃ₜ S) τ σ)
    (hσ : Subgroup.zpowers σ = Subgroup.zpowers τ) : f ∈ fibrePreserving o P p := by
  have hk : ∀ (k : ℤ) (x : S), (f : S ≃ₜ S) ((τ ^ k) x) = (σ ^ k) ((f : S ≃ₜ S) x) :=
    fun k x => congrArg (fun u : S ≃ₜ S => u x) (h.zpow_right k)
  intro x y
  rw [hp.apply_eq_iff, hp.apply_eq_iff]
  constructor
  · rintro ⟨k, hxy⟩
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hσ.ge (Subgroup.zpow_mem_zpowers τ k))
    exact ⟨j, (f : S ≃ₜ S).injective (by rw [hk, hj, hxy])⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hσ.le (Subgroup.zpow_mem_zpowers σ k))
    exact ⟨j, by rw [hj, hk]⟩

/-- For a map whose fibres are the pairs `{x, τ x}`, which makes `τ` an involution, taking fibres
to fibres is commuting with the involution. -/
theorem mem_fibrePreserving_iff_of_involution {τ : S → S}
    (hp : ∀ x y, p x = p y ↔ y = x ∨ y = τ x) (f : homeoGroup o P) :
    f ∈ fibrePreserving o P p ↔ ∀ x, (f : S ≃ₜ S) (τ x) = τ ((f : S ≃ₜ S) x) := by
  constructor
  · intro hf x
    rcases (hp _ _).1 ((hf x (τ x)).2 ((hp _ _).2 (Or.inr rfl))) with h1 | h1
    · obtain ⟨y, hy⟩ := (f : S ≃ₜ S).surjective (τ ((f : S ≃ₜ S) x))
      have hx : τ x = x := (f : S ≃ₜ S).injective h1
      rcases (hp _ _).1 ((hf x y).1 ((hp _ _).2 (Or.inr hy))) with h2 | h2
      · rw [h1, ← hy, h2]
      · rw [h1, ← hy, h2, hx]
    · exact h1
  · intro h x y
    rw [hp, hp, ← h, (f : S ≃ₜ S).injective.eq_iff, (f : S ≃ₜ S).injective.eq_iff]

/-- For an involution of the group, preserving fibres is commuting with the involution. -/
theorem fibrePreserving_eq_centralizer {τ : homeoGroup o P}
    (hp : ∀ x y, p x = p y ↔ y = x ∨ y = (τ : S ≃ₜ S) x) :
    fibrePreserving o P p = Subgroup.centralizer {τ} := by
  ext f
  rw [mem_fibrePreserving_iff_of_involution hp, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => Subtype.ext (Homeomorph.ext h), fun h x =>
    congrArg (fun u : homeoGroup o P => (u : S ≃ₜ S) x) h⟩

/-- The symmetric classes of an involution of the group are the classes of the homeomorphisms
commuting with it. -/
theorem symmetricMod_eq_map_centralizer {τ : homeoGroup o P}
    (hp : ∀ x y, p x = p y ↔ y = x ∨ y = (τ : S ≃ₜ S) x) :
    symmetricMod o P p = (Subgroup.centralizer {τ}).map (QuotientGroup.mk' _) := by
  rw [symmetricMod, fibrePreserving_eq_centralizer hp]

end Surface
