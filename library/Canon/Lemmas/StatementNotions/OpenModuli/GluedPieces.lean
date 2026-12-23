/-
Disjoint pieces of a glued surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip
import Canon.Lemmas.StatementNotions.OpenModuli.EndPush

/-!
# Disjoint pieces of a glued surface

Let a surface be glued from two others along some of their ends, which become strips of the new
surface. The two pieces can be pushed away from the middle arcs of these strips. Then they are
disjoint, and only these arcs are left.

## Main result

* `StatementNotions.OpenModuli.exists_disjoint_pieces`
-/

open Set Function Topology Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- Arcs of one class begin at points that are joined in the boundary. -/
theorem ArcClass.joinedIn_of_mk_eq_mk {S : Type*} [TopologicalSpace S] {B : Set S} {γ γ' : Arcs B}
    (h : (.mk γ : ArcClass B) = .mk γ') : JoinedIn B (γ.1 0) (γ'.1 0) := by
  obtain ⟨Γ⟩ : Joined γ γ' := Quotient.exact h
  exact ⟨⟨⟨fun t => (Γ t).1 0, by fun_prop⟩, by simp, by simp⟩, fun t => (Γ t).2.1⟩

/-- A map that keeps the classes of arcs moves points of the boundary along the boundary. -/
theorem joinedIn_of_mapArcs_eq {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2)
    S] {s : S → S} (hs : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ s) (h : ∀ A, mapArcs hs A = A) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) : JoinedIn ((𝓡∂ 2).boundary S) x (s x) :=
  ArcClass.joinedIn_of_mk_eq_mk (γ := ⟨.const I x, hx, hx⟩) (h _).symm

variable {X Y Z o : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [ChartedSpace (EuclideanHalfSpace 2) Z] [Finite o] {c : o → Strip X} {d : o → Strip Y}

/-- **Disjoint pieces.** Two surfaces glued along strips `μ` can be pushed away from the arcs of
`μ`. This does not change the classes of their arcs. -/
theorem exists_disjoint_pieces {i : X → Z} (hi : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i)
    (hii : Injective i) {j : Y → Z} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j)
    (hZ : range i ∪ range j = univ) {μ : o → Strip Z}
    (hc : ∀ a z, i ((c a).toFun z) = (μ a).toFun z) (hd : ∀ a z, j ((d a).toFun z) = (μ a).toFun z)
    (hij : range i ∩ range j ⊆ ⋃ a, range (μ a).toFun)
    (hμ : Injective fun p : o × halfAnnulus => (μ p.1).toFun p.2)
    (hcc : ∀ a, ∀ r > 1, IsClosed ((c a).toFun '' {z | r ≤ ‖z.1.1‖}))
    (hdc : ∀ a, ∀ r < 8, IsClosed ((d a).toFun '' {z | ‖z.1.1‖ ≤ r})) :
    ∃ (f : X → Z) (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (g : Y → Z)
      (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g), Injective f ∧ Injective g ∧
        Disjoint (range f) (range g) ∧ ⋃ a, range (μ a).arc.1 = (range f ∪ range g)ᶜ ∧
        (∀ A, mapArcs hf A = mapArcs hi A) ∧ (∀ A, mapArcs hg A = mapArcs hj A) ∧
        (∀ x ∈ (𝓡∂ 2).boundary X, ∃ x', f x = i x' ∧ JoinedIn ((𝓡∂ 2).boundary X) x x') ∧
        (∀ y ∈ (𝓡∂ 2).boundary Y, ∃ y', g y = j y' ∧ JoinedIn ((𝓡∂ 2).boundary Y) y y') ∧
        (∀ a z, ‖z.1.1‖ < 3 → (μ a).toFun z ∈ range f) ∧
          ∀ a z, 3 < ‖z.1.1‖ → (μ a).toFun z ∈ range g := by
  have hci : Injective fun p : o × halfAnnulus => (c p.1).toFun p.2 := fun p q h =>
    hμ (by simpa only [hc] using congrArg i h)
  have hdi : Injective fun p : o × halfAnnulus => (d p.1).toFun p.2 := fun p q h =>
    hμ (by simpa only [hd] using congrArg j h)
  obtain ⟨s, hs, hsi, hsr, hsA⟩ := exists_push hci hcc (b := 3) (by norm_num) (by norm_num)
  obtain ⟨t, ht, hti, htr, htA⟩ := exists_push_invert hdi hdc (b := 3) (by norm_num) (by norm_num)
  have hsr' : ∀ a z, (μ a).toFun z ∈ range (i ∘ s) ↔ ‖z.1.1‖ < 3 := fun a z => by
    rw [← hc, range_comp, hii.mem_set_image, hsr, mem_compl_iff, mem_iUnion, ← not_le, not_iff_not]
    refine ⟨?_, fun h => ⟨a, z, h, rfl⟩⟩
    rintro ⟨b, w, hw, h⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (@hci (b, w) (a, z) h)
    exact hw
  have htr' : ∀ a z, (μ a).toFun z ∈ range (j ∘ t) ↔ 3 < ‖z.1.1‖ := fun a z => by
    rw [← hd, range_comp, hji.mem_set_image, htr, mem_compl_iff, mem_iUnion, ← not_le, not_iff_not]
    refine ⟨?_, fun h => ⟨a, z, h, rfl⟩⟩
    rintro ⟨b, w, hw, h⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (@hdi (b, w) (a, z) h)
    exact hw
  refine ⟨i ∘ s, fun x => IsLocalDiffeomorphAt.comp (hf := hs x) (hg := hi _), j ∘ t,
    fun x => IsLocalDiffeomorphAt.comp (hf := ht x) (hg := hj _), hii.comp hsi, hji.comp hti,
    ?_, ?_, fun A => (mapArcs_comp hi hs _ A).trans (congrArg _ (hsA A)),
    fun A => (mapArcs_comp hj ht _ A).trans (congrArg _ (htA A)),
    fun x hx => ⟨_, rfl, joinedIn_of_mapArcs_eq hs hsA hx⟩,
    fun y hy => ⟨_, rfl, joinedIn_of_mapArcs_eq ht htA hy⟩, fun a z => (hsr' a z).2,
    fun a z => (htr' a z).2⟩
  · rw [disjoint_left]
    intro w hw hw'
    obtain ⟨a, z, rfl⟩ := mem_iUnion.1 (hij ⟨range_comp_subset_range _ _ hw,
      range_comp_subset_range _ _ hw'⟩)
    exact lt_asymm ((hsr' a z).1 hw) ((htr' a z).1 hw')
  · ext w
    rw [mem_compl_iff, mem_union, not_or]
    simp only [Strip.range_arc]
    constructor
    · intro hw
      obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hw
      rw [hsr', htr', hz]
      exact ⟨lt_irrefl _, lt_irrefl _⟩
    · intro hw
      obtain ⟨a, z, rfl⟩ : ∃ a z, (μ a).toFun z = w := by
        rcases hZ.ge (mem_univ w) with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · obtain ⟨a, z, -, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hw.1 (by
            obtain ⟨x', h⟩ := hsr.ge (show x ∈ _ from h)
            exact ⟨x', congrArg i h⟩))
          exact ⟨a, z, (hc a z).symm⟩
        · obtain ⟨a, z, -, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hw.2 (by
            obtain ⟨y', h⟩ := htr.ge (show y ∈ _ from h)
            exact ⟨y', congrArg j h⟩))
          exact ⟨a, z, (hd a z).symm⟩
      rw [hsr', htr', not_lt, not_lt] at hw
      exact mem_iUnion.2 ⟨a, z, le_antisymm hw.2 hw.1, rfl⟩

end StatementNotions.OpenModuli
