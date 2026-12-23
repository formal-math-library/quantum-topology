/-
The Euler characteristic of surfaces glued at a level of a function.
-/
import Canon.Lemmas.Lasagna.Decomposition.Euler
import Canon.Lemmas.StableMappingClass.HomSpaces.EulerOfType
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.StandardGenerators.BoundaryCircles

/-!
# The Euler characteristic of surfaces glued at a level

If two compact surfaces lie in one space, the first below and the second above a level of a
function, with the boundary at levels and the same points at the common one, the Euler
characteristic of their union is the sum of theirs.

## Main results

* `StableMappingClass.HomSpaces.eulerCharacteristic_union_of_levels`
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A surface of type `(g, n, 0)` with `1 ≤ n` has boundary. -/
theorem nonempty_boundary {g n : ℕ} (h : Surface.IsOfType S g n 0) (hn : 1 ≤ n) :
    ((𝓡∂ 2).boundary S).Nonempty := by
  obtain ⟨c, -, -, hc⟩ := h.exists_boundary_curves_cover
  rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, ← hc]
  exact ⟨c ⟨0, hn⟩ 1, mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self _⟩⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A union of boundary circles of a surface of finite type has the homology type of finitely
many circles. -/
theorem exists_isHomologyFinite_level [T2Space S] {g n : ℕ} (h : Surface.IsOfType S g n 0)
    {u : S → ℝ} (hu : Continuous u) {a b : ℝ} (hab : a ≠ b)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, u x = a ∨ u x = b)
    (hb : ∀ x, u x = b → x ∈ (𝓡∂ 2).boundary S) :
    ∃ N, IsHomologyFinite {x // u x = b} N ∧ eulerCharacteristic {x // u x = b} = 0 := by
  classical
  obtain ⟨γ, hγi, hγd, hγu⟩ := h.exists_boundary_curves_cover
  rw [← Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hγu
  let I := {i : Fin n // u (γ i 1) = b}
  have hconst : ∀ (i : Fin n) (z : Circle), u (γ i z) = b ↔ u (γ i 1) = b := by
    intro i z
    have hmem : ∀ z, u (γ i z) = a ∨ u (γ i z) = b := fun z =>
      hbd _ (hγu ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩)
    have hc : IsClopen {z : Circle | u (γ i z) = b} := by
      refine ⟨isClosed_eq (hu.comp (γ i).continuous) continuous_const, ?_⟩
      rw [show {z : Circle | u (γ i z) = b} = {z | u (γ i z) = a}ᶜ from Set.ext fun z =>
        ⟨fun hz hz' => hab (hz'.symm.trans hz), fun hz => (hmem z).resolve_left hz⟩]
      exact (isClosed_eq (hu.comp (γ i).continuous) continuous_const).isOpen_compl
    rcases isClopen_iff.1 hc with h' | h' <;> rw [Set.ext_iff] at h'
    · exact iff_of_false (h' z).1 (h' 1).1
    · exact iff_of_true ((h' z).2 trivial) ((h' 1).2 trivial)
  let q : Circle × Fin (Fintype.card I) → {x // u x = b} := fun w =>
    ⟨γ ((Fintype.equivFin I).symm w.2).1 w.1,
      (hconst _ w.1).2 ((Fintype.equivFin I).symm w.2).2⟩
  have hq : Continuous q :=
    continuous_prod_of_discrete_right.2 fun i =>
      Continuous.subtype_mk (γ ((Fintype.equivFin I).symm i).1).continuous _
  have hbij : Bijective q := by
    refine ⟨fun ⟨z, i⟩ ⟨z', i'⟩ e => ?_, fun x => ?_⟩
    · have e' : γ _ z = γ _ z' := congrArg Subtype.val e
      have hii : ((Fintype.equivFin I).symm i).1 = ((Fintype.equivFin I).symm i').1 := by
        by_contra hne
        exact disjoint_left.1 (hγd hne) (mem_range_self z) ⟨z', e'.symm⟩
      obtain rfl := (Fintype.equivFin I).symm.injective (Subtype.ext hii)
      exact Prod.ext (hγi _ e') rfl
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hγu.symm ▸ hb x x.2 : x.1 ∈ ⋃ i, range (γ i))
      refine ⟨(z, Fintype.equivFin I ⟨i, (hconst i z).1 (by rw [hz]; exact x.2)⟩),
        Subtype.ext ?_⟩
      simp only [q, Equiv.symm_apply_apply]
      exact hz
  let e := hq.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hbij)
  have hfin : IsHomologyFinite (Fin (Fintype.card I)) (1 + Fintype.card I) :=
    (((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).fin_prod _).1).of_homeomorph
      (Homeomorph.prodPUnit _)
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hfin
  exact ⟨_, h1.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans h2⟩

variable {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']

/-- **Gluing at a level.**  If two surfaces in one space lie below and above a level of a
function, with boundary at levels and the same points at the common one, and the upper one has
finite type, the Euler characteristic of the union is the sum. -/
theorem eulerCharacteristic_union_of_levels (o : Manifold.Orientation (𝓡∂ 2) S)
    (o' : Manifold.Orientation (𝓡∂ 2) S') {g n : ℕ} (h : Surface.IsOfType S' g n 0)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {j : S → Y} {j' : S' → Y} (hj : Continuous j)
    (hj' : Continuous j') (hi : Injective j) (hi' : Injective j') {t : Y → ℝ} (ht : Continuous t)
    {a b c : ℝ} (hab : a ≠ b) (hbc : c ≠ b) (hle : ∀ x, t (j x) ≤ b) (hge : ∀ x, b ≤ t (j' x))
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, t (j x) = a ∨ t (j x) = b)
    (hbd' : ∀ x ∈ (𝓡∂ 2).boundary S', t (j' x) = c ∨ t (j' x) = b)
    (hb : ∀ x, t (j x) = b → x ∈ (𝓡∂ 2).boundary S)
    (hb' : ∀ x, t (j' x) = b → x ∈ (𝓡∂ 2).boundary S')
    (hmid : ∀ y, t y = b → (y ∈ range j ↔ y ∈ range j')) :
    eulerCharacteristic ↥(range j ∪ range j') =
      eulerCharacteristic S + eulerCharacteristic S' := by
  let L := {x // t (j' x) = b}
  have hLc : CompactSpace L :=
    isCompact_iff_compactSpace.1 (isClosed_eq (ht.comp hj') continuous_const).isCompact
  have hL : Continuous fun x : L => j' x := hj'.comp continuous_subtype_val
  have hLi : Injective fun x : L => j' x := hi'.comp Subtype.val_injective
  have hrange : range (fun x : L => j' x) = range j' ∩ {y | t y = b} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ ⟨mem_range_self _, x.2⟩, fun ⟨⟨x, hx⟩, hy⟩ =>
      ⟨⟨x, (congrArg t hx).trans hy⟩, hx⟩⟩
  have hclosed : ∀ {P : Type} [TopologicalSpace P] [CompactSpace P] (i : P → Y) (B : Set P)
      (d : ℝ), Continuous i → IsClosed B → d ≠ b → (∀ x ∈ B, t (i x) = d ∨ t (i x) = b) →
      (∀ y, t y = b → (y ∈ range i → y ∈ range j')) →
      IsClosed (i '' B \ range fun x : L => j' x) := by
    intro P _ _ i B d hic hB hd hBd hmem
    have e : i '' B \ range (fun x : L => j' x) = i '' B ∩ {y | t y = d} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨mem_image_of_mem i hx, (hBd x hx).resolve_right fun hxb => hy ?_⟩
        rw [hrange]
        exact ⟨hmem _ hxb (mem_range_self x), hxb⟩
      · rintro ⟨hy, hyd⟩
        exact ⟨hy, fun hy' => hd (hyd.symm.trans (hrange.subset hy').2)⟩
    rw [e]
    exact (hB.isCompact.image hic).isClosed.inter (isClosed_eq ht continuous_const)
  have hclS : IsClosed ((𝓡∂ 2).boundary S) := (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  have hclS' : IsClosed ((𝓡∂ 2).boundary S') := (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨κ, hκ, hκL⟩ := Manifold.exists_collar_of_isClosed_image o hj hi hL hLi
    (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := (hmid (j' x) x.2).2 (mem_range_self _)
      exact ⟨w, hb w (by rw [hw]; exact x.2), hw⟩)
    (hclosed j _ a hj hclS hab hbd fun y hy => (hmid y hy).1)
  obtain ⟨κ', hκ', hκL'⟩ := Manifold.exists_collar_of_isClosed_image o' hj' hi' hL hLi
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, hb' x x.2, rfl⟩)
    (hclosed j' _ c hj' hclS' hbc hbd' fun y _ => id)
  let k : S → ↥(range j ∪ range j') := fun x => ⟨j x, Or.inl (mem_range_self x)⟩
  let k' : S' → ↥(range j ∪ range j') := fun x => ⟨j' x, Or.inr (mem_range_self x)⟩
  obtain ⟨N₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S
  obtain ⟨N₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S'
  obtain ⟨N, f₃, h0⟩ := exists_isHomologyFinite_level h (ht.comp hj') hbc hbd' hb'
  have key := eulerCharacteristic_add_of_collars hκ hκ' (j₁ := k) (j₂ := k')
    (hj.subtype_mk _) (hj'.subtype_mk _) (fun x y e => hi (congrArg Subtype.val e))
    (fun x y e => hi' (congrArg Subtype.val e))
    (eq_univ_of_forall fun y => by
      rcases y.2 with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact Or.inl ⟨x, Subtype.ext hx⟩
      · exact Or.inr ⟨x, Subtype.ext hx⟩)
    (fun x y => ⟨fun e => ?_, fun ⟨z, hx, hy⟩ => Subtype.ext ?_⟩) f₁ f₂ f₃
  · rwa [show eulerCharacteristic L = 0 from h0, add_zero] at key
  · have e' : j x = j' y := congrArg Subtype.val e
    have hy : t (j' y) = b := le_antisymm (e' ▸ hle x) (hge y)
    exact ⟨⟨y, hy⟩, hi (e'.trans (hκL ⟨y, hy⟩).symm), hi' (hκL' ⟨y, hy⟩).symm⟩
  · show j x = j' y
    rw [hx, hy, hκL, hκL']

end StableMappingClass.HomSpaces
