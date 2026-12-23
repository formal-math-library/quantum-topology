/-
The triangulation of a disjoint union of triangulated surfaces with marked points.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Disjoint unions of triangulated surfaces

Triangulations of two surfaces with marked points make one of any surface identified with their
disjoint union, with the vertices and discs of both, and its closure by discs is the disjoint
union of theirs.

## Main definitions

* `ShortProofs.TuraevViro.IsSumTriangulation`: one triangulation is the union of two.
* `ShortProofs.TuraevViro.IsSumSurface`: one triangulated surface is the union of two.

## Main results

* `ShortProofs.TuraevViro.IsSumTriangulation.isPositiveOrderingOver_left`,
  `isPositiveOrderingOver_right`: positive orderings of a union.
* `ShortProofs.TuraevViro.exists_sum_surface`: the triangulation of the union of two surfaces.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.TuraevViro

open Set Function Filter
open _root_.TuraevViro

section Ordering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M₁ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
  {X X₁ : Type*} [TopologicalSpace X] [TopologicalSpace X₁]

/-- A triangulated manifold that is a part of another, a union of components on both levels, has
the positive orderings that the whole gives it. -/
theorem isPositiveOrderingOver_part_iff {T : TriangulationB X} {T₁ : TriangulationB X₁}
    {f : Fin T₁.numVertices → Fin T.numVertices} (hf : Injective f)
    (hfaces : ∀ s : Finset (Fin T₁.numVertices), s.image f ∈ T.faces ↔ s ∈ T₁.faces)
    {Φ : X₁ → X} (hΦ : Injective Φ)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map f x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      T.toHomeomorph ⟨_, hy⟩ = Φ (T₁.toHomeomorph ⟨_, hx⟩))
    {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I M₁} {π : M → X} {π₁ : M₁ → X₁}
    {ψ : M₁ → M} (hψi : Injective ψ) (hψd : IsLocalDiffeomorph I I ∞ ψ)
    (hψo : o₁.Preserves o ψ) (hπ : ∀ p, π (ψ p) = Φ (π₁ p))
    (hpre : ∀ m, π m ∈ range Φ → m ∈ range ψ) {d : ℕ} [NeZero d]
    (s : Fin (d + 1) → Fin T₁.numVertices) :
    T.IsPositiveOrderingOver o π (f ∘ s) ↔ T₁.IsPositiveOrderingOver o₁ π₁ s := by
  have himg : Finset.univ.image (f ∘ s) = (Finset.univ.image s).image f :=
    Finset.image_image.symm
  have hmem : ∀ (hs : Finset.univ.image s ∈ T₁.faces) (t : TriangulationB.openSimplex d),
      (stdSimplex.map s (TriangulationB.barycentric t) : Fin T₁.numVertices → ℝ) ∈
        T₁.complex.stdRealization :=
    fun hs t => T₁.complex.map_mem_realization s hs
      (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) _
  have key : ∀ (hs : Finset.univ.image s ∈ T₁.faces) (t : TriangulationB.openSimplex d) hy,
      T.toHomeomorph ⟨(stdSimplex.map (f ∘ s) (TriangulationB.barycentric t) :
          Fin T.numVertices → ℝ), hy⟩ =
        Φ (T₁.toHomeomorph ⟨_, hmem hs t⟩) := by
    intro hs t hy
    have hy' : (stdSimplex.map f (stdSimplex.map s (TriangulationB.barycentric t)) :
        Fin T.numVertices → ℝ) ∈ T.complex.stdRealization := by
      rwa [stdSimplex.map_comp_apply]
    refine Eq.trans (congrArg T.toHomeomorph (Subtype.ext ?_)) (hpoint _ (hmem hs t) hy')
    exact congrArg (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ))
      (stdSimplex.map_comp_apply _ _ _).symm
  constructor
  · rintro ⟨hi, hs, F, hF, hFp⟩
    have hs₁ : Finset.univ.image s ∈ T₁.faces := (hfaces _).1 (himg ▸ hs)
    have hG : ∀ t, ∃ g, ψ g = F t := fun t =>
      hpre (F t) ⟨_, ((hF t).trans (key hs₁ t _)).symm⟩
    choose G hG using hG
    refine ⟨hi.of_comp, hs₁, G, fun t => hΦ ?_, fun t => ?_⟩
    · rw [← hπ, hG]
      exact (hF t).trans (key hs₁ t _)
    · obtain ⟨Ψ, hxΨ, hΨ⟩ := hψd (G t)
      have hFd : MDifferentiableAt _ I F t :=
        ShortProofs.TuraevViroExtended.mdifferentiableAt_of_preservesAt (hFp t)
      have hFt : F t ∈ Ψ.target := by
        rw [← hG t, hΨ hxΨ]
        exact Ψ.map_source' hxΨ
      have hev : G =ᶠ[𝓝 t] Ψ.symm ∘ F := by
        filter_upwards [hFd.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds hFt)] with u hu
        refine hψi ((hG u).trans ?_)
        exact ((Ψ.right_inv' hu).symm.trans (hΨ (Ψ.map_target' hu)).symm)
      have hψsd : MDifferentiableAt I I Ψ.symm (F t) :=
        ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hFt)).mdifferentiableAt
          (by simp))
      have hGd : MDifferentiableAt _ I G t := (hψsd.comp t hFd).congr_of_eventuallyEq hev
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ) (hψo (G t)) ?_
        ((hψd (G t)).mdifferentiableAt (by simp)) hGd
      exact (hFp t).congr_of_eventuallyEq (Eventually.of_forall fun u => (hG u).symm)
  · rintro ⟨hi, hs₁, F, hF, hFp⟩
    refine ⟨hf.comp hi, himg ▸ (hfaces _).2 hs₁, ψ ∘ F, fun t => ?_, fun t => ?_⟩
    · rw [key hs₁ t]
      exact (hπ (F t)).trans (congrArg Φ (hF t))
    · exact (hψo (F t)).comp (hFp t) ((hψd (F t)).mdifferentiableAt (by simp))
        (ShortProofs.TuraevViroExtended.mdifferentiableAt_of_preservesAt (hFp t))

end Ordering

section Union

variable {X X₁ X₂ : Type*} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The triangulation `T` of `X` is the disjoint union of the triangulations `T₁` and `T₂` under
the identification `e` of the spaces, `f` and `g` numbering their vertices. -/
structure IsSumTriangulation (T : TriangulationB X) (T₁ : TriangulationB X₁)
    (T₂ : TriangulationB X₂) (e : X₁ ⊕ X₂ ≃ₜ X) (f : Fin T₁.numVertices → Fin T.numVertices)
    (g : Fin T₂.numVertices → Fin T.numVertices) : Prop where
  strictMono_left : StrictMono f
  strictMono_right : StrictMono g
  ne : ∀ x y, f x ≠ g y
  cover : ∀ w, w ∈ range f ∨ w ∈ range g
  faces_iff : ∀ s, s ∈ T.faces ↔
    (∃ t ∈ T₁.faces, t.image f = s) ∨ ∃ t ∈ T₂.faces, t.image g = s
  point_left : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
    (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
    (hy : (stdSimplex.map f x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
    T.toHomeomorph ⟨_, hy⟩ = e (Sum.inl (T₁.toHomeomorph ⟨_, hx⟩))
  point_right : ∀ (x : stdSimplex ℝ (Fin T₂.numVertices))
    (hx : (x : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization)
    (hy : (stdSimplex.map g x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
    T.toHomeomorph ⟨_, hy⟩ = e (Sum.inr (T₂.toHomeomorph ⟨_, hx⟩))

/-- Two triangulations have a union, merged by given keys. -/
theorem exists_isSumTriangulation (T₁ : TriangulationB X₁) (T₂ : TriangulationB X₂)
    (e : X₁ ⊕ X₂ ≃ₜ X) {κ₁ : Fin T₁.numVertices → ℕ} {κ₂ : Fin T₂.numVertices → ℕ}
    (hκ₁ : Monotone κ₁) (hκ₂ : Monotone κ₂) :
    ∃ T f g, IsSumTriangulation T T₁ T₂ e f g ∧ ∀ x y, f x < g y ↔ κ₁ x ≤ κ₂ y := by
  obtain ⟨T, f, g, h₁, h₂, ⟨h₃, hord⟩, h₄, h₅, h₆, h₇⟩ :=
    exists_sum_triangulation T₁ T₂ e hκ₁ hκ₂
  exact ⟨T, f, g, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hord⟩

namespace IsSumTriangulation

variable {T : TriangulationB X} {T₁ : TriangulationB X₁} {T₂ : TriangulationB X₂}
  {e : X₁ ⊕ X₂ ≃ₜ X} {f : Fin T₁.numVertices → Fin T.numVertices}
  {g : Fin T₂.numVertices → Fin T.numVertices} (h : IsSumTriangulation T T₁ T₂ e f g)

include h in
/-- A simplex of the union on vertices of the first is one of the first. -/
theorem image_left_mem_iff (s : Finset (Fin T₁.numVertices)) :
    s.image f ∈ T.faces ↔ s ∈ T₁.faces := by
  rw [h.faces_iff]
  refine ⟨?_, fun hs => Or.inl ⟨s, hs, rfl⟩⟩
  rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
  · rwa [← Finset.image_injective h.strictMono_left.injective he]
  · obtain ⟨y, hy⟩ := T₂.nonempty_of_mem t ht
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (he.le (Finset.mem_image_of_mem g hy))
    exact (h.ne x y hx).elim

include h in
/-- A simplex of the union on vertices of the second is one of the second. -/
theorem image_right_mem_iff (s : Finset (Fin T₂.numVertices)) :
    s.image g ∈ T.faces ↔ s ∈ T₂.faces := by
  rw [h.faces_iff]
  refine ⟨?_, fun hs => Or.inr ⟨s, hs, rfl⟩⟩
  rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
  · obtain ⟨x, hx⟩ := T₁.nonempty_of_mem t ht
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.le (Finset.mem_image_of_mem f hx))
    exact (h.ne x y hy.symm).elim
  · rwa [← Finset.image_injective h.strictMono_right.injective he]

include h in
/-- An ordering of a simplex of the union comes from an ordering in one of the two. -/
theorem exists_eq_comp {d : ℕ} {s : Fin (d + 1) → Fin T.numVertices}
    (hs : Finset.univ.image s ∈ T.faces) :
    (∃ s₁, s = f ∘ s₁) ∨ ∃ s₂, s = g ∘ s₂ := by
  rcases (h.faces_iff _).1 hs with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · have hm : ∀ i, ∃ x, f x = s i := fun i => by
      obtain ⟨x, -, hx⟩ :=
        Finset.mem_image.1 (ht.ge (Finset.mem_image_of_mem s (Finset.mem_univ i)))
      exact ⟨x, hx⟩
    choose s₁ hs₁ using hm
    exact Or.inl ⟨s₁, funext fun i => (hs₁ i).symm⟩
  · have hm : ∀ i, ∃ x, g x = s i := fun i => by
      obtain ⟨x, -, hx⟩ :=
        Finset.mem_image.1 (ht.ge (Finset.mem_image_of_mem s (Finset.mem_univ i)))
      exact ⟨x, hx⟩
    choose s₁ hs₁ using hm
    exact Or.inr ⟨s₁, funext fun i => (hs₁ i).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M₁ M₂ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I M₁}
  {o₂ : Manifold.Orientation I M₂} {π : M → X} {π₁ : M₁ → X₁} {π₂ : M₂ → X₂}
  {q : (M₁ ⊕ M₂) ≃ₘ^∞⟮I, I⟯ M} (hq : (o₁.sum o₂).Preserves o q)
  (hπ₁ : ∀ p, π (q (Sum.inl p)) = e (Sum.inl (π₁ p)))
  (hπ₂ : ∀ p, π (q (Sum.inr p)) = e (Sum.inr (π₂ p))) {d : ℕ} [NeZero d]

include hπ₁ hπ₂ hq h in
/-- The positive orderings of the union on vertices of the first are those of the first. -/
theorem isPositiveOrderingOver_left (s : Fin (d + 1) → Fin T₁.numVertices) :
    T.IsPositiveOrderingOver o π (f ∘ s) ↔ T₁.IsPositiveOrderingOver o₁ π₁ s :=
  isPositiveOrderingOver_part_iff h.strictMono_left.injective h.image_left_mem_iff
    (Φ := e ∘ Sum.inl) (e.injective.comp Sum.inl_injective) h.point_left (ψ := q ∘ Sum.inl)
    (q.injective.comp Sum.inl_injective)
    (fun p => isLocalDiffeomorphAt_comp_inl_iff.2 (q.isLocalDiffeomorph (Sum.inl p)))
    (fun p => (Manifold.Orientation.preservesAt_comp_inl_iff o₁ o₂ o q p).2 (hq (Sum.inl p)))
    hπ₁
    (fun m ⟨x, hx⟩ => by
      obtain ⟨p | p, rfl⟩ := q.surjective m
      · exact ⟨p, rfl⟩
      · exact (Sum.inl_ne_inr (e.injective (hx.trans (hπ₂ p)))).elim) s

include hπ₁ hπ₂ hq h in
/-- The positive orderings of the union on vertices of the second are those of the second. -/
theorem isPositiveOrderingOver_right (s : Fin (d + 1) → Fin T₂.numVertices) :
    T.IsPositiveOrderingOver o π (g ∘ s) ↔ T₂.IsPositiveOrderingOver o₂ π₂ s :=
  isPositiveOrderingOver_part_iff h.strictMono_right.injective h.image_right_mem_iff
    (Φ := e ∘ Sum.inr) (e.injective.comp Sum.inr_injective) h.point_right (ψ := q ∘ Sum.inr)
    (q.injective.comp Sum.inr_injective)
    (fun p => isLocalDiffeomorphAt_comp_inr_iff.2 (q.isLocalDiffeomorph (Sum.inr p)))
    (fun p => (Manifold.Orientation.preservesAt_comp_inr_iff o₁ o₂ o q p).2 (hq (Sum.inr p)))
    hπ₂
    (fun m ⟨x, hx⟩ => by
      obtain ⟨p | p, rfl⟩ := q.surjective m
      · exact (Sum.inr_ne_inl (e.injective (hx.trans (hπ₁ p)))).elim
      · exact ⟨p, rfl⟩) s

include hπ₁ hπ₂ hq h in
/-- The union of two compatible triangulations is compatible. -/
theorem isSmoothlyOrientable (h₁ : T₁.IsSmoothlyOrientable o₁ π₁ d)
    (h₂ : T₂.IsSmoothlyOrientable o₂ π₂ d) : T.IsSmoothlyOrientable o π d := fun s hs => by
  rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [Finset.card_image_of_injective _ h.strictMono_left.injective]
    refine ⟨(h₁ t ht).1, fun hc => ?_⟩
    obtain ⟨v, rfl, hp⟩ := (h₁ t ht).2 hc
    exact ⟨f ∘ v, Finset.image_image.symm,
      (h.isPositiveOrderingOver_left hq hπ₁ hπ₂ v).2 hp⟩
  · rw [Finset.card_image_of_injective _ h.strictMono_right.injective]
    refine ⟨(h₂ t ht).1, fun hc => ?_⟩
    obtain ⟨v, rfl, hp⟩ := (h₂ t ht).2 hc
    exact ⟨g ∘ v, Finset.image_image.symm,
      (h.isPositiveOrderingOver_right hq hπ₁ hπ₂ v).2 hp⟩

include h in
/-- The vertices at points of the first space. -/
theorem simplex_left_singleton (x : Fin T₁.numVertices) {a : X₁}
    (ha : T₁.simplex {x} = {a}) : T.simplex {f x} = {e (Sum.inl a)} := by
  refine eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · obtain ⟨⟨y, hy⟩, hys, hya⟩ := ha.ge (mem_singleton a)
    let y' : stdSimplex ℝ (Fin T₁.numVertices) := ⟨y, hys.1⟩
    have hm : (stdSimplex.map f y' : Fin T.numVertices → ℝ) ∈
        AbstractSimplicialComplex.closedFace {f x} := by
      rw [← Finset.image_singleton f x]
      exact map_mem_closedFace h.strictMono_left.injective (x := y') hys
    have hm' : (stdSimplex.map f y' : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, T.singleton_mem (f x), hm⟩
    exact ⟨⟨_, hm'⟩, hm, (h.point_left y' hy hm').trans (congrArg (fun z => e (Sum.inl z)) hya)⟩
  · rintro _ ⟨⟨w, hw⟩, hws, rfl⟩
    obtain ⟨y, hy, hyw⟩ := exists_map_eq_of_vanishes h.strictMono_left.injective (t := {x})
      (by rwa [Finset.image_singleton])
    have hyR : (y : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, T₁.singleton_mem x, hy⟩
    subst hyw
    rw [h.point_left y hyR hw]
    refine congrArg (fun z => e (Sum.inl z)) ?_
    exact ha.le ⟨⟨_, hyR⟩, hy, rfl⟩

include h in
/-- The vertices at points of the second space. -/
theorem simplex_right_singleton (x : Fin T₂.numVertices) {a : X₂}
    (ha : T₂.simplex {x} = {a}) : T.simplex {g x} = {e (Sum.inr a)} := by
  refine eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · obtain ⟨⟨y, hy⟩, hys, hya⟩ := ha.ge (mem_singleton a)
    let y' : stdSimplex ℝ (Fin T₂.numVertices) := ⟨y, hys.1⟩
    have hm : (stdSimplex.map g y' : Fin T.numVertices → ℝ) ∈
        AbstractSimplicialComplex.closedFace {g x} := by
      rw [← Finset.image_singleton g x]
      exact map_mem_closedFace h.strictMono_right.injective (x := y') hys
    have hm' : (stdSimplex.map g y' : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, T.singleton_mem (g x), hm⟩
    exact ⟨⟨_, hm'⟩, hm, (h.point_right y' hy hm').trans (congrArg (fun z => e (Sum.inr z)) hya)⟩
  · rintro _ ⟨⟨w, hw⟩, hws, rfl⟩
    obtain ⟨y, hy, hyw⟩ := exists_map_eq_of_vanishes h.strictMono_right.injective (t := {x})
      (by rwa [Finset.image_singleton])
    have hyR : (y : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, T₂.singleton_mem x, hy⟩
    subst hyw
    rw [h.point_right y hyR hw]
    refine congrArg (fun z => e (Sum.inr z)) ?_
    exact ha.le ⟨⟨_, hyR⟩, hy, rfl⟩

end IsSumTriangulation

end Union

section Surface

open BordismB

variable {N N₁ N₂ : ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (ClosedOrientedManifold.empty 1) N₂} {ι ι₁ ι₂ : Type}
  {p : ι → N.carrier} {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}

/-- A map of a disjoint union that preserves the orientations preserves them both reversed. -/
theorem preserves_orientBy_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M₁ M₂ : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M₁] [ChartedSpace H M₁]
    [IsManifold I 1 M₁] [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
    {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I M₁}
    {o₂ : Manifold.Orientation I M₂} {q : M₁ ⊕ M₂ → M} (b : Bool)
    (h : (o₁.sum o₂).Preserves o q) :
    ((orientBy b o₁).sum (orientBy b o₂)).Preserves (orientBy b o) q := by
  cases b
  · exact h
  · rw [show orientBy true o₁ = -o₁ from rfl, show orientBy true o₂ = -o₂ from rfl,
      show orientBy true o = -o from rfl, ← Manifold.Orientation.neg_sum]
    exact fun x => (h x).neg_neg

/-- The triangulated surface `T` is the disjoint union of `T₁` and `T₂` under the diffeomorphism
`q`: on the triangulations, and on the closures by discs with `j₁` and `j₂` numbering the
discs. -/
structure IsSumSurface (T : SurfaceTriangulation reversed S p)
    (T₁ : SurfaceTriangulation reversed S₁ p₁) (T₂ : SurfaceTriangulation reversed S₂ p₂)
    (q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
    (i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices)
    (i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices)
    (j₁ : ι₁ → ι) (j₂ : ι₂ → ι) : Prop where
  triangulation : IsSumTriangulation T.triangulation T₁.triangulation T₂.triangulation
    q.toHomeomorph i₁ i₂
  closure : IsDisjointUnion T.closure T₁.closure T₂.closure i₁ i₂ j₁ j₂

/-- **Two triangulated surfaces with marked points make one of their disjoint union**, with the
closure by discs the disjoint union of theirs and the vertices merged by given keys. -/
theorem exists_sum_surface (T₁ : SurfaceTriangulation reversed S₁ p₁)
    (T₂ : SurfaceTriangulation reversed S₂ p₂)
    (q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
    (hq : (S₁.orientation.sum S₂.orientation).Preserves S.orientation q)
    {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} (hj : Bijective (Sum.elim j₁ j₂))
    (hp₁ : ∀ a, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, p₁ a))) =
      S.outCollar (⟨0, le_rfl⟩, p (j₁ a)))
    (hp₂ : ∀ b, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, p₂ b))) =
      S.outCollar (⟨0, le_rfl⟩, p (j₂ b)))
    {κ₁ : Fin T₁.triangulation.numVertices → ℕ} {κ₂ : Fin T₂.triangulation.numVertices → ℕ}
    (hκ₁ : Monotone κ₁) (hκ₂ : Monotone κ₂) :
    ∃ (T : SurfaceTriangulation reversed S p)
      (i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices)
      (i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices),
      IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂ ∧ ∀ x y, i₁ x < i₂ y ↔ κ₁ x ≤ κ₂ y := by
  obtain ⟨T, f, g, h, hord⟩ :=
    exists_isSumTriangulation T₁.triangulation T₂.triangulation q.toHomeomorph hκ₁ hκ₂
  have hq' := preserves_orientBy_sum reversed hq
  let v : ι → Fin T.numVertices := fun j =>
    Sum.elim (f ∘ T₁.marked) (g ∘ T₂.marked) ((Equiv.ofBijective _ hj).symm j)
  have hv₁ : ∀ a, v (j₁ a) = f (T₁.marked a) := fun a =>
    congrArg (Sum.elim (f ∘ T₁.marked) (g ∘ T₂.marked))
      ((Equiv.ofBijective _ hj).symm_apply_apply (Sum.inl a))
  have hv₂ : ∀ b, v (j₂ b) = g (T₂.marked b) := fun b =>
    congrArg (Sum.elim (f ∘ T₁.marked) (g ∘ T₂.marked))
      ((Equiv.ofBijective _ hj).symm_apply_apply (Sum.inr b))
  obtain ⟨C, hC⟩ := exists_unionClosure (K := T.complex.toPreAbstractSimplicialComplex)
    (P := {s | T.IsPositiveOrdering (orientBy reversed S.orientation) s}) (v := v)
    T₁.closure T₂.closure h.strictMono_left h.strictMono_right h.ne h.cover h.faces_iff
    (fun t => by
      rw [show (![f t.1.1, f t.1.2.1, f t.1.2.2] : Fin 3 → Fin T.numVertices) =
        f ∘ ![t.1.1, t.1.2.1, t.1.2.2] from funext fun i => by fin_cases i <;> rfl]
      exact h.isPositiveOrderingOver_left (π := id) (π₁ := id) (π₂ := id) hq' (fun _ => rfl)
        (fun _ => rfl) _)
    (fun t => by
      rw [show (![g t.1.1, g t.1.2.1, g t.1.2.2] : Fin 3 → Fin T.numVertices) =
        g ∘ ![t.1.1, t.1.2.1, t.1.2.2] from funext fun i => by fin_cases i <;> rfl]
      exact h.isPositiveOrderingOver_right (π := id) (π₁ := id) (π₂ := id) hq' (fun _ => rfl)
        (fun _ => rfl) _)
    hj hv₁ hv₂
  refine ⟨{ triangulation := T
            smooth := h.isSmoothlyOrientable hq' (fun _ => rfl) (fun _ => rfl) T₁.smooth T₂.smooth
            marked := v
            simplex_marked := fun j => ?_
            closure := C }, f, g, ⟨h, hC⟩, hord⟩
  obtain ⟨a | b, rfl⟩ := hj.2 j
  · rw [Sum.elim_inl, hv₁, h.simplex_left_singleton _ (T₁.simplex_marked a)]
    exact congrArg (fun z => ({z} : Set S.carrier)) (hp₁ a)
  · rw [Sum.elim_inr, hv₂, h.simplex_right_singleton _ (T₂.simplex_marked b)]
    exact congrArg (fun z => ({z} : Set S.carrier)) (hp₂ b)

end Surface

end ShortProofs.TuraevViro
