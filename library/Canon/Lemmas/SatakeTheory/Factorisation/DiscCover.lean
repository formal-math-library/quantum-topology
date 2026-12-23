import Canon.Lemmas.SatakeTheory.Factorisation.DiscSplit
import Canon.Lemmas.LanglandsTheory.SegalLocal.DiscRestrict

/-!
# Punctured discs around disjoint groups of points

Let finitely many finite sets of points cover a finite set of points of a curve over an algebra,
points of different sets having disjoint graphs.  Then the punctured disc around the set is covered
by those around the subsets, punctured at the same points, as open pieces that do not meet.

## Main results

* `SatakeTheory.Factorisation.isOpenImmersion_puncturedPiece`
* `SatakeTheory.Factorisation.exists_mem_puncturedPiece`, `eq_of_puncturedPiece_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open Opposite
open Scheme (IdealSheafData)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R : CommAlgCat.{u} k} {α : Type} [Fintype α] {s : Finset (testScheme R ⟶ X)}
  {t : α → Finset (testScheme R ⟶ X)}

omit [Fintype α] in
/-- Sets of points with disjoint graphs have ideals generating the unit ideal. -/
theorem graphsIdeal_sup_eq_top {t₁ t₂ : Finset (testScheme R ⟶ X)}
    (h : ∀ p ∈ t₁, ∀ q ∈ t₂, LiesOffGraphs (fun _ : PUnit.{1} => p.left) (𝟙 _) q.left) :
    graphsIdeal (fun p : {p // p ∈ t₁} => p.1) ⊔ graphsIdeal (fun p : {p // p ∈ t₂} => p.1) =
      ⊤ := by
  rw [← IdealSheafData.support_eq_bot_iff, IdealSheafData.support_sup]
  refine TopologicalSpace.Closeds.ext ?_
  rw [TopologicalSpace.Closeds.coe_inf, TopologicalSpace.Closeds.coe_bot,
    ← Set.disjoint_iff_inter_eq_empty, support_graphsIdeal (fun p : {p // p ∈ t₂} => p.1),
    Set.disjoint_iUnion_right]
  exact fun q => LiesOffGraphs.disjoint_range fun z p => h p.1 p.2 q.1 q.2 z PUnit.unit

variable (hs : ∀ q, q ∈ s ↔ ∃ a, q ∈ t a)
  (hoff : ∀ a b, a ≠ b → ∀ p ∈ t a, ∀ q ∈ t b,
    LiesOffGraphs (fun _ : PUnit.{1} => p.left) (𝟙 _) q.left)

include hs hoff in
/-- The ideal of the graphs is the product of those of the subsets. -/
theorem graphsIdeal_eq_prod :
    graphsIdeal (fun p : {p // p ∈ s} => p.1) =
      ∏ a, graphsIdeal (fun p : {p // p ∈ t a} => p.1) := by
  classical
  let K : (testScheme R ⟶ X) → (pullback X.hom (testScheme R).hom).IdealSheafData := fun p =>
    (pullback.lift p.left (𝟙 (testScheme R).left) (by simp) :
      (testScheme R).left ⟶ pullback X.hom (testScheme R).hom).ker
  have hK : ∀ u : Finset (testScheme R ⟶ X),
      graphsIdeal (fun p : {p // p ∈ u} => p.1) = ∏ p ∈ u, K p := fun u => by
    rw [← Finset.prod_coe_sort u K]
    rfl
  simp only [hK]
  refine Eq.symm ?_
  rw [Finset.prod_comm' (t' := s) (s' := fun p => Finset.univ.filter fun a => p ∈ t a)
    (fun a p => by simp only [Finset.mem_univ, true_and, Finset.mem_filter, hs]
                   exact ⟨fun h => ⟨h, a, h⟩, fun h => h.1⟩)]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finset.prod_const]
  obtain ⟨a, ha⟩ := (hs p).1 hp
  by_cases hb : ∃ b, b ≠ a ∧ p ∈ t b
  · obtain ⟨b, hba, hb⟩ := hb
    have hoff' := LiesOffGraphs.disjoint_range (x' := fun _ : PUnit.{1} => p) (p := p)
      fun z i => hoff a b hba.symm p ha p hb z i
    have e : K p = ⊤ := by
      have := isClosedImmersion_graph p
      rw [← IdealSheafData.support_eq_bot_iff]
      refine TopologicalSpace.Closeds.ext ?_
      rw [TopologicalSpace.Closeds.coe_bot, Scheme.Hom.support_ker,
        (pullback.lift p.left (𝟙 (testScheme R).left) _ :
          (testScheme R).left ⟶ pullback X.hom (testScheme R).hom).isClosedEmbedding
            |>.isClosed_range.closure_eq, ← Set.bot_eq_empty, ← disjoint_self]
      refine Disjoint.mono_left ?_ hoff'
      rw [support_graphsIdeal]
      exact Set.subset_iUnion_of_subset PUnit.unit subset_rfl
    rw [e, ← IdealSheafData.one_eq_top, one_pow]
  · rw [show (Finset.univ.filter fun a => p ∈ t a) = {a} from ?_, Finset.card_singleton, pow_one]
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hne => hb ⟨b, hne, h⟩, fun h => h ▸ ha⟩

include hs in
omit [Fintype α] [IsProper X.hom] in
/-- Each subset is a subtuple. -/
theorem isSubtuple_piece (a : α) : IsSubtuple (𝟙 (testScheme R)) (fun p : {p // p ∈ s} => p.1)
    (fun p : {p // p ∈ t a} => p.1) :=
  ⟨Subtype.val_injective, fun q => ⟨⟨q.1, (hs q.1).2 ⟨a, q.2⟩⟩, Category.id_comp _⟩⟩

variable {p : Finset (testScheme R ⟶ X)} {u : α → Finset (testScheme R ⟶ X)} {hp : p ⊆ s}
  {hu : ∀ a, u a ⊆ t a}
  (f : ∀ a, (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, t a, u a, hu a⟩)
  (hf : ∀ a, (f a).map = 𝟙 R) (hsub : ∀ a, u a ⊆ p)

omit [Fintype α] in
include hf hsub in
/-- The part of a piece over the punctured disc is its punctured disc. -/
theorem preimage_puncturedAt (a : α) :
    Spec.map (PuncturedDiscData.isSubtuple (f a)).discMap ⁻¹ᵁ
        puncturedAt (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple
          (⟨R, s, p, hp⟩ : PuncturedDiscData X).puncturedLabels =
      puncturedAt (⟨R, t a, u a, hu a⟩ : PuncturedDiscData X).tuple
        (⟨R, t a, u a, hu a⟩ : PuncturedDiscData X).puncturedLabels := by
  refine le_antisymm (fun q hq => ?_) (PuncturedDiscData.puncturedAt_le (f a))
  refine fun hmem => hq ?_
  obtain ⟨j, hj, hz⟩ := Set.mem_iUnion₂.1 hmem
  refine Set.mem_iUnion₂.2 ⟨⟨j.1, hp (hsub a hj)⟩, hsub a hj, ?_⟩
  have h := (PuncturedDiscData.isSubtuple (f a)).map_pointDiscIdeal
    (i := ⟨j.1, hp (hsub a hj)⟩) (j := j)
    (by rw [hf a, PuncturedDiscData.testHom_id]; exact Category.id_comp _)
  exact Ideal.map_le_iff_le_comap.1 (h.le.trans hz)

omit [Fintype α] [IsProper X.hom] in
/-- Restriction to a subtuple depends only on the map of test schemes. -/
theorem discMap_congr [IsSeparated X.hom] {ι κ : Type u} [Fintype ι] [Fintype κ]
    {S S' : Over (Spec (CommRingCat.of k))} {x : ι → (S ⟶ X)} {x' : κ → (S' ⟶ X)}
    {g g' : S' ⟶ S} (h : IsSubtuple g x x') (h' : IsSubtuple g' x x') (e : g = g') :
    h.discMap = h'.discMap := by
  subst e
  rfl

omit [Fintype α] in
include hs hf in
/-- The disc maps of the pieces are those of the subtuples. -/
theorem discMap_piece (a : α) :
    (PuncturedDiscData.isSubtuple (f a)).discMap = (isSubtuple_piece hs a).discMap :=
  discMap_congr _ _ (by rw [hf a, PuncturedDiscData.testHom_id])

end General

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Two equal composites of maps of schemes send a point to one point. -/
theorem point_comp_eq {P Q Q' T : Scheme.{u}} {a : P ⟶ Q} {b : Q ⟶ T} {c : P ⟶ Q'} {d : Q' ⟶ T}
    (e : a ≫ b = c ≫ d) (y : P) : b (a y) = d (c y) := by
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]

section Data

variable {D E E' : PuncturedDiscData X} (f : D ⟶ E) (f' : D ⟶ E')

/-- Restriction of punctured discs is open when restriction of the discs is. -/
theorem isOpenImmersion_functionsTestHom_of_discMap
    [IsOpenImmersion (Spec.map (PuncturedDiscData.isSubtuple f).discMap)] :
    IsOpenImmersion (functionsTestHom X f).left := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve D.tuple
  obtain ⟨i', hi'⟩ := exists_isDiscInclusion_of_curve E.tuple
  have : IsOpenImmersion
      ((functionsTestHom X f).left ≫ (PuncturedDiscData.toDisc hi).left) := by
    rw [LanglandsTheory.functionsTestHom_nested f hi hi']
    infer_instance
  exact IsOpenImmersion.of_comp _ (PuncturedDiscData.toDisc hi).left

/-- The affine scheme of the functions on a punctured disc is the punctured disc. -/
theorem mem_range_toDisc_iff {i : Spec (discRing D.tuple) ⟶
    pullback X.hom (testScheme D.algebra).hom} (hi : IsDiscInclusion D.tuple i)
    (q : Spec (discRing D.tuple)) :
    (∃ y, (PuncturedDiscData.toDisc hi).left y = q) ↔
      q ∈ puncturedAt D.tuple D.puncturedLabels := by
  rw [← Subtype.range_val (s := D.puncturedLabels), ← PuncturedDiscData.opensRange_toDisc hi]
  rfl

/-- A point of a punctured disc in a piece of the disc lies in the punctured piece. -/
theorem exists_functionsTestHom_eq
    (hpre : Spec.map (PuncturedDiscData.isSubtuple f).discMap ⁻¹ᵁ
      puncturedAt D.tuple D.puncturedLabels ≤ puncturedAt E.tuple E.puncturedLabels)
    {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
    (hi : IsDiscInclusion D.tuple i)
    {z : (testScheme (PuncturedDiscData.functionsFunctor.obj D)).left}
    {q : Spec (discRing E.tuple)}
    (hq : Spec.map (PuncturedDiscData.isSubtuple f).discMap q =
      (PuncturedDiscData.toDisc hi).left z) :
    ∃ y, (functionsTestHom X f).left y = z := by
  obtain ⟨i', hi'⟩ := exists_isDiscInclusion_of_curve E.tuple
  have hmem : q ∈ Spec.map (PuncturedDiscData.isSubtuple f).discMap ⁻¹ᵁ
      puncturedAt D.tuple D.puncturedLabels := by
    rw [Scheme.Hom.mem_preimage, hq]
    exact (mem_range_toDisc_iff hi _).1 ⟨z, rfl⟩
  obtain ⟨y, rfl⟩ := (mem_range_toDisc_iff hi' q).2 (hpre hmem)
  refine ⟨y, (PuncturedDiscData.toDisc hi).left.isOpenEmbedding.injective ?_⟩
  exact (point_comp_eq (LanglandsTheory.functionsTestHom_nested f hi hi') y).trans hq

/-- Pieces of a punctured disc that meet lie in pieces of the disc that meet. -/
theorem exists_discMap_eq_of_functionsTestHom_eq
    {y : (testScheme (PuncturedDiscData.functionsFunctor.obj E)).left}
    {y' : (testScheme (PuncturedDiscData.functionsFunctor.obj E')).left}
    (e : (functionsTestHom X f).left y = (functionsTestHom X f').left y') :
    ∃ q q', Spec.map (PuncturedDiscData.isSubtuple f).discMap q =
      Spec.map (PuncturedDiscData.isSubtuple f').discMap q' := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve D.tuple
  obtain ⟨a, ha⟩ := exists_isDiscInclusion_of_curve E.tuple
  obtain ⟨b, hb⟩ := exists_isDiscInclusion_of_curve E'.tuple
  have ea := point_comp_eq (LanglandsTheory.functionsTestHom_nested f hi ha) y
  have eb := point_comp_eq (LanglandsTheory.functionsTestHom_nested f' hi hb) y'
  exact ⟨_, _, (ea.symm.trans (congrArg (PuncturedDiscData.toDisc hi).left e)).trans eb⟩

end Data

variable {R : CommAlgCat.{u} k} {α : Type} [Fintype α]
  {s p : Finset (testScheme R ⟶ X)} {t u : α → Finset (testScheme R ⟶ X)} {hp : p ⊆ s}
  {hu : ∀ a, u a ⊆ t a}
  (hs : ∀ q, q ∈ s ↔ ∃ a, q ∈ t a)
  (hoff : ∀ a b, a ≠ b → ∀ q ∈ t a, ∀ q' ∈ t b,
    LiesOffGraphs (fun _ : PUnit.{1} => q.left) (𝟙 _) q'.left)
  (hsub : ∀ a, u a ⊆ p)
  (f : ∀ a, (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, t a, u a, hu a⟩)
  (hf : ∀ a, (f a).map = 𝟙 R)

omit [IsAlgClosed k] [Fintype α] in
include hoff in
/-- The pairs of different subsets generate the unit ideal. -/
theorem pairwise_graphsIdeal_sup : Pairwise fun a b =>
    graphsIdeal (fun q : {q // q ∈ t a} => q.1) ⊔ graphsIdeal (fun q : {q // q ∈ t b} => q.1) = ⊤ :=
  fun a b hab => graphsIdeal_sup_eq_top (hoff a b hab)

include hs hoff hf in
/-- A piece of a punctured disc is open in it. -/
theorem isOpenImmersion_puncturedPiece (a : α) :
    IsOpenImmersion (functionsTestHom X (f a)).left := by
  have : IsOpenImmersion (Spec.map (PuncturedDiscData.isSubtuple (f a)).discMap) := by
    rw [discMap_piece hs f hf a]
    exact isOpenImmersion_discPiece (isSubtuple_piece hs) (graphsIdeal_eq_prod hs hoff)
      (pairwise_graphsIdeal_sup hoff) a
  exact isOpenImmersion_functionsTestHom_of_discMap (f a)

include hs hoff hsub hf in
/-- The pieces cover the punctured disc. -/
theorem exists_mem_puncturedPiece
    (z : (testScheme (PuncturedDiscData.functionsFunctor.obj
      (⟨R, s, p, hp⟩ : PuncturedDiscData X))).left) :
    ∃ a y, (functionsTestHom X (f a)).left y = z := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple
  obtain ⟨a, q, hq⟩ := exists_mem_discPiece (isSubtuple_piece hs) (graphsIdeal_eq_prod hs hoff)
    (pairwise_graphsIdeal_sup hoff) ((PuncturedDiscData.toDisc hi).left z)
  exact ⟨a, exists_functionsTestHom_eq (f a) (preimage_puncturedAt f hf hsub a).le hi
    ((congrArg (fun φ => Spec.map φ q) (discMap_piece hs f hf a)).trans hq)⟩

include hs hoff hf in
/-- Different pieces do not meet. -/
theorem eq_of_puncturedPiece_eq {a b : α}
    {y : (testScheme (PuncturedDiscData.functionsFunctor.obj
      (⟨R, t a, u a, hu a⟩ : PuncturedDiscData X))).left}
    {y' : (testScheme (PuncturedDiscData.functionsFunctor.obj
      (⟨R, t b, u b, hu b⟩ : PuncturedDiscData X))).left}
    (e : (functionsTestHom X (f a)).left y = (functionsTestHom X (f b)).left y') : a = b := by
  obtain ⟨q, q', h⟩ := exists_discMap_eq_of_functionsTestHom_eq (f a) (f b) e
  rw [discMap_piece hs f hf a, discMap_piece hs f hf b] at h
  exact eq_of_discPiece_eq (isSubtuple_piece hs) (graphsIdeal_eq_prod hs hoff)
    (pairwise_graphsIdeal_sup hoff) h

end Curve

end SatakeTheory.Factorisation

end
