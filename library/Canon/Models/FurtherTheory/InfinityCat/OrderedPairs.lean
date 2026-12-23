import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Natural transformations from the initial segments of an ordered set

Over an ordered set `I` the pairs `i ≤ j`, projected to `j`, are the coCartesian fibration of the
functor `ι : j ↦ {i ≤ j}`.  So a natural transformation from `ι` to the functor of a coCartesian
fibration `p : X ⟶ S`, restricted along a map `v : nerve I ⟶ S`, is a map over `v` from the pairs to
`X` that preserves coCartesian edges.  Its values at the pairs `i ≤ i` form a map `nerve I ⟶ X`
over `v`.  Up to equivalence over `S`, the transformations are these maps.

## Main definitions

* `FurtherTheory.OrderedPair`: the pairs `i ≤ j`.
* `FurtherTheory.OrderedPair.IsTransformation`: the natural transformations from `ι`.

## Main results

* `FurtherTheory.OrderedPair.exists_isTransformation`
* `FurtherTheory.OrderedPair.IsTransformation.areNaturallyEquivalentOver_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory

/-- The pairs `i ≤ j` of elements of an ordered set. -/
abbrev OrderedPair (I : Type u) [PartialOrder I] : Type u :=
  {x : I × I // x.1 ≤ x.2}

namespace OrderedPair

section Functors

variable (I : Type u) [PartialOrder I]

/-- The smaller element of a pair. -/
def first : OrderedPair I ⥤ I :=
  Monotone.functor (f := fun x => x.1.1) fun _ _ h => h.1

/-- The larger element of a pair. -/
def second : OrderedPair I ⥤ I :=
  Monotone.functor (f := fun x => x.1.2) fun _ _ h => h.2

/-- The pair of an element with itself. -/
def diagonal : I ⥤ OrderedPair I :=
  Monotone.functor (f := fun i => ⟨(i, i), le_rfl⟩) fun _ _ h => ⟨h, h⟩

/-- The smaller element precedes the larger one. -/
def firstToSecond : first I ⟶ second I where
  app x := homOfLE x.2

/-- The smaller element, paired with itself, precedes the pair. -/
def diagonalToPair : first I ⋙ diagonal I ⟶ 𝟭 (OrderedPair I) where
  app x := homOfLE (show (⟨(x.1.1, x.1.1), le_rfl⟩ : OrderedPair I) ≤ x from ⟨le_rfl, x.2⟩)

instance mono_nerveMap_diagonal : Mono (nerveMap (diagonal I)) :=
  mono_of_mono_fac (show nerveMap (diagonal I) ≫ nerveMap (first I) = 𝟙 (nerve I) from rfl)

end Functors

variable {I : Type u} [PartialOrder I]

theorem whiskerRight_firstToSecond :
    nerveMap (diagonal I) ▷ Δ[1] ≫ nerveHomotopy (firstToSecond I) = fst (nerve I) Δ[1] :=
  (whiskerRight_nerveMap_comp_nerveHomotopy _ _).trans (nerveHomotopy_id (𝟭 I))

/-- The coCartesian edges of the projection to the larger element are those along which the
smaller one stays. -/
theorem isCoCartesianEdge_second_iff (e : (nerve (OrderedPair I)) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (second I)) e ↔ (e.obj 0).1.1 = (e.obj 1).1.1 := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ f).trans ⟨fun h => ?_, fun h z g w _ => ?_⟩
  · let z : OrderedPair I := ⟨(x.1.1, y.1.2), x.2.trans (leOfHom f).2⟩
    obtain ⟨k, -⟩ := (h (z := z) (homOfLE ⟨le_rfl, (leOfHom f).2⟩) (𝟙 _)
      (Subsingleton.elim _ _)).exists
    exact le_antisymm (leOfHom f).1 (leOfHom k).1
  · exact ⟨homOfLE ⟨h.symm.le.trans (leOfHom g).1, leOfHom w⟩,
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- The projection to the larger element is a coCartesian fibration. -/
theorem isCoCartesianFibration_second : IsCoCartesianFibration (nerveMap (second I)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain rfl : c = a.1.2 := congrArg (fun s : ComposableArrows I 0 => s.obj 0) hxf
  refine ⟨ComposableArrows.mk₁ (homOfLE (show a ≤ ⟨(a.1.1, b), a.2.trans (leOfHom w)⟩ from
    ⟨le_rfl, leOfHom w⟩)), ComposableArrows.ext₀ rfl, ?_, (isCoCartesianEdge_second_iff _).2 rfl⟩
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

variable {X S : SSet.{u}} {p : X ⟶ S} {v : nerve I ⟶ S}

/-- A *natural transformation* from `ι : j ↦ {i ≤ j}` to the functor of a coCartesian fibration `p`,
restricted along `v`: a map over `v` from the coCartesian fibration of the pairs `i ≤ j` that
preserves coCartesian edges. -/
structure IsTransformation (p : X ⟶ S) (v : nerve I ⟶ S) (g : nerve (OrderedPair I) ⟶ X) :
    Prop where
  comp_eq : g ≫ p = nerveMap (second I) ≫ v
  isCoCartesianEdge : ∀ e, IsCoCartesianEdge (nerveMap (second I)) e →
    IsCoCartesianEdge p (g.app _ e)

/-- Every map over `v` is the diagonal of a transformation. -/
theorem exists_isTransformation [Quasicategory S] (hp : IsCoCartesianFibration p)
    (a : nerve I ⟶ X) : ∃ g, IsTransformation p (a ≫ p) g ∧ nerveMap (diagonal I) ≫ g = a := by
  obtain ⟨G, hG, hGi, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono (nerveMap (diagonal I))
    (nerveMap (first I) ≫ a) (nerveHomotopy (firstToSecond I) ≫ a ≫ p) (fst _ _ ≫ a)
    (by rw [ι₀_nerveHomotopy_assoc, Category.assoc])
    (by rw [Category.assoc, reassoc_of% whiskerRight_firstToSecond])
    (by rw [ι₀_fst_assoc]; rfl)
    (fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hp.1 _)
  refine ⟨ι₁ ≫ G, ⟨by rw [Category.assoc, hG, ι₁_nerveHomotopy_assoc], fun e he => ?_⟩,
    by rw [← ι₁_comp_assoc, hGi, ι₁_fst_assoc]⟩
  refine isCoCartesianEdge_app_end hp.1 G e ?_ hGc
  have h : (nerveMap (first I)).app _ e =
      (nerve I).σ 0 (ComposableArrows.mk₀ (e.obj 0).1.1) := by
    refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
    fin_cases k
    exacts [rfl, ((isCoCartesianEdge_second_iff e).1 he).symm]
  rw [hG₀]
  refine cast (congrArg (IsCoCartesianEdge p) ?_) (isCoCartesianEdge_σ hp.1
    (a.app _ (ComposableArrows.mk₀ (e.obj 0).1.1)))
  exact ((congrArg (a.app _) h).trans (σ_naturality_apply a 0 _)).symm

/-- Restrictions of maps that are equivalent over the base are equivalent over it. -/
theorem areNaturallyEquivalentOver_restrict {K L : SSet.{u}} [InnerFibration p] {a b : K ⟶ X}
    (h : AreNaturallyEquivalentOver p a b) (i : L ⟶ K) :
    AreNaturallyEquivalentOver p (i ≫ a) (i ≫ b) := by
  obtain ⟨c, c₀, c₁, hc, hi⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (i ▷ Δ[1] ≫ c) ?_ ?_ ?_ (hi.restrict i)
  · rw [ι₀_comp_assoc, c₀]
  · rw [ι₁_comp_assoc, c₁]
  · rw [Category.assoc, hc, whiskerRight_fst_assoc, Category.assoc]

/-- Two transformations are equivalent exactly if their diagonals are. -/
theorem IsTransformation.areNaturallyEquivalentOver_iff [Quasicategory S]
    (hp : IsCoCartesianFibration p) {g g' : nerve (OrderedPair I) ⟶ X}
    (hg : IsTransformation p v g) (hg' : IsTransformation p v g') :
    AreNaturallyEquivalentOver p g g' ↔
      AreNaturallyEquivalentOver p (nerveMap (diagonal I) ≫ g) (nerveMap (diagonal I) ≫ g') := by
  have := hp.1
  refine ⟨fun h => areNaturallyEquivalentOver_restrict h _, fun h => ?_⟩
  have hc : ∀ {f : nerve (OrderedPair I) ⟶ X} (_ : IsTransformation p v f)
      (k : (nerve (OrderedPair I)) _⦋0⦌), IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const k) (𝟙 Δ[1]) ≫ nerveHomotopy (diagonalToPair I) ≫ f)) := fun hf k =>
    hf.2 (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ nerveHomotopy (diagonalToPair I)))
      ((isCoCartesianEdge_second_iff _).2 rfl)
  have key := hp.areNaturallyEquivalentOver_ends (nerveHomotopy (diagonalToPair I) ≫ g)
    (nerveHomotopy (diagonalToPair I) ≫ g') (by rw [Category.assoc, hg.1, Category.assoc, hg'.1])
    (hc hg) (hc hg') (by
      rw [ι₀_nerveHomotopy_assoc, ι₀_nerveHomotopy_assoc]
      exact areNaturallyEquivalentOver_restrict h (nerveMap (first I)))
  rwa [ι₁_nerveHomotopy_assoc, ι₁_nerveHomotopy_assoc] at key

end OrderedPair

end FurtherTheory
