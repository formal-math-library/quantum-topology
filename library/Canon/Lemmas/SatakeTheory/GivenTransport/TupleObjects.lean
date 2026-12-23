import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.Family.PartPointsGlue
import Canon.Lemmas.LanglandsTheory.Family.PositionRegions

/-!
# Objects over a tuple in a family on correspondences

An object over a tuple of a family on correspondences is given by its values at the positions of
the tuple.

## Main results

* `SatakeTheory.toFamily_app_eq`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPart positionPoints toParts toParts_bijective)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- The tuple at the start of an operation. -/
abbrev startTuple (σ : ComposableArrows O 1) : ComposableArrows O 0 :=
  σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor

/-- The tuple at its end. -/
abbrev endTuple (σ : ComposableArrows O 1) : ComposableArrows O 0 :=
  σ.whiskerLeft (SimplexCategory.δ (0 : Fin 2)).toOrderHom.monotone.functor

/-- The points over a part of a face are those over the same part of the chain. -/
theorem toPoints_restrict {n m : ℕ} {σ : ComposableArrows O n} (τ : Fin (m + 1) →o Fin (n + 1))
    (x : SubOperation π (σ.whiskerLeft τ.monotone.functor)) :
    toPoints ω _ x ≫ partPoints.restrict ω σ τ =
      toPoints ω σ ((SubOperation.restrict σ τ).obj x) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, partPoints.restrict, pullback.lift_fst]
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  · rw [Category.assoc, partPoints.restrict, pullback.lift_snd]
    exact (toPoints_snd x).trans (toPoints_snd ((SubOperation.restrict σ τ).obj x)).symm

/-- The points at a position are those over its part. -/
theorem toParts_eq_toPoints (r : Fin (π.obj (σ₀.obj 0)).card) :
    toParts ω σ₀ r = toPoints ω (constantChain σ₀ 0) (positionPart σ₀ r) :=
  pullback.hom_ext ((pullback.lift_fst _ _ _).trans
      ((SSet.comp_const _ _).trans (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

/-- An object over a tuple, read over the constant chain at the tuple. -/
theorem object_eq_constantChain {s₀ : partPoints ω σ₀ ⟶ E}
    (hs₀ : IsCorrespondenceSection ω β p σ₀ s₀) :
    (⟨σ₀, s₀, hs₀⟩ : (correspondenceFamily ω β p) _⦋0⦌) =
      ⟨constantChain σ₀ 0, _, hs₀.restrict ω β p (OrderHom.const (Fin 1) 0)⟩ := by
  have h := ConcreteCategory.congr_hom ((correspondenceFamily ω β p).map_id (op ⦋0⦌)) ⟨σ₀, s₀, hs₀⟩
  exact h.symm.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => (correspondenceFamily ω β p).map θ.op
    (⟨σ₀, s₀, hs₀⟩ : (correspondenceFamily ω β p) _⦋0⦌))
      (Subsingleton.elim (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)))

/-- Collapsing a tuple changes nothing. -/
theorem collapse_zero : collapse ω σ₀ 0 = 𝟙 (partPoints ω (constantChain σ₀ 0)) := by
  refine hom_ext_of_partAt (fun d x k => ?_)
    ((restrict_snd ω _).trans (Category.id_comp _).symm)
  refine (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) x k).trans ?_
  exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
    HEq.rfl

/-- The family of an object of the sections over a tuple. -/
abbrev vertexValues (v : (vertexSections ω β p σ₀) _⦋0⦌) : partPoints ω (constantChain σ₀ 0) ⟶ E :=
  lift (𝟙 _) (SSet.const v) ≫ vertexFamily ω β p σ₀

/-- The object of the family on correspondences of an object of the sections over a tuple. -/
theorem toFamily_app_vertex (v : (vertexSections ω β p σ₀) _⦋0⦌) :
    ((toFamily ω β p σ₀).app _ v).2.1 = vertexValues v := by
  change toLevel ω σ₀ 0 ≫ _ ◁ SSet.yonedaEquiv.symm v ≫ vertexFamily ω β p σ₀ = _
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ vertexFamily ω β p σ₀) ?_)
  rw [lift_whiskerLeft, collapse_zero, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The position of a tuple, as a part. -/
abbrev tuplePart (r : Fin (π.obj (σ₀.obj 0)).card) : SubOperation π σ₀ :=
  ⟨0, 0, 0, le_rfl, le_rfl, r⟩

/-- The value at a position, read over the constant chain at the tuple. -/
theorem toParts_restrict (r : Fin (π.obj (σ₀.obj 0)).card) (s₀ : partPoints ω σ₀ ⟶ E) :
    toParts ω σ₀ r ≫ partPoints.restrict ω σ₀ (OrderHom.const (Fin 1) 0) ≫ s₀ =
      toPoints ω σ₀ (tuplePart r) ≫ s₀ := by
  rw [toParts_eq_toPoints]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s₀) (toPoints_restrict _ (positionPart σ₀ r)))

/-- **Objects over a tuple** are determined by their values at its positions. -/
theorem toFamily_app_eq {s₀ : partPoints ω σ₀ ⟶ E} (hs₀ : IsCorrespondenceSection ω β p σ₀ s₀)
    (v : (vertexSections ω β p σ₀) _⦋0⦌)
    (h : ∀ r, toParts ω σ₀ r ≫ vertexValues v = toPoints ω σ₀ (tuplePart r) ≫ s₀) :
    (toFamily ω β p σ₀).app _ v = ⟨σ₀, s₀, hs₀⟩ := by
  rw [object_eq_constantChain hs₀]
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  exact (toFamily_app_vertex v).trans (hom_ext_of_summands
    (fun r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card) => toParts ω σ₀ r.down)
    (toParts_bijective ω σ₀) fun r => (h r.down).trans (toParts_restrict r.down s₀).symm)

/-- An object of the sections over a tuple is an object over the tuple with the same values at its
positions. -/
theorem exists_toFamily_app_eq (v : (vertexSections ω β p σ₀) _⦋0⦌) :
    ∃ (s₀ : partPoints ω σ₀ ⟶ E) (hs₀ : IsCorrespondenceSection ω β p σ₀ s₀),
      (toFamily ω β p σ₀).app _ v = ⟨σ₀, s₀, hs₀⟩ ∧
        ∀ r, toPoints ω σ₀ (tuplePart r) ≫ s₀ = toParts ω σ₀ r ≫ vertexValues v := by
  have key : ∀ x : (correspondenceFamily ω β p) _⦋0⦌, x.1 = σ₀ →
      ∃ s₀ hs₀, x = ⟨σ₀, s₀, hs₀⟩ := by
    rintro ⟨_, s₀, hs₀⟩ rfl
    exact ⟨s₀, hs₀, rfl⟩
  obtain ⟨s₀, hs₀, h⟩ := key ((toFamily ω β p σ₀).app _ v) (ComposableArrows.ext₀ rfl)
  refine ⟨s₀, hs₀, h, fun r => ?_⟩
  rw [← toParts_restrict, ← toFamily_app_vertex]
  have h' : (toFamily ω β p σ₀).app _ v =
      ⟨constantChain σ₀ 0, _, hs₀.restrict ω β p (OrderHom.const (Fin 1) 0)⟩ :=
    h.trans (object_eq_constantChain hs₀)
  have e := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h').2)
  exact congrArg (toParts ω σ₀ r ≫ ·) e.symm

end SatakeTheory

end
