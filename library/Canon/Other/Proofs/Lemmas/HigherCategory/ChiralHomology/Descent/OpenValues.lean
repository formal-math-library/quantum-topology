import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandedSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFaces

/-!
# Values at a diagram of open subsets

The values of a section at the members of a diagram of open subsets of a given one form a cylinder
ending at its value there. Over the discs lying in the members, the triangle from the discs
through the members to the open subset carries this cylinder to the cocone over the discs.

## Main definitions

* `Canon.DiscsAndOpens.openValues`
* `Canon.DiscsAndOpens.openTriangle`

See more: Lurie, *Higher algebra*, Sections 3.1.2 and 5.5.4.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open Canon.coherentNerve (Sub compAt constAt objAt)

universe u

namespace Canon.DiscsAndOpens

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U : Opens M.carrier}

variable {J : Type} [SmallCategory J] (W : J ⥤ Opens M.carrier) (hW : ∀ j, W.obj j ≤ U)

/-- The members of the diagram with the open subset containing them as cone point. -/
def coneOpens : Fin 2 × J ⥤ Opens M.carrier :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (show W ⟶ (Functor.const J).obj U from
      { app := fun j ↦ homOfLE (hW j), naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }))

theorem coneOpens_le : ∀ x, (coneOpens W hW).obj x ≤ U := by
  rintro ⟨i, j⟩
  match i with
  | 0 => exact hW j
  | 1 => exact le_rfl

variable {W}

/-- Open subsets as tuples of one. -/
def oneOpens {J : Type} [SmallCategory J] (V : J ⥤ Opens M.carrier) : J ⥤ OpenTuple M.carrier where
  obj j := OpenTuple.one (V.obj j)
  map f := OpenTuple.oneHom (V.map f).le
  map_id _ := rfl
  map_comp f g := (OpenTuple.oneHom_comp (V.map f).le (V.map g).le).symm

theorem isActiveFamily_oneOpens {J : Type} [SmallCategory J] (V : J ⥤ Opens M.carrier) :
    OpenTuple.IsActiveFamily (oneOpens V) :=
  ⟨fun _ i j h ↦ absurd (Subsingleton.elim (α := Fin 1) i j) h,
    fun _ _ ↦ Option.some_ne_none _⟩

variable (W)

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (H : NerveSection (toGamma M).toNerve S.diagram)

/-- The values of a section at the tuples of open subsets. -/
noncomputable abbrev opensSection :
    NerveSection (nerveMap (OpenTuple.toGamma M.carrier)) S.diagram :=
  H.pullback (ofOpens M).ofNerve

/-- The cylinder of values at the members of the diagram, ending at that at `U`. -/
noncomputable def openValues :
    SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J) ⊗ Δ[1] ⟶ S.underlying :=
  nerveCylinder J ≫
    OpenTuple.IsActiveFamily.foldValues (opensSection H)
      (isActiveFamily_oneOpens (coneOpens W hW))

theorem isPartFamily_openPart :
    coherentNerve.IsPartFamily
      fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ openPart (hW (t.obj 0)) :=
  fun e ↦ exists_compAt_openPart (W.map e.hom).le (hW _)

theorem toGamma_openPart_ne_none {V : Opens M.carrier} (h : V ≤ U) {A : DiscsAndOpens M}
    (e : coherentNerve.point (openVertex M U) = A) {D : Sub A} (hD : D = (openPart h).ofEq e)
    (i : Fin _) : ((toGamma M).map D.hom).toFun i ≠ none := by
  subst hD e
  exact Option.some_ne_none _

theorem toGamma_refl_ne_none {A : DiscsAndOpens M} {D : Sub A} (hD : D = Sub.refl A) (i : Fin _) :
    ((toGamma M).map D.hom).toFun i ≠ none := by
  subst hD
  show ((toGamma M).map ((eId SSet.{0} A).app (op ⦋0⦌) PUnit.unit)).toFun i ≠ none
  rw [(toGamma M).map_id]
  exact Option.some_ne_none _

/-- A simplex filled from discs through members to the open subset forgets no point. -/
theorem isActiveSimplex_fill {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m) {D : Fin (m.unop.len + 1) → Opens M.carrier}
    (hD : ∀ i, D i ≤ U) (τ : m.unop ⟶ ⦋2⦌)
    (h : coherentNerve.IsMonotone fun i ↦ openPart (hD i))
    (hx : ∀ i, (discsToSlice M U).app m σ ∈ (coherentNerve.landing (openPart (hD i))).obj m) :
    IsActiveSimplex
      (coherentNerve.fill ((discsToSlice M U).app m σ) (fun i ↦ openPart (hD i)) τ h hx) := by
  refine IsActiveSimplex.lift ((isActiveSimplex_ofCone σ.1).map _) _ fun x i ↦ ?_
  by_cases hτ : τ.toOrderHom x.as.down = 1
  · exact toGamma_openPart_ne_none _ _ (dif_pos hτ) i
  · exact toGamma_refl_ne_none (dif_neg hτ) i

/-- The discs lying in the members, over the index, at the universe of the values. -/
noncomputable abbrev landedSimplex :
    (SSet.uliftFunctor.{u, 0}.obj (CategoryTheory.nerve J) ⊗
      SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U))).Subcomplex :=
  SSet.mappingSimplex (landedFamily W hW)

/-- A point over the triangle at the universe of the nerve. -/
noncomputable def lowerPoint {m : SimplexCategoryᵒᵖ}
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).obj m) :
    ((SSet.mappingSimplex (coherentNerve.landingFamily
      (fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ openPart (hW (t.obj 0))) (discsToSlice M U)) :
        SSet.{0}) ⊗ Δ[2]).obj m :=
  (⟨(q.1.1.1.down, q.1.1.2.down), fun i ↦ q.1.2 i⟩,
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv q.2))

/-- The simplex from discs through members to the open subset at a point of the triangle. -/
noncomputable def triangleSimplex {m : SimplexCategoryᵒᵖ}
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).obj m) : (nerve M).obj m :=
  (coherentNerve.triangle (j := discsToSlice M U) (isPartFamily_openPart W hW)).app m
    (lowerPoint W hW q)

theorem triangleSimplex_eq_fill {m : SimplexCategoryᵒᵖ}
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).obj m) :
    triangleSimplex W hW q = coherentNerve.fill ((discsToSlice M U).app m q.1.1.2.down)
      (fun i ↦ openPart (hW (q.1.1.1.down.obj i))) (SSet.stdSimplex.objEquiv q.2)
      ((isPartFamily_openPart W hW).isMonotone (m := m) q.1.1.1.down) fun i ↦ q.1.2 i :=
  rfl

theorem isActiveSimplex_triangleSimplex {m : SimplexCategoryᵒᵖ}
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).obj m) :
    IsActiveSimplex (triangleSimplex W hW q) := by
  rw [triangleSimplex_eq_fill]
  exact isActiveSimplex_fill q.1.1.2.down _ _ _ _

theorem lowerPoint_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).obj m) :
    lowerPoint W hW (((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).map g q) =
      ((SSet.mappingSimplex (coherentNerve.landingFamily
        (fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ openPart (hW (t.obj 0))) (discsToSlice M U)) :
          SSet.{0}) ⊗ Δ[2]).map g (lowerPoint W hW q) :=
  Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl

theorem triangleSimplex_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (q : ((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).obj m) :
    triangleSimplex W hW (((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).map g q) =
      (nerve M).map g (triangleSimplex W hW q) := by
  show (coherentNerve.triangle (j := discsToSlice M U) (isPartFamily_openPart W hW)).app m'
    (lowerPoint W hW (((landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2]).map g q)) = _
  rw [lowerPoint_map]
  show _ = (nerve M).map g ((coherentNerve.triangle (j := discsToSlice M U)
    (isPartFamily_openPart W hW)).app m (lowerPoint W hW q))
  generalize lowerPoint W hW q = q'
  generalize coherentNerve.triangle (j := discsToSlice M U) (isPartFamily_openPart W hW) = T at *
  exact NatTrans.naturality_apply T g q'

/-- The values along the triangle from the discs through the members to the open subset. -/
noncomputable def openTriangle :
    (landedSimplex.{u} W hW : SSet.{u}) ⊗ Δ[2] ⟶ S.underlying where
  app m := ↾fun q ↦ pushedValue H (triangleSimplex W hW q)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    refine Eq.trans (congrArg (pushedValue H) (triangleSimplex_map W hW g q)) ?_
    exact pushedValue_map_of_isActiveSimplex H g (isActiveSimplex_triangleSimplex W hW q)

/-- At the whole open subset the part is the identity. -/
theorem openPart_self : openPart (le_refl U) = Sub.refl _ :=
  rfl

theorem openPart_congr {V V' : Opens M.carrier} (e : V = V') (h : V ≤ U) (h' : V' ≤ U) :
    openPart h = openPart h' := by
  subst e
  rfl

/-- The cylinder of parts is the chain of tuples. -/
theorem partCylinder_openPart {m : SimplexCategoryᵒᵖ} (t : (CategoryTheory.nerve J).obj m)
    (τ : m.unop ⟶ ⦋1⦌) :
    (coherentNerve.partCylinder (isPartFamily_openPart W hW)).app m
        (t, SSet.stdSimplex.objEquiv.symm τ) =
      (ofOpens M).ofNerve.app m
        (Functor.prod' (SimplexCategory.toCat.map τ).toFunctor t ⋙
          oneOpens (coneOpens W hW)) := by
  let c : ComposableArrows (Fin 2 × J) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map τ).toFunctor t
  let d : ComposableArrows (OpenTuple M.carrier) m.unop.len := c ⋙ oneOpens (coneOpens W hW)
  let P : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) →
      Sub (coherentNerve.point (openVertex M U)) := fun a ↦
    openPart (coneOpens_le W hW (c.obj a.as.down))
  have key : ∀ a b L (p : (CategoryTheory.nerve (a ⟶ b)).obj L),
      compAt ((((ofOpens M).ofNerve.app m d).map a b).app L p) (constAt (P b).hom L) =
        compAt (constAt (P a).hom L)
          (((coherentNerve.constSimplex (v := openVertex M U) m).map a b).app L p) := by
    intro a b L p
    refine Eq.trans ?_ (congrArg (compAt _)
      (coherentNerve.map_self_eq_eId (openVertex M U) ⟨⟨0⟩⟩ L
        (((SimplicialThickening.functor
          (SimplexCategory.const m.unop ⦋0⦌ 0).toOrderHom.uliftMap).map a b).app L p))).symm
    refine Eq.trans ?_ (coherentTriangle.comp_eId_apply _).symm
    exact congrArg DiscsAndOpensHom.opens (Subtype.ext (Category.comp_id _))
  obtain ⟨hl, e⟩ := coherentNerve.eq_lift
    (σ := coherentNerve.constSimplex (v := openVertex M U) m)
    ((ofOpens M).ofNerve.app m d) (fun a ↦ (P a).hom) (fun a ↦ (P a).injective) key
  refine Eq.trans ?_ e.symm
  refine coherentNerve.lift_congr rfl (fun a ↦ heq_of_eq ?_) _ _
  show coherentNerve.endCorner (v := openVertex M U) _ τ a = P a
  have hc : c.obj a.as.down = (τ.toOrderHom a.as.down, t.obj a.as.down) := rfl
  by_cases hτ : τ.toOrderHom a.as.down = 0
  · refine (if_pos hτ).trans (openPart_congr ?_ (hW _) (coneOpens_le W hW _))
    rw [hc, hτ]
    rfl
  · refine (if_neg hτ).trans (openPart_self.symm.trans
      (openPart_congr ?_ le_rfl (coneOpens_le W hW _)))
    rw [hc, Fin.eq_one_of_ne_zero _ hτ]
    rfl

end Canon.DiscsAndOpens
