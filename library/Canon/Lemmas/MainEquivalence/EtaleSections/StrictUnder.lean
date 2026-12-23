import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.EquivalenceSliceVertices
import Canon.Lemmas.InfinityCat.FullyFaithfulSection
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.StrictArrowHomotopy
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Strict objects under a point of a left fibration

Let `q` be a left fibration over the nerve of a simplicial category and `s` a point over `R`.  The
strict category of objects under `R` maps to the objects under `s`, since arrows out of `R` lift to
arrows out of `s`.  A universal point of a further left fibration can be moved to a strict object.

## Main definitions

* `MainEquivalence.underToArrow`
* `MainEquivalence.underArrow`

## Main results

* `MainEquivalence.exists_strictUnder`
* `MainEquivalence.exists_isStronglyInitial_strictUnder`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SimplicialCategory SSet InfinityCat CoherentNerve

noncomputable section

namespace MainEquivalence

/-- The arrow of an object under a point. -/
abbrev underArrow {S : SSet.{u}} (s : S _⦋0⦌) :
    underObjects (𝟙 S) s ⟶ (ihom Δ[1]).obj S :=
  Limits.pullback.fst _ _

section

variable {C D : SSet.{u}}

/-- The arrow of an object under a point, along a map. -/
theorem postcomp_fst (q : D ⟶ C) (e : D _⦋0⦌) :
    underObjects.postcomp q e ≫ underArrow _ = underArrow e ≫ (ihom Δ[1]).map q := by
  rw [underObjects.postcomp, underObjects.mk, Limits.pullback.lift_fst, ← Category.assoc,
    curry_natural_right, underObjects.homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd,
    lift_fst_snd, Category.id_comp, Category.id_comp, curry_uncurry]

/-- An object under a point is determined by its arrow. -/
theorem app_eq_of_arrow_eq {c : C _⦋0⦌} {x y : (underObjects (𝟙 C) c) _⦋0⦌}
    (h : (underArrow c).app _ x = (underArrow c).app _ y) : x = y := by
  have : Mono (lift (SSet.const c) (𝟙 C) : C ⟶ C ⊗ C) :=
    mono_of_mono_fac (lift_snd (SSet.const c) (𝟙 C))
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (underArrow c)).1 inferInstance _) h

end

variable {C : Type (u + 1)} [Category.{u} C]

/-- An object under `R` as an arrow. -/
def underToArrow (R : C) : Under R ⥤ Arrow C where
  obj X := Arrow.mk X.hom
  map m := Arrow.homMk (𝟙 R) m.right ((Category.id_comp _).trans (Under.w m).symm)
  map_comp _ _ := Arrow.hom_ext _ _ (Category.id_comp _).symm rfl

/-- The structure maps of chains under `R` are their arrows. -/
theorem nerveHomotopy_forgetCone (R : C) :
    lift (snd Δ[1] (nerve (Under R))) (fst Δ[1] (nerve (Under R))) ≫
        nerveHomotopy (Under.forgetCone R).π =
      (Δ[1] : SSet.{u + 1}) ◁ nerveMap (underToArrow R) ≫ arrowsEvaluation C := by
  let F : Arrow C ⥤ ComposableArrows C 1 :=
    { obj := fun a => ComposableArrows.mk₁ a.hom
      map := fun g => ComposableArrows.homMk₁ g.left g.right g.w.symm
      map_id := fun _ => ComposableArrows.hom_ext₁ rfl rfl
      map_comp := fun _ _ => ComposableArrows.hom_ext₁ rfl rfl }
  have h : ComposableArrows.mk₁ (Under.forgetCone R).π = (underToArrow R ⋙ F).flip :=
    ComposableArrows.ext₁ rfl rfl (NatTrans.ext (funext fun X =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  ext d x
  exact congrArg (fun G => (SimplexCategory.toCat.map (stdSimplex.objEquiv x.1)).toFunctor.prod'
    x.2 ⋙ Functor.uncurry.obj G) h

variable [SimplicialCategory C] {S H : SSet.{u + 1}} {q : S ⟶ SimplicialNerve C}
  (hq : leftFibrations q) {R : C} {s : S _⦋0⦌}

include hq

/-- **Strict objects under a point of a left fibration**: the objects under `R` of a simplicial
category act on the points over `R`. -/
theorem exists_strictUnder
    (hs : q.app _ s = (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    ∃ L : nerve (Under R) ⟶ underObjects (𝟙 S) s,
      L ≫ underObjects.base (𝟙 S) s ≫ q = nerveMap (Under.forget R) ≫ ofNerve C ∧
      L ≫ underArrow s ≫ (ihom Δ[1]).map q =
        nerveMap (underToArrow R) ≫ strictArrows C := by
  obtain ⟨H, hH, h₀⟩ := hq.exists_homotopy_lift₀
    (nerveHomotopy (Under.forgetCone R).π ≫ ofNerve C) (SSet.const s) (by
      rw [ι₀_nerveHomotopy_assoc, nerveMap_const, SSet.const_comp, hs]
      exact (SSet.const_comp _ _).symm)
  refine ⟨underObjects.mk (ι₁ ≫ H) H h₀ (Category.comp_id _).symm, ?_, ?_⟩
  · rw [← Category.assoc, underObjects.mk_base, Category.assoc, hH, ι₁_nerveHomotopy_assoc]
  · rw [underObjects.mk, ← Category.assoc, Limits.pullback.lift_fst, ← curry_natural_right,
      Category.assoc, hH, strictArrows, ← curry_natural_left, ← Category.assoc,
      nerveHomotopy_forgetCone, Category.assoc]

variable [Quasicategory (SimplicialNerve C)] {f : H ⟶ S} (hf : leftFibrations f)
  {L : nerve (Under R) ⟶ underObjects (𝟙 S) s}
  (hL : L ≫ underObjects.base (𝟙 S) s ≫ q = nerveMap (Under.forget R) ≫ ofNerve C)
  (hL' : L ≫ underArrow s ≫ (ihom Δ[1]).map q = nerveMap (underToArrow R) ≫ strictArrows C)

include hf hL hL' in
/-- A universal point moves to the strict object of an equivalent map. -/
theorem exists_isStronglyInitial_strictUnder {c : (underObjects f s) _⦋0⦌}
    (hc : IsStronglyInitial c) {X X' : Under R}
    (hcX : (underObjects.toArrowsUnder f s ≫ underArrow s ≫ (ihom Δ[1]).map q).app _ c =
      (strictArrows C).app (op ⦋0⦌) (ComposableArrows.mk₀ ((underToArrow R).obj X')))
    (v : X ⟶ X') (hv : InfinityCat.IsInvertibleEdge ((nerve.edgeMk v.right).map (ofNerve C))) :
    ∃ c' : (underObjects f s) _⦋0⦌, IsStronglyInitial c' ∧
      (underObjects.toArrowsUnder f s).app _ c' = L.app (op ⦋0⦌) (ComposableArrows.mk₀ X) := by
  have := hq.innerFibration
  have : Quasicategory S := quasicategory_of_innerFibration q
  have hb := underObjects.leftFibrations_base (𝟙 S) s
  have := hb.innerFibration
  have : Quasicategory (underObjects (𝟙 S) s) :=
    quasicategory_of_innerFibration (underObjects.base (𝟙 S) s)
  have hP : leftFibrations (underObjects.toArrowsUnder f s) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (underObjects.isPullback_toArrowsUnder f s).flip hf
  have harr : ∀ x : (underObjects (𝟙 S) s) _⦋0⦌,
      (underArrow (q.app _ s)).app _ ((underObjects.postcomp q s).app _ x) =
        (underArrow s ≫ (ihom Δ[1]).map q).app _ x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (postcomp_fst q s) _) x
  have hX' : (underArrow s ≫ (ihom Δ[1]).map q).app _
      (L.app (op ⦋0⦌) (ComposableArrows.mk₀ X')) =
        (strictArrows C).app (op ⦋0⦌) (ComposableArrows.mk₀ ((underToArrow R).obj X')) := by
    have h₀ : (nerveMap (underToArrow R)).app (op ⦋0⦌) (ComposableArrows.mk₀ X') =
        ComposableArrows.mk₀ ((underToArrow R).obj X') := ComposableArrows.ext₀ rfl
    have h₁ : (underArrow s ≫ (ihom Δ[1]).map q).app (op ⦋0⦌)
        (L.app (op ⦋0⦌) (ComposableArrows.mk₀ X')) = (strictArrows C).app (op ⦋0⦌)
          ((nerveMap (underToArrow R)).app (op ⦋0⦌) (ComposableArrows.mk₀ X')) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hL' (op ⦋0⦌)) (ComposableArrows.mk₀ X')
    exact h₁.trans (congrArg _ h₀)
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_trivialFibrations
    (underObjects.trivialFibrations_postcomp hq s) ((underObjects.toArrowsUnder f s).app _ c)
    (L.app (op ⦋0⦌) (ComposableArrows.mk₀ X')) (app_eq_of_arrow_eq ((harr _).trans (hcX.trans
      (hX'.symm.trans (harr _).symm))))
  obtain ⟨c₁, -, hc₁, hc₁e, -⟩ := hP.exists_isStronglyInitial_of_invertible hc rfl e
    he.nonempty_invStruct
  have hv₁ : (underObjects.base (𝟙 S) s ≫ q).app (op ⦋1⦌) ((nerve.edgeMk v).map L).edge =
      ((nerve.edgeMk v.right).map (ofNerve C)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋1⦌)) (nerve.edgeMk v).edge).trans
      (congrArg ((ofNerve C).app (op ⦋1⦌)) (InfinityCat.nerveMap_app_mk₁ (Under.forget R) v))
  have hv' : InfinityCat.IsInvertibleEdge ((nerve.edgeMk v).map L) :=
    (isInvertibleEdge_iff_edge _).2 ((leftFibrations.comp hb hq).isInvertibleEdge_of_map
      (hv₁ ▸ (isInvertibleEdge_iff_edge _).1 hv))
  obtain ⟨I⟩ := hv'.nonempty_invStruct
  obtain ⟨c₂, -, hc₂, hc₂e, -⟩ := hP.exists_isStronglyInitial_of_invertible hc₁ hc₁e I.inv
    ⟨⟨(nerve.edgeMk v).map L, I.invHomId, I.homInvId⟩⟩
  exact ⟨c₂, hc₂, hc₂e⟩

end MainEquivalence
