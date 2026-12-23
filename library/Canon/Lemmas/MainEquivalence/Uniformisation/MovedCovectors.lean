import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Uniformisation.FormDetermines
import Canon.MainEquivalence.MovedCovector

/-!
# Covectors of bundles changed by loops

## Main results

* `SatakeTheory.MainEquivalence.loopForm_of_isMap_toPush`: larger algebras.
* `SatakeTheory.MainEquivalence.exists_isMoved`: covectors that are regular on the changed bundle.
* `SatakeTheory.MainEquivalence.isMap_of_loopForm_eq`: covectors with the same form.
* `SatakeTheory.MainEquivalence.IsMoved.exists_isMap_of_arc`: arcs only change the frame.
* `SatakeTheory.MainEquivalence.IsMoved.exists_isMap_of_mul`: changes by two loops.
* `SatakeTheory.MainEquivalence.IsMoved.exists_isMoved_of_mul_mem`: changes that cancel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries MonObj PowerSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X}

/-- A map from a moved point to another one, with both points moved further. -/
def OffPoint.moveMulHom {P Q : OffPoint G C} {g : C.meet.obj (op P.algebra) ⟶ G} (m : P.move g ⟶ Q)
    {h g' : C.meet.obj (op P.algebra) ⟶ G} (hg : g' = g * h) {h' : C.meet.obj (op Q.algebra) ⟶ G}
    (hh : C.meet.map m.map.op ≫ h = h') : P.move g' ⟶ Q.move h' where
  map := m.map
  torsor := m.torsor
  point := by
    subst hg
    show (lift Q.point h' ≫ Q.torsor.act) ≫ m.torsor.hom =
      C.meet.map m.map.op ≫ lift P.point (g * h) ≫ P.torsor.act
    have e : lift P.point (g * h) ≫ P.torsor.act =
        lift (lift P.point g ≫ P.torsor.act) h ≫ P.torsor.act := P.torsor.action.act_mul _ _ _
    rw [e, Category.assoc, m.torsor.act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
      lift_snd, m.point, hh]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {P : OffPoint (LanglandsStatement.hopfGroup k H) C}

/-- The restriction of a glued bundle. -/
def Glueing.toFrame (F : Glueing P) : P ⟶ OffPoint.ofFrame (C := C) F.toBun F.frame F.frame_proj :=
  F.restrictHom (.ofFrame (C := C) F.toBun F.frame F.frame_proj) (𝟙 F.toBun)
    ((Category.comp_id _).trans ((congrArg (· ≫ F.frame) (C.disc.map_id _)).trans
      (Category.id_comp _)).symm)

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Base change of tangent vectors along the identity. -/
theorem tangentBaseChange_mapCoeff_id {A : CommAlgCat.{u} k} (v : tangentSpace k H A⸨X⸩) :
    tangentBaseChange (mapCoeffAlgHom (𝟙 A : A ⟶ A).hom) v = v :=
  Subtype.ext (DFunLike.ext _ _ fun _ => HahnSeries.ext rfl)

variable [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {E : BunPoint X (hopfGroup k H)} [Algebra.FiniteType k H]

/-- The form of a covector of a glued bundle in the frame of the bundle. -/
theorem loopForm_discFrame {Q : OffPoint (hopfGroup k H) (pointCover ht)} (F : Glueing Q)
    (φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun) (v : tangentSpace k H Q.algebra⸨X⸩) :
    loopForm (discFrame F) φ v = F.loopForm φ v := by
  let F' := Glueing.ofFrame (C := pointCover ht) F.toBun F.frame F.frame_proj
  have h : F.frame ≫ (𝟙 F.toBun : F'.toBun ⟶ F.toBun).torsor.hom =
      (pointCover ht).disc.map (𝟙 F.toBun : F'.toBun ⟶ F.toBun).map.op ≫ F'.frame :=
    (Category.comp_id _).trans ((congrArg (· ≫ F.frame)
      ((pointCover ht).disc.map_id _)).trans (Category.id_comp _)).symm
  have h₁ : φ.IsMap (F'.hom F (F'.restrictHom F (𝟙 _) h)) φ := by
    rw [F'.hom_restrictHom F (𝟙 _) h]
    exact φ.isMap_id
  exact (Glueing.loopForm_of_isMap (E := F') (F := F) h₁ v).symm.trans
    (congrArg _ (tangentBaseChange_mapCoeff_id v))

/-- The map to the inverse image of a bundle with a frame. -/
def DiscFrame.toPush (r : DiscFrame ht E) {B : CommAlgCat.{u} k} (f : E.algebra ⟶ B)
    (G : Glueing (r.offPoint.push f)) : E ⟶ G.toBun :=
  (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).hom G (r.offPoint.toPush f)

/-- **Larger algebras**: the form of the image of a covector is the image of its form. -/
theorem loopForm_of_isMap_toPush {r : DiscFrame ht E} {B : CommAlgCat.{u} k} {f : E.algebra ⟶ B}
    {G : Glueing (r.offPoint.push f)} {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) G.toBun} (h : ξ.IsMap (r.toPush f G) ξ')
    (v : tangentSpace k H E.algebra⸨X⸩) :
    loopForm (discFrame G) ξ' (tangentBaseChange (mapCoeffAlgHom f.hom) v) =
      f.hom (loopForm r ξ v) := by
  have e := Glueing.loopForm_of_isMap (E := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj)
    (F := G) (m := r.offPoint.toPush f) (φ := ξ) (φ' := ξ') h v
  have e' := loopForm_discFrame G ξ' (tangentBaseChange (mapCoeffAlgHom f.hom) v)
  exact e'.trans e

/-- **Covectors that are regular on the changed bundle.** -/
theorem exists_isMoved [Algebra.Smooth k H] (r : DiscFrame ht E)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (g : LoopGroup k H E.algebra)
    (F : Glueing (r.offPoint.move (loopSection k H E.algebra g)))
    (h : ∀ v, loopForm r ξ (tangentAdjoint g (integral v)) = 0) :
    ∃ ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun, IsMoved r ξ g ξ' :=
  let ⟨ξ', h'⟩ := (Glueing.exists_covector_move
    (E := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj) F h)
  ⟨ξ', fun v => (loopForm_discFrame F ξ' v).trans (h' v)⟩

/-- The form of a covector kills the arcs, conjugated by arcs. -/
theorem loopForm_of_mem_range (r : DiscFrame ht E)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) {g : LoopGroup k H E.algebra}
    (hg : g ∈ (ArcGroup.toLoopGroup k H E.algebra).range) (v : tangentSpace k H E.algebra⟦X⟧) :
    loopForm r ξ (tangentAdjoint g (integral v)) = 0 := by
  obtain ⟨a, rfl⟩ := hg
  exact (congrArg _ (tangentMap_tangentAdjoint _ a v)).symm.trans
    ((Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).loopForm_integral ξ _)

/-- A covector that is moved to another bundle is regular there. -/
theorem IsMoved.loopForm_eq_zero {r : DiscFrame ht E}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E} {g : LoopGroup k H E.algebra}
    {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h : IsMoved r ξ g ξ')
    (v : tangentSpace k H E.algebra⟦X⟧) : loopForm r ξ (tangentAdjoint g (integral v)) = 0 :=
  (h _).symm.trans ((loopForm_discFrame F ξ' _).trans (F.loopForm_integral ξ' v))

section Determined

variable [CharZero k] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {P Q : OffPoint (hopfGroup k H) (pointCover ht)} {F : Glueing P}
  {F' : Glueing Q} {φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun}
  {φ' : Covector (X := bunStack X (hopfGroup k H)) F'.toBun}

include hH in
/-- A covector is the image of one with the same form. -/
theorem isMap_of_loopForm_eq (m : P ⟶ Q) [IsIso m.map]
    (h : ∀ v, F'.loopForm φ' (tangentBaseChange (mapCoeffAlgHom m.map.hom) v) =
      m.map.hom (F.loopForm φ v)) : φ.IsMap (F.hom F' m) φ' := by
  have : IsIso ((bunStack X (hopfGroup k H)).p.map (F.hom F' m)) := ‹IsIso m.map›
  have := isIso_of_isIso_map (X := bunStack X (hopfGroup k H)) (F.hom F' m)
  obtain ⟨φ₁, h₁⟩ := φ.exists_isMap_of_isIso (F.hom F' m)
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain rfl : φ₁ = φ' := Glueing.eq_of_loopForm_eq hH fun v => by
    have hv : tangentBaseChange (mapCoeffAlgHom m.map.hom)
        (tangentBaseChange (mapCoeffAlgHom (inv m.map).hom) v) = v := by
      have e : mapCoeffAlgHom (inv m.map ≫ m.map).hom =
        (mapCoeffAlgHom m.map.hom).comp (mapCoeffAlgHom (inv m.map).hom) := rfl
      refine (tangentBaseChange_comp _ _ v).trans ?_
      rw [← e, IsIso.inv_hom_id]
      exact tangentBaseChange_mapCoeff_id v
    rw [← hv, Glueing.loopForm_of_isMap h₁, h]
  exact h₁


variable {r : DiscFrame ht E} {ξ : Covector (X := bunStack X (hopfGroup k H)) E}

include hH in
/-- **Arcs only change the frame.** -/
theorem IsMoved.exists_isMap_of_arc {g : LoopGroup k H E.algebra}
    (hg : g ∈ (ArcGroup.toLoopGroup k H E.algebra).range)
    {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h : IsMoved r ξ g ξ') :
    ∃ u : E ⟶ F.toBun, u.map = 𝟙 _ ∧ ξ.IsMap u ξ' := by
  obtain ⟨a, rfl⟩ := hg
  let E₁ := (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).moveArc a
  have : IsIso (𝟙 (r.offPoint.move (loopSection k H E.algebra
    (ArcGroup.toLoopGroup k H _ a)))).map := inferInstanceAs (IsIso (𝟙 E.algebra))
  refine ⟨E₁.hom F (𝟙 _), rfl, isMap_of_loopForm_eq (F := E₁) hH (𝟙 _) fun v => ?_⟩
  refine (congrArg _ (tangentBaseChange_mapCoeff_id v)).trans
    ((loopForm_discFrame F ξ' v).symm.trans ((h v).trans ?_))
  exact (Glueing.loopForm_moveArc (E := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj)
    ξ a v).symm

/-- The bundle changed by two loops, off the point. -/
def moveTwice {g h : LoopGroup k H E.algebra}
    (F : Glueing (r.offPoint.move (loopSection k H E.algebra g))) :
    r.offPoint.move (loopSection k H E.algebra (g * h)) ⟶
      (discFrame F).offPoint.move (loopSection k H E.algebra h) :=
  OffPoint.moveMulHom F.toFrame (loopSection_mul k H _ g h)
    ((congrArg (· ≫ _) ((pointCover ht).meet.map_id _)).trans (Category.id_comp _))

include hH in
/-- **Changes by two loops.** -/
theorem IsMoved.exists_isMap_of_mul {g h : LoopGroup k H E.algebra}
    {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
    {ξ₁ : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h₁ : IsMoved r ξ g ξ₁)
    {F₂ : Glueing ((discFrame F).offPoint.move (loopSection k H E.algebra h))}
    {ξ₂ : Covector (X := bunStack X (hopfGroup k H)) F₂.toBun}
    (h₂ : IsMoved (discFrame F) ξ₁ h ξ₂)
    {F' : Glueing (r.offPoint.move (loopSection k H E.algebra (g * h)))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F'.toBun} (h' : IsMoved r ξ (g * h) ξ') :
    ∃ u : F'.toBun ⟶ F₂.toBun, u.map = 𝟙 _ ∧ ξ'.IsMap u ξ₂ := by
  have : IsIso (moveTwice (h := h) F).map := inferInstanceAs (IsIso (𝟙 E.algebra))
  refine ⟨F'.hom F₂ (moveTwice F), rfl, isMap_of_loopForm_eq (F := F') hH (moveTwice F) fun v => ?_⟩
  refine (congrArg _ (tangentBaseChange_mapCoeff_id v)).trans
    ((loopForm_discFrame F₂ ξ₂ v).symm.trans ((h₂ v).trans ((h₁ _).trans ?_)))
  refine Eq.trans ?_ ((h' v).symm.trans (loopForm_discFrame F' ξ' v))
  rw [tangentAdjoint_mul]
  rfl

include hH in
/-- **Changes that cancel up to an arc.** -/
theorem IsMoved.exists_isMoved_of_mul_mem {g h : LoopGroup k H E.algebra}
    (hgh : g * h ∈ (ArcGroup.toLoopGroup k H E.algebra).range)
    {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
    {ξ₁ : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h₁ : IsMoved r ξ g ξ₁)
    (F₂ : Glueing ((discFrame F).offPoint.move (loopSection k H E.algebra h))) :
    ∃ (ξ₂ : Covector (X := bunStack X (hopfGroup k H)) F₂.toBun) (u : E ⟶ F₂.toBun),
      IsMoved (discFrame F) ξ₁ h ξ₂ ∧ u.map = 𝟙 _ ∧ ξ.IsMap u ξ₂ := by
  have h₀ (v : tangentSpace k H E.algebra⟦X⟧) :
      loopForm r ξ (tangentAdjoint (g * h) (integral v)) = 0 :=
    loopForm_of_mem_range r ξ hgh v
  obtain ⟨F'⟩ := Glueing.nonempty (r.offPoint.move (loopSection k H E.algebra (g * h)))
  obtain ⟨ξ', h'⟩ := exists_isMoved r ξ (g * h) F' h₀
  obtain ⟨ξ₂, h₂⟩ := exists_isMoved (discFrame F) ξ₁ h F₂ fun v => by
    refine (h₁ _).trans (Eq.trans ?_ (h₀ v))
    rw [tangentAdjoint_mul]
    rfl
  obtain ⟨u, hu, hu'⟩ := h'.exists_isMap_of_arc hH hgh
  obtain ⟨v, hv, hv'⟩ := h₁.exists_isMap_of_mul hH h₂ h'
  exact ⟨ξ₂, u ≫ v, h₂, (congrArg₂ (· ≫ ·) hu hv).trans (Category.comp_id _), hu'.comp hv'⟩

end Determined

end SatakeTheory.MainEquivalence

end
