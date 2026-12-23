import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints
import Canon.MainEquivalence.RelativeModification

/-!
# The classes of one modification relative to another

A modification of a bundle has the class of a loop at a framed point exactly when the modified
bundle has a frame there that comes from that of the bundle by the loop.  So a modification with the
loop `h`, as a modification of one with the loop `g`, has the loop `g⁻¹ h`.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.hasClass_loopTorsorClass_iff_isMoved`
* `SatakeTheory.MainEquivalence.FramedPoint.IsMoved.hasClass_relative_iff`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)
open scoped MonObj

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {y : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {M M' : Modification A y P}
  {Z : Over (Spec (CommRingCat.of k))}

omit [IsSeparated X.hom] in
/-- Sections off the points are determined by their images in the modified bundle. -/
theorem off_hom_ext {u v : Z ⟶ (P.pullback (offToBase y M.map)).tot}
    (h : u ≫ M.off.hom = v ≫ M.off.hom) : u = v := by
  refine M.off.isPullback.hom_ext h (graphsComplement.hom_ext ?_)
  rw [Category.assoc, Category.assoc, ← M.off.isPullback.w, reassoc_of% h]

variable {S : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {b : MapOver (graphsComplementι (paramTuple y M.map)) (P.pullback (offToBase y M.map)) S}
  {o : MapOver (graphsComplementι (paramTuple (paramTuple y M.map) (AlgHom.id k A)))
    (M.source.pullback (offToBase (paramTuple y M.map) (AlgHom.id k A))) S}

variable (b) in
/-- The map of a relative modification. -/
theorem exists_relative_eq (h : (AlgHom.id k A).comp M.map = M.map) :
    ∃ o, M.relative ⟨M.map, S, b⟩ h = ⟨AlgHom.id k A, S, o⟩ ∧
      ∃ m, m ≫ M.off.hom = M.source.pullbackFst _ ∧ o.hom = m ≫ b.hom := by
  have e {B : Scheme.{u}} {G Y Y' Y'' : Over B} [GrpObj G] {R : SchemeTorsor G Y''}
      {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y}
      (e : MapOver g R Q) (e' : MapOver f Q P) (w : g ≫ f = f') :
      (e.compOver e' w).hom = e.hom ≫ e'.hom := rfl
  unfold relative
  refine ⟨_, rfl, ?_⟩
  rw [e, e, offMap_id, Category.id_comp]
  exact ⟨_, MapOver.lift_hom_fst .., rfl⟩

section Map

variable {m : (M.source.pullback (offToBase (paramTuple y M.map) (AlgHom.id k A))).tot ⟶
    (P.pullback (offToBase y M.map)).tot} (hm : m ≫ M.off.hom = M.source.pullbackFst _)
  (ho : o.hom = m ≫ b.hom)

include hm ho

omit [IsSeparated X.hom] in
/-- Images under a relative modification. -/
theorem comp_relative_off
    {t : Z ⟶ (M.source.pullback (offToBase (paramTuple y M.map) (AlgHom.id k A))).tot}
    {t₀ : Z ⟶ (P.pullback (offToBase y M.map)).tot} {c : Z ⟶ G}
    (ht : t ≫ M.source.pullbackFst _ = lift (t₀ ≫ M.off.hom) c ≫ M.source.act) :
    t ≫ o.hom = lift (t₀ ≫ b.hom) c ≫ S.act := by
  have e : t ≫ m = lift t₀ c ≫ (P.pullback (offToBase y M.map)).act := by
    refine off_hom_ext ?_
    rw [Category.assoc, hm, ht]
    exact SatakeTheory.Tori.lift_act_mapOver M.off _ _
  rw [ho, ← Category.assoc, e]
  exact (SatakeTheory.Tori.lift_act_mapOver b t₀ c).symm

/-- Frames that come from one of the first of two modifications are those that come from one of the
given bundle. -/
theorem exists_relative_iff {t₀ : Z ⟶ (P.pullback (offToBase y M.map)).tot}
    {u : Z ⟶ M.source.tot} {s : Z ⟶ S.tot} {c c' : Z ⟶ G}
    (hu : u = lift (t₀ ≫ M.off.hom) c ≫ M.source.act) (hs : s ≫ S.proj = u ≫ M.source.proj) :
    (∃ t, t ≫ M.source.pullbackFst (offToBase (paramTuple y M.map) (AlgHom.id k A)) = u ∧
        s = lift (t ≫ o.hom) (c⁻¹ * c') ≫ S.act) ↔
      ∃ t, t ≫ P.pullbackFst (offToBase y M.map) = t₀ ≫ P.pullbackFst _ ∧
        s = lift (t ≫ b.hom) c' ≫ S.act := by
  have hmul : lift (lift (t₀ ≫ b.hom) c ≫ S.act) (c⁻¹ * c') ≫ S.act =
      lift (t₀ ≫ b.hom) c' ≫ S.act := by
    rw [← S.action.act_mul, mul_inv_cancel_left]
  constructor
  · rintro ⟨t, ht, hst⟩
    rw [comp_relative_off hm ho (ht.trans hu), hmul] at hst
    exact ⟨t₀, rfl, hst⟩
  · rintro ⟨t, ht, hst⟩
    have h₁ : s ≫ S.proj = t ≫ (P.pullback (offToBase y M.map)).proj ≫ graphsComplementι _ := by
      rw [hst, Category.assoc, S.act_proj, lift_fst_assoc, Category.assoc, b.isPullback.w]
    have h₂ : u ≫ M.source.proj =
        t₀ ≫ (P.pullback (offToBase y M.map)).proj ≫ graphsComplementι _ := by
      rw [hu, Category.assoc, M.source.act_proj, lift_fst_assoc, Category.assoc, M.off.isPullback.w]
    obtain rfl : t = t₀ := (P.isPullback_pullbackFst _).hom_ext ht (graphsComplement.hom_ext
      ((Category.assoc _ _ _).trans (h₁.symm.trans (hs.trans
        (h₂.trans (Category.assoc _ _ _).symm)))))
    have hid (i : I) : paramTuple y M.map i =
        algHomEquivSpec (AlgHom.id k A) ≫ paramTuple (paramTuple y M.map) (AlgHom.id k A) i := by
      rw [algHomEquivSpec_id, Category.id_comp]
      exact paramTuple_comp (AlgHom.id_comp _) i
    have hb : offToBase (paramTuple y M.map) (AlgHom.id k A) = graphsComplementι _ :=
      (congrArg (graphsComplementι _ ≫ ·) whiskerLeft_algHomEquivSpec_id).trans
        (Category.comp_id _)
    have hr : graphsComplementMap (algHomEquivSpec (AlgHom.id k A)) _ _ hid ≫
        graphsComplementι _ = graphsComplementι _ := by
      rw [graphsComplementMap_ι, whiskerLeft_algHomEquivSpec_id, Category.comp_id]
    obtain ⟨t', ht', -⟩ := (M.source.isPullback_pullbackFst (offToBase (paramTuple y M.map)
      (AlgHom.id k A))).exists_lift u ((t ≫ (P.pullback (offToBase y M.map)).proj) ≫
        graphsComplementMap (algHomEquivSpec (AlgHom.id k A)) _ _ hid)
          (h₂.trans ((Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) hb).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hr))).symm))
    rw [← hmul, ← comp_relative_off hm ho (ht'.trans hu)] at hst
    exact ⟨t', ht', hst⟩

end Map

end LanglandsStatement.Modification

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Loops

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {D : PuncturedDiscData X} (hD : IsDiscIn V D) {Y : Over (Spec (CommRingCat.of k))}
  {Q : SchemeTorsor (hopfGroup k H) Y}
  (x : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ Q.tot)

/-- Loops are multiplied as points of the group. -/
theorem discLoop_mul (g h : LoopGroup k H D.algebra) :
    discLoop hV hs hD (g * h) = discLoop hV hs hD g * discLoop hV hs hD h :=
  (congrArg (inv (seriesOff hV hs hD) ≫ ·) (loopSection_mul k H D.algebra g h)).trans
    (MonObj.comp_mul _ _ _)

/-- Sections of a torsor on a punctured disc are moved by one loop after another. -/
theorem lift_discLoop_mul (g h : LoopGroup k H D.algebra) :
    lift (lift x (discLoop hV hs hD g) ≫ Q.act) (discLoop hV hs hD h) ≫ Q.act =
      lift x (discLoop hV hs hD (g * h)) ≫ Q.act :=
  (Q.action.act_mul x _ _).symm.trans
    (congrArg (lift x · ≫ Q.act) (discLoop_mul hV hs hD g h).symm)

/-- The trivial loop does not move sections. -/
theorem lift_discLoop_one :
    lift x (discLoop hV hs hD (1 : LoopGroup k H D.algebra)) ≫ Q.act = x := by
  have e : discLoop hV hs hD (1 : LoopGroup k H D.algebra) = 1 :=
    mul_left_cancel ((discLoop_mul hV hs hD 1 1).symm.trans
      ((congrArg (discLoop hV hs hD) (mul_one 1)).trans (mul_one _).symm))
  exact (congrArg (lift x · ≫ Q.act) e).trans (Q.action.act_one_point x)

end Loops

namespace FramedPoint

variable [Algebra.FinitePresentation k H] {P : BunPoint X (hopfGroup k H)} {F : FramedPoint P}
  {I : Type u} [Fintype I] {y : I → (testScheme P.algebra ⟶ X)} {A : CommAlgCat.{u} k}
  {M M' : Modification A y P.torsor} {g g' : LoopGroup k H A}

/-- **A modification has the class of a loop** if its source has a frame moved by the loop. -/
theorem hasClass_loopTorsorClass_iff_isMoved :
    F.HasClass M (loopTorsorClass k H A g) ↔ ∃ τ, F.IsMoved M g τ := by
  have hD : IsDiscIn F.chart (pointDisc (movedPoint F.point M.map)) := F.isDiscIn M.map
  let p := functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map)))
  constructor
  · rintro ⟨t, a, m, ht, hm, hc⟩
    have e := (bijective_seriesClass F.isAffineOpen F.isCoordinate hD).1
      (hc.trans (seriesClass_discLoop F.isAffineOpen F.isCoordinate hD g).symm)
    obtain ⟨s, hs, h⟩ := TrivialisedTorsor.exists_section_of_toClass_eq e
    have hp : (s ≫ m.hom) ≫ M.source.proj = pointDiscι (movedPoint F.point M.map) := by
      rw [Category.assoc, m.isPullback.w, reassoc_of% hs]
    refine ⟨⟨s ≫ m.hom, hp.symm ▸ isDiscToCurve_pointDiscι _⟩, t, ht, ?_⟩
    have h₁ : t ≫ M.off.hom = lift ((p ≫ s) ≫ m.hom)
        (discLoop F.isAffineOpen F.isCoordinate hD g⁻¹) ≫ M.source.act :=
      hm.symm.trans ((congrArg (· ≫ m.hom) h.symm).trans
        (SatakeTheory.Tori.lift_act_mapOver m (p ≫ s) _).symm)
    refine Eq.symm ((congrArg (lift · _ ≫ M.source.act) h₁).trans ?_)
    refine (lift_discLoop_mul F.isAffineOpen F.isCoordinate hD _ g⁻¹ g).trans ?_
    rw [inv_mul_cancel]
    exact (lift_discLoop_one F.isAffineOpen F.isCoordinate hD _).trans (Category.assoc _ _ _)
  · rintro ⟨τ, t, ht, h⟩
    have h₁ : t ≫ M.off.hom = lift (p ≫ τ.hom)
        (discLoop F.isAffineOpen F.isCoordinate hD g⁻¹) ≫ M.source.act := by
      refine Eq.symm ((congrArg (lift · _ ≫ M.source.act) h).trans ?_)
      refine (lift_discLoop_mul F.isAffineOpen F.isCoordinate hD _ g g⁻¹).trans ?_
      rw [mul_inv_cancel]
      exact lift_discLoop_one F.isAffineOpen F.isCoordinate hD _
    have hτ : τ.hom ≫ M.source.proj = pointDiscι (movedPoint F.point M.map) :=
      discToCurve_eq τ.isDiscToCurve (isDiscToCurve_pointDiscι _)
    have ht' : (t ≫ M.off.hom) ≫ M.source.proj = p ≫ pointDiscι (movedPoint F.point M.map) := by
      rw [h₁, Category.assoc, M.source.act_proj, lift_fst_assoc, Category.assoc, hτ]
    refine (F.hasClass_iff_of_eq ht ht').2 ?_
    obtain ⟨s, hs, hs'⟩ := (M.source.isPullback_pullbackFst
      (pointDiscι (movedPoint F.point M.map))).exists_lift τ.hom (𝟙 _)
        (hτ.trans (Category.id_comp _).symm)
    refine Eq.trans ?_ (seriesClass_discLoop F.isAffineOpen F.isCoordinate hD g)
    refine congrArg _ (PointFibre.toClass_eq_ofSection (.ofPart M.source _ _ _ ht') s hs' _ ?_)
    refine (M.source.isPullback_pullbackFst _).hom_ext ?_ ?_
    · refine (SatakeTheory.Tori.lift_act_mapOver (MapOver.ofPullback M.source _) _ _).symm.trans ?_
      refine Eq.trans ?_ (h₁.symm.trans (IsPullback.lift_fst _ _ _ _).symm)
      exact congrArg (lift · _ ≫ M.source.act)
        ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) hs))
    · refine Eq.trans ?_ (IsPullback.lift_snd _ _ _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (SchemeTorsor.act_proj _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hs').trans (Category.comp_id p))

omit [Algebra.FinitePresentation k H] in
/-- Moved frames on the disc at an equal point. -/
theorem exists_isMoved_iff {z : testScheme A ⟶ X} (hz : z = movedPoint F.point M.map)
    (hD : IsDiscIn F.chart (pointDisc z)) : (∃ τ, F.IsMoved M g τ) ↔
      ∃ (τ : PointSection (⟨A, M.source⟩ : BunPoint X (hopfGroup k H)) z)
        (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc z))) ⟶
          (P.torsor.pullback (offToBase y M.map)).tot),
        t ≫ P.torsor.pullbackFst (offToBase y M.map) = functionsTestHom X (puncture (pointDisc z)) ≫
          functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom M.map) hz) ≫ F.frame.hom ∧
        functionsTestHom X (puncture (pointDisc z)) ≫ τ.hom =
          lift (t ≫ M.off.hom) (discLoop F.isAffineOpen F.isCoordinate hD g) ≫ M.source.act := by
  subst hz
  exact Iff.rfl

omit [IsAlgClosed k] in
/-- The identity of a disc. -/
theorem functionsTestHom_discMap_id {z : testScheme A ⟶ X} {f : A ⟶ A} (hf : f = 𝟙 A)
    (hz : z = testHom f ≫ z) : functionsTestHom X (PointSection.discMap f hz) = 𝟙 _ := by
  rw [ChainPoint.functionsTestHom_congr (g := 𝟙 _) hf, functionsTestHom,
    CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

/-- **The class of one modification relative to another**: if the loops are `g` and `g'`, it is that
of `g⁻¹ g'`. -/
theorem IsMoved.hasClass_relative_iff {τ} (hτ : F.IsMoved M g τ)
    (h : (AlgHom.id k A).comp M'.map = M.map) :
    (F.atSource M τ).HasClass (M.relative M' h) (loopTorsorClass k H A (g⁻¹ * g')) ↔
      F.HasClass M' (loopTorsorClass k H A g') := by
  obtain ⟨φ, S, b⟩ := M'
  obtain rfl : φ = M.map := (AlgHom.id_comp φ).symm.trans h
  obtain ⟨o, ho, m, hm, hb⟩ := Modification.exists_relative_eq b h
  have hD : IsDiscIn F.chart (pointDisc (movedPoint F.point M.map)) := F.isDiscIn M.map
  have hz : movedPoint F.point M.map = movedPoint (F.atSource M τ).point (AlgHom.id k A) :=
    ((congrArg (· ≫ movedPoint F.point M.map) (PuncturedDiscData.testHom_id A)).trans
      (Category.id_comp _)).symm
  rw [ho, hasClass_loopTorsorClass_iff_isMoved, hasClass_loopTorsorClass_iff_isMoved,
    exists_isMoved_iff (F := F.atSource M τ) (M := ⟨AlgHom.id k A, S, o⟩) hz hD]
  obtain ⟨t₀, ht₀, h₀⟩ := hτ
  refine exists_congr fun τ' => ?_
  have hτ' : τ'.hom ≫ S.proj = τ.hom ≫ M.source.proj :=
    discToCurve_eq τ'.isDiscToCurve τ.isDiscToCurve
  let p := functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map)))
  have key := Modification.exists_relative_iff hm hb (s := p ≫ τ'.hom)
    (c' := discLoop F.isAffineOpen F.isCoordinate hD g') h₀
      ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hτ').trans (Category.assoc _ _ _).symm))
  have hc : (discLoop F.isAffineOpen F.isCoordinate hD g)⁻¹ *
      discLoop F.isAffineOpen F.isCoordinate hD g' =
        discLoop F.isAffineOpen F.isCoordinate hD (g⁻¹ * g') := by
    rw [inv_mul_eq_iff_eq_mul, ← discLoop_mul]
    exact congrArg _ (mul_inv_cancel_left g g').symm
  rw [hc, ht₀] at key
  have e : p ≫ functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom (AlgHom.id k A)) hz) ≫
      τ.hom = p ≫ τ.hom :=
    congrArg (p ≫ ·) ((congrArg (· ≫ τ.hom) (functionsTestHom_discMap_id rfl hz)).trans
      (Category.id_comp _))
  refine Iff.trans ?_ key
  exact ⟨fun ⟨t, ht, hs⟩ => ⟨t, ht.trans e, hs⟩, fun ⟨t, ht, hs⟩ => ⟨t, ht.trans e.symm, hs⟩⟩

end FramedPoint

end SatakeTheory.MainEquivalence

end
