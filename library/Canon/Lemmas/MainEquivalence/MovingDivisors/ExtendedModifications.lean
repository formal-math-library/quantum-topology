import Canon.Lemmas.MainEquivalence.MovingDivisors.OffPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.PartModifications

/-!
# Modifications of pairs over an extension of the base

Two bundles over an `R`-algebra that agree on the base change to `R` of a part of a curve over `S`
agree on the part.  Both pairs are the same modification of the first bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_offPoint`: the map of the modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

/-- Composites do not change along equalities. -/
theorem comp_comp_of_heq {C : Type*} [Category* C] {A B D E A' B' D' E' : C} {e : A ⟶ B}
    {f : B ⟶ D} {g : D ⟶ E} {h : A ⟶ E} {e' : A' ⟶ B'} {f' : B' ⟶ D'} {g' : D' ⟶ E'}
    {h' : A' ⟶ E'} (w : e' ≫ f' ≫ g' = h') (hA : A = A') (hB : B = B') (hD : D = D')
    (hE : E = E') (he : HEq e e') (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') :
    (e ≫ f) ≫ g = h := by
  subst hA hB hD hE
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  exact (Category.assoc _ _ _).trans w

/-- Factorisations through a monomorphism. -/
theorem comp_eq_of_mono {C : Type*} [Category* C] {A B D E : C} {f : A ⟶ B} {g : B ⟶ D} {r : D ⟶ E}
    [Mono r] {s : B ⟶ E} (hs : g ≫ r = s) {t : A ⟶ D} {z : A ⟶ E} (h : f ≫ s = z)
    (h' : t ≫ r = z) : f ≫ g = t :=
  (cancel_mono r).1 ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hs).trans (h.trans h'.symm)))

/-- Two squares with a common side. -/
theorem comp_comp_eq_comp_comp {C : Type*} [Category* C] {A B D E F H : C} {a : A ⟶ B} {b : B ⟶ D}
    {c : A ⟶ E} {d : E ⟶ D} {e : D ⟶ F} {f : E ⟶ H} {g : H ⟶ F} (h : a ≫ b = c ≫ d)
    (h' : d ≫ e = f ≫ g) : a ≫ b ≫ e = c ≫ f ≫ g := by
  rw [reassoc_of% h, h']

/-- Two squares and a triangle. -/
theorem comp_comp_eq_of_triangle {C : Type*} [Category* C] {A B B' D D' E : C} {t' : A ⟶ B'}
    {m' : B' ⟶ D'} {r' : D' ⟶ E} {e : B' ⟶ B} {e' : D' ⟶ D} {m : B ⟶ D} {r : D ⟶ E} {t : A ⟶ B}
    {z : A ⟶ E} (h₁ : e' ≫ r = r') (h₂ : m' ≫ e' = e ≫ m) (h₃ : t' ≫ e = t)
    (h₄ : z = t ≫ m ≫ r) : t' ≫ m' ≫ r' = z := by
  subst h₁ h₃ h₄
  rw [reassoc_of% h₂, Category.assoc]

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}

omit [GrpObj G] in
include hq in
/-- Base changes of a part of the curve are parts of the curve. -/
theorem mono_lift_of_isPullback [Mono (lift v p)] : Mono (lift (q ≫ v) p') := by
  refine ⟨fun {W} a b h => hq.hom_ext ((cancel_mono (lift v p)).1 ?_) ?_⟩
  · have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _ ≫ (algSpec (.of k)).map f.op) h
    ext1
    · simpa using h₁
    · simpa [hq.w] using h₂
  · simpa using congrArg (· ≫ snd _ _) h

section Partial

variable {A B : PartialBundle p' G} {C D : PartialBundle p G}

/-- A bundle on a family goes to one on its base change. -/
def toExtended (e : A.extend hq ⟶ C) : C.torsor.tot ⟶ A.torsor.tot :=
  e.torsor.hom ≫ A.torsor.pullbackFst (familyPullbackLift hq A.base)

theorem toExtended_eq (e : A.extend hq ⟶ C) : toExtended hq e =
    e.torsor.hom ≫ A.torsor.pullbackFst (familyPullbackLift hq A.base) :=
  eq_of_heq (heq_comp rfl rfl rfl .rfl .rfl)

/-- Its naturality. -/
theorem comp_toExtended {m : A ⟶ B} {m' : C ⟶ D} {e : A.extend hq ⟶ C} {e' : B.extend hq ⟶ D}
    (h : PartialBundle.extendMap hq m ≫ e' = e ≫ m') :
    m'.torsor.hom ≫ toExtended hq e = toExtended hq e' ≫ m.torsor.hom := by
  have h₁ := (PartialBundle.comp_torsor_hom _ _).symm.trans
    ((congrArg (fun z => z.torsor.hom) h).trans (PartialBundle.comp_torsor_hom _ _))
  exact (comp_eq_comp_of_squares (toExtended_eq hq e) (toExtended_eq hq e')
    (comp_eq_comp_of_heq h₁ rfl rfl rfl rfl .rfl .rfl .rfl .rfl)
    (comp_eq_comp_of_heq (PartialBundle.extendTorsor_hom_fst hq m).symm
      rfl rfl rfl rfl .rfl .rfl .rfl .rfl)).symm

end Partial

section Restriction

variable {P : BunPoint X G} {a : R ⟶ P.algebra} {a' : S ⟶ P.algebra} (ha : f ≫ a = a')

/-- The restrictions of a bundle map to the bundle. -/
theorem toExtended_restriction : toExtended hq (PartialBundle.extendRestriction hq v P ha) ≫
    (ofRestriction (p := p') (v := q ≫ v) P a).hom = (ofRestriction (p := p) (v := v) P a').hom :=
  comp_comp_of_heq (toBaseExtension_hom_fst hq v P.torsor ha) rfl rfl rfl rfl .rfl .rfl .rfl .rfl

end Restriction

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y V W : Over B} (P : SchemeTorsor G Y)

/-- Maps of restrictions of a torsor. -/
theorem toCommon_ofPullback {j : W ⟶ Y} {c : V ⟶ Y} {i : W ⟶ V} (w : i ≫ c = j)
    (w' : i ≫ c = j ≫ 𝟙 Y) : toCommon (MapOver.ofPullback P c) w =
      (MapOver.idMap P rfl).restrict i w' :=
  MapOver.hom_ext_of_comp (MapOver.ofPullback P c) ((toCommon_hom _ w).trans
    ((Category.comp_id _).symm.trans (MapOver.restrict_hom_fst (MapOver.idMap P rfl) i w').symm))

end Torsors

section OffPoints

variable [IsSeparated X.hom] {ι : Type u} [Fintype ι] {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)}
  (d : graphsComplement x ⟶ U) (hd : d ≫ lift v p = graphsComplementι x) {P Q : BunPoint X G}
  {a : S ⟶ P.algebra} {b : S ⟶ Q.algebra}
  (m : PartialBundle.restriction (p := p) v Q b ⟶ PartialBundle.restriction v P a)

/-- The map of a pair off the points. -/
theorem offMapOfPart_hom : (offMapOfPart d hd m).hom =
    (toCommon (ofRestriction P a) (offToPart_toCurve d hd a)).hom ≫ m.torsor.hom ≫
      (ofRestriction Q b).hom :=
  comp_comp_of_heq rfl rfl rfl rfl rfl (heq_of_eq (congrArg MapOver.hom (toCommon_ofPullback
    P.torsor (offToPart_toCurve d hd a) ((offToPart_toCurve d hd a).trans
      (Category.comp_id _).symm)).symm)) .rfl .rfl
        (heq_comp rfl rfl rfl .rfl (heq_comp rfl rfl rfl .rfl .rfl))

end OffPoints

section Points

variable [IsSeparated X.hom] {ι : Type u} [Fintype ι] {x : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement x ⟶ U') (hd : d ≫ lift (q ≫ v) p' = graphsComplementι x)
  {P Q : BunPoint X G} {a : R ⟶ P.algebra} {b : R ⟶ Q.algebra} {a' : S ⟶ P.algebra}
  {b' : S ⟶ Q.algebra} (ha : f ≫ a = a') (hb : f ≫ b = b')
  (m : PartialBundle.restriction (p := p') (q ≫ v) Q b ⟶ PartialBundle.restriction (q ≫ v) P a)
  (m' : PartialBundle.restriction (p := p) v Q b' ⟶ PartialBundle.restriction v P a')
  (hm : PartialBundle.extendMap hq m ≫ PartialBundle.extendRestriction hq v P ha =
    PartialBundle.extendRestriction hq v Q hb ≫ m')
  {o : graphsComplement (fun i => testHom a ≫ x i) ⟶ familyPullback p a'}
  (ho : o ≫ familyPullbackToCurve v a' = graphsComplementι _)

include hq in
/-- The restrictions of a bundle off the points agree. -/
theorem toCommon_comp_toExtended [Mono (lift v p)] :
    (toCommon (ofRestriction P a') ho).hom ≫
        toExtended hq (PartialBundle.extendRestriction hq v P ha) =
      (toCommon (ofRestriction P a) (offToPart_toCurve d hd a)).hom := by
  have := mono_lift_of_isPullback hq (v := v)
  have h := mono_familyPullbackToCurve (p := p') (v := q ≫ v) a
  have h' : Mono (ofRestriction (p := p') (v := q ≫ v) P a).hom :=
    (ofRestriction (p := p') (v := q ≫ v) P a).isPullback.mono_fst_of_mono
  exact comp_eq_of_mono (f := (toCommon (ofRestriction P a') ho).hom)
    (g := toExtended hq (PartialBundle.extendRestriction hq v P ha))
    (r := (ofRestriction (p := p') (v := q ≫ v) P a).hom)
    (s := (ofRestriction (p := p) (v := v) P a').hom)
    (t := (toCommon (ofRestriction P a) (offToPart_toCurve d hd a)).hom)
    (toExtended_restriction hq ha (v := v)) (toCommon_hom (ofRestriction P a') ho)
    (toCommon_hom (ofRestriction P a) (offToPart_toCurve d hd a))

variable {m m'}

omit [IsSeparated X.hom] in
include hm in
/-- The maps of algebras agree. -/
theorem map_eq_of_extendMap : m'.map = m.map :=
  ((Category.id_comp _).symm.trans (congrArg (fun z => z.map) hm).symm).trans (Category.comp_id _)

include hm in
/-- The maps of both pairs off the points agree. -/
theorem offMap_comp [Mono (lift v p)] :
    (toCommon (ofRestriction P a') ho).hom ≫ m'.torsor.hom ≫ (ofRestriction Q b').hom =
      (offMapOfPart d hd m).hom :=
  comp_comp_eq_of_triangle (t' := (toCommon (ofRestriction P a') ho).hom) (m' := m'.torsor.hom)
    (r' := (ofRestriction (p := p) (v := v) Q b').hom)
    (e := toExtended hq (PartialBundle.extendRestriction hq v P ha))
    (e' := toExtended hq (PartialBundle.extendRestriction hq v Q hb)) (m := m.torsor.hom)
    (r := (ofRestriction (p := p') (v := q ≫ v) Q b).hom)
    (t := (toCommon (ofRestriction P a) (offToPart_toCurve d hd a)).hom)
    (toExtended_restriction hq hb)
    (comp_eq_comp_of_heq (comp_toExtended hq hm) rfl rfl rfl rfl .rfl .rfl .rfl .rfl)
    (toCommon_comp_toExtended hq d hd ha ho) (eq_of_heq ((heq_of_eq (offMapOfPart_hom d hd m)).trans
      (heq_comp rfl rfl rfl .rfl (heq_comp rfl rfl rfl .rfl .rfl))))

end Points

section Hecke

variable [IsSeparated X.hom] {ι : Type u} [Fintype ι] {A : CommAlgCat.{u} k}
  {y : ι → (testScheme A ⟶ X)} {P : SchemeTorsor G (X ⊗ testScheme A)}
  {Y : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y} {α α' : X ⊗ testScheme A ⟶ Y}

/-- **Modifications with the same maps to a bundle.** -/
theorem exists_heckeHom_of_eq (h : α' = α)
    {β : P.pullback (graphsComplementι y) ≅ (Q.pullback α).pullback (graphsComplementι y)}
    {β' : P.pullback (graphsComplementι y) ≅ (Q.pullback α').pullback (graphsComplementι y)}
    (hβ : β.hom.hom ≫ (Q.pullback α).pullbackFst (graphsComplementι y) ≫ Q.pullbackFst α =
      β'.hom.hom ≫ (Q.pullback α').pullbackFst (graphsComplementι y) ≫ Q.pullbackFst α') :
    ∃ g : (⟨A, y, P, Q.pullback α, β⟩ : HeckePoint X G ι) ⟶ ⟨A, y, P, Q.pullback α', β'⟩,
      HeckePoint.Hom.map g = 𝟙 A ∧ (HeckePoint.Hom.source g).hom = 𝟙 _ ∧
        (HeckePoint.Hom.target g).hom ≫ Q.pullbackFst α = Q.pullbackFst α' := by
  subst h
  obtain rfl : β = β' := by
    refine Iso.ext (SchemeTorsor.Hom.ext (((Q.pullback _).isPullback_pullbackFst _).hom_ext
      ((Q.isPullback_pullbackFst _).hom_ext ?_ ?_) ?_))
    · simpa using hβ
    · simp [SchemeTorsor.pullbackFst_proj]
    · simp
  exact ⟨𝟙 _, rfl, rfl, Category.id_comp _⟩

end Hecke

section Compare

variable [IsSeparated X.hom] {ι : Type u} [Fintype ι] {x : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement x ⟶ U') (hd : d ≫ lift (q ≫ v) p' = graphsComplementι x)
  {P Q : BunPoint X G} {a : R ⟶ P.algebra} {b : R ⟶ Q.algebra} {a' : S ⟶ P.algebra}
  {b' : S ⟶ Q.algebra} (ha : f ≫ a = a') (hb : f ≫ b = b')
  {m : PartialBundle.restriction (p := p') (q ≫ v) Q b ⟶ PartialBundle.restriction (q ≫ v) P a}
  {m' : PartialBundle.restriction (p := p) v Q b' ⟶ PartialBundle.restriction v P a'}
  (hm : PartialBundle.extendMap hq m ≫ PartialBundle.extendRestriction hq v P ha =
    PartialBundle.extendRestriction hq v Q hb ≫ m')
  {o : graphsComplement (fun i => testHom a ≫ x i) ⟶ familyPullback p a'}
  (ho : o ≫ familyPullbackToCurve v a' = graphsComplementι _)

include hm in
/-- **The modification of a pair over a base change** is that of the pair. -/
theorem exists_hom_offPoint [Mono (lift v p)] :
    ∃ g : heckePointOfPart d hd m ⟶ offPoint m' _ o ho, HeckePoint.Hom.map g = 𝟙 _ ∧
      (HeckePoint.Hom.source g).hom = 𝟙 _ ∧ (HeckePoint.Hom.target g).hom ≫
        Q.torsor.pullbackFst (X ◁ testHom m.map) = Q.torsor.pullbackFst (X ◁ testHom m'.map) := by
  have h₁ := comp_comp_eq_comp_comp (commonIso_hom (ofRestriction P a') (toSecond m') ho ho)
    (toSecond_fst m')
  have h₂ := (heckePointOfPart_modification d hd m).trans (offMap_comp hq d hd ha hb hm ho).symm
  refine exists_heckeHom_of_eq (congrArg (fun z => X ◁ testHom z) (map_eq_of_extendMap hq ha hb hm))
    (eq_of_heq (HEq.trans ?_ ((heq_of_eq h₂).trans (HEq.trans ?_ ((heq_of_eq h₁.symm).trans ?_)))))
  all_goals exact heq_comp rfl rfl rfl .rfl (heq_comp rfl rfl rfl .rfl .rfl)

end Compare

end SatakeTheory.MainEquivalence

end
