import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.SatakeTheory.HeckeKernel.CommonRestriction

/-!
# Bundles that agree on a part of a curve as modifications of each other

Two bundles over an algebra with an isomorphism of their restrictions to a part of the curve are
modifications of each other at any points off the part.  Maps of such pairs are maps of these
modifications.  The points only matter through their values: a map of modifications with a common
restriction is one for every other choice of points that the map of algebras respects.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_relabelled`: maps of modifications at other points.
* `SatakeTheory.MainEquivalence.offPoint`, `SatakeTheory.MainEquivalence.offPointMap`: the modifications
  of pairs and their maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u}
  [Fintype ι]

section Relabel

variable {ι₂ : Type u} [Fintype ι₂] {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
  {x₂ : ι₂ → (testScheme R ⟶ X)} {x' : ι → (testScheme R' ⟶ X)} {x₂' : ι₂ → (testScheme R' ⟶ X)}
  {D D' : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor G D}
  {T' : SchemeTorsor G D'} {P Q : SchemeTorsor G (X ⊗ testScheme R)}
  {P' Q' : SchemeTorsor G (X ⊗ testScheme R')} {b c : D ⟶ X ⊗ testScheme R}
  {b' c' : D' ⟶ X ⊗ testScheme R'}
  [IsSeparated X.hom] {s : MapOver b T P} {t : MapOver c T Q} {v : graphsComplement x ⟶ D}
  {hs : v ≫ b = graphsComplementι x} {ht : v ≫ c = graphsComplementι x}
  {s' : MapOver b' T' P'} {t' : MapOver c' T' Q'} {v' : graphsComplement x' ⟶ D'}
  {hs' : v' ≫ b' = graphsComplementι x'} {ht' : v' ≫ c' = graphsComplementι x'}

/-- **Morphisms of points of common restrictions do not depend on the points of the curve.** -/
theorem exists_relabelled [Mono b] [IsIso v']
    (m : commonPoint s t v hs ht ⟶ commonPoint s' t' v' hs' ht')
    {v₂ : graphsComplement x₂ ⟶ D} {hs₂ : v₂ ≫ b = graphsComplementι x₂}
    {ht₂ : v₂ ≫ c = graphsComplementι x₂} {v₂' : graphsComplement x₂' ⟶ D'}
    {hs₂' : v₂' ≫ b' = graphsComplementι x₂'} {ht₂' : v₂' ≫ c' = graphsComplementι x₂'} :
    ∃ (φ : R ⟶ R') (p : MapOver (X ◁ testHom φ) P' P) (q : MapOver (X ◁ testHom φ) Q' Q),
      (heckeSource X G ι).map m = (⟨φ, p⟩ : BunPoint.Hom (⟨R, P⟩ : BunPoint X G) ⟨R', P'⟩) ∧
      (heckeModified X G ι).map m = (⟨φ, q⟩ : BunPoint.Hom (⟨R, Q⟩ : BunPoint X G) ⟨R', Q'⟩) ∧
      ((∀ i, x₂' i = testHom φ ≫ x₂ i) →
        ∃ m₂ : commonPoint s t v₂ hs₂ ht₂ ⟶ commonPoint s' t' v₂' hs₂' ht₂',
          (heckeSource X G ι₂).map m₂ = (⟨φ, p⟩ : BunPoint.Hom (⟨R, P⟩ : BunPoint X G) ⟨R', P'⟩) ∧
          (heckeModified X G ι₂).map m₂ =
            (⟨φ, q⟩ : BunPoint.Hom (⟨R, Q⟩ : BunPoint X G) ⟨R', Q'⟩)) := by
  obtain ⟨φ, p, q, hx, hc, hφ, hm⟩ := exists_of_pointHom m
  let ν : D' ⟶ D := inv v' ≫ graphsComplementMap (testHom φ) x x' hx ≫ v
  have hν : ν ≫ b = b' ≫ X ◁ testHom φ := by
    rw [← cancel_epi v', Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, hs,
      graphsComplementMap_ι, reassoc_of% hs']
  let n := s.lift (s'.compOver p rfl) ν hν
  have hp : s'.hom ≫ p.hom = n.hom ≫ s.hom :=
    (MapOver.lift_hom_fst s (s'.compOver p rfl) ν hν).symm
  have e := hm rfl (hx := hx) (n := n) (hν := hν) (hp := hp) (hq := hc n hν hp) rfl rfl
  refine ⟨φ, p, q, ?_, ?_, fun h => ⟨commonPointMap φ h n p q hν hp (hc n hν hp), ?_, ?_⟩⟩
  · exact (congrArg (fun m => (heckeSource X G ι).map m) e).symm
  · exact (congrArg (fun m => (heckeModified X G ι).map m) e).symm
  · rfl
  · rfl

end Relabel

section Pairs

variable {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}

omit [Fintype ι] in
/-- The inverse images of a part of a curve are parts of the curve. -/
theorem mono_familyPullbackToCurve [Mono (lift v p)] {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    Mono (familyPullbackToCurve (p := p) v f) := by
  refine ⟨fun {W} a b h => ?_⟩
  have h₁ : a ≫ Limits.pullback.fst p _ ≫ v = b ≫ Limits.pullback.fst p _ ≫ v := by
    simpa [familyPullbackToCurve] using congrArg (· ≫ fst _ _) h
  have h₂ : a ≫ Limits.pullback.snd p _ = b ≫ Limits.pullback.snd p _ := by
    simpa [familyPullbackToCurve] using congrArg (· ≫ snd _ _) h
  refine familyPullback_hom_ext ((cancel_mono (lift v p)).1 ?_) h₂
  ext1
  · simpa using h₁
  · simp only [Category.assoc, lift_snd, Limits.pullback.condition, reassoc_of% h₂]

omit [GrpObj G] [Fintype ι] in
/-- Commutative squares of algebras give commutative squares of products with the curve. -/
theorem whiskerLeft_testHom_comm {A B C D : CommAlgCat.{u} k} {x : A ⟶ B} {y : B ⟶ D} {z : A ⟶ C}
    {w : C ⟶ D} (h : x ≫ y = z ≫ w) :
    X ◁ testHom y ≫ X ◁ testHom x = X ◁ testHom w ≫ X ◁ testHom z := by
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, h]

variable {P Q P' Q' P'' Q'' : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
  (m : PartialBundle.restriction (p := p) v Q g ⟶ PartialBundle.restriction v P f)

variable (P f) in
/-- The restriction of a bundle maps to the bundle. -/
def ofRestriction : MapOver (familyPullbackToCurve v f)
    (PartialBundle.restriction (p := p) v P f).torsor P.torsor :=
  .ofPullback _ _

/-- The restriction of the first of two bundles that agree on a part maps to the second one. -/
def toSecond : MapOver (familyPullbackToCurve v f) (PartialBundle.restriction (p := p) v P f).torsor
    (Q.torsor.pullback (X ◁ testHom m.map)) :=
  (MapOver.ofPullback Q.torsor (X ◁ testHom m.map)).lift
    (m.torsor.compOver (ofRestriction Q g) (familyPullbackMap_toCurve v m.map m.base_map)) _ rfl

@[reassoc]
theorem toSecond_fst : (toSecond m).hom ≫ Q.torsor.pullbackFst (X ◁ testHom m.map) =
    m.torsor.hom ≫ (ofRestriction Q g).hom :=
  MapOver.lift_hom_fst _ _ _ _

variable {f' : S ⟶ P'.algebra} {g' : S ⟶ Q'.algebra}
  (m' : PartialBundle.restriction (p := p) v Q' g' ⟶ PartialBundle.restriction v P' f')
  (a : P ⟶ P') (ha : f ≫ a.map = f') (b : Q ⟶ Q') (hb : g ≫ b.map = g')
  (h : PartialBundle.restrictionMap (p := p) v b hb ≫ m' = m ≫ PartialBundle.restrictionMap v a ha)

/-- The maps of restrictions commute with those to the bundles. -/
@[reassoc]
theorem restrictionMap_ofRestriction :
    (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ (ofRestriction P f).hom =
      (ofRestriction P' f').hom ≫ a.torsor.hom :=
  PartialBundle.restrictionMap_hom_fst v a ha

include h in
theorem second_condition : X ◁ testHom m'.map ≫ X ◁ testHom b.map =
    X ◁ testHom a.map ≫ X ◁ testHom m.map :=
  whiskerLeft_testHom_comm (congrArg (fun z => z.map) h)

/-- The map of the second bundles. -/
def secondMap : MapOver (X ◁ testHom a.map) (Q'.torsor.pullback (X ◁ testHom m'.map))
    (Q.torsor.pullback (X ◁ testHom m.map)) :=
  (MapOver.ofPullback Q.torsor (X ◁ testHom m.map)).lift
    ((MapOver.ofPullback Q'.torsor (X ◁ testHom m'.map)).compOver b.torsor rfl) _
      (second_condition m m' a ha b hb h).symm

@[reassoc]
theorem secondMap_fst : (secondMap m m' a ha b hb h).hom ≫
      Q.torsor.pullbackFst (X ◁ testHom m.map) =
    Q'.torsor.pullbackFst (X ◁ testHom m'.map) ≫ b.torsor.hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- The restrictions of the first bundles map to the second ones compatibly. -/
theorem toSecond_naturality : (toSecond m').hom ≫ (secondMap m m' a ha b hb h).hom =
    (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ (toSecond m).hom := by
  have h₁ : m'.torsor.hom ≫ (PartialBundle.restrictionMap (p := p) v b hb).torsor.hom =
      (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ m.torsor.hom := by
    rw [← PartialBundle.comp_torsor_hom, ← PartialBundle.comp_torsor_hom, h]
  have h₂ : m'.torsor.hom ≫ (ofRestriction Q' g').hom ≫ b.torsor.hom =
      (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ m.torsor.hom ≫
        (ofRestriction Q g).hom := by
    rw [← restrictionMap_ofRestriction b hb, reassoc_of% h₁]
  have h₃ := (Category.assoc _ _ _).trans
    (congrArg ((toSecond m').hom ≫ ·) (secondMap_fst m m' a ha b hb h))
  have h₄ := (congrArg ((PartialBundle.restrictionMap (p := p) v a ha).torsor.hom ≫ ·)
    (toSecond_fst m).symm).trans (Category.assoc _ _ _).symm
  refine (Q.torsor.isPullback_pullbackFst (X ◁ testHom m.map)).hom_ext
    (h₃.trans ((toSecond_fst_assoc m' _).trans (h₂.trans h₄))) ?_
  exact ((toSecond m').compOver (secondMap m m' a ha b hb h) rfl).isPullback.w.trans
    ((congrArg (_ ≫ ·) (familyPullbackMap_toCurve v a.map ha).symm).trans
      ((PartialBundle.restrictionMap (p := p) v a ha).torsor.compOver (toSecond m)
        rfl).isPullback.w.symm)

variable {x : ι → (testScheme P.algebra ⟶ X)} {x' : ι → (testScheme P'.algebra ⟶ X)}

/-- **Two bundles that agree on a part are modifications of each other** at points off it. -/
abbrev offPoint (x : ι → (testScheme P.algebra ⟶ X)) (o : graphsComplement x ⟶ familyPullback p f)
    (ho : o ≫ familyPullbackToCurve v f = graphsComplementι x) : HeckePoint X G ι :=
  commonPoint (ofRestriction P f) (toSecond m) o ho ho

variable [IsSeparated X.hom] [Mono (lift v p)] {o : graphsComplement x ⟶ familyPullback p f}
  {ho : o ≫ familyPullbackToCurve v f = graphsComplementι x}
  {o' : graphsComplement x' ⟶ familyPullback p f'}
  {ho' : o' ≫ familyPullbackToCurve v f' = graphsComplementι x'}

/-- Maps of pairs are maps of modifications. -/
def offPointMap (hx : ∀ i, x' i = testHom a.map ≫ x i) :
    offPoint m x o ho ⟶ offPoint m' x' o' ho' :=
  have := mono_familyPullbackToCurve (p := p) (v := v) f
  commonPointMap a.map hx (PartialBundle.restrictionMap (p := p) v a ha).torsor a.torsor
    (secondMap m m' a ha b hb h) (familyPullbackMap_toCurve v a.map ha)
    (restrictionMap_ofRestriction a ha).symm (toSecond_naturality m m' a ha b hb h)

end Pairs

end SatakeTheory.MainEquivalence

end
