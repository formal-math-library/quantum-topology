import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The torsors of an inverse image of a bundle with connection

Let `t : Q ⟶ P` be a map of torsors with connection over a map `i : U ⟶ X` of curves.  At a
classical point of `U` the torsor of `Q` receives one map from that of `P` at the image of the
point that is transported along `t`; it is an isomorphism, natural in the bundles and the point,
and composes when the maps of torsors compose.

## Main definitions

* `LanglandsSpectral.inverseTorsorApp`: the isomorphism.

## Main results

* `LanglandsSpectral.inverseTorsorApp_natural`, `LanglandsSpectral.inverseTorsorApp_comp`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped TensorProduct
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstMap)

namespace SatakeTheory.RankOne.LanglandsSpectral

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Lifts of equal points are equal. -/
theorem parameterLift_congr [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {y₁ y₂ : ReductionPoint X} (e : y₁ = y₂) {R : CommAlgCat.{u} k} :
    HEq (parameterLift y₁ R) (parameterLift y₂ R) := by
  subst e
  rfl

end

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X U : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [IsSeparated U.hom] [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 U.hom]
  (i : U ⟶ X) {R : CommAlgCat.{u} k}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R)}
  (C : P.ConnectionAlongFst) (D : Q.ConnectionAlongFst)

/-- A torsor with connection as a point of the stack. -/
abbrev bundleOf {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom]
    [SmoothOfRelativeDimension 1 Y.hom] {R : CommAlgCat.{u} k}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (Y ⊗ parameters R)}
    (C : P.ConnectionAlongFst) :
    LocalSystemPoint Y ((Spec (.of H)).asOver (Spec (.of k))) :=
  ⟨⟨R, P⟩, C⟩

/-- A map of torsors over `i` commuting with the connections. -/
abbrev IsInverseImage (t : MapOver (i ▷ parameters R) Q P) : Prop :=
  t.Commutes (firstMap i ▷ parameters R)
    (by rw [← comp_whiskerRight, ← comp_whiskerRight,
      Scheme.diagonalNeighbourhood.firstMap_firstSnd])
    (by rw [← comp_whiskerRight, ← comp_whiskerRight,
      Scheme.diagonalNeighbourhood.firstMap_firstFst])
    D.iso C.iso

variable {i C D} {t : MapOver (i ▷ parameters R) Q P} (ht : IsInverseImage i C D t)
  (x : ReductionPoint U)

omit [CharZero k] in
/-- The lift of a point, pushed along the map, is close to the lift of its image. -/
theorem isParameterClose_pushedLift :
    IsParameterClose (pointValues x R)
      ((parameterLift x R ≫ i ▷ parameters R) ≫
        X ◁ (algSpec (CommRingCat.of k)).map (𝟙 R).op)
      (algHomEquivSpec (AlgHom.id k (pointValues x R)) ≫
        parameterLift ((ReductionPoint.map i).obj x) R) := by
  refine (congrArg₂ (IsParameterClose (pointValues x R)) ((congrArg (_ ≫ ·)
    ((congrArg (X ◁ ·) ((algSpec (CommRingCat.of k)).map_id _)).trans
      (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.comp_id _))
    ((congrArg (· ≫ parameterLift ((ReductionPoint.map i).obj x) R) algHomEquivSpec_id).trans
      (Category.id_comp _))).mpr ?_
  have hx : IsClose (pointLift x ≫ i) (pointLift ((ReductionPoint.map i).obj x)) := by
    unfold IsClose
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ i) (reductionInclusion_pointLift x)).trans
      (reductionInclusion_pointLift ((ReductionPoint.map i).obj x)).symm
  refine ⟨?_, ?_⟩
  · simp only [parameterLift, lift_whiskerRight, Category.assoc]
    exact (congrArg₂ IsClose (lift_fst _ _) (lift_fst _ _)).mpr (hx.comp _)
  · simp only [parameterLift, lift_whiskerRight, Category.assoc]
    exact (lift_snd _ _).trans (lift_snd _ _).symm

omit [Algebra.FiniteType k H] in
include ht in
/-- The transports commute with the map. -/
theorem connectionTransport_map_inverse {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) (b)
    (h : IsParameterClose T (p ≫ Q.proj) b) (h') :
    (connectionTransport (bundleOf C)).map (p ≫ t.hom) (b ≫ i ▷ parameters R) h' =
      (connectionTransport (bundleOf D)).map p b h ≫ t.hom :=
  have := isAffineHom_group (k := k) (H := H)
  Transport.map_baseMap t (extendsConnection_connectionTransport (bundleOf C))
    (extendsConnection_connectionTransport (bundleOf D)) ht p b h h'

omit [Algebra.FiniteType k H] in
/-- The transports of a bundle commute with maps of bundles. -/
theorem connectionTransport_map_hom {A A' : LocalSystemPoint X ((Spec (.of H)).asOver
      (Spec (.of k)))} (m : A ⟶ A') {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A'.toBunPoint.torsor.tot) (b)
    (h : IsParameterClose T (p ≫ A'.toBunPoint.torsor.proj) b) (h') :
    (connectionTransport A).map (p ≫ m.toBunHom.torsor.hom)
        (b ≫ X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op) h' =
      (connectionTransport A').map p b h ≫ m.toBunHom.torsor.hom :=
  have := isAffineHom_group (k := k) (H := H)
  Transport.map_mapOver_parameter (m := m.toBunHom.torsor)
    (extendsConnection_connectionTransport A) (extendsConnection_connectionTransport A') m.comm
    p b h h'

variable (C D t) in
omit [Algebra.FiniteType k H] in
/-- There is a transported map. -/
theorem exists_inverseHom :
    ∃ φ, IsTransported (connectionTransport (bundleOf C))
      (𝟙 (bundleOf C) : bundleOf C ⟶ bundleOf C).toBunHom.torsor
      (pointRestriction (bundleOf C) ((ReductionPoint.map i).obj x))
      ((pointRestriction (bundleOf D) x).alongMap t)
      (ψ := AlgHom.id k (pointValues x R)) φ :=
  exists_isTransported
    (fun p a b h h' => have := isAffineHom_group (k := k) (H := H)
      Transport.map_act_parameter (extendsConnection_connectionTransport (bundleOf C)) p a b h h')
    _ _ (isParameterClose_pushedLift x)

variable (C D t) in
/-- The transported map. -/
def inverseHom :
    HopfAlgebra.AffineTorsor.Hom (AlgHom.id k (pointValues x R))
      (pointRestriction (bundleOf C) ((ReductionPoint.map i).obj x)).torsor
      (pointRestriction (bundleOf D) x).torsor :=
  (exists_inverseHom C D t x).choose

variable (C D t) in
omit [Algebra.FiniteType k H] in
/-- It is transported. -/
theorem isTransported_inverseHom :
    IsTransported (connectionTransport (bundleOf C))
      (𝟙 (bundleOf C) : bundleOf C ⟶ bundleOf C).toBunHom.torsor
      (pointRestriction (bundleOf C) ((ReductionPoint.map i).obj x))
      ((pointRestriction (bundleOf D) x).alongMap t)
      (ψ := AlgHom.id k (pointValues x R))
      ⟨(inverseHom C D t x).toAlgHom, (inverseHom C D t x).isEquivariant,
        (inverseHom C D t x).map_algebraMap⟩ :=
  (exists_inverseHom C D t x).choose_spec

variable [IsAlgClosed k]

variable (C D t) in
/-- **The torsor of an inverse image at a point.** -/
def inverseTorsorApp :
    (connectionTorsors k H X).obj (bundleOf C, (ReductionPoint.map i).obj x) ≅
      (connectionTorsors k H U).obj (bundleOf D, x) where
  hom := ⟨CommAlgCat.ofHom (AlgHom.id k _), inverseHom C D t x⟩
  inv := ⟨CommAlgCat.ofHom (AlgHom.id k _), (inverseHom C D t x).inv fun _ => rfl⟩
  hom_inv_id := LocallyTrivialTorsor.Hom.ext rfl
    (AlgHom.ext fun a => (inverseHom C D t x).inv_apply_apply (fun _ => rfl) a)
  inv_hom_id := LocallyTrivialTorsor.Hom.ext rfl
    (AlgHom.ext fun a => (inverseHom C D t x).apply_inv_apply (fun _ => rfl) a)

variable {x} {R' : CommAlgCat.{u} k}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R')}
  {C' : P'.ConnectionAlongFst} {D' : Q'.ConnectionAlongFst}
  {t' : MapOver (i ▷ parameters R') Q' P'}

omit [CharZero k] [Algebra.FiniteType k H] [IsAlgClosed k] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- Lifts over a map of parameters and points, pushed to the curve, are close. -/
theorem isParameterClose_pushedLift_map (g : R ⟶ R') {y : ReductionPoint U} (f : x ⟶ y) :
    IsParameterClose (pointValues y R')
      ((parameterLift y R' ≫ i ▷ parameters R') ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op)
      (algHomEquivSpec (Algebra.TensorProduct.map g.hom f.1.hom.hom) ≫
        parameterLift x R ≫ i ▷ parameters R) := by
  refine (congrArg₂ (IsParameterClose (pointValues y R')) ?_ (Category.assoc _ _ _).symm).mpr
    ((isParameterClose_parameterLift R g f).comp_whiskerRight i)
  exact (Category.assoc _ _ _).trans ((congrArg (parameterLift y R' ≫ ·)
    (whisker_exchange i _).symm).trans (Category.assoc _ _ _).symm)

omit [CharZero k] [Algebra.FiniteType k H] [IsAlgClosed k] in
/-- The lift of the image is close to the pushed lift. -/
theorem isParameterClose_pushedLift_image (g : R ⟶ R') {y : ReductionPoint U} (f : x ⟶ y) :
    IsParameterClose (pointValues y R')
      ((parameterLift y R' ≫ i ▷ parameters R') ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op)
      (algHomEquivSpec (Algebra.TensorProduct.map g.hom f.1.hom.hom) ≫
        parameterLift ((ReductionPoint.map i).obj x) R) := by
  refine (isParameterClose_pushedLift_map g f).trans ?_
  have h := (isParameterClose_pushedLift (i := i) (R := R) x).comp
    (Algebra.TensorProduct.map g.hom f.1.hom.hom)
  refine (congrArg₂ (IsParameterClose (pointValues y R')) ?_ ?_).mp h
  · exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg (X ◁ ·)
      ((algSpec (CommRingCat.of k)).map_id _)).trans (MonoidalCategory.whiskerLeft_id _ _))).trans
        (Category.comp_id _))
  · exact congrArg (_ ≫ ·) ((congrArg (· ≫ parameterLift ((ReductionPoint.map i).obj x) R)
      algHomEquivSpec_id).trans (Category.id_comp _))

/-- Maps to a torsor with the same algebra map and the same point agree. -/
theorem torsorHom_eq_of_transported {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {z : ReductionPoint X} {B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    {v : ReductionPoint U}
    (Φ₁ Φ₂ : (connectionTorsors k H X).obj (A, z) ⟶ (connectionTorsors k H U).obj (B, v))
    (hb : Φ₁.base = Φ₂.base)
    (hp : algHomEquivSpec Φ₁.map.toAlgHom ≫ (pointRestriction A z).point =
      algHomEquivSpec Φ₂.map.toAlgHom ≫ (pointRestriction A z).point) :
    Φ₁ = Φ₂ := by
  obtain ⟨b₁, f₁⟩ := Φ₁
  obtain ⟨b₂, f₂⟩ := Φ₂
  obtain rfl : b₁ = b₂ := hb
  exact LocallyTrivialTorsor.Hom.ext rfl (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
    ((pointRestriction A z).hom_ext (pointRestriction B v) hp))

include ht in
/-- **The isomorphisms are natural.** -/
theorem inverseTorsorApp_natural (g : R ⟶ R') (m : bundleOf C ⟶ bundleOf C')
    (n : bundleOf D ⟶ bundleOf D')
    (hm : m.toBunHom.map = g) (hn : n.toBunHom.map = g)
    (hhom : n.toBunHom.torsor.hom ≫ t.hom = t'.hom ≫ m.toBunHom.torsor.hom)
    {y : ReductionPoint U} (f : x ⟶ y) :
    (connectionTorsors k H X).map ((m, (ReductionPoint.map i).map f) :
        (bundleOf C, (ReductionPoint.map i).obj x) ⟶ (bundleOf C', (ReductionPoint.map i).obj y)) ≫
        (inverseTorsorApp C' D' t' y).hom =
      (inverseTorsorApp C D t x).hom ≫ (connectionTorsors k H U).map
        ((n, f) : (bundleOf D, x) ⟶ (bundleOf D', y)) := by
  obtain ⟨⟨gm, mt⟩, mc⟩ := m
  obtain ⟨⟨gn, nt⟩, nc⟩ := n
  obtain rfl : gm = g := hm
  obtain rfl : gn = gm := hn
  let ψ := Algebra.TensorProduct.map gn.hom f.1.hom.hom
  let m : bundleOf C ⟶ bundleOf C' := ⟨⟨gn, mt⟩, mc⟩
  let n : bundleOf D ⟶ bundleOf D' := ⟨⟨gn, nt⟩, nc⟩
  have hcX := isParameterClose_parameterLift R gn ((ReductionPoint.map i).map f)
  have hcU := isParameterClose_parameterLift R gn f
  have h₁ := (isTransported_connectionTorsors_map ((m, (ReductionPoint.map i).map f) :
      (bundleOf C, (ReductionPoint.map i).obj x) ⟶
        (bundleOf C', (ReductionPoint.map i).obj y))).comp
    (fun p c h h' => connectionTransport_map_hom m p c h h') (Category.id_comp _).symm (ψ'' := ψ)
    (fun _ => rfl) hcX (isParameterClose_pushedLift y) (isTransported_inverseHom C' D' t' y)
  have hU := (isTransported_connectionTorsors_map
    ((n, f) : (bundleOf D, x) ⟶ (bundleOf D', y))).alongMap (n₁ := m.toBunHom.torsor) (t := t)
      (t' := t') (fun p c h h' => connectionTransport_map_inverse ht p c h h') hhom hcU
  have h₂ := (isTransported_inverseHom C D t x).comp
    (fun p c h h' => connectionTransport_map_hom (𝟙 (bundleOf C)) p c h h')
    (Category.comp_id _).symm (ψ'' := ψ) (fun _ => rfl) (isParameterClose_pushedLift x)
    (isParameterClose_pushedLift_map gn f) hU
  have hd := isParameterClose_point (m := m.toBunHom.torsor)
    (isParameterClose_pushedLift_image gn f) ((pointRestriction (bundleOf D') y).alongMap t')
  exact torsorHom_eq_of_transported _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((h₁ hd).trans (h₂ hd).symm)

variable {W : Over (Spec (CommRingCat.of k))} [IsSeparated W.hom]
  [SmoothOfRelativeDimension 1 W.hom] {j : W ⟶ U}
  {O : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (W ⊗ parameters R)}
  {E : O.ConnectionAlongFst} {s : MapOver (j ▷ parameters R) O Q} {l : W ⟶ X}
  {q : MapOver (l ▷ parameters R) O P} (hq : IsInverseImage l C E q)

omit [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U.hom] in
/-- Maps to a torsor from those at equal points with the same point agree. -/
theorem torsorHom_heq_of_transported {y₁ y₂ : ReductionPoint X} (e : y₁ = y₂)
    {B : LocalSystemPoint W ((Spec (.of H)).asOver (Spec (.of k)))} {v : ReductionPoint W}
    (Φ₁ : (connectionTorsors k H X).obj (bundleOf C, y₁) ⟶ (connectionTorsors k H W).obj (B, v))
    (Φ₂ : (connectionTorsors k H X).obj (bundleOf C, y₂) ⟶ (connectionTorsors k H W).obj (B, v))
    (hb : HEq Φ₁.base Φ₂.base)
    (hp : algHomEquivSpec Φ₁.map.toAlgHom ≫ (pointRestriction (bundleOf C) y₁).point =
      algHomEquivSpec Φ₂.map.toAlgHom ≫ (pointRestriction (bundleOf C) y₂).point) :
    HEq Φ₁ Φ₂ := by
  subst e
  exact heq_of_eq (torsorHom_eq_of_transported Φ₁ Φ₂ (eq_of_heq hb) hp)

include ht hq in
/-- **The isomorphisms compose.** -/
theorem inverseTorsorApp_comp (hl : j ≫ i = l) (hhom : q.hom = s.hom ≫ t.hom)
    (v : ReductionPoint W) :
    HEq ((inverseTorsorApp C D t ((ReductionPoint.map j).obj v)).hom ≫
        (inverseTorsorApp D E s v).hom)
      (inverseTorsorApp C E q v).hom := by
  subst hl
  have e : (ReductionPoint.map i).obj ((ReductionPoint.map j).obj v) =
      (ReductionPoint.map (j ≫ i)).obj v :=
    (Functor.congr_obj (ReductionPoint.map_comp j i) v).symm
  let A := bundleOf C
  have hcj : IsParameterClose (pointValues v R)
      ((parameterLift v R ≫ j ▷ parameters R) ≫ U ◁ (algSpec (CommRingCat.of k)).map (𝟙 R).op)
      (algHomEquivSpec (AlgHom.id k (pointValues v R)) ≫
        parameterLift ((ReductionPoint.map j).obj v) R) :=
    isParameterClose_pushedLift v
  have hlong := (isTransported_inverseHom D E s v).alongMap
    (n₁ := (𝟙 A : A ⟶ A).toBunHom.torsor) (t := t) (t' := t)
    (fun p c h h' => connectionTransport_map_inverse ht p c h h')
    ((Category.id_comp _).trans (Category.comp_id _).symm) hcj
  have hc' : IsParameterClose (pointValues v R)
      (((parameterLift v R ≫ j ▷ parameters R) ≫ i ▷ parameters R) ≫
        X ◁ (algSpec (CommRingCat.of k)).map (𝟙 R).op)
      (algHomEquivSpec (AlgHom.id k (pointValues v R)) ≫
        parameterLift ((ReductionPoint.map j).obj v) R ≫ i ▷ parameters R) := by
    refine (congrArg₂ (IsParameterClose (pointValues v R)) ?_ (Category.assoc _ _ _).symm).mpr
      (hcj.comp_whiskerRight i)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whisker_exchange i _).symm).trans
      (Category.assoc _ _ _).symm)
  have h₀ := (isTransported_inverseHom C D t ((ReductionPoint.map j).obj v)).comp
    (fun p c h h' => connectionTransport_map_hom (𝟙 A) p c h h')
    (m'' := (𝟙 A : A ⟶ A).toBunHom.torsor) (Category.comp_id _).symm
    (ψ'' := AlgHom.id k (pointValues v R)) (fun _ => rfl)
    (isParameterClose_pushedLift ((ReductionPoint.map j).obj v)) hc' hlong
  have hpoint : (((pointRestriction (bundleOf E) v).alongMap s).alongMap t).point =
      ((pointRestriction (bundleOf E) v).alongMap q).point := by
    refine (AffineRestriction.alongMap_point t _).trans ((congrArg (· ≫ t.hom)
      (AffineRestriction.alongMap_point s _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hhom.symm).trans
      (AffineRestriction.alongMap_point q _).symm)
  have hc'' : IsParameterClose (pointValues v R)
      (((parameterLift v R ≫ j ▷ parameters R) ≫ i ▷ parameters R) ≫
        X ◁ (algSpec (CommRingCat.of k)).map (𝟙 R).op)
      (algHomEquivSpec (AlgHom.id k (pointValues v R)) ≫
        parameterLift ((ReductionPoint.map i).obj ((ReductionPoint.map j).obj v)) R) := by
    refine hc'.trans ?_
    refine (congrArg₂ (IsParameterClose (pointValues v R)) ?_ ?_).mp
      ((isParameterClose_pushedLift (i := i) (R := R) ((ReductionPoint.map j).obj v)).comp
        (AlgHom.id k (pointValues v R)))
    · exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg (X ◁ ·)
        ((algSpec (CommRingCat.of k)).map_id _)).trans
          (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.comp_id _))
    · exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _))
  have hd := isParameterClose_point (m := (𝟙 A : A ⟶ A).toBunHom.torsor) hc''
    (((pointRestriction (bundleOf E) v).alongMap s).alongMap t)
  have hd' := isParameterClose_point (m := (𝟙 A : A ⟶ A).toBunHom.torsor)
    (isParameterClose_pushedLift (i := j ≫ i) (R := R) v)
    ((pointRestriction (bundleOf E) v).alongMap q)
  refine torsorHom_heq_of_transported e _ _
    ((heq_of_eq (Category.id_comp (𝟙 (pointValues
      ((ReductionPoint.map i).obj ((ReductionPoint.map j).obj v)) R)))).trans
      (congr_arg_heq (fun y : ReductionPoint X => 𝟙 (pointValues y R)) e)) ?_
  refine ((h₀ hd).trans ?_).trans (isTransported_inverseHom C E q v hd').symm
  exact Transport.map_congr _ (congrArg (fun z => z ≫ (𝟙 A : A ⟶ A).toBunHom.torsor.hom) hpoint)
    (congrArg (fun z => algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues v R)
      (pointRestriction (bundleOf E) v).torsor.A) ≫ algHomEquivSpec (AlgHom.id k _) ≫ z)
        (eq_of_heq (parameterLift_congr e)))

end SatakeTheory.RankOne.LanglandsSpectral

end
