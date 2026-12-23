import Canon.RepresentationTheory.GeometricLanglands.Satake.Category

universe u

open CategoryTheory Opposite Limits

noncomputable section

namespace NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Category

section ActionPrestack

variable {M M' : Type*} [Group M] [Group M'] {X : Type u} {X' : Type u} [MulAction M X]
  [MulAction M' X']

/-- The identity of the action groupoid is labelled by `1`. -/
theorem eqToHom_val {p q : ActionCategory M X} (h : p = q) : (eqToHom h).val = 1 := by
  subst h; rfl

/-- Two functors between action groupoids agree if they agree on points and on labels. -/
theorem actionFunctor_ext {F G : ActionCategory M X ⥤ ActionCategory M' X'}
    (hobj : ∀ x, (F.obj x).back = (G.obj x).back)
    (hmap : ∀ x y (f : x ⟶ y), (F.map f).val = (G.map f).val) : F = G := by
  have ho : ∀ x, F.obj x = G.obj x := fun x => by
    rw [← ActionCategory.back_coe (F.obj x), ← ActionCategory.back_coe (G.obj x), hobj]
  refine CategoryTheory.Functor.ext ho fun x y f => Subtype.ext ?_
  rw [ActionCategory.comp_val, ActionCategory.comp_val, eqToHom_val, eqToHom_val, hmap]
  simp

/-- The functor of action groupoids along `φ : M →* M'` and a `φ`-equivariant `ψ : X → X'`. -/
@[simps]
def actionMap (φ : M →* M') (ψ : X → X') (h : ∀ (m : M) x, ψ (m • x) = φ m • ψ x) :
    ActionCategory M X ⥤ ActionCategory M' X' where
  obj x := ActionCategory.objEquiv M' X' (ψ x.back)
  map {x y} f := ⟨φ f.val, by
    show φ f.val • ψ x.back = ψ y.back
    rw [← h]; exact congrArg ψ f.2⟩
  map_id x := Subtype.ext (map_one φ)
  map_comp f g := Subtype.ext (map_mul φ g.val f.val)

end ActionPrestack

section Prestack

variable {D : Type*} [Category D] (M : D ⥤ GrpCat.{0}) (X : D ⥤ Type)
  [∀ d, MulAction (M.obj d) (X.obj d)] (M' : D ⥤ GrpCat.{0}) (X' : D ⥤ Type)
  [∀ d, MulAction (M'.obj d) (X'.obj d)]

/-- The action of `M` on `X` commutes with the restriction maps. -/
def IsEquivariant : Prop :=
  ∀ ⦃d d' : D⦄ (f : d ⟶ d') (m : M.obj d) (x : X.obj d), X.map f (m • x) = M.map f m • X.map f x

variable {M X M' X'}

/-- The prestack of action groupoids `d ↦ [X(d) / M(d)]`. -/
def actionPrestack (hX : IsEquivariant M X) : D ⥤ Cat.{0, 0} where
  obj d := Cat.of (ActionCategory (M.obj d) (X.obj d))
  map f := (actionMap (M.map f).hom (X.map f) (hX f)).toCatHom
  map_id d := Cat.Hom.ext (actionFunctor_ext (fun x => by simp [ActionCategory.objEquiv]; rfl)
    fun x y f => by simp; rfl)
  map_comp f g := Cat.Hom.ext (actionFunctor_ext (fun x => by
    show X.map (f ≫ g) x.back = X.map g (X.map f x.back)
    rw [Functor.map_comp_apply]) fun x y h => by
    show (M.map (f ≫ g)).hom h.val = (M.map g).hom ((M.map f).hom h.val)
    rw [Functor.map_comp]; rfl)

/-- The map of action prestacks along `α : M ⟶ M'` and an `α`-equivariant `β : X ⟶ X'`. -/
def actionPrestackHom (hX : IsEquivariant M X) (hX' : IsEquivariant M' X') (α : M ⟶ M')
    (β : X ⟶ X') (h : ∀ d (m : M.obj d) (x : X.obj d), β.app d (m • x) = α.app d m • β.app d x) :
    actionPrestack hX ⟶ actionPrestack hX' where
  app d := Cat.Hom.ofFunctor (actionMap (α.app d).hom (β.app d) (h d))
  naturality d d' f := Cat.Hom.ext (actionFunctor_ext
    (fun x => NatTrans.naturality_apply β f x.back)
    fun _ _ g => congrArg (fun φ : M.obj d ⟶ M'.obj d' => φ.hom g.val) (α.naturality f))

end Prestack

section Rings

open PeriodSheaf Polynomial

/-- `B⁺ = R[X]^∧_{(X)}`, the completion of `D_S = 𝔸¹_R` along the divisor `X = 0`. -/
abbrev BPlus (R : CommRingCat.{0}) : Type := BDivPlus (Ideal.span {(X : R[X])})

/-- `B = B⁺[1/X]`. -/
abbrev BLoc (R : CommRingCat.{0}) : Type := BDiv (X : R[X])

variable {R R' R'' : CommRingCat.{0}}

/-- `R[X] → R'[X]` along `f : R → R'`. -/
def polyMap (f : R ⟶ R') : R[X] →ₐ[ℤ] R'[X] := (mapRingHom f.hom).toIntAlgHom

theorem polyMap_apply (f : R ⟶ R') (p : R[X]) : polyMap f p = p.map f.hom := rfl

theorem polyMap_cont (f : R ⟶ R') : ∀ n, ∃ m, Ideal.span {(X : R[X])} ^ m ≤
    (Ideal.span {(X : R'[X])} ^ n).comap (polyMap f) := fun n => ⟨n, by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_le,
    Set.singleton_subset_iff]
  rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, polyMap_apply, Polynomial.map_X]
  exact Ideal.mem_span_singleton_self _⟩

/-- `B⁺(R) → B⁺(R')` along `f : R → R'`. -/
def bPlusMap (f : R ⟶ R') : BPlus R →ₐ[ℤ] BPlus R' :=
  AdicCompletion.mapAlgHom (polyMap f) (polyMap_cont f)

theorem bPlusMap_algebraMap (f : R ⟶ R') (p : R[X]) :
    bPlusMap f (algebraMap R[X] (BPlus R) p) = algebraMap R'[X] (BPlus R') (polyMap f p) :=
  AdicCompletion.mapAlgHom_of _ _ p

theorem bPlusMap_id (z : BPlus R) : bPlusMap (𝟙 R) z = z :=
  (AdicCompletion.mapAlgHom_congr (f' := AlgHom.id ℤ R[X]) (fun p => by
    simp [polyMap_apply]) _ (fun n => ⟨n, fun _ h => h⟩) z).trans
    (AdicCompletion.mapAlgHom_id _ z)

theorem bPlusMap_comp (f : R ⟶ R') (g : R' ⟶ R'') (z : BPlus R) :
    bPlusMap (f ≫ g) z = bPlusMap g (bPlusMap f z) :=
  (AdicCompletion.mapAlgHom_congr (f' := (polyMap g).comp (polyMap f)) (fun p => by
    simp [polyMap_apply, Polynomial.map_map]) _ _ z).trans
    (AdicCompletion.mapAlgHom_comp _ _ (polyMap_cont f) (polyMap_cont g) z).symm

theorem bPlusMap_powers (f : R ⟶ R') :
    Submonoid.powers (algebraMap R[X] (BPlus R) X) ≤
      (Submonoid.powers (algebraMap R'[X] (BPlus R') X)).comap (bPlusMap f) := by
  rw [Submonoid.powers_le]
  rw [Submonoid.mem_comap, bPlusMap_algebraMap, polyMap_apply, Polynomial.map_X]
  exact Submonoid.mem_powers _

/-- `B(R) → B(R')` along `f : R → R'`. -/
def bMap (f : R ⟶ R') : BLoc R →ₐ[ℤ] BLoc R' :=
  Localization.mapAlgHom (bPlusMap f) (bPlusMap_powers f)

theorem bMap_algebraMap (f : R ⟶ R') (z : BPlus R) :
    bMap f (algebraMap (BPlus R) (BLoc R) z) = algebraMap (BPlus R') (BLoc R') (bPlusMap f z) :=
  IsLocalization.map_eq (S := BLoc R) (bPlusMap_powers f) z

theorem bMap_id (z : BLoc R) : bMap (𝟙 R) z = z :=
  Localization.mapAlgHom_eq_self _ _ bPlusMap_id z

theorem bMap_comp (f : R ⟶ R') (g : R' ⟶ R'') (z : BLoc R) :
    bMap (f ≫ g) z = bMap g (bMap f z) :=
  (Localization.mapAlgHom_comp (bPlusMap f) (bPlusMap g) (bPlusMap (f ≫ g)) _ _ _
    (fun a => (bPlusMap_comp f g a).symm) z).symm

/-- `R ↦ B⁺(R)`. -/
def bPlusFunctor : CommRingCat.{0} ⥤ CommAlgCat.{0} ℤ where
  obj R := CommAlgCat.of ℤ (BPlus R)
  map f := CommAlgCat.ofHom (bPlusMap f)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext bPlusMap_id)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext (bPlusMap_comp f g))

/-- `R ↦ B(R)`. -/
def bFunctor : CommRingCat.{0} ⥤ CommAlgCat.{0} ℤ where
  obj R := CommAlgCat.of ℤ (BLoc R)
  map f := CommAlgCat.ofHom (bMap f)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext bMap_id)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext (bMap_comp f g))

/-- `B⁺ → B`. -/
def iotaNat : bPlusFunctor ⟶ bFunctor where
  app R := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℤ (BPlus R) (BLoc R))
  naturality _ _ f := CommAlgCat.hom_ext (AlgHom.ext fun z => (bMap_algebraMap f z).symm)

end Rings

section Hecke

open PeriodSheaf Polynomial

/-- The test category `C = CommRingᵒᵖ` (affine schemes); a prestack is a functor `Cᵒᵖ ⥤ Cat`. -/
abbrev Site : Type 1 := CommRingCat.{0}ᵒᵖ

/-- `Cᵒᵖ ⥤ CommRing`. -/
abbrev uu : Siteᵒᵖ ⥤ CommRingCat.{0} := unopUnop CommRingCat.{0}

variable (G : CommAlgCat.{0} ℤ ⥤ GrpCat.{0})

/-- The positive loop group `L⁺G : R ↦ G(B⁺(R))`. -/
abbrev LPlus : Siteᵒᵖ ⥤ GrpCat.{0} := uu ⋙ bPlusFunctor ⋙ G

/-- The loop group `LG : R ↦ G(B(R))`. -/
abbrev LG : Siteᵒᵖ ⥤ GrpCat.{0} := uu ⋙ bFunctor ⋙ G

/-- `L⁺G → LG`. -/
def iotaG : LPlus G ⟶ LG G := Functor.whiskerLeft uu (Functor.whiskerRight iotaNat G)

theorem iotaG_nat {d d' : Siteᵒᵖ} (f : d ⟶ d') (h : (LPlus G).obj d) :
    (LG G).map f ((iotaG G).app d h) = (iotaG G).app d' ((LPlus G).map f h) :=
  (congrArg (fun φ : (LPlus G).obj d ⟶ (LG G).obj d' => φ.hom h) ((iotaG G).naturality f)).symm

/-- `L⁺G × L⁺G`. -/
def heckeGroup : Siteᵒᵖ ⥤ GrpCat.{0} where
  obj d := GrpCat.of ((LPlus G).obj d × (LPlus G).obj d)
  map f := GrpCat.ofHom (((LPlus G).map f).hom.prodMap ((LPlus G).map f).hom)
  map_id d := GrpCat.hom_ext (MonoidHom.ext fun h => by simp)
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun h => by simp; rfl)

/-- The points of `LG`. -/
abbrev loopX : Siteᵒᵖ ⥤ Type := LG G ⋙ forget GrpCat

/-- `(h₁, h₂) • g = h₁ g h₂⁻¹`. -/
def heckeSmul (d : Siteᵒᵖ) (h : (heckeGroup G).obj d) (g : (LG G).obj d) : (LG G).obj d :=
  (iotaG G).app d h.1 * g * ((iotaG G).app d h.2)⁻¹

/-- `(h₁, h₂) • g = h₁ g h₂⁻¹`: the library's `AlgebraicGroup.heckeAction` at `ξ = X ∈ R[X]`. -/
instance heckeMulAction (d : Siteᵒᵖ) : MulAction ((heckeGroup G).obj d) ((loopX G).obj d) :=
  AlgebraicGroup.heckeAction G (X : (uu.obj d)[X])

theorem hecke_smul (d : Siteᵒᵖ) (h : (heckeGroup G).obj d) (g : (loopX G).obj d) :
    h • g = heckeSmul G d h g := rfl

theorem hecke_equivariant : IsEquivariant (heckeGroup G) (loopX G) := fun d d' f h g => by
  rw [hecke_smul, hecke_smul]
  change (LG G).map f (heckeSmul G d h g) = _
  rw [heckeSmul, heckeSmul, map_mul, map_mul, map_inv, iotaG_nat, iotaG_nat]
  rfl

/-- `h • g = g h⁻¹`. -/
def grSmul (d : Siteᵒᵖ) (h : (LPlus G).obj d) (g : (LG G).obj d) : (LG G).obj d :=
  g * ((iotaG G).app d h)⁻¹

/-- `h • g = g h⁻¹`: `L⁺G` acting on `LG` on the right, with quotient `Gr_G = LG / L⁺G`. -/
instance grMulAction (d : Siteᵒᵖ) : MulAction ((LPlus G).obj d) ((loopX G).obj d) where
  smul := grSmul G d
  one_smul g := by
    change grSmul G d 1 g = g
    rw [grSmul, map_one, inv_one, mul_one]
  mul_smul h h' g := by
    change grSmul G d (h * h') g = grSmul G d h (grSmul G d h' g)
    rw [grSmul, grSmul, grSmul, map_mul, mul_inv_rev, mul_assoc]

theorem gr_smul (d : Siteᵒᵖ) (h : (LPlus G).obj d) (g : (loopX G).obj d) :
    h • g = grSmul G d h g := rfl

theorem gr_equivariant : IsEquivariant (LPlus G) (loopX G) := fun d d' f h g => by
  rw [gr_smul, gr_smul]
  change (LG G).map f (grSmul G d h g) = _
  rw [grSmul, grSmul, map_mul, map_inv, iotaG_nat]
  rfl

/-- `L⁺G → L⁺G × L⁺G`, `h ↦ (1, h)`. -/
def grToHeckeGroup : LPlus G ⟶ heckeGroup G where
  app _ := GrpCat.ofHom (MonoidHom.inr _ _)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    Prod.ext (map_one ((LPlus G).map f).hom).symm rfl)

/-- The trivial group. -/
def trivGrp : Siteᵒᵖ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

instance (d : Siteᵒᵖ) : Subsingleton ((trivGrp).obj d) := inferInstanceAs (Subsingleton PUnit)

/-- The trivial group acts trivially. -/
instance trivMulAction (d : Siteᵒᵖ) (Y : Type) : MulAction ((trivGrp).obj d) Y where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem triv_equivariant (Y : Siteᵒᵖ ⥤ Type) : IsEquivariant trivGrp Y := fun _ _ _ _ _ => rfl

/-- `M → 1`. -/
def toTriv (M : Siteᵒᵖ ⥤ GrpCat.{0}) : M ⟶ trivGrp where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)

/-- The points `R ↦ Hom(K, R)` of `Spec K`. -/
abbrev specX (K : CommRingCat.{0}) : Siteᵒᵖ ⥤ Type := uu ⋙ coyoneda.obj (op K)

instance (R : CommRingCat.{0}) : Subsingleton (CommRingCat.of ℤ ⟶ R) :=
  ⟨fun _ _ => CommRingCat.hom_ext (RingHom.ext_int _ _)⟩

instance (d : Siteᵒᵖ) : Subsingleton ((specX (CommRingCat.of ℤ)).obj d) :=
  inferInstanceAs (Subsingleton (CommRingCat.of ℤ ⟶ uu.obj d))

/-- `X → Spec ℤ`. -/
def toSpecZ (Y : Siteᵒᵖ ⥤ Type) : Y ⟶ specX (CommRingCat.of ℤ) where
  app d := TypeCat.ofHom fun _ => CommRingCat.ofHom (Int.castRingHom _)
  naturality _ _ _ := by ext; exact Subsingleton.elim _ _

end Hecke

section Sub

variable {M : Siteᵒᵖ ⥤ GrpCat.{0}} {Y X : Siteᵒᵖ ⥤ Type} [∀ d, MulAction (M.obj d) (X.obj d)]

/-- The sub-presheaf of `X` cut out by a predicate stable under restriction. -/
def subX (P : ∀ d, X.obj d → Prop) (hP : ∀ d d' (f : d ⟶ d') x, P d x → P d' (X.map f x)) :
    Siteᵒᵖ ⥤ Type where
  obj d := {x // P d x}
  map f := TypeCat.ofHom fun x => ⟨X.map f x.1, hP _ _ f _ x.2⟩
  map_id d := by ext x; exact X.map_id_apply d x.1
  map_comp f g := by ext x; exact X.map_comp_apply f g x.1

/-- `M` acting on a sub-presheaf of `X` stable under the action. -/
abbrev subAction (P : ∀ d, X.obj d → Prop) (hP : ∀ d d' (f : d ⟶ d') x, P d x → P d' (X.map f x))
    (hact : ∀ d (m : M.obj d) x, P d x → P d (m • x)) (d : Siteᵒᵖ) :
    MulAction (M.obj d) ((subX P hP).obj d) where
  smul m x := ⟨m • x.1, hact d m x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul m m' x := Subtype.ext (mul_smul m m' x.1)

/-- The inclusion of a sub-presheaf. -/
def subVal (P : ∀ d, X.obj d → Prop) (hP : ∀ d d' (f : d ⟶ d') x, P d x → P d' (X.map f x)) :
    subX P hP ⟶ X where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- `Y × X`. -/
def prodX (Y X : Siteᵒᵖ ⥤ Type) : Siteᵒᵖ ⥤ Type where
  obj d := Y.obj d × X.obj d
  map f := TypeCat.ofHom (Prod.map (Y.map f) (X.map f))
  map_id d := by
    ext x
    exacts [Y.map_id_apply d x.1, X.map_id_apply d x.2]
  map_comp f g := by
    ext x
    exacts [Y.map_comp_apply f g x.1, X.map_comp_apply f g x.2]

/-- `M` acting on `Y × X` through `X`. -/
instance prodAction (d : Siteᵒᵖ) : MulAction (M.obj d) ((prodX Y X).obj d) where
  smul m x := (x.1, m • x.2)
  one_smul x := Prod.ext rfl (one_smul _ x.2)
  mul_smul m m' x := Prod.ext rfl (mul_smul m m' x.2)

end Sub

section Gm

open PeriodSheaf Polynomial

/-- `𝔾_m` over `ℤ`: `A ↦ Aˣ`. -/
abbrev Gm : CommAlgCat.{0} ℤ ⥤ GrpCat.{0} := forget₂ (CommAlgCat ℤ) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- A point of `L𝔾_m(R)` is a unit of `B(R)`. -/
abbrev valL {d : Siteᵒᵖ} (u : (LG Gm).obj d) : BLoc (uu.obj d) := Units.val (α := BLoc (uu.obj d)) u

theorem valL_injective {d : Siteᵒᵖ} {u v : (LG Gm).obj d} (h : valL u = valL v) : u = v :=
  Units.ext (α := BLoc (uu.obj d)) h

theorem lg_comm {d : Siteᵒᵖ} (a b : (LG Gm).obj d) : a * b = b * a :=
  mul_comm (G := (BLoc (uu.obj d))ˣ) a b

/-- The uniformiser `X ∈ L𝔾_m(R) = B(R)ˣ`. -/
def tUnit (d : Siteᵒᵖ) : (LG Gm).obj d :=
  (IsLocalization.Away.algebraMap_isUnit (S := BLoc (uu.obj d))
    (algebraMap (uu.obj d)[X] (BPlus (uu.obj d)) X)).unit

theorem tUnit_map {d d' : Siteᵒᵖ} (f : d ⟶ d') : (LG Gm).map f (tUnit d) = tUnit d' := by
  apply valL_injective
  change bMap (uu.map f) (algebraMap (BPlus (uu.obj d)) (BLoc (uu.obj d))
    (algebraMap (uu.obj d)[X] (BPlus (uu.obj d)) X)) = _
  rw [bMap_algebraMap, bPlusMap_algebraMap, polyMap_apply, Polynomial.map_X]
  rfl

/-- `g ∈ X^ν · L⁺𝔾_m`: the `L⁺𝔾_m`-double coset of the cocharacter `ν ∈ X_*(𝔾_m) = ℤ`. -/
def InOrbit (d : Siteᵒᵖ) (ν : ℤ) (g : (LG Gm).obj d) : Prop :=
  ∃ h : (LPlus Gm).obj d, g = tUnit d ^ ν * (iotaG Gm).app d h

theorem inOrbit_map {d d' : Siteᵒᵖ} (f : d ⟶ d') {ν : ℤ} {g : (LG Gm).obj d}
    (hg : InOrbit d ν g) : InOrbit d' ν ((LG Gm).map f g) := by
  obtain ⟨h, rfl⟩ := hg
  exact ⟨(LPlus Gm).map f h, by rw [map_mul, map_zpow, tUnit_map, iotaG_nat]⟩

theorem inOrbit_smul {d : Siteᵒᵖ} {ν : ℤ} (h : (heckeGroup Gm).obj d) {g : (LG Gm).obj d}
    (hg : InOrbit d ν g) : InOrbit d ν (heckeSmul Gm d h g) := by
  obtain ⟨k, rfl⟩ := hg
  refine ⟨h.1 * k * h.2⁻¹, ?_⟩
  rw [heckeSmul, map_mul, map_mul, map_inv, ← mul_assoc ((iotaG Gm).app d h.1),
    lg_comm ((iotaG Gm).app d h.1), mul_assoc (tUnit d ^ ν), mul_assoc (tUnit d ^ ν)]

/-- The cocharacter `∑ µ•` of `µ• ∈ Multiset X_*(𝔾_m)`. -/
def coch (μ : Multiset (Set.univ : Set ℤ)) : ℤ := (μ.map Subtype.val).sum

/-- The Schubert predicate for a finite set `F` of `µ•`, `|µ•| = n`: `g ∈ X^{∑ µ•} · L⁺𝔾_m`. -/
def SchubPred (n : ℕ) (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (d : Siteᵒᵖ) (g : (loopX Gm).obj d) : Prop :=
  ∃ μ ∈ F, InOrbit d (coch μ.1) g

theorem schubPred_map (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (d d' : Siteᵒᵖ) (f : d ⟶ d') (g : (loopX Gm).obj d) (hg : SchubPred n F d g) :
    SchubPred n F d' ((loopX Gm).map f g) :=
  let ⟨μ, hμ, h⟩ := hg
  ⟨μ, hμ, inOrbit_map f h⟩

/-- The points of `⋃_{µ• ∈ F} Hck_{≤µ•}`. -/
abbrev schubX (n : ℕ) (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    Siteᵒᵖ ⥤ Type :=
  subX (SchubPred n F) (schubPred_map n F)

instance schubAction (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (d : Siteᵒᵖ) : MulAction ((heckeGroup Gm).obj d) ((schubX n F).obj d) :=
  subAction (SchubPred n F) (schubPred_map n F)
    (fun _ h _ ⟨μ, hμ, hg⟩ => ⟨μ, hμ, inOrbit_smul h hg⟩) d

theorem schub_equivariant (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    IsEquivariant (heckeGroup Gm) (schubX n F) := fun _ _ f h g =>
  Subtype.ext (hecke_equivariant Gm f h g.1)

/-- The residue field `F̄_p` of the geometric point at `p`. -/
abbrev pointField (p : Nat.Primes) : CommRingCat.{0} :=
  letI : Fact (p : ℕ).Prime := ⟨p.2⟩
  CommRingCat.of (AlgebraicClosure (ZMod p))

/-- The cell predicate on `Spec F̄_p × LG`: the `LG`-coordinate lies in `X^ν · L⁺𝔾_m`. -/
def CellPred (p : Nat.Primes) (ν : ℤ) (d : Siteᵒᵖ)
    (x : (prodX (specX (pointField p)) (loopX Gm)).obj d) : Prop :=
  InOrbit d ν x.2

theorem cellPred_map (p : Nat.Primes) (ν : ℤ) (d d' : Siteᵒᵖ) (f : d ⟶ d')
    (x : (prodX (specX (pointField p)) (loopX Gm)).obj d) (hx : CellPred p ν d x) :
    CellPred p ν d' ((prodX (specX (pointField p)) (loopX Gm)).map f x) :=
  inOrbit_map f hx

/-- The points of the open cell of `ν` in `Hck_{𝔾_m, Spec F̄_p}`. -/
abbrev cellX (p : Nat.Primes) (ν : ℤ) : Siteᵒᵖ ⥤ Type :=
  subX (CellPred p ν) (cellPred_map p ν)

instance cellAction (p : Nat.Primes) (ν : ℤ) (d : Siteᵒᵖ) :
    MulAction ((heckeGroup Gm).obj d) ((cellX p ν).obj d) :=
  subAction (CellPred p ν) (cellPred_map p ν) (fun _ h _ hx => inOrbit_smul h hx) d

theorem cell_equivariant (p : Nat.Primes) (ν : ℤ) :
    IsEquivariant (heckeGroup Gm) (cellX p ν) := fun _ _ f h x =>
  Subtype.ext (Prod.ext rfl (hecke_equivariant Gm f h x.1.2))

end Gm

section Model

open PeriodSheaf Polynomial

/-- `Y × X → Y`. -/
def prodFst (Y X : Siteᵒᵖ ⥤ Type) : prodX Y X ⟶ Y where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

/-- `Y × X → X`. -/
def prodSnd (Y X : Siteᵒᵖ ⥤ Type) : prodX Y X ⟶ X where
  app _ := TypeCat.ofHom Prod.snd
  naturality _ _ _ := rfl

/-- The base `S = Spec ℤ`, as a prestack of discrete groupoids. -/
def baseStack : Siteᵒᵖ ⥤ Cat.{0, 0} := actionPrestack (triv_equivariant (specX (CommRingCat.of ℤ)))

/-- Two maps into a prestack of discrete groupoids `[Z / 1]` agree if they agree on points. -/
theorem trivHom_ext {Y : Siteᵒᵖ ⥤ Cat.{0, 0}} {Z : Siteᵒᵖ ⥤ Type}
    (α β : Y ⟶ actionPrestack (triv_equivariant Z))
    (h : ∀ d y, ActionCategory.back ((α.app d).toFunctor.obj y) =
      ActionCategory.back ((β.app d).toFunctor.obj y)) : α = β :=
  NatTrans.ext (funext fun d => Cat.Hom.ext (CategoryTheory.Functor.ext (fun y => by
    rw [← ActionCategory.back_coe ((α.app d).toFunctor.obj y),
      ← ActionCategory.back_coe ((β.app d).toFunctor.obj y), h d y])
    (fun _ _ _ => Subtype.ext (Subsingleton.elim (α := (trivGrp).obj d) _ _))))

/-- `Hck_{𝔾_m} = [L⁺𝔾_m \ L𝔾_m / L⁺𝔾_m]`. -/
abbrev hckG : Siteᵒᵖ ⥤ Cat.{0, 0} := actionPrestack (hecke_equivariant Gm)

/-- `Gr_{𝔾_m} = [L𝔾_m / L⁺𝔾_m]`. -/
abbrev grG : Siteᵒᵖ ⥤ Cat.{0, 0} := actionPrestack (gr_equivariant Gm)

/-- `Gr_{𝔾_m} → Hck_{𝔾_m}`. -/
def grToHckG : grG ⟶ hckG :=
  actionPrestackHom _ _ (grToHeckeGroup Gm) (𝟙 _) fun d h g => by
    change grSmul Gm d h g = heckeSmul Gm d (1, h) g
    simp only [grSmul, heckeSmul, map_one, one_mul]

/-- `⋃_{µ• ∈ F} Hck_{≤µ•}`, `|µ•| = n`. -/
abbrev schubStack (n : ℕ) (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    Siteᵒᵖ ⥤ Cat.{0, 0} :=
  actionPrestack (schub_equivariant n F)

/-- `⋃_{µ• ∈ F} Hck_{≤µ•} → Hck_{𝔾_m}`. -/
def schubιG (n : ℕ) (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    schubStack n F ⟶ hckG :=
  actionPrestackHom _ _ (𝟙 _) (subVal _ _) fun _ _ _ => rfl

/-- `Spec F̄_p`. -/
abbrev specStack (p : Nat.Primes) : Siteᵒᵖ ⥤ Cat.{0, 0} :=
  actionPrestack (triv_equivariant (specX (pointField p)))

/-- The open cell `Spec F̄_p × X^ν · L⁺𝔾_m`. -/
abbrev cellStack (p : Nat.Primes) (ν : ℤ) : Siteᵒᵖ ⥤ Cat.{0, 0} :=
  actionPrestack (cell_equivariant p ν)

/-- The cell, mapped into `Hck_{𝔾_m}`. -/
def cellιG (p : Nat.Primes) (ν : ℤ) : cellStack p ν ⟶ hckG :=
  actionPrestackHom _ _ (𝟙 _) (subVal _ _ ≫ prodSnd _ _) fun _ _ _ => rfl

/-- The cell lies over `Spec F̄_p`. -/
def cellToSpec (p : Nat.Primes) (ν : ℤ) : cellStack p ν ⟶ specStack p :=
  actionPrestackHom _ _ (toTriv _) (subVal _ _ ≫ prodFst _ _) fun _ _ _ => rfl

/-- The geometric point `Spec F̄_p → Spec ℤ`. -/
def specToBase (p : Nat.Primes) : specStack p ⟶ baseStack :=
  actionPrestackHom _ _ (𝟙 _) (toSpecZ _) fun _ _ _ => rfl

end Model

section Convolution

variable (G : CommAlgCat.{0} ℤ ⥤ GrpCat.{0})

/-- `L⁺G × L⁺G × L⁺G`. -/
def convGroup : Siteᵒᵖ ⥤ GrpCat.{0} where
  obj d := GrpCat.of ((LPlus G).obj d × (LPlus G).obj d × (LPlus G).obj d)
  map f := GrpCat.ofHom (((LPlus G).map f).hom.prodMap
    (((LPlus G).map f).hom.prodMap ((LPlus G).map f).hom))
  map_id d := GrpCat.hom_ext (MonoidHom.ext fun h => by simp)
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun h => by simp; rfl)

/-- `LG × LG`. -/
def loop2X : Siteᵒᵖ ⥤ Type where
  obj d := (loopX G).obj d × (loopX G).obj d
  map f := TypeCat.ofHom (Prod.map ((loopX G).map f) ((loopX G).map f))
  map_id d := by
    ext x
    exacts [(loopX G).map_id_apply d x.1, (loopX G).map_id_apply d x.2]
  map_comp f g := by
    ext x
    exacts [(loopX G).map_comp_apply f g x.1, (loopX G).map_comp_apply f g x.2]

/-- `(h₁, h₂, h₃) • (g₁, g₂) = (h₁ g₁ h₂⁻¹, h₂ g₂ h₃⁻¹)`. -/
def convSmul (d : Siteᵒᵖ) (h : (convGroup G).obj d) (g : (loop2X G).obj d) : (loop2X G).obj d :=
  (heckeSmul G d (h.1, h.2.1) g.1, heckeSmul G d (h.2.1, h.2.2) g.2)

/-- `(L⁺G)³` acting on `LG²`, with quotient `L⁺G\LG ×^{L⁺G} LG/L⁺G`. -/
instance convMulAction (d : Siteᵒᵖ) : MulAction ((convGroup G).obj d) ((loop2X G).obj d) where
  smul := convSmul G d
  one_smul g := by
    change convSmul G d 1 g = g
    exact Prod.ext (one_smul ((heckeGroup G).obj d) g.1) (one_smul ((heckeGroup G).obj d) g.2)
  mul_smul h h' g := by
    change convSmul G d (h * h') g = convSmul G d h (convSmul G d h' g)
    exact Prod.ext (mul_smul (α := (heckeGroup G).obj d) (h.1, h.2.1) (h'.1, h'.2.1) g.1)
      (mul_smul (α := (heckeGroup G).obj d) (h.2.1, h.2.2) (h'.2.1, h'.2.2) g.2)

theorem conv_smul (d : Siteᵒᵖ) (h : (convGroup G).obj d) (g : (loop2X G).obj d) :
    h • g = convSmul G d h g := rfl

theorem conv_equivariant : IsEquivariant (convGroup G) (loop2X G) := fun d d' f h g => by
  rw [conv_smul, conv_smul]
  exact Prod.ext (hecke_equivariant G f (h.1, h.2.1) g.1)
    (hecke_equivariant G f (h.2.1, h.2.2) g.2)

/-- The convolution groupoid `L⁺G \ LG ×^{L⁺G} LG / L⁺G`. -/
abbrev convG : Siteᵒᵖ ⥤ Cat.{0, 0} := actionPrestack (conv_equivariant G)

/-- `(h₁, h₂, h₃) ↦ (h₁, h₂)`. -/
def convα₁ : (convGroup G) ⟶ heckeGroup G where
  app _ := GrpCat.ofHom ((MonoidHom.fst _ _).prod ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)))
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- `(h₁, h₂, h₃) ↦ (h₂, h₃)`. -/
def convα₂ : (convGroup G) ⟶ heckeGroup G where
  app _ := GrpCat.ofHom (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).prod
    ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- `(h₁, h₂, h₃) ↦ (h₁, h₃)`. -/
def convα₃ : (convGroup G) ⟶ heckeGroup G where
  app _ := GrpCat.ofHom ((MonoidHom.fst _ _).prod ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- `(g₁, g₂) ↦ g₁`. -/
def loopFst : (loop2X G) ⟶ loopX G where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

/-- `(g₁, g₂) ↦ g₂`. -/
def loopSnd : (loop2X G) ⟶ loopX G where
  app _ := TypeCat.ofHom Prod.snd
  naturality _ _ _ := rfl

/-- `(g₁, g₂) ↦ g₁ g₂`. -/
def loopMul : (loop2X G) ⟶ loopX G where
  app _ := TypeCat.ofHom fun g => g.1 * g.2
  naturality _ _ f := by
    ext g
    exact (map_mul ((LG G).map f).hom g.1 g.2).symm

/-- The first step `(g₁, g₂) ↦ g₁`. -/
def convPr₁ : convG G ⟶ actionPrestack (hecke_equivariant G) :=
  actionPrestackHom _ _ (convα₁ G) (loopFst G) fun _ _ _ => rfl

/-- The second step `(g₁, g₂) ↦ g₂`. -/
def convPr₂ : convG G ⟶ actionPrestack (hecke_equivariant G) :=
  actionPrestackHom _ _ (convα₂ G) (loopSnd G) fun _ _ _ => rfl

/-- The composite `m : (g₁, g₂) ↦ g₁ g₂`. -/
def convM : convG G ⟶ actionPrestack (hecke_equivariant G) :=
  actionPrestackHom _ _ (convα₃ G) (loopMul G) fun d h g => by
  change heckeSmul G d (h.1, h.2.1) g.1 * heckeSmul G d (h.2.1, h.2.2) g.2 =
    heckeSmul G d (h.1, h.2.2) (g.1 * g.2)
  simp only [heckeSmul, mul_assoc, inv_mul_cancel_left]

open CategoricalPullback in
/-- The diagonal `x ↦ (x, x, 1)` into the category of isomorphisms. -/
@[simps]
def isoDiagFunctor (𝒞 : Type) [Category.{0} 𝒞] : 𝒞 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞) where
  obj x := ⟨x, x, Iso.refl x⟩
  map f := ⟨f, f, by simp⟩

open CategoricalPullback in
theorem eqToHom_fst' {𝒞 : Type} [Category.{0} 𝒞] {x y : (𝟭 𝒞) ⊡ (𝟭 𝒞)} (e : x = y) :
    (eqToHom e).fst = eqToHom (congrArg CategoricalPullback.fst e) := by
  subst e; rfl

open CategoricalPullback in
theorem eqToHom_snd' {𝒞 : Type} [Category.{0} 𝒞] {x y : (𝟭 𝒞) ⊡ (𝟭 𝒞)} (e : x = y) :
    (eqToHom e).snd = eqToHom (congrArg CategoricalPullback.snd e) := by
  subst e; rfl

/-- The diagonal `S → S.isosCat`, `x ↦ (x, x, 1)`. -/
def isoDiag (S : Siteᵒᵖ ⥤ Cat.{0, 0}) : S ⟶ S.isosCat where
  app d := (isoDiagFunctor (S.obj d)).toCatHom
  naturality d d' h := Cat.Hom.ext (CategoryTheory.Functor.ext (fun x => by
    change CategoricalPullback.mk _ _ _ = CategoricalPullback.mk _ _ _
    congr 1
    ext
    exact ((S.map h).toFunctor.map_id x).symm) fun x y f => by
    apply CategoricalPullback.hom_ext
    · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst, eqToHom_fst',
        eqToHom_fst']
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd, eqToHom_snd',
        eqToHom_snd']
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)

theorem isoDiag_ends (S : Siteᵒᵖ ⥤ Cat.{0, 0}) :
    isoDiag S ≫ S.isosCatEnds = prod.lift (𝟙 S) (𝟙 S) := by
  apply prod.hom_ext <;> simp only [Functor.isosCatEnds, Category.assoc, prod.lift_fst,
    prod.lift_snd] <;> rfl

/-- `a : B × L⁺G\LG ×^{L⁺G} LG/L⁺G → (B × Hck) ×_B (B × Hck)`,
`(b, g₁, g₂) ↦ ((b, g₁), (b, g₂))`. -/
def convA (B : Siteᵒᵖ ⥤ Cat.{0, 0}) :
    B ⨯ convG Gm ⟶
      pullback B.isosCatEnds (prod.map (prod.fst : B ⨯ hckG ⟶ B) (prod.fst : B ⨯ hckG ⟶ B)) :=
  pullback.lift (prod.fst ≫ isoDiag B)
    (prod.lift (prod.map (𝟙 B) (convPr₁ Gm)) (prod.map (𝟙 B) (convPr₂ Gm))) (by
      rw [Category.assoc, isoDiag_ends]
      apply prod.hom_ext <;> simp)

/-- In `B × Hck ×_B Hck ←a– B × L⁺G\LG ×^{L⁺G} LG/L⁺G –m→ B × Hck`, `a` remembering both steps and
`m` the composite, the maps `a` and `m` agree over `B`. This is only the compatibility of the two
maps. -/
theorem convM_toBase_eq_convA (B : Siteᵒᵖ ⥤ Cat.{0, 0}) :
    prod.map (𝟙 B) (convM Gm) ≫ prod.fst =
      convA B ≫ (pullback.snd _ _ ≫ prod.fst) ≫ prod.fst := by
  first
  | (rw [convA, Category.assoc]
     erw [pullback.lift_snd_assoc, prod.lift_fst_assoc, prod.map_fst]
     simp)
  | simp [convA]

end Convolution

section Indexed

/-- The points `R ↦ Nil(R)` of the formal disc `Div¹ = Spf ℤ[[X]]`. -/
abbrev nilX : Siteᵒᵖ ⥤ Type :=
  subX (X := uu ⋙ forget CommRingCat) (fun _ r => IsNilpotent r)
    fun _ _ f _ h => h.map (uu.map f).hom

/-- `Div¹ = Spf ℤ[[X]]`, as a prestack of discrete groupoids. -/
abbrev div1 : Siteᵒᵖ ⥤ Cat.{0, 0} := actionPrestack (triv_equivariant nilX)

/-- `(Div¹)^I`. -/
abbrev divPow (I : Type) : Siteᵒᵖ ⥤ Cat.{0, 0} := ∏ᶜ fun _ : I => div1

/-- The point `X = 0`: `Spec F̄_p → Div¹`. -/
def zeroPt (p : Nat.Primes) : specStack p ⟶ div1 :=
  actionPrestackHom _ _ (𝟙 _) { app _ := TypeCat.ofHom fun _ => ⟨0, IsNilpotent.zero⟩
                                naturality _ _ f := by
                                  ext
                                  exact Subtype.ext (map_zero (uu.map f).hom).symm }
    fun _ _ _ => rfl

/-- The `I`-tuples of points of `Div¹`. -/
def nilPowX (I : Type) : Siteᵒᵖ ⥤ Type where
  obj d := I → nilX.obj d
  map f := TypeCat.ofHom fun x i => nilX.map f (x i)
  map_id d := by
    ext x
    exact nilX.map_id_apply d (x _)
  map_comp f g := by
    ext x
    exact nilX.map_comp_apply f g (x _)

/-- The points of `(Div¹)^{I;I₁,…,I_k}`: `xᵢ - xⱼ` is a unit (the divisors are disjoint) when
`c i ≠ c j`. -/
def OffPred {I : Type} {k : ℕ} (c : I → Fin k) (d : Siteᵒᵖ) (x : (nilPowX I).obj d) : Prop :=
  ∀ i j, c i ≠ c j → IsUnit ((x i).1 - (x j).1)

theorem offPred_map {I : Type} {k : ℕ} (c : I → Fin k) (d d' : Siteᵒᵖ) (f : d ⟶ d')
    (x : (nilPowX I).obj d) (hx : OffPred c d x) : OffPred c d' ((nilPowX I).map f x) :=
  fun i j hij => by
    have := (hx i j hij).map (uu.map f).hom
    rwa [map_sub] at this

/-- `(Div¹)^{I;I₁,…,I_k} ⊆ (Div¹)^I`, off the partial diagonals. -/
abbrev offStack {I : Type} {k : ℕ} (c : I → Fin k) : Siteᵒᵖ ⥤ Cat.{0, 0} :=
  actionPrestack (triv_equivariant (subX (OffPred c) (offPred_map c)))

/-- The `i`-th coordinate `(Div¹)^{I;I₁,…,I_k} → Div¹`. -/
def offCoord {I : Type} {k : ℕ} (c : I → Fin k) (i : I) : offStack c ⟶ div1 :=
  actionPrestackHom _ _ (𝟙 _) { app _ := TypeCat.ofHom fun x => x.1 i
                                naturality _ _ _ := rfl }
    fun _ _ _ => rfl

/-- `j : (Div¹)^{I;I₁,…,I_k} → (Div¹)^I`. -/
def offι {I : Type} {k : ℕ} (c : I → Fin k) : offStack c ⟶ divPow I :=
  Pi.lift (offCoord c)

theorem mono_offι {I : Type} {k : ℕ} (c : I → Fin k) : Mono (offι c) :=
  ⟨fun g h e => trivHom_ext _ _ fun d y => Subtype.ext (funext fun i => by
    have hi : g ≫ offCoord c i = h ≫ offCoord c i := by
      simpa [offι] using congrArg (· ≫ Pi.π (fun _ : I => div1) i) e
    exact congrArg (fun α => ActionCategory.back ((α.app d).toFunctor.obj y)) hi)⟩

/-- The geometric points of `(Div¹)^{I;I₁,…,I_k}`: over `F̄_p` the only point of `(Div¹)^I` is
`0`, which lies off the partial diagonals iff `c` is constant. -/
def offPt {I : Type} {k : ℕ} (c : I → Fin k) (p : Subtype fun _ : Nat.Primes => ∀ i j, c i = c j) :
    specStack p.1 ⟶ offStack c :=
  actionPrestackHom _ _ (𝟙 _)
    { app _ := TypeCat.ofHom fun _ => ⟨fun _ => ⟨0, IsNilpotent.zero⟩,
        fun i j hij => absurd (p.2 i j) hij⟩
      naturality _ _ f := by
        ext
        exact Subtype.ext (funext fun _ => Subtype.ext (map_zero (uu.map f).hom).symm) }
    fun _ _ _ => rfl

/-- The bound `Hck_{(Wᵢ)}` on the diagonal: `g ∈ X^{∑ µᵢ} · L⁺𝔾_m` for some `µᵢ ∈ Wᵢ`. -/
def BoundPred {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (d : Siteᵒᵖ)
    (g : (loopX Gm).obj d) : Prop :=
  ∃ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) ∧ InOrbit d (∑ i, (μ i : ℤ)) g

theorem boundPred_map {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ))
    (d d' : Siteᵒᵖ) (f : d ⟶ d') (g : (loopX Gm).obj d) (hg : BoundPred W d g) :
    BoundPred W d' ((loopX Gm).map f g) :=
  let ⟨μ, hμ, h⟩ := hg
  ⟨μ, hμ, inOrbit_map f h⟩

/-- The points of `Hck_{(Wᵢ)}`. -/
abbrev boundX {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) : Siteᵒᵖ ⥤ Type :=
  subX (BoundPred W) (boundPred_map W)

instance boundAction {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (d : Siteᵒᵖ) :
    MulAction ((heckeGroup Gm).obj d) ((boundX W).obj d) :=
  subAction (BoundPred W) (boundPred_map W)
    (fun _ h _ ⟨μ, hμ, hg⟩ => ⟨μ, hμ, inOrbit_smul h hg⟩) d

theorem bound_equivariant {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) :
    IsEquivariant (heckeGroup Gm) (boundX W) := fun _ _ f h g =>
  Subtype.ext (hecke_equivariant Gm f h g.1)

/-- `Hck_{(Wᵢ)} ⊆ Hck_{𝔾_m}`. -/
abbrev boundStack {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) :
    Siteᵒᵖ ⥤ Cat.{0, 0} :=
  actionPrestack (bound_equivariant W)

/-- `Hck_{(Wᵢ)} → Hck_{𝔾_m}`. -/
def boundιG {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) : boundStack W ⟶ hckG :=
  actionPrestackHom _ _ (𝟙 _) (subVal _ _) fun _ _ _ => rfl

/-- `Hck_{(Wᵢ)} ⊆ Hck_{(W'ᵢ)}` for `W ≤ W'`. -/
def boundIncl {I : Type} [Fintype I] {W W' : I → Finset (Set.univ : Set ℤ)} (hW : W ≤ W') :
    boundStack W ⟶ boundStack W' :=
  actionPrestackHom _ _ (𝟙 _)
    { app _ := TypeCat.ofHom fun g => ⟨g.1, let ⟨μ, hμ, h⟩ := g.2; ⟨μ, fun i => hW i (hμ i), h⟩⟩
      naturality _ _ _ := rfl }
    fun _ _ _ => rfl

theorem boundIncl_ι {I : Type} [Fintype I] {W W' : I → Finset (Set.univ : Set ℤ)}
    (hW : W ≤ W') : boundIncl hW ≫ boundιG W' = boundιG W :=
  rfl

/-- `Hck_{(Wᵢ)} ⊆ ⋃_{µ• ∈ F} Hck_{≤µ•}` when every `∑ µᵢ`, `µᵢ ∈ Wᵢ`, is `∑ µ•` for a `µ• ∈ F`. -/
def boundToSchub {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) →
      ∃ ν ∈ F, coch ν.1 = ∑ i, (μ i : ℤ)) :
    boundStack W ⟶ schubStack n F :=
  actionPrestackHom _ _ (𝟙 _)
    { app _ := TypeCat.ofHom fun g => ⟨g.1,
        let ⟨μ, hμ, h⟩ := g.2
        let ⟨ν, hν, e⟩ := hF μ hμ
        ⟨ν, hν, e ▸ h⟩⟩
      naturality _ _ _ := rfl }
    fun _ _ _ => rfl

theorem boundToSchub_ι {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) →
      ∃ ν ∈ F, coch ν.1 = ∑ i, (μ i : ℤ)) :
    boundToSchub W n F hF ≫ schubιG n F = boundιG W :=
  rfl

/-- `⋃_{µ• ∈ F} Hck_{≤µ•} ⊆ Hck_{(Wᵢ)}` when every `∑ µ•`, `µ• ∈ F`, is `∑ µᵢ` for `µᵢ ∈ Wᵢ`. -/
def schubToBound {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ ν ∈ F, ∃ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) ∧
      ∑ i, (μ i : ℤ) = coch ν.1) :
    schubStack n F ⟶ boundStack W :=
  actionPrestackHom _ _ (𝟙 _)
    { app _ := TypeCat.ofHom fun g => ⟨g.1,
        let ⟨ν, hν, h⟩ := g.2
        let ⟨μ, hμ, e⟩ := hF ν hν
        ⟨μ, hμ, e ▸ h⟩⟩
      naturality _ _ _ := rfl }
    fun _ _ _ => rfl

theorem schubToBound_ι {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ ν ∈ F, ∃ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) ∧
      ∑ i, (μ i : ℤ) = coch ν.1) :
    schubToBound W n F hF ≫ boundιG W = schubιG n F :=
  rfl

/-- `(h₁, h₂) ↦ (h₂, h₁)`. -/
def swapα : heckeGroup Gm ⟶ heckeGroup Gm where
  app _ := GrpCat.ofHom (MulEquiv.prodComm.toMonoidHom)
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- `g ↦ g⁻¹`. -/
def invβ : loopX Gm ⟶ loopX Gm where
  app _ := TypeCat.ofHom fun g => g⁻¹
  naturality _ _ f := by
    ext g
    exact (map_inv ((LG Gm).map f).hom g).symm

/-- `sw : Hck_{𝔾_m} → Hck_{𝔾_m}`, induced by inversion on `L𝔾_m` (`AlgebraicGroup.heckeSwap`). -/
def swapG : hckG ⟶ hckG :=
  actionPrestackHom _ _ swapα invβ fun d h g => by
    change (heckeSmul Gm d h g)⁻¹ = heckeSmul Gm d (h.2, h.1) g⁻¹
    simp only [heckeSmul, mul_inv_rev, inv_inv, mul_assoc]

theorem swapG_swapG : swapG ≫ swapG = 𝟙 _ :=
  NatTrans.ext (funext fun _ => Cat.Hom.ext (actionFunctor_ext (fun x => inv_inv x.back)
    fun _ _ _ => rfl))

/-- The unit section `g = 1`: `Spec ℤ → Hck_{𝔾_m}`. -/
def unitSection : baseStack ⟶ hckG :=
  actionPrestackHom _ _ { app _ := GrpCat.ofHom 1
                          naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ =>
                            (map_one ((heckeGroup Gm).map f).hom).symm) }
    { app _ := TypeCat.ofHom fun _ => 1
      naturality _ _ f := by
        ext
        exact (map_one ((LG Gm).map f).hom).symm }
    fun d _ _ => by
      change (1 : (LG Gm).obj d) = (iotaG Gm).app d 1 * 1 * ((iotaG Gm).app d 1)⁻¹
      rw [mul_one, mul_inv_cancel]

/-- `Hck_{𝔾_m} → Spec ℤ`. -/
def hckToBase : hckG ⟶ baseStack :=
  actionPrestackHom _ _ (toTriv _) (toSpecZ _) fun _ _ _ => rfl

/-- The loop factor of `Hck^I`: `Hck_{𝔾_m}` for `I ≠ ∅`, the point for `I = ∅` (the divisor is
empty, `B⁺ = 0`). The same for `Gr`, `Hck_{≤µ•}`, the cells, `Hck_{(Wᵢ)}` and `sw`. -/
def loopHck : Bool → Siteᵒᵖ ⥤ Cat.{0, 0}
  | false => baseStack
  | true => hckG

/-- `Gr` factor. -/
def loopGr : Bool → Siteᵒᵖ ⥤ Cat.{0, 0}
  | false => baseStack
  | true => grG

/-- `Gr → Hck` on the loop factor. -/
def loopGrι : ∀ e, loopGr e ⟶ loopHck e
  | false => 𝟙 _
  | true => grToHckG

/-- `⋃_{µ• ∈ F} Hck_{≤µ•}` on the loop factor. -/
def loopSchub (n : ℕ) (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    Bool → Siteᵒᵖ ⥤ Cat.{0, 0}
  | false => baseStack
  | true => schubStack n F

/-- Its inclusion. -/
def loopSchubι (n : ℕ) (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    ∀ e, loopSchub n F e ⟶ loopHck e
  | false => 𝟙 _
  | true => schubιG n F

/-- The cell of `ν` over `F̄_p`, on the loop factor. -/
def loopCell (p : Nat.Primes) (ν : ℤ) : Bool → Siteᵒᵖ ⥤ Cat.{0, 0}
  | false => specStack p
  | true => cellStack p ν

/-- The cell, mapped into the loop factor. -/
def loopCellι (p : Nat.Primes) (ν : ℤ) : ∀ e, loopCell p ν e ⟶ loopHck e
  | false => specToBase p
  | true => cellιG p ν

/-- The cell lies over `Spec F̄_p`. -/
def loopCellToSpec (p : Nat.Primes) (ν : ℤ) : ∀ e, loopCell p ν e ⟶ specStack p
  | false => 𝟙 _
  | true => cellToSpec p ν

/-- `sw` on the loop factor. -/
def loopSwap : ∀ e, loopHck e ⟶ loopHck e
  | false => 𝟙 _
  | true => swapG

theorem loopSwap_swap : ∀ e, loopSwap e ≫ loopSwap e = 𝟙 _
  | false => Category.comp_id _
  | true => swapG_swapG

/-- `Hck_{(Wᵢ)}` on the loop factor. -/
def loopBound {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) :
    Bool → Siteᵒᵖ ⥤ Cat.{0, 0}
  | false => baseStack
  | true => boundStack W

/-- Its inclusion. -/
def loopBoundι {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) :
    ∀ e, loopBound W e ⟶ loopHck e
  | false => 𝟙 _
  | true => boundιG W

/-- `Hck_{(Wᵢ)} ⊆ Hck_{(W'ᵢ)}` on the loop factor. -/
def loopBoundIncl {I : Type} [Fintype I] {W W' : I → Finset (Set.univ : Set ℤ)} (hW : W ≤ W') :
    ∀ e, loopBound W e ⟶ loopBound W' e
  | false => 𝟙 _
  | true => boundIncl hW

theorem loopBoundIncl_ι {I : Type} [Fintype I] {W W' : I → Finset (Set.univ : Set ℤ)}
    (hW : W ≤ W') : ∀ e, loopBoundIncl hW e ≫ loopBoundι W' e = loopBoundι W e
  | false => Category.comp_id _
  | true => boundIncl_ι hW

/-- `Hck_{(Wᵢ)} ⊆ ⋃_{µ• ∈ F} Hck_{≤µ•}` on the loop factor. -/
def loopBoundToSchub {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) →
      ∃ ν ∈ F, coch ν.1 = ∑ i, (μ i : ℤ)) :
    ∀ e, loopBound W e ⟶ loopSchub n F e
  | false => 𝟙 _
  | true => boundToSchub W n F hF

theorem loopBoundToSchub_ι {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) →
      ∃ ν ∈ F, coch ν.1 = ∑ i, (μ i : ℤ)) :
    ∀ e, loopBoundToSchub W n F hF e ≫ loopSchubι n F e = loopBoundι W e
  | false => Category.comp_id _
  | true => boundToSchub_ι W n F hF

/-- `⋃_{µ• ∈ F} Hck_{≤µ•} ⊆ Hck_{(Wᵢ)}` on the loop factor. -/
def loopSchubToBound {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ ν ∈ F, ∃ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) ∧
      ∑ i, (μ i : ℤ) = coch ν.1) :
    ∀ e, loopSchub n F e ⟶ loopBound W e
  | false => 𝟙 _
  | true => schubToBound W n F hF

theorem loopSchubToBound_ι {I : Type} [Fintype I] (W : I → Finset (Set.univ : Set ℤ)) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n})
    (hF : ∀ ν ∈ F, ∃ μ : I → (Set.univ : Set ℤ), (∀ i, μ i ∈ W i) ∧
      ∑ i, (μ i : ℤ) = coch ν.1) :
    ∀ e, loopSchubToBound W n F hF e ≫ loopBoundι W e = loopSchubι n F e
  | false => Category.comp_id _
  | true => schubToBound_ι W n F hF

/-- Extension of a modification by the trivial one: the identity, and for `∅ → J`, `J ≠ ∅`, the
unit section (the case `I ≠ ∅`, `J = ∅` does not occur). -/
def loopTrans : ∀ e e', loopHck e ⟶ loopHck e'
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => unitSection
  | true, false => hckToBase

/-- `I ≠ ∅`. -/
abbrev ne (I : Type) [Fintype I] : Bool := decide (0 < Fintype.card I)

/-- The bound `Wᵢ = {0} ∪ {∑ µ• | µ• ∈ F}` at every `i`. -/
def coverBound (I : Type) (n : ℕ)
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = n}) :
    I → Finset (Set.univ : Set ℤ) := fun _ =>
  insert ⟨0, trivial⟩ (F.image fun ν => ⟨coch ν.1, trivial⟩)

end Indexed

end NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Category
