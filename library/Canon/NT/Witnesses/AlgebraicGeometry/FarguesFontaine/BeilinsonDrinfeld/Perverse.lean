import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Perverse

universe u

open CategoryTheory Opposite

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Perverse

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

/-- The Schubert predicate for a finite set `F` of `µ•`, `|µ•| = 1`. -/
def SchubPred (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = 1})
    (d : Siteᵒᵖ) (g : (loopX Gm).obj d) : Prop :=
  ∃ μ ∈ F, InOrbit d (coch μ.1) g

theorem schubPred_map (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = 1})
    (d d' : Siteᵒᵖ) (f : d ⟶ d') (g : (loopX Gm).obj d) (hg : SchubPred F d g) :
    SchubPred F d' ((loopX Gm).map f g) :=
  let ⟨μ, hμ, h⟩ := hg
  ⟨μ, hμ, inOrbit_map f h⟩

/-- The points of `⋃_{µ• ∈ F} Hck_{≤µ•}`. -/
abbrev schubX (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = 1}) :
    Siteᵒᵖ ⥤ Type :=
  subX (SchubPred F) (schubPred_map F)

instance schubAction (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = 1})
    (d : Siteᵒᵖ) : MulAction ((heckeGroup Gm).obj d) ((schubX F).obj d) :=
  subAction (SchubPred F) (schubPred_map F)
    (fun _ h _ ⟨μ, hμ, hg⟩ => ⟨μ, hμ, inOrbit_smul h hg⟩) d

theorem schub_equivariant
    (F : Finset {μ : Multiset (Set.univ : Set ℤ) // Multiset.card μ = 1}) :
    IsEquivariant (heckeGroup Gm) (schubX F) := fun _ _ f h g =>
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

/-- Any two maps from an action prestack to `Spec ℤ` agree. -/
theorem toBase_ext {M : Siteᵒᵖ ⥤ GrpCat.{0}} {X : Siteᵒᵖ ⥤ Type}
    [∀ d, MulAction (M.obj d) (X.obj d)] {hX : IsEquivariant M X}
    (α β : actionPrestack hX ⟶ baseStack) : α = β :=
  CategoryTheory.NatTrans.ext (funext fun _ => Cat.Hom.ext
    (actionFunctor_ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => rfl))

end Model

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Perverse
