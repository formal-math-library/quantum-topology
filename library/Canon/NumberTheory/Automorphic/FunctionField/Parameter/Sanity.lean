import Canon.NumberTheory.Automorphic.FunctionField.Parameter
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SplittingField.Construction

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra

namespace FunctionField.Parameter.Sanity

/-- For one leg, the diagonal `X → X^{Unit}` is surjective on points. -/
theorem pi_lift_id_left_surjective {S : Scheme.{u}} (X : Over S) :
    Function.Surjective (Pi.lift fun _ : Unit => 𝟙 X).left := by
  intro z
  have h : Pi.π (fun _ : Unit => X) () ≫ Pi.lift (fun _ : Unit => 𝟙 X) = 𝟙 _ := by
    apply Pi.hom_ext
    rintro ⟨⟩
    simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Category.comp_id,
      Category.id_comp]
  refine ⟨(Pi.π (fun _ : Unit => X) ()).left z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]
  rfl

/-- `Spec ℤ` over itself. -/
abbrev specInt : Over (Spec (.of ℤ)) := Over.mk (𝟙 (Spec (.of ℤ)))

instance : IrreducibleSpace specInt.left :=
  inferInstanceAs (IrreducibleSpace (Spec (.of ℤ)))

/-- A morphism `g : Spec R → Z` to an affine scheme is `Spec` of `g^* : Γ(Z) → Γ(Spec R) = R`,
read through `Z ≅ Spec Γ(Z)`. -/
theorem specMap_appTop_isoSpec_inv {Z : Scheme.{u}} [IsAffine Z] {R : CommRingCat.{u}}
    (g : Spec R ⟶ Z) :
    Spec.map (g.appTop ≫ (Scheme.ΓSpecIso R).hom) ≫ Z.isoSpec.inv = g := by
  rw [Iso.comp_inv_eq, Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.isoSpec_hom]
  exact (Scheme.toSpecΓ_naturality g).symm

/-- `ℚ(i)`, the splitting field of `X² + 1` over `ℚ`. -/
abbrev QI : Type := Polynomial.SplittingField (Polynomial.X ^ 2 + 1 : Polynomial ℚ)

instance : Algebra.Etale ℚ QI where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℚ QI
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

instance : Etale (Spec.map (CommRingCat.ofHom (algebraMap ℚ QI))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- `ℚ(i)` contains a square root of `-1`. -/
theorem exists_sq_eq_neg_one_QI : ∃ a : QI, a ^ 2 = -1 := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree = 2 := by compute_degree!
  obtain ⟨a, ha⟩ := (Polynomial.SplittingField.splits (Polynomial.X ^ 2 + 1 : Polynomial ℚ))
    |>.exists_eval_eq_zero (by rw [Polynomial.degree_map, hdeg]; decide)
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at ha
  exact ⟨a, eq_neg_of_add_eq_zero_left ha⟩

/-- The geometric point `Spec Q̄ → Spec ℚ`. -/
abbrev xRat : Spec (.of (AlgebraicClosure ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))

/-- The geometric point `Spec F̄₂ → Spec ℤ` over the closed point `(2)`. -/
abbrev xTwo : Spec (.of (AlgebraicClosure (ZMod 2))) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom _))

/-- `v ↦ v^*` is compatible with the transition maps of the pointed neighbourhoods. -/
theorem residue_compat {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) ⦃V W : Y.Etale⦄ (f : V ⟶ W)
    (v : (Scheme.pointSmallEtale x).fiber.obj V) :
    ((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ).map f.op ≫
        (Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom) =
      Scheme.Γ.map ((Scheme.pointSmallEtale x).fiber.map f v).left.op ≫
        (Scheme.ΓSpecIso (.of Ω)).hom := by
  simp only [Functor.comp_map, Functor.op_map]
  rfl

/-- The residue map `O^{sh}_{Y,x} → Ω`, the germ of `s ∈ Γ(V)` at `(V, v)` going to
`v^*(s) ∈ Γ(Spec Ω) = Ω`; `strictLocalization.lift x` is its `Spec`. -/
def residueMap {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Y) :
    Y.strictHenselization x ⟶ CommRingCat.of Ω :=
  (Scheme.pointSmallEtale x).presheafFiberDesc
    (fun _ v => Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom) (residue_compat x)

/-- The residue map on a germ, as morphisms. -/
theorem toPresheafFiber_residueMap {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) (V : Y.Etale) (v : (Scheme.pointSmallEtale x).fiber.obj V) :
    (Scheme.pointSmallEtale x).toPresheafFiber V v
      ((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ) ≫ residueMap x =
      Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
  (Scheme.pointSmallEtale x).toPresheafFiber_presheafFiberDesc _ (residue_compat x) V v

/-- The residue map on a germ. -/
theorem residueMap_germ {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) (V : Y.Etale) (v : (Scheme.pointSmallEtale x).fiber.obj V) (z) :
    residueMap x ((Scheme.pointSmallEtale x).toPresheafFiber V v
      ((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ) z) =
      (Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom) z :=
  (ConcreteCategory.comp_apply _ _ z).symm.trans
    (ConcreteCategory.congr_hom (toPresheafFiber_residueMap x V v) z)

/-- The strict localization at any geometric point is nonempty: `O^{sh}_{Y,x}` maps to the field
`Ω`, so it is not the zero ring. -/
theorem strictLocalization_nonempty {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) : Nonempty (Scheme.strictLocalization x) := by
  have := (residueMap x).hom.domain_nontrivial
  unfold Scheme.strictLocalization
  infer_instance

/-- The strict localization of `Spec ℚ` at `Spec Q̄ → Spec ℚ` (the spectrum of `ℚ^sep`) is
nonempty. -/
theorem strictLocalization_rat_nonempty : Nonempty (Scheme.strictLocalization xRat) :=
  strictLocalization_nonempty _

/-- Every `x`-pointed étale neighbourhood `(V, v)` receives the strict localization:
`Y_(x) → Spec Γ(V, O_V)`, `Spec` of the germ map (false for the Zariski local ring: no
`Spec ℚ → Spec ℚ(i)` over `Spec ℚ`). -/
theorem strictLocalization_to_neighbourhood {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Y) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale x).fiber.obj V) :
    Nonempty (Scheme.strictLocalization x ⟶
      Spec (((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ).obj (Opposite.op V))) :=
  ⟨Spec.map ((Scheme.pointSmallEtale x).toPresheafFiber V v _)⟩

/-- `Spec` of the residue map followed by `Spec` of a germ map. -/
theorem specMap_residueMap_germ {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) (V : Y.Etale) (v : (Scheme.pointSmallEtale x).fiber.obj V)
    {Z : Scheme.{u}} (h : Spec (((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ).obj
      (.op V)) ⟶ Z) :
    Spec.map (residueMap x) ≫ Spec.map ((Scheme.pointSmallEtale x).toPresheafFiber V v
      ((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ)) ≫ h =
      Spec.map (Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom) ≫ h := by
  rw [← Spec.map_comp_assoc, toPresheafFiber_residueMap]
  rfl

/-- At an affine pointed neighbourhood `(V, v)`, `Spec` of the residue map, `Spec` of the
germ map and `Spec Γ(V) ≅ V` compose to `v`. -/
theorem specMap_residueMap_germ_isoSpec {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) (V : Y.Etale) [IsAffine V.left]
    (v : (Scheme.pointSmallEtale x).fiber.obj V) {Z : Scheme.{u}} (h : V.left ⟶ Z) :
    Spec.map (residueMap x) ≫ Spec.map ((Scheme.pointSmallEtale x).toPresheafFiber V v
      ((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ)) ≫ V.left.isoSpec.inv ≫ h =
      v.left ≫ h := by
  rw [specMap_residueMap_germ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h)
    (specMap_appTop_isoSpec_inv (Z := V.left) v.left))

/-- `Y_(x)` is a `Y`-scheme receiving `x`: the lift `Spec Ω → Y_(x)` followed by the structure
map `Y_(x) → Y` is `x`. -/
theorem strictLocalization_lift_toBase {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Y) :
    Scheme.strictLocalization.lift x ≫ Scheme.strictLocalization.toBase x = x := by
  rw [show Scheme.strictLocalization.lift x = Spec.map (residueMap x) from rfl]
  simp only [Scheme.strictLocalization.toBase]
  have : IsOpenImmersion (Y.affineCover.f (Y.affineCover.idx (x default))) :=
    Y.affineCover.map_prop _
  have : IsAffine (Scheme.Etale.mk (Y.affineCover.f (Y.affineCover.idx (x default)))).left :=
    inferInstanceAs (IsAffine (Y.affineCover.X _))
  exact (specMap_residueMap_germ_isoSpec x _ _ _).trans
    (IsOpenImmersion.lift_fac (Y.affineCover.f (Y.affineCover.idx (x default))) x _)

/-- At `Spec Q̄ → Spec ℚ`: the lift of `x` to `Y_(x)`, followed by `Y_(x) → Spec ℚ`, is `x`. -/
theorem strictLocalization_lift_toBase_rat :
    Scheme.strictLocalization.lift xRat ≫ Scheme.strictLocalization.toBase xRat = xRat :=
  strictLocalization_lift_toBase _

/-- The lift `Spec Ω → Y_(x)` followed by `Y_(x) → Spec Γ(V)` at a pointed neighbourhood `(V, v)`
is `Spec` of `v^* : Γ(V) → Γ(Spec Ω) = Ω`. -/
theorem strictLocalization_lift_comp_specMap {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Y) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale x).fiber.obj V) :
    Scheme.strictLocalization.lift x ≫ Spec.map ((Scheme.pointSmallEtale x).toPresheafFiber V v
      ((Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ)) =
      Spec.map (Scheme.Γ.map v.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom) := by
  rw [show Scheme.strictLocalization.lift x = Spec.map (residueMap x) from rfl]
  erw [← Spec.map_comp]
  rw [toPresheafFiber_residueMap]
  rfl

/-- At `Spec Q̄ → Spec ℚ`, `O^{sh}` contains a square root of `-1` (the germ of `i` on the
étale neighbourhood `Spec ℚ(i) → Spec ℚ`); the Zariski local ring `ℚ` has none. -/
theorem strictHenselization_rat_exists_sq_eq_neg_one :
    ∃ a : (Spec (.of ℚ)).strictHenselization xRat, a ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_QI
  let φ : QI →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let V : (Spec (.of ℚ)).Etale := Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ QI)))
  let v : (Scheme.pointSmallEtale xRat).fiber.obj V :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact φ.comp_algebraMap)
  let P := (Scheme.Etale.forget (Spec (.of ℚ)) ⋙ Over.forget _).op ⋙ Scheme.Γ
  let t : ToType (P.obj (.op V)) := (Scheme.ΓSpecIso (.of QI)).inv i
  have hΓ : ((Scheme.ΓSpecIso (.of QI)).inv i) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  have ht : t ^ 2 = -1 := hΓ
  refine ⟨(Scheme.pointSmallEtale xRat).toPresheafFiber V v P t, ?_⟩
  rw [← map_pow, ht, map_neg, map_one]

/-- Every germ of a geometric point of `Spec ℤ` keeps `2 ≠ 0`: an étale (so flat) neighbourhood
on which `2 = 0` would lie over `(2)`, yet it meets the generic fibre. -/
theorem strictHenselization_int_germ_two_ne_zero {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of ℤ)) :
    (Scheme.pointSmallEtale x).toPresheafFiber (Scheme.Etale.mk (𝟙 (Spec (.of ℤ))))
      (Over.homMk x) ((Scheme.Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ) 2 ≠ 0 := by
  intro h
  rw [← map_zero (ConcreteCategory.hom ((Scheme.pointSmallEtale x).toPresheafFiber
    (Scheme.Etale.mk (𝟙 (Spec (.of ℤ)))) (Over.homMk x)
    ((Scheme.Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ)))] at h
  obtain ⟨W, f, w, -, h2⟩ :=
    ((Scheme.pointSmallEtale x).toPresheafFiber_eq_iff' _ _ _ _).mp h
  simp only [map_ofNat, map_zero] at h2
  have h2' : (2 : Γ(W.left, ⊤)) = 0 := h2
  have hgen : GeneralizingMap f.left := Flat.generalizingMap f.left
  have hpt : W.left := w.left (default : ↥(Spec (.of Ω)))
  clear h2 h
  generalize f.left = g at hgen
  let y₀ : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨w₁, -, hw₁⟩ := hgen ((PrimeSpectrum.le_iff_specializes y₀ (g hpt)).mp bot_le)
  have hmem : g w₁ ∈ (Spec (.of ℤ)).basicOpen (2 : Γ(Spec (.of ℤ), ⊤)) := by
    rw [AlgebraicGeometry.basicOpen_eq_of_affine', hw₁, map_ofNat]
    change (2 : ℤ) ∉ (⊥ : Ideal ℤ)
    simp only [Submodule.mem_bot, OfNat.ofNat_ne_zero, not_false_eq_true]
  have hpre : g ⁻¹ᵁ (Spec (.of ℤ)).basicOpen (2 : Γ(Spec (.of ℤ), ⊤)) = ⊥ := by
    refine (Scheme.preimage_basicOpen g (2 : Γ(Spec (.of ℤ), ⊤))).trans ?_
    have h0 : (g.app ⊤) (2 : Γ(Spec (.of ℤ), ⊤)) = 0 := (map_ofNat (g.app ⊤).hom 2).trans h2'
    convert Scheme.basicOpen_zero (X := W.left) (g ⁻¹ᵁ ⊤) using 2
    all_goals first | rfl | exact heq_of_eq h0
  have : w₁ ∈ g ⁻¹ᵁ (Spec (.of ℤ)).basicOpen (2 : Γ(Spec (.of ℤ), ⊤)) := hmem
  rw [hpre] at this
  exact this

/-- At `Spec F̄₂ → Spec ℤ` the strict localization is not the spectrum of a field (unlike
`Spec Ω`): `2` is a nonzero non-unit of `O^{sh}`. -/
theorem strictLocalization_int_not_isField :
    ¬ IsField Γ((Spec (.of ℤ)).strictLocalization xTwo, ⊤) := by
  intro hF
  have hF' : IsField ((Spec (.of ℤ)).strictHenselization xTwo) :=
    MulEquiv.isField hF (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.toMulEquiv
  obtain ⟨g', hg'⟩ := hF'.mul_inv_cancel (strictHenselization_int_germ_two_ne_zero xTwo)
  have := congrArg (residueMap xTwo) hg'
  rw [map_mul, map_one] at this
  erw [residueMap_germ] at this
  have h0 : ∀ {R : CommRingCat.{0}} (ψ : R ⟶ CommRingCat.of (AlgebraicClosure (ZMod 2))),
      ψ 2 = 0 := fun ψ => (map_ofNat ψ.hom 2).trans CharTwo.two_eq_zero
  erw [h0, zero_mul] at this
  exact zero_ne_one this

/-- Degenerate case `Y = Spec Ω`, `x = 𝟙`: the strict localization is `Spec Ω` itself, the lift
`Spec Ω → Y_(x)` being an isomorphism. -/
theorem strictLocalization_self_isIso (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    IsIso (Scheme.strictLocalization.lift (𝟙 (Spec (.of Ω)))) := by
  let Φ := Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))
  let P := (Scheme.Etale.forget (Spec (.of Ω)) ⋙ Over.forget _).op ⋙ Scheme.Γ
  let V₀ : (Spec (.of Ω)).Etale := Scheme.Etale.mk (𝟙 _)
  let v₀ : Φ.fiber.obj V₀ := 𝟙 (Over.mk (𝟙 (Spec (.of Ω))))
  have key : ∀ (V : (Spec (.of Ω)).Etale) (v : Φ.fiber.obj V) (z : ToType (P.obj (.op V))),
      Φ.toPresheafFiber V v P z = Φ.toPresheafFiber V₀ v₀ P
        (P.map ((Scheme.Etale.forgetFullyFaithful _).preimage (X := V₀) (Y := V) v).op z) := by
    intro V v z
    rw [GrothendieckTopology.Point.toPresheafFiber_w_apply]
    congr 1
  have hres : ∀ t, residueMap (𝟙 (Spec (.of Ω))) (Φ.toPresheafFiber V₀ v₀ P t) =
      (Scheme.ΓSpecIso (.of Ω)).hom t := by
    intro t
    rw [residueMap_germ]
    show (ConcreteCategory.hom (Scheme.Γ.map (𝟙 (Spec (.of Ω))).op ≫
      (Scheme.ΓSpecIso (.of Ω)).hom)) t = _
    rw [op_id, CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    all_goals rfl
  have hb : Function.Bijective (residueMap (𝟙 (Spec (.of Ω)))) := by
    refine ⟨fun p₁ p₂ hp => ?_, fun a => ⟨Φ.toPresheafFiber V₀ v₀ P
      ((Scheme.ΓSpecIso (.of Ω)).inv a), by erw [hres]; simp only [Iso.inv_hom_id_apply]⟩⟩
    obtain ⟨V, v, z₁, z₂, rfl, rfl⟩ := Φ.toPresheafFiber_jointly_surjective₂ p₁ p₂
    rw [key V v z₁, key V v z₂] at hp ⊢
    erw [hres, hres] at hp
    rw [(Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.injective hp]
  have : IsIso (residueMap (𝟙 (Spec (.of Ω)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact inferInstanceAs (IsIso (Spec.map (residueMap (𝟙 (Spec (.of Ω))))))

/-- `sp* : F_y → F_x` on germs: the germ of `s ∈ F(V)` at a `y`-pointed neighbourhood `(V, v)`
goes to the germ of `s` at `(V, sp(v))`. -/
theorem sheafFiber_germ {Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
    [IsSepClosed Ω'] {x : Spec (.of Ω) ⟶ Y} {y : Spec (.of Ω') ⟶ Y}
    (σ : Scheme.pointSmallEtale x ⟶ Scheme.pointSmallEtale y)
    (F : Sheaf (Scheme.smallEtaleTopology Y) (Type u)) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    (Scheme.pointSmallEtale y).toPresheafFiber V v F.obj ≫
        (GrothendieckTopology.Point.Hom.sheafFiber σ).app F =
      (Scheme.pointSmallEtale x).toPresheafFiber V (ConcreteCategory.hom (σ.hom.app V) v)
        F.obj := by
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app, Functor.whiskerLeft_app]
  apply GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc

/-- A degenerate specialization datum for `X = Spec ℤ`, one leg (`I = Unit`, so `Δ` is an
isomorphism): `η` the generic point, `F̄` the algebraic closure of `κ(η) = ℚ`, `η^I = Δ(η̄)`,
`sp = 𝟙`. -/
def specIntDatum : GenericSpecializationDatum specInt Unit where
  generic := genericPoint specInt.left
  isGenericPoint_generic := genericPoint_spec _
  closure := AlgebraicClosure (specInt.left.residueField (genericPoint specInt.left))
  fieldI := AlgebraicClosure (specInt.left.residueField (genericPoint specInt.left))
  pointI := Spec.map (CommRingCat.ofHom (algebraMap (specInt.left.residueField
      (genericPoint specInt.left)) (AlgebraicClosure (specInt.left.residueField
        (genericPoint specInt.left))))) ≫
    specInt.left.fromSpecResidueField (genericPoint specInt.left) ≫
      (Pi.lift fun _ : Unit => 𝟙 specInt).left
  isGenericPoint_pointI := by
    have h := (genericPoint_spec specInt.left).image
      (Pi.lift fun _ : Unit => 𝟙 specInt).left.continuous
    rw [Set.image_univ_of_surjective (pi_lift_id_left_surjective _),
      closure_univ] at h
    convert h using 1
    exact congrArg (Pi.lift fun _ : Unit => 𝟙 specInt).left
      (Scheme.fromSpecResidueField_apply _ _)
  sp := 𝟙 _

/-- In every specialization datum over `Spec ℤ`, `η` is the generic point (not a closed point). -/
theorem generic_eq_genericPoint {I : Type*} [Finite I]
    (d : GenericSpecializationDatum specInt I) : d.generic = genericPoint specInt.left :=
  d.isGenericPoint_generic.eq (genericPoint_spec _)

/-- The degenerate datum exists: `Spec ℤ` over itself with one leg carries a specialization
datum. -/
theorem nonempty_specIntDatum : Nonempty (GenericSpecializationDatum specInt Unit) :=
  ⟨specIntDatum⟩

/-- Non-instance: a reducible (or empty) `X` carries no datum (the generic point forces `X`
irreducible). -/
theorem isEmpty_datum_of_not_irreducibleSpace {S : Scheme.{u}} {X : Over S} {I : Type*}
    [Finite I] (h : ¬ IrreducibleSpace X.left) : IsEmpty (GenericSpecializationDatum X I) :=
  ⟨fun d => h ((irreducibleSpace_def _).2 d.isGenericPoint_generic.isIrreducible)⟩

/-- Non-instance: if `X^I` is reducible (or empty) there is no datum (`η^I` lies over a generic
point of `X^I`). -/
theorem isEmpty_datum_of_not_irreducibleSpace_pi {S : Scheme.{u}} {X : Over S} {I : Type*}
    [Finite I] (h : ¬ IrreducibleSpace (∏ᶜ fun _ : I => X).left) :
    IsEmpty (GenericSpecializationDatum X I) :=
  ⟨fun d => h ((irreducibleSpace_def _).2 d.isGenericPoint_pointI.isIrreducible)⟩

/-- `sp*` is the map of direct limits of the stalkwise `d.sp.sheafFiber`. -/
theorem specializationHom_eq_map {S : Scheme.{u}} {X : Over S} {I : Type*} [Finite I]
    {E : Type u} [CommRing E] {Λ : Type*} [Preorder Λ] [DecidableEq Λ]
    (d : GenericSpecializationDatum X I)
    (F : Λ ⥤ Sheaf (Scheme.smallEtaleTopology (∏ᶜ fun _ : I => X).left) (ModuleCat.{u} E)) :
    Chtouca.specializationHom d F =
      Module.DirectLimit.map (fun μ => (d.sp.sheafFiber.app (F.obj μ)).hom) (fun μ ν h => by
        rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, NatTrans.naturality]) :=
  rfl

/-- `sp*` on a germ: the class of `a ∈ (F µ)_{Δ(η̄)}` goes to the class of
`d.sp.sheafFiber (a) ∈ (F µ)_{η^I}`. -/
theorem specializationHom_of {S : Scheme.{u}} {X : Over S} {I : Type*} [Finite I]
    {E : Type u} [CommRing E] {Λ : Type*} [Preorder Λ] [DecidableEq Λ]
    (d : GenericSpecializationDatum X I)
    (F : Λ ⥤ Sheaf (Scheme.smallEtaleTopology (∏ᶜ fun _ : I => X).left) (ModuleCat.{u} E))
    (μ : Λ) (a) :
    Chtouca.specializationHom d F (Module.DirectLimit.of E Λ _ _ μ a) =
      Module.DirectLimit.of E Λ _ _ μ ((d.sp.sheafFiber.app (F.obj μ)).hom a) :=
  Module.DirectLimit.map_apply_of _ _ _

/-- Degenerate case: on the one-leg datum over `Spec ℤ`, where `sp = 𝟙`, `sp*` is the identity of
`colim_µ (F µ)_{η^I}` (for a nonempty directed `Λ`). -/
theorem specializationHom_specIntDatum_apply {E : Type} [CommRing E] {Λ : Type*} [Preorder Λ]
    [DecidableEq Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    (F : Λ ⥤ Sheaf (Scheme.smallEtaleTopology (∏ᶜ fun _ : Unit => specInt).left)
      (ModuleCat.{0} E)) :
    ∀ z, Chtouca.specializationHom specIntDatum F z = z := by
  intro z
  induction z using Module.DirectLimit.induction_on with
  | ih μ a =>
    rw [specializationHom_of]
    have h : (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} E)
        (𝟙 (Scheme.pointSmallEtale specIntDatum.pointI))).app (F.obj μ) = 𝟙 _ := by
      rw [GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl
    erw [h]
    rfl

/-- `sp*` is natural in the ind-system: for `α : F ⟶ G`, `sp*_G ∘ α_{Δ(η̄)} = α_{η^I} ∘ sp*_F` on
`colim_µ` of the stalks. -/
theorem specializationHom_naturality {S : Scheme.{u}} {X : Over S} {I : Type*} [Finite I]
    {E : Type u} [CommRing E] {Λ : Type*} [Preorder Λ] [DecidableEq Λ]
    (d : GenericSpecializationDatum X I)
    {F G : Λ ⥤ Sheaf (Scheme.smallEtaleTopology (∏ᶜ fun _ : I => X).left) (ModuleCat.{u} E)}
    (α : F ⟶ G) :
    Chtouca.specializationHom d G ∘ₗ
        Module.DirectLimit.map (fun μ => ((Scheme.pointSmallEtale _).sheafFiber.map (α.app μ)).hom)
          (fun μ ν h => by
            rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp,
              ← Functor.map_comp, α.naturality]) =
      Module.DirectLimit.map
          (fun μ => ((Scheme.pointSmallEtale d.pointI).sheafFiber.map (α.app μ)).hom)
          (fun μ ν h => by
            rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp,
              ← Functor.map_comp, α.naturality]) ∘ₗ
        Chtouca.specializationHom d F := by
  unfold Chtouca.specializationHom
  rw [Module.DirectLimit.map_comp, Module.DirectLimit.map_comp]
  congr 1
  funext μ
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, NatTrans.naturality]

/-- `sp*` is contravariant in the arrow: precomposing `sp` with `τ : η^I → η^I` gives
`(τ ≫ sp)* = τ* ∘ sp*` on `colim_µ` of the stalks. -/
theorem specializationHom_comp_sp {S : Scheme.{u}} {X : Over S} {I : Type*} [Finite I]
    {E : Type u} [CommRing E] {Λ : Type*} [Preorder Λ] [DecidableEq Λ]
    (d : GenericSpecializationDatum X I)
    (τ : Scheme.pointSmallEtale d.pointI ⟶ Scheme.pointSmallEtale d.pointI)
    (F : Λ ⥤ Sheaf (Scheme.smallEtaleTopology (∏ᶜ fun _ : I => X).left) (ModuleCat.{u} E)) :
    Chtouca.specializationHom { d with sp := τ ≫ d.sp } F =
      Module.DirectLimit.map (fun μ => (τ.sheafFiber.app (F.obj μ)).hom) (fun μ ν h => by
          rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, NatTrans.naturality]) ∘ₗ
        Chtouca.specializationHom d F := by
  unfold Chtouca.specializationHom
  rw [Module.DirectLimit.map_comp]
  congr 1
  funext μ
  rw [← ModuleCat.hom_comp]
  simp only [GrothendieckTopology.Point.Hom.sheafFiber_comp, NatTrans.comp_app]

section Excursion

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Γ B : Type*} [CommRing B] [Algebra k B]

/-- If `Θ_n(f)(γ) = f(σ(γ_1), …, σ(γ_n))`, then `ξ_n(γ)` is the image of `(σ(γ_i))_i` in
`Ĝⁿ // Ĝ`: `(σ(γ_i))` lies above `ξ_n(γ)`. -/
theorem excursionPoint_of_galois (Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B)
    (ν : B →ₐ[k] k) (σ : Γ → Points k H k)
    (hΘ : ∀ f γ, Θ f γ = algebraMap k B (tupleEval (R := k) (fun i => σ (γ i)) f.1))
    (γ : Fin n → Γ) :
    excursionPoint Θ ν γ = Spec.map (CommRingCat.ofHom ((tupleEval (R := k)
      (fun i => σ (γ i))).comp (simultaneousConjInvariants (k := k) H n).val).toRingHom) := by
  refine congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun f => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
    Pi.evalAlgHom_apply, hΘ, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    Subalgebra.coe_val]

/-- Two members of `ξ_n^ss(γ)` have the same invariants: the class lies in one fibre. -/
theorem excursionSemisimpleClass_fibre
    {Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B} {ν : B →ₐ[k] k}
    {γ : Fin n → Γ} {g g' : Fin n → Points k H k} (hg : g ∈ excursionSemisimpleClass Θ ν γ)
    (hg' : g' ∈ excursionSemisimpleClass Θ ν γ) (f : simultaneousConjInvariants (k := k) H n) :
    tupleEval (R := k) g f.1 = tupleEval (R := k) g' f.1 :=
  (hg.2 f).trans (hg'.2 f).symm

/-- In the Galois case, a semisimple `(σ(γ_i))_i` belongs to `ξ_n^ss(γ)`. -/
theorem mem_excursionSemisimpleClass_of_galois
    (Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B) (ν : B →ₐ[k] k)
    (σ : Γ → Points k H k)
    (hΘ : ∀ f γ, Θ f γ = algebraMap k B (tupleEval (R := k) (fun i => σ (γ i)) f.1))
    (γ : Fin n → Γ) (hss : IsSemisimpleTuple fun i => σ (γ i)) :
    (fun i => σ (γ i)) ∈ excursionSemisimpleClass Θ ν γ :=
  ⟨hss, fun f => by simp only [FunctionField.excursionCharacterTheta, hΘ, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]⟩

/-- A member of `ξ_n^ss(γ)` lies above `ξ_n(γ)`: its image in `Ĝⁿ // Ĝ` is `ξ_n(γ)`. -/
theorem excursionPoint_of_mem_excursionSemisimpleClass
    {Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B} {ν : B →ₐ[k] k}
    {γ : Fin n → Γ} {g : Fin n → Points k H k} (hg : g ∈ excursionSemisimpleClass Θ ν γ) :
    Spec.map (CommRingCat.ofHom (tupleEval (R := k) g).toRingHom) ≫
        simultaneousConjQuotientMap (k := k) H n = excursionPoint Θ ν γ := by
  rw [excursionPoint]
  unfold simultaneousConjQuotientMap
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  ext f
  exact hg.2 f

/-- Degenerate case `n = 0`: `O(Ĝ⁰)^Ĝ = k` and the empty tuple is semisimple, so `ξ_0^ss` is
everything. -/
theorem excursionSemisimpleClass_zero
    (Θ : simultaneousConjInvariants (k := k) H 0 →ₐ[k] (Fin 0 → Γ) → B) (ν : B →ₐ[k] k)
    (γ : Fin 0 → Γ) : excursionSemisimpleClass Θ ν γ = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ⟨fun l _ => ⟨1, one_mem _, fun i => i.elim0⟩, fun f => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : k, f = algebraMap k _ c := by
    refine ⟨PiTensorProduct.isEmptyEquiv (Fin 0) f.1, Subtype.ext ?_⟩
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
    induction f.1 using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      simp only [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
      congr 1
      rw [PiTensorProduct.one_def]
      congr 1
      funext i
      exact i.elim0
    | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
  subst hc
  simp only [AlgHom.commutes, FunctionField.excursionCharacterTheta, Pi.algebraMap_apply,
    Subalgebra.coe_algebraMap]

/-- Every member of `ξ_n^ss(γ)` is a semisimple tuple. -/
theorem isSemisimpleTuple_of_mem_excursionSemisimpleClass
    {Θ : simultaneousConjInvariants (k := k) H n →ₐ[k] (Fin n → Γ) → B} {ν : B →ₐ[k] k}
    {γ : Fin n → Γ} {g : Fin n → Points k H k} (hg : g ∈ excursionSemisimpleClass Θ ν γ) :
    IsSemisimpleTuple g :=
  hg.1

end Excursion

end FunctionField.Parameter.Sanity

