import Canon.AlgebraicGeometry.Hitchin.Base
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace NT.Witnesses.AlgebraicGeometry.Hitchin.Base

/-- The polynomial ring `ℚ[t]`, whose spectrum is the affine line `X = 𝔸¹_ℚ`. -/
abbrev A := Polynomial ℚ

/-- The multiplicative group over `X = Spec A`, realised as `𝔾_m = Spec A[u, u⁻¹]`. -/
abbrev Gm : Over (Spec (.of A)) :=
  (Spec (.of (LaurentPolynomial A))).asOver (Spec (.of A))

example : GrpObj Gm := by infer_instance

instance : IsScalarTower A (Polynomial A) (LaurentPolynomial A) := by
  refine IsScalarTower.of_algebraMap_eq fun coeff => ?_
  rw [LaurentPolynomial.algebraMap_eq_toLaurent]
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact (Polynomial.toLaurent_C coeff).symm

instance :
    Algebra.FinitePresentation A (LaurentPolynomial A) := by
  -- `A[u, u⁻¹]` is the localization of `A[u]` away from `u`
  haveI away : Algebra.FinitePresentation (Polynomial A) (LaurentPolynomial A) :=
    IsLocalization.Away.finitePresentation (Polynomial.X (R := A))
  exact .trans A (Polynomial A) (LaurentPolynomial A)

instance : Flat Gm.hom := by
  have hflat : RingHom.Flat (algebraMap A (LaurentPolynomial A)) :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  exact HasRingHomProperty.Spec_iff.mpr hflat

instance : LocallyOfFinitePresentation Gm.hom := by
  have hfp : RingHom.FinitePresentation (algebraMap A (LaurentPolynomial A)) :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  exact HasRingHomProperty.Spec_iff.mpr hfp

section Generic

variable {𝒟 : Type*} [Category 𝒟]
variable [CartesianMonoidalCategory 𝒟]
variable (H B : 𝒟) [GrpObj H]

/-- The action of `H` on the product `H ⊗ B` which multiplies the `H`-coordinate on the left and
leaves the `B`-coordinate alone. -/
abbrev trivialModObj : ModObj H (H ⊗ B) where
  smul := (α_ H H B).inv ≫ μ ▷ B
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul,
      MonObj.comp_mul, MonObj.one_eq_one, MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul,
      MonObj.comp_mul, mul_assoc]

/-- The action of `H` on an object `V` in which every element acts as the identity. -/
abbrev trivialAction (V : 𝒟) : ModObj H V where
  smul := snd H V
  one_smul := by
    change η[H] ▷ V ≫ snd H V = (λ_ V).hom
    simp [leftUnitor_hom]
  mul_smul := by
    change μ[H] ▷ V ≫ snd H V = (α_ H H V).hom ≫ H ◁ snd H V ≫ snd H V
    simp

attribute [local instance]
  trivialModObj

lemma trivial_smul :
    ModObj.smul (M := H) (X := H ⊗ B) = (α_ H H B).inv ≫ μ ▷ B := rfl

lemma trivial_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ B) ≫ snd H B = snd H (H ⊗ B) ≫ snd H B := by
  simp [trivial_smul]

/-- For the trivial torsor, the map sending `(g, h, y)` to the pair `((g h, y), (h, y))` is an
isomorphism onto the fibre product over `B`. -/
lemma isIso_trivial_shear [HasPullbacks 𝒟] :
    IsIso (pullback.lift (ModObj.smul (M := H) (X := H ⊗ B)) (snd H (H ⊗ B))
      (trivial_smul_snd H B)) := by
  -- the inverse sends `((k, y), (h, y))` to `(k h⁻¹, h, y)`
  refine ⟨lift ((pullback.fst (snd H B) (snd H B) ≫ fst H B) *
      (pullback.snd (snd H B) (snd H B) ≫ fst H B)⁻¹) (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst,
      lift_snd, MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]
  · apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, lift_snd, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [pullback.condition, trivial_smul]
    · simp [MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]

variable {H} {V : 𝒟} [ModObj H V]

/-- Associativity of the action for `S`-valued points: `(r s) · x = r · (s · x)`. -/
lemma lift_mul_smul {S : 𝒟} (r s : S ⟶ H) (x : S ⟶ V) :
    lift (r * s) x ≫ ModObj.smul (M := H) =
      lift r (lift s x ≫ ModObj.smul (M := H)) ≫ ModObj.smul (M := H) := by
  have hassoc : μ[H] ▷ V ≫ ModObj.smul (M := H) =
      (α_ H H V).hom ≫ H ◁ ModObj.smul (M := H) ≫ ModObj.smul (M := H) :=
    ModObj.mul_smul (M := H) V
  have hsplit : lift (r * s) x = lift (lift r s) x ≫ μ[H] ▷ V := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul,
      MonObj.comp_mul]
  rw [hsplit, Category.assoc, hassoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext; all_goals simp

/-- Unitality of the action for `S`-valued points: `1 · x = x`. -/
lemma lift_one_smul {S : 𝒟} (x : S ⟶ V) :
    lift (1 : S ⟶ H) x ≫ ModObj.smul (M := H) = x := by
  have hunit : η[H] ▷ V ≫ ModObj.smul (M := H) = (λ_ V).hom :=
    ModObj.one_smul (M := H) V
  have hsplit : lift (1 : S ⟶ H) x = lift (toUnit S) x ≫ η[H] ▷ V := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.one_eq_one,
      MonObj.comp_one]
  rw [hsplit, Category.assoc, hunit]
  simp [leftUnitor_hom]

/-- Twisting `V` by the trivial torsor gives back `V`; the quotient map is
`((h, y), v) ↦ h⁻¹ · v`. -/
abbrev trivialQuot : (H ⊗ B) ⊗ V ⟶ V :=
  lift (fst _ _ ≫ fst H B)⁻¹ (snd _ _) ≫ ModObj.smul (M := H)

/-- The quotient map `q` is invariant under the diagonal action, since
`q(a (b, y), a x) = (a b)⁻¹ a x = b⁻¹ x = q((b, y), x)`. -/
lemma trivialQuot_smul :
    lift (lift (fst _ _) (snd _ _ ≫ fst (H ⊗ B) V) ≫ ModObj.smul (M := H))
        (lift (fst _ _) (snd _ _ ≫ snd (H ⊗ B) V) ≫ ModObj.smul (M := H)) ≫ trivialQuot B =
      snd H _ ≫ trivialQuot (V := V) B := by
  set a : H ⊗ ((H ⊗ B) ⊗ V) ⟶ H := fst _ _
  set b : H ⊗ ((H ⊗ B) ⊗ V) ⟶ H := snd _ _ ≫ fst _ _ ≫ fst H B
  set x : H ⊗ ((H ⊗ B) ⊗ V) ⟶ V := snd _ _ ≫ snd _ _
  have hright : snd H _ ≫ trivialQuot (V := V) B = lift b⁻¹ x ≫ ModObj.smul (M := H) := by
    rw [trivialQuot, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [x]
    · simp [b, GrpObj.comp_inv]
  have hleft : lift (lift (fst _ _) (snd _ _ ≫ fst (H ⊗ B) V) ≫ ModObj.smul (M := H))
        (lift (fst _ _) (snd _ _ ≫ snd (H ⊗ B) V) ≫ ModObj.smul (M := H)) ≫ trivialQuot B =
      lift (a * b)⁻¹ (lift a x ≫ ModObj.smul (M := H)) ≫ ModObj.smul (M := H) := by
    rw [trivialQuot, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [a, x]
    · simp [a, b, GrpObj.comp_inv, trivial_smul, MonObj.mul_eq_mul, MonObj.comp_mul]
  have hcancel : (a * b)⁻¹ * a = b⁻¹ := by
    rw [mul_inv_rev, inv_mul_cancel_right]
  rw [hleft, hright, ← lift_mul_smul, hcancel]

/-- The map `((h, y), v) ↦ ((h, y), h⁻¹ v)` is an isomorphism; one undoes it by
`((h, y), w) ↦ ((h, y), h w)`. -/
lemma isIso_trivialQuot :
    IsIso (lift (fst (H ⊗ B) V) (trivialQuot B)) := by
  refine ⟨lift (fst _ _) (lift (fst _ _ ≫ fst H B) (snd _ _) ≫ ModObj.smul (M := H)), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext; swap
    -- `h (h⁻¹ v) = v`
    · rw [Category.assoc, lift_snd, ← Category.assoc]
      rw [comp_lift, lift_fst_assoc, lift_snd, trivialQuot]
      rw [← lift_mul_smul, mul_inv_cancel, lift_one_smul, Category.id_comp]
    · simp
  · apply CartesianMonoidalCategory.hom_ext; swap
    -- `h⁻¹ (h w) = w`
    · rw [Category.assoc, lift_snd, trivialQuot, ← Category.assoc]
      rw [comp_lift, lift_snd, GrpObj.comp_inv, ← Category.assoc, lift_fst]
      rw [← lift_mul_smul, inv_mul_cancel, lift_one_smul, Category.id_comp]
    · simp

/-- A global point `z` of `H` acts on `H ⊗ B` from the right, by `(h, y) ↦ (h z, y)`. -/
abbrev rightMul (z : 𝟙_ 𝒟 ⟶ H) : H ⊗ B ⟶ H ⊗ B :=
  lift (fst H B * (toUnit _ ≫ z)) (snd H B)

lemma rightMul_snd (z : 𝟙_ 𝒟 ⟶ H) : rightMul B z ≫ snd H B = snd H B :=
  CartesianMonoidalCategory.lift_snd _ _

/-- Right multiplication is equivariant for the left action, because `g (h z) = (g h) z`. -/
instance isModHom_rightMul (z : 𝟙_ 𝒟 ⟶ H) : IsModHom H (rightMul B z) where
  smul_hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [trivial_smul,
      MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance isIso_rightMul (z : 𝟙_ 𝒟 ⟶ H) : IsIso (rightMul B z) := by
  -- the inverse is right multiplication by `z⁻¹`
  refine ⟨lift (fst H B * (toUnit _ ≫ z)⁻¹) (snd H B), ?_, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul,
      GrpObj.comp_inv, mul_assoc]

end Generic

section Trivial

variable {S : Scheme.{0}} (𝒦 B : Over S) [GrpObj 𝒦]

lemma surjective_snd : Surjective (snd 𝒦 B).left := by
  rw [Over.snd_left]
  -- the unit of `𝒦` provides a section of the projection
  let sec : B.left ⟶ pullback 𝒦.hom B.hom :=
    pullback.lift (B.hom ≫ (η[𝒦]).left) (𝟙 B.left) (by simp)
  have hsec : Surjective (sec ≫ pullback.snd 𝒦.hom B.hom) := by
    rw [pullback.lift_snd]
    infer_instance
  exact Surjective.of_comp sec _

/-- When `𝒦` is flat and locally of finite presentation over `S`, the projection `𝒦 ×_S B → B`
is a `𝒦`-torsor, the trivial one. -/
def trivialTorsor [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] : Scheme.Torsor 𝒦 B :=
  letI := trivialModObj 𝒦 B
  { tot := 𝒦 ⊗ B
    proj := snd 𝒦 B
    smul_proj := trivial_smul_snd 𝒦 B
    isIso_act := isIso_trivial_shear 𝒦 B
    flat := by
      rw [Over.snd_left]
      infer_instance
    surjective := surjective_snd 𝒦 B
    locallyOfFinitePresentation := by
      rw [Over.snd_left]
      infer_instance }

end Trivial

/-- The affine line `X = 𝔸¹_ℚ = Spec ℚ[t]`, which serves as the curve. -/
abbrev X : Scheme.{0} :=
  Spec (.of A)

/-- The projection `p` of the curve `𝔸¹_ℚ` to the base `Spec ℚ`. -/
abbrev p : X ⟶ Spec (.of ℚ) :=
  X ↘ Spec (.of ℚ)

/-- Let `𝔾_m` act on itself by homotheties, i.e. by the regular action, and twist by the trivial
torsor `𝔾_m × X`, which is the `𝔾_m`-torsor attached to the divisor `D = 0`. The result is
`V_L = 𝔾_m`, with quotient map `q((h, x), v) = h⁻¹ v`. -/
def gmTwist :
    @Scheme.Torsor.Twist _ Gm _ (trivialTorsor Gm (Over.mk (𝟙 X)))
      Gm (ModObj.regular Gm) :=
  letI := ModObj.regular Gm
  { tot := Gm
    quot := trivialQuot _
    quot_smul := trivialQuot_smul _
    isIso_descent :=
      isIso_trivialQuot _ }

/-- The bundle `𝔤_D` for `D = 0`, namely `𝔤𝔩₁ ⊗ 𝒪_X = 𝔸¹_X`. -/
abbrev gl1 : Over X :=
  (Spec (.of (Polynomial A))).asOver X

/-- Since `GL₁` is commutative, its adjoint action on `𝔤𝔩₁` is the trivial action. -/
instance : ModObj Gm gl1 :=
  trivialAction Gm gl1

/-- The coordinate `t ∈ H⁰(X, 𝒪_X) = 𝔤𝔩₁(X)`, viewed as a section `X → 𝔸¹_X`. -/
def tSection :
    𝟙_ (Over X) ⟶ gl1 :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X : A)).toRingHom))
    (by
      change _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp]
      rw [← CommRingCat.ofHom_comp, ← Spec.map_id]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun coeff => ?_)
      simp)

/-- The curve `X ×_S S` over the test scheme `T = S`. -/
abbrev Y0 : Over X :=
  (Over.pullback p).obj (Over.mk (𝟙 (Spec (.of ℚ))))

/-- The trivial `GL₁`-bundle on `X ×_S S = X`, a point of `Bun` over `T = S = Spec ℚ`. -/
def trivialBun : Bun p Gm where
  base := Over.mk (𝟙 _)
  torsor := trivialTorsor Gm _

/-- The Higgs bundle `(𝒪_X, φ = t)` for `GL₁` on `X = 𝔸¹_ℚ`. Its line bundle is trivial and its
Higgs field is `t ∈ H⁰(X, End(𝒪_X) ⊗ 𝒪(D))` with `D = 0` (Ngô 4.2.1 for `G = GL₁`, which is
`GL_r` with `r = 1`). -/
def higgsGL1 :
    HitchinModuli p Gm gl1 where
  toBun := trivialBun
  field := toUnit _ ≫ tSection
  isModHom := ⟨by
    change _ = _ ≫ snd _ _
    simp⟩

/-- The `A`-algebra map `A[u, u⁻¹] → A` with `u ↦ -1`, corresponding to `-1 ∈ 𝔾_m(X)`. -/
def negOneAlg :
    LaurentPolynomial A →ₐ[A] A :=
  AddMonoidAlgebra.lift A A ℤ
    ((Units.coeHom A).comp (zpowersHom Aˣ (-1)))

/-- The section `X → 𝔾_m` with constant value `-1`. -/
def negOne : 𝟙_ (Over X) ⟶ Gm :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom negOneAlg.toRingHom))
    (by
      change _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp]
      rw [← CommRingCat.ofHom_comp, ← Spec.map_id]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun coeff => ?_)
      exact negOneAlg.commutes coeff)

/-- The scalar `-1 ∈ 𝔾_m(X)` as an automorphism of the `GL₁`-Higgs bundle `(𝒪_X, t)` lying over
`𝟙_S`. It multiplies the torsor by `-1`, and preserves `φ` because `GL₁` is commutative. -/
def higgsNegOne :
    HitchinModuli.Hom higgsGL1 higgsGL1 where
  toHom :=
    { base := 𝟙 _
      tot := rightMul Y0 negOne
      isModHom :=
        isModHom_rightMul Y0 negOne
      isPullback := by
        haveI hinv : IsIso (rightMul Y0 negOne) := isIso_rightMul Y0 negOne
        refine IsPullback.of_horiz_isIso
          (fst := rightMul Y0 negOne) ⟨?_⟩
        rw [CategoryTheory.Functor.map_id]
        exact (rightMul_snd Y0 negOne).trans
          (Category.comp_id _).symm }
  comm := by
    have hterm := toUnit_unique (rightMul Y0 negOne ≫ toUnit _) (toUnit _)
    change rightMul Y0 negOne ≫ toUnit _ ≫ tSection =
      toUnit _ ≫ tSection
    rw [← Category.assoc, hterm]

/-- Forgetting the Higgs field carries an `eqToHom` of `M` to the corresponding `eqToHom` of
`Bun_𝒢`. -/
lemma toHom_eqToHom {C₀ R : Scheme.{0}} {r : C₀ ⟶ R} {𝒦 𝔨 : Over C₀}
    [GrpObj 𝒦] [ModObj 𝒦 𝔨] {M N : HitchinModuli r 𝒦 𝔨} (e : M = N) :
    HitchinModuli.Hom.toHom (eqToHom e) =
      eqToHom (congrArg HitchinModuli.toBun e) := by
  cases e
  rfl

/-- Forgetting the Higgs field is compatible with precomposition by an `eqToHom`: the image of
`eqToHom e ≫ u` is the image of `u` precomposed with an `eqToHom` of `Bun_𝒢`. -/
lemma toHom_eqToHom_comp {C₀ R : Scheme.{0}} {r : C₀ ⟶ R} {𝒦 𝔨 : Over C₀}
    [GrpObj 𝒦] [ModObj 𝒦 𝔨] {M N P : HitchinModuli r 𝒦 𝔨} (e : M = N) (u : N ⟶ P) :
    HitchinModuli.Hom.toHom (eqToHom e ≫ u) =
      eqToHom (congrArg HitchinModuli.toBun e) ≫ HitchinModuli.Hom.toHom u := by
  cases e
  rw [eqToHom_refl, Category.id_comp,
    eqToHom_refl, Category.id_comp]

/-- The `U`-point of `Bun_𝒢` given by the trivial `GL₁`-bundle on `X ×_S U`. -/
abbrev trivialBunAt (U : Over (Spec (.of ℚ))) : Bun p Gm :=
  ⟨U, trivialTorsor Gm _⟩

/-- A morphism `j : U' → U` of test schemes induces `𝔾_m × (X ×_S j)` between the trivial
`GL₁`-bundles, exhibiting the one over `U'` as the base change of the one over `U`. -/
def gl1BunMap {U' U : Over (Spec (.of ℚ))} (j : U' ⟶ U) :
    Bun.Hom (trivialBunAt U') (trivialBunAt U) where
  base := j
  tot := Gm ◁ (Over.pullback p).map j
  isModHom := ⟨by
    change ((α_ Gm Gm _).inv ≫ μ ▷ _) ≫ Gm ◁ _ =
      Gm ◁ Gm ◁ _ ≫ (α_ Gm Gm _).inv ≫ μ ▷ _
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp
    · simp only [Category.assoc,
        whiskerLeft_fst, whiskerRight_fst]
      rw [← Category.assoc (Gm ◁ Gm ◁ _),
        associator_inv_naturality_right, Category.assoc,
        whiskerLeft_fst_assoc]⟩
  isPullback := by
    change IsPullback (Gm ◁ (Over.pullback p).map j) (snd Gm _) (snd Gm _)
      ((Over.pullback p).map j)
    -- a cone is determined by its `𝔾_m`-coordinate and its map to `X ×_S U'`
    refine ⟨⟨whiskerLeft_snd Gm ((Over.pullback p).map j)⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c => lift (c.fst ≫ fst _ _) c.snd) (fun c => ?_) (fun c => ?_)
      (fun c m hfst hsnd => ?_)⟩⟩
    · apply CartesianMonoidalCategory.hom_ext; swap
      · simp only [Category.assoc,
          whiskerLeft_snd, lift_snd_assoc]
        exact c.condition.symm
      · simp
    · exact lift_snd _ _
    · apply CartesianMonoidalCategory.hom_ext; swap
      · rw [lift_snd, ← hsnd]
      · rw [lift_fst, ← hfst, Category.assoc, whiskerLeft_fst]

lemma gl1BunMap_id (U : Over (Spec (.of ℚ))) :
    gl1BunMap (𝟙 U) =
      𝟙 (trivialBunAt U) := by
  refine Bun.Hom.ext rfl ?_
  have hid := (Over.pullback p).map_id U
  change Gm ◁ (Over.pullback p).map (𝟙 U) =
    𝟙 _
  rw [hid, whiskerLeft_id]

lemma gl1BunMap_comp {U₂ U₁ U₀ : Over (Spec (.of ℚ))}
    (j : U₂ ⟶ U₁) (i : U₁ ⟶ U₀) :
    gl1BunMap (j ≫ i) =
      CategoryStruct.comp (obj := Bun p Gm)
        (gl1BunMap j) (gl1BunMap i) := by
  refine Bun.Hom.ext rfl ?_
  have hcomp := (Over.pullback p).map_comp j i
  change Gm ◁ (Over.pullback p).map (j ≫ i) = Gm ◁ (Over.pullback p).map j ≫
    Gm ◁ (Over.pullback p).map i
  rw [hcomp, whiskerLeft_comp]

/-- Since the adjoint action is trivial, the Higgs field `φ_b = b ∘ pr₂` on the trivial bundle is
`𝒢`-equivariant for every `b`. -/
lemma gl1IsModHom (U : Over (Spec (.of ℚ)))
    (b : (Over.pullback p).obj U ⟶ gl1) :
    IsModHom Gm
      (snd Gm _ ≫ b :
        (trivialBunAt U).torsor.tot ⟶ gl1) := by
  have hsnd := trivial_smul_snd Gm ((Over.pullback p).obj U) =≫ b
  have hb := (Category.assoc _ _ _).symm.trans hsnd
  refine ⟨?_⟩
  refine hb.trans ?_
  exact (Category.assoc _ _ _).trans
    (whiskerLeft_snd _ _).symm

/-- The point `σ(b) = (𝒪, b)` of `M` over `U`: the trivial bundle with Higgs field `b`. -/
abbrev gl1Obj (U : Over (Spec (.of ℚ)))
    (b : (Over.pullback p).obj U ⟶ gl1) :
    HitchinModuli p Gm gl1 :=
  HitchinModuli.ofTorsor U
    (trivialTorsor Gm _)
    (snd Gm _ ≫ b)
    (gl1IsModHom U b)

/-- For `j : U' → U`, the morphism `σ(b ∘ (X ×_S j)) → σ(b)` of `M` given by base change. -/
def gl1Map {U' U : Over (Spec (.of ℚ))} (j : U' ⟶ U)
    (b : (Over.pullback p).obj U ⟶ gl1) :
    gl1Obj U' ((Over.pullback p).map j ≫ b) ⟶
      gl1Obj U b where
  toHom := gl1BunMap j
  comm := by
    change Gm ◁ (Over.pullback p).map j ≫ snd _ _ ≫ b =
      snd _ _ ≫ (Over.pullback p).map j ≫ b
    rw [whiskerLeft_snd_assoc]

/-- The Kostant–Hitchin section in the case of `GL₁`. Here `𝔠_D = 𝔤_D = 𝔸¹_X` and `W = 1`, and
`χ = id` is invariant because the adjoint action is trivial. A point `b ∈ A(U)` goes to the trivial
`GL₁`-bundle on `X ×_S U` equipped with the Higgs field `φ_b = b`, and a map `j : U' → U` goes to
the base change `𝔾_m × (X ×_S j)`. -/
def gl1Section :
    HitchinSection p Gm (𝟙 gl1)
      (by
        rw [Category.comp_id, Category.comp_id]
        rfl) where
  torsor _ _ := trivialTorsor Gm _
  field _ b := snd _ _ ≫ b
  isModHom U b := gl1IsModHom U b
  isHitchinImage _ _ :=
    (Category.comp_id _).symm
  map j b := gl1Map j b
  map_base _ _ := rfl
  map_id U b := by
    apply HitchinModuli.Hom.ext
    rw [toHom_eqToHom]
    have hid := gl1BunMap_id U
    refine hid.trans ?_
    exact (eqToHom_refl _ _).symm
  map_comp {U₂ _ U₀} j i b := by
    have absorb : ∀ (e : trivialBunAt U₂ = trivialBunAt U₂)
        (u : trivialBunAt U₂ ⟶ trivialBunAt U₀),
        u = eqToHom e ≫ u := by
      intro e u
      rw [eqToHom_refl, Category.id_comp]
    apply HitchinModuli.Hom.ext
    rw [toHom_eqToHom_comp]
    have hcomp := gl1BunMap_comp j i
    refine hcomp.trans ?_
    exact absorb _ _

/-- The closed point of `X = 𝔸¹_ℚ` where `t` vanishes. -/
def origin : X :=
  ⟨Ideal.span {Polynomial.X},
    (PrincipalIdealRing.isMaximal_of_irreducible
      Polynomial.irreducible_X).isPrime⟩

theorem isClosed_origin : IsClosed {origin} := by
  have maxl : (Ideal.span {(Polynomial.X : A)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 maxl

/-- The section `y ↦ (1, y)` of the trivial `GL₁`-bundle given by the unit of `𝔾_m`. -/
def unitSection :
    (Over.pullback p).obj trivialBun.base ⟶
      trivialBun.torsor.tot :=
  lift (toUnit _ ≫ η[Gm]) (𝟙 _)

lemma unitSection_proj :
    unitSection ≫ trivialBun.torsor.proj = 𝟙 _ :=
  lift_snd _ _

/-- With `v` the origin of `𝔸¹_ℚ`, the base point of `G_v`: the trivial `GL₁`-bundle, trivialized
over `(X - v) ×_S S = 𝔾_{m,ℚ}` by the restriction of its unit section. -/
def gvTriv :
    Bun.TrivializedAway p Gm origin isClosed_origin where
  toBun := trivialBun
  triv :=
    Scheme.Opens.ι _ ≫
      unitSection.left
  triv_proj := by
    rw [Category.assoc, ← Over.comp_left,
      unitSection_proj, Over.id_left,
      Category.comp_id]

/-- The coordinate ring `ℚ[t, t⁻¹]` of the punctured line `𝔸¹_ℚ - {0}`. -/
abbrev At :=
  Localization.Away (Polynomial.X : A)

/-- The `A`-algebra map `A[u, u⁻¹] → ℚ[t, t⁻¹]` with `u ↦ t`, that is, `t` viewed as a point of
`𝔾_m(𝔸¹_ℚ - {0})`. -/
def tAlg :
    LaurentPolynomial A →ₐ[A] At :=
  AddMonoidAlgebra.lift A At ℤ
    ((Units.coeHom At).comp
      (zpowersHom Atˣ
        (IsLocalization.Away.algebraMap_isUnit
          (Polynomial.X : A)).unit))

/-- `(X - 0) ×_S S` as an open subscheme of `X ×_S S`. -/
abbrev U0 : (Y0.left).Opens :=
  Bun.awayOpen p origin isClosed_origin
    trivialBun.base

/-- The image of `(X - 0) ×_S S` in `X` is contained in `D(t) = Spec ℚ[t, t⁻¹]`. -/
lemma range_subset_basicOpen :
    Set.range (U0.ι ≫ Y0.hom).base ⊆
      Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap A At))).base := by
  rintro _ ⟨u, rfl⟩
  change _ ∈ ((Spec.map
    (CommRingCat.ofHom (algebraMap A At))).opensRange : Set X)
  rw [Scheme.Hom.opensRange_localizationAway
    (R := .of A)]
  intro hmem
  change Polynomial.X ∈ (Y0.hom (U0.ι u)).asIdeal at hmem
  -- a prime containing `t` contains the maximal ideal `(t)`, hence is the origin
  have hu : Y0.hom (U0.ι u) = origin := by
    refine PrimeSpectrum.ext
      ((PrincipalIdealRing.isMaximal_of_irreducible
          Polynomial.irreducible_X).eq_of_le
        (Y0.hom (U0.ι u)).isPrime.ne_top ?_).symm
    exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hmem)
  exact u.2 hu

/-- The function `t` as a map `(X - 0) ×_S S → 𝔾_m`, factored through `Spec ℚ[t, t⁻¹]`. -/
def tOnU :
    U0.toScheme ⟶ Gm.left :=
  IsOpenImmersion.lift _ _ range_subset_basicOpen ≫
    Spec.map (CommRingCat.ofHom tAlg.toRingHom)

lemma tOnU_hom :
    tOnU ≫ Gm.hom =
      U0.ι ≫ Y0.hom := by
  have hring : CommRingCat.ofHom (algebraMap A (LaurentPolynomial A)) ≫
      CommRingCat.ofHom tAlg.toRingHom = CommRingCat.ofHom (algebraMap A At) := by
    refine CommRingCat.hom_ext (RingHom.ext fun coeff => ?_)
    exact tAlg.commutes coeff
  change (_ ≫ Spec.map _) ≫
    Spec.map _ = _
  rw [Category.assoc, ← Spec.map_comp, hring, IsOpenImmersion.lift_fac]

/-- The point of `G_v`, `v` the origin, given by the trivial `GL₁`-bundle on `𝔸¹_ℚ` and the section
`t` over `𝔸¹_ℚ - {0}`. Its glued line bundle is `𝒪(0)`, and it differs from the base point
`gvTriv`. -/
def gvT :
    Bun.TrivializedAway p Gm origin isClosed_origin where
  toBun := trivialBun
  triv :=
    (lift
      (Over.homMk tOnU tOnU_hom :
        Over.mk (U0.ι ≫ Y0.hom) ⟶ Gm)
      (Over.homMk U0.ι rfl :
        Over.mk (U0.ι ≫ Y0.hom) ⟶ Y0)).left
  triv_proj :=
    congrArg Over.Hom.left
      (lift_snd
        (Over.homMk tOnU tOnU_hom :
          Over.mk (U0.ι ≫ Y0.hom) ⟶ Gm)
        (Over.homMk U0.ι rfl :
          Over.mk (U0.ι ≫ Y0.hom) ⟶ Y0))

/-- The scalar `-1 ∈ 𝔾_m(X)` as an automorphism of the trivial `GL₁`-bundle over `𝟙_S`; on
`𝔾_m × X` it is right multiplication by `-1`. -/
def negOneBunHom :
    Bun.Hom trivialBun trivialBun where
  base := 𝟙 _
  tot := rightMul Y0 negOne
  isModHom :=
    isModHom_rightMul Y0 negOne
  isPullback := by
    haveI hiso : IsIso (rightMul Y0 negOne) :=
      isIso_rightMul Y0 negOne
    refine IsPullback.of_horiz_isIso
      (fst := rightMul Y0 negOne) ⟨?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact (rightMul_snd Y0 negOne).trans
      (Category.comp_id _).symm

/-- The map that `𝟙_S` induces on `(X - 0) ×_S S` is the identity. -/
lemma awayRes_id :
    Bun.awayRes p origin isClosed_origin (𝟙 trivialBun.base) =
      𝟙 _ := by
  rw [← cancel_mono (Scheme.Opens.ι _),
    Bun.awayRes_ι,
    CategoryTheory.Functor.map_id, Over.id_left,
    Category.id_comp, Category.comp_id]

/-- The trivial `GL₁`-bundle on `𝔸¹_ℚ` together with the section `-t` over `𝔸¹_ℚ - {0}`, obtained
by applying the scalar `-1` to the section `t` of `gvT`. -/
def gvNegT :
    Bun.TrivializedAway p Gm origin isClosed_origin where
  toBun := trivialBun
  triv :=
    gvT.triv ≫
      (rightMul Y0 negOne).left
  triv_proj := by
    have hleft : (rightMul Y0 negOne).left ≫ (snd Gm Y0).left = (snd Gm Y0).left :=
      (Over.comp_left _ _ _ _ _).symm.trans
        (congrArg Over.Hom.left
          (rightMul_snd Y0 negOne))
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (gvT.triv ≫ ·) hleft).trans gvT.triv_proj

/-- In `G_v`, `v` the origin of `𝔸¹_ℚ`, the isomorphism `(𝒪, t) ≅ (𝒪, -t)` over `𝟙_S`. It is the
scalar `-1 ∈ 𝔾_m(X)` acting on the trivial `GL₁`-bundle, which takes the section `t` over
`𝔸¹_ℚ - {0}` to `-t`; the line bundle glued from either point is `𝒪(0)`. -/
def gvNegOne :
    Bun.TrivializedAway.Hom gvT gvNegT where
  toHom := negOneBunHom
  triv_comm := by
    change gvT.triv ≫
        (rightMul Y0 negOne).left =
      Bun.awayRes p origin isClosed_origin
          (𝟙 trivialBun.base) ≫
        gvT.triv ≫ (rightMul Y0 negOne).left
    rw [awayRes_id, Category.id_comp]
    rfl

end NT.Witnesses.AlgebraicGeometry.Hitchin.Base
