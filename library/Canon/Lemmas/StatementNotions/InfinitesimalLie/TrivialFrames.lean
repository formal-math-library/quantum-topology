/-
Trivial bundles of rank two on all test schemes, as a category over the test schemes.
-/
import Canon.ClassicalLanglands.Deformation
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.GlobalPoints
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The category of trivial bundles of rank two

An object is a test scheme over a field and a map is a map of test schemes with an invertible two
by two matrix of functions.  The trivial bundle on the point has a trivial deformation over the
dual numbers whose infinitesimal automorphisms include the matrices `1 + ε A`.

## Main definitions

* `StatementNotions.InfinitesimalLieSanity.forgetFrame`: the category over test schemes.
* `StatementNotions.InfinitesimalLieSanity.moving`: the automorphism `1 + ε A`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace StatementNotions.InfinitesimalLieSanity

variable {k : Type u} [Field k]

open scoped Matrix

variable (k) in
/-- A test scheme, standing for the trivial bundle of rank two on it. -/
structure Frame where
  /-- The test scheme. -/
  base : Over (Spec (CommRingCat.of k))

/-- An invertible two by two matrix of functions on a test scheme. -/
abbrev Gauge (S : Over (Spec (CommRingCat.of k))) :=
  (Matrix (Fin 2) (Fin 2) (globalFunctions S))ˣ

/-- The inverse image of a matrix of functions. -/
def pull {S S' : Over (Spec (CommRingCat.of k))} (f : S' ⟶ S) : Gauge S →* Gauge S' :=
  Units.map (globalMap f).toRingHom.mapMatrix.toMonoidHom

theorem pull_id {S : Over (Spec (CommRingCat.of k))} (g : Gauge S) : pull (𝟙 S) g = g :=
  Units.ext (Matrix.ext fun _ _ => globalMap_id _)

theorem pull_comp {S S' S'' : Over (Spec (CommRingCat.of k))} (f : S'' ⟶ S') (f' : S' ⟶ S)
    (g : Gauge S) : pull (f ≫ f') g = pull f (pull f' g) :=
  Units.ext (Matrix.ext fun _ _ => globalMap_comp f f' _)

/-- A map of trivial bundles of rank two: a map of test schemes and a matrix. -/
@[ext]
structure Frame.Hom (a b : Frame k) where
  /-- The map of test schemes. -/
  base : a.base ⟶ b.base
  /-- The matrix. -/
  mat : Gauge a.base

instance : Category (Frame k) where
  Hom := Frame.Hom
  id a := ⟨𝟙 _, 1⟩
  comp f g := ⟨f.base ≫ g.base, pull f.base g.mat * f.mat⟩
  id_comp f := Frame.Hom.ext (Category.id_comp _) (by simp [pull_id])
  comp_id f := Frame.Hom.ext (Category.comp_id _) (by simp)
  assoc f g h := Frame.Hom.ext (Category.assoc _ _ _) (by simp [pull_comp, mul_assoc])

@[simp]
theorem id_base (a : Frame k) : Frame.Hom.base (𝟙 a) = 𝟙 a.base := rfl

@[simp]
theorem id_mat (a : Frame k) : Frame.Hom.mat (𝟙 a) = 1 := rfl

@[simp]
theorem comp_base {a b c : Frame k} (f : a ⟶ b) (g : b ⟶ c) :
    Frame.Hom.base (f ≫ g) = f.base ≫ g.base := rfl

@[simp]
theorem comp_mat {a b c : Frame k} (f : a ⟶ b) (g : b ⟶ c) :
    Frame.Hom.mat (f ≫ g) = pull f.base g.mat * f.mat := rfl

/-- The matrix identity of a commuting square over an automorphism of the test scheme that is the
identity. -/
theorem square_mat {a b : Frame k} {α : a ⟶ a} {φ : a ⟶ b} {σ : b ⟶ b} (hα : α.base = 𝟙 _)
    (h : α ≫ φ = φ ≫ σ) : φ.mat * α.mat = pull φ.base σ.mat * φ.mat := by
  have h' := congrArg Frame.Hom.mat h
  rwa [comp_mat, comp_mat, hα, pull_id] at h'

variable (k) in
/-- The projection to test schemes. -/
def forgetFrame : Frame k ⥤ Over (Spec (CommRingCat.of k)) where
  obj a := a.base
  map f := f.base

/-- A map lying over `f` has base `f`. -/
theorem base_eq {a b : Frame k} {f : a.base ⟶ b.base} {φ : a ⟶ b}
    (h : (forgetFrame k).IsHomLift f φ) : φ.base = f :=
  (((@IsHomLift.fac _ _ _ _ (forgetFrame k) _ _ _ _ f φ h)).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- Every map of trivial bundles is cartesian. -/
theorem isStronglyCartesian {a b : Frame k} (φ : a ⟶ b) :
    (forgetFrame k).IsStronglyCartesian φ.base φ where
  toIsHomLift := IsHomLift.map (forgetFrame k) φ
  universal_property' := by
    intro a' (g : a'.base ⟶ a.base) ψ hψ
    have hb : ψ.base = g ≫ φ.base := base_eq hψ
    refine ⟨⟨g, (pull g φ.mat)⁻¹ * ψ.mat⟩, ⟨IsHomLift.map (forgetFrame k)
      (⟨g, (pull g φ.mat)⁻¹ * ψ.mat⟩ : a' ⟶ a), Frame.Hom.ext hb.symm (by simp)⟩, ?_⟩
    rintro χ ⟨hχ, rfl⟩
    exact Frame.Hom.ext (base_eq hχ) (by simp [base_eq hχ])

variable (k) in
/-- The trivial deformation of the trivial bundle of rank two on the point. -/
def trivialFrames :
    TrivialDeformation (M := k) (forgetFrame k) (⟨pointBase k⟩ : Frame k) where
  obj := ⟨squareZeroBase k k⟩
  incl := ⟨squareZeroPoint k k, 1⟩
  isStronglyCartesian := isStronglyCartesian (⟨squareZeroPoint k k, 1⟩ :
    (⟨pointBase k⟩ : Frame k) ⟶ ⟨squareZeroBase k k⟩)
  retraction := ⟨squareZeroToPoint k k, 1⟩
  retraction_isStronglyCartesian := isStronglyCartesian (⟨squareZeroToPoint k k, 1⟩ :
    (⟨squareZeroBase k k⟩ : Frame k) ⟶ ⟨pointBase k⟩)
  incl_retraction := Frame.Hom.ext (Over.mkIdTerminal.hom_ext _ _) (by simp)

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The global functions of an affine scheme are its ring. -/
theorem bijective_toSpecSections : Function.Bijective (toSpecSections (k := k) R) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom, fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id
  · exact congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id

/-- Inverse images of functions of affine schemes are given by the map of rings. -/
theorem globalMap_spec (f : R →ₐ[k] R')
    (φ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R'))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))
    (hφ : φ.left = Spec.map (CommRingCat.ofHom f.toRingHom)) (x : R) :
    globalMap φ (toSpecSections R x) = toSpecSections R' (f x) := by
  refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom x)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom))).symm
  show (φ.left.appLE ⊤ ⊤ le_top).hom _ =
    (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop.hom _
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, hφ]
  rfl

/-- A scalar in the algebra of pairs of dual numbers. -/
theorem algebraMap_pair (c : k) :
    algebraMap k (DualNumber (DualNumber k)) c = TrivSqZeroExt.inl (TrivSqZeroExt.inl c) :=
  rfl

/-- The matrix `1 + ε A` over the dual numbers. -/
def onePlus (A : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 2) (Fin 2) (DualNumber k) :=
  1 + A.map TrivSqZeroExt.inr

theorem onePlus_mul (A B : Matrix (Fin 2) (Fin 2) k) :
    onePlus A * onePlus B = onePlus (A + B) := by
  have h : A.map TrivSqZeroExt.inr * B.map TrivSqZeroExt.inr =
      (0 : Matrix (Fin 2) (Fin 2) (DualNumber k)) := by
    ext i j <;> simp [Matrix.mul_apply]
  have h' : (A + B).map TrivSqZeroExt.inr =
      (A.map TrivSqZeroExt.inr + B.map TrivSqZeroExt.inr : Matrix (Fin 2) (Fin 2) (DualNumber k)) :=
    Matrix.map_add _ (fun a b => TrivSqZeroExt.inr_add k a b) A B
  simp only [onePlus, add_mul, mul_add, one_mul, mul_one, h, h']
  abel

theorem onePlus_zero : onePlus (0 : Matrix (Fin 2) (Fin 2) k) = 1 := by
  simp [onePlus]

/-- The matrix `1 + ε A` as a unit. -/
def onePlusUnit (A : Matrix (Fin 2) (Fin 2) k) : (Matrix (Fin 2) (Fin 2) (DualNumber k))ˣ :=
  ⟨onePlus A, onePlus (-A), by rw [onePlus_mul, add_neg_cancel, onePlus_zero],
    by rw [onePlus_mul, neg_add_cancel, onePlus_zero]⟩

/-- A matrix over a ring as a matrix of functions on its spectrum. -/
def toGauge : (Matrix (Fin 2) (Fin 2) R)ˣ →*
    Gauge (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))) :=
  Units.map (toSpecSections (k := k) R).toRingHom.mapMatrix.toMonoidHom

theorem toGauge_injective : Function.Injective (toGauge (k := k) (R := R)) :=
  Units.map_injective (Function.Injective.of_comp (f := id)
    (fun _ _ h => Matrix.ext fun i j => bijective_toSpecSections.1 (congrFun (congrFun h i) j)))

/-- Inverse images of matrices of functions are given by the map of rings. -/
theorem pull_toGauge (f : R →ₐ[k] R')
    (φ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R'))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))
    (hφ : φ.left = Spec.map (CommRingCat.ofHom f.toRingHom))
    (g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    pull φ (toGauge g) = toGauge (Units.map f.toRingHom.mapMatrix.toMonoidHom g) :=
  Units.ext (Matrix.ext fun _ _ => globalMap_spec f φ hφ _)

/-- The automorphism of a trivial bundle given by a matrix of functions. -/
def gaugeAut {S : Over (Spec (CommRingCat.of k))} (g : Gauge S) : Aut (⟨S⟩ : Frame k) where
  hom := ⟨𝟙 _, g⟩
  inv := ⟨𝟙 _, g⁻¹⟩
  hom_inv_id := Frame.Hom.ext (Category.id_comp _)
    ((congrArg (· * g) (pull_id g⁻¹)).trans (inv_mul_cancel g))
  inv_hom_id := Frame.Hom.ext (Category.id_comp _)
    ((congrArg (· * g⁻¹) (pull_id g)).trans (mul_inv_cancel g))

/-- The matrix of an automorphism given by a matrix. -/
@[simp]
theorem gaugeAut_mat {S : Over (Spec (CommRingCat.of k))} (g : Gauge S) :
    (gaugeAut g).hom.mat = g :=
  rfl

/-- The base of an automorphism given by a matrix is the identity. -/
@[simp]
theorem gaugeAut_base {S : Over (Spec (CommRingCat.of k))} (g : Gauge S) :
    (gaugeAut g).hom.base = 𝟙 S :=
  rfl

theorem gaugeAut_mem (A : Matrix (Fin 2) (Fin 2) k) :
    gaugeAut (S := squareZeroBase k k) (toGauge (onePlusUnit A)) ∈
      (trivialFrames k).toDeformation.infinitesimalAut := by
  refine ⟨IsHomLift.map (forgetFrame k) (gaugeAut (S := squareZeroBase k k)
    (toGauge (onePlusUnit A))).hom, Frame.Hom.ext (Category.comp_id _) ?_⟩
  refine (mul_one _).trans (Units.ext (Matrix.ext fun i j => ?_))
  show globalMap (squareZeroPoint k k) (toSpecSections (DualNumber k) (onePlus A i j)) = _
  have h1 : globalMap (squareZeroPoint k k) (toSpecSections (DualNumber k) (onePlus A i j)) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (TrivSqZeroExt.fst (onePlus A i j)) := by
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom (onePlus A i j))
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))).symm
    show ((squareZeroPoint k k).left.appLE ⊤ ⊤ le_top).hom _ = _
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [h1]
  by_cases h : i = j <;> simp [onePlus, trivialFrames, h] <;> rfl

/-- The automorphism `1 + ε A` of the trivial deformation. -/
def moving (A : Matrix (Fin 2) (Fin 2) k) :
    (trivialFrames k).toDeformation.infinitesimalAut :=
  ⟨gaugeAut (S := squareZeroBase k k) (toGauge (onePlusUnit A)), gaugeAut_mem A⟩

theorem moving_mat (A : Matrix (Fin 2) (Fin 2) k) :
    ((moving A).1.hom.mat : Gauge (squareZeroBase k k)) =
      toGauge (R := DualNumber k) (onePlusUnit A) :=
  rfl

theorem moving_injective : Function.Injective (moving (k := k)) := by
  intro A B h
  have h1 : onePlusUnit A = onePlusUnit B := toGauge_injective
    ((moving_mat A).symm.trans ((congrArg (fun σ => Frame.Hom.mat σ.1.hom) h).trans (moving_mat B)))
  refine Matrix.ext fun i j => ?_
  simpa [onePlusUnit, onePlus, Matrix.one_apply] using
    congrArg (fun x : (Matrix (Fin 2) (Fin 2) (DualNumber k))ˣ =>
      TrivSqZeroExt.snd ((x : Matrix (Fin 2) (Fin 2) (DualNumber k)) i j)) h1

/-- The map of rings of a point of the pairs of dual numbers. -/
abbrev pairHom (x : DualNumber (DualNumber k)) (hx : x * x = 0) :
    DualNumber k →ₐ[k] DualNumber (DualNumber k) :=
  DualNumber.lift ⟨(Algebra.ofId k _, x), hx, fun a => (Algebra.commutes a x).symm⟩

/-- A matrix `1 + ε A` at `x`. -/
def atPair (x : DualNumber (DualNumber k)) (hx : x * x = 0) (A : Matrix (Fin 2) (Fin 2) k) :
    (Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber k)))ˣ :=
  Units.map (pairHom x hx).toRingHom.mapMatrix.toMonoidHom (onePlusUnit A)

theorem coe_atPair (x : DualNumber (DualNumber k)) (hx : x * x = 0)
    (A : Matrix (Fin 2) (Fin 2) k) :
    ((atPair x hx A : (Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber k)))ˣ) :
      Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber k))) =
      1 + x • A.map (algebraMap k (DualNumber (DualNumber k))) := by
  refine Matrix.ext fun i j => ?_
  show pairHom x hx (onePlus A i j) = _
  by_cases h : i = j <;>
    simp [pairHom, onePlus, h, DualNumber.lift_apply_apply, mul_comm x,
      Algebra.smul_def, algebraMap_pair, TrivSqZeroExt.algebraMap_eq_inl]

/-- Conjugates of a commutator. -/
theorem conj_commutator {G : Type*} [Group G] {r a b c x y z : G} (ha : r * a = x * r)
    (hb : r * b = y * r) (hc : r * c = z * r) (h : a * b * a⁻¹ * b⁻¹ = c) :
    x * y * x⁻¹ * y⁻¹ = z := by
  rw [eq_inv_mul_iff_mul_eq.2 ha, eq_inv_mul_iff_mul_eq.2 hb, eq_inv_mul_iff_mul_eq.2 hc] at h
  calc x * y * x⁻¹ * y⁻¹ = r * (r⁻¹ * (x * r) * (r⁻¹ * (y * r)) * (r⁻¹ * (x * r))⁻¹ *
        (r⁻¹ * (y * r))⁻¹) * r⁻¹ := by group
    _ = z := by rw [h]; group

/-- Automorphisms over the identity of the test scheme multiply as their matrices do. -/
theorem mat_mul {a : Frame k} (α β : Aut a) (hb : β.hom.base = 𝟙 _) :
    (α * β).hom.mat = α.hom.mat * β.hom.mat := by
  show pull β.hom.base α.hom.mat * β.hom.mat = _
  rw [hb, pull_id]

/-- The matrices of a commutator of lifts to any test scheme are the pulled back matrices. -/
theorem commutator_of_lifts {S : Over (Spec (CommRingCat.of k))} {r₀ : S ⟶ pointBase k}
    {π₁ π₂ π₃ : S ⟶ squareZeroBase k k}
    (σ σ' τ : (trivialFrames k).toDeformation.infinitesimalAut) {D : Frame k}
    {r : D ⟶ (⟨pointBase k⟩ : Frame k)} {φ φ' φ'' : D ⟶ (trivialFrames k).obj} {a b c : Aut D}
    (hr : (forgetFrame k).IsStronglyCartesian r₀ r)
    (hφ : (forgetFrame k).IsHomLift π₁ φ) (hφ' : (forgetFrame k).IsHomLift π₂ φ')
    (hφ'' : (forgetFrame k).IsHomLift π₃ φ'') (e₁ : φ ≫ (trivialFrames k).retraction = r)
    (e₂ : φ' ≫ (trivialFrames k).retraction = r) (e₃ : φ'' ≫ (trivialFrames k).retraction = r)
    (ha : (forgetFrame k).IsHomLift (𝟙 S) a.hom) (hea : a.hom ≫ φ = φ ≫ σ.1.hom)
    (hb : (forgetFrame k).IsHomLift (𝟙 S) b.hom) (heb : b.hom ≫ φ' = φ' ≫ σ'.1.hom)
    (hc : (forgetFrame k).IsHomLift (𝟙 S) c.hom) (hec : c.hom ≫ φ'' = φ'' ≫ τ.1.hom)
    (he : a * b * a⁻¹ * b⁻¹ = c) :
    pull π₁ (σ.1.hom.mat : Gauge (squareZeroBase k k)) *
          pull π₂ (σ'.1.hom.mat : Gauge (squareZeroBase k k)) *
          (pull π₁ (σ.1.hom.mat : Gauge (squareZeroBase k k)))⁻¹ *
          (pull π₂ (σ'.1.hom.mat : Gauge (squareZeroBase k k)))⁻¹ =
        pull π₃ (τ.1.hom.mat : Gauge (squareZeroBase k k)) := by
  obtain ⟨S'⟩ := D
  have hS : S' = S :=
    @IsHomLift.domain_eq _ _ _ _ (forgetFrame k) _ _ _ _ _ r hr.toIsHomLift
  subst hS
  obtain ⟨φb, g⟩ := φ
  obtain ⟨φb', g'⟩ := φ'
  obtain ⟨φb'', g''⟩ := φ''
  have hb₁ : φb = _ := base_eq hφ
  have hb₂ : φb' = _ := base_eq hφ'
  have hb₃ : φb'' = _ := base_eq hφ''
  subst hb₁ hb₂ hb₃
  have h₁ : g = r.mat := by simpa [trivialFrames] using congrArg Frame.Hom.mat e₁
  have h₂ : g' = r.mat := by simpa [trivialFrames] using congrArg Frame.Hom.mat e₂
  have h₃ : g'' = r.mat := by simpa [trivialFrames] using congrArg Frame.Hom.mat e₃
  subst h₁ h₂ h₃
  have k₁ := square_mat (base_eq ha) hea
  have k₂ := square_mat (base_eq hb) heb
  have k₃ := square_mat (base_eq hc) hec
  have h' : a * b = c * (b * a) := by rw [← he]; group
  have h'' : a.hom.mat * b.hom.mat = c.hom.mat * (b.hom.mat * a.hom.mat) := by
    rw [← mat_mul a b (base_eq hb), ← mat_mul b a (base_eq ha),
      ← mat_mul c (b * a) (by
        show a.hom.base ≫ b.hom.base = _
        rw [base_eq ha, base_eq hb, Category.id_comp]), h']
  have h3 : a.hom.mat * b.hom.mat * a.hom.mat⁻¹ * b.hom.mat⁻¹ = c.hom.mat := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
    exact h''
  exact conj_commutator k₁ k₂ k₃ h3

end StatementNotions.InfinitesimalLieSanity

end
