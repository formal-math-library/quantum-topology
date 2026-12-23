import Canon.Models.VerlindeLevelTwo.Skeletal
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open CategoryTheory MonoidalCategory Limits Matrix

namespace VerlindeLevelTwo.Skeletal

variable {n : ℕ} {T : MonoidalTable n}

section TensorLinear

variable {X X' Y Y' : Obj T}

/-- `tM` is additive on the right. -/
theorem tM_add_right (M : Matrix X.B X'.B ℂ) (N N' : Matrix Y.B Y'.B ℂ) :
    tM M (N + N') = tM M N + tM M N' := by
  ext p q
  simp only [tM, Matrix.add_apply]
  split_ifs <;> ring

/-- `tM` is additive on the left. -/
theorem tM_add_left (M M' : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) :
    tM (M + M') N = tM M N + tM M' N := by
  ext p q
  simp only [tM, Matrix.add_apply]
  split_ifs <;> ring

/-- `tM` vanishes on the right zero. -/
theorem tM_zero_right (M : Matrix X.B X'.B ℂ) : tM M (0 : Matrix Y.B Y'.B ℂ) = 0 := by
  ext p q
  simp only [tM, Matrix.zero_apply, mul_zero, ite_self]

/-- `tM` vanishes on the left zero. -/
theorem tM_zero_left (N : Matrix Y.B Y'.B ℂ) : tM (0 : Matrix X.B X'.B ℂ) N = 0 := by
  ext p q
  simp only [tM, Matrix.zero_apply, zero_mul, ite_self]

/-- `tM` is `ℂ`-linear on the right. -/
theorem tM_smul_right (M : Matrix X.B X'.B ℂ) (r : ℂ) (N : Matrix Y.B Y'.B ℂ) :
    tM M (r • N) = r • tM M N := by
  ext p q
  simp only [tM, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `tM` is `ℂ`-linear on the left. -/
theorem tM_smul_left (r : ℂ) (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) :
    tM (r • M) N = r • tM M N := by
  ext p q
  simp only [tM, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end TensorLinear

/-- `⊗` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (Obj T) where
  whiskerLeft_zero {X _ _} := HomM.ext' (tM_zero_right (idM X))
  zero_whiskerRight {X _ _} := HomM.ext' (tM_zero_left (idM X))
  whiskerLeft_add {X _ _} f g := HomM.ext' (tM_add_right (idM X) (HomM.m f) (HomM.m g))
  add_whiskerRight {X _ _} f g := HomM.ext' (tM_add_left (HomM.m f) (HomM.m g) (idM X))

/-- `⊗` is `ℂ`-bilinear. -/
instance monoidalLinear : MonoidalLinear ℂ (Obj T) where
  whiskerLeft_smul X _ _ r f := HomM.ext' (tM_smul_right (idM X) r (HomM.m f))
  smul_whiskerRight r _ _ f X := HomM.ext' (tM_smul_left r (HomM.m f) (idM X))

/-- A simple object has a genuine basis vector. -/
theorem exists_ok_of_simple (X : Obj T) [Simple X] : ∃ x, X.ok x = true := by
  by_contra h
  refine id_nonzero X (hom_ext' (Matrix.ext fun x x' => ?_))
  rw [id_val, idM_apply, if_neg fun h' => h ⟨x, h'.2⟩]
  rfl

/-- The inclusion of a genuine basis vector `x` of charge `ch x`. -/
def incl (X : Obj T) (x : X.B) (hx : X.ok x = true) : sObj T (X.ch x) ⟶ X :=
  mkH (fun _ y => if y = x then 1 else 0) (fun _ y h => by
    by_cases hy : y = x
    · subst hy
      exact ⟨rfl, hx, rfl⟩
    · exact absurd (if_neg hy) h)

/-- Entries of the inclusion of a genuine basis vector. -/
theorem incl_apply (X : Obj T) (x : X.B) (hx : X.ok x = true) (u : Unit) (y : X.B) :
    HomM.m (incl X x hx) u y = if y = x then 1 else 0 := rfl

/-- The inclusion of a genuine basis vector is a monomorphism. -/
instance incl_mono (X : Obj T) (x : X.B) (hx : X.ok x = true) : Mono (incl X x hx) where
  right_cancellation {Z} g h w := hom_ext' (Matrix.ext fun z u => by
    have key := congrArg (fun k : Z ⟶ X => HomM.m k z x) w
    simp only [comp_val, Matrix.mul_apply, Fintype.sum_unique, incl_apply, if_true,
      mul_one] at key
    cases u
    exact key)

/-- The inclusion of a genuine basis vector is nonzero. -/
theorem incl_ne_zero (X : Obj T) (x : X.B) (hx : X.ok x = true) : incl X x hx ≠ 0 := fun h => by
  have key := congrArg (fun k : sObj T (X.ch x) ⟶ X => HomM.m k () x) h
  simp only [incl_apply, zero_val, Matrix.zero_apply] at key
  exact one_ne_zero key

/-- Every simple object is isomorphic to a charge object. -/
theorem exists_iso_sObj (X : Obj T) [Simple X] : ∃ a, Nonempty (X ≅ sObj T a) := by
  obtain ⟨x, hx⟩ := exists_ok_of_simple X
  have : IsIso (incl X x hx) :=
    (Simple.mono_isIso_iff_nonzero (incl X x hx)).mpr (incl_ne_zero X x hx)
  exact ⟨X.ch x, ⟨(asIso (incl X x hx)).symm⟩⟩

/-- The genuine basis vectors of charge `a`. -/
abbrev Bs (X : Obj T) (a : Fin (n + 1)) : Type := {x : X.B // X.ok x = true ∧ X.ch x = a}

/-- The block of charge `a` of a matrix. -/
def blk {X Y : Obj T} (M : Matrix X.B Y.B ℂ) (a : Fin (n + 1)) : Matrix (Bs X a) (Bs Y a) ℂ :=
  fun x y => M x.1 y.1

/-- Blocks of products are products of blocks (for a supported left factor). -/
theorem blk_mul {X Y Z : Obj T} {M : Matrix X.B Y.B ℂ} (N : Matrix Y.B Z.B ℂ) (hM : MSupp M)
    (a : Fin (n + 1)) : blk (M * N) a = blk M a * blk N a := by
  ext x z
  simp only [blk, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => Y.ok y = true ∧ Y.ch y = a)]
  have h0 : ∑ y : {y // ¬(Y.ok y = true ∧ Y.ch y = a)}, M x.1 y.1 * N y.1 z.1 = 0 :=
    Finset.sum_eq_zero fun y _ => by
      by_contra h
      obtain ⟨-, h2, h3⟩ := hM x.1 y.1 (left_ne_zero_of_mul h)
      exact y.2 ⟨h2, h3.symm.trans x.2.2⟩
  rw [h0, add_zero]

/-- The block of the identity projector is the identity matrix. -/
theorem blk_idM (X : Obj T) (a : Fin (n + 1)) : blk (idM X) a = 1 := by
  ext x x'
  rw [blk, idM_apply, Matrix.one_apply]
  by_cases h : x = x'
  · rw [if_pos ⟨congrArg Subtype.val h, x.2.1⟩, if_pos h]
  · rw [if_neg fun h' => h (Subtype.ext h'.1), if_neg h]

/-- The block functor: charge `a` goes to the row vectors on the genuine vectors of charge `a`. -/
def blkF : Obj T ⥤ (Fin (n + 1) → FGModuleCat.{0} ℂ) where
  obj X a := FGModuleCat.of ℂ (Bs X a → ℂ)
  map f a := FGModuleCat.ofHom (Matrix.vecMulLinear (blk (HomM.m f) a))
  map_id X := funext fun a => FGModuleCat.hom_ext (LinearMap.ext fun v => by
    show v ᵥ* blk (idM X) a = v
    rw [blk_idM, Matrix.vecMul_one])
  map_comp f g := funext fun a => FGModuleCat.hom_ext (LinearMap.ext fun v => by
    show v ᵥ* blk (HomM.m f * HomM.m g) a = (v ᵥ* blk (HomM.m f) a) ᵥ* blk (HomM.m g) a
    rw [blk_mul _ (HomM.supp f), Matrix.vecMul_vecMul])

/-- The block functor on a basis row vector reads off an entry. -/
theorem blkF_single {X Y : Obj T} (f : X ⟶ Y) (a : Fin (n + 1)) (x : Bs X a) (y : Bs Y a) :
    ((blkF.map f a).hom.hom (Pi.single x 1)) y = HomM.m f x.1 y.1 := by
  show (Pi.single x 1 ᵥ* blk (HomM.m f) a) y = _
  rw [Matrix.single_one_vecMul]
  rfl

/-- The block functor is faithful. -/
instance blkF_faithful : (blkF (T := T)).Faithful where
  map_injective {X Y} {f g} h := hom_ext' (Matrix.ext fun x y => by
    by_cases hs : X.ok x = true ∧ Y.ok y = true ∧ X.ch x = Y.ch y
    · have key := congrArg (fun k : blkF.obj X ⟶ blkF.obj Y =>
        ((k (X.ch x)).hom.hom (Pi.single (⟨x, hs.1, rfl⟩ : Bs X (X.ch x)) 1))
          (⟨y, hs.2.1, hs.2.2.symm⟩ : Bs Y (X.ch x))) h
      exact (blkF_single f _ _ _).symm.trans (key.trans (blkF_single g _ _ _))
    · have hf : HomM.m f x y = 0 := by
        by_contra h0
        exact hs (HomM.supp f x y h0)
      have hg : HomM.m g x y = 0 := by
        by_contra h0
        exact hs (HomM.supp g x y h0)
      rw [hf, hg])

/-- The matrix of a family of linear maps on the blocks. -/
def unblk {X Y : Obj T} (φ : blkF.obj X ⟶ blkF.obj Y) : Matrix X.B Y.B ℂ := fun x y =>
  if h : X.ok x = true ∧ Y.ok y = true ∧ X.ch x = Y.ch y then
    (φ (X.ch x)).hom.hom (Pi.single (⟨x, h.1, rfl⟩ : Bs X (X.ch x)) 1)
      (⟨y, h.2.1, h.2.2.symm⟩ : Bs Y (X.ch x))
  else 0

/-- The matrix of a family of linear maps is supported. -/
theorem unblk_supp {X Y : Obj T} (φ : blkF.obj X ⟶ blkF.obj Y) : MSupp (unblk φ) :=
  fun x y h => by
    by_contra hs
    exact h (dif_neg hs)

/-- The block functor is full. -/
instance blkF_full : (blkF (T := T)).Full where
  map_surjective {X Y} φ := ⟨mkH (unblk φ) (unblk_supp φ), funext fun a =>
    FGModuleCat.hom_ext ((Pi.basisFun ℂ (Bs X a)).ext fun x => funext fun y => by
      rw [Pi.basisFun_apply]
      show (Pi.single x 1 ᵥ* blk (unblk φ) a) y = (φ a).hom.hom (Pi.single x 1) y
      rw [Matrix.single_one_vecMul]
      obtain ⟨x, hx, rfl⟩ := x
      show unblk φ x y.1 = _
      rw [unblk, dif_pos ⟨hx, y.2.1, y.2.2.symm⟩])⟩

/-- The object with `d a` genuine basis vectors of charge `a`. -/
def ofDims (d : Fin (n + 1) → ℕ) : Obj T := ⟨Σ a, Fin (d a), Sigma.fst, fun _ => true⟩

/-- The genuine vectors of charge `a` of `ofDims d` are `Fin (d a)`. -/
def ofDimsEquiv (d : Fin (n + 1) → ℕ) (a : Fin (n + 1)) :
    Fin (d a) ≃ Bs (ofDims (T := T) d) a where
  toFun i := ⟨⟨a, i⟩, rfl, rfl⟩
  invFun p := cast (congrArg (fun c => Fin (d c)) p.2.2) p.1.2
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨c, i⟩, h1, h2⟩ := p
    subst h2
    rfl

/-- The block functor is essentially surjective (a basis of each block is chosen: a Prop). -/
instance blkF_essSurj : (blkF (T := T)).EssSurj where
  mem_essImage Y := by
    let d : Fin (n + 1) → ℕ := fun a => Module.finrank ℂ (Y a)
    let e : ∀ a, (Bs (ofDims (T := T) d) a → ℂ) ≃ₗ[ℂ] Y a := fun a =>
      ((Module.finBasis ℂ (Y a)).reindex (ofDimsEquiv d a)).equivFun.symm
    exact ⟨ofDims d, ⟨{ hom := fun a => (e a).toFGModuleCatIso.hom
                        inv := fun a => (e a).toFGModuleCatIso.inv
                        hom_inv_id := funext fun a => (e a).toFGModuleCatIso.hom_inv_id
                        inv_hom_id := funext fun a => (e a).toFGModuleCatIso.inv_hom_id }⟩⟩

/-- The block functor is an equivalence (a Prop). -/
instance blkF_isEquivalence : (blkF (T := T)).IsEquivalence where

/-- The block functor into functors on the discrete labels. -/
abbrev blkD : Obj T ⥤ (Discrete (Fin (n + 1)) ⥤ FGModuleCat.{0} ℂ) :=
  blkF ⋙ (piEquivalenceFunctorDiscrete (Fin (n + 1)) (FGModuleCat.{0} ℂ)).functor

/-- Finite products exist (through the equivalence `blkD`). -/
theorem hasFiniteProducts : HasFiniteProducts (Obj T) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence blkD⟩

/-- The five Props of `AbelianLaws`, on `Obj T`'s own preadditive structure. The abelian structure
of `abelianOfEquivalence` is used only inside this proof. -/
theorem abelian_props : IsNormalMonoCategory (Obj T) ∧ IsNormalEpiCategory (Obj T) ∧
    HasFiniteProducts (Obj T) ∧ HasKernels (Obj T) ∧ HasCokernels (Obj T) := by
  have := hasFiniteProducts (T := T)
  let A : Abelian (Obj T) := abelianOfEquivalence blkD
  exact ⟨A.toIsNormalMonoCategory, A.toIsNormalEpiCategory, hasFiniteProducts, A.has_kernels,
    A.has_cokernels⟩

end VerlindeLevelTwo.Skeletal
