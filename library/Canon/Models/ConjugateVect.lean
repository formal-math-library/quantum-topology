import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

namespace Canon.Models.ConjugateVect

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- Complex conjugation `ℂ →+* ℂ`. -/
noncomputable abbrev conjR : ℂ →+* ℂ := starRingEnd ℂ

/-- The complex conjugation functor on complex vector spaces: restriction of scalars along
complex conjugation. -/
noncomputable abbrev conjF : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ := ModuleCat.restrictScalars conjR

/-- Conjugating twice is the identity ring map. -/
theorem conjR_comp_conjR : RingHom.id ℂ = conjR.comp conjR := by
  ext z
  simp only [RingHom.id_apply, RingHomCompTriple.comp_eq]

/-- The canonical identification `V ≅ conj (conj V)`, the identity on underlying sets. -/
noncomputable def conjEta : 𝟭 (ModuleCat.{0} ℂ) ≅ conjF ⋙ conjF :=
  (ModuleCat.restrictScalarsId ℂ).symm ≪≫
    ModuleCat.restrictScalarsComp' conjR conjR (RingHom.id ℂ) conjR_comp_conjR

/-- `conjEta` is the identity on underlying sets. -/
theorem conjEta_hom_apply (V : ModuleCat.{0} ℂ) (v : V) : conjEta.hom.app V v = v := rfl

/-- The coherence of an involution for `(conjF, conjEta)`: `conjF (η_V) = η_{conjF V}`. -/
theorem conjF_map_conjEta (V : ModuleCat.{0} ℂ) :
    conjF.map (conjEta.hom.app V) = conjEta.hom.app (conjF.obj V) := rfl

/-- Scalar multiplication in the conjugate space is multiplication by the conjugate scalar. -/
theorem conjF_smul (V : ModuleCat.{0} ℂ) (c : ℂ) (v : V) :
    (c • (show conjF.obj V from v) : conjF.obj V) = (show V from (starRingEnd ℂ c) • v) := rfl

/-- `conjF` is not the identity on objects' scalar actions: in the conjugate of `ℂ`,
`i • 1 = -i`. -/
theorem I_smul_one_conjF :
    (Complex.I • (show conjF.obj (ModuleCat.of ℂ ℂ) from (1 : ℂ)) : conjF.obj (ModuleCat.of ℂ ℂ))
      = (show conjF.obj (ModuleCat.of ℂ ℂ) from -Complex.I) := by
  change (starRingEnd ℂ Complex.I) * 1 = -Complex.I
  simp only [Complex.conj_I, mul_one]

/-- The real structure `z ↦ conj z` on `ℂ`, as a linear isomorphism `ℂ ≅ conj ℂ`. -/
noncomputable def realStr : ModuleCat.of ℂ ℂ ≅ conjF.obj (ModuleCat.of ℂ ℂ) :=
  LinearEquiv.toModuleIso
    (AddEquiv.toLinearEquiv (M₂ := conjF.obj (ModuleCat.of ℂ ℂ)) (starAddEquiv (R := ℂ))
      (fun c z => by
        change starRingEnd ℂ (c * z) = starRingEnd ℂ c * starRingEnd ℂ z
        exact map_mul _ _ _))

/-- `realStr` is complex conjugation on underlying sets. -/
theorem realStr_hom_apply (z : ℂ) : realStr.hom z = starRingEnd ℂ z := rfl

/-- The coherence of a fixed point for `realStr`: `conjF (θ) ∘ θ = η_ℂ`. -/
theorem realStr_comp_map :
    realStr.hom ≫ conjF.map realStr.hom = conjEta.hom.app (ModuleCat.of ℂ ℂ) :=
  ModuleCat.hom_ext (LinearMap.ext fun z => (Complex.conj_conj z : _))

/-- The real points of `realStr` are the real numbers: `θ z = z` iff `z` is real. -/
theorem realStr_hom_eq_self_iff (z : ℂ) : realStr.hom z = z ↔ z.im = 0 := by
  rw [realStr_hom_apply]
  exact Complex.conj_eq_iff_im

/-- Multiplication by a nonzero scalar `λ`, an automorphism of a complex vector space. -/
noncomputable def smulAut (l : ℂ) (hl : l ≠ 0) (V : ModuleCat.{0} ℂ) : V ≅ V where
  hom := ModuleCat.ofHom (l • LinearMap.id)
  inv := ModuleCat.ofHom (l⁻¹ • LinearMap.id)
  hom_inv_id := by ext v; simp [smul_smul, inv_mul_cancel₀ hl]
  inv_hom_id := by ext v; simp [smul_smul, mul_inv_cancel₀ hl]

/-- `smulAut` is multiplication by `λ`. -/
theorem smulAut_hom_apply (l : ℂ) (hl : l ≠ 0) (V : ModuleCat.{0} ℂ) (v : V) :
    (smulAut l hl V).hom v = l • v := rfl

/-- Multiplication by a nonzero scalar `λ` (in the original space), a natural automorphism of
`conjF ⋙ conjF`. -/
noncomputable def smulIso (l : ℂ) (hl : l ≠ 0) : conjF ⋙ conjF ≅ conjF ⋙ conjF :=
  NatIso.ofComponents (fun V => (conjF ⋙ conjF).mapIso (smulAut l hl V))
    (fun {V _} f => by
      ext v
      exact (LinearMap.map_smul f.hom l (show V from v)).symm)

/-- The composite in the square (B.7) for `conjF` with `φ = λ`, on underlying sets: it is
multiplication by `λ · conj λ`. -/
theorem smulIso_square_apply (l : ℂ) (hl : l ≠ 0) (V : ModuleCat.{0} ℂ) (v : V) :
    (conjF.map (conjEta.hom.app V) ≫ (smulIso l hl).hom.app (conjF.obj V)
      ≫ conjF.map ((smulIso l hl).hom.app V)).hom v = l • ((starRingEnd ℂ l) • v) := rfl

/-- The square (B.7) for `conjF` with `φ = λ` holds iff `conj λ * λ = 1`. -/
theorem smulIso_comm_iff (l : ℂ) (hl : l ≠ 0) :
    (∀ V : ModuleCat.{0} ℂ, conjF.map (conjEta.hom.app V) ≫ (smulIso l hl).hom.app (conjF.obj V)
        ≫ conjF.map ((smulIso l hl).hom.app V) = conjEta.hom.app (conjF.obj V)) ↔
      starRingEnd ℂ l * l = 1 := by
  constructor
  · intro h
    have := congrArg (fun g => g.hom (1 : ℂ)) (h (ModuleCat.of ℂ ℂ))
    rw [smulIso_square_apply] at this
    change l * ((starRingEnd ℂ l) * (1 : ℂ)) = 1 at this
    simpa [mul_comm] using this
  · intro h V
    ext v
    exact (smulIso_square_apply l hl V v).trans
      ((fun w => by rw [smul_smul, mul_comm, h, one_smul] :
        ∀ w : V, l • (starRingEnd ℂ l) • w = w) v)

/-- The square (B.7) for `conjF` with `φ = i`. -/
theorem smulIso_I_comm (V : ModuleCat.{0} ℂ) :
    conjF.map (conjEta.hom.app V) ≫ (smulIso Complex.I Complex.I_ne_zero).hom.app (conjF.obj V)
      ≫ conjF.map ((smulIso Complex.I Complex.I_ne_zero).hom.app V) =
        conjEta.hom.app (conjF.obj V) :=
  (smulIso_comm_iff _ _).2 (by simp) V

/-- `φ = i` is not the identity: it moves `1 ∈ ℂ` to `i`. -/
theorem smulIso_I_ne_refl :
    (smulIso Complex.I Complex.I_ne_zero).hom.app (ModuleCat.of ℂ ℂ) ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun g => g.hom (1 : ℂ)) h
  change Complex.I * 1 = 1 at this
  simp [Complex.ext_iff] at this

/-- `φ = 2` fails the square (B.7): `conj 2 * 2 ≠ 1`. -/
theorem not_smulIso_two_comm :
    ¬ ∀ V : ModuleCat.{0} ℂ, conjF.map (conjEta.hom.app V) ≫
      (smulIso 2 two_ne_zero).hom.app (conjF.obj V) ≫
        conjF.map ((smulIso 2 two_ne_zero).hom.app V) = conjEta.hom.app (conjF.obj V) := by
  rw [smulIso_comm_iff, map_ofNat]
  norm_num

/-- Multiplication by a nonzero scalar `λ` followed by the canonical identification `conjEta`, a
natural isomorphism `𝟭 ≅ conjF ⋙ conjF`. -/
noncomputable def scalEta (l : ℂ) (hl : l ≠ 0) : 𝟭 (ModuleCat.{0} ℂ) ≅ conjF ⋙ conjF :=
  NatIso.ofComponents (fun V => smulAut l hl V ≪≫ conjEta.app V)
    (fun {V _} f => by
      ext v
      exact (LinearMap.map_smul f.hom l (show V from v)).symm)

/-- `scalEta λ` is multiplication by `λ` on underlying sets. -/
theorem scalEta_hom_apply (l : ℂ) (hl : l ≠ 0) (V : ModuleCat.{0} ℂ) (v : V) :
    (scalEta l hl).hom.app V v = l • v := rfl

/-- The coherence of an involution for `(conjF, scalEta λ)` holds iff `λ` is real. -/
theorem scalEta_map_iff (l : ℂ) (hl : l ≠ 0) :
    (∀ V : ModuleCat.{0} ℂ,
        conjF.map ((scalEta l hl).hom.app V) = (scalEta l hl).hom.app (conjF.obj V)) ↔
      starRingEnd ℂ l = l := by
  constructor
  · intro h
    have := congrArg (fun g => g.hom (1 : ℂ)) (h (ModuleCat.of ℂ ℂ))
    change l * 1 = starRingEnd ℂ l * 1 at this
    rw [mul_one, mul_one] at this
    exact this.symm
  · intro h V
    ext v
    change l • (show V from v) = starRingEnd ℂ l • (show V from v)
    rw [h]

/-- The value `θ 1` of a map `θ : ℂ ⟶ conj ℂ`, as a complex number. -/
noncomputable def valOne (θ : ModuleCat.of ℂ ℂ ⟶ conjF.obj (ModuleCat.of ℂ ℂ)) : ℂ := θ.hom (1 : ℂ)

/-- For a map `θ : ℂ ⟶ conj ℂ`, `conj θ ∘ θ` sends `1` to `conj (θ 1) · θ 1`. -/
theorem comp_map_apply_one (θ : ModuleCat.of ℂ ℂ ⟶ conjF.obj (ModuleCat.of ℂ ℂ)) :
    (θ ≫ conjF.map θ).hom (1 : ℂ) = starRingEnd ℂ (valOne θ) * valOne θ :=
  (congrArg θ.hom (mul_one (valOne θ)).symm).trans (θ.hom.map_smul (valOne θ) (1 : ℂ))

/-- No map `θ : ℂ ⟶ conj ℂ` has `conj θ ∘ θ = -1`: `conj θ ∘ θ` is multiplication by the
nonnegative real number `|θ 1|²`. -/
theorem comp_map_ne_scalEta_neg_one (θ : ModuleCat.of ℂ ℂ ⟶ conjF.obj (ModuleCat.of ℂ ℂ))
    (hl : (-1 : ℂ) ≠ 0) : θ ≫ conjF.map θ ≠ (scalEta (-1) hl).hom.app (ModuleCat.of ℂ ℂ) := by
  intro h
  have h1 : starRingEnd ℂ (valOne θ) * valOne θ = -1 * 1 :=
    (comp_map_apply_one θ).symm.trans (congrArg (fun g => g.hom (1 : ℂ)) h)
  rw [mul_one, mul_comm, Complex.mul_conj] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h2
  linarith [Complex.normSq_nonneg (valOne θ)]

/-- `μ` of `conjF` is `v ⊗ w ↦ v ⊗ w`. -/
theorem conjF_μ_tmul (V W : ModuleCat.{0} ℂ) (v : V) (w : W) :
    (μ conjF V W).hom ((v ⊗ₜ w : TensorProduct ℂ (conjF.obj V) (conjF.obj W))) =
      (v ⊗ₜ w : TensorProduct ℂ V W) :=
  ModuleCat.restrictScalars_μ_tmul _ _ _ v w

/-- `ε` of `conjF` is `z ↦ conj z`. -/
theorem conjF_ε (z : ℂ) : (ε conjF).hom z = starRingEnd ℂ z :=
  ModuleCat.restrictScalars_η _ z

/-- The inverse of `μ` of `conjF`, built from `conjEta` and `μ` of `conjF`. -/
noncomputable def conjNu (V W : ModuleCat.{0} ℂ) : conjF.obj (V ⊗ W) ⟶ conjF.obj V ⊗ conjF.obj W :=
  conjF.map (conjEta.hom.app V ⊗ₘ conjEta.hom.app W) ≫
    conjF.map (μ conjF (conjF.obj V) (conjF.obj W)) ≫ conjEta.inv.app (conjF.obj V ⊗ conjF.obj W)

/-- `conjNu` is `v ⊗ w ↦ v ⊗ w`. -/
theorem conjNu_tmul (V W : ModuleCat.{0} ℂ) (v : V) (w : W) :
    (conjNu V W).hom ((v ⊗ₜ w : TensorProduct ℂ V W)) =
      (v ⊗ₜ w : TensorProduct ℂ (conjF.obj V) (conjF.obj W)) := by
  exact conjF_μ_tmul (conjF.obj V) (conjF.obj W) v w

/-- `conjNu` is a left inverse of `μ`. -/
theorem conjF_μ_conjNu (V W : ModuleCat.{0} ℂ) : μ conjF V W ≫ conjNu V W = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (conjNu V W).hom ((μ conjF V W).hom x) = x
  refine TensorProduct.induction_on (R := ℂ) (M := conjF.obj V) (N := conjF.obj W) x ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro v w
    exact (congrArg _ (conjF_μ_tmul V W v w)).trans (conjNu_tmul V W v w)
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

/-- `conjNu` is a right inverse of `μ`. -/
theorem conjNu_conjF_μ (V W : ModuleCat.{0} ℂ) : conjNu V W ≫ μ conjF V W = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (μ conjF V W).hom ((conjNu V W).hom x) = x
  refine TensorProduct.induction_on (R := ℂ) (M := V) (N := W) x ?_ ?_ ?_
  · exact (congrArg (μ conjF V W).hom (map_zero (conjNu V W).hom)).trans (map_zero _)
  · intro v w
    exact (congrArg _ (conjNu_tmul V W v w)).trans (conjF_μ_tmul V W v w)
  · intro x y hx hy
    exact (congrArg (μ conjF V W).hom (map_add (conjNu V W).hom x y)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) hx hy))

/-- `μ` of `conjF` is invertible, with inverse `conjNu`. -/
scoped instance (V W : ModuleCat.{0} ℂ) : IsIso (μ conjF V W) :=
  ⟨conjNu V W, conjF_μ_conjNu V W, conjNu_conjF_μ V W⟩

/-- `ε` of `conjF` is the real structure of `ℂ`. -/
theorem conjF_ε_eq : ε conjF = realStr.hom :=
  ModuleCat.hom_ext (LinearMap.ext fun z => conjF_ε z)

/-- `ε` of `conjF` is invertible. -/
scoped instance : IsIso (ε conjF) := by rw [conjF_ε_eq]; infer_instance

/-- The monoidal structure of `conjF`: Mathlib's lax structure, which is invertible. -/
noncomputable abbrev conjMonoidal : conjF.Monoidal :=
  (Functor.CoreMonoidal.ofLaxMonoidal conjF).toMonoidal

/-- `conjF` is a symmetric monoidal functor. -/
noncomputable abbrev conjBraided : conjF.Braided :=
  { conjMonoidal with
    braided := fun V W => by
      refine ModuleCat.MonoidalCategory.tensor_ext fun v w => ?_
      exact (congrArg (conjF.map (β_ V W).hom).hom (conjF_μ_tmul V W v w)).trans
        ((rfl : _ = (w ⊗ₜ v : TensorProduct ℂ W V)).trans (conjF_μ_tmul W V w v).symm) }

/-- `conjEta` is a monoidal natural transformation. -/
theorem conjEta_isMonoidal :
    letI : conjF.Braided := conjBraided
    NatTrans.IsMonoidal conjEta.hom := by
  let _ : conjF.Braided := conjBraided
  refine ⟨?_, fun V W => ?_⟩
  · rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Category.id_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    have key : ∀ y : ℂ, y = (conjF.map (ε conjF)).hom ((ε conjF).hom y) := fun y =>
      (Complex.conj_conj y).symm.trans
        ((conjF_ε _).symm.trans (congrArg (ε conjF).hom (conjF_ε y).symm))
    exact key z
  · rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext fun v w => ?_
    exact ((congrArg (conjF.map (μ conjF V W)).hom
      (conjF_μ_tmul (conjF.obj V) (conjF.obj W) v w)).trans (conjF_μ_tmul V W v w)).symm

/-- `h_λ : conj ℂ ≅ ℂ`, `z ↦ λ · conj z`, for `λ ≠ 0`. -/
noncomputable def hermIso (l : ℂ) (hl : l ≠ 0) :
    conjF.obj (𝟙_ (ModuleCat.{0} ℂ)) ≅ 𝟙_ (ModuleCat.{0} ℂ) :=
  realStr.symm ≪≫ smulAut l hl (ModuleCat.of ℂ ℂ)

/-- `h_λ` is `z ↦ λ · conj z`. -/
theorem hermIso_hom_apply (l : ℂ) (hl : l ≠ 0) (z : ℂ) :
    (hermIso l hl).hom.hom z = l * starRingEnd ℂ z := rfl

/-- The oplax unit of `conjF` is `z ↦ conj z`. -/
theorem conjF_oplax_η :
    let _ : conjF.Braided := conjBraided
    Functor.OplaxMonoidal.η conjF = realStr.inv := by
  intro _
  change inv (ε conjF) = realStr.inv
  exact IsIso.inv_eq_of_hom_inv_id (by rw [conjF_ε_eq]; exact realStr.hom_inv_id)

/-- The left side of (B.15) for `h_λ` on the unit, at `x ⊗ y`: `conj (x · λ · conj y)`. -/
theorem herm_lhs (l : ℂ) (hl : l ≠ 0) (x y : ℂ) :
    let _ : conjF.Braided := conjBraided
    let _ : ExactPairing (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) := exactPairingUnit
    ((β_ (conjF.obj (𝟙_ _)) (𝟙_ _)).hom ≫ conjEta.hom.app (𝟙_ _) ▷ conjF.obj (𝟙_ _) ≫
      μ conjF (conjF.obj (𝟙_ _)) (𝟙_ _) ≫
      conjF.map ((hermIso l hl).hom ▷ (𝟙_ _) ≫ ε_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ _)) ≫
      Functor.OplaxMonoidal.η conjF).hom (x ⊗ₜ y) = starRingEnd ℂ (x * (l * starRingEnd ℂ y)) := by
  intro _ _
  rw [conjF_oplax_η]
  exact congrArg (realStr.inv.hom ∘ (conjF.map ((hermIso l hl).hom ▷ (𝟙_ _) ≫
    ε_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ _))).hom) (conjF_μ_tmul (conjF.obj (𝟙_ _)) (𝟙_ _) y x)

/-- The pairing of `h_λ` on the unit, at `x ⊗ y`: `y · λ · conj x`. -/
theorem herm_rhs (l : ℂ) (hl : l ≠ 0) (x y : ℂ) :
    let _ : ExactPairing (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) := exactPairingUnit
    ((hermIso l hl).hom ▷ (𝟙_ _) ≫ ε_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ _)).hom (x ⊗ₜ y) =
      y * (l * starRingEnd ℂ x) := rfl

/-- (B.15) holds for `h_λ` on the unit iff `λ` is real. -/
theorem hermIso_hermitian_iff (l : ℂ) (hl : l ≠ 0) :
    (let _ : conjF.Braided := conjBraided
    let _ : ExactPairing (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) := exactPairingUnit
    (β_ (conjF.obj (𝟙_ _)) (𝟙_ _)).hom ≫ conjEta.hom.app (𝟙_ _) ▷ conjF.obj (𝟙_ _) ≫
      μ conjF (conjF.obj (𝟙_ _)) (𝟙_ _) ≫
      conjF.map ((hermIso l hl).hom ▷ (𝟙_ _) ≫ ε_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ _)) ≫
      Functor.OplaxMonoidal.η conjF =
        (hermIso l hl).hom ▷ (𝟙_ _) ≫ ε_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ _))
      ↔ starRingEnd ℂ l = l := by
  constructor
  · intro h
    have h1 := (herm_lhs l hl 1 1).symm.trans
      ((congrArg (fun g => g.hom ((1 : ℂ) ⊗ₜ (1 : ℂ))) h).trans (herm_rhs l hl 1 1))
    simpa using h1
  · intro h
    exact ModuleCat.MonoidalCategory.tensor_ext fun (x y : ℂ) => (herm_lhs l hl x y).trans
      ((by simp only [map_mul, Complex.conj_conj, h]; ring :
        starRingEnd ℂ (x * (l * starRingEnd ℂ y)) = y * (l * starRingEnd ℂ x)).trans
        (herm_rhs l hl x y).symm)

/-- `i` is not real. -/
theorem conj_I_ne_I : starRingEnd ℂ Complex.I ≠ Complex.I := by
  rw [Complex.conj_I]
  intro h
  have := congrArg Complex.im h
  norm_num at this

end Canon.Models.ConjugateVect
