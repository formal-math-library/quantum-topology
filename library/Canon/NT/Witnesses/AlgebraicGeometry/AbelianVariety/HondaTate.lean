import Canon.AlgebraicGeometry.AbelianVariety.HondaTate
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj WithConv

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.HondaTate

variable (p : ℕ) [Fact p.Prime]

/-- The coordinate ring `𝔽_p[ℤ] = 𝔽_p[t, t⁻¹]` of `𝔾_m`. -/
abbrev gmRing : Type := MonoidAlgebra (ZMod p) (Multiplicative ℤ)

/-- The multiplicative group `𝔾_m = Spec 𝔽_p[t, t⁻¹]` over `𝔽_p`. -/
abbrev gm : Over (Spec (.of (ZMod p))) :=
  (Spec (.of (gmRing p))).asOver (Spec (.of (ZMod p)))

/-- The embedding `𝔽_p → 𝔽ₚᵃ`. -/
abbrev emb : ZMod p →+* AlgebraicClosure (ZMod p) := algebraMap _ _

/-- The `p`-power map of `𝔽_p[ℤ]`, an `𝔽_p`-algebra map. -/
abbrev frobAlg : gmRing p →ₐ[ZMod p] gmRing p := FiniteField.frobeniusAlgHom (ZMod p) (gmRing p)

/-- The Frobenius `π : 𝔾_m → 𝔾_m` over `𝔽_p`, `Spec` of the `p`-power map. -/
def frob : gm p ⟶ gm p := Spec.mapMulEquiv (toConv (frobAlg p))

/-- The `n`-th convolution power of `id` sends `t^m` to `(t^m)^n`. -/
theorem convPow_id_single (n : ℕ) (m : Multiplicative ℤ) :
    (toConv (AlgHom.id (ZMod p) (gmRing p)) ^ n).ofConv (MonoidAlgebra.single m 1) =
      MonoidAlgebra.single m 1 ^ n := by
  induction n with
  | zero => simp [AlgHom.convOne_def, MonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, AlgHom.convMul_apply, MonoidAlgebra.comul_single]
    simp [ih, pow_succ]

/-- The `p`-th convolution power of `id` is the `p`-power map. -/
theorem convPow_id_eq_frobAlg :
    toConv (AlgHom.id (ZMod p) (gmRing p)) ^ p = toConv (frobAlg p) := by
  apply WithConv.ofConv_injective
  refine MonoidAlgebra.algHom_ext (fun m => ?_) (AlgHom.ext fun a => ?_)
  · rw [convPow_id_single, ofConv_toConv, FiniteField.frobeniusAlgHom_apply, ZMod.card]
  · exact (AlgHom.comp _ _).commutes a |>.trans ((AlgHom.comp _ _).commutes a).symm

/-- `𝟙 𝔾_m` is `Spec` of `id`. -/
theorem id_eq_mapMulEquiv :
    𝟙 (gm p) = Spec.mapMulEquiv (toConv (AlgHom.id (ZMod p) (gmRing p))) := by
  ext1
  simp [Spec.mapMulEquiv]

/-- In `End(𝔾_m)`, the integer `p` is the Frobenius. -/
theorem natCast_hom : ((p : ℕ) : AlgebraicGeometry.EndHom (gm p)).hom = frob p := by
  rw [← nsmul_one]
  change ((1 : AlgebraicGeometry.EndHom (gm p)).hom) ^ p = _
  change (𝟙 (gm p)) ^ p = _
  rw [id_eq_mapMulEquiv, ← map_pow, convPow_id_eq_frobAlg]
  rfl

/-- `p` as a unit of `ℚᵃ`. -/
def pUnit : (AlgebraicClosure ℚ)ˣ :=
  Units.mk0 (p : AlgebraicClosure ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- `ℚ(p) = ℚ` inside `ℚᵃ`. -/
theorem adjoin_pUnit_eq_bot :
    IntermediateField.adjoin ℚ {((pUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)} = ⊥ :=
  IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.natCast_mem _ p)

/-- The identification `ℚ(p) ≃ ℚ`. -/
def ratEquiv :
    IntermediateField.adjoin ℚ {((pUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)} ≃ₐ[ℚ]
      ℚ :=
  (IntermediateField.equivOfEq (adjoin_pUnit_eq_bot p)).trans (IntermediateField.botEquiv ℚ _)

/-- The action `ℚ(p) = ℚ → End⁰(𝔾_m) = ℚ ⊗ End(𝔾_m)`, `q ↦ q ⊗ 1`. -/
def action : AlgebraicGeometry.EndAction
    (IntermediateField.adjoin ℚ {((pUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)})
    (gm p) :=
  (algebraMap ℚ (AlgebraicGeometry.EndRat (gm p))).comp (ratEquiv p).toRingHom

/-- The generator `p` of `ℚ(p)` acts as `1 ⊗ [p]`. -/
theorem action_gen :
    action p (IntermediateField.AdjoinSimple.gen ℚ
        ((pUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)) =
      TensorProduct.tmul ℤ (1 : ℚ) ((p : ℕ) : AlgebraicGeometry.EndHom (gm p)) := by
  have hgen : IntermediateField.AdjoinSimple.gen ℚ
      ((pUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = (p : _) := Subtype.ext rfl
  rw [action, RingHom.comp_apply, hgen, map_natCast, map_natCast,
    ← Algebra.TensorProduct.includeRight_apply, map_natCast]

/-- The Frobenius model `(𝔽_p, 𝔾_m, π = [p], α = p)` of `𝔾_m` over `𝔽ₚᵃ`. -/
def frobeniusModel : AlgebraicGeometry.FrobeniusModel p
    (AlgebraicGeometry.baseChange (emb p) (gm p)) where
  n := 1
  k := ZMod p
  card_eq := by rw [Nat.card_zmod, PNat.one_coe, pow_one]
  emb := emb p
  model := gm p
  iso := Iso.refl _
  isMonHom_iso := by change IsMonHom (𝟙 _); infer_instance
  frob := frob p
  frob_point := fun R _ _ x φ hφ => by
    obtain ⟨g, hg⟩ : ∃ g, x.left = Spec.map g := ⟨_, (Spec.map_preimage x.left).symm⟩
    rw [hg]
    change Spec.map g ≫ Spec.map (CommRingCat.ofHom (frobAlg p).toRingHom) = _
    rw [← Spec.map_comp]
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_comp g (CommRingCat.ofHom φ.toRingHom))
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    simp [hφ, Nat.card_eq_fintype_card]
  α := pUnit p
  action := action p
  act_gen := ⟨((p : ℕ) : AlgebraicGeometry.EndHom (gm p)), natCast_hom p, action_gen p⟩

/-- The Frobenius of the model is `α = p`. -/
theorem frobeniusModel_α : ((frobeniusModel p).α : AlgebraicClosure ℚ) = p := rfl

/-- The multiplicative group `𝔾_m` over `𝔽₂` as a model of `𝔾_m` over `𝔽₂ᵃ`, with Frobenius `[2]`
and `α = 2` (a Weil `2`-number of weight `2`). -/
def gmFrobeniusModelTwo : AlgebraicGeometry.FrobeniusModel 2
    (AlgebraicGeometry.baseChange (emb 2) (gm 2)) :=
  frobeniusModel 2

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.HondaTate
