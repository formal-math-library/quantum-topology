/-
Associativity of the deformed Drinfeld tensor product on the images of the functor.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.AssocShift
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GammaModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Hexagon
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorPoles

/-!
# The loop tensor product is associative on the images of the functor

The twists identify both bracketings of a triple product of loop modules in the image of `Γ` with
the images of the two bracketings over the Yangian, whose isomorphism gives one of loop modules.

## Main results

* `QuantumGroup.GTL.isDrinfeldTensor_congr`
* `QuantumGroup.GTL.eventually_isDrinfeldTensor_loop_assoc`
-/

noncomputable section

open CategoryTheory Filter Topology Finset
open scoped TensorProduct ModuleCat Pointwise

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {q : ℂˣ}

section Congr

open QuantumAffine

variable {V V' W W' U : Type*}
  [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  [AddCommGroup V'] [Module ℂ V'] [Module (QuantumAffine C q) V']
  [IsScalarTower ℂ (QuantumAffine C q) V']
  [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]
  [AddCommGroup W'] [Module ℂ W'] [Module (QuantumAffine C q) W']
  [IsScalarTower ℂ (QuantumAffine C q) W']
  [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]
  [IsScalarTower ℂ (QuantumAffine C q) U]

/-- An isomorphism of loop modules conjugates the operators. -/
theorem lsmul_eq_conj_symm {f : V' ≃ₗ[ℂ] V}
    (hf : ∀ (a : QuantumAffine C q) x, f (a • x) = a • f x) (a : QuantumAffine C q) :
    Algebra.lsmul ℂ ℂ V' a = f.symm.conj (Algebra.lsmul ℂ ℂ V a) :=
  LinearMap.ext fun x => f.injective (by simp [LinearEquiv.conj_apply, hf])

/-- An isomorphism of loop modules conjugates the rational function `Ψ_i(z)`. -/
theorem psiField_eq_conj_symm {f : V' ≃ₗ[ℂ] V}
    (hf : ∀ (a : QuantumAffine C q) x, f (a • x) = a • f x) (i : I) (z : ℂ) :
    psiField C q V' i z = f.symm.conj (psiField C q V i z) := by
  simp only [psiField, phiOp, lsmul_eq_conj_symm hf, map_add]
  exact congrArg _ (value_map (L := f.symm.conj.toLinearMap) f.symm.conj.injective _ z)

/-- An isomorphism of loop modules keeps the poles. -/
theorem loopPoleSet_eq_of_equiv {f : V' ≃ₗ[ℂ] V}
    (hf : ∀ (a : QuantumAffine C q) x, f (a • x) = a • f x) :
    poleSet C q V' = poleSet C q V := by
  set Φ := f.symm.conjAlgEquiv ℂ
  have hlsmul : ∀ a : QuantumAffine C q,
      Algebra.lsmul ℂ ℂ V' a = Φ (Algebra.lsmul ℂ ℂ V a) := lsmul_eq_conj_symm hf
  have hp : ∀ a : ℕ → Module.End ℂ V,
      RationalSeries.poles (fun n => Φ (a n)) = RationalSeries.poles a :=
    poles_map (L := Φ.toLinearMap) Φ.injective
  have hphi : ∀ i n, phiOp C q V' 1 i n = Φ (phiOp C q V 1 i n) := fun i n => hlsmul _
  refine Set.iUnion_congr fun i =>
    congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) (Set.iUnion_congr fun s => ?_)
  · simp only [hphi]
    exact hp fun n => phiOp C q V 1 i (n + 1)
  · have hmap : PowerSeries.mk (phiOp C q V' 1 i) =
        PowerSeries.map (Φ : Module.End ℂ V →+* Module.End ℂ V')
          (PowerSeries.mk (phiOp C q V 1 i)) := by
      ext n : 1
      simp [hphi]
    have hinv : Ring.inverse (PowerSeries.mk (phiOp C q V' 1 i)) =
        PowerSeries.map (Φ : Module.End ℂ V →+* Module.End ℂ V')
          (Ring.inverse (PowerSeries.mk (phiOp C q V 1 i))) := by
      rw [inverse_mk_phiOp, inverse_mk_phiOp, map_invOfUnit _ _ _
        (by simp [phiOp, phi_zero, kUnit]), ← hmap]
      exact congrArg _ (Units.ext (hlsmul _))
    simp only [hinv, PowerSeries.coeff_map]
    exact hp fun n => PowerSeries.coeff (n + 1) (Ring.inverse (PowerSeries.mk (phiOp C q V 1 i)))
  · rw [show xModeOp C q V' s i = fun r => Φ (xModeOp C q V s i r) from funext fun r => hlsmul _]
    exact hp (xModeOp C q V s i)

/-- Functionals of the factors pulled back along isomorphisms. -/
theorem dualDistrib_congr_symm (f : V' ≃ₗ[ℂ] V) (g : W' ≃ₗ[ℂ] W) (φ : Module.Dual ℂ V')
    (ψ : Module.Dual ℂ W') (y : V ⊗[ℂ] W) :
    TensorProduct.dualDistrib ℂ V' W' (φ ⊗ₜ ψ) ((TensorProduct.congr f g).symm y) =
      TensorProduct.dualDistrib ℂ V W ((φ ∘ₗ f.symm.toLinearMap) ⊗ₜ (ψ ∘ₗ g.symm.toLinearMap))
        y := by
  induction y with
  | zero => simp
  | tmul v w => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **Isomorphic factors have the same deformed Drinfeld tensor product.** -/
theorem isDrinfeldTensor_congr {f : V' ≃ₗ[ℂ] V} {g : W' ≃ₗ[ℂ] W}
    (hf : ∀ (a : QuantumAffine C q) x, f (a • x) = a • f x)
    (hg : ∀ (a : QuantumAffine C q) x, g (a • x) = a • g x) {ζ : ℂˣ} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (he : QuantumAffine.IsDrinfeldTensor C q ζ e) :
    QuantumAffine.IsDrinfeldTensor C q ζ ((TensorProduct.congr f g).trans e) := by
  have hfm := f.symm.conj.injective
  have hgm := g.symm.conj.injective
  have := he.finiteDimensional.1
  have := he.finiteDimensional.2
  refine ⟨⟨Module.Finite.equiv f.symm, Module.Finite.equiv g.symm⟩,
    ⟨fun v => f.injective (by rw [hf, he.cHalf_smul_factors.1]),
      fun w => g.injective (by rw [hg, he.cHalf_smul_factors.2])⟩,
    by simpa only [loopPoleSet_eq_of_equiv hf, loopPoleSet_eq_of_equiv hg] using
        he.disjoint_poleSet,
    he.cHalf_smul, fun s i m v w => ?_, fun i k φ ψ v w => ?_, fun i k φ ψ v w => ?_⟩
  · simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, he.phi_apply, map_sum, map_smul]
    refine sum_congr rfl fun p _ => ?_
    simp only [phiOp, lsmul_eq_conj_symm hf, lsmul_eq_conj_symm hg]
    simp [LinearEquiv.conj_apply]
  · have hx : xModeOp C q W' 1 i = fun r => g.symm.conj (xModeOp C q W 1 i r) :=
      funext fun r => lsmul_eq_conj_symm hg _
    have hp : RationalSeries.poles (fun r => g.symm.conj (xModeOp C q W 1 i r)) =
        RationalSeries.poles (xModeOp C q W 1 i) :=
      poles_map (L := g.symm.conj.toLinearMap) hgm _
    have hval : ∀ z, RationalSeries.value (fun r => g.symm.conj (xModeOp C q W 1 i r)) z =
        g.symm.conj (RationalSeries.value (xModeOp C q W 1 i) z) :=
      value_map (L := g.symm.conj.toLinearMap) hgm _
    rw [hx, hp]
    filter_upwards [he.xPlus_apply i k (φ ∘ₗ f.symm.toLinearMap) (ψ ∘ₗ g.symm.toLinearMap)
      (f v) (g w)] with ε hε
    simp only [LinearEquiv.trans_apply, LinearEquiv.trans_symm, TensorProduct.congr_tmul,
      dualDistrib_congr_symm, hε]
    simp only [psiField_eq_conj_symm hf, hval, ← hf]
    simp [LinearEquiv.conj_apply]
  · have hx : xModeOp C q V' (-1) i = fun r => f.symm.conj (xModeOp C q V (-1) i r) :=
      funext fun r => lsmul_eq_conj_symm hf _
    have hp : RationalSeries.poles (fun r => f.symm.conj (xModeOp C q V (-1) i r)) =
        RationalSeries.poles (xModeOp C q V (-1) i) :=
      poles_map (L := f.symm.conj.toLinearMap) hfm _
    have hval : ∀ z, RationalSeries.value (fun r => f.symm.conj (xModeOp C q V (-1) i r)) z =
        f.symm.conj (RationalSeries.value (xModeOp C q V (-1) i) z) :=
      value_map (L := f.symm.conj.toLinearMap) hfm _
    rw [hx, hp]
    filter_upwards [he.xMinus_apply i k (φ ∘ₗ f.symm.toLinearMap) (ψ ∘ₗ g.symm.toLinearMap)
      (f v) (g w)] with ε hε
    simp only [LinearEquiv.trans_apply, LinearEquiv.trans_symm, TensorProduct.congr_tmul,
      dualDistrib_congr_symm, hε]
    simp only [psiField_eq_conj_symm hg, hval, ← hg]
    simp [LinearEquiv.conj_apply]

end Congr

variable [Fintype I] {ħ : ℂ} {l : ℕ} {cT : I → I → LaurentPolynomial ℤ} {σ : Bool}
  {c : Bool → I → ℂ}

/-- The tensor product at an admissible shift, its image under the functor and the
identification with the tensor product of the images. -/
theorem IsTensorShift.exists_gamma [DecidableEq I] {V W : ModuleCat.{v} (Yangian C ħ)}
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {P : Bool → I → Finset ℂ} {K : ℕ} {s : ℂ}
    (hs : IsTensorShift C ħ l cT σ V W P K s) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hlħ : (l * ħ : ℂ) ≠ 0)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) {U : ModuleCat.{v} (Yangian C ħ)}
    {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} (he : Yangian.IsDrinfeldTensor C ħ s e)
    {GV GW : ModuleCat.{v} (QuantumAffine C q)} {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW}
    (hgV : IsGTLAction (q := q) C ħ c gV) (hgW : IsGTLAction (q := q) C ħ c gW)
    (hd : Disjoint (cycExp s • QuantumAffine.poleSet C q GV) (QuantumAffine.poleSet C q GW)) :
    (∀ i, Complex.IsNonCongruent (xiPoles C ħ U i)) ∧
      ∃ (GU : ModuleCat.{v} (QuantumAffine C q)) (gU : U ≃ₗ[ℂ] GU) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] GU),
        IsGTLAction (q := q) C ħ c gU ∧
        QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s)) t ∧
        ∀ x, t x = gU (e (twistOp C ħ V W l cT σ s ((TensorProduct.congr gV gW).symm x))) := by
  have hħ0 := ne_zero_of_irrational hħ
  have := (isPoleBound_of_isDrinfeldTensor hħ0 hs.bound_left hs.bound_right hs.genericShift he).1
  have hnc : ∀ i, Complex.IsNonCongruent (xiPoles C ħ U i) := fun i =>
    isNonCongruent_mono (hs.nonCongruent i)
      (xiPoles_subset_of_isDrinfeldTensor hħ0 hs.bound_left hs.bound_right hs.genericShift he i)
  obtain ⟨GU, gU, hgU⟩ := exists_isGTLAction hq hħ hc U hnc
  obtain ⟨t, ht, ht'⟩ :=
    hs.exists_isDrinfeldTensor_gamma hħ hq hc hcT hlħ hω he hgV hgW hgU hd
  exact ⟨hnc, GU, gU, t, hgU, ht, ht'⟩

/-- An isomorphism of modules over the Yangian is one of their images. -/
theorem smul_gtl_of_equiv {L R : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ L]
    [FiniteDimensional ℂ R] (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hL : ∀ i, Complex.IsNonCongruent (xiPoles C ħ L i)) {θ : L ≃ₗ[ℂ] R}
    (hθ : ∀ (y : Yangian C ħ) x, θ (y • x) = y • θ x) {GM GN : ModuleCat.{v} (QuantumAffine C q)}
    {gM : L ≃ₗ[ℂ] GM} {gN : R ≃ₗ[ℂ] GN} (hgM : IsGTLAction (q := q) C ħ c gM)
    (hgN : IsGTLAction (q := q) C ħ c gN) (a : QuantumAffine C q) (z : GM) :
    (gM.symm ≪≫ₗ θ ≪≫ₗ gN) (a • z) = a • (gM.symm ≪≫ₗ θ ≪≫ₗ gN) z := by
  have hbL : HasBoundIn C ħ L (xiPoles C ħ L) := hasBoundIn_xiPoles (by simpa using hħ 0) L
  have hbR : HasBoundIn C ħ R (xiPoles C ħ L) := by
    obtain ⟨P, K, hP, hPS⟩ := hbL
    exact ⟨P, K, fun s i => isAdapted_of_conj θ (fun r => LinearMap.ext fun x => by
      simp [LinearEquiv.conjAlgEquiv_apply, xSeq, hθ]) (hP s i), hPS⟩
  obtain ⟨x, rfl⟩ := gM.surjective z
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [eq_gtlHom hL hq hħ hc hbL GM gM hgM a x]
  refine gN.symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, eq_gtlHom hL hq hħ hc hbR GN gN hgN a (θ x)]
  exact gtlHom_natural hL hq hħ hc hbL hbR (g := θ.toLinearMap) hθ a x

/-- **The tensor product of the images of the functor is associative.** -/
theorem eventually_isDrinfeldTensor_loop_assoc [DecidableEq I] (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hlħ : (l * ħ : ℂ) ≠ 0)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (U V W : ModuleCat.{v} (Yangian C ħ))
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hU : ∀ i, Complex.IsNonCongruent (xiPoles C ħ U i))
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i))
    (hW : ∀ i, Complex.IsNonCongruent (xiPoles C ħ W i)) :
    ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      ∀ (GU GV GW A B L R : ModuleCat.{v} (QuantumAffine C q)) (gU : U ≃ₗ[ℂ] GU)
          (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW) (t₁ : GU ⊗[ℂ] GV ≃ₗ[ℂ] A)
          (t₂ : GV ⊗[ℂ] GW ≃ₗ[ℂ] B) (l : A ⊗[ℂ] GW ≃ₗ[ℂ] L) (r : GU ⊗[ℂ] B ≃ₗ[ℂ] R),
        IsGTLAction (q := q) C ħ c gU → IsGTLAction (q := q) C ħ c gV →
        IsGTLAction (q := q) C ħ c gW →
        QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s₁) (cycExp_ne_zero s₁)) t₁ →
        QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s₂) (cycExp_ne_zero s₂)) t₂ →
        QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s₂) (cycExp_ne_zero s₂)) l →
        QuantumAffine.IsDrinfeldTensor C q
          (Units.mk0 (cycExp (s₁ + s₂)) (cycExp_ne_zero (s₁ + s₂))) r →
        ∀ (a : QuantumAffine C q) (x : (GU ⊗[ℂ] GV) ⊗[ℂ] GW),
          r.symm (a • r (TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ GU GV GW x))) =
            TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ GU GV GW
              ((TensorProduct.congr t₁ (LinearEquiv.refl ℂ GW)).symm
                (l.symm (a • l (TensorProduct.map t₁ LinearMap.id x))))) := by
  classical
  have hħ0 := ne_zero_of_irrational hħ
  have hqp := fun i => qPow_sub_inv_ne_zero (C := C) hq hħ i
  obtain ⟨P₁, K₁, -, -, hsh₁⟩ := exists_eventually_isTensorShift (l := l) (c := cT) hω U V hU hV
  obtain ⟨P₂, K₂, hP₂, hQ₂, hsh₂⟩ := exists_eventually_isTensorShift (l := l) (c := cT) hω V W hV hW
  filter_upwards [hsh₁, eventually_twistOp_hexagon (l := l) (c := cT) U V W hħ0 hω,
    eventually_isDrinfeldTensor_assoc hħ0 U V W,
    eventually_exists_isTensorShift_right (l := l) (c := cT) U V W hħ0 hω hU hV hW,
    eventually_disjoint_poleSet (C := C) (ħ := ħ) (V := U) (W := V)]
    with s₁ h₁ hhex hassoc hright hd₁
  obtain ⟨A₀, e₁, he₁⟩ :=
    exists_isDrinfeldTensor hħ0 h₁.bound_left h₁.bound_right h₁.genericShift hd₁
  obtain ⟨hA₀, -⟩ :=
    isPoleBound_of_isDrinfeldTensor hħ0 h₁.bound_left h₁.bound_right h₁.genericShift he₁
  obtain ⟨P₃, K₃, -, -, hsh₃⟩ := exists_eventually_isTensorShift (l := l) (c := cT) hω A₀ W
    (fun i => isNonCongruent_mono (h₁.nonCongruent i) (xiPoles_subset_of_isDrinfeldTensor hħ0
      h₁.bound_left h₁.bound_right h₁.genericShift he₁ i)) hW
  filter_upwards [hsh₂, hsh₃, hhex, hassoc, hright,
    eventually_disjoint_poleSet (C := C) (ħ := ħ) (V := V) (W := W),
    eventually_disjoint_poleSet (C := C) (ħ := ħ) (V := A₀) (W := W),
    (tendsto_add_codiscrete s₁).eventually
      (eventually_disjoint_poleSet (C := C) (ħ := ħ) (V := U) (W := W))]
    with s₂ h₂ h₃ hhex hassoc hright hd₂ hd₃ hd₁₃
  obtain ⟨B₀, e₂, he₂⟩ :=
    exists_isDrinfeldTensor hħ0 h₂.bound_left h₂.bound_right h₂.genericShift hd₂
  obtain ⟨hB₀, -⟩ :=
    isPoleBound_of_isDrinfeldTensor hħ0 h₂.bound_left h₂.bound_right h₂.genericShift he₂
  obtain ⟨P₄, K₄, h₄⟩ := hright B₀ e₂ he₂
  have hd₄ : Disjoint ((· + (s₁ + s₂)) '' Yangian.poleSet C ħ U) (Yangian.poleSet C ħ B₀) := by
    refine Disjoint.mono_right (poleSet_subset_of_isDrinfeldTensor hħ0 h₂.bound_left h₂.bound_right
      hP₂ hQ₂ h₂.genericShift he₂) ?_
    rw [Set.disjoint_union_right]
    refine ⟨?_, by rwa [add_comm s₁ s₂]⟩
    rw [← Set.disjoint_image_iff (add_left_injective s₂), Set.image_image] at hd₁
    simpa [add_assoc] using hd₁
  obtain ⟨L₀, eL, heL⟩ :=
    exists_isDrinfeldTensor hħ0 h₃.bound_left h₃.bound_right h₃.genericShift hd₃
  obtain ⟨R₀, eR, heR⟩ :=
    exists_isDrinfeldTensor hħ0 h₄.bound_left h₄.bound_right h₄.genericShift hd₄
  have hL₀ := (isPoleBound_of_isDrinfeldTensor hħ0 h₃.bound_left h₃.bound_right h₃.genericShift
    heL).1
  have hR₀ := (isPoleBound_of_isDrinfeldTensor hħ0 h₄.bound_left h₄.bound_right h₄.genericShift
    heR).1
  intro GU GV GW A B L R gU gV gW t₁ t₂ le r hgU hgV hgW ht₁ ht₂ hle hr a x
  have := Module.Finite.equiv gU
  have := Module.Finite.equiv gV
  have := Module.Finite.equiv gW
  obtain ⟨-, GA, gA, tA, hgA, htA, htA'⟩ := h₁.exists_gamma hħ hq hc hcT hlħ hω he₁ hgU hgV
    ht₁.disjoint_poleSet
  obtain ⟨-, GB, gB, tB, hgB, htB, htB'⟩ := h₂.exists_gamma hħ hq hc hcT hlħ hω he₂ hgV hgW
    ht₂.disjoint_poleSet
  have := Module.Finite.equiv gA
  have := Module.Finite.equiv gB
  -- the given products of two factors are the images
  have hfA : ∀ (b : QuantumAffine C q) y, (tA.symm ≪≫ₗ t₁) (b • y) = b • (tA.symm ≪≫ₗ t₁) y :=
    fun b y => t₁.symm.injective (by
      have := isDrinfeldTensor_unique hqp htA ht₁ b (tA.symm y)
      simpa using this)
  have hfB : ∀ (b : QuantumAffine C q) y, (tB.symm ≪≫ₗ t₂) (b • y) = b • (tB.symm ≪≫ₗ t₂) y :=
    fun b y => t₂.symm.injective (by
      have := isDrinfeldTensor_unique hqp htB ht₂ b (tB.symm y)
      simpa using this)
  have hid : ∀ {M : ModuleCat.{v} (QuantumAffine C q)} (b : QuantumAffine C q) (y : M),
      LinearEquiv.refl ℂ M (b • y) = b • LinearEquiv.refl ℂ M y := fun _ _ => rfl
  have hdA := (isDrinfeldTensor_congr hfA hid hle).disjoint_poleSet
  have hdB := (isDrinfeldTensor_congr hid hfB hr).disjoint_poleSet
  obtain ⟨hncL, GM, gM, tL, hgM, htL, htL'⟩ := h₃.exists_gamma hħ hq hc hcT hlħ hω heL hgA hgW
    hdA
  obtain ⟨-, GN, gN, tR, hgN, htR, htR'⟩ := h₄.exists_gamma hħ hq hc hcT hlħ hω heR hgU hgB
    hdB
  have uL := isDrinfeldTensor_unique hqp (isDrinfeldTensor_congr hfA hid hle) htL a
  have uR := isDrinfeldTensor_unique hqp (isDrinfeldTensor_congr hid hfB hr) htR a
  -- the isomorphism of the two bracketings over the Yangian
  set θ : L₀ ≃ₗ[ℂ] R₀ := eL.symm ≪≫ₗ (TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)).symm ≪≫ₗ
    TensorProduct.assoc ℂ U V W ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℂ U) e₂ ≪≫ₗ eR with hθ
  have hθlin : ∀ (y : Yangian C ħ) z, θ (y • z) = y • θ z := fun y z => by
    obtain ⟨w, rfl⟩ : ∃ w, eL (TensorProduct.congr e₁ (LinearEquiv.refl ℂ W) w) = z :=
      ⟨(TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)).symm (eL.symm z), by simp⟩
    have h := hassoc A₀ B₀ L₀ R₀ e₁ e₂ eL eR he₁ he₂ heL heR y w
    refine eR.symm.injective ?_
    simp only [hθ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact h.symm
  set θ' : GM ≃ₗ[ℂ] GN := gM.symm ≪≫ₗ θ ≪≫ₗ gN with hθ'
  have hθ'lin : ∀ z, θ' (a • z) = a • θ' z :=
    smul_gtl_of_equiv hħ hq hc hncL hθlin hgM hgN a
  -- the two identifications of the triple product differ by it
  have hΦ : ∀ y, θ' (tL (TensorProduct.congr tA (LinearEquiv.refl ℂ GW) y)) =
      tR (TensorProduct.congr (LinearEquiv.refl ℂ GU) tB (TensorProduct.assoc ℂ GU GV GW y)) := by
    intro y
    obtain ⟨z, rfl⟩ :=
      (TensorProduct.congr (TensorProduct.congr gU gV) gW).surjective y
    have hA : (TensorProduct.congr gA gW).symm (TensorProduct.congr tA (LinearEquiv.refl ℂ GW)
        (TensorProduct.congr (TensorProduct.congr gU gV) gW z)) =
        TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)
          (LinearMap.rTensor W (twistOp C ħ U V l cT σ s₁) z) := by
      induction z with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul p w => simp [htA']
    have hB : (TensorProduct.congr gU gB).symm (TensorProduct.congr (LinearEquiv.refl ℂ GU) tB
        (TensorProduct.assoc ℂ GU GV GW (TensorProduct.congr (TensorProduct.congr gU gV) gW z))) =
        TensorProduct.congr (LinearEquiv.refl ℂ U) e₂
          (LinearMap.lTensor U (twistOp C ħ V W l cT σ s₂) (TensorProduct.assoc ℂ U V W z)) := by
      clear hA
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul p w =>
        induction p using TensorProduct.induction_on with
        | zero => simp
        | add p₁ p₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul u v => simp [htB']
    rw [htL', hA, htR', hB, hθ']
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hθ]
    rw [hhex A₀ B₀ e₁ e₂ he₁ he₂ z, LinearEquiv.apply_symm_apply]
  -- conjugate the actions
  have cL : TensorProduct.map (t₁ : GU ⊗[ℂ] GV →ₗ[ℂ] A) LinearMap.id x =
      TensorProduct.congr (tA.symm ≪≫ₗ t₁) (LinearEquiv.refl ℂ GW)
        (TensorProduct.congr tA (LinearEquiv.refl ℂ GW) x) := by
    induction x with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul p w => simp
  have cR : ∀ y, TensorProduct.map LinearMap.id (t₂ : GV ⊗[ℂ] GW →ₗ[ℂ] B) y =
      TensorProduct.congr (LinearEquiv.refl ℂ GU) (tB.symm ≪≫ₗ t₂)
        (TensorProduct.congr (LinearEquiv.refl ℂ GU) tB y) := fun y => by
    induction y with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul p w => simp
  have cA : ∀ y, (TensorProduct.congr t₁ (LinearEquiv.refl ℂ GW)).symm
      (TensorProduct.congr (tA.symm ≪≫ₗ t₁) (LinearEquiv.refl ℂ GW) y) =
      (TensorProduct.congr tA (LinearEquiv.refl ℂ GW)).symm y := fun y => by
    induction y with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul p w => simp
  have eL' := uL (TensorProduct.congr tA (LinearEquiv.refl ℂ GW) x)
  have eR' := uR (TensorProduct.congr (LinearEquiv.refl ℂ GU) tB
    (TensorProduct.assoc ℂ GU GV GW x))
  simp only [LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.symm_apply_eq] at eL' eR'
  rw [cR, cR, cL, eR', eL']
  simp only [LinearEquiv.symm_apply_apply]
  rw [cA]
  congr 1
  obtain ⟨y, hy⟩ : ∃ y, tL (TensorProduct.congr tA (LinearEquiv.refl ℂ GW) y) =
      a • tL (TensorProduct.congr tA (LinearEquiv.refl ℂ GW) x) :=
    ⟨(TensorProduct.congr tA (LinearEquiv.refl ℂ GW)).symm (tL.symm (a •
      tL (TensorProduct.congr tA (LinearEquiv.refl ℂ GW) x))), by simp⟩
  rw [← hy, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← hΦ x, ← hθ'lin,
    ← hy, hΦ y, LinearEquiv.symm_apply_apply]

end QuantumGroup.GTL

end
