/-
A two-dimensional theory with the Verlinde numbers is the theory of the Verlinde ring and of the
Grothendieck ring of the category of a quantum group.
-/
import Canon.Lemmas.Algebra.SubringTensor
import Canon.Lemmas.Bordism.CircleAlgebraIso
import Canon.Lemmas.Frobenius.HandleRecognition
import Canon.Lemmas.Grothendieck.ModularComplexification
import Canon.Lemmas.Verlinde.SMatrix
import Canon.Verlinde.Theory

/-!
# The algebra of a theory with the Verlinde numbers

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and `Q` the modular category of
the quantum group.  If a two-dimensional theory `R` has the Verlinde numbers of `C` at level `k`
as its numbers of the closed surfaces, its algebra on the circle is split semisimple with the
projector traces of the Verlinde algebra; so it is the Verlinde theory, and its algebra is
`ℂ ⊗ K₀(Q)`, the trace being the multiplicity of the unit object.

## Main statements

* `Verlinde.exists_linearEquiv_complexification`
* `Verlinde.isVerlindeTheory_and_exists_grothendieckRing_linearEquiv`
-/

open CategoryTheory MonoidalCategory QuantumGroup BordismB
open scoped TensorProduct

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ) {s : ℂˣ}
  [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
    𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}

/-- The semisimple algebra of the complex functions on the weights of level `k` with the
projector traces, in which the Verlinde ring lies. -/
private noncomputable abbrev weightAlgebra :=
  CommFrobAlgCat.ofTraces fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)

/-- The Grothendieck algebra of the category of a quantum group and the Verlinde ring with
complex coefficients are the algebra of the functions on the weights of level `k`, the
multiplicity of the unit object going to the trace of the Verlinde algebra. -/
theorem exists_linearEquiv_complexification (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ) :
    (∃ e : ℂ ⊗[ℤ] ring C k ≃ₗ[ℂ] weightAlgebra C k,
      ∀ (z : ℂ) (a : ring C k), e (z ⊗ₜ a) = z • a.1) ∧
    ∃ Ψ : ℂ ⊗[ℤ] TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)) ≃ₗ[ℂ]
        weightAlgebra C k,
      Ψ (1 ⊗ₜ 1) = 1 ∧
      (∀ a b : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)),
        Ψ (1 ⊗ₜ (a * b)) = Ψ (1 ⊗ₜ a) * Ψ (1 ⊗ₜ b)) ∧
      ∀ X : Tilting.quantumGroupCategory C (s ^ C.index),
        Coalgebra.counit (R := ℂ) (Ψ (1 ⊗ₜ TensorCat.GrothendieckRing.mk X)) =
          (Module.finrank ℂ (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) : ℂ) := by
  classical
  have hfus := hmod.1.1
  have : Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))) :=
    hmod.2.1
  let _ := Fintype.ofFinite
    (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))
  obtain ⟨e, hd, hS⟩ := exists_equiv_sMatrix_eq C hC k hs hθ
  obtain ⟨Ψ₀, h1, hmul, htr, hval⟩ := hmod.exists_linearEquiv_grothendieckRing
  let G : (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)) → ℂ) ≃ₗ[ℂ]
      weightAlgebra C k :=
    LinearEquiv.funCongrLeft ℂ ℂ e
  have hG : ∀ f σ, G f σ = f (e σ) := fun f σ => rfl
  let Ψ := Ψ₀.trans G
  have hΨ1 : Ψ (1 ⊗ₜ 1) = 1 := by
    funext σ
    change Ψ₀ (1 ⊗ₜ 1) (e σ) = 1
    rw [h1, Pi.one_apply]
  have hΨmul : ∀ a b, Ψ (1 ⊗ₜ (a * b)) = Ψ (1 ⊗ₜ a) * Ψ (1 ⊗ₜ b) := fun a b => by
    funext σ
    exact congrFun (hmul a b) (e σ)
  -- the images of the simple classes are the classes of the Verlinde ring
  obtain ⟨b, hb⟩ := TensorCat.GrothendieckRing.exists_basis_simpleClass ℂ
    (C := Tilting.quantumGroupCategory C (s ^ C.index))
  let v : {σ // σ ∈ levelWeights C k} → weightAlgebra C k :=
    fun x => simpleClass C k x.1
  have hv : ∀ x, Ψ (1 ⊗ₜ b (e x)) = v x := fun x => by
    funext σ
    change Ψ₀ (1 ⊗ₜ b (e x)) (e σ) = _
    rw [hb, hval, TensorCat.sMatrix_symm, hS, hd]
    exact mul_div_cancel_left₀ _ (hd σ ▸ TensorCat.ribbonScalarDim_ne_zero ℂ θ (e σ).out)
  let bV : Module.Basis {σ // σ ∈ levelWeights C k} ℂ (weightAlgebra C k) :=
    ((Algebra.TensorProduct.basis ℂ b).map Ψ).reindex e.symm
  have hbV : ∀ x, bV x = v x := fun x => by
    simp [bV, hv]
  let ψ : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)) →+*
      weightAlgebra C k :=
    { toFun := fun a => Ψ (1 ⊗ₜ a)
      map_one' := hΨ1
      map_mul' := hΨmul
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add] }
  have hring : ∀ a ∈ ring C k, ∃ c : {σ // σ ∈ levelWeights C k} → ℤ, ∑ x, c x • v x = a := by
    intro a ha
    have hle : ring C k ≤ ψ.range := by
      refine Subring.closure_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨b (e ⟨x, hx⟩), hv ⟨x, hx⟩⟩
    obtain ⟨y, rfl⟩ := hle ha
    refine ⟨fun x => b.repr y (e x), ?_⟩
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun x _ => by rw [map_zsmul]; exact congrArg _ (hv x).symm
  refine ⟨?_, Ψ, hΨ1, hΨmul, fun X => ?_⟩
  · have : Nonempty {σ // σ ∈ levelWeights C k} :=
      ⟨e.symm (TensorCat.SimpleClass.unit ℂ (Tilting.quantumGroupCategory C (s ^ C.index)))⟩
    exact Subring.exists_linearEquiv_tensor (ring C k) v
      (by simpa only [← funext hbV] using bV.linearIndependent)
      (Module.finrank_eq_card_basis bV).symm
      (fun x => Subring.subset_closure ⟨x.1, x.2, rfl⟩) hring
  · rw [LevelWeights.counit_eq_sum, ← htr X, ← e.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [projectorTrace_eq_sinWeylDim_sq_div hC, Complex.ofReal_div, Complex.ofReal_pow, hd,
      hmod.1.premodularDim_eq_sum, ← e.sum_comp, ← Finset.sum_coe_sort]
    simp only [hd, Complex.ofReal_sum, Complex.ofReal_pow]
    rfl

/-- **A theory with the Verlinde numbers is the Verlinde theory**, and the value of it on the
circle is also the complexified Grothendieck ring of the category of the quantum group, the
trace of a class being the multiplicity of the unit object. -/
theorem isVerlindeTheory_and_exists_grothendieckRing_linearEquiv (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    (R : TQFT 1 (ModuleCat.{0} ℂ))
    (hR : ∀ g : ℕ, R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      number C k g) :
    IsVerlindeTheory C k R ∧
      ∃ γ : ℂ ⊗[ℤ] TensorCat.GrothendieckRing
          (Tilting.quantumGroupCategory C (s ^ C.index)) ≃ₗ[ℂ] R.obj circle,
        γ (1 ⊗ₜ 1) = R.circleUnit 1 ∧
        (∀ a b : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)),
          γ (1 ⊗ₜ (a * b)) = R.circleMul (γ (1 ⊗ₜ a) ⊗ₜ γ (1 ⊗ₜ b))) ∧
        ∀ X : Tilting.quantumGroupCategory C (s ^ C.index),
          R.circleCounit (γ (1 ⊗ₜ TensorCat.GrothendieckRing.mk X)) =
            (Module.finrank ℂ (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) : ℂ) := by
  classical
  obtain ⟨⟨e, he⟩, Ψ, h1, hmul, htr⟩ := exists_linearEquiv_complexification C k hC hs hθ hmod
  obtain ⟨Φ, hΦ⟩ := FrobeniusAlgebra.exists_algEquiv_pi_of_counit_pow
    (B := TQFT.circleAlgebra R)
    (θ := fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ))
    (fun σ => Complex.ofReal_ne_zero.2 (LevelWeights.projectorTrace_pos C k σ.2).ne') fun g =>
      ((TQFT.circleCounit_handle_pow (TQFT.isHom_circleAlgebraEquiv R) g).symm.trans
        (hR g)).trans (LevelWeights.number_eq_sum C k g)
  -- the algebra on the circle is the algebra of the functions on the weights
  let L : weightAlgebra C k ≃ₗ[ℂ] R.obj circle :=
    (Φ.toLinearEquiv.symm : _ ≃ₗ[ℂ] TQFT.circleAlgebra R).trans (TQFT.circleAlgebraEquiv R).symm
  have hL1 : L 1 = R.circleUnit 1 := by
    exact (map_one Φ.symm).trans ((map_one (algebraMap ℂ (TQFT.circleAlgebra R))).symm.trans
      (LinearMap.congr_fun (TQFT.linearMap_circleAlgebra R) 1))
  have hLmul : ∀ f g, L (f * g) = R.circleMul (L f ⊗ₜ L g) := fun f g => by
    exact (map_mul Φ.symm f g).trans ((LinearMap.mul'_apply).symm.trans
      (LinearMap.congr_fun (TQFT.mul'_circleAlgebra R) _))
  have hLε : ∀ f, R.circleCounit (L f) = Coalgebra.counit (R := ℂ) f := fun f => by
    change Coalgebra.counit (R := ℂ) (Φ.symm f) = _
    rw [hΦ, LevelWeights.counit_eq_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun (Φ.apply_symm_apply f) i)
  refine ⟨⟨hC.1, hC.2.1, e.trans L, ?_, fun a b => ?_, fun a => ?_⟩,
    Ψ.trans L, ?_, fun a b => ?_, fun X => ?_⟩
  · rw [LinearEquiv.trans_apply, he, one_smul]
    exact hL1
  · simp only [LinearEquiv.trans_apply, he, one_smul]
    exact hLmul _ _
  · rw [LinearEquiv.trans_apply, he, one_smul, hLε]
  · rw [LinearEquiv.trans_apply, h1, hL1]
  · simp only [LinearEquiv.trans_apply, hmul, hLmul]
  · rw [LinearEquiv.trans_apply, hLε, htr]

end Verlinde
