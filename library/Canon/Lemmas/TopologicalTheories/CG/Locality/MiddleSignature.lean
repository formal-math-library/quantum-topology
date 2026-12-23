/-
The signature at a character on a nerve is that on a real eigenspace of the cohomology.
-/
import Canon.Lemmas.CassonGordon.SliceBound.FixedWeight
import Canon.Lemmas.TopologicalTheories.CG.Locality.CharacterForm
import Canon.Lemmas.TopologicalTheories.CG.Locality.MiddleDegree
import Canon.Lemmas.TopologicalTheories.CG.Locality.ReadClasses
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The middle signature at a character

Real cocycles of a nerve are real combinations of rational ones.  So the middle cocycles of a
nerve of a closed oriented four-manifold map onto the real cohomology, and the signature of the
translated cup product at a character becomes, up to the multiplicity, twice the signature of the
intersection form on the real eigenspace of the character.

## Main results

* `FarTopology.CG.mem_span_rat_kernel`: real kernels of rational matrices.
* `FarTopology.CG.mult_mul_signatureOn_translated`.
-/

open Matrix AlgebraicTopology TopologicalFour.LTwo FarTopology.Rho.Duality TensorProduct
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.CG

/-- The extension of a rational vector to a real one. -/
def castVector (I : Type*) : (I → ℚ) →ₗ[ℚ] (I → ℝ) :=
  ((Algebra.linearMap ℚ ℝ).compLeft I)

/-- The value of an extended vector. -/
theorem castVector_apply {I : Type*} (u : I → ℚ) (i : I) : castVector I u i = (u i : ℝ) := rfl

/-- The real combinations of the rational kernel. -/
def realKernelMap {I J : Type*} [Fintype I] (M : Matrix J I ℚ) :
    (ℝ ⊗[ℚ] LinearMap.ker M.mulVecLin) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.liftBaseChange ℝ (castVector I ∘ₗ (LinearMap.ker M.mulVecLin).subtype)

/-- **A real vector killed by a rational matrix is a real combination of rational ones.** -/
theorem mem_span_rat_kernel {I J : Type*} [Fintype I] (M : Matrix J I ℚ) {a : I → ℝ}
    (ha : M.map (Rat.cast : ℚ → ℝ) *ᵥ a = 0) : a ∈ LinearMap.range (realKernelMap M) := by
  classical
  set W := Submodule.span ℚ (Set.range a)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range a)
  let b := Module.finBasis ℚ W
  have hmem : ∀ v, a v ∈ W := fun v => Submodule.subset_span ⟨v, rfl⟩
  let q : Fin (Module.finrank ℚ W) → I → ℚ := fun i v => b.repr ⟨a v, hmem v⟩ i
  have hq : ∀ v, a v = ∑ i, (q i v : ℝ) * (b i : ℝ) := fun v => by
    have h := congrArg (fun w : W => (w : ℝ)) (b.sum_repr ⟨a v, hmem v⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def]
  have hker : ∀ i, q i ∈ LinearMap.ker M.mulVecLin := by
    intro i
    refine LinearMap.mem_ker.2 (funext fun j => ?_)
    have hsum : ∑ k, (M *ᵥ q k) j • b k = 0 := Subtype.ext (by
      have h := congrFun ha j
      simp only [mulVec, dotProduct, Matrix.map_apply, hq, Finset.mul_sum, Pi.zero_apply] at h
      rw [Finset.sum_comm] at h
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, Rat.smul_def, mulVec,
        dotProduct]
      push_cast
      simpa only [Finset.sum_mul, mul_assoc] using h)
    exact Fintype.linearIndependent_iff.1 b.linearIndependent _ hsum i
  refine ⟨∑ i, (b i : ℝ) ⊗ₜ (⟨q i, hker i⟩ : LinearMap.ker M.mulVecLin), ?_⟩
  funext v
  rw [map_sum, Finset.sum_apply, hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realKernelMap, LinearMap.liftBaseChange_tmul]
  simp [castVector_apply, mul_comm]

/-- The real combinations of the rational kernel are killed. -/
theorem mulVec_realKernelMap {I J : Type*} [Fintype I] (M : Matrix J I ℚ)
    (x : ℝ ⊗[ℚ] LinearMap.ker M.mulVecLin) :
    M.map (Rat.cast : ℚ → ℝ) *ᵥ realKernelMap M x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, mulVec_zero]
  | add x y hx hy => rw [map_add, mulVec_add, hx, hy, add_zero]
  | tmul r u =>
    rw [realKernelMap, LinearMap.liftBaseChange_tmul, mulVec_smul]
    refine smul_eq_zero_of_right r (funext fun j => ?_)
    have h := congrFun (LinearMap.mem_ker.1 u.2) j
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply] at h
    simp only [mulVec, dotProduct, LinearMap.comp_apply, Submodule.coe_subtype, castVector_apply,
      Matrix.map_apply, Pi.zero_apply]
    exact_mod_cast h

variable {X : Type} [MetricSpace X] [CompactSpace X] {ε : ℝ} (N : Nerve X ε)
  {G : Type} [CommGroup G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]
  [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop} {z : singularChain X 4}

/-- **The signature of the middle block at a character is that on the real eigenspace.** -/
theorem mult_mul_signatureOn_translated (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation (translation (X := X) g) O O)
    (hz : IsOrientedFundamentalChain O Set.univ z)
    {σ : Representation ℝ G (ℝ ⊗[ℚ] singularCohomologyB ℚ X ℚ 2)}
    (hσ : ∀ g (r : ℝ) x, σ g (r ⊗ₜ x) = r ⊗ₜ cohomologyRep G X 2 g x) (χ : G →* Circle) :
    (MonoidAlgebra.eigenMultiplicity χ 1 : ℤ) *
        (realForm (∑ g, (χ g : ℂ) • ((translatedForm (symmetrise (cupMatrix N z))
          (translations N) g).submatrix (middleIndex N (m := 4) (k := 2) rfl)
            (middleIndex N rfl)).map (Rat.castHom ℂ))).signatureOn
          (LinearMap.ker (((opBlock (N.tupleBdry 2)).map (Rat.castHom ℂ)).mulVecLin.restrictScalars
            ℝ)) =
      2 * ((Oriented.selfPairing hO (k := 2) rfl).baseChange ℝ).signatureOn
        (LinearMap.BilinForm.eigenPart χ σ 1) := by
  classical
  set B := Oriented.selfPairing hO (k := 2) rfl with hB
  have := Oriented.finiteDimensional_middle hO (by norm_num) (show 2 + 2 = 4 from rfl)
  set C := B.baseChange ℝ with hC
  have hBs : B.IsSymm := Oriented.selfPairing_isSymm hO rfl even_two
  have hρ : ∀ g x y, B (cohomologyRep G X 2 g x) (cohomologyRep G X 2 g y) = B x y :=
    fun g => Oriented.selfPairing_cohomologyRep hO hgO rfl g
  have hCt : ∀ (r s : ℝ) x y, C (r ⊗ₜ x) (s ⊗ₜ y) = (B x y : ℝ) * (r * s) := fun r s x y => by
    rw [hC, LinearMap.BilinForm.baseChange_tmul, Rat.smul_def]
  have hCs : C.IsSymm := ⟨fun x y => by
    suffices h : LinearMap.flip C = C from (LinearMap.congr_fun₂ h x y).symm
    ext u v
    simp [hCt, hBs.eq v u]⟩
  have hCσ : ∀ g x y, C (σ g x) (σ g y) = C x y := fun g x y => by
    suffices h : C.compl₁₂ (σ g) (σ g) = C from LinearMap.congr_fun₂ h x y
    ext u v
    simp [hσ, hCt, hρ]
  set Φ : G → Matrix (N.Tuple 2) (N.Tuple 2) ℚ := fun g =>
    (translatedForm (symmetrise (cupMatrix N z)) (translations N) g).submatrix
      (middleIndex N (m := 4) (k := 2) rfl) (middleIndex N rfl) with hΦ
  set ι : (ℝ ⊗[ℚ] nerveCocycles N 2) →ₗ[ℝ] (N.Tuple 2 → ℝ) :=
    realKernelMap (opBlock (N.tupleBdry 2)) with hι
  set π := (classMap N 2).baseChange ℝ with hπ
  have hιt : ∀ (r : ℝ) (u : nerveCocycles N 2), ι (r ⊗ₜ u) = r • castVector _ u.1 :=
    fun r u => LinearMap.liftBaseChange_tmul _ _ r u
  have hval : ∀ g (x y : ℝ ⊗[ℚ] nerveCocycles N 2), ι x ⬝ᵥ ((Φ g).map (Rat.cast : ℚ → ℝ) *ᵥ ι y) =
      C (π x) (σ g (π y)) := by
    intro g x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      rw [map_add ι, map_add π, add_dotProduct, hx, hx', map_add C, LinearMap.add_apply]
    | tmul r u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        rw [map_add ι, map_add π, mulVec_add, dotProduct_add, hy, hy', map_add, map_add]
      | tmul s v =>
        have h := congrArg (fun q : ℚ => (q : ℝ)) (dotProduct_translatedForm hO hgO hz g u v)
        rw [hπ, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hσ, hCt, ← h, hιt, hιt,
          smul_dotProduct, mulVec_smul, dotProduct_smul]
        simp only [dotProduct, mulVec,
          castVector_apply, Matrix.map_apply, smul_eq_mul, hΦ, middleIndex,
          Matrix.submatrix_apply]
        push_cast
        ring_nf
        rfl
  let p : ((ℝ ⊗[ℚ] nerveCocycles N 2) × (ℝ ⊗[ℚ] nerveCocycles N 2)) →ₗ[ℝ] (N.Tuple 2 → ℂ) :=
    (Complex.ofRealCLM.toLinearMap.compLeft (N.Tuple 2)) ∘ₗ ι ∘ₗ LinearMap.fst ℝ _ _ +
      ((Complex.I • Complex.ofRealCLM).toLinearMap.compLeft (N.Tuple 2)) ∘ₗ ι ∘ₗ
        LinearMap.snd ℝ _ _
  have hp : ∀ x v, p x v = (ι x.1 v : ℂ) + Complex.I * (ι x.2 v : ℂ) := fun x v => by
    simp [p]
  have hmul : ∀ (w : N.Tuple 2 → ℂ) (j : N.Tuple 3),
      ((opBlock (N.tupleBdry 2)).map (Rat.castHom ℂ) *ᵥ w) j =
        ((((opBlock (N.tupleBdry 2)).map (Rat.cast : ℚ → ℝ)) *ᵥ fun v => (w v).re) j : ℂ) +
          Complex.I *
            ((((opBlock (N.tupleBdry 2)).map (Rat.cast : ℚ → ℝ)) *ᵥ fun v => (w v).im) j : ℂ) :=
    fun w j => by
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      conv_lhs => rw [← Complex.re_add_im (w v)]
      push_cast
      simp only [eq_ratCast]
      ring
  rw [← mult_mul_signatureOn_characterForm hCs hCσ χ]
  congr 1
  refine LinearMap.BilinForm.signatureOn_eq_of_pullback _ _ (p := p) (p' := π.prodMap π)
    ?_ ?_ fun x => ?_
  · refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun j => ?_)
      show ((opBlock (N.tupleBdry 2)).map (Rat.castHom ℂ) *ᵥ p x) j = 0
      rw [hmul]
      have e1 : (fun v => (p x v).re) = ι x.1 := funext fun v => by simp [hp]
      have e2 : (fun v => (p x v).im) = ι x.2 := funext fun v => by simp [hp]
      have hk : ∀ u, (opBlock (N.tupleBdry 2)).map (Rat.cast : ℚ → ℝ) *ᵥ ι u = 0 :=
        fun u => mulVec_realKernelMap _ u
      rw [e1, e2, hk, hk]
      simp
    · have hj : ∀ j, ((opBlock (N.tupleBdry 2)).map (Rat.castHom ℂ) *ᵥ w) j = 0 := fun j =>
        congrFun (LinearMap.mem_ker.1 hw) j
      obtain ⟨x, hx⟩ := mem_span_rat_kernel (opBlock (N.tupleBdry 2)) (a := fun v => (w v).re)
        (funext fun j => by
          have h := congrArg Complex.re (hj j)
          rw [hmul] at h
          simpa using h)
      obtain ⟨y, hy⟩ := mem_span_rat_kernel (opBlock (N.tupleBdry 2)) (a := fun v => (w v).im)
        (funext fun j => by
          have h := congrArg Complex.im (hj j)
          rw [hmul] at h
          simpa using h)
      exact ⟨(x, y), funext fun v => by
        rw [hp, show ι x = _ from hx, show ι y = _ from hy, mul_comm Complex.I]
        exact Complex.re_add_im (w v)⟩
  · exact LinearMap.range_eq_top.2 (Prod.map_surjective.2
      ⟨LinearMap.lTensor_surjective ℝ (classMap_surjective (N := N) 1),
        LinearMap.lTensor_surjective ℝ (classMap_surjective (N := N) 1)⟩)
  · rw [realForm_apply, characterForm_apply, map_sub, map_add]
    simp only [LinearMap.prodMap_apply, (apply_weights C σ χ _ _).1, (apply_weights C σ χ _ _).2,
      ← hval, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [dotProduct, mulVec, Finset.mul_sum,
      Complex.re_sum, Pi.star_apply, Matrix.map_apply, hp, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    simp [hΦ, Complex.mul_re, Complex.mul_im]
    ring

end FarTopology.CG

end
