/-
Connes fusion of spatial tensor products.
-/
import Canon.Lemmas.VonNeumann.ActionInstances
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Fusion of tensor products

Connes fusion commutes with spatial tensor products: if `X` and `Y` are tensor products of
bimodules `Xᵢ`, `Yᵢ` over `N₁ ⊗̄ N₂`, on a standard form that is the tensor product of two, then
`X ⊠ Y` is the Hilbert tensor product of the `Xᵢ ⊠ Yᵢ`. Over scalars fusion is the Hilbert tensor
product.

## Main results

* `VonNeumannAlgebra.StandardForm.mem_boundedVectors_of_generators`: bounded vectors are tested
  on generators.
* `VonNeumannAlgebra.RelativeTensorProduct.exists_tensorEquiv`: fusion of tensor products.
* `VonNeumannAlgebra.IsScalar.exists_fusionEquiv`: fusion over scalars.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

open HilbertTensor StandardForm

/-- Two families with the same inner products and dense spans differ by a unitary. -/
theorem exists_unitary_of_inner_eq {ι : Type*} {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (f : ι → E) (g : ι → F) (h : ∀ i j, ⟪f i, f j⟫_ℂ = ⟪g i, g j⟫_ℂ)
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set E))
    (hg : Dense (Submodule.span ℂ (Set.range g) : Set F)) :
    ∃ e : E ≃ₗᵢ[ℂ] F, ∀ i, e (f i) = g i := by
  let a : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ f
  let b : (ι →₀ ℂ) →ₗ[ℂ] F := Finsupp.linearCombination ℂ g
  have hab : ∀ x, ‖b x‖ = ‖a x‖ := fun x => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    simp only [a, b, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  have hker : LinearMap.ker a ≤ LinearMap.ker b := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, hab, hx, norm_zero]
  have hra : LinearMap.range a = Submodule.span ℂ (Set.range f) :=
    Finsupp.range_linearCombination (R := ℂ) (v := f)
  let c : LinearMap.range a →ₗ[ℂ] F :=
    ((LinearMap.ker a).liftQ b hker).comp a.quotKerEquivRange.symm.toLinearMap
  have hc : ∀ x, c ⟨a x, LinearMap.mem_range_self a x⟩ = b x := fun x => by
    show ((LinearMap.ker a).liftQ b hker) (a.quotKerEquivRange.symm ⟨a x, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hcn : ∀ z, ‖c z‖ = ‖z‖ := by
    rintro ⟨_, x, rfl⟩
    rw [hc, hab]
    rfl
  let C := c.mkContinuous 1 fun z => by rw [one_mul, hcn]
  let i := (LinearMap.range a).subtypeL
  have hd : DenseRange i := by
    show Dense (Set.range ((↑) : LinearMap.range a → E))
    rw [Subtype.range_coe_subtype]
    exact (hra ▸ hf :)
  have hu : IsUniformInducing i := isUniformInducing_val _
  let Φ : E →L[ℂ] F := C.extend i
  have hΦ : ∀ z : LinearMap.range a, Φ z = c z := fun z =>
    ContinuousLinearMap.extend_eq C hd hu z
  let Ψ : E →ₗᵢ[ℂ] F := ⟨Φ.toLinearMap, fun v =>
    hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z => by
      show ‖Φ z‖ = _
      rw [hΦ, hcn]
      rfl⟩
  have hΨ : ∀ j, Ψ (f j) = g j := fun j => by
    have hj : a (Finsupp.single j 1) = f j := by simp [a]
    show Φ (f j) = g j
    rw [← hj, hΦ ⟨a (Finsupp.single j 1), LinearMap.mem_range_self a _⟩, hc]
    simp [b]
  refine ⟨LinearIsometryEquiv.ofSurjective Ψ (surjective_of_dense_range Ψ ?_), hΨ⟩
  refine hg.mono ?_
  show _ ≤ LinearMap.range Ψ.toLinearMap
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨_, hΨ j⟩

variable {H K L : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- The right action of a bimodule as a linear map. -/
def Bimodule.rightLinear (X : Bimodule M N) : N.toStarSubalgebra →ₗ[ℂ] (X.space →L[ℂ] X.space) where
  toFun y := (X.right y).unop
  map_add' y z := by rw [map_add, MulOpposite.unop_add]
  map_smul' c y := by rw [map_smul, MulOpposite.unop_smul]; rfl

/-- The value of `rightLinear`. -/
theorem Bimodule.rightLinear_apply (X : Bimodule M N) (y : N.toStarSubalgebra) :
    X.rightLinear y = (X.right y).unop := rfl

/-- The set of elements of `N` whose right actions an operator intertwines is closed under
adjoint limits of bounded families. -/
theorem Bimodule.comp_rightLinear_eq_of_tendsto {M' : VonNeumannAlgebra L} (Y : Bimodule M' N)
    (X : Bimodule M N) (ξ : Y.space →L[ℂ] X.space) {α : Type*} {l : Filter α} [l.NeBot]
    {d : α → N.toStarSubalgebra} {z : N.toStarSubalgebra}
    (hd : ∀ a, ξ ∘L Y.rightLinear (d a) = X.rightLinear (d a) ∘L ξ)
    (hball : ∀ a, ‖(d a : K →L[ℂ] K)‖ ≤ 1) (hlim : Tendsto (fun a => toWOT (d a)) l (𝓝 (toWOT z))) :
    ξ ∘L Y.rightLinear z = X.rightLinear z ∘L ξ := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  have h1 := IsNormalMap.tendsto Y.rightLinear Y.right_normal (.of_forall hball) hlim v
    (ContinuousLinearMap.adjoint ξ w)
  have h2 := IsNormalMap.tendsto X.rightLinear X.right_normal (.of_forall hball) hlim (ξ v) w
  simp only [ContinuousLinearMap.adjoint_inner_left] at h1
  exact tendsto_nhds_unique h1 (h2.congr fun a =>
    congrArg (fun A : Y.space →L[ℂ] X.space => ⟪w, A v⟫_ℂ) (hd a).symm)

/-- An operator between bimodules intertwines the right actions as soon as it does so on
generators and their adjoints. -/
theorem Bimodule.comp_right_of_generators {M' : VonNeumannAlgebra L} {G : Set (K →L[ℂ] K)}
    (hG : N ≤ generated G) (Y : Bimodule M' N) (X : Bimodule M N) (ξ : Y.space →L[ℂ] X.space)
    (h : ∀ s ∈ G, ∃ y : N.toStarSubalgebra, (y : K →L[ℂ] K) = s ∧
      ξ ∘L (Y.right y).unop = (X.right y).unop ∘L ξ ∧
      ξ ∘L (Y.right (star y)).unop = (X.right (star y)).unop ∘L ξ) :
    ∀ y, ξ ∘L (Y.right y).unop = (X.right y).unop ∘L ξ := by
  classical
  set rS := Y.rightLinear with hrS
  set rX := X.rightLinear with hrX
  let T : N.toStarSubalgebra → Prop := fun y => ξ ∘L rS y = rX y ∘L ξ
  have hmul : ∀ {y z}, T y → T z → T (y * z) := fun {y z} hy hz => by
    have e₁ : rS (y * z) = rS z ∘L rS y := by
      show (Y.right (y * z)).unop = _
      rw [map_mul, MulOpposite.unop_mul]
      rfl
    have e₂ : rX (y * z) = rX z ∘L rX y := by
      show (X.right (y * z)).unop = _
      rw [map_mul, MulOpposite.unop_mul]
      rfl
    show ξ ∘L rS (y * z) = rX (y * z) ∘L ξ
    rw [e₁, e₂, ← ContinuousLinearMap.comp_assoc, hz, ContinuousLinearMap.comp_assoc, hy,
      ← ContinuousLinearMap.comp_assoc]
  have hc : ∀ c : ℂ, T (algebraMap ℂ N.toStarSubalgebra c) := fun c => by
    show ξ ∘L (Y.right (algebraMap ℂ N.toStarSubalgebra c)).unop =
      (X.right (algebraMap ℂ N.toStarSubalgebra c)).unop ∘L ξ
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  have hcont : IsClosed {y | T y} := isClosed_eq
    ((ContinuousLinearMap.compL ℂ Y.space Y.space X.space ξ).continuous.comp
      (AddMonoidHomClass.continuous_of_bound rS 1 fun y => by
        rw [one_mul]; exact Y.right_normal.1 y))
    (((ContinuousLinearMap.compL ℂ Y.space X.space X.space).flip ξ).continuous.comp
      (AddMonoidHomClass.continuous_of_bound rX 1 fun y => by
        rw [one_mul]; exact X.right_normal.1 y))
  let E : StarSubalgebra ℂ N.toStarSubalgebra :=
    { carrier := {y | T y ∧ T (star y)}
      mul_mem' := fun {y z} hy hz => ⟨hmul hy.1 hz.1, by rw [star_mul]; exact hmul hz.2 hy.2⟩
      one_mem' := ⟨by simpa using hc 1, by simpa using hc 1⟩
      add_mem' := fun {y z} hy hz => by
        refine ⟨?_, ?_⟩
        · show ξ ∘L rS (y + z) = rX (y + z) ∘L ξ
          rw [map_add, map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hy.1,
            hz.1]
        · show ξ ∘L rS (star (y + z)) = rX (star (y + z)) ∘L ξ
          rw [star_add, map_add, map_add, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.add_comp, hy.2, hz.2]
      zero_mem' := ⟨by simpa using hc 0, by simpa using hc 0⟩
      algebraMap_mem' := fun c => ⟨hc c, by rw [← algebraMap_star_comm]; exact hc _⟩
      star_mem' := fun {y} hy => ⟨hy.2, by rw [star_star]; exact hy.1⟩ }
  refine fun x => (mem_of_generators hG E
    (hcont.inter (hcont.preimage continuous_star))
    (fun s hs => (h s hs).imp fun y hy => ⟨hy.2, hy.1⟩) (fun c y hc' hball hlim => ?_) x).1
  refine ⟨Y.comp_rightLinear_eq_of_tendsto X ξ (fun a => (hc' a).1) hball hlim, ?_⟩
  refine Y.comp_rightLinear_eq_of_tendsto X ξ (l := atTop) (d := fun a => star (c a))
    (fun a => (hc' a).2) (fun a => ?_) ?_
  · show ‖star (c a : K →L[ℂ] K)‖ ≤ 1
    rw [norm_star]
    exact hball a
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hlim ⊢
    intro v w
    have h' := (Complex.continuous_conj.tendsto _).comp (hlim w v)
    show Tendsto (fun a => ⟪w, star (c a : K →L[ℂ] K) v⟫_ℂ) atTop
      (𝓝 ⟪w, star (y : K →L[ℂ] K) v⟫_ℂ)
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [← inner_conj_symm (((y : K →L[ℂ] K)) w) v]
    exact h'.congr fun a => inner_conj_symm _ _

/-- An operator out of the standard space is a bounded vector as soon as it commutes with the
right actions of generators and their adjoints. -/
theorem StandardForm.mem_boundedVectors_of_generators {G : Set (K →L[ℂ] K)}
    (hG : N ≤ generated G) (S : StandardForm N) (X : Bimodule M N) (ξ : S.space →L[ℂ] X.space)
    (h : ∀ s ∈ G, ∃ y : N.toStarSubalgebra, (y : K →L[ℂ] K) = s ∧
      ξ ∘L (S.right y).unop = (X.right y).unop ∘L ξ ∧
      ξ ∘L (S.right (star y)).unop = (X.right (star y)).unop ∘L ξ) :
    ξ ∈ S.boundedVectors X :=
  mem_boundedVectors.2 (S.toBimodule.comp_right_of_generators hG X ξ h)

/-- The adjoint of `x ⊗ 1`. -/
theorem star_leftFactor {M : VonNeumannAlgebra H} (N : VonNeumannAlgebra K)
    (x : M.toStarSubalgebra) : star (leftFactor N x) = leftFactor N (star x) := Subtype.ext <| by
  show star (leftAmp (x : H →L[ℂ] H)) = leftAmp (star (x : H →L[ℂ] H))
  rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one]

/-- The adjoint of `1 ⊗ y`. -/
theorem star_rightFactor (M : VonNeumannAlgebra H) {N : VonNeumannAlgebra K}
    (y : N.toStarSubalgebra) : star (rightFactor M y) = rightFactor M (star y) := Subtype.ext <| by
  show star (rightAmp (y : K →L[ℂ] K)) = rightAmp (star (y : K →L[ℂ] K))
  rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one]

omit [CompleteSpace H] [CompleteSpace K] in
/-- The pure tensor moves continuously. -/
theorem norm_map_tensorVector_sub_le (a : H →L[ℂ] H) (b : K →L[ℂ] K) (hb : ‖b‖ ≤ 1) (u : H)
    (v : K) : ‖map a b (tensorVector u v) - tensorVector u v‖ ≤
      ‖a u - u‖ * ‖v‖ + ‖u‖ * ‖b v - v‖ := by
  have hd : map a b (tensorVector u v) - tensorVector u v =
      tensorVector (a u - u) (b v) + tensorVector u (b v - v) := by
    rw [map_tensorVector]
    simp only [← tensorCLM_apply, map_sub, sub_apply]
    abel
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
  rw [norm_tensorVector]
  exact mul_le_mul_of_nonneg_left (b.le_of_opNorm_le hb v |>.trans (by rw [one_mul]))
    (norm_nonneg _)

omit [CompleteSpace H] [CompleteSpace K] in
/-- Contractions that tend to one pointwise have tensor products that do so. -/
theorem tendsto_map_sub {α β : Type u} {l : Filter α} {l' : Filter β}
    (e : α → (H →L[ℂ] H)) (f : β → (K →L[ℂ] K)) (he : ∀ i, ‖e i‖ ≤ 1) (hf : ∀ j, ‖f j‖ ≤ 1)
    (he0 : ∀ u, Tendsto (fun i => e i u - u) l (𝓝 0))
    (hf0 : ∀ v, Tendsto (fun j => f j v - v) l' (𝓝 0)) (w : HilbertTensor H K) :
    Tendsto (fun p : α × β => map (e p.1) (f p.2) w - w) (l ×ˢ l') (𝓝 0) := by
  have hn : ∀ p : α × β, ‖map (e p.1) (f p.2)‖ ≤ 1 := fun p =>
    (norm_map_le _ _).trans (mul_le_one₀ (he _) (norm_nonneg _) (hf _))
  have hpure : ∀ u v, Tendsto
      (fun p : α × β => map (e p.1) (f p.2) (tensorVector u v) - tensorVector u v) (l ×ˢ l')
      (𝓝 0) := fun u v => by
    refine squeeze_zero_norm (fun p => norm_map_tensorVector_sub_le (e p.1) (f p.2) (hf p.2) u v) ?_
    have h1 := ((he0 u).norm.comp (tendsto_fst (f := l) (g := l'))).mul_const ‖v‖
    have h2 := ((hf0 v).norm.comp (tendsto_snd (f := l) (g := l'))).const_mul ‖u‖
    simpa using h1.add h2
  have hsub : ∀ w ∈ Submodule.span ℂ (Set.range fun p : H × K => tensorVector p.1 p.2),
      Tendsto (fun p : α × β => map (e p.1) (f p.2) w - w) (l ×ˢ l') (𝓝 0) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      exact hpure u v
    | zero => simpa using tendsto_const_nhds
    | add a b _ _ ha hb => simpa [map_add, add_sub_add_comm] using ha.add hb
    | smul c a _ ha => simpa [map_smul, smul_sub] using ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨w', hw', hww⟩ := Metric.mem_closure_iff.1 (HilbertTensor.dense_span w) (r / 4)
    (by positivity)
  rw [dist_eq_norm] at hww
  filter_upwards [Metric.tendsto_nhds.1 (hsub w' hw') (r / 4) (by positivity)] with i hi
  rw [dist_zero_right] at hi ⊢
  have h : map (e i.1) (f i.2) w - w =
      map (e i.1) (f i.2) (w - w') + (map (e i.1) (f i.2) w' - w') - (w - w') := by
    rw [map_sub]; abel
  rw [h]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt ?_
  have := ((map (e i.1) (f i.2)).le_opNorm (w - w')).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hn i))
  linarith

namespace RelativeTensorProduct

variable {H₁ H₂ K₁ K₂ L₁ L₂ G J : Type u}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
  {N₁ : VonNeumannAlgebra K₁} {N₂ : VonNeumannAlgebra K₂}
  {P₁ : VonNeumannAlgebra L₁} {P₂ : VonNeumannAlgebra L₂}
  {M₀ : VonNeumannAlgebra G} {P₀ : VonNeumannAlgebra J}
  {S₁ : StandardForm N₁} {S₂ : StandardForm N₂} {S : StandardForm (spatialTensor N₁ N₂)}
  {X₁ : Bimodule M₁ N₁} {X₂ : Bimodule M₂ N₂} {X : Bimodule M₀ (spatialTensor N₁ N₂)}
  {Y₁ : Bimodule N₁ P₁} {Y₂ : Bimodule N₂ P₂} {Y : Bimodule (spatialTensor N₁ N₂) P₀}

/-- The tensor product of two bounded vectors is a bounded vector. -/
theorem tensor_mem_boundedVectors (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (hu₁ : ∀ y v, u ((S.right (leftFactor N₂ y)).unop v) = leftAmp (S₁.right y).unop (u v))
    (hu₂ : ∀ y v, u ((S.right (rightFactor N₁ y)).unop v) = rightAmp (S₂.right y).unop (u v))
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    (ha₁ : ∀ y v, a ((X.right (leftFactor N₂ y)).unop v) = leftAmp (X₁.right y).unop (a v))
    (ha₂ : ∀ y v, a ((X.right (rightFactor N₁ y)).unop v) = rightAmp (X₂.right y).unop (a v))
    (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) :
    (a.symm.toContinuousLinearEquiv : HilbertTensor X₁.space X₂.space →L[ℂ] X.space) ∘L
      map ξ₁.1 ξ₂.1 ∘L (u.toContinuousLinearEquiv : S.space →L[ℂ] _) ∈ S.boundedVectors X := by
  set ξ := (a.symm.toContinuousLinearEquiv : HilbertTensor X₁.space X₂.space →L[ℂ] X.space) ∘L
    map ξ₁.1 ξ₂.1 ∘L (u.toContinuousLinearEquiv : S.space →L[ℂ] _)
  have h₁ : ∀ y, ξ ∘L (S.right (leftFactor N₂ y)).unop =
      (X.right (leftFactor N₂ y)).unop ∘L ξ := fun y => by
    refine ContinuousLinearMap.ext fun v => a.injective ?_
    show a (a.symm (map ξ₁.1 ξ₂.1 (u ((S.right _).unop v)))) =
      a ((X.right _).unop (a.symm (map ξ₁.1 ξ₂.1 (u v))))
    rw [hu₁, ha₁, a.apply_symm_apply, a.apply_symm_apply]
    exact DFunLike.congr_fun (map_comp_leftAmp (p := ξ₁.1) (q := ξ₂.1)
      (mem_boundedVectors.1 ξ₁.2 y)) (u v)
  have h₂ : ∀ y, ξ ∘L (S.right (rightFactor N₁ y)).unop =
      (X.right (rightFactor N₁ y)).unop ∘L ξ := fun y => by
    refine ContinuousLinearMap.ext fun v => a.injective ?_
    show a (a.symm (map ξ₁.1 ξ₂.1 (u ((S.right _).unop v)))) =
      a ((X.right _).unop (a.symm (map ξ₁.1 ξ₂.1 (u v))))
    rw [hu₂, ha₂, a.apply_symm_apply, a.apply_symm_apply]
    exact DFunLike.congr_fun (map_comp_rightAmp (p := ξ₁.1) (q := ξ₂.1)
      (mem_boundedVectors.1 ξ₂.2 y)) (u v)
  refine S.mem_boundedVectors_of_generators (G := tensorGenerators N₁ N₂) le_rfl X ξ ?_
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨leftFactor N₂ ⟨y, hy⟩, rfl, h₁ _, (star_leftFactor N₂ ⟨y, hy⟩).symm ▸ h₁ _⟩
  · exact ⟨rightFactor N₁ ⟨y, hy⟩, rfl, h₂ _, (star_rightFactor N₁ ⟨y, hy⟩).symm ▸ h₂ _⟩

/-- The inner product of two tensor products of bounded vectors. -/
theorem innerN_tensor (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (hu₁ : ∀ x v, u (S.rep (leftFactor N₂ x) v) = leftAmp (S₁.rep x) (u v))
    (hu₂ : ∀ x v, u (S.rep (rightFactor N₁ x) v) = rightAmp (S₂.rep x) (u v))
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    {ξ₁ ξ₁' : S₁.boundedVectors X₁} {ξ₂ ξ₂' : S₂.boundedVectors X₂}
    {ξ ξ' : S.boundedVectors X} (hξ : ∀ v, a (ξ.1 v) = map ξ₁.1 ξ₂.1 (u v))
    (hξ' : ∀ v, a (ξ'.1 v) = map ξ₁'.1 ξ₂'.1 (u v)) :
    innerN ξ ξ' = leftFactor N₂ (innerN ξ₁ ξ₁') * rightFactor N₁ (innerN ξ₂ ξ₂') := by
  refine S.rep_injective (ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_)
  rw [inner_rep_innerN, ← a.inner_map_map, hξ, hξ', map_mul, mul_apply_eq_comp,
    ← u.inner_map_map v, hu₁, hu₂, ← mul_apply_eq_comp (leftAmp _) (rightAmp _), ← map_eq_mul,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_map,
    ← ContinuousLinearMap.comp_apply (map (ContinuousLinearMap.adjoint ξ₁.1) _),
    ← HilbertTensor.map_comp, ← rep_innerN, ← rep_innerN]

/-- The adjoint of a tensor product of bounded vectors. -/
theorem adjoint_tensor_apply (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    {q₁ : S₁.space →L[ℂ] X₁.space} {q₂ : S₂.space →L[ℂ] X₂.space} {q : S.space →L[ℂ] X.space}
    (hq : ∀ v, a (q v) = map q₁ q₂ (u v)) (v : X.space) :
    u (ContinuousLinearMap.adjoint q v) =
      map (ContinuousLinearMap.adjoint q₁) (ContinuousLinearMap.adjoint q₂) (a v) := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← adjoint_map, ContinuousLinearMap.adjoint_inner_right, ← u.apply_symm_apply w,
    u.inner_map_map, ContinuousLinearMap.adjoint_inner_right, ← a.inner_map_map, hq,
    u.apply_symm_apply]

/-- A finite sum of tensor products is the tensor product of the sums. -/
theorem map_sum_sum {α β : Type} [Fintype α] [Fintype β] (p : α → (X₁.space →L[ℂ] X₁.space))
    (q : β → (X₂.space →L[ℂ] X₂.space)) :
    map (∑ k, p k) (∑ l, q l) = ∑ k : α × β, map (p k.1) (q k.2) :=
  HilbertTensor.ext fun x y => by
    rw [sum_apply, Fintype.sum_prod_type, map_tensorVector, sum_apply, sum_apply]
    simp only [map_tensorVector]
    simp only [← tensorCLM_apply, map_sum, sum_apply]
    exact Finset.sum_comm

variable (F : RelativeTensorProduct S X Y)

/-- Elementary tensors whose first vector is a tensor product of bounded vectors are total. -/
theorem dense_span_tensor_first (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    (tb : S₁.boundedVectors X₁ → S₂.boundedVectors X₂ → S.boundedVectors X)
    (htb : ∀ ξ₁ ξ₂ v, a ((tb ξ₁ ξ₂).1 v) = map ξ₁.1 ξ₂.1 (u v)) :
    Dense (Submodule.span ℂ (Set.range fun p : (S₁.boundedVectors X₁ × S₂.boundedVectors X₂) ×
      Y.space => F.tmul (tb p.1.1 p.1.2) p.2) : Set F.toBimodule.space) := by
  set V := Submodule.span ℂ (Set.range fun p : (S₁.boundedVectors X₁ × S₂.boundedVectors X₂) ×
    Y.space => F.tmul (tb p.1.1 p.1.2) p.2)
  have hWc : IsClosed (V.topologicalClosure : Set F.toBimodule.space) :=
    Submodule.isClosed_topologicalClosure _
  obtain ⟨e₁, n₁, p₁, q₁, he₁, hle₁, hlim₁⟩ := exists_contractions_tendsto_one S₁ X₁
  obtain ⟨e₂, n₂, p₂, q₂, he₂, hle₂, hlim₂⟩ := exists_contractions_tendsto_one S₂ X₂
  let E : (Finset X₁.space × ℕ) × (Finset X₂.space × ℕ) → (X.space →L[ℂ] X.space) := fun i =>
    (a.symm.toContinuousLinearEquiv : HilbertTensor X₁.space X₂.space →L[ℂ] X.space) ∘L
      map (e₁ i.1) (e₂ i.2) ∘L
        (a.toContinuousLinearEquiv : X.space →L[ℂ] HilbertTensor X₁.space X₂.space)
  have hE : ∀ i, E i = ∑ k : Fin (n₁ i.1) × Fin (n₂ i.2),
      (tb (p₁ i.1 k.1) (p₂ i.2 k.2)).1 ∘L
        ContinuousLinearMap.adjoint (tb (q₁ i.1 k.1) (q₂ i.2 k.2)).1 := by
    intro i
    refine ContinuousLinearMap.ext fun v => a.injective ?_
    show a (a.symm (map (e₁ i.1) (e₂ i.2) (a v))) = a _
    rw [a.apply_symm_apply, sum_apply, map_sum, he₁, he₂, map_sum_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.comp_apply, htb, adjoint_tensor_apply u a (htb _ _),
      HilbertTensor.map_comp, ContinuousLinearMap.comp_apply]
  have hEc : ∀ i y, E i ∘L (X.right y).unop = (X.right y).unop ∘L E i := fun i y => by
    rw [hE]; exact sum_comp_adjoint_comp_right _ _ y
  have hE1 : ∀ i, ‖E i‖ ≤ 1 := fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by
      show ‖a.symm (map (e₁ i.1) (e₂ i.2) (a v))‖ ≤ 1 * ‖v‖
      rw [LinearIsometryEquiv.norm_map, ← a.norm_map v]
      exact (map (e₁ i.1) (e₂ i.2)).le_of_opNorm_le
        ((norm_map_le _ _).trans (mul_le_one₀ (hle₁ _) (norm_nonneg _) (hle₂ _))) _
  have hE0 : ∀ v, Tendsto (fun i => E i v - v) (atTop ×ˢ atTop) (𝓝 0) := fun v => by
    have h := ((a.symm.continuous.tendsto 0).comp
      (tendsto_map_sub e₁ e₂ hle₁ hle₂ hlim₁ hlim₂ (a v)))
    rw [map_zero] at h
    refine h.congr fun i => ?_
    show a.symm _ = _
    rw [map_sub, a.symm_apply_apply]
    rfl
  classical
  intro w
  show w ∈ (V.topologicalClosure : Set F.toBimodule.space)
  refine hWc.mem_of_tendsto (tendsto_sub_nhds_zero_iff.1
    (F.tendsto_mapFirst_sub E hEc hE1 hE0 w)) (Eventually.of_forall fun i => ?_)
  rw [F.mapFirst_sum_comp_adjoint _ _ (E i) (hE i) (hEc i), sum_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨((_, _), _), rfl⟩)

/-- Elementary tensors with a tensor product of bounded vectors are total. -/
theorem dense_span_tensor (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    (b : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space)
    (tb : S₁.boundedVectors X₁ → S₂.boundedVectors X₂ → S.boundedVectors X)
    (htb : ∀ ξ₁ ξ₂ v, a ((tb ξ₁ ξ₂).1 v) = map ξ₁.1 ξ₂.1 (u v)) :
    Dense (Submodule.span ℂ (Set.range fun p : (S₁.boundedVectors X₁ × Y₁.space) ×
      (S₂.boundedVectors X₂ × Y₂.space) =>
        F.tmul (tb p.1.1 p.2.1) (b.symm (tensorVector p.1.2 p.2.2))) :
      Set F.toBimodule.space) := by
  set V := Submodule.span ℂ (Set.range fun p : (S₁.boundedVectors X₁ × Y₁.space) ×
    (S₂.boundedVectors X₂ × Y₂.space) =>
      F.tmul (tb p.1.1 p.2.1) (b.symm (tensorVector p.1.2 p.2.2)))
  have hWc : IsClosed (V.topologicalClosure : Set F.toBimodule.space) :=
    Submodule.isClosed_topologicalClosure _
  have hW1 : ∀ ξ₁ ξ₂ η, F.tmul (tb ξ₁ ξ₂) η ∈ V.topologicalClosure := fun ξ₁ ξ₂ η => by
    let A : HilbertTensor Y₁.space Y₂.space →L[ℂ] F.toBimodule.space :=
      F.creation (tb ξ₁ ξ₂) ∘L
        (b.symm.toContinuousLinearEquiv : HilbertTensor Y₁.space Y₂.space →L[ℂ] Y.space)
    have hsub : Submodule.span ℂ
        (Set.range fun p : Y₁.space × Y₂.space => tensorVector p.1 p.2) ≤
        V.topologicalClosure.comap A.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨((ξ₁, p.1), (ξ₂, p.2)), rfl⟩)
    have hmem : A (b η) ∈ V.topologicalClosure :=
      closure_minimal hsub (hWc.preimage A.continuous) (HilbertTensor.dense_span (b η))
    have hA : A (b η) = F.tmul (tb ξ₁ ξ₂) η := congrArg (F.tmul _) (b.symm_apply_apply η)
    rwa [hA] at hmem
  intro w
  show w ∈ (V.topologicalClosure : Set F.toBimodule.space)
  exact closure_minimal (Submodule.span_le.2 (by
    rintro _ ⟨⟨⟨ξ₁, ξ₂⟩, η⟩, rfl⟩
    exact hW1 ξ₁ ξ₂ η)) hWc (F.dense_span_tensor_first u a tb htb w)

/-- A right action that is a tensor product moves the tensor factors. -/
theorem tmul_right_tensor (b : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space)
    {z : P₀.toStarSubalgebra} {z₁ : P₁.toStarSubalgebra} {z₂ : P₂.toStarSubalgebra}
    (hz : ∀ v, b ((Y.right z).unop v) = map (Y₁.right z₁).unop (Y₂.right z₂).unop (b v))
    (ξ : S.boundedVectors X) (η₁ : Y₁.space) (η₂ : Y₂.space) :
    (F.toBimodule.right z).unop (F.tmul ξ (b.symm (tensorVector η₁ η₂))) =
      F.tmul ξ (b.symm (tensorVector ((Y₁.right z₁).unop η₁) ((Y₂.right z₂).unop η₂))) := by
  rw [F.tmul_right]
  refine congrArg (F.tmul ξ) (b.injective ?_)
  rw [hz, b.apply_symm_apply, b.apply_symm_apply, map_tensorVector]

/-- A left action that is a tensor product moves the tensor factors of bounded vectors. -/
theorem left_tmul_tensor (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    {m : M₀.toStarSubalgebra} {m₁ : M₁.toStarSubalgebra} {m₂ : M₂.toStarSubalgebra}
    (hm : ∀ v, a (X.left m v) = map (X₁.left m₁) (X₂.left m₂) (a v))
    {ξ₁ : S₁.boundedVectors X₁} {ξ₂ : S₂.boundedVectors X₂} {ξ ξ' : S.boundedVectors X}
    (hξ : ∀ v, a (ξ.1 v) = map ξ₁.1 ξ₂.1 (u v))
    (hξ' : ∀ v, a (ξ'.1 v) =
      map (S₁.boundedVectorsComp (X₁.left m₁) (ConnesFusion.left_comp_right X₁ m₁) ξ₁).1
        (S₂.boundedVectorsComp (X₂.left m₂) (ConnesFusion.left_comp_right X₂ m₂) ξ₂).1 (u v))
    (η : Y.space) : F.toBimodule.left m (F.tmul ξ η) = F.tmul ξ' η := by
  refine F.left_tmul m ξ ξ' η (ContinuousLinearMap.ext fun v => a.injective ?_)
  rw [ContinuousLinearMap.comp_apply, hm, hξ, hξ',
    ← ContinuousLinearMap.comp_apply (map (X₁.left m₁) _), ← HilbertTensor.map_comp]
  rfl

variable (F₁ : RelativeTensorProduct S₁ X₁ Y₁) (F₂ : RelativeTensorProduct S₂ X₂ Y₂)

/-- **Fusion commutes with tensor products.** If the standard form, `X` and `Y` are tensor
products, with `u`, `a` and `b` the identifications, then `X ⊠ Y` is the tensor product of the two
fusions, `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)` being `(ξ₁ ⊠ η₁) ⊗ (ξ₂ ⊠ η₂)`, compatibly with both actions. -/
theorem exists_tensorEquiv (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (hu₁ : ∀ x v, u (S.rep (leftFactor N₂ x) v) = leftAmp (S₁.rep x) (u v))
    (hu₂ : ∀ x v, u (S.rep (rightFactor N₁ x) v) = rightAmp (S₂.rep x) (u v))
    (hu₁' : ∀ y v, u ((S.right (leftFactor N₂ y)).unop v) = leftAmp (S₁.right y).unop (u v))
    (hu₂' : ∀ y v, u ((S.right (rightFactor N₁ y)).unop v) = rightAmp (S₂.right y).unop (u v))
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    (ha₁ : ∀ y v, a ((X.right (leftFactor N₂ y)).unop v) = leftAmp (X₁.right y).unop (a v))
    (ha₂ : ∀ y v, a ((X.right (rightFactor N₁ y)).unop v) = rightAmp (X₂.right y).unop (a v))
    (b : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space)
    (hb₁ : ∀ x v, b (Y.left (leftFactor N₂ x) v) = leftAmp (Y₁.left x) (b v))
    (hb₂ : ∀ x v, b (Y.left (rightFactor N₁ x) v) = rightAmp (Y₂.left x) (b v)) :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] HilbertTensor F₁.toBimodule.space F₂.toBimodule.space,
      (∀ (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ : S.boundedVectors X) η₁ η₂,
        (∀ v, a ((ξ : S.space →L[ℂ] X.space) v) = map ξ₁.1 ξ₂.1 (u v)) →
        e (F.tmul ξ (b.symm (tensorVector η₁ η₂))) =
          tensorVector (F₁.tmul ξ₁ η₁) (F₂.tmul ξ₂ η₂)) ∧
      (∀ m m₁ m₂, (∀ v, a (X.left m v) = map (X₁.left m₁) (X₂.left m₂) (a v)) →
        ∀ w, e (F.toBimodule.left m w) =
          map (F₁.toBimodule.left m₁) (F₂.toBimodule.left m₂) (e w)) ∧
      ∀ z z₁ z₂, (∀ v, b ((Y.right z).unop v) = map (Y₁.right z₁).unop (Y₂.right z₂).unop (b v)) →
        ∀ w, e ((F.toBimodule.right z).unop w) =
          map (F₁.toBimodule.right z₁).unop (F₂.toBimodule.right z₂).unop (e w) := by
  let tb : S₁.boundedVectors X₁ → S₂.boundedVectors X₂ → S.boundedVectors X := fun ξ₁ ξ₂ =>
    ⟨_, tensor_mem_boundedVectors u hu₁' hu₂' a ha₁ ha₂ ξ₁ ξ₂⟩
  have htb : ∀ ξ₁ ξ₂ v, a ((tb ξ₁ ξ₂).1 v) = map ξ₁.1 ξ₂.1 (u v) := fun ξ₁ ξ₂ v =>
    a.apply_symm_apply _
  have htb_eq : ∀ ξ₁ ξ₂ (ξ : S.boundedVectors X), (∀ v, a (ξ.1 v) = map ξ₁.1 ξ₂.1 (u v)) →
      ξ = tb ξ₁ ξ₂ := fun ξ₁ ξ₂ ξ h =>
    Subtype.ext (ContinuousLinearMap.ext fun v => a.injective (by rw [h, htb]))
  let ι := (S₁.boundedVectors X₁ × Y₁.space) × (S₂.boundedVectors X₂ × Y₂.space)
  let f : ι → F.toBimodule.space := fun p =>
    F.tmul (tb p.1.1 p.2.1) (b.symm (tensorVector p.1.2 p.2.2))
  let g : ι → HilbertTensor F₁.toBimodule.space F₂.toBimodule.space := fun p =>
    tensorVector (F₁.tmul p.1.1 p.1.2) (F₂.tmul p.2.1 p.2.2)
  have hfg : ∀ p q, ⟪f p, f q⟫_ℂ = ⟪g p, g q⟫_ℂ := fun p q => by
    rw [F.inner_tmul, innerN_tensor u hu₁ hu₂ a (htb _ _) (htb _ _), inner_tensorVector,
      F₁.inner_tmul, F₂.inner_tmul, ← b.inner_map_map, b.apply_symm_apply, map_mul,
      mul_apply_eq_comp, hb₁, hb₂, b.apply_symm_apply, rightAmp_tensorVector, leftAmp_tensorVector,
      inner_tensorVector]
  have hg : Dense (Submodule.span ℂ (Set.range g) :
      Set (HilbertTensor F₁.toBimodule.space F₂.toBimodule.space)) := by
    refine (dense_span_of_dense F₁.dense_span F₂.dense_span).mono (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    exact ⟨(p, q), rfl⟩
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set F.toBimodule.space) :=
    F.dense_span_tensor u a b tb htb
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq f g hfg hf hg
  have hext : ∀ (A : F.toBimodule.space →L[ℂ] F.toBimodule.space)
      (B : HilbertTensor F₁.toBimodule.space F₂.toBimodule.space →L[ℂ]
        HilbertTensor F₁.toBimodule.space F₂.toBimodule.space),
      (∀ p, e (A (f p)) = B (g p)) → ∀ w, e (A w) = B (e w) := fun A B h w => by
    refine congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on hf
      (f := (e.toContinuousLinearEquiv :
        F.toBimodule.space →L[ℂ] HilbertTensor F₁.toBimodule.space F₂.toBimodule.space) ∘L A)
      (g := B ∘L (e.toContinuousLinearEquiv :
        F.toBimodule.space →L[ℂ] HilbertTensor F₁.toBimodule.space F₂.toBimodule.space)) ?_)) w
    rintro _ ⟨p, rfl⟩
    show e (A (f p)) = B (e (f p))
    rw [he, h]
  refine ⟨e, fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_, fun m m₁ m₂ hm => hext _ _ fun p => ?_,
    fun z z₁ z₂ hz => hext _ _ fun p => ?_⟩
  · rw [htb_eq ξ₁ ξ₂ ξ hξ]
    exact he ((ξ₁, η₁), (ξ₂, η₂))
  · rw [map_tensorVector, F₁.left_tmul_comp, F₂.left_tmul_comp]
    exact (congrArg e (F.left_tmul_tensor u a hm (htb _ _) (htb _ _) _)).trans
      (he ((_, p.1.2), (_, p.2.2)))
  · rw [map_tensorVector, F₁.tmul_right, F₂.tmul_right]
    exact (congrArg e (F.tmul_right_tensor b hz _ _ _)).trans
      (he ((p.1.1, (Y₁.right z₁).unop p.1.2), (p.2.1, (Y₂.right z₂).unop p.2.2)))

end RelativeTensorProduct

/-- **Over scalars fusion is the Hilbert tensor product**, by `ξ ⊠ η ↦ ξ v ⊗ η` for a unit
vector `v`. -/
theorem IsScalar.exists_fusionEquiv (hN : IsScalar N) {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N P} (F : RelativeTensorProduct T X Y) {v : T.space} (hv : ‖v‖ = 1) :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] HilbertTensor X.space Y.space,
      (∀ ξ η, e (F.tmul ξ η) = tensorVector ((ξ : T.space →L[ℂ] X.space) v) η) ∧
      (∀ m w, e (F.toBimodule.left m w) = leftAmp (X.left m) (e w)) ∧
      ∀ z w, e ((F.toBimodule.right z).unop w) = rightAmp (Y.right z).unop (e w) := by
  let f : T.boundedVectors X × Y.space → F.toBimodule.space := fun p => F.tmul p.1 p.2
  let g : T.boundedVectors X × Y.space → HilbertTensor X.space Y.space := fun p =>
    tensorVector ((p.1 : T.space →L[ℂ] X.space) v) p.2
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq f g
    (fun p q => by rw [hN.inner_tmul F hv, inner_tensorVector]) F.dense_span
    (HilbertTensor.dense_span.mono (Submodule.span_mono (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      refine ⟨(hN.vector T X v x, y), ?_⟩
      show tensorVector ((hN.vector T X v x : T.space →L[ℂ] X.space) v) y = tensorVector x y
      simp [hv])))
  have hext : ∀ (A : F.toBimodule.space →L[ℂ] F.toBimodule.space)
      (B : HilbertTensor X.space Y.space →L[ℂ] HilbertTensor X.space Y.space),
      (∀ p, e (A (f p)) = B (g p)) → ∀ w, e (A w) = B (e w) := fun A B h w => by
    refine congrFun (congrArg DFunLike.coe (F.ext_tmul
      (A := (e.toContinuousLinearEquiv : F.toBimodule.space →L[ℂ] _) ∘L A)
      (B := B ∘L (e.toContinuousLinearEquiv : F.toBimodule.space →L[ℂ] _)) fun ξ η => ?_)) w
    show e (A (F.tmul ξ η)) = B (e (F.tmul ξ η))
    rw [he (ξ, η)]
    exact h (ξ, η)
  refine ⟨e, fun ξ η => he (ξ, η), fun m => hext _ _ fun p => ?_, fun z => hext _ _ fun p => ?_⟩
  · exact (congrArg e (F.left_tmul_comp m p.1 p.2)).trans
      ((he (_, p.2)).trans (leftAmp_tensorVector _ _ _).symm)
  · exact (congrArg e (F.tmul_right z p.1 p.2)).trans
      ((he (p.1, _)).trans (rightAmp_tensorVector _ _ _).symm)

end VonNeumannAlgebra
