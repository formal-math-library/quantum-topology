/-
Standard forms of spatial tensor products.
-/
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.SelfAdjointDensity
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.SpatialTensor.Element
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness
import Canon.Lemmas.VonNeumann.Transpose
import Mathlib.Analysis.Matrix.Order

/-!
# The standard form of a spatial tensor product

The Hilbert tensor product of two standard forms, with the tensor product of the two
conjugations, is a standard form of the spatial tensor product. The cone is the natural cone of
the tensor product of two cyclic separating vectors of the cones. That the tensor product of the
conjugations is the modular one comes from the Schur product theorem: the two matrices
`⟪aᵢ* ξ, J aⱼ ξ⟫` and `⟪bᵢ* η, J bⱼ η⟫` are positive semidefinite, hence so is their entrywise
product.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_isCyclicSeparating`: on a separable space some vector of
  the cone is cyclic and separating.
* `VonNeumannAlgebra.StandardForm.exists_tensor`: the standard form of a spatial tensor product.
-/

universe u

open Topology TopologicalSpace TomitaTakesaki
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

omit [CompleteSpace H] in
/-- On a separable space only countably many projections are pairwise orthogonal and nonzero. -/
theorem countable_of_mul_eq_zero [SeparableSpace H] {Q : Set (H →L[ℂ] H)}
    (h0 : ∀ q ∈ Q, q ≠ 0) (horth : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ u v, ⟪p u, q v⟫_ℂ = 0) :
    Q.Countable := by
  have h : ∀ q : Q, ∃ v : H, ‖(q : H →L[ℂ] H) v‖ = 1 := fun q => by
    obtain ⟨v, hv⟩ : ∃ v : H, (q : H →L[ℂ] H) v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 q q.2 (ContinuousLinearMap.ext hc)
    exact ⟨(‖(q : H →L[ℂ] H) v‖⁻¹ : ℂ) • v, by
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  choose v hv using h
  have hdisj : Pairwise fun p q : Q => Disjoint (Metric.ball ((p : H →L[ℂ] H) (v p)) (1 / 2))
      (Metric.ball ((q : H →L[ℂ] H) (v q)) (1 / 2)) := fun p q hpq => by
    refine Metric.ball_disjoint_ball ?_
    have hsq : ‖(p : H →L[ℂ] H) (v p) - (q : H →L[ℂ] H) (v q)‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, horth p p.2 q q.2 (fun h => hpq (Subtype.ext h)), hv, hv]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((p : H →L[ℂ] H) (v p) - (q : H →L[ℂ] H) (v q))]
  exact Set.countable_coe_iff.1 (hdisj.countable_of_isOpen_disjoint
    (fun _ => Metric.isOpen_ball) fun p => Metric.nonempty_ball.2 (by norm_num))

/-- A `*`-antihomomorphic conjugation that carries the generators of an algebra into its
commutant carries the algebra there. -/
theorem antiConj_mem_commutant_of_generated {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {S : Set (X →L[ℂ] X)}
    (hS : ∀ s ∈ S, star s ∈ S) (J : X ≃ₗᵢ⋆[ℂ] X) (hJ : ∀ v, J (J v) = v)
    (h : ∀ s ∈ S, antiConj J s ∈ (generated S).commutant) {b : X →L[ℂ] X}
    (hb : b ∈ generated S) : antiConj J b ∈ (generated S).commutant := by
  have key : ∀ s ∈ S, antiConj J b * s = s * antiConj J b := by
    intro s hs
    ext v
    have hc := congrArg (fun T : X →L[ℂ] X => J (T (J v)))
      (mem_commutant_iff.1 (h s hs) b hb)
    simp only [mul_apply_eq_comp, antiConj_apply, hJ] at hc ⊢
    exact hc
  exact mem_commutant_generated_iff.2 fun s hs =>
    ⟨(key s hs).symm, (key (star s) (hS s hs)).symm⟩

/-- The generators of a spatial tensor product are closed under adjoints. -/
theorem star_mem_tensorGenerators :
    ∀ s ∈ tensorGenerators M N, star s ∈ tensorGenerators M N := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact Or.inl ⟨star a, star_mem ha, by
      rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one]⟩
  · exact Or.inr ⟨star b, star_mem hb, by
      rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one]⟩

/-- The span of the operators `x ⊗ y` as a `*`-algebra. -/
def tensorSpan (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    StarSubalgebra ℂ (HilbertTensor H K →L[ℂ] HilbertTensor H K) where
  carrier := Submodule.span ℂ (Set.image2 map (M : Set (H →L[ℂ] H)) (N : Set (K →L[ℂ] K)))
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨x', hx', y', hy', rfl⟩ := hb
        rw [← HilbertTensor.map_mul]
        exact Submodule.subset_span ⟨_, mul_mem hx hx', _, mul_mem hy hy', rfl⟩
      | zero => simp
      | add b b' _ _ hb hb' => rw [mul_add]; exact add_mem hb hb'
      | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
    | zero => simp
    | add a a' _ _ ha ha' => rw [add_mul]; exact add_mem ha ha'
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  add_mem' := add_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← HilbertTensor.map_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, one_mem M, _, one_mem N, rfl⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      rw [star_map]
      exact Submodule.subset_span ⟨_, star_mem hx, _, star_mem hy, rfl⟩
    | zero => simp
    | add a a' _ _ ha ha' => rw [star_add]; exact add_mem ha ha'
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha

/-- The spatial tensor product lies in the bicommutant of the span of the `x ⊗ y`. -/
theorem spatialTensor_subset_centralizer_tensorSpan :
    (spatialTensor M N : Set (HilbertTensor H K →L[ℂ] HilbertTensor H K)) ⊆
      Set.centralizer (Set.centralizer (tensorSpan M N : Set _)) := by
  intro x hx z hz
  have hzc : z ∈ (spatialTensor M N).commutant := by
    refine mem_commutant_spatialTensor_iff.2 ⟨fun m hm => ?_, fun n hn => ?_⟩
    · exact hz _ (Submodule.subset_span ⟨m, hm, 1, one_mem N, (leftAmp_eq_map m).symm⟩)
    · exact hz _ (Submodule.subset_span ⟨1, one_mem M, n, hn, (rightAmp_eq_map n).symm⟩)
  exact (mem_commutant_iff.1 hzc x hx).symm

namespace StandardForm

variable (S : StandardForm M)

/-- On a separable space some vector of the cone is cyclic and separating. -/
theorem exists_isCyclicSeparating [SeparableSpace H] :
    ∃ ξ ∈ S.cone, IsCyclicSeparating S.algebra ξ := by
  classical
  obtain ⟨P, hP, horth, hsup⟩ := S.exists_carried_family S
  set P' := {p ∈ P | p ≠ 0} with hP'
  have hproj : ∀ p ∈ P, IsStarProjection p := fun p hp =>
    (hP p hp).1.choose_spec.isStarProjection
  have hc : P'.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := Subtype.val)
      (t := Subtype.val '' P') (Set.mapsTo_image _ _) Subtype.val_injective.injOn ?_
    refine countable_of_mul_eq_zero (fun q => ?_) ?_
    · rintro ⟨p, hp, rfl⟩ h
      exact hp.2 (Subtype.ext h)
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne u v
      have hps := congrArg Subtype.val (hproj p hp.1).isSelfAdjoint.star_eq
      rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint] at hps
      rw [← hps, ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp]
      have h := congrArg Subtype.val (horth p hp.1 q hq.1 fun h => hne (congrArg _ h))
      rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h
      rw [h, zero_apply, inner_zero_right]
  have hsup' : IsSupProjection (Subtype.val '' P') (1 : H →L[ℂ] H) := by
    refine ⟨hsup.isStarProjection, fun q hq => hsup.mul_eq q (Set.image_mono (fun p hp => hp.1) hq),
      fun v => ?_⟩
    refine closure_mono (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)) (hsup.apply_mem v)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, w, rfl⟩
    by_cases hp0 : p = 0
    · subst hp0
      simp
    · exact Submodule.subset_span ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, w, rfl⟩
  obtain ⟨ξ, hξ⟩ := S.exists_isCarried_of_countable hc (fun p hp => (hP p hp.1).1)
    (fun p hp q hq => horth p hp.1 q hq.1) (e := 1) hsup'
  have hsep : ∀ a ∈ S.algebra, a ξ = 0 → a = 0 := fun a ha h => by
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
    have h0 := hξ.mul_eq_zero x h
    rw [mul_one] at h0
    rw [h0, map_zero]
  refine ⟨ξ, hξ.mem_cone, IsCyclicSeparating.of_separating
    (dense_apply_of_commutant_separating _ fun b hb h => ?_) hsep⟩
  obtain ⟨y, rfl⟩ := S.mem_algebra_commutant.1 hb
  rw [S.right_apply, S.J_of_mem_cone ξ hξ.mem_cone] at h
  have h0 := hξ.mul_eq_zero (star y) (S.J.injective (h.trans (map_zero S.J).symm))
  rw [mul_one, star_eq_zero] at h0
  rw [h0, map_zero, MulOpposite.unop_zero]

/-- The conjugation exchanges the image and its commutant. -/
theorem antiConj_mem_commutant {a : S.space →L[ℂ] S.space} (ha : a ∈ S.algebra) :
    antiConj S.J a ∈ S.algebra.commutant := by
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
  refine S.mem_algebra_commutant.2 ⟨star x, ContinuousLinearMap.ext fun v => ?_⟩
  rw [S.right_apply, star_star, antiConj_apply]

/-- The conjugation carries the commutant into the image. -/
theorem antiConj_mem {b : S.space →L[ℂ] S.space} (hb : b ∈ S.algebra.commutant) :
    antiConj S.J b ∈ S.algebra := by
  obtain ⟨y, rfl⟩ := S.mem_algebra_commutant.1 hb
  refine IsNormalMap.mem_range.2 ⟨star y, ContinuousLinearMap.ext fun v => ?_⟩
  rw [antiConj_apply, S.right_apply, S.J_J, S.J_J]

/-- The matrices `⟪aᵢ* ξ, J aⱼ ξ⟫` of a vector of the cone are positive semidefinite. -/
theorem posSemidef_inner_J {ι : Type*} [Fintype ι] (a : ι → S.space →L[ℂ] S.space)
    (ha : ∀ i, a i ∈ S.algebra) {ξ : S.space} (hξ : ξ ∈ S.cone) :
    (Matrix.of fun i j => ⟪star (a i) ξ, S.J (a j ξ)⟫_ℂ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_)
    fun x => ?_
  · have hcomm := congrArg (fun T : S.space →L[ℂ] S.space => T ξ)
      (mem_commutant_iff.1 (S.antiConj_mem_commutant (star_mem (ha j))) _ (star_mem (ha i)))
    simp only [mul_apply_eq_comp, antiConj_apply] at hcomm
    rw [S.J_of_mem_cone ξ hξ] at hcomm
    rw [Matrix.of_apply, Matrix.of_apply, RCLike.star_def]
    rw [inner_conj_symm]
    calc ⟪S.J (a i ξ), star (a j) ξ⟫_ℂ = ⟪S.J (star (a j) ξ), a i ξ⟫_ℂ := by
          conv_lhs => rw [← S.J_J (star (a j) ξ), inner_map_map_antiunitary]
      _ = ⟪star (a i) (S.J (star (a j) ξ)), ξ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint (a i), ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪S.J (star (a j) (S.J (star (a i) ξ))), ξ⟫_ℂ := by rw [hcomm]
      _ = ⟪ξ, star (a j) (S.J (star (a i) ξ))⟫_ℂ := by
          conv_lhs => rw [← S.J_of_mem_cone ξ hξ, inner_map_map_antiunitary]
          rw [S.J_of_mem_cone ξ hξ]
      _ = ⟪a j ξ, S.J (star (a i) ξ)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint (a j), ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪star (a i) ξ, S.J (a j ξ)⟫_ℂ := by
          conv_lhs => rw [← S.J_J (a j ξ), inner_map_map_antiunitary]
  · set A := ∑ i, (starRingEnd ℂ) (x i) • a i with hA
    have hAmem : A ∈ S.algebra :=
      sum_mem fun i _ => VonNeumannAlgebra.smul_mem _ _ (ha i)
    obtain ⟨z, hz⟩ := IsNormalMap.mem_range.1 hAmem
    have hcone := S.mul_right_mem_cone z ξ hξ
    rw [S.right_apply, star_star, S.J_of_mem_cone ξ hξ, hz] at hcone
    have hξ' := hξ
    rw [S.cone_eq] at hξ'
    have hpos := hξ' _ hcone
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint] at hpos
    convert hpos using 1
    simp only [hA, star_sum, star_smul, sum_apply, smul_apply, map_sum, sum_inner, inner_sum,
      map_smulₛₗ, inner_smul_left, inner_smul_right, Complex.conj_conj, dotProduct, Matrix.mulVec,
      Matrix.of_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

variable (T : StandardForm N) {ξ : S.space} {η : T.space}

/-- Positivity of the tensor product of the conjugations on the span of the `x ⊗ y`. -/
theorem inner_tensor_J_nonneg
    (J : HilbertTensor S.space T.space ≃ₗᵢ⋆[ℂ] HilbertTensor S.space T.space)
    (hJ : ∀ x y, J (tensorVector x y) = tensorVector (S.J x) (T.J y)) (hξ : ξ ∈ S.cone)
    (hη : η ∈ T.cone) {a : HilbertTensor S.space T.space →L[ℂ] HilbertTensor S.space T.space}
    (ha : a ∈ tensorSpan S.algebra T.algebra) :
    0 ≤ ⟪star a (tensorVector ξ η), J (a (tensorVector ξ η))⟫_ℂ := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 ha
  choose x hx y hy hxy using fun i : Fin n => (g i).2
  have key := ((S.posSemidef_inner_J (fun i => c i • x i)
    (fun i => VonNeumannAlgebra.smul_mem _ _ (hx i)) hξ).hadamard
    (T.posSemidef_inner_J y hy hη)).dotProduct_mulVec_nonneg fun _ => 1
  convert key using 1
  have hs : star (∑ i, c i • (g i : HilbertTensor S.space T.space →L[ℂ] _)) =
      ∑ i, (starRingEnd ℂ) (c i) • HilbertTensor.map (star (x i)) (star (y i)) := by
    refine (star_sum Finset.univ fun i : Fin n =>
      c i • ((g i).1 : HilbertTensor S.space T.space →L[ℂ] HilbertTensor S.space T.space)).trans ?_
    exact Finset.sum_congr rfl fun i _ => by rw [star_smul, ← hxy, star_map, RCLike.star_def]
  rw [hs]
  simp only [← hxy, star_smul, sum_apply, smul_apply, map_tensorVector,
    map_sum, map_smulₛₗ, hJ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_tensorVector, dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply,
    Pi.star_apply, RCLike.star_def, map_one, one_mul, mul_one, Complex.conj_conj]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The tensor product of the conjugations exchanges the algebra and its commutant. -/
theorem antiConj_tensor_mem
    (J : HilbertTensor S.space T.space ≃ₗᵢ⋆[ℂ] HilbertTensor S.space T.space)
    (hJJ : ∀ z, J (J z) = z)
    (hJ : ∀ x y, J (tensorVector x y) = tensorVector (S.J x) (T.J y)) :
    (∀ a ∈ spatialTensor S.algebra T.algebra,
        antiConj J a ∈ (spatialTensor S.algebra T.algebra).commutant) ∧
      ∀ b ∈ (spatialTensor S.algebra T.algebra).commutant,
        antiConj J b ∈ spatialTensor S.algebra T.algebra := by
  have hA : (spatialTensor S.algebra T.algebra).commutant =
      spatialTensor S.algebra.commutant T.algebra.commutant := commutant_spatialTensor _ _
  have hamp : ∀ a b, antiConj J (HilbertTensor.map a b) =
      HilbertTensor.map (antiConj S.J a) (antiConj T.J b) := fun a b =>
    HilbertTensor.ext fun v w => by simp [antiConj_apply, hJ]
  have h1 : antiConj S.J 1 = 1 := ContinuousLinearMap.ext fun v => by simp [antiConj_apply, S.J_J]
  have h2 : antiConj T.J 1 = 1 := ContinuousLinearMap.ext fun v => by simp [antiConj_apply, T.J_J]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · refine antiConj_mem_commutant_of_generated star_mem_tensorGenerators J hJJ ?_ ha
    show ∀ s ∈ tensorGenerators S.algebra T.algebra,
      antiConj J s ∈ (spatialTensor S.algebra T.algebra).commutant
    rw [hA]
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [leftAmp_eq_map, hamp, h2]
      exact map_mem_spatialTensor (S.antiConj_mem_commutant hx) (one_mem _)
    · rw [rightAmp_eq_map, hamp, h1]
      exact map_mem_spatialTensor (one_mem _) (T.antiConj_mem_commutant hy)
  · rw [← commutant_commutant (spatialTensor S.algebra T.algebra), hA]
    rw [hA] at hb
    refine antiConj_mem_commutant_of_generated star_mem_tensorGenerators J hJJ ?_ hb
    show ∀ s ∈ tensorGenerators S.algebra.commutant T.algebra.commutant,
      antiConj J s ∈ (spatialTensor S.algebra.commutant T.algebra.commutant).commutant
    rw [← hA, commutant_commutant]
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [leftAmp_eq_map, hamp, h2]
      exact map_mem_spatialTensor (S.antiConj_mem hx) (one_mem _)
    · rw [rightAmp_eq_map, hamp, h1]
      exact map_mem_spatialTensor (one_mem _) (T.antiConj_mem hy)

/-- The modular conjugation of a tensor product of cyclic separating vectors of the cones is the
tensor product of the conjugations. -/
theorem J_tensor_eq (J : HilbertTensor S.space T.space ≃ₗᵢ⋆[ℂ] HilbertTensor S.space T.space)
    (hJJ : ∀ z, J (J z) = z)
    (hJ : ∀ x y, J (tensorVector x y) = tensorVector (S.J x) (T.J y)) (hξ : ξ ∈ S.cone)
    (hη : η ∈ T.cone)
    (hΩ : IsCyclicSeparating (spatialTensor S.algebra T.algebra) (tensorVector ξ η))
    (v : HilbertTensor S.space T.space) : hΩ.subspace.J v = J v := by
  obtain ⟨hM, hM'⟩ := S.antiConj_tensor_mem T J hJJ hJ
  refine (hΩ.J_eq_of_positive J hJJ
    ((hJ ξ η).trans (by rw [S.J_of_mem_cone ξ hξ, T.J_of_mem_cone η hη])) hM hM'
    (fun a ha has => ?_) v).symm
  have hcl : IsClosed {w : HilbertTensor S.space T.space | 0 ≤ ⟪w, J w⟫_ℂ} :=
    IsClosed.preimage (f := fun w => ⟪w, J w⟫_ℂ) (continuous_id.inner J.continuous) isClosed_Ici
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨b, hb, hbs, hab⟩ := Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt
    (tensorSpan S.algebra T.algebra) (spatialTensor_subset_centralizer_tensorSpan ha) has
    (fun _ : Unit => tensorVector ξ η) hε
  refine ⟨b (tensorVector ξ η), ?_, by rw [dist_eq_norm]; exact hab ()⟩
  have h := S.inner_tensor_J_nonneg T J hJ hξ hη hb
  rwa [hbs.star_eq] at h

/-- The action of an element on the standard space. -/
private def act : Element M → (S.space →L[ℂ] S.space) := fun x : M.toStarSubalgebra => S.rep x

/-- The right action of an element on the standard space. -/
private def actRight : Element M → (S.space →L[ℂ] S.space) :=
  fun x : M.toStarSubalgebra => (S.right x).unop

/-- The right action is the left one between two conjugations. -/
private theorem actRight_eq (x : Element M) : S.actRight x = antiConj S.J (star (S.act x)) :=
  ContinuousLinearMap.ext fun v => (S.right_apply x v).trans
    (congrArg (fun a : S.space →L[ℂ] S.space => S.J (a (S.J v))) (map_star S.rep x))

/-- The algebra acts on the standard space through its image. -/
private def toAlgebra : NormalStarAlgHom M S.algebra := IsNormalMap.toRange S.rep S.rep_normal

/-- The algebra is isomorphic to its image. -/
private theorem bijective_toAlgebra : Function.Bijective S.toAlgebra.onElement :=
  ⟨fun _ _ h => S.rep_injective (congrArg Element.val h),
    IsNormalMap.toRange_surjective S.rep S.rep_normal⟩

private theorem exists_bijective_onElement :
    ∃ Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor S.algebra T.algebra),
      Function.Bijective Φ.onElement ∧
      (∀ x, (Φ.onElement (leftElement N x)).val = leftAmp (S.act x)) ∧
      ∀ y, (Φ.onElement (rightElement M y)).val = rightAmp (T.act y) :=
  (exists_bijective_isTensorHom S.toAlgebra T.toAlgebra S.bijective_toAlgebra
    T.bijective_toAlgebra).elim fun Φ hΦ => ⟨Φ, hΦ.1, fun x => congrArg Element.val (hΦ.2.1 x),
      fun y => congrArg Element.val (hΦ.2.2 y)⟩

/-- The tensor product of the images is the spatial tensor product. -/
theorem exists_bijective_tensor :
    ∃ Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor S.algebra T.algebra),
      Function.Bijective Φ.toStarAlgHom ∧
      (∀ x, (Φ (leftFactor N x) : HilbertTensor S.space T.space →L[ℂ] _) = leftAmp (S.rep x)) ∧
      ∀ y, (Φ (rightFactor M y) : HilbertTensor S.space T.space →L[ℂ] _) = rightAmp (T.rep y) :=
  exists_bijective_onElement S T

variable {S T} in
/-- The conjugation of `a ⊗ 1`. -/
private theorem antiConj_star_leftAmp
    {J : HilbertTensor S.space T.space ≃ₗᵢ⋆[ℂ] HilbertTensor S.space T.space}
    (hJ : ∀ x y, J (tensorVector x y) = tensorVector (S.J x) (T.J y))
    (a : S.space →L[ℂ] S.space) :
    antiConj J (star (leftAmp a)) = leftAmp (antiConj S.J (star a)) :=
  HilbertTensor.ext fun v w => by
    rw [leftAmp_eq_map, star_map, star_one, antiConj_apply, hJ, map_tensorVector, hJ,
      leftAmp_tensorVector, antiConj_apply, one_apply_eq_self, T.J_J]

variable {S T} in
/-- The conjugation of `1 ⊗ b`. -/
private theorem antiConj_star_rightAmp
    {J : HilbertTensor S.space T.space ≃ₗᵢ⋆[ℂ] HilbertTensor S.space T.space}
    (hJ : ∀ x y, J (tensorVector x y) = tensorVector (S.J x) (T.J y))
    (b : T.space →L[ℂ] T.space) :
    antiConj J (star (rightAmp b)) = rightAmp (antiConj T.J (star b)) :=
  HilbertTensor.ext fun v w => by
    rw [rightAmp_eq_map, star_map, star_one, antiConj_apply, hJ, map_tensorVector, hJ,
      rightAmp_tensorVector, antiConj_apply, one_apply_eq_self, S.J_J]

private theorem exists_tensor_act [SeparableSpace H] [SeparableSpace K] :
    ∃ (P : StandardForm (spatialTensor M N))
      (U : P.space ≃ₗᵢ[ℂ] HilbertTensor S.space T.space),
      (∀ x v, U (P.act (leftElement N x) v) = leftAmp (S.act x) (U v)) ∧
      (∀ y v, U (P.act (rightElement M y) v) = rightAmp (T.act y) (U v)) ∧
      (∀ x v, U (P.actRight (leftElement N x) v) = leftAmp (S.actRight x) (U v)) ∧
      (∀ y v, U (P.actRight (rightElement M y) v) = rightAmp (T.actRight y) (U v)) ∧
      ∀ v w z, U z = tensorVector v w → U (P.J z) = tensorVector (S.J v) (T.J w) := by
  obtain ⟨ξ, hξ, hξs⟩ := S.exists_isCyclicSeparating
  obtain ⟨η, hη, hηs⟩ := T.exists_isCyclicSeparating
  obtain ⟨J, hJJ, hJ⟩ := exists_conjugation_tensor S.J T.J S.J_J T.J_J
  have hΩ : IsCyclicSeparating (spatialTensor S.algebra T.algebra) (tensorVector ξ η) :=
    ⟨dense_apply_tensorVector hξs.dense hηs.dense, by
      rw [commutant_spatialTensor S.algebra T.algebra]
      exact dense_apply_tensorVector hξs.dense_commutant hηs.dense_commutant⟩
  have hJeq := S.J_tensor_eq T J hJJ hJ hξ hη hΩ
  obtain ⟨Φ, hΦb, hΦl, hΦr⟩ := S.exists_bijective_onElement T
  have hact : ∀ z, (hΩ.standardForm.pullback Φ hΦb).act z = (Φ.onElement z).val := fun _ => rfl
  have hright : ∀ z v, (hΩ.standardForm.pullback Φ hΦb).actRight z v =
      antiConj J (star (Φ.onElement z).val) v := fun z v =>
    (hJeq _).trans (congrArg (fun w => J (star (Φ.onElement z).val w)) (hJeq v))
  refine ⟨hΩ.standardForm.pullback Φ hΦb, LinearIsometryEquiv.refl ℂ _,
    fun x v => congrArg (fun a => a v) ((hact _).trans (hΦl x)),
    fun y v => congrArg (fun a => a v) ((hact _).trans (hΦr y)), fun x v => (hright _ v).trans ?_,
    fun y v => (hright _ v).trans ?_, fun v w z h => ((hJeq z).trans (congrArg J h)).trans (hJ v w)⟩
  · rw [hΦl, antiConj_star_leftAmp hJ, ← actRight_eq]
    rfl
  · rw [hΦr, antiConj_star_rightAmp hJ, ← actRight_eq]
    rfl

/-- **The standard form of a spatial tensor product.** Two standard forms of algebras on separable
spaces give one of the spatial tensor product, on the Hilbert tensor product of the spaces, with
the factors acting on either side on their own tensor factor and the tensor product of the
conjugations. -/
theorem exists_tensor [SeparableSpace H] [SeparableSpace K] :
    ∃ (P : StandardForm (spatialTensor M N))
      (U : P.space ≃ₗᵢ[ℂ] HilbertTensor S.space T.space),
      (∀ x v, U (P.rep (leftFactor N x) v) = leftAmp (S.rep x) (U v)) ∧
      (∀ y v, U (P.rep (rightFactor M y) v) = rightAmp (T.rep y) (U v)) ∧
      (∀ x v, U ((P.right (leftFactor N x)).unop v) = leftAmp (S.right x).unop (U v)) ∧
      (∀ y v, U ((P.right (rightFactor M y)).unop v) = rightAmp (T.right y).unop (U v)) ∧
      ∀ v w z, U z = tensorVector v w → U (P.J z) = tensorVector (S.J v) (T.J w) :=
  exists_tensor_act S T

end StandardForm

end VonNeumannAlgebra
