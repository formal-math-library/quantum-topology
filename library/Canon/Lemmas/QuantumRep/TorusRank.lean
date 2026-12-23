/-
Four linearly independent classes in the operator space of the torus, separated by functionals
on the skein module of space composed with the quantum representation.
-/
import Canon.Lemmas.QuantumRep.TwistFunctional
import Canon.Lemmas.Skein.TorusSlopeLinking
import Canon.Lemmas.Skein.EuclideanLinkingFunctional

/-!
# The operator space of the torus has dimension at least four

Let `S` be a surface without boundary and without marked points whose thickening `S × ℝ` is
embedded in `ℝ³` by a smooth injective orientation-preserving map `j`.  A linear functional `Λ`
on the skein module of `ℝ³` gives a linear functional on the operator space of `S`, which sends
the class of a framed link `K` to the value of `Λ` on the class of `j(K)`: the skeins of the
radical vanish in every embedding.  Composed with the quantum representation of mapping classes
such functionals separate classes of framed links.

On the torus, with the embedding `Skein.TorusChart.thickTorusEmbedding`, four functionals of
this kind are evaluated on the classes of the empty link and of the bands over the curves of
slopes `(0, 1)`, `(1, 0)` and `(1, 1)`.  When `Λ` takes on a band of slope `(p, q)` in `ℝ³` the
value `δ κ ^ (p q)`, for the slopes `(0, 1)`, `(1, 0)`, `(1, 1)` and `(2, 1)`, the matrix of
values has the determinant `δ³ (κ - 1)³ (κ + 1)`.

## Main results

* `LinearIndependent.of_det_apply_ne_zero`: vectors paired with functionals in a matrix of
  non-zero determinant are linearly independent.
* `QuantumRep.OperatorSpace.embeddingFunctional_rep_mk`: the values of the functional
  `QuantumRep.OperatorSpace.embeddingFunctional` on classes of framed links after the action of
  a mapping class.
* `QuantumRep.linearIndependent_operatorSpace_torus_of_functional`: the four classes are
  linearly independent when `δ ≠ 0` and `κ² ≠ 1`.
* `QuantumRep.linearIndependent_operatorSpace_torus`: at `A ^ 6 = -1` the four classes are
  linearly independent, by the functional `Skein.linkingFunctional`.
-/

open Set Function
open scoped Manifold ContDiff

/-- A family of vectors is linearly independent as soon as some family of linear functionals with
the same index set pairs with it in a matrix of non-zero determinant. -/
theorem LinearIndependent.of_det_apply_ne_zero {ι K V : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V] (G : ι → V →ₗ[K] K) (v : ι → V)
    (h : (Matrix.of fun i j => G i (v j)).det ≠ 0) : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : (Matrix.of fun i j => G i (v j)).mulVec g = 0 := by
    funext i
    have h1 := congrArg (G i) hg
    rw [map_sum, map_zero] at h1
    rw [Pi.zero_apply, ← h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero h h0) i

namespace QuantumRep

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {A : ℂˣ}

variable [IsEmpty (I.boundary S)] (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
  {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
  (hinj : Injective j)
  (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
  (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)

/-- The functional `QuantumRep.OperatorSpace.embeddingFunctional` after the action of the class
of a diffeomorphism `f`: the class of a framed link `K` goes to the value of `Λ` on the class of
any framed link of `ℝ³` whose underlying set is the image under `j` of the shadow of `K` moved by
`f × id`. -/
theorem OperatorSpace.embeddingFunctional_rep_mk (f : Surface.diffeoGroup o (∅ : Set S))
    (K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    {N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) = j '' (Prod.map (f : S ≃ₜ S) id '' shadow K)) :
    OperatorSpace.embeddingFunctional c d hj hinj ho Λ
        ((rep o ∅ A c d (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)))
          (OperatorSpace.mk o ∅ A c d K)) =
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) := by
  obtain ⟨K', hK'⟩ := exists_shadow_eq_image f.2 K
  rw [rep_mk_of_shadow (A := A) (c := c)
    (preservesColours_empty d (QuotientGroup.mk f : Surface.Mod o (∅ : Set S))) f rfl hK']
  exact OperatorSpace.embeddingFunctional_mk c d hj hinj ho Λ K' (by rw [hK']; exact hN)

/-- The class of the empty link has the value of `Λ` on the class of the empty link of `ℝ³`,
after the action of any diffeomorphism. -/
theorem OperatorSpace.embeddingFunctional_rep_mk_empty (f : Surface.diffeoGroup o (∅ : Set S)) :
    OperatorSpace.embeddingFunctional c d hj hinj ho Λ
        ((rep o ∅ A c d (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)))
          (OperatorSpace.mk o ∅ A c d ∅)) =
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅) :=
  OperatorSpace.embeddingFunctional_rep_mk c d hj hinj ho Λ f ∅
    (by simp [shadow, Skein.FramedLink.coe_empty])

end Closed

/-! ### The torus -/

section Torus

variable {A : ℂˣ}
  (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
  (d : Circle × Circle → ℕ)
  (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)

/-- On the operator space of the torus, take the functional given by the embedding
`Skein.TorusChart.thickTorusEmbedding` of the thickened torus and a functional `Λ` on the skein
module of `ℝ³`, after the action of the class of the diffeomorphism of a matrix `M` of
`SL(2, ℤ)`.  Its value on the class of the band over the curve of slope `(p, q)` is the value of
`Λ` on the image in `ℝ³` of the band over the curve whose slope is the image of `(p, q)` under
`M`. -/
theorem embeddingFunctional_rep_slDiffeo_mk (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {p q p' q' : ℤ} {a b : ℝ}
    {K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK : shadow K = Skein.torusCurve p q ×ˢ Icc a b)
    (hs : Skein.torusCurve (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) =
      Skein.torusCurve p' q') {v : ℂ}
    (hv : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve p' q' ×ˢ Icc a b) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) = v) :
    OperatorSpace.embeddingFunctional c d Skein.TorusChart.contMDiff_thickTorusEmbedding
        Skein.TorusChart.injective_thickTorusEmbedding
        Skein.TorusChart.preserves_thickTorusEmbedding Λ
        ((rep Surface.torusOrientation ∅ A c d
            (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)))
          (OperatorSpace.mk Surface.torusOrientation ∅ A c d K)) = v := by
  have himg : Prod.map (Torus.slDiffeo Surface.torusOrientation M :
      Circle × Circle ≃ₜ Circle × Circle) id '' shadow K = Skein.torusCurve p' q' ×ˢ Icc a b := by
    rw [hK, image_slDiffeo_torusCurve_prod_Icc, hs]
  obtain ⟨K', hK'⟩ := exists_shadow_eq_image (Torus.slDiffeo Surface.torusOrientation M).2 K
  obtain ⟨N, hN⟩ := exists_framedLink_coe_eq_image_shadow
    Skein.TorusChart.contMDiff_thickTorusEmbedding Skein.TorusChart.injective_thickTorusEmbedding
    Skein.TorusChart.preserves_thickTorusEmbedding K'
  rw [hK'] at hN
  rw [OperatorSpace.embeddingFunctional_rep_mk c d _ _ _ Λ _ K hN]
  exact hv N (by rw [hN, himg])

/-- The determinant of the matrix of values of four functionals on four classes of the operator
space of the torus. -/
theorem det_torusValues (δ κ : ℂ) :
    (!![1, δ, δ, δ * κ; 1, δ * κ, δ, δ * κ ^ 2; 1, δ, δ * κ, δ; 1, δ, δ * κ ^ 2, δ * κ] :
      Matrix (Fin 4) (Fin 4) ℂ).det = δ ^ 3 * (κ - 1) ^ 3 * (κ + 1) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

/-- **Four independent operators on the torus.**  Let `Λ` be a linear functional on the skein
module of `ℝ³` with the value `1` on the class of the empty link and the values `δ`, `δ`, `δ κ`
and `δ κ²` on the images, under the embedding `Skein.TorusChart.thickTorusEmbedding` of the
thickened torus, of the bands of heights `[-1, 1]` over the curves of slopes `(0, 1)`, `(1, 0)`,
`(1, 1)` and `(2, 1)`, where `δ ≠ 0` and `κ² ≠ 1`.  Then the classes of the empty link and of the
bands over the curves of slopes `(0, 1)`, `(1, 0)` and `(1, 1)` are linearly independent in the
operator space of the torus.

They are separated by the functional of `Λ` and the embedding, composed with the quantum
representation of the identity and of the matrices with rows `(1, 1), (0, 1)`, and
`(1, -1), (1, 0)`, and `(2, -1), (1, 0)`; the matrix of values has the determinant
`δ³ (κ - 1)³ (κ + 1)`. -/
theorem linearIndependent_operatorSpace_torus_of_functional {δ κ : ℂ} (hδ : δ ≠ 0)
    (hκ : κ ^ 2 ≠ 1)
    (h0 : Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅) = 1)
    (h01 : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) = δ)
    (h10 : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) = δ)
    (h11 : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) = δ * κ)
    (h21 : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 2 1 ×ˢ Icc (-1 : ℝ) 1) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) = δ * κ ^ 2)
    {K₁ K₂ K₃ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK₁ : shadow K₁ = Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1) :
    LinearIndependent ℂ ![OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₁,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₂,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₃] := by
  have hneg : Skein.torusCurve (-1) 0 = Skein.torusCurve 1 0 := by
    have h := Torus.range_slopeMap_neg 1 0
    rw [neg_zero] at h
    exact h
  let Ms : Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ![1, Torus.twistMatrix, ⟨!![1, -1; 1, 0], by simp [Matrix.det_fin_two]⟩,
      ⟨!![2, -1; 1, 0], by simp [Matrix.det_fin_two]⟩]
  let G : Fin 4 →
      OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d →ₗ[ℂ] ℂ :=
    fun i => (OperatorSpace.embeddingFunctional c d Skein.TorusChart.contMDiff_thickTorusEmbedding
      Skein.TorusChart.injective_thickTorusEmbedding
      Skein.TorusChart.preserves_thickTorusEmbedding Λ).comp
      (rep Surface.torusOrientation ∅ A c d
        (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation (Ms i)))).toLinearMap
  refine LinearIndependent.of_det_apply_ne_zero G _ ?_
  have e : (Matrix.of fun i j => G i
      (![OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅,
        OperatorSpace.mk Surface.torusOrientation ∅ A c d K₁,
        OperatorSpace.mk Surface.torusOrientation ∅ A c d K₂,
        OperatorSpace.mk Surface.torusOrientation ∅ A c d K₃] j)) =
      !![1, δ, δ, δ * κ; 1, δ * κ, δ, δ * κ ^ 2; 1, δ, δ * κ, δ; 1, δ, δ * κ ^ 2, δ * κ] := by
    have hE : ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        OperatorSpace.embeddingFunctional c d Skein.TorusChart.contMDiff_thickTorusEmbedding
          Skein.TorusChart.injective_thickTorusEmbedding
          Skein.TorusChart.preserves_thickTorusEmbedding Λ
          ((rep Surface.torusOrientation ∅ A c d
              (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)))
            (OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅)) = 1 := fun M =>
      (OperatorSpace.embeddingFunctional_rep_mk_empty c d
        Skein.TorusChart.contMDiff_thickTorusEmbedding
        Skein.TorusChart.injective_thickTorusEmbedding
        Skein.TorusChart.preserves_thickTorusEmbedding Λ _).trans h0
    ext i j
    fin_cases i <;> fin_cases j
    · exact hE (Ms 0)
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 0) hK₁ (by simp [Ms]) h01
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 0) hK₂ (by simp [Ms]) h10
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 0) hK₃ (by simp [Ms]) h11
    · exact hE (Ms 1)
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 1) hK₁
        (by simp [Ms, Torus.twistMatrix]) h11
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 1) hK₂
        (by simp [Ms, Torus.twistMatrix]) h10
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 1) hK₃
        (by simp [Ms, Torus.twistMatrix]) h21
    · exact hE (Ms 2)
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 2) hK₁ (by simpa [Ms] using hneg) h10
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 2) hK₂ (by simp [Ms]) h11
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 2) hK₃ (by simp [Ms]) h01
    · exact hE (Ms 3)
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 3) hK₁ (by simpa [Ms] using hneg) h10
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 3) hK₂ (by simp [Ms]) h21
    · exact embeddingFunctional_rep_slDiffeo_mk c d Λ (Ms 3) hK₃ (by simp [Ms]) h11
  rw [e, det_torusValues]
  have h1 : κ - 1 ≠ 0 := fun h => hκ (by rw [sub_eq_zero.1 h]; norm_num)
  have h2 : κ + 1 ≠ 0 := fun h => hκ (by rw [eq_neg_of_add_eq_zero_left h]; norm_num)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hδ) (pow_ne_zero 3 h1)) h2

/-- **Four independent operators on the torus at a twelfth root of unity.**  Let `A ^ 6 = -1`.
Then the classes of the empty link and of the bands over the curves of slopes `(0, 1)`, `(1, 0)`
and `(1, 1)` are linearly independent in the operator space of the torus.

The functional `Skein.linkingFunctional` on the skein module of `ℝ³` has the value
`(-A² - A⁻²) ^ n * (-A³) ^ σ` on the class of a framed link with `n` components and total
self-linking number `σ` modulo `4`, and the images in `ℝ³` of the bands over the curves of slopes
`(0, 1)`, `(1, 0)`, `(1, 1)` and `(2, 1)` have one component and the total self-linking numbers
`0`, `0`, `1` and `2`. -/
theorem linearIndependent_operatorSpace_torus (hA : (A : ℂ) ^ 6 = -1)
    {K₁ K₂ K₃ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK₁ : shadow K₁ = Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1) :
    LinearIndependent ℂ ![OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₁,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₂,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₃] := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hA12 : (A : ℂ) ^ 12 = 1 := by
    rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, hA]
    norm_num
  have hA12' : A ^ 12 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hA12, Units.val_one])
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h4 : (A : ℂ) ^ 4 = -1 := by
      linear_combination (-(A : ℂ) ^ 2) * h0 - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hAA
    have h12 : (A : ℂ) ^ 12 = -1 := by
      rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, h4]
      norm_num
    rw [hA12] at h12
    norm_num at h12
  have hκ : ((Skein.linkingUnit ℂ A 1 : ℂˣ) : ℂ) = -(A : ℂ) ^ 3 := by
    simp [Skein.linkingUnit]
  have hκ2 : (-(A : ℂ) ^ 3) ^ 2 ≠ 1 := by
    rw [show (-(A : ℂ) ^ 3) ^ 2 = (A : ℂ) ^ 6 by ring, hA]
    norm_num
  have h2 : (((2 : ℕ) : ZMod 4)).val = 2 := rfl
  have hΛ := Skein.linkingFunctional_mk ℂ A hA12'
  refine linearIndependent_operatorSpace_torus_of_functional c d
    (Skein.linkingFunctional ℂ A hA12') hδ hκ2 ?_ (fun N hN => ?_) (fun N hN => ?_)
    (fun N hN => ?_) (fun N hN => ?_) hK₁ hK₂ hK₃
  · rw [hΛ, Skein.linkingValue_empty]
  · rw [hΛ, Skein.linkingValue,
      Skein.numComponents_of_coe_eq_torusCurve (isCoprime_zero_left.2 isUnit_one) hN,
      Skein.selfLinking_of_coe_eq_longitude hN, ZMod.val_zero, pow_zero, pow_one, mul_one]
  · rw [hΛ, Skein.linkingValue, Skein.numComponents_of_coe_eq_torusCurve isCoprime_one_left hN,
      Skein.selfLinking_of_coe_eq_meridian hN, ZMod.val_zero, pow_zero, pow_one, mul_one]
  · rw [hΛ, Skein.linkingValue, Skein.numComponents_of_coe_eq_torusCurve isCoprime_one_right hN,
      Skein.selfLinking_of_coe_eq_diagonal hN, hκ, show (1 : ZMod 4).val = 1 from rfl, pow_one,
      pow_one]
  · rw [hΛ, Skein.linkingValue, Skein.numComponents_of_coe_eq_torusCurve isCoprime_one_right hN,
      Skein.selfLinking_of_coe_eq_slope (k := 2) hN, hκ, h2, pow_one]

end Torus

end QuantumRep
