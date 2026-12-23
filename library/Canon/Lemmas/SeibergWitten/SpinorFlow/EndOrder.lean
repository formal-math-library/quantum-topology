/-
The order at a puncture of the section given by a product of spinors.
-/
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts
import Canon.Lemmas.EmbeddedContact.Index.EndPair
import Canon.Lemmas.SeibergWitten.SpinorFlow.ContactVector
import Canon.Lemmas.SeibergWitten.SpinorFlow.TubeMotion
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Products of spinors near an end of a surface

Near a puncture a surface tends to a closed orbit. A section of the contact planes that is given by
a product of spinors turns there as often as the spinors do on the boundary of a tube about the
orbit, times the multiplicity of the end.

## Main results

* `SeibergWitten.SpinorFlow.hasOrder_puncture`: these turns.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine (LinearTube)
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

section Plane

variable {v n n' : Fin 3 → ℝ} {a b : ℍ[ℝ]}

/-- Two vectors of a positive frame of the plane are linearly independent. -/
theorem eq_zero_of_smul_add_smul {A B : ℂ} (h : 0 < (conj A * B).im) {x y : ℝ}
    (hxy : x • A + y • B = 0) : x = 0 ∧ y = 0 := by
  have h1 : x • (conj A * A) + y • (conj A * B) = 0 := by
    rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, hxy, mul_zero]
  have h2 : (conj A * A).im = 0 := by simp [mul_comm]
  have h3 := congrArg Complex.im h1
  simp only [add_im, smul_im, smul_eq_mul, h2, mul_zero, zero_add, zero_im, mul_eq_zero,
    h.ne', or_false] at h3
  have hA : A ≠ 0 := fun h0 => by simp [h0] at h
  rw [h3, zero_smul, add_zero, smul_eq_zero] at hxy
  exact ⟨hxy.resolve_right hA, h3⟩

/-- The winding number of the conjugate of a curve. -/
theorem hasWinding_neg_conj {f : ℝ → ℂ} {T : ℝ} {k : ℤ} (h : Ends.HasWinding f T k) :
    Ends.HasWinding (fun t => -conj (f t)) T (-k) := by
  obtain ⟨h0, φ, hφ, hf, hk⟩ := h
  have h1 : Ends.HasWinding (fun t => conj (f t)) T (-k) := by
    refine ⟨fun t => (map_ne_zero _).2 (h0 t), fun t => -φ t, hφ.neg, fun t => ?_, ?_⟩
    · refine (congrArg conj (hf t)).trans ?_
      rw [map_mul, conj_ofReal, ← exp_conj, RCLike.norm_conj]
      simp [conj_ofNat]
    · push_cast
      linarith
  simpa using h1.const_mul (neg_ne_zero.2 one_ne_zero)

/-- The product of spinors of the two lines in coordinates. -/
theorem imJ_add_imK (hb : imQ ![1, 0, 0] * b = -(b * imQ n)) :
    ((b * star a).imJ : ℂ) + (b * star a).imK * I =
      -conj (spinorInner n a (orbitSpinor 1 * b)) := by
  have h1 : orbitSpinor 1 * b * imQ n = -(orbitSpinor 1 * (imQ ![1, 0, 0] * b)) := by
    rw [hb, mul_neg, neg_neg, mul_assoc]
  have h2 : (orbitSpinor 1).re = 0 ∧ (orbitSpinor 1).imI = 0 ∧ (orbitSpinor 1).imJ = 1 ∧
      (orbitSpinor 1).imK = 0 := by simp [orbitSpinor]
  rw [spinorInner_eq_spinorQuotient, LargeField.spinorQuotient, h1]
  apply Complex.ext
  · simp [Quaternion.inner_def, h2]
    ring
  · simp [Quaternion.inner_def, h2, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- The coordinates vanish only if the lines are opposite. -/
theorem eq_neg_of_imJ_eq_zero (ha : imQ ![1, 0, 0] * a = a * imQ n)
    (hb : imQ ![1, 0, 0] * b = -(b * imQ n')) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hJ : (b * star a).imJ = 0) (hK : (b * star a).imK = 0) : imQ n' = -imQ n := by
  have h1 : star a * imQ ![1, 0, 0] = imQ n * star a := by
    have h2 := congrArg star ha
    rwa [star_mul, star_mul, LargeField.star_imQ, LargeField.star_imQ, mul_neg, neg_mul,
      neg_inj] at h2
  have h2 : imQ ![1, 0, 0] * (b * star a) = b * star a * imQ ![1, 0, 0] := by
    generalize b * star a = q at hJ hK ⊢
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hJ, hK]
  rw [← mul_assoc, hb, mul_assoc, h1, neg_mul, mul_assoc, ← sub_eq_zero, ← neg_add', ← mul_add,
    neg_eq_zero, ← add_mul] at h2
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb0)).resolve_right (star_ne_zero.2 ha0))

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v n : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {y : Y}

/-- The vector of a quaternion in coordinates of the contact plane. -/
theorem frameCoord_frameVector {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (q : ℍ[ℝ]) :
    frameCoord α J ψ y (frameVector e y q) = q.imI • frameCoord α J ψ y (e 0 y) +
      q.imJ • frameCoord α J ψ y (e 1 y) + q.imK • frameCoord α J ψ y (e 2 y) := by
  have h1 (x : EuclideanSpace ℝ (Fin 3)) := frameCoord_eq (α := α) (J := J) ψ y x
  rw [h1, frameVector_apply, map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul]
  exact congrArg₂ (· + ·) (congrArg₂ (q.imI • · + q.imJ • ·) (h1 _).symm (h1 _).symm)
    (congrArg (q.imK • ·) (h1 _).symm)

/-- Where the Reeb field is the first field of the frame, the vector of a quaternion is a
combination of the other ones. -/
theorem frameCoord_contactVector (hα : IsReebFrame o e.isFrame α v) (hy : v y = ![1, 0, 0])
    (q : ℍ[ℝ]) : frameCoord α J ψ y (contactVector e.toFun α v y q) =
      q.imJ • frameCoord α J ψ y (e.toFun 1 y) + q.imK • frameCoord α J ψ y (e.toFun 2 y) := by
  obtain ⟨h2, h3⟩ := planeCoord_contactVector (J := J) hα y (ψ y) q
  rw [hy, ← frameCoord_eq, frameCoord_frameVector] at h2
  rw [frameCoord_eq, h3, ← frameCoord_eq, frameCoord_frameVector]
  simp [imQ_imI, imQ_imJ, imQ_imK] at h2
  rw [h2, smul_zero, zero_add]

/-- There the other two fields are a positive frame. -/
theorem im_conj_frameCoord_pos (hα : IsReebFrame o e.isFrame α v) (hJ : IsCompatibleStructure α J)
    (hy : v y = ![1, 0, 0]) (hψ : α y (fun _ => ψ y) = 0) (hψ0 : ψ y ≠ 0) :
    0 < (conj (frameCoord α J ψ y (e.toFun 1 y)) * frameCoord α J ψ y (e.toFun 2 y)).im := by
  have h2 : imQ (v y) * imQ ![0, 1, 0] = imQ ![0, 0, 1] := by
    rw [hy]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h3 := im_conj_planeCoord_pos hα hJ hψ hψ0 (X := imQ ![0, 1, 0]) (fun h => by
    simpa [imQ_imJ] using congrArg QuaternionAlgebra.imJ h) (by
      rw [hy]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])
  rw [h2, ← frameCoord_eq, ← frameCoord_eq, frameCoord_frameVector, frameCoord_frameVector] at h3
  simpa [imQ_imI, imQ_imJ, imQ_imK] using h3

variable [T2Space Y] {T : LinearTube e.toFun} {w : Parametrisation Y} {p : w.Domain} {σ : ℤˣ}
  {m : ℕ} {P : ℝ → Y → Y} {a b : ℝ × Y → ℍ[ℝ]}

/-- **The turns near a puncture** of the section of the contact planes given by a product. -/
theorem hasOrder_puncture [T2Space w.Domain] (hα : IsReebFrame o e.isFrame α v)
    (hJ : IsCompatibleStructure α J) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
    (hψα : ∀ y, α y (fun _ => ψ y) = 0) (hψT : ∀ y ∈ T.orbit, ψ y = e.toFun 1 y)
    (hT : ∀ y ∈ T.image T.radius, v y = ![1, 0, 0]) (hw : ContinuousOn w.map w.interior)
    (hp : w.IsEnd α p σ T.orbit m) (hP : Continuous fun q : ℝ × Y => P q.1 q.2)
    (hPT : ∀ (t : ℝ) (z : ℂ) (ε : ℝ), ‖z‖ + |ε| < T.radius → P ε (T (t, z)) = T (t, z + ε)) {ε : ℝ}
    (hε : 0 < ε) (hεT : ε < T.radius / 3)
    (hPn : ∀ κ ∈ Icc 0 ε, ∀ y, ‖imQ (n (P κ y)) - imQ (n (P ε y))‖ < 2)
    (ha : Continuous a) (hb : Continuous b)
    (hav : ∀ q, imQ (v q.2) * a q = a q * imQ (n q.2))
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) {R : ℝ}
    (ha0 : ∀ s t z, R ≤ |s| → ε / 2 ≤ ‖z‖ → ‖z‖ ≤ T.radius / 2 → a (s, T (t, z)) ≠ 0)
    (hb0 : ∀ s t z, R ≤ |s| → ‖z‖ ≤ T.radius / 2 → b (s, T (t, z)) ≠ 0) {s₀ : ℝ}
    (hs₀ : R ≤ (σ : ℤ) * s₀) {k : ℤ} (hk : Ends.HasWinding (fun t =>
      spinorInner (n (T (t, (T.radius / 3 : ℝ)))) (a (s₀, T (t, (T.radius / 3 : ℝ))))
        (orbitSpinor 1 * b (s₀, T (t, (T.radius / 3 : ℝ))))) T.period k)
    {s : w.Domain → EuclideanSpace ℝ (Fin 3)} (hs : ∀ᶠ z in 𝓝[≠] p, s z =
      contactVector e.toFun α v (w.map z).2
        (b (w.map z) * star (a ((w.map z).1, P ε (w.map z).2)))) :
    HasOrder (fun ζ => frameCoord α J ψ (w.map ((chartAt ℂ p).symm ζ)).2 (s ((chartAt ℂ p).symm ζ)))
      (chartAt ℂ p p) (σ * (m * k)) := by
  set r : ℝ := T.radius / 3
  have hr : 0 < r := by have := T.radius_pos; positivity
  have hTr : T.radius = 3 * r := by ring
  let c (k : Fin 3) (y : Y) : ℂ := frameCoord α J ψ y (e.toFun k y)
  have hc (k : Fin 3) {y : Y} (hy : ψ y ≠ 0) : ContinuousAt (c k) y :=
    (continuousWithinAt_univ _ _).1 (continuousWithinAt_frameCoord (f := id) hα.isContactForm hJ
      hψ.continuous.continuousWithinAt (contMDiffOn_univ.1
        (e.isFrame.contMDiffOn k)).continuous.continuousWithinAt ⟨hψα _, hy⟩)
  let A (x : ℝ) (y : Y) : ℂ := (1 - x : ℝ) * c 1 y + x
  let B (x : ℝ) (y : Y) : ℂ := (1 - x : ℝ) * c 2 y + x * I
  let V (x s τ τ' : ℝ) (y : Y) : ℂ := (b (s, P τ y) * star (a (s, P τ' y))).imJ • A x y +
    (b (s, P τ y) * star (a (s, P τ' y))).imK • B x y
  -- the neighbourhood of the orbit
  let δ := min (ε / 2) (r / 2)
  have hδ : 0 < δ := by positivity
  let N : Set Y :=
    {y | y ∈ T.image δ ∧ ψ y ≠ 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < (conj (A x y) * B x y).im}
  have hδT : δ ≤ T.radius := by
    have := min_le_right (ε / 2) (r / 2)
    linarith
  have hv (q : ℝ × ℂ) (hq : ‖q.2‖ < T.radius) : v (T q) = ![1, 0, 0] := hT _ ⟨q, hq, rfl⟩
  have hN : N ∈ 𝓝ˢ T.orbit := mem_nhdsSet_iff_forall.2 fun y hy => by
    obtain ⟨q, hq : q.2 = 0, rfl⟩ := id hy
    have hψ0 : ψ (T q) ≠ 0 := by
      rw [hψT _ hy]
      exact (e.isFrame.linearIndependent (mem_univ (T q))).ne_zero 1
    have h1 : c 1 (T q) = 1 := by
      have h2 := frameCoord_self hα.isContactForm hJ (hψα (T q)) hψ0
      rwa [hψT _ hy] at h2
    have h2 : 0 < (conj (c 1 (T q)) * c 2 (T q)).im :=
      im_conj_frameCoord_pos hα hJ (hv q (by simpa [hq] using T.radius_pos)) (hψα (T q)) hψ0
    refine Filter.inter_mem ((VortexLine.LinearTube.isOpen_image T e.isFrame hδT).mem_nhds
      ⟨q, by simpa [hq] using hδ, rfl⟩) (Filter.inter_mem (eventually_ne_zero (f := id) (w := ψ)
        hψ.continuous.continuousAt hψ0) ?_)
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun y x => 0 < (conj (A x y) * B x y).im) fun x hx => ?_
    have h3 (k : Fin 3) : ContinuousAt (fun q : Y × ℝ => c k q.1) (T q, x) :=
      ContinuousAt.comp (g := c k) (x := (T q, x)) (hc k hψ0) continuousAt_fst
    have h4 : ContinuousAt (fun q : Y × ℝ => (conj (A q.2 q.1) * B q.2 q.1).im) (T q, x) := by
      have h5 := h3 1
      have h6 := h3 2
      have h7 := continuous_conj
      simp only [A, B]
      fun_prop
    refine h4.eventually (lt_mem_nhds ?_)
    simp only [A, B, h1]
    rw [h1, map_one, one_mul] at h2
    have h5 : (1 - x : ℝ) * (1 : ℂ) + x = 1 := by
      push_cast
      ring
    rw [h5, map_one, one_mul, add_im, im_ofReal_mul, im_ofReal_mul, I_im, mul_one]
    rcases hx.1.eq_or_lt with h6 | h6
    · simpa [← h6] using h2
    · linarith [mul_nonneg (sub_nonneg.2 hx.2) h2.le]
  have hnear : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ p p),
      ContinuousAt (fun ζ => w.map ((chartAt ℂ p).symm ζ)) ζ ∧
        (w.map ((chartAt ℂ p).symm ζ)).2 ∈ N ∧ R ≤ (σ : ℤ) * (w.map ((chartAt ℂ p).symm ζ)).1 := by
    have h1 := hp.tendsToEnd hα.isContactForm
    have h0 : ∀ᶠ z in 𝓝[≠] p, z ∈ w.interior :=
      nhdsNE_le_cofinite p w.punctures.finite_toSet.compl_mem_cofinite
    filter_upwards [(tendsto_chartAt_symm p).eventually (h0.and ((h1.near hN).and (h1.height R))),
      nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))] with ζ h2 h3
    exact ⟨(hw.continuousAt (w.isOpen_interior.mem_nhds h2.1)).comp
      ((chartAt ℂ p).continuousAt_symm h3), h2.2.1 0 ⟨le_rfl, zero_le_one⟩,
      (h2.2.2 0 ⟨le_rfl, zero_le_one⟩).le⟩
  have key {X τ τ' : ℝ → ℝ} {S : ℝ × ℝ → ℝ} (hX : Continuous X) (hτ : Continuous τ)
      (hτ' : Continuous τ') (hS : Continuous S) (h : ∀ κ ∈ Icc (0 : ℝ) 1, X κ ∈ Icc (0 : ℝ) 1 ∧
        τ κ ∈ Icc 0 r ∧ τ' κ ∈ Icc ε r ∧ (∀ y, ‖imQ (n (P (τ κ) y)) - imQ (n (P (τ' κ) y))‖ < 2) ∧
        ∀ s, R ≤ (σ : ℤ) * s → R ≤ (σ : ℤ) * S (κ, s)) {k : ℤ}
      (h0 : HasOrder (fun ζ => V (X 0) (S (0, (w.map ((chartAt ℂ p).symm ζ)).1)) (τ 0) (τ' 0)
        (w.map ((chartAt ℂ p).symm ζ)).2) (chartAt ℂ p p) k) :
      HasOrder (fun ζ => V (X 1) (S (1, (w.map ((chartAt ℂ p).symm ζ)).1)) (τ 1) (τ' 1)
        (w.map ((chartAt ℂ p).symm ζ)).2) (chartAt ℂ p p) k := by
    refine h0.of_homotopy (H := fun κ ζ => V (X κ) (S (κ, (w.map ((chartAt ℂ p).symm ζ)).1)) (τ κ)
      (τ' κ) (w.map ((chartAt ℂ p).symm ζ)).2) ?_
    filter_upwards [hnear] with ζ hζ κ hκ
    obtain ⟨hκX, hκτ, hκτ', hκn, hκS⟩ := h κ hκ
    obtain ⟨h1, ⟨⟨⟨t, z⟩, hz, htz⟩, h2, h3⟩, h4⟩ := hζ
    have h5 : ContinuousAt (fun q : ℝ × ℂ => w.map ((chartAt ℂ p).symm q.2)) (κ, ζ) :=
      ContinuousAt.comp (g := fun ζ => w.map ((chartAt ℂ p).symm ζ)) (x := (κ, ζ)) h1
        continuousAt_snd
    have h6 (k : Fin 3) : ContinuousAt (fun q : ℝ × ℂ => c k (w.map ((chartAt ℂ p).symm q.2)).2)
        (κ, ζ) := ContinuousAt.comp (g := c k)
          (f := fun q : ℝ × ℂ => (w.map ((chartAt ℂ p).symm q.2)).2) (hc k h2)
          (continuousAt_snd.comp h5)
    have h7 {τ : ℝ → ℝ} (hτ : Continuous τ) : ContinuousAt (fun q : ℝ × ℂ =>
        (S (q.1, (w.map ((chartAt ℂ p).symm q.2)).1), P (τ q.1) (w.map ((chartAt ℂ p).symm q.2)).2))
          (κ, ζ) :=
      (hS.continuousAt.comp (f := fun q : ℝ × ℂ => (q.1, (w.map ((chartAt ℂ p).symm q.2)).1))
        (continuousAt_fst.prodMk (continuousAt_fst.comp h5))).prodMk
          (hP.continuousAt.comp (f := fun q : ℝ × ℂ => (τ q.1, (w.map ((chartAt ℂ p).symm q.2)).2))
            ((hτ.continuousAt.comp continuousAt_fst).prodMk (continuousAt_snd.comp h5)))
    have hPT' {τ : ℝ} (hτ : τ ∈ Icc 0 r) : ‖z + τ‖ ≤ T.radius / 2 ∧ τ - ε / 2 ≤ ‖z + τ‖ ∧
        P τ (w.map ((chartAt ℂ p).symm ζ)).2 = T (t, z + τ) := by
      have h8 : ‖(τ : ℂ)‖ = τ := by rw [norm_real, Real.norm_of_nonneg hτ.1]
      have h9 : ‖z‖ ≤ ε / 2 := hz.le.trans (min_le_left _ _)
      have h10 : ‖z‖ ≤ r / 2 := hz.le.trans (min_le_right _ _)
      have h11 := norm_add_le z τ
      have h12 := norm_sub_le (z + τ) z
      rw [add_sub_cancel_left, h8] at h12
      rw [h8] at h11
      refine ⟨?_, ?_, ?_⟩
      · linarith [hτ.2]
      · linarith
      · rw [← htz]
        refine hPT t z τ ?_
        rw [abs_of_nonneg hτ.1]
        linarith [hτ.2]
    refine ⟨?_, fun h0 => ?_⟩
    · have h8 := (hb.continuousAt.comp (h7 hτ)).mul
        (continuous_star.continuousAt.comp (ha.continuousAt.comp (h7 hτ')))
      have h9 : ContinuousAt (fun q : ℝ × ℂ => X q.1) (κ, ζ) :=
        hX.continuousAt.comp continuousAt_fst
      have h10 := h6 1
      have h11 := h6 2
      refine ((Quaternion.continuous_imJ.continuousAt.comp h8).smul ?_).add
        ((Quaternion.continuous_imK.continuousAt.comp h8).smul ?_)
      · simp only [A]
        fun_prop
      · simp only [B]
        fun_prop
    · obtain ⟨h8, h9⟩ := eq_zero_of_smul_add_smul (h3 (X κ) hκX) h0
      obtain ⟨h10, -, h11⟩ := hPT' hκτ
      obtain ⟨h12, h13, h14⟩ := hPT' ⟨hε.le.trans hκτ'.1, hκτ'.2⟩
      have h15 : R ≤ |S (κ, (w.map ((chartAt ℂ p).symm ζ)).1)| := by
        have h16 : |((σ : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or σ with h | h <;> simp [h]
        refine (hκS _ h4).trans ((le_abs_self _).trans_eq ?_)
        rw [abs_mul, h16, one_mul]
      have h16 := hκn (w.map ((chartAt ℂ p).symm ζ)).2
      have h17 : ‖z + (τ κ : ℂ)‖ < T.radius := h10.trans_lt (half_lt_self T.radius_pos)
      have h18 : ‖z + (τ' κ : ℂ)‖ < T.radius := h12.trans_lt (half_lt_self T.radius_pos)
      rw [h11, h14] at h8 h9 h16
      have h19 := eq_neg_of_imJ_eq_zero (hv (t, _) h18 ▸ hav (_, T (t, z + τ' κ)))
        (hv (t, _) h17 ▸ hbv (_, T (t, z + τ κ))) (ha0 _ _ _ h15 (by linarith [hκτ'.1]) h12)
        (hb0 _ _ _ h15 h10) h8 h9
      rw [h19, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, norm_imQ_eq_one (hn1 _)] at h16
      norm_num at h16
  have h1 : HasOrder (fun ζ => V 1 s₀ r r (w.map ((chartAt ℂ p).symm ζ)).2) (chartAt ℂ p p)
      (σ * (m * k)) := by
    have h0 (t : ℝ) : P r (T (t, 0)) = T (t, r) := by
      rw [hPT t 0 r (by rw [norm_zero, zero_add, abs_of_pos hr]; linarith), zero_add]
    have hrange : range (fun t => T (t, 0)) = T.orbit := by
      ext y
      exact ⟨fun ⟨t, ht⟩ => ⟨(t, 0), rfl, ht⟩, fun ⟨q, hq, hy⟩ => ⟨q.1, by
        rw [← hy]
        exact congrArg T (Prod.ext rfl (show q.2 = 0 from hq).symm)⟩⟩
    have hV : V 1 s₀ r r = fun y => ((b (s₀, P r y) * star (a (s₀, P r y))).imJ : ℂ) +
        (b (s₀, P r y) * star (a (s₀, P r y))).imK * I := by
      funext y
      simp [V, A, B]
    have h1 : Continuous (V 1 s₀ r r) := by
      have h2 : Continuous fun y => (s₀, P r y) :=
        continuous_const.prodMk (hP.comp (f := fun y => (r, y)) (by fun_prop))
      have h3 := (hb.comp h2).mul (continuous_star.comp (ha.comp h2))
      rw [hV]
      exact (continuous_ofReal.comp (Quaternion.continuous_imJ.comp h3)).add
        ((continuous_ofReal.comp (Quaternion.continuous_imK.comp h3)).mul continuous_const)
    have h2 := hp.hasOrder hα.isContactForm (fun y _ => h1.continuousAt)
      (LinearTube.isReebOrbit hα hv) hrange (d := -k) ?_ (K := fun z => V 1 s₀ r r (w.map z).2) ?_
    · simpa using h2
    · refine (congrArg (fun f => Ends.HasWinding f T.period (-k)) (funext fun t => ?_)).mp
        (hasWinding_neg_conj hk)
      have h3 : ‖(r : ℂ)‖ < T.radius := by
        rw [norm_real, Real.norm_of_nonneg hr.le]
        linarith
      rw [← imJ_add_imK (hv (t, r) h3 ▸ hbv (s₀, T (t, r))), hV]
      simp only [h0]
    · have h3 : ∀ᶠ z in 𝓝[≠] p, z ∈ w.interior :=
        nhdsNE_le_cofinite p w.punctures.finite_toSet.compl_mem_cofinite
      filter_upwards [h3] with z hz
      exact ⟨h1.continuousAt.comp (f := fun z => (w.map z).2)
        (continuousAt_snd.comp (hw.continuousAt (w.isOpen_interior.mem_nhds hz))), rfl⟩
  have h2 := key (X := fun κ => 1 - κ) (τ := fun κ => ε + (1 - κ) * (r - ε))
    (τ' := fun κ => ε + (1 - κ) * (r - ε)) (S := fun q => q.1 * q.2 + (1 - q.1) * s₀) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (k := σ * (m * k)) (fun κ hκ => ?_)
    (by simpa using h1)
  · have h3 := key (X := fun κ => 0) (τ := fun κ => (1 - κ) * ε) (τ' := fun κ => ε)
      (S := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (k := σ * (m * k))
      (fun κ hκ => ?_) (by simpa using h2)
    · refine h3.congr ?_
      have h4 := (tendsto_chartAt_symm p).eventually hs
      filter_upwards [hnear, h4] with ζ hζ h5
      obtain ⟨-, ⟨⟨⟨t, z⟩, hz, htz⟩, -, -⟩, -⟩ := hζ
      have h6 : P 0 (w.map ((chartAt ℂ p).symm ζ)).2 = (w.map ((chartAt ℂ p).symm ζ)).2 := by
        rw [← htz, hPT t z 0 (by simpa using hz.trans_le hδT), ofReal_zero, add_zero]
      rw [h5, frameCoord_contactVector hα (htz ▸ hv (t, z) (hz.trans_le hδT))]
      simp [V, A, B, c, h6]
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩, ⟨le_rfl, hεT.le⟩,
        hPn _ ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩, fun s hs => hs⟩
  · have h3 : ε + (1 - κ) * (r - ε) ∈ Icc ε r :=
      ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩
    refine ⟨⟨by linarith [hκ.2], by linarith [hκ.1]⟩, ⟨hε.le.trans h3.1, h3.2⟩, h3,
      fun y => by simp, fun s hs => ?_⟩
    have h4 := mul_le_mul_of_nonneg_left hs hκ.1
    have h5 := mul_le_mul_of_nonneg_left hs₀ (sub_nonneg.2 hκ.2)
    linarith

end SeibergWitten.SpinorFlow
