/-
Fields beside one another along framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TangentLine

/-!
# Sides of framed curves

Whether one field along a family of curves can be moved straight to another without becoming
tangent is an open condition.  A framing which is upright at the ends of an arc may therefore be
made upright near the ends.

## Main definitions and results

* `Links5.eventually_isBeside`: being beside is an open condition.
* `Links5.tilt l p`: the framed point `p` with the horizontal part of its vector scaled by `l`.
* `Links5.endCut η`: a cut-off function, zero near the ends of `[0, 1]`.
* `Links5.exists_pos_forall_isBeside_tilt`: framings made upright near the ends.
-/

noncomputable section

open Set Function Filter Skein
open Canon (curveVelocity lineBetween)
open Canon.Skein (FramedPoint arcVelocity thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

/-! ### Vectors beside one another -/

section Vectors

variable {u v w : EuclideanSpace ℝ (Fin 2) × ℝ}

theorem isBeside_self : IsBeside u v v ↔ LinearIndependent ℝ ![u, v] := by
  have e : ∀ θ : ℝ, (1 - θ) • v + θ • v = v := fun θ => by rw [← add_smul]; simp
  exact ⟨fun h => by simpa [e] using h 0 ⟨le_rfl, zero_le_one⟩, fun h θ _ => by rwa [e]⟩

theorem IsBeside.symm (h : IsBeside u v w) : IsBeside u w v := fun θ hθ => by
  have := h (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rwa [sub_sub_cancel, add_comm] at this

theorem IsBeside.left (h : IsBeside u v w) : LinearIndependent ℝ ![u, v] := by
  simpa using h 0 ⟨le_rfl, zero_le_one⟩

theorem IsBeside.right (h : IsBeside u v w) : LinearIndependent ℝ ![u, w] := h.symm.left

theorem IsBeside.smul_left (h : IsBeside u v w) {k : ℝ} (hk : k ≠ 0) : IsBeside (k • u) v w :=
  fun θ hθ => by
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (h θ hθ) (x * k) y (by rwa [mul_smul])
    exact ⟨(mul_eq_zero.1 hx).resolve_right hk, hy⟩

theorem IsBeside.smul_right (h : IsBeside u v w) {k : ℝ} (hk : 0 < k) : IsBeside u v (k • w) :=
  fun θ hθ => by
    have hl : 0 < 1 - θ + θ * k := by
      rcases hθ.2.lt_or_eq with h1 | rfl
      · nlinarith [mul_nonneg hθ.1 hk.le]
      · simpa using hk
    have hθ' : θ * k / (1 - θ + θ * k) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hθ.1 hk.le) hl.le, by rw [div_le_one hl]; linarith [hθ.2]⟩
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (h _ hθ') x (y * (1 - θ + θ * k)) (by
      rw [← e]
      have e1 : (1 - θ + θ * k) * (1 - θ * k / (1 - θ + θ * k)) = 1 - θ := by
        field_simp
        ring
      have e2 : (1 - θ + θ * k) * (θ * k / (1 - θ + θ * k)) = θ * k := by field_simp
      rw [mul_smul, smul_add, smul_smul (1 - θ + θ * k), smul_smul (1 - θ + θ * k), e1, e2,
        mul_smul θ])
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hl.ne'⟩

/-- Vectors beside one another do not become opposite modulo the tangent. -/
theorem IsBeside.pos (h : IsBeside u v w) {α β : ℝ} (e : w = α • u + β • v) : 0 < β := by
  by_contra hβ
  push Not at hβ
  have hd : 0 < 1 - β := by linarith
  have := h (1 / (1 - β)) ⟨by positivity, by rw [div_le_one hd]; linarith⟩
  refine one_ne_zero (neg_eq_zero.1 ((LinearIndependent.pair_iff.1 this (α / (1 - β)) (-1) ?_).2))
  rw [e]
  have h1 : (1 : ℝ) - 1 / (1 - β) + 1 / (1 - β) * β = 0 := by field_simp; ring
  calc _ = (α / (1 - β) - 1 / (1 - β) * α) • u -
        ((1 : ℝ) - 1 / (1 - β) + 1 / (1 - β) * β) • v := by module
    _ = 0 := by rw [h1, zero_smul, sub_zero, div_mul_eq_mul_div, one_mul, sub_self, zero_smul]

theorem isBeside_map (L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) :
    IsBeside (L u) (L v) (L w) ↔ IsBeside u v w := by
  refine forall₂_congr fun θ _ => ?_
  rw [show ![L u, (1 - θ) • L v + θ • L w] = L.toLinearMap ∘ ![u, (1 - θ) • v + θ • w] from
    funext fun i => by fin_cases i <;> simp]
  exact L.toLinearMap.linearIndependent_iff_of_injOn L.injective.injOn

/-- Being beside is an open condition on three vectors. -/
theorem isOpen_setOf_isBeside : IsOpen {p : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
    (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) |
      IsBeside p.1 p.2.1 p.2.2} := by
  refine isOpen_iff_mem_nhds.2 fun p hp =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
  refine ContinuousAt.eventually_mem (x := (p, θ)) (f := fun z : ((EuclideanSpace ℝ (Fin 2) × ℝ) ×
      (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) × ℝ =>
      ![z.1.1, (1 - z.2) • z.1.2.1 + z.2 • z.1.2.2]) ?_
    (isOpen_setOfPred_linearIndependent.mem_nhds (hp θ hθ))
  refine continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨continuous_fst.fst.continuousAt, ?_⟩)
  exact (((continuous_const.sub continuous_snd).smul continuous_fst.snd.fst).add
    (continuous_snd.smul continuous_fst.snd.snd)).continuousAt

end Vectors

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Where a field can be moved straight to another without becoming tangent, this is so nearby. -/
theorem eventually_isBeside {X : Type*} [TopologicalSpace X] {A B C : X → FramedPoint F}
    {s : Set X} {x : X} (hA : ContinuousWithinAt A s x) (hB : ContinuousWithinAt B s x)
    (hC : ContinuousWithinAt C s x) (hAB : ∀ y ∈ s, (B y).proj = (A y).proj)
    (hAC : ∀ y ∈ s, (C y).proj = (A y).proj) (hx : x ∈ s)
    (h : IsBeside (A x).vector (B x).vector (C x).vector) :
    ∀ᶠ y in 𝓝[s] x, IsBeside (A y).vector (B y).vector (C y).vector := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ) (TangentSpace thickeningModel)
    (A x).proj
  have hmem : (A x).proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hbase : ∀ᶠ y in 𝓝[s] x, (A y).proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel)).continuousAt.comp_continuousWithinAt hA
      |>.eventually (e.open_baseSet.mem_nhds hmem)
  have hcont : ∀ D : X → FramedPoint F, ContinuousWithinAt D s x → (D x).proj = (A x).proj →
      ContinuousWithinAt (fun y => (e (D y)).2) s x := fun D hD hDx =>
    (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.2 (hDx.symm ▸ hmem))))
      |>.comp_continuousWithinAt hD
  have key : ∀ y ∈ s, (A y).proj ∈ e.baseSet →
      (IsBeside (A y).vector (B y).vector (C y).vector ↔
        IsBeside (e (A y)).2 (e (B y)).2 (e (C y)).2) := fun y hy hyb => by
    have h1 := hAB y hy
    have h2 := hAC y hy
    revert h1 h2 hyb
    obtain ⟨P, a⟩ := A y
    obtain ⟨Q, b⟩ := B y
    obtain ⟨R, c⟩ := C y
    rintro hyb (rfl : Q = P) (rfl : R = Q)
    exact (isBeside_map (e.continuousLinearEquivAt ℝ R hyb).toLinearEquiv).symm
  have hv : ContinuousWithinAt (fun y => ((e (A y)).2, (e (B y)).2, (e (C y)).2)) s x :=
    (hcont A hA rfl).prodMk ((hcont B hB (hAB x hx)).prodMk (hcont C hC (hAC x hx)))
  filter_upwards [hv.eventually (isOpen_setOf_isBeside.mem_nhds ((key x hx hmem).1 h)), hbase,
    self_mem_nhdsWithin] with y hy hyb hys
  exact (key y hys hyb).2 hy

/-! ### Tilted framings -/

/-- The framed point `p` with the horizontal part of its vector multiplied by `l`. -/
def tilt (l : ℝ) (p : FramedPoint F) : FramedPoint F :=
  ⟨p.proj, (l • p.vector.1, p.vector.2)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
@[simp] theorem tilt_proj (l : ℝ) (p : FramedPoint F) : (tilt l p).proj = p.proj := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
@[simp] theorem tilt_vector (l : ℝ) (p : FramedPoint F) :
    (tilt l p).vector = (l • p.vector.1, p.vector.2) := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
@[simp] theorem tilt_one (p : FramedPoint F) : tilt 1 p = p := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext (one_smul ℝ _) rfl))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An upright framed point is not tilted. -/
theorem tilt_of_eq_zero (l : ℝ) {p : FramedPoint F} (h : p.vector.1 = 0) : tilt l p = p := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  show l • p.vector.1 = p.vector.1
  rw [h, smul_zero]

/-- The tilted framed point depends smoothly on the framed point and on the factor. -/
theorem contMDiff_tilt : ContMDiff (𝓘(ℝ).prod thickeningModel.tangent) thickeningModel.tangent ∞
    fun q : ℝ × FramedPoint F => tilt q.1 q.2 := by
  have hE : ContMDiff (𝓘(ℝ).prod thickeningModel.tangent)
      ((𝓡∂ 2).tangent.prod 𝓘(ℝ).tangent) ∞
      fun q : ℝ × FramedPoint F => equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ q.2 :=
    contMDiff_equivTangentBundleProd.comp contMDiff_snd
  have hz : ContMDiff (𝓘(ℝ).prod thickeningModel.tangent) (𝓡∂ 2).tangent ∞
      fun q : ℝ × FramedPoint F => (⟨q.2.proj.1, 0⟩ : TangentBundle (𝓡∂ 2) F) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 2) : F → Type _)).comp
      (contMDiff_fst.comp ((Bundle.contMDiff_proj (TangentSpace thickeningModel)).comp
        contMDiff_snd))
  have hl : ContMDiff (𝓘(ℝ).prod thickeningModel.tangent) (𝓡∂ 2).tangent ∞
      fun q : ℝ × FramedPoint F => lineBetween (⟨q.2.proj.1, 0⟩ : TangentBundle (𝓡∂ 2) F)
        (equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ q.2).1 q.1 := fun q => by
    rw [← contMDiffWithinAt_univ]
    exact Canon.contMDiffWithinAt_lineBetween (hz q).contMDiffWithinAt
      (contMDiff_fst.comp hE q).contMDiffWithinAt contMDiff_fst.contMDiffAt.contMDiffWithinAt
      (mem_univ _) fun _ _ => rfl
  have h := (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := F) (I' := 𝓘(ℝ)) (M' := ℝ)
    (n := ∞)).comp (hl.prodMk (contMDiff_snd.comp hE))
  refine h.congr fun q => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  show q.1 • q.2.vector.1 = 0 + q.1 • (q.2.vector.1 - 0)
  rw [zero_add, sub_zero]

/-- A cut-off function: zero within `η / 2` of the ends of `[0, 1]`, one from `η` on. -/
def endCut (η t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / η - 1) * Real.smoothTransition (2 * (1 - t) / η - 1)

theorem contDiff_endCut (η : ℝ) : ContDiff ℝ ∞ (endCut η) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem endCut_mem_Icc (η t : ℝ) : endCut η t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem endCut_one_sub (η t : ℝ) : endCut η (1 - t) = endCut η t := by
  rw [endCut, endCut, sub_sub_cancel, mul_comm]

theorem endCut_eq_one {η t : ℝ} (hη : 0 < η) (ht : t ∈ Icc η (1 - η)) : endCut η t = 1 := by
  have h : ∀ x : ℝ, η ≤ x → Real.smoothTransition (2 * x / η - 1) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hη]
      linarith)
  rw [endCut, h t ht.1, h (1 - t) (by linarith [ht.2]), one_mul]

theorem endCut_eq_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ η / 2 ∨ 1 - η / 2 ≤ t) :
    endCut η t = 0 := by
  have h : ∀ x : ℝ, x ≤ η / 2 → Real.smoothTransition (2 * x / η - 1) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hη]
      linarith)
  rcases ht with ht | ht
  · rw [endCut, h t ht, zero_mul]
  · rw [endCut, h (1 - t) (by linarith), mul_zero]

/-- **Framings made upright near the ends.**  Let a field `V` along a family of arcs be upright at
the ends, and let it be possible to move a field `W` straight to `V` without making it tangent.
Then this stays so when the horizontal part of `V` is cut off near the ends. -/
theorem exists_pos_forall_isBeside_tilt {A V W : ℝ × ℝ → FramedPoint F}
    (hA : ContinuousOn A (Icc 0 1 ×ˢ Icc 0 1)) (hV : ContinuousOn V (Icc 0 1 ×ˢ Icc 0 1))
    (hW : ContinuousOn W (Icc 0 1 ×ˢ Icc 0 1))
    (hAV : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (V p).proj = (A p).proj)
    (hAW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (W p).proj = (A p).proj)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsBeside (A p).vector (W p).vector (V p).vector)
    (hend : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ), (V (v, t)).vector.1 = 0) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      IsBeside (A (v, t)).vector (W (v, t)).vector (tilt (endCut η t) (V (v, t))).vector := by
  have key : ∀ e ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 e, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 →
        IsBeside (A (q.1, t)).vector (W (q.1, t)).vector (tilt q.2 (V (q.1, t))).vector := by
    intro e he
    have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    set s : Set (ℝ × ℝ × ℝ) := {z | z.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 ∈ Icc (0 : ℝ) 1}
    have hpt : ContinuousOn (fun z : ℝ × ℝ × ℝ => (z.2.1, z.1)) s := by fun_prop
    have hmaps : MapsTo (fun z : ℝ × ℝ × ℝ => (z.2.1, z.1)) s (Icc 0 1 ×ˢ Icc 0 1) :=
      fun z hz => ⟨hz.1.1, hz.2⟩
    have hx : ((e, q) : ℝ × ℝ × ℝ) ∈ s := ⟨hq, heI⟩
    have hT : ContinuousOn (fun z : ℝ × ℝ × ℝ => tilt z.2.2 (V (z.2.1, z.1))) s :=
      contMDiff_tilt.continuous.comp_continuousOn
        (continuous_snd.snd.continuousOn.prodMk (hV.comp hpt hmaps))
    refine eventually_nhdsWithin_iff.1 (eventually_isBeside (hA.comp hpt hmaps _ hx)
      (hW.comp hpt hmaps _ hx) (hT _ hx) (fun z hz => hAW _ (hmaps hz))
      (fun z hz => hAV _ (hmaps hz)) hx ?_)
    show IsBeside (A (q.1, e)).vector (W (q.1, e)).vector (tilt q.2 (V (q.1, e))).vector
    rw [tilt_of_eq_zero _ (hend _ hq.1 e he)]
    exact h _ ⟨hq.1, heI⟩
  obtain ⟨δ, hδ, h0⟩ := Metric.eventually_nhds_iff.1 (key 0 (by simp))
  obtain ⟨δ', hδ', h1⟩ := Metric.eventually_nhds_iff.1 (key 1 (by simp))
  refine ⟨min δ δ', lt_min hδ hδ', fun η hη hle v hv t ht => ?_⟩
  by_cases hm : t ∈ Icc η (1 - η)
  · rw [endCut_eq_one hη hm, tilt_one]
    exact h _ ⟨hv, ht⟩
  have hq : ((v, endCut η t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hv, endCut_mem_Icc η t⟩
  have hd : dist t 0 < δ ∨ dist t 1 < δ' := by
    rcases lt_or_ge t η with hlt | hge
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact .inl (hlt.trans_le (hle.trans (min_le_left _ _)))
    · have : 1 - η < t := lt_of_not_ge fun hc => hm ⟨hge, hc⟩
      rw [Real.dist_eq t 1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact .inr ((by linarith : 1 - t < η).trans_le (hle.trans (min_le_right _ _)))
  rcases hd with hd | hd
  · exact h0 hd (v, endCut η t) hq ⟨hq, ht⟩
  · exact h1 hd (v, endCut η t) hq ⟨hq, ht⟩

end Links5
