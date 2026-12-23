/-
The classes of critical data and the classes of framed functions.
-/
import Canon.Lemmas.Links5.Proofs.HeightFraming.FrameCharts

/-!
# Classes of critical points

A class of framed functions is given by the indices which its nondegenerate critical points may
have, and by those which its birth-death points may have.  The corresponding class of critical data
allows at a marked point of a tangle exactly the heights which are of the class there.

## Main definitions

* `Links5.HeightFraming.IsOfType A B f x`: the condition on a function at a point.
* `Links5.HeightFraming.dataClass A B`: the class of critical data.

## Main results

* `Links5.HeightFraming.hasFrameData_iff`: the two conditions at a marked point.
-/

open Set Filter Topology Module Function CobordismGeneral Manifold
open Canon.Bordism (prependTimesEquiv)
open TangleGeneral.Continuous (toEuclid)
open TangleGeneral.Higher
open scoped Manifold ContDiff

noncomputable section

namespace Links5.HeightFraming

/-- If `x` is a critical point of `f`, it is nondegenerate of an index in `A` or a birth-death point
of an index in `B`. -/
def IsOfType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A B : Set ℕ) (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯) (x : E) : Prop :=
  ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) f x →
    (IsNondegenerateCriticalPoint 𝓘(ℝ, E) f x ∧ morseIndex 𝓘(ℝ, E) f x ∈ A) ∨
      ∃ j ∈ B, IsBirthDeathPoint 𝓘(ℝ, E) f x j

variable {k n : ℕ} {A B : Set ℕ}

/-- The critical data of Morse points with index in `A` and of births with index in `B`. -/
def dataClass (A B : Set ℕ) (J : CriticalData (n + 1)) : Prop :=
  (∃ i ∈ A, J.IsMorse i) ∨ ∃ i ∈ B, J.IsBirth i

/-- A positive factor of the height keeps the class. -/
theorem isScaleInvariant_dataClass (A B : Set ℕ) : IsScaleInvariant (dataClass (n := n) A B) := by
  intro J J' c hc hH hC hL hJ
  have hS : ∀ {m P}, J.IsSplitting m P → J'.IsSplitting m P := fun {m P} h =>
    ⟨h.idempotent, h.symm, h.finrank_range, fun u w => by simp [hH, h.orth u w],
      fun u hu => by rw [hH]; exact mul_neg_of_pos_of_neg hc (h.neg u hu)⟩
  refine hJ.imp (fun ⟨m, hm, h, P, hP, hpos, hind⟩ =>
    ⟨m, hm, h, P, hS hP, fun u h1 h2 => by rw [hH]; exact mul_pos hc (hpos u h1 h2),
      by rw [hL]; exact hind⟩) ?_
  rintro ⟨m, hm, h, P, v, z, hP, hPv, hv, hker, hpos, hind, hz, hzl, hz1, hsign⟩
  refine ⟨m, hm, h, P, v, z, hS hP, hPv, hv, fun w => by simp [hH, hker w],
    fun u h1 h2 h3 => by rw [hH]; exact mul_pos hc (hpos u h1 h2 h3), by rw [hL]; exact hind, hz,
    fun i => by rw [hL]; exact hzl i, by rw [hL]; exact hz1, ?_⟩
  rw [hC, mul_left_comm]
  exact mul_pos hc hsign

/-- The steps of the filtration are classes. -/
theorem isInFiltration_iff (j : ℕ) (J : CriticalData (n + 1)) :
    J.IsInFiltration j ↔ dataClass {i | i < j} {i | i + 1 < j} J := by
  constructor
  · rintro ⟨i, rfl, h⟩
    exact h.imp (fun ⟨m, hm, h⟩ => ⟨m, Nat.lt_succ_of_le hm, h⟩)
      fun ⟨m, hm, h⟩ => ⟨m, Nat.succ_lt_succ hm, h⟩
  · rcases j with - | j
    · rintro (⟨m, hm, -⟩ | ⟨m, hm, -⟩)
      · exact (Nat.not_lt_zero _ hm).elim
      · exact (Nat.not_lt_zero _ hm).elim
    · exact fun h => ⟨j, rfl, h.imp (fun ⟨m, hm, h⟩ => ⟨m, Nat.le_of_lt_succ hm, h⟩)
        fun ⟨m, hm, h⟩ => ⟨m, Nat.lt_of_succ_lt_succ hm, h⟩⟩

variable {S : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))} {t : S → ℝ} {b : S}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
  {v : ℕ → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}
  {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}
  {G : FramedFunction (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))} {w : Mark k n}

/-- In the coordinates of a framed function which is the height, the height is the function. -/
theorem height_eventuallyEq (ht : ∀ b, t b = b.1 (Sum.inr (Fin.last (k + n))))
    (h : Published5.IsFramedCoordinateSystem t b v φ G) :
    (fun x => φ x (Sum.inr (Fin.last (k + n)))) =ᶠ[𝓝 0] G.toFun := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have h5 : Tendsto φ (𝓝 0) (𝓝 b) := h2 ▸ h1.contMDiff.continuous.continuousAt
  filter_upwards [h5.eventually h3] with x hx
  exact (ht ⟨φ x, hx.2 (mem_range_self x)⟩).symm.trans (h4 x _)

/-- A frame chart is critical exactly if the height is, and then it reads the height. -/
theorem isReadIn_of_isFrameChart (hU : ∀ e ∈ U, toEuclid _ e ∈ S) (he : toEuclid _ e = b)
    (ht : ∀ b, t b = b.1 (Sum.inr (Fin.last (k + n))))
    (h : Published5.IsFramedCoordinateSystem t b v φ G)
    {g : InnerProduct (k + (n + 1))} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hf : IsOrthoFrame g f) {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) f c)
    (a : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 = 0 ↔ fderiv ℝ G.toFun 0 = 0) ∧
      (fderiv ℝ G.toFun 0 = 0 → ∃ L, IsReadIn (criticalData c a) G.toFun 0 L ∧
        ∀ w, fderiv ℝ φ 0 (L w) = toVector _ (∑ i, w i • coordVector (f i))) := by
  obtain ⟨ψ, L, hψ, hψ0, hL, hev, hLd⟩ :=
    exists_coordinates hU h.1 (h.2.1.trans he.symm) (h.2.1 ▸ h.2.2.1) hf hc
  have hG : ContDiff ℝ ∞ G.toFun := G.toFun.contMDiff.contDiff
  have hev' : (fun ξ => (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] G.toFun ∘ ψ :=
    hev.trans ((hψ0 ▸ hψ.continuousAt : Tendsto ψ (𝓝 0) (𝓝 0)).eventually
      (height_eventuallyEq ht h))
  refine ⟨?_, fun h0 => ⟨L, isReadIn_criticalData hc.contDiffAt_snd a hG hψ hψ0 hL hev' h0, hLd⟩⟩
  rw [hev'.fderiv_eq, fderiv_comp 0 (hG.differentiable (by simp) _) hL.differentiableAt, hL.fderiv,
    hψ0]
  refine ⟨fun h0 => ContinuousLinearMap.ext fun x => ?_, fun h0 => by
    rw [h0, ContinuousLinearMap.zero_comp]⟩
  have h5 := DFunLike.congr_fun h0 (L.symm x)
  simpa using h5

/-- **The two conditions at a marked point** of the top step: the data in the frames of the mark are
of the class exactly if the height is, in local coordinates. -/
theorem hasFrameData_iff (hU : ∀ e ∈ U, toEuclid _ e ∈ S) (he : toEuclid _ e = b)
    (ht : ∀ b, t b = b.1 (Sum.inr (Fin.last (k + n))))
    (h : Published5.IsFramedCoordinateSystem t b v φ G)
    (hex : ∃ f c, IsOrthoFrame w.2.1 f ∧
      IsFrameChart (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) f c)
    (htop : HasFrameData (dataClass univ univ) U e w) :
    HasFrameData (dataClass A B) U e w ↔ IsOfType A B G.toFun 0 := by
  have hG : ContDiff ℝ ∞ G.toFun := G.toFun.contMDiff.contDiff
  have hreg : ¬ IsRegularPoint (𝓡 (n + 1)) 𝓘(ℝ) G.toFun 0 ↔ fderiv ℝ G.toFun 0 = 0 := by
    rw [isRegularPoint_iff_fderiv_ne_zero (hG.differentiable (by simp) 0), not_not]
  constructor
  · intro hd h0
    rw [hreg] at h0
    obtain ⟨f, c, hf, hc⟩ := hex
    obtain ⟨hcrit, hread⟩ := isReadIn_of_isFrameChart hU he ht h hf hc (readLabels w f)
    obtain ⟨L, hL, -⟩ := hread h0
    rcases hd f hf c hc (hcrit.2 h0) with ⟨i, hi, hM⟩ | ⟨i, hi, hB⟩
    · obtain ⟨h1, h2⟩ := hL.of_isMorse hM
      exact Or.inl ⟨(isNondegenerateCriticalPoint_iff_fderiv_ne _ _).2 ⟨h0, h2⟩, h1 ▸ hi⟩
    · exact Or.inr ⟨i, hi, hL.of_isBirth hG hB⟩
  · intro hT f hf c hc hc0
    obtain ⟨hcrit, hread⟩ := isReadIn_of_isFrameChart hU he ht h hf hc (readLabels w f)
    have h0 := hcrit.1 hc0
    obtain ⟨L, hL, -⟩ := hread h0
    rcases htop f hf c hc hc0 with ⟨i, -, hM⟩ | ⟨i, -, hB⟩
    · obtain ⟨h1, h2⟩ := hL.of_isMorse hM
      rcases hT (hreg.2 h0) with ⟨-, hA⟩ | ⟨j, -, hj⟩
      · exact Or.inl ⟨i, h1 ▸ hA, hM⟩
      · exact (not_isNondegenerateCriticalPoint_of_isBirthDeathPoint hj
          ((isNondegenerateCriticalPoint_iff_fderiv_ne _ _).2 ⟨h0, h2⟩)).elim
    · have h1 := hL.of_isBirth hG hB
      rcases hT (hreg.2 h0) with ⟨hn, -⟩ | ⟨j, hjB, hj⟩
      · exact (not_isNondegenerateCriticalPoint_of_isBirthDeathPoint h1 hn).elim
      · have h2 : i = j := (exists_ker_of_isBirthDeathPoint h1).1.symm.trans
          (exists_ker_of_isBirthDeathPoint hj).1
        exact Or.inr ⟨i, h2 ▸ hjB, hB⟩

end Links5.HeightFraming
