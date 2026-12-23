import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
/-!
# Continuous logarithms on subsets

A function has a continuous logarithm on a set when it is the exponential of a function continuous
there. Two logarithms differ by a locally constant multiple of `2πi`, so logarithms glue along
connected intersections. They can be carried along homotopies, and for an open subset of the plane
it is enough to have them on every compact subset.
-/

noncomputable section

open Complex Set Filter Metric
open scoped Topology Real

namespace Port

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → ℂ} {S T : Set X}

/-- The function `f` has a continuous logarithm on the set `S`. -/
def HasLogOn (f : X → ℂ) (S : Set X) : Prop :=
  ∃ θ : X → ℂ, ContinuousOn θ S ∧ ∀ x ∈ S, exp (θ x) = f x

/-- A logarithm restricts to subsets. -/
lemma HasLogOn.mono (h : HasLogOn f S) (hT : T ⊆ S) : HasLogOn f T :=
  let ⟨θ, hθ, e⟩ := h; ⟨θ, hθ.mono hT, fun x hx ↦ e x (hT hx)⟩

/-- Having a logarithm depends only on the values on the set. -/
lemma HasLogOn.congr (h : HasLogOn f S) (hfg : EqOn f g S) : HasLogOn g S :=
  let ⟨θ, hθ, e⟩ := h; ⟨θ, hθ, fun x hx ↦ (e x hx).trans (hfg hx)⟩

/-- A logarithm can be composed with a continuous map. -/
lemma HasLogOn.comp {u : Y → X} {s : Set Y} (h : HasLogOn f S) (hu : ContinuousOn u s)
    (hs : MapsTo u s S) : HasLogOn (f ∘ u) s :=
  let ⟨θ, hθ, e⟩ := h; ⟨θ ∘ u, hθ.comp hu hs, fun _ hx ↦ e _ (hs hx)⟩

/-- Two logarithms of one function differ by a locally constant multiple of `2πi`. -/
lemma exists_int_sub_eq {θ η : X → ℂ} (hθ : ContinuousOn θ S) (hη : ContinuousOn η S)
    (h : ∀ x ∈ S, exp (θ x) = exp (η x)) :
    ∃ n : X → ℤ, ContinuousOn n S ∧ ∀ x ∈ S, θ x = η x + n x * (2 * π * I) := by
  have : ∀ x, ∃ n : ℤ, x ∈ S → θ x = η x + n * (2 * π * I) := fun x ↦ by
    by_cases hx : x ∈ S
    · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h x hx)
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h' ↦ absurd h' hx⟩
  choose n hn using this
  refine ⟨n, ?_, hn⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
  refine ((continuous_re.comp_continuousOn ((hθ.sub hη).div_const (2 * π * I)))).congr
    fun x hx ↦ ?_
  simp [hn x hx, mul_div_cancel_right₀ _ h2]

/-- Two logarithms on a preconnected set that agree at one point agree everywhere. -/
lemma eqOn_of_isPreconnected {θ η : X → ℂ} (hS : IsPreconnected S) (hθ : ContinuousOn θ S)
    (hη : ContinuousOn η S) (h : ∀ x ∈ S, exp (θ x) = exp (η x)) {a : X} (ha : a ∈ S)
    (hab : θ a = η a) : EqOn θ η S := by
  obtain ⟨n, hn, e⟩ := exists_int_sub_eq hθ hη h
  intro x hx
  have hna : n a = 0 := by
    have := e a ha
    rw [hab] at this
    simpa [Real.pi_ne_zero, I_ne_zero] using this
  rw [e x hx, hS.constant hn hx ha, hna]
  simp

/-- A logarithm can be normalised at a point. -/
lemma HasLogOn.exists_apply_eq (h : HasLogOn f S) {a : X} (ha : a ∈ S) {c : ℂ}
    (hc : exp c = f a) :
    ∃ θ : X → ℂ, ContinuousOn θ S ∧ (∀ x ∈ S, exp (θ x) = f x) ∧ θ a = c := by
  obtain ⟨θ, hθ, e⟩ := h
  refine ⟨fun x ↦ θ x - θ a + c, (hθ.sub continuousOn_const).add continuousOn_const,
    fun x hx ↦ ?_, by simp⟩
  rw [exp_add, exp_sub, hc, e a ha, div_mul_cancel₀, e x hx]
  exact hc ▸ exp_ne_zero c

/-- Logarithms on two sets with preconnected intersection glue. -/
private lemma HasLogOn.union_aux (hS : HasLogOn f S) (hT : HasLogOn f T)
    (hI : IsPreconnected (S ∩ T))
    (glue : ∀ θ : X → ℂ, ContinuousOn θ S → ContinuousOn θ T → ContinuousOn θ (S ∪ T)) :
    HasLogOn f (S ∪ T) := by
  classical
  obtain ⟨θ, hθ, e⟩ := hS
  obtain ⟨η, hη, e', heq⟩ : ∃ η : X → ℂ,
      ContinuousOn η T ∧ (∀ x ∈ T, exp (η x) = f x) ∧ EqOn η θ (S ∩ T) := by
    rcases (S ∩ T).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · obtain ⟨η, hη, e'⟩ := hT
      exact ⟨η, hη, e', by simp [h]⟩
    · obtain ⟨η, hη, e', hη'⟩ := hT.exists_apply_eq ha.2 (e a ha.1)
      exact ⟨η, hη, e', eqOn_of_isPreconnected hI (hη.mono inter_subset_right)
        (hθ.mono inter_subset_left) (fun x hx ↦ (e' x hx.2).trans (e x hx.1).symm) ha hη'⟩
  refine ⟨S.piecewise θ η, glue _ (hθ.congr fun x hx ↦ piecewise_eq_of_mem _ _ _ hx)
    (hη.congr fun x hx ↦ ?_), fun x hx ↦ ?_⟩
  · by_cases h : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ h, heq ⟨h, hx⟩]
    · rw [piecewise_eq_of_notMem _ _ _ h]
  · by_cases h : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ h, e x h]
    · rw [piecewise_eq_of_notMem _ _ _ h, e' x (hx.resolve_left h)]

/-- Logarithms on two closed sets with connected intersection glue. -/
lemma HasLogOn.union_of_isClosed (hS : HasLogOn f S) (hT : HasLogOn f T) (hSc : IsClosed S)
    (hTc : IsClosed T) (hI : IsPreconnected (S ∩ T)) : HasLogOn f (S ∪ T) :=
  hS.union_aux hT hI fun _ h h' ↦ h.union_of_isClosed h' hSc hTc

/-- Logarithms on two open sets with connected intersection glue. -/
lemma HasLogOn.union_of_isOpen (hS : HasLogOn f S) (hT : HasLogOn f T) (hSo : IsOpen S)
    (hTo : IsOpen T) (hI : IsPreconnected (S ∩ T)) : HasLogOn f (S ∪ T) :=
  hS.union_aux hT hI fun _ h h' ↦ h.union_of_isOpen h' hSo hTo

/-- A continuous logarithm is carried along a homotopy through functions without zeros. -/
lemma hasLogOn_of_homotopy (H : ℝ × X → ℂ) (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H (t, x) ≠ 0)
    (hstart : HasLogOn (fun x ↦ H (0, x)) S) : HasLogOn (fun x ↦ H (1, x)) S := by
  classical
  obtain ⟨θ₀, hθ₀, e₀⟩ := hstart
  let G : C(unitInterval × S, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨H (p.1, p.2), h0 _ p.1.2 _ p.2.2⟩,
      (hH.comp_continuous (f := fun p : unitInterval × S ↦ ((p.1 : ℝ), (p.2 : X))) (by fun_prop)
        fun p ↦ ⟨p.1.2, p.2.2⟩).subtype_mk _⟩
  let θ₀' : C(S, ℂ) := ⟨fun x ↦ θ₀ x, continuousOn_iff_continuous_domRestrict.1 hθ₀⟩
  have hcov := isCoveringMap_exp
  have hs : ∀ x, G (0, x) = ⟨exp (θ₀' x), exp_ne_zero _⟩ := fun x ↦
    Subtype.ext (e₀ x x.2).symm
  let L := hcov.liftHomotopy G θ₀' hs
  have hL : ∀ p, exp (L p) = H ((p.1 : ℝ), (p.2 : X)) := fun p ↦
    congrArg Subtype.val (congr_fun (hcov.liftHomotopy_lifts G θ₀' hs) p)
  refine ⟨fun x ↦ if hx : x ∈ S then L (1, ⟨x, hx⟩) else 0, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (L.continuous.comp (Continuous.prodMk_right (1 : unitInterval))).congr fun x ↦ ?_
    simp [x.2]
  · simp only [dif_pos hx, hL]
    norm_num

/-- A function without zeros on a convex set has a continuous logarithm there. -/
lemma hasLogOn_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {f : E → ℂ} {S : Set E} (hS : Convex ℝ S)
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) : HasLogOn f S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, continuousOn_empty _, by simp⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, (1 - t) • a + t • x ∈ S := fun t ht x hx ↦
    hS ha hx (by linarith [ht.2]) ht.1 (by ring)
  have := hasLogOn_of_homotopy (fun p : ℝ × E ↦ f ((1 - p.1) • a + p.1 • p.2))
    (hf.comp (by fun_prop) fun p hp ↦ hmem _ hp.1 _ hp.2)
    (fun t ht x hx ↦ h0 _ (hmem t ht x hx))
    ⟨fun _ ↦ log (f a), continuousOn_const, fun x _ ↦ by simp [exp_log (h0 a ha)]⟩
  simpa using this

/-- On an open subset of the plane, logarithms on all compact subsets give one on the whole. -/
lemma hasLogOn_of_forall_isCompact {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ K, IsCompact K → K ⊆ U → HasLogOn f K) : HasLogOn f U := by
  classical
  let pick : Set ℂ → ℂ := fun s ↦ if hs : s.Nonempty then hs.some else 0
  let base : ℂ → ℂ := fun z ↦ pick (connectedComponentIn U z)
  have hbase : ∀ z ∈ U, base z ∈ connectedComponentIn U z := fun z hz ↦ by
    have hne : (connectedComponentIn U z).Nonempty := ⟨z, mem_connectedComponentIn hz⟩
    simp only [base, pick, dif_pos hne]
    exact hne.some_mem
  have hbaseU : ∀ z ∈ U, base z ∈ U := fun z hz ↦ connectedComponentIn_subset _ _ (hbase z hz)
  have hpath : ∀ z ∈ U, ∃ K, IsCompact K ∧ IsPreconnected K ∧ K ⊆ U ∧ base z ∈ K ∧ z ∈ K :=
    fun z hz ↦ by
    obtain ⟨γ, hγ⟩ := ((hU.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hz)).joinedIn _ (hbase z hz) _
      (mem_connectedComponentIn hz)
    exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
      range_subset_iff.2 fun t ↦ connectedComponentIn_subset _ _ (hγ t), ⟨0, γ.source⟩,
      ⟨1, γ.target⟩⟩
  have hlog : ∀ a ∈ U, exp (log (f a)) = f a := fun a ha ↦ exp_log (by
    obtain ⟨θ, -, e⟩ := h {a} isCompact_singleton (by simpa using ha)
    exact e a rfl ▸ exp_ne_zero _)
  have hnorm : ∀ z ∈ U, ∀ K, IsCompact K → K ⊆ U → base z ∈ K → ∃ θ : ℂ → ℂ,
      ContinuousOn θ K ∧ (∀ x ∈ K, exp (θ x) = f x) ∧ θ (base z) = log (f (base z)) :=
    fun z hz K hK hKU hb ↦ (h K hK hKU).exists_apply_eq hb (hlog _ (hbaseU z hz))
  choose! K hK hKc hKU hKb hKz using hpath
  choose! θ hθ hθe hθb using fun z hz ↦ hnorm z hz (K z) (hK z hz) (hKU z hz) (hKb z hz)
  refine ⟨fun z ↦ θ z z, fun z hz ↦ ?_, fun z hz ↦ hθe z hz z (hKz z hz)⟩
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hBc : IsPreconnected (closedBall z r) := (convex_closedBall z r).isPreconnected
  have hKB : IsPreconnected (K z ∪ closedBall z r) :=
    (hKc z hz).union z (hKz z hz) (mem_closedBall_self hr.le) hBc
  obtain ⟨η, hη, hηe, hηb⟩ := hnorm z hz (K z ∪ closedBall z r)
    ((hK z hz).union (isCompact_closedBall z r)) (union_subset (hKU z hz) hrU)
    (Or.inl (hKb z hz))
  have key : ∀ w ∈ closedBall z r, θ w w = η w := fun w hw ↦ by
    have hwU := hrU hw
    have hb : base w = base z := congrArg pick (connectedComponentIn_eq
      (hBc.subset_connectedComponentIn (mem_closedBall_self hr.le) hrU hw)).symm
    have hbw : base z ∈ K w := hb ▸ hKb w hwU
    obtain ⟨ξ, hξ, hξe, hξb⟩ := hnorm z hz (K z ∪ closedBall z r ∪ K w)
      (((hK z hz).union (isCompact_closedBall z r)).union (hK w hwU))
      (union_subset (union_subset (hKU z hz) hrU) (hKU w hwU))
      (Or.inl (Or.inl (hKb z hz)))
    have e1 : EqOn η ξ (K z ∪ closedBall z r) :=
      eqOn_of_isPreconnected hKB hη (hξ.mono subset_union_left)
        (fun x hx ↦ (hηe x hx).trans (hξe x (Or.inl hx)).symm) (Or.inl (hKb z hz))
        (hηb.trans hξb.symm)
    have e2 : EqOn (θ w) ξ (K w) :=
      eqOn_of_isPreconnected (hKc w hwU) (hθ w hwU) (hξ.mono subset_union_right)
        (fun x hx ↦ (hθe w hwU x hx).trans (hξe x (Or.inr hx)).symm) hbw
        ((hb ▸ hθb w hwU).trans hξb.symm)
    rw [e2 (hKz w hwU), e1 (Or.inr hw)]
  refine ContinuousAt.continuousWithinAt ?_
  refine ((hη.mono subset_union_right).congr key).continuousAt (closedBall_mem_nhds z hr)

end Port

end
