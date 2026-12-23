import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Lemmas.SharedLemmasB.GenericTangle
import Canon.Lemmas.SharedLemmasB.TangleForms
import Canon.Lemmas.DefectTQFT.FRS.Sketch.HeightGraph
import Canon.Lemmas.Knot.DiagramPieces
import Canon.Lemmas.Links3.Proofs.Tangle.CodeUnique
import Canon.Lemmas.Links3.Proofs.Tangle.GeneralPosition
import Canon.Lemmas.Tangle.PresentsEnds
import Canon.Lemmas.Tangle.SmallCodes
import Canon.Lemmas.TangleSkeleton.Connected
import Canon.Other.Proofs.Knot.Families.RationalTangle

/-!
# The code of a single crossing

The elementary diagram `X⁺_{1,2}` or `X⁻_{1,2}` has two strands without horizontal tangents which
cross once.  Its code is `Canon.UnorientedVirtualTangleDiagram.singleCrossing`, and the diagrams
with this code that can be drawn without horizontal tangents are the elementary ones
(`isXPiece_iff_isIso_singleCrossing`).
-/

open Set Filter
open scoped ContDiff Topology

namespace Published3.Links.SingleCrossing

variable {X : TangleSkeleton}

/-- The derivative of a coordinate of a curve in space. -/
private theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (i : Fin 3) (s : ℝ) : HasDerivAt (fun t => γ t i) (deriv γ s i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
    (hγ.differentiable (by simp) s).hasDerivAt

/-- An arc without horizontal tangents runs upwards or downwards throughout. -/
private theorem exists_direction (T : Tangle X) (j : Fin X.arcs)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arc j) s 2 ≠ 0) :
    ∃ up : Bool, T.arc j (if up then 0 else 1) 2 = 0 ∧
      T.arc j (if up then 1 else 0) 2 = T.height ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (T.arc j) s 2 ↔ up = true) ∧
      InjOn (fun s => T.arc j s 2) (Icc 0 1) := by
  have hc : ContinuousOn (fun s => T.arc j s 2) (Icc (0 : ℝ) 1) :=
    (contDiff_euclidean.1 (T.arc_contDiff j) 2).continuous.continuousOn
  have hd : ContinuousOn (fun s => deriv (T.arc j) s 2) (Icc (0 : ℝ) 1) := by
    have h : Continuous (deriv (T.arc j)) := (T.arc_contDiff j).continuous_deriv (by simp)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h).continuousOn
  have hder : ∀ s, deriv (fun s => T.arc j s 2) s = deriv (T.arc j) s 2 := fun s =>
    (hasDerivAt_coord (T.arc_contDiff j) 2 s).deriv
  have he0 := T.arc_end_two j false
  have he1 := T.arc_end_two j true
  simp only [Bool.false_eq_true, if_false, if_true] at he0 he1
  have hh := T.height_pos
  have hi0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hi1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases isPreconnected_Icc.mapsTo_Ioi_or_Iio hd hv with h | h
  · have hm : StrictMonoOn (fun s => T.arc j s 2) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc fun s hs => by
        rw [hder]; exact h (interior_subset hs)
    have hlt : T.arc j 0 2 < T.arc j 1 2 := hm hi0 hi1 zero_lt_one
    refine ⟨true, ?_, ?_, fun s hs => iff_of_true (h hs) rfl, hm.injOn⟩ <;>
      simp only [if_true] <;> rcases he0 with e | e <;> rcases he1 with e' | e' <;> linarith
  · have hm : StrictAntiOn (fun s => T.arc j s 2) (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1) hc fun s hs => by
        rw [hder]; exact h (interior_subset hs)
    have hlt : T.arc j 1 2 < T.arc j 0 2 := hm hi0 hi1 zero_lt_one
    refine ⟨false, ?_, ?_, fun s hs => iff_of_false (not_lt.2 (le_of_lt (h hs))) (by simp),
      hm.injOn⟩ <;>
      simp only [Bool.false_eq_true, if_false] <;> rcases he0 with e | e <;>
      rcases he1 with e' | e' <;> linarith

/-- An arc without horizontal tangents is the graph of a function of the height. -/
private theorem exists_place (T : Tangle X) (j : Fin X.arcs)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arc j) s 2 ≠ 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ∀ s ∈ Icc (0 : ℝ) 1, u (T.arc j s 2) = T.arc j s 0 ∧
      deriv u (T.arc j s 2) = deriv (T.arc j) s 0 / deriv (T.arc j) s 2 := by
  have hd : ∀ i s, deriv (fun s => T.arc j s i) s = deriv (T.arc j) s i := fun i s =>
    (hasDerivAt_coord (T.arc_contDiff j) i s).deriv
  have hsm := contDiff_euclidean.1 (T.arc_contDiff j)
  obtain ⟨up, -, -, hup, -⟩ := exists_direction T j hv
  cases up
  · obtain ⟨u, hu, huf, -, -⟩ := DefectTQFT.FRS.exists_overHeight (hsm 0) (hsm 2).neg
      fun s hs => by
        rw [show deriv (fun s => -T.arc j s 2) s = -deriv (T.arc j) s 2 by
          rw [← hd]; exact deriv.fun_neg]
        have := (hup s hs).not.2 (by simp)
        exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 this) (hv s hs))
    refine ⟨fun z => u (-z), hu.comp contDiff_neg, fun s hs => ⟨(huf s hs).1, ?_⟩⟩
    have h := (huf s hs).2
    rw [show deriv (fun s => -T.arc j s 2) s = -deriv (T.arc j) s 2 by
      rw [← hd]; exact deriv.fun_neg, hd] at h
    rw [deriv_comp_neg, h, div_neg, neg_neg]
  · obtain ⟨u, hu, huf, -, -⟩ := DefectTQFT.FRS.exists_overHeight (hsm 0) (hsm 2)
      fun s hs => by rw [hd]; exact (hup s hs).2 rfl
    exact ⟨u, hu, fun s hs => ⟨(huf s hs).1, (huf s hs).2.trans (by rw [hd, hd])⟩⟩

/-- An arc without horizontal tangents meets every height of the box. -/
private theorem exists_height_eq (T : Tangle X) (j : Fin X.arcs)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arc j) s 2 ≠ 0) {z : ℝ} (hz : z ∈ Icc 0 T.height) :
    ∃ s ∈ Icc (0 : ℝ) 1, T.arc j s 2 = z := by
  obtain ⟨up, h0, h1, -⟩ := exists_direction T j hv
  have hc : ContinuousOn (fun s => T.arc j s 2) (Icc (0 : ℝ) 1) :=
    (contDiff_euclidean.1 (T.arc_contDiff j) 2).continuous.continuousOn
  cases up
  · simp only [Bool.false_eq_true, if_false] at h0 h1
    exact intermediate_value_Icc' zero_le_one hc ⟨h0.le.trans hz.1, hz.2.trans h1.ge⟩
  · simp only [if_true] at h0 h1
    exact intermediate_value_Icc zero_le_one hc ⟨h0.le.trans hz.1, hz.2.trans h1.ge⟩

/-- **The order of the ends.** Of two strands without horizontal tangents that cross once, the one
with the greater slope at the crossing is on the left at the bottom and on the right at the top. -/
private theorem order_ends (T : Tangle X) {r f : Fin X.arcs}
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arc r) s 2 ≠ 0)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arc f) s 2 ≠ 0) {sr sf : ℝ} (hsr : sr ∈ Icc (0 : ℝ) 1)
    (hsf : sf ∈ Icc (0 : ℝ) 1) (hx : T.arc r sr 0 = T.arc f sf 0)
    (hz : T.arc r sr 2 = T.arc f sf 2) (hmem : T.arc r sr 2 ∈ Ioo 0 T.height)
    (huniq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, T.arc r s 0 = T.arc f t 0 →
      T.arc r s 2 = T.arc f t 2 → s = sr)
    (hslope : deriv (T.arc f) sf 0 / deriv (T.arc f) sf 2 <
      deriv (T.arc r) sr 0 / deriv (T.arc r) sr 2) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.arc r s 2 = 0 → T.arc f t 2 = 0 → T.arc r s 0 < T.arc f t 0) ∧
      (T.arc r s 2 = T.height → T.arc f t 2 = T.height → T.arc f t 0 < T.arc r s 0) := by
  obtain ⟨u, hu, hur⟩ := exists_place T r hr
  obtain ⟨v, hv, hvf⟩ := exists_place T f hf
  set z₀ := T.arc r sr 2 with hz₀
  set g : ℝ → ℝ := fun z => u z - v z with hg
  have hgc : Continuous g := hu.continuous.sub hv.continuous
  have hg0 : g z₀ = 0 := by
    simp only [hg]
    rw [(hur sr hsr).1, hz, (hvf sf hsf).1, hx, sub_self]
  have hgd : 0 < deriv g z₀ := by
    have h : deriv g z₀ = deriv u z₀ - deriv v z₀ :=
      deriv_fun_sub (hu.differentiable (by simp) _) (hv.differentiable (by simp) _)
    rw [h, (hur sr hsr).2, hz, (hvf sf hsf).2]
    exact sub_pos.2 hslope
  have hzero : ∀ z ∈ Icc 0 T.height, g z = 0 → z = z₀ := fun z hz' h => by
    obtain ⟨s, hs, rfl⟩ := exists_height_eq T r hr hz'
    obtain ⟨t, ht, hst⟩ := exists_height_eq T f hf hz'
    have h' : T.arc r s 0 = T.arc f t 0 := by
      have h1 := (hur s hs).1
      have h2 := (hvf t ht).1
      rw [hst] at h2
      simp only [hg] at h
      linarith
    rw [huniq s hs t ht h' hst.symm]
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hgd hg0
  have hlow : g 0 < 0 := by
    rcases (isPreconnected_Ico : IsPreconnected (Ico 0 z₀)).mapsTo_Ioi_or_Iio (b := 0)
      hgc.continuousOn fun z hz' h =>
        hz'.2.ne (hzero z ⟨hz'.1, (hz'.2.trans hmem.2).le⟩ h) with h | h
    · obtain ⟨x, hx1, hx2⟩ := ((hsign.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT hmem.1)).exists
      have h1 := h ⟨hx2.1.le, hx2.2⟩
      rw [sign_pos h1, sign_neg (sub_neg.2 hx2.2)] at hx1
      exact absurd hx1 (by decide)
    · exact h ⟨le_rfl, hmem.1⟩
  have hhigh : 0 < g T.height := by
    rcases (isPreconnected_Ioc : IsPreconnected (Ioc z₀ T.height)).mapsTo_Ioi_or_Iio (b := 0)
      hgc.continuousOn fun z hz' h =>
        hz'.1.ne' (hzero z ⟨(hmem.1.trans hz'.1).le, hz'.2⟩ h) with h | h
    · exact h ⟨hmem.2, le_rfl⟩
    · obtain ⟨x, hx1, hx2⟩ := ((hsign.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT hmem.2)).exists
      have h1 := h ⟨hx2.1, hx2.2.le⟩
      rw [sign_neg h1, sign_pos (sub_pos.2 hx2.1)] at hx1
      exact absurd hx1 (by decide)
  have hu' := (hur s hs).1
  have hv' := (hvf t ht).1
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h1] at hu'
    rw [h2] at hv'
    simp only [hg] at hlow
    linarith
  · rw [h1] at hu'
    rw [h2] at hv'
    simp only [hg] at hhigh
    linarith

/-! ### The darts of the code of a crossing -/

/-- The darts of a diagram with one crossing and four end points. -/
private abbrev CrossDart : Type := (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)

/-- Whether a dart lies on the strand from the lower left to the upper right. -/
private def onRising : CrossDart → Bool
  | .inl (_, 0) => false
  | .inl (_, 1) => true
  | .inl (_, 2) => false
  | .inl (_, 3) => true
  | .inr (.inl i) => decide (i = 0)
  | .inr (.inr i) => decide (i = 1)

/-- Whether a dart points upwards. -/
private def pointsUp : CrossDart → Bool
  | .inl (_, 0) => false
  | .inl (_, 1) => true
  | .inl (_, 2) => true
  | .inl (_, 3) => false
  | .inr (.inl _) => true
  | .inr (.inr _) => false

/-- The orientation of the code of a crossing in which the two strands run upwards or downwards as
`u` says. -/
private def orient (pos : Bool) (u : Bool → Bool) :
    (TangleB.PD.Example.crossing pos).Orientation where
  out d := pointsUp d == u (onRising d)
  out_edge d := by
    have h : ∀ d : CrossDart, onRising (TangleB.ExampleData.crossingEdge d) = onRising d ∧
        pointsUp (TangleB.ExampleData.crossingEdge d) = !pointsUp d := by decide
    show (pointsUp (TangleB.ExampleData.crossingEdge d) ==
      u (onRising (TangleB.ExampleData.crossingEdge d))) = _
    rw [(h d).1, (h d).2]
    cases pointsUp d <;> cases u (onRising d) <;> rfl
  out_opp x := by
    have h : ∀ x : Fin 1 × ZMod 4, onRising (.inl (x.1, x.2 + 2)) = onRising (.inl x) ∧
        pointsUp (.inl (x.1, x.2 + 2)) = !pointsUp (.inl x) := by decide
    show (pointsUp (.inl (x.1, x.2 + 2)) == u (onRising (.inl (x.1, x.2 + 2)))) = _
    rw [(h x).1, (h x).2]
    cases pointsUp (.inl x) <;> cases u (onRising (.inl x)) <;> rfl
  loopDir i := i.elim0

/-- **The code of a crossing.** A tangle in generic position that consists of two strands without
horizontal tangents with one crossing has the code of a crossing; the strand `A true`, which runs
from the lower left to the upper right, is in front in the code exactly when it is in the tangle. -/
private theorem presents_of_strands {T : Tangle X} (hgen : T.toTangleB.HasGenericProjection)
    (h0 : X.circles = 0) {A : Bool → Fin X.arcs} (hA : Function.Bijective A) {s : Bool → ℝ}
    (hs : ∀ b, s b ∈ Ioo (0 : ℝ) 1) {u : Bool → Bool} {c : ℝ × ℝ}
    (hlow : ∀ b, T.arc (A b) (if u b then 0 else 1) 2 = 0)
    (hupp : ∀ b, T.arc (A b) (if u b then 1 else 0) 2 = T.height)
    (hpt : ∀ b, (T.arc (A b) (s b) 0, T.arc (A b) (s b) 2) = c)
    (hinj : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, T.arc (A b) t 2 = c.2 → t = s b)
    (hcr : T.toTangleB.crossings = {c})
    (hdet : u true ≠ u false ↔
      0 < deriv (T.arc (A false)) (s false) 0 * deriv (T.arc (A true)) (s true) 2 -
        deriv (T.arc (A false)) (s false) 2 * deriv (T.arc (A true)) (s true) 0)
    (hbot : T.arc (A true) (if u true then 0 else 1) 0 <
      T.arc (A false) (if u false then 0 else 1) 0)
    (htop : T.arc (A false) (if u false then 1 else 0) 0 <
      T.arc (A true) (if u true then 1 else 0) 0) :
    (TangleB.PD.Example.crossing
      (decide (T.arc (A true) (s true) 1 < T.arc (A false) (s false) 1))).Presents
      (orient _ u) T.toTangleB := by
  have hopp : ∀ x : Fin 1 × ZMod 4, onRising (.inl (x.1, x.2 + 2)) = onRising (.inl x) := by
    decide
  have hedge : ∀ d : CrossDart, onRising (TangleB.ExampleData.crossingEdge d) = onRising d := by
    decide
  have hne : A false ≠ A true := fun h => absurd (hA.1 h) (by decide)
  have hder : ∀ b, deriv (T.toTangleB.curve (.inl (A b))) (s b) =
      TangleB.tripleOfEuclid (deriv (T.arc (A b)) (s b)) := fun b =>
    TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff _) _
  have hmiss : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, t ≠ s b →
      TangleB.proj (T.toTangleB.curve (.inl (A b)) t) ∉ T.toTangleB.crossings := by
    intro b t ht hne h
    rw [hcr] at h
    exact hne (hinj b t ht (congrArg Prod.snd h))
  have hlow' : ∀ b, (if (!u b) = true then (1 : ℝ) else 0) = if u b then 0 else 1 :=
    fun b => by cases u b <;> simp
  refine ⟨hgen, fun d => .inl (A (onRising d)), Sum.elim (fun x => s (onRising (.inl x)))
    (Sum.elim (fun i => if u (decide (i = 0)) then 0 else 1)
      fun i => if u (decide (i = 1)) then 1 else 0), ?_⟩
  refine ⟨fun x => ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, fun i => ?_, ?_, ?_,
    fun i => ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨congrArg (fun b => Sum.inl (A b)) (hopp x), congrArg s (hopp x)⟩
  · rintro (x | i | i)
    · exact Ioo_subset_Icc_self (hs _)
    · simp only [Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · simp only [Sum.elim_inr]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    refine ⟨fun h => ?_, (hpt false).trans (hpt true).symm⟩
    have h' := T.toTangleB.arc_injective (A false) (A true) _ (Ioo_subset_Icc_self (hs _)) _
      (Ioo_subset_Icc_self (hs _)) h
    exact hne h'.1
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    refine decide_eq_true_iff.trans ⟨fun h => ⟨(hpt true).trans (hpt false).symm, h⟩, fun h => h.2⟩
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    refine Iff.trans ?_ (hdet.trans ?_)
    · show ((false == u false) = (true == u true)) ↔ _
      cases u false <;> cases u true <;> decide
    · show _ ↔ 0 < TangleB.det2
        (TangleB.proj (deriv (T.toTangleB.curve (.inl (A false))) (s false)))
        (TangleB.proj (deriv (T.toTangleB.curve (.inl (A true))) (s true)))
      rw [hder, hder]
      rfl
  · rw [hcr]
    refine ⟨fun _ _ => hpt false, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun x hx => ⟨0, mem_univ _, (hpt false).trans hx.symm⟩⟩
  · refine ⟨(A (decide (i = 0)), !u (decide (i = 0))), rfl, (hlow' _).symm, ?_, ?_⟩
    · show (true == u (decide (i = 0))) = !!u (decide (i = 0))
      cases u (decide (i = 0)) <;> rfl
    · show T.arc (A (decide (i = 0))) (if (!u (decide (i = 0))) = true then 1 else 0) 2 = 0
      rw [hlow', hlow]
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hbot
  · rintro ⟨j, b⟩ he
    obtain ⟨k, rfl⟩ := hA.2 j
    have hb : b = !u k := by
      by_contra h
      have h1 := hupp k
      have h2 : T.arc (A k) (if b then 1 else 0) 2 = 0 := he
      rw [show b = u k by revert h; cases b <;> cases u k <;> decide] at h2
      exact T.height_pos.ne' (h1.symm.trans h2)
    subst hb
    refine ⟨if k then 0 else 1, ?_⟩
    cases k <;> exact congrArg (T.toTangleB.arc _) (hlow' _).symm
  · refine ⟨(A (decide (i = 1)), u (decide (i = 1))), rfl, rfl, ?_, hupp _⟩
    show (false == u (decide (i = 1))) = !u (decide (i = 1))
    cases u (decide (i = 1)) <;> rfl
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact htop
  · rintro ⟨j, b⟩ he
    obtain ⟨k, rfl⟩ := hA.2 j
    have hb : b = u k := by
      by_contra h
      have h1 := hlow k
      have h2 : T.arc (A k) (if b then 1 else 0) 2 = T.height := he
      rw [show b = !u k by revert h; cases b <;> cases u k <;> decide, hlow'] at h2
      exact T.height_pos.ne (h1.symm.trans h2)
    subst hb
    refine ⟨if k then 1 else 0, ?_⟩
    cases k <;> rfl
  · have hout : ∀ b, ∃ δ > 0, (1 : ℝ) = s b + δ ∧ ∀ θ ∈ Ioo 0 δ,
        TangleB.proj (T.toTangleB.curve (.inl (A b)) (s b + θ)) ∉ T.toTangleB.crossings :=
      fun b => ⟨1 - s b, sub_pos.2 (hs b).2, by ring, fun θ hθ => hmiss b _
        ⟨by linarith [(hs b).1, hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])⟩
    have hin : ∀ b, ∃ δ > 0, s b = 0 + δ ∧ ∀ θ ∈ Ioo 0 δ,
        TangleB.proj (T.toTangleB.curve (.inl (A b)) (0 + θ)) ∉ T.toTangleB.crossings :=
      fun b => ⟨s b, (hs b).1, by ring, fun θ hθ => hmiss b _
        ⟨by linarith [hθ.1], by linarith [(hs b).2, hθ.2]⟩ (by linarith [hθ.2])⟩
    have hf : ∀ b b' : Bool, (b == b') = true → b' = b := by decide
    rintro (⟨x, i⟩ | i | i) hd
    · obtain ⟨δ, hδ, h1, h2⟩ := hout (onRising (.inl (x, i)))
      refine ⟨δ, hδ, congrArg (fun b => Sum.inl (A b)) (hedge _), Eq.trans ?_ h1, h2⟩
      have hu := hf _ _ hd
      fin_cases i
      · exact if_neg (hu.trans_ne Bool.false_ne_true)
      · exact if_pos hu
      · exact if_pos hu
      · exact if_neg (hu.trans_ne Bool.false_ne_true)
    · obtain ⟨δ, hδ, h1, h2⟩ := hin (decide (i = 0))
      have hu : u (decide (i = 0)) = true := hf _ _ hd
      have hp : (if u (decide (i = 0)) = true then (0 : ℝ) else 1) = 0 := if_pos hu
      refine ⟨δ, hδ, congrArg (fun b => Sum.inl (A b)) (hedge _), ?_, ?_⟩
      · refine Eq.trans ?_ (h1.trans (congrArg (· + δ) hp.symm))
        fin_cases i <;> rfl
      · show ∀ θ ∈ Ioo 0 δ, TangleB.proj (T.toTangleB.curve (.inl (A (decide (i = 0))))
          ((if u (decide (i = 0)) = true then (0 : ℝ) else 1) + θ)) ∉ _
        rwa [hp]
    · obtain ⟨δ, hδ, h1, h2⟩ := hin (decide (i = 1))
      have hu : u (decide (i = 1)) = false := hf _ _ hd
      have hp : (if u (decide (i = 1)) = true then (1 : ℝ) else 0) = 0 := if_neg (by simp [hu])
      refine ⟨δ, hδ, congrArg (fun b => Sum.inl (A b)) (hedge _), ?_, ?_⟩
      · refine Eq.trans ?_ (h1.trans (congrArg (· + δ) hp.symm))
        fin_cases i <;> rfl
      · show ∀ θ ∈ Ioo 0 δ, TangleB.proj (T.toTangleB.curve (.inl (A (decide (i = 1))))
          ((if u (decide (i = 1)) = true then (1 : ℝ) else 0) + θ)) ∉ _
        rwa [hp]
  · exact (@Nat.card_of_isEmpty _ ⟨fun j => (Fin.cast h0 j.1).elim0⟩).symm

/-! ### A diagram with one crossing and no critical point -/

/-- A tangle without horizontal tangents has no closed components. -/
private theorem circles_eq_zero (T : Tangle X) (hv : ∀ p, T.velocity p 2 ≠ 0) :
    X.circles = 0 := by
  by_contra h
  have i : Fin X.circles := ⟨0, Nat.pos_of_ne_zero h⟩
  have hc := T.circ_contDiff i
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_zero (f := fun t => T.circ i (Circle.exp t) 2)
    Real.two_pi_pos (contDiff_euclidean.1 hc 2).continuous.continuousOn (by simp)
  refine hv (.inl (i, Circle.exp t)) ?_
  rw [SharedLemmasB.GenericTangle.velocity_exp, ← (hasDerivAt_coord hc 2 t).deriv]
  exact ht

/-- Two strands of a tangle cross over an inner point of both. -/
private theorem mem_Ioo_of_crossing (T : Tangle X) {i j : Fin X.arcs} (hij : i ≠ j)
    {s t : unitInterval} (h : T.projection (.inr (i, s)) = T.projection (.inr (j, t))) :
    (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hend : ∀ (j : Fin X.arcs) (t : unitInterval), (t : ℝ) ∉ Ioo (0 : ℝ) 1 →
      T.arc j t 1 = 0 ∧ T.arc j t 2 ∉ Ioo 0 T.height := fun j t ht => by
    obtain ⟨b, hb⟩ : ∃ b : Bool, (t : ℝ) = if b then 1 else 0 := by
      by_cases h0 : (t : ℝ) = 0
      · exact ⟨false, h0⟩
      · exact ⟨true, le_antisymm t.2.2 (not_lt.1 fun h1 =>
          ht ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), h1⟩)⟩
    rw [hb, T.arc_end]
    rcases X.ends (j, b) with k | k <;> simp
  by_contra hs
  obtain ⟨h1, h2⟩ := hend i s hs
  obtain ⟨hx, hz⟩ := Prod.mk.inj h
  have ht : (t : ℝ) ∉ Ioo (0 : ℝ) 1 := fun ht => h2 (by
    have := (T.arc_mem j t ht).2.2
    rwa [show T.arc i s 2 = T.arc j t 2 from hz])
  have h3 := (hend j t ht).1
  have e : T.toFun (.inr (i, s)) = T.toFun (.inr (j, t)) := by
    ext k
    fin_cases k
    exacts [hx, h1.trans h3.symm, hz]
  exact hij (congrArg Prod.fst (Sum.inr.inj (T.injective e)))

/-- Two strands without horizontal tangents that cross once have the code of a crossing: the strand
with the greater slope runs from the lower left to the upper right. -/
private theorem exists_presents_of_slope {T : Tangle X} (hT : T.IsInGeneralPosition)
    (hv : ∀ p, T.velocity p 2 ≠ 0) (h2 : X.arcs = 2) {r f : Fin X.arcs} {sr sf : unitInterval}
    (hrf : r ≠ f) (hp : T.projection (.inr (r, sr)) = T.projection (.inr (f, sf)))
    (huniq : ∀ a b, a ≠ b → T.projection a = T.projection b →
      a = .inr (r, sr) ∨ a = .inr (f, sf))
    (hslope : deriv (T.arc f) sf 0 / deriv (T.arc f) sf 2 <
      deriv (T.arc r) sr 0 / deriv (T.arc r) sr 2) :
    ∃ o, (TangleB.PD.Example.crossing (decide (T.arc r sr 1 < T.arc f sf 1))).Presents o
      T.toTangleB := by
  have hv' : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arc j) s 2 ≠ 0 := fun j s hs =>
    hv (.inr (j, ⟨s, hs⟩))
  obtain ⟨ur, hr0, hr1, hr2, hr3⟩ := exists_direction T r (hv' r)
  obtain ⟨uf, hf0, hf1, hf2, hf3⟩ := exists_direction T f (hv' f)
  obtain ⟨hx, hz⟩ := Prod.mk.inj hp
  have hsr := mem_Ioo_of_crossing T hrf hp
  have hsf := mem_Ioo_of_crossing T hrf.symm hp.symm
  have hbool : ∀ {P : Bool → Prop}, P true → P false → ∀ b, P b := fun h1 h2 b => by
    cases b <;> assumption
  have hA : Function.Bijective fun b => cond b r f := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [h2]⟩
    intro a b h
    cases a <;> cases b
    exacts [rfl, absurd h.symm hrf, absurd h hrf, rfl]
  have hord := fun {s t : ℝ} => order_ends T (hv' r) (hv' f) sr.2 sf.2 hx hz
    (T.arc_mem r sr hsr).2.2 (fun s hs t ht h0 h2 => by
      have := huniq (.inr (r, ⟨s, hs⟩)) (.inr (f, ⟨t, ht⟩))
        (fun e => hrf (congrArg Prod.fst (Sum.inr.inj e))) (Prod.ext h0 h2)
      rcases this with e | e
      · exact congrArg (fun x => (x.2 : ℝ)) (Sum.inr.inj e)
      · exact absurd (congrArg Prod.fst (Sum.inr.inj e)) hrf) hslope (s := s) (t := t)
  have h01 : ∀ b : Bool, (if b then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp
  have h10 : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp
  refine ⟨_, presents_of_strands (A := fun b => cond b r f) (s := fun b => cond b (sr : ℝ) sf)
    (u := fun b => cond b ur uf) (c := T.projection (.inr (r, sr)))
    ((SharedLemmasB.GenericTangle.hasGenericProjection_toTangleB_iff T).2
      ((isInGeneralPosition_iff_isGeneric T).1 hT)) (circles_eq_zero T hv) hA
    (hbool hsr hsf) (hbool hr0 hf0) (hbool hr1 hf1) (hbool rfl hp.symm)
    (hbool (fun t ht h => hr3 ht sr.2 h) (fun t ht h => hf3 ht sf.2 (h.trans hz))) ?_ ?_
    ((hord (h01 _) (h01 _)).1 hr0 hf0) ((hord (h10 _) (h10 _)).2 hr1 hf1)⟩
  · ext x
    constructor
    · rintro ⟨a, ha, b, hb, hab, rfl, h⟩
      obtain ⟨a, rfl⟩ := (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).1 ha
      obtain ⟨b, rfl⟩ := (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).1 hb
      rcases huniq a b (fun e => hab (e ▸ rfl)) h.symm with rfl | rfl
      exacts [rfl, hp.symm]
    · rintro rfl
      refine ⟨_, (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).2 ⟨.inr (r, sr), rfl⟩, _,
        (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).2 ⟨.inr (f, sf), rfl⟩, fun e => ?_, rfl,
        hp.symm⟩
      exact hrf (congrArg Prod.fst (Sum.inr.inj (T.injective (TangleB.tripleOfEuclid.injective e))))
  · have hr := hr2 sr sr.2
    have hf := hf2 sf sf.2
    have hr' := hv' r sr sr.2
    have hf' := hv' f sf sf.2
    show ur ≠ uf ↔ 0 < deriv (T.arc f) sf 0 * deriv (T.arc r) sr 2 -
      deriv (T.arc f) sf 2 * deriv (T.arc r) sr 0
    have e : deriv (T.arc f) sf 0 * deriv (T.arc r) sr 2 -
        deriv (T.arc f) sf 2 * deriv (T.arc r) sr 0 =
        (deriv (T.arc r) sr 0 / deriv (T.arc r) sr 2 -
          deriv (T.arc f) sf 0 / deriv (T.arc f) sf 2) *
            -(deriv (T.arc f) sf 2 * deriv (T.arc r) sr 2) := by
      field_simp
      ring
    rw [e, mul_pos_iff_of_pos_left (sub_pos.2 hslope), neg_pos, Ne, Bool.eq_iff_iff, ← hr, ← hf]
    rcases lt_or_gt_of_ne hr' with h1 | h1 <;> rcases lt_or_gt_of_ne hf' with h2 | h2 <;>
      simp [h1, h2, mul_neg_iff, h1.not_gt, h2.not_gt]

/-- A crossing of strands that are not horizontal is positive, with both strands turned downwards,
exactly when the strand in front has the greater slope. -/
private theorem downSign_eq_one_iff (T : Tangle X) {p q : X.Point} (hp : T.velocity p 2 ≠ 0)
    (hq : T.velocity q 2 ≠ 0) :
    T.downSign p q = 1 ↔
      T.velocity q 0 / T.velocity q 2 < T.velocity p 0 / T.velocity p 2 := by
  have key : 0 < (T.velocity p 0 * T.velocity q 2 - T.velocity p 2 * T.velocity q 0) *
        (T.velocity p 2 * T.velocity q 2) ↔
      T.velocity q 0 / T.velocity q 2 < T.velocity p 0 / T.velocity p 2 := by
    rw [← sub_pos (a := T.velocity p 0 / T.velocity p 2), div_sub_div _ _ hp hq, div_pos_iff,
      mul_pos_iff]
  rw [← key, Tangle.downSign]
  split_ifs with h <;> simp [h]

/-- **The code of an elementary crossing.** A tangle in general position with two end points on
either line, no horizontal tangent and one crossing has the code of a crossing, in which the strand
from the lower left to the upper right is in front exactly when the sign of the crossing, with both
strands turned downwards, is `+1`. -/
theorem exists_presents_crossing {T : Tangle X} (hT : T.IsInGeneralPosition)
    (hv : ∀ p, T.velocity p 2 ≠ 0) (htop : X.top = 2) (hbot : X.bottom = 2) {p q : X.Point}
    (h : {c : X.Point × X.Point | T.PassesOver c.1 c.2} = {(p, q)}) :
    ∃ o, (TangleB.PD.Example.crossing (decide (T.downSign p q = 1))).Presents o T.toTangleB := by
  have h0 := circles_eq_zero T hv
  have h2 : X.arcs = 2 := by have := X.two_mul_arcs; omega
  have hpq : T.PassesOver p q := (Set.ext_iff.1 h (p, q)).2 rfl
  have huniq : ∀ a b, a ≠ b → T.projection a = T.projection b → a = p ∨ a = q := by
    intro a b hab hp
    rcases passesOver_or_passesOver T hab hp with h' | h'
    · have : (a, b) ∈ ({(p, q)} : Set (X.Point × X.Point)) := h ▸ h'
      exact .inl (congrArg Prod.fst this)
    · have : (b, a) ∈ ({(p, q)} : Set (X.Point × X.Point)) := h ▸ h'
      exact .inr (congrArg Prod.snd this)
  obtain ⟨i, s⟩ | ⟨i, s⟩ := p
  · exact (Fin.cast h0 i).elim0
  obtain ⟨j, t⟩ | ⟨j, t⟩ := q
  · exact (Fin.cast h0 j).elim0
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨-, -, -, -, hinj⟩ := exists_direction T i fun s hs => hv (.inr (i, ⟨s, hs⟩))
    have := hinj s.2 t.2 (congrArg Prod.snd hpq.1)
    rw [Subtype.ext this] at hpq
    exact lt_irrefl _ hpq.2
  have hover : T.arc i s 1 < T.arc j t 1 := hpq.2
  have hs := downSign_eq_one_iff T (hv (.inr (i, s))) (hv (.inr (j, t)))
  by_cases hd : T.downSign (.inr (i, s)) (.inr (j, t)) = 1
  · have := exists_presents_of_slope hT hv h2 hij hpq.1 huniq (hs.1 hd)
    rwa [decide_eq_true hover, ← decide_eq_true hd] at this
  · have hne : T.velocity (.inr (i, s)) 0 / T.velocity (.inr (i, s)) 2 ≠
        T.velocity (.inr (j, t)) 0 / T.velocity (.inr (j, t)) 2 := fun e =>
      hT.transverse _ _ hpq (by
        rw [div_eq_div_iff (hv _) (hv _)] at e
        rw [e, mul_comm])
    have := exists_presents_of_slope hT hv h2 hij.symm hpq.1.symm
      (fun a b hab h => (huniq a b hab h).symm) (lt_of_le_of_ne (not_lt.1 (mt hs.2 hd)) hne)
    rwa [decide_eq_false hover.not_gt, ← decide_eq_false hd] at this

/-- The code of one crossing with four ends, in its two forms. -/
theorem isIso_singleCrossing (pos : Bool) :
    (Canon.UnorientedVirtualTangleDiagram.singleCrossing pos).IsIso
      (TangleB.PD.Example.crossing pos).toUnoriented :=
  ⟨rfl, Equiv.refl _, fun _ => !pos, by revert pos; decide⟩

/-- The two codes of one crossing with four ends are different. -/
private theorem eq_of_isIso_singleCrossing {a b : Bool}
    (h : (Canon.UnorientedVirtualTangleDiagram.singleCrossing a).IsIso
      (Canon.UnorientedVirtualTangleDiagram.singleCrossing b)) : a = b := by
  obtain ⟨-, e, r, h⟩ := h
  revert e r a b
  decide

/-- A tangle in general position whose diagram has one crossing has one pair of points over each
other. -/
private theorem exists_passesOver_eq {T : Tangle X} (hT : T.IsInGeneralPosition) {c : ℝ × ℝ}
    (hc : T.toTangleB.crossings = {c}) :
    ∃ p q, {x : X.Point × X.Point | T.PassesOver x.1 x.2} = {(p, q)} := by
  obtain ⟨-, h3, -⟩ := (isInGeneralPosition_iff_isGeneric T).1 hT
  have hover : ∀ a b, T.PassesOver a b → a ≠ b := fun a b h e => h.2.ne (e ▸ rfl)
  have hmem : ∀ a b, T.PassesOver a b → T.projection a = c := fun a b h => by
    have : T.projection a ∈ T.toTangleB.crossings :=
      ⟨_, (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).2 ⟨a, rfl⟩, _,
        (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).2 ⟨b, rfl⟩,
        fun e => hover a b h (T.injective (TangleB.tripleOfEuclid.injective e)), rfl, h.1.symm⟩
    rwa [hc] at this
  obtain ⟨a, ha, b, hb, hab, h1, h2⟩ : c ∈ T.toTangleB.crossings := hc ▸ rfl
  obtain ⟨a, rfl⟩ := (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).1 ha
  obtain ⟨b, rfl⟩ := (SharedLemmasB.GenericTangle.mem_carrier_toTangleB T).1 hb
  have hpair : ∃ p q, T.PassesOver p q := by
    rcases passesOver_or_passesOver T (fun e : a = b => hab (e ▸ rfl)) (h1.trans h2.symm) with h | h
    exacts [⟨a, b, h⟩, ⟨b, a, h⟩]
  obtain ⟨p, q, hpq⟩ := hpair
  refine ⟨p, q, Set.ext fun x => ⟨fun h => ?_, fun h => by rw [h]; exact hpq⟩⟩
  obtain ⟨x, y⟩ := x
  have hx := hmem _ _ h
  have hp := hmem _ _ hpq
  have e1 := (h3 p q x hpq.1 (hp.trans hx.symm)).resolve_left (hover _ _ hpq)
  have e2 := (h3 p q y hpq.1 ((hp.trans hx.symm).trans h.1)).resolve_left (hover _ _ hpq)
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
  exacts [absurd rfl (hover _ _ h), rfl, absurd (h.2.trans hpq.2) (lt_irrefl _),
    absurd rfl (hover _ _ h)]

/-- On the line through the only crossing of two strands without horizontal tangents there is no
other point. -/
private theorem leftCount_eq_zero {T : Tangle X} (hv : ∀ p, T.velocity p 2 ≠ 0) (h2 : X.arcs = 2)
    {p q : X.Point} (hpq : T.PassesOver p q) : T.leftCount p = 0 := by
  have h0 := circles_eq_zero T hv
  have hinj : ∀ j (s t : unitInterval), T.arc j s 2 = T.arc j t 2 → s = t := fun j s t h => by
    obtain ⟨-, -, -, -, hinj⟩ := exists_direction T j fun s hs => hv (.inr (j, ⟨s, hs⟩))
    exact Subtype.ext (hinj s.2 t.2 h)
  obtain ⟨i, s⟩ | ⟨i, s⟩ := p
  · exact (Fin.cast h0 i).elim0
  obtain ⟨j, t⟩ | ⟨j, t⟩ := q
  · exact (Fin.cast h0 j).elim0
  have hij : i ≠ j := by
    rintro rfl
    rw [hinj i s t (congrArg Prod.snd hpq.1)] at hpq
    exact lt_irrefl _ hpq.2
  refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
  rintro (⟨k, u⟩ | ⟨k, u⟩) ⟨hz, hx⟩
  · exact (Fin.cast h0 k).elim0
  obtain rfl | rfl : k = i ∨ k = j := by
    have := k.2; have := i.2; have := j.2
    simp only [Fin.ext_iff] at hij ⊢
    omega
  · rw [hinj k u s hz] at hx
    exact lt_irrefl _ hx
  · rw [hinj k u t (hz.trans (congrArg Prod.snd hpq.1)), hpq.1] at hx
    exact lt_irrefl _ hx

/-- The points of the two lines of a tangle are as many as the end points of a code. -/
private theorem card_lines {T : Tangle X} {a b : ℕ} {P : TangleB.PD a b} {o : P.Orientation}
    (h : P.Presents o T.toTangleB) : X.top = b ∧ X.bottom = a := by
  have ht : Nat.card {e // (T.toTangleB.endPoint e).2.2 = T.toTangleB.height} = b :=
    (TangleB.RawPD.Presents.card_ends (o := o.toRaw) h).2
  have hb : Nat.card {e // (T.toTangleB.endPoint e).2.2 = 0} = a :=
    (TangleB.RawPD.Presents.card_ends (o := o.toRaw) h).1
  have hpt := SharedLemmasB.TangleForms.endPoint_toTangleB T
  have h1 : ∀ e, (T.toTangleB.endPoint e).2.2 = T.toTangleB.height ↔ ∃ k, X.ends e = .inl k := by
    intro e
    rw [hpt]
    rcases X.ends e with k | k
    · simp [TangleB.tripleOfEuclid_vec, Tangle.toTangleB]
    · simp [TangleB.tripleOfEuclid_vec, Tangle.toTangleB, T.height_pos.ne]
  have h2 : ∀ e, (T.toTangleB.endPoint e).2.2 = 0 ↔ ∃ k, X.ends e = .inr k := by
    intro e
    rw [hpt]
    rcases X.ends e with k | k
    · simp [TangleB.tripleOfEuclid_vec, T.height_pos.ne']
    · simp [TangleB.tripleOfEuclid_vec]
  constructor
  · rw [← ht, ← Nat.card_fin X.top]
    refine Nat.card_eq_of_bijective
      (fun k => ⟨X.ends.symm (.inl k), (h1 _).2 ⟨k, X.ends.apply_symm_apply _⟩⟩)
      ⟨fun i j hij => Sum.inl_injective (X.ends.symm.injective (congrArg Subtype.val hij)),
        fun e => ?_⟩
    obtain ⟨k, hk⟩ := (h1 _).1 e.2
    exact ⟨k, Subtype.ext ((Equiv.symm_apply_eq _).2 hk.symm)⟩
  · rw [← hb, ← Nat.card_fin X.bottom]
    refine Nat.card_eq_of_bijective
      (fun k => ⟨X.ends.symm (.inr k), (h2 _).2 ⟨k, X.ends.apply_symm_apply _⟩⟩)
      ⟨fun i j hij => Sum.inr_injective (X.ends.symm.injective (congrArg Subtype.val hij)),
        fun e => ?_⟩
    obtain ⟨k, hk⟩ := (h2 _).1 e.2
    exact ⟨k, Subtype.ext ((Equiv.symm_apply_eq _).2 hk.symm)⟩

/-- **The elementary crossings.** A diagram with two end points on either line is `X^ε_{1,2}`
exactly when it is drawn without horizontal tangents and has the code of a single crossing of the
sign `ε`. -/
theorem isXPiece_iff_isIso_singleCrossing (D : TangleDiagram X) (ε : ℤˣ) :
    D.IsXPiece ε 1 2 ↔ ∃ T, TangleDiagram.mk T = D ∧ (∀ p, T.1.velocity p 2 ≠ 0) ∧
      ∃ (P : TangleB.PD 2 2) (o : P.Orientation), P.Presents o T.1.toTangleB ∧
        (Canon.UnorientedVirtualTangleDiagram.singleCrossing (decide (ε = 1))).IsIso
          P.toUnoriented := by
  constructor
  · rintro ⟨htop, hbot, T, rfl, hv, p, q, h, -, rfl⟩
    obtain ⟨o, ho⟩ := exists_presents_crossing T.2 hv htop hbot h
    exact ⟨T, rfl, hv, _, o, ho, isIso_singleCrossing _⟩
  · rintro ⟨T, rfl, hv, P, o, ho, hP⟩
    obtain ⟨htop, hbot⟩ := card_lines ho
    have h2 : X.arcs = 2 := by have := X.two_mul_arcs; omega
    have h1 : P.numCrossings = 1 := by
      obtain ⟨-, e, -⟩ := hP
      exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e).symm).trans (Fintype.card_fin _)
    obtain ⟨c, hc⟩ : ∃ c, T.1.toTangleB.crossings = {c} := by
      obtain ⟨-, comp, par, -, -, -, -, -, hbij, -⟩ := ho
      have : Unique (Fin P.numCrossings) := by rw [h1]; infer_instance
      rw [← hbij.image_eq, Set.univ_unique, Set.image_singleton]
      exact ⟨_, rfl⟩
    obtain ⟨p, q, h⟩ := exists_passesOver_eq T.2 hc
    have hpq : T.1.PassesOver p q := (Set.ext_iff.1 h (p, q)).2 rfl
    refine ⟨htop, hbot, T, rfl, hv, p, q, h, by rw [leftCount_eq_zero hv h2 hpq], ?_⟩
    obtain ⟨o', ho'⟩ := exists_presents_crossing T.2 hv htop hbot h
    have hiso := (hP.trans (isIso_toUnoriented_of_presents ho ho')).trans
      (isIso_singleCrossing _).symm
    have hs := decide_eq_decide.1 (eq_of_isIso_singleCrossing hiso)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact hs.1 rfl
    · exact (Int.units_eq_one_or _).resolve_left fun e => absurd (hs.2 e) (by decide)

end Published3.Links.SingleCrossing
