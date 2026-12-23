import Canon.Lemmas.Tricategory.GraphStratification
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Connected

/-!
# Progressive stratifications of the square and slices of the cube

For the square, finiteness of the strata and the frontier condition follow from the other
conditions. Hence rectangles orthogonal to `y` or `z` cut progressive stratifications of the cube
in progressive stratifications of the square.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory

section Square

variable {dim : (Fin 2 → I) → ℕ}

/-- The point of the square with the given coordinates, clamped. -/
def squarePoint (x y : ℝ) : Fin 2 → I :=
  ![projIcc 0 1 zero_le_one x, projIcc 0 1 zero_le_one y]

/-- Clamping to the square is continuous. -/
theorem continuous_squarePoint : Continuous fun v : ℝ × ℝ => squarePoint v.1 v.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_fst
  · exact (continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_snd

/-- A point of the square is recovered from its coordinates. -/
theorem squarePoint_coe (q : Fin 2 → I) : squarePoint (q 0) (q 1) = q := by
  funext i
  fin_cases i <;> exact projIcc_val zero_le_one _

/-- The first coordinate of an unclamped point. -/
theorem squarePoint_zero {x : ℝ} (y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (squarePoint x y 0 : ℝ) = x := by
  simp [squarePoint, projIcc_of_mem _ hx]

/-- The second coordinate of an unclamped point. -/
theorem squarePoint_one (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (squarePoint x y 1 : ℝ) = y := by
  simp [squarePoint, projIcc_of_mem _ hy]

/-- The hypotheses from which `isProgressiveStratification` derives the rest. -/
structure IsLocallyProgressiveSquare (dim : (Fin 2 → I) → ℕ) : Prop where
  dim_le : ∀ p, dim p ≤ 2
  isClosed_skeleton : ∀ j, IsClosed {p | dim p ≤ j}
  exists_graph : ∀ p, ∃ f : (Fin 2 → ℝ) → Fin 2 → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x y : Fin 2 → ℝ, (∀ i : Fin 2, 2 - dim p ≤ i.val → x i = y i) → f x = f y) ∧
    ∀ᶠ q in 𝓝 p, (dim q = dim p ↔
      ∀ i : Fin 2, i.val < 2 - dim p → (q i : ℝ) = f (fun l => (q l : ℝ)) i)
  boundary : ∀ p (i : Fin 2), i.val < 2 - dim p → (p i : ℝ) ∈ Ioo (0 : ℝ) 1

namespace IsLocallyProgressiveSquare

open IsGraphStratification

variable (H : IsLocallyProgressiveSquare dim)
include H

/-- The square has finitely many point strata. -/
theorem finite_points : {p | dim p = 0}.Finite := by
  have hc : IsClosed {p | dim p = 0} := by simpa only [Nat.le_zero] using H.isClosed_skeleton 0
  refine hc.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
  obtain ⟨U, hU, hUo, hpU⟩ :=
    eventually_nhds_iff.1 (eventually_eq_of_dim_eq_zero H.exists_graph hp)
  exact ⟨U, hUo, Subset.antisymm (fun q hq => hU q hq.1 hq.2)
    (singleton_subset_iff.2 ⟨hpU, hp⟩)⟩

/-- Regions are open. -/
theorem eventually_two {p : Fin 2 → I} (hp : dim p = 2) : ∀ᶠ q in 𝓝 p, dim q = 2 := by
  obtain ⟨f, -, -, he⟩ := H.exists_graph p
  rw [hp] at he
  filter_upwards [he] with q hq
  exact hq.2 fun i hi => absurd hi (by omega)

/-- Near a point of a line, that line is the graph of a function of the height and the two sides
are regions. -/
theorem exists_tube {c : Fin 2 → I} (hc : dim c = 1) :
    ∃ (g : ℝ → ℝ) (δ ε : ℝ), Continuous g ∧ 0 < δ ∧ 0 < ε ∧ g (c 1) = (c 0 : ℝ) ∧
      (∀ t : ℝ, |t - c 1| < δ → ε < g t ∧ g t < 1 - ε) ∧
      ∀ q : Fin 2 → I, |(q 1 : ℝ) - c 1| < δ → |(q 0 : ℝ) - g (q 1)| < ε →
        ε < g (q 1) ∧ g (q 1) < 1 - ε ∧ (dim q = 1 ↔ (q 0 : ℝ) = g (q 1)) ∧
          ((q 0 : ℝ) ≠ g (q 1) → dim q = 2) := by
  obtain ⟨f, hf, hdep, he⟩ := H.exists_graph c
  rw [hc] at hdep he
  set g : ℝ → ℝ := fun t => f ![0, t] 0 with hg
  have hgc : Continuous g := (continuous_apply 0).comp
    (hf.continuous.comp (continuous_pi fun i => by fin_cases i <;> fun_prop))
  have hval : ∀ q : Fin 2 → I, f (fun l => (q l : ℝ)) 0 = g (q 1) := fun q =>
    congrFun (hdep _ _ fun i hi => by
      fin_cases i
      · simp at hi
      · rfl) 0
  have hiff : ∀ᶠ q in 𝓝 c, (dim q = 1 ↔ (q 0 : ℝ) = g (q 1)) := by
    filter_upwards [he] with q hq
    rw [hq]
    refine ⟨fun h => (h 0 (by decide)).trans (hval q), fun h i hi => ?_⟩
    fin_cases i
    · exact h.trans (hval q).symm
    · simp at hi
  have hcg : g (c 1) = (c 0 : ℝ) := (hiff.self_of_nhds.1 hc).symm
  have hpos : ∀ᶠ q in 𝓝 c, dim q ≠ 0 := by
    have h := (H.isClosed_skeleton 0).isOpen_compl.mem_nhds (show c ∈ {p | dim p ≤ 0}ᶜ by simp [hc])
    exact Filter.mem_of_superset h fun q hq h0 => hq h0.le
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hiff.and hpos)
  have hb := H.boundary c 0 (by simp [hc])
  obtain ⟨m, hm, hm0, hm1, hmη⟩ :
      ∃ m : ℝ, 0 < m ∧ 3 * m < c 0 ∧ 3 * m < 1 - c 0 ∧ 3 * m < η := by
    refine ⟨min (min (c 0 : ℝ) (1 - c 0)) η / 4, ?_, ?_, ?_, ?_⟩
    · have := hb.1; have := hb.2; positivity
    all_goals
      have := min_le_left (min (c 0 : ℝ) (1 - c 0)) η
      have := min_le_right (min (c 0 : ℝ) (1 - c 0)) η
      have := min_le_left (c 0 : ℝ) (1 - c 0)
      have := min_le_right (c 0 : ℝ) (1 - c 0)
      linarith [hb.1, hb.2]
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.1 hgc (c 1 : ℝ) m hm
  refine ⟨g, min δ m, m, hgc, lt_min hδ hm, hm, hcg, fun t ht => ?_, fun q hq1 hq0 => ?_⟩
  · have hd := hδg t (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
    rw [Real.dist_eq, hcg, abs_lt] at hd
    constructor <;> linarith
  have hd := hδg (q 1 : ℝ) (by rw [Real.dist_eq]; exact hq1.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hcg, abs_lt] at hd
  rw [abs_lt] at hq0
  have hq : dist q c < η := by
    rw [dist_pi_lt_iff hη]
    intro i
    fin_cases i <;> rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    · constructor <;> simp only [Fin.zero_eta] <;> linarith
    · have := abs_lt.1 (hq1.trans_le (min_le_right _ _))
      constructor <;> simp only [Fin.mk_one] <;> linarith
  obtain ⟨h1, h0⟩ := hball hq
  refine ⟨by linarith, by linarith, h1, fun hne => ?_⟩
  have := H.dim_le q
  have : dim q ≠ 1 := fun h => hne (h1.1 h)
  omega

/-- A line through an interior height continues on both sides. -/
theorem exists_near {c : Fin 2 → I} (hc : dim c = 1) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - c 1| < δ →
      ∃ q ∈ dimStratum dim c, (q 1 : ℝ) = t := by
  obtain ⟨g, δ, ε, hg, hδ, hε, hgc, hgJ, ht⟩ := H.exists_tube hc
  refine ⟨δ, hδ, fun t htI htc => ?_⟩
  set J := Icc (0 : ℝ) 1 ∩ Ioo ((c 1 : ℝ) - δ) (c 1 + δ) with hJ
  have hJc : IsPreconnected J := (ordConnected_Icc.inter ordConnected_Ioo).isPreconnected
  set γ : ℝ → Fin 2 → I := fun s => squarePoint (g s) s
  have hγ : Continuous γ := continuous_squarePoint.comp (hg.prodMk continuous_id)
  have key : ∀ s ∈ J, dim (γ s) = dim c ∧ (γ s 1 : ℝ) = s := by
    intro s hs
    have hs1 : (squarePoint (g s) s 1 : ℝ) = s := squarePoint_one _ hs.1
    have hd : |(squarePoint (c 0) s 1 : ℝ) - c 1| < δ := by
      rw [squarePoint_one _ hs.1, abs_lt]; exact ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
    have hgs := hgJ s (by rw [abs_lt]; exact ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)
    obtain ⟨Q, hQ0, hQ1⟩ : ∃ Q : Fin 2 → I, (Q 0 : ℝ) = g s ∧ (Q 1 : ℝ) = s :=
      ⟨_, squarePoint_zero _ ⟨by linarith, by linarith⟩, squarePoint_one _ hs.1⟩
    have := ht Q (by rwa [hQ1, ← squarePoint_one (c 0) hs.1]) (by simpa [hQ0, hQ1] using hε)
    have hQ : Q = γ s := by
      rw [← squarePoint_coe Q, hQ0, hQ1]
    exact ⟨by rw [← hQ, hc, this.2.2.1, hQ0, hQ1], hs1⟩
  have hc1 : (c 1 : ℝ) ∈ J := ⟨(c 1).2, by linarith, by linarith⟩
  have htJ : t ∈ J := ⟨htI, by rw [abs_lt] at htc; exact ⟨by linarith, by linarith⟩⟩
  have hγc : γ (c 1) = c := by rw [show γ (c 1) = squarePoint (c 0) (c 1) by simp [γ, hgc],
    squarePoint_coe]
  exact ⟨γ t, (hJc.image γ hγ.continuousOn).subset_connectedComponentIn ⟨_, hc1, hγc⟩
    (F := {r | dim r = dim c}) (image_subset_iff.2 fun s hs => (key s hs).1) ⟨t, htJ, rfl⟩, (key t
      htJ).2⟩

/-- The square has finitely many line strata. -/
theorem finite_lines : (dimStratum dim '' {c | dim c = 1}).Finite := by
  set P := (fun q : Fin 2 → I => (q 1 : ℝ)) '' {p | dim p = 0}
  have hP : P.Finite := H.finite_points.image _
  set K : Set ℝ := insert 0 (insert 1 P)
  have hK : K.Finite := (hP.insert 1).insert 0
  have hh : ∀ a b : ℝ, ∃ m, a < b → m ∈ Ioo a b \ P := fun a b => by
    by_cases h : a < b
    · obtain ⟨m, hm⟩ := ((Ioo_infinite h).sdiff hP).nonempty
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hh
  set W : Set (Fin 2 → I) := ⋃ a ∈ K, ⋃ b ∈ K,
    {q | a < b ∧ (q 1 : ℝ) = m a b ∧ dim q = 1}
  have hW : W.Finite := by
    refine hK.biUnion fun a _ => hK.biUnion fun b _ => ?_
    by_cases hab : a < b
    swap
    · exact Set.finite_empty.subset fun q hq => (hab hq.1).elim
    have hset : {q : Fin 2 → I | a < b ∧ (q 1 : ℝ) = m a b ∧ dim q = 1} =
        {q | (q 1 : ℝ) = m a b} ∩ {q | dim q ≤ 1} := by
      ext q
      refine ⟨fun h => ⟨h.2.1, h.2.2.le⟩, fun h => ⟨hab, h.1, ?_⟩⟩
      have : dim q ≠ 0 := fun h0 => (hm a b hab).2 ⟨q, h0, h.1⟩
      have := h.2.out
      omega
    rw [hset]
    have hcl : IsClosed {q : Fin 2 → I | (q 1 : ℝ) = m a b} :=
      isClosed_eq (continuous_subtype_val.comp (continuous_apply 1)) continuous_const
    refine (hcl.inter (H.isClosed_skeleton 1)).isCompact.finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
    have hq1 : dim q = 1 := by rw [← hset] at hq; exact hq.2.2
    obtain ⟨g, δ, ε, hg, hδ, hε, hgc, hgJ, ht⟩ := H.exists_tube hq1
    refine ⟨{r | |(r 1 : ℝ) - q 1| < δ ∧ |(r 0 : ℝ) - g (r 1)| < ε},
      (isOpen_lt (f := fun r : Fin 2 → I => |(r 1 : ℝ) - q 1|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun r : Fin 2 → I => |(r 0 : ℝ) - g (r 1)|) (by fun_prop)
          continuous_const),
      Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨by simpa using hδ, by simpa [hgc] using hε⟩,
        hq⟩)⟩
    rintro r ⟨⟨h1, h0⟩, hr⟩
    have hr1 : dim r = 1 := by rw [← hset] at hr; exact hr.2.2
    have he : r 1 = q 1 := Subtype.ext (hr.1.out.trans hq.1.out.symm)
    have he0 : (r 0 : ℝ) = q 0 := by rw [(ht r h1 h0).2.2.1.1 hr1, he, hgc]
    funext i
    fin_cases i
    exacts [Subtype.ext he0, he]
  refine (hW.image (dimStratum dim)).subset ?_
  rintro _ ⟨c, hc, rfl⟩
  set C := dimStratum dim c
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hY : Continuous fun q : Fin 2 → I => (q 1 : ℝ) := by fun_prop
  have hne : (closure C).Nonempty := ⟨c, subset_closure (mem_dimStratum c)⟩
  obtain ⟨lo, hlo, hlo'⟩ := isClosed_closure.isCompact.exists_isMinOn hne hY.continuousOn
  obtain ⟨hi, hhi, hhi'⟩ := isClosed_closure.isCompact.exists_isMaxOn hne hY.continuousOn
  have crit : ∀ z ∈ closure C, (dim z = 1 ∧ z ∈ C) ∨ (z 1 : ℝ) ∈ P := fun z hz => by
    have hz1 : z ∈ {q | dim q ≤ 1} := closure_minimal
      (fun q hq => ((dim_eq_of_mem_dimStratum hq).trans hc).le) (H.isClosed_skeleton 1) hz
    rcases Nat.eq_zero_or_pos (dim z) with h | h
    · exact .inr ⟨z, h, rfl⟩
    · have h1 : dim z = 1 := le_antisymm hz1 h
      exact .inl ⟨h1, mem_dimStratum_of_mem_closure hz (h1.trans hc.symm)⟩
  have up : ∀ z ∈ C, (z 1 : ℝ) < 1 → ∃ w ∈ C, (z 1 : ℝ) < w 1 := fun z hz hlt => by
    obtain ⟨δ, hδ, h⟩ := H.exists_near ((dim_eq_of_mem_dimStratum hz).trans hc)
    obtain ⟨w, hw, hwt⟩ := h (min 1 ((z 1 : ℝ) + δ / 2))
      ⟨le_min zero_le_one (by linarith [(z 1).2.1]), min_le_left _ _⟩ (by
        rw [abs_lt]
        constructor <;> cases le_total (1 : ℝ) ((z 1 : ℝ) + δ / 2) <;> simp [*] <;> linarith)
    exact ⟨w, by rw [← show dimStratum dim z = C from dimStratum_eq_of_mem hz]; exact hw, hwt ▸ lt_min hlt (by linarith)⟩
  have down : ∀ z ∈ C, 0 < (z 1 : ℝ) → ∃ w ∈ C, (w 1 : ℝ) < z 1 := fun z hz hlt => by
    obtain ⟨δ, hδ, h⟩ := H.exists_near ((dim_eq_of_mem_dimStratum hz).trans hc)
    obtain ⟨w, hw, hwt⟩ := h (max 0 ((z 1 : ℝ) - δ / 2))
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [(z 1).2.2])⟩ (by
        rw [abs_lt]
        constructor <;> cases le_total (0 : ℝ) ((z 1 : ℝ) - δ / 2) <;> simp [*] <;> linarith)
    exact ⟨w, by rw [← show dimStratum dim z = C from dimStratum_eq_of_mem hz]; exact hw, hwt ▸ max_lt hlt (by linarith)⟩
  have hhiK : (hi 1 : ℝ) ∈ K := by
    rcases crit hi hhi with ⟨-, hC⟩ | h
    · rcases (hi 1).2.2.eq_or_lt with h | h
      · exact .inr (.inl h)
      · obtain ⟨w, hw, hlt⟩ := up hi hC h
        exact absurd (hhi' (subset_closure hw)) (not_le.2 hlt)
    · exact .inr (.inr h)
  have hloK : (lo 1 : ℝ) ∈ K := by
    rcases crit lo hlo with ⟨-, hC⟩ | h
    · rcases (lo 1).2.1.eq_or_lt with h | h
      · exact .inl h.symm
      · obtain ⟨w, hw, hlt⟩ := down lo hC h
        exact absurd (hlo' (subset_closure hw)) (not_le.2 hlt)
    · exact .inr (.inr h)
  have hlt : (lo 1 : ℝ) < hi 1 := by
    have h1 : (lo 1 : ℝ) ≤ c 1 := hlo' (subset_closure (mem_dimStratum c))
    have h2 : (c 1 : ℝ) ≤ hi 1 := hhi' (subset_closure (mem_dimStratum c))
    rcases (c 1).2.2.eq_or_lt with h | h
    · obtain ⟨w, hw, hwc⟩ := down c (mem_dimStratum c) (h.symm ▸ one_pos)
      have : (lo 1 : ℝ) ≤ w 1 := hlo' (subset_closure hw)
      linarith
    · obtain ⟨w, hw, hwc⟩ := up c (mem_dimStratum c) h
      have : (w 1 : ℝ) ≤ hi 1 := hhi' (subset_closure hw)
      linarith
  have hmm := (hm _ _ hlt).1
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ C, (a 1 : ℝ) < m (lo 1) (hi 1) := by
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.1 hlo {q | (q 1 : ℝ) < m (lo 1) (hi 1)}
      (isOpen_lt hY continuous_const) hmm.1
    exact ⟨a, ha', ha⟩
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ C, m (lo 1) (hi 1) < (b 1 : ℝ) := by
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff.1 hhi {q | m (lo 1) (hi 1) < (q 1 : ℝ)}
      (isOpen_lt continuous_const hY) hmm.2
    exact ⟨b, hb', hb⟩
  obtain ⟨w, hw, hwm⟩ := (hCc.image _ hY.continuousOn).Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    ⟨ha'.le, hb'.le⟩
  exact ⟨w, mem_iUnion₂.2 ⟨_, hloK, mem_iUnion₂.2 ⟨_, hhiK, hlt, hwm,
    (dim_eq_of_mem_dimStratum hw).trans hc⟩⟩, dimStratum_eq_of_mem hw⟩

/-- A region which reaches a point of a line near it contains one whole side of a tube. -/
theorem exists_sides {c : Fin 2 → I} (hc : dim c = 1) :
    ∃ W : Set (Fin 2 → I), IsOpen W ∧ c ∈ W ∧ ∃ Rl Rr : Fin 2 → I,
      ∀ q, dim q = 2 → (dimStratum dim q ∩ W).Nonempty →
        (dimStratum dim q = dimStratum dim Rl ∨ dimStratum dim q = dimStratum dim Rr) ∧
          W ∩ {r | dim r = 1} ⊆ closure (dimStratum dim q) := by
  obtain ⟨g, δ, ε, hg, hδ, hε, hgc, hgJ, ht⟩ := H.exists_tube hc
  set W : Set (Fin 2 → I) := {r | |(r 1 : ℝ) - c 1| < δ ∧ |(r 0 : ℝ) - g (r 1)| < ε} with hW
  set T := Icc (0 : ℝ) 1 ∩ Ioo ((c 1 : ℝ) - δ) (c 1 + δ)
  set φ : ℝ × ℝ → Fin 2 → I := fun v => squarePoint (g v.1 + v.2) v.1
  have hφ : Continuous φ := continuous_squarePoint.comp
    (((hg.comp continuous_fst).add continuous_snd).prodMk continuous_fst)
  have hWo : IsOpen W :=
    (isOpen_lt (f := fun r : Fin 2 → I => |(r 1 : ℝ) - c 1|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun r : Fin 2 → I => |(r 0 : ℝ) - g (r 1)|) (by fun_prop) continuous_const)
  have hcW : c ∈ W := ⟨by simpa using hδ, by simpa [hgc] using hε⟩
  have hφq : ∀ q ∈ W, φ ((q 1 : ℝ), (q 0 : ℝ) - g (q 1)) = q := fun q _ => by
    simp [φ, squarePoint_coe]
  have hT : ∀ q ∈ W, (q 1 : ℝ) ∈ T := fun q hq =>
    ⟨(q 1).2, by linarith [(abs_lt.1 hq.1).1], by linarith [(abs_lt.1 hq.1).2]⟩
  have hgT : ∀ t ∈ T, ε < g t ∧ g t < 1 - ε := fun t htT =>
    hgJ t (by rw [abs_lt]; exact ⟨by linarith [htT.2.1], by linarith [htT.2.2]⟩)
  have hmem : ∀ t ∈ T, ∀ u ∈ Ioo (-ε) ε, φ (t, u) ∈ W ∧ (φ (t, u) 1 : ℝ) = t ∧
      (φ (t, u) 0 : ℝ) = g t + u := fun t htT u hu => by
    have h0 : (φ (t, u) 0 : ℝ) = g t + u := squarePoint_zero _
      ⟨by linarith [(hgT t htT).1, hu.1], by linarith [(hgT t htT).2, hu.2]⟩
    have h1 : (φ (t, u) 1 : ℝ) = t := squarePoint_one _ htT.1
    refine ⟨⟨?_, ?_⟩, h1, h0⟩
    · rw [h1, abs_lt]; exact ⟨by linarith [htT.2.1], by linarith [htT.2.2]⟩
    · rw [h1, h0, add_sub_cancel_left, abs_lt]; exact hu
  have side : ∀ S : Set ℝ, IsPreconnected S → S ⊆ Ioo (-ε) ε → (0 : ℝ) ∉ S → (0 : ℝ) ∈ closure S →
      ∀ q, dim q = 2 → (dimStratum dim q ∩ φ '' (T ×ˢ S)).Nonempty →
        φ '' (T ×ˢ S) ⊆ dimStratum dim q ∧
          W ∩ {r | dim r = 1} ⊆ closure (dimStratum dim q) := by
    rintro S hS hSε hS0 hS0' q hq ⟨y, hy, hy'⟩
    have hpre : IsPreconnected (φ '' (T ×ˢ S)) :=
      ((ordConnected_Icc.inter ordConnected_Ioo).isPreconnected.prod hS).image _ hφ.continuousOn
    have h2 : φ '' (T ×ˢ S) ⊆ {r | dim r = dim y} := by
      rintro _ ⟨⟨t, u⟩, ⟨htT, hu⟩, rfl⟩
      obtain ⟨hw, e1, e0⟩ := hmem t htT u (hSε hu)
      show dim _ = dim y
      rw [dim_eq_of_mem_dimStratum hy, hq]
      refine (ht _ hw.1 hw.2).2.2.2 ?_
      rw [e1, e0]
      exact fun h => hS0 (by simpa [add_eq_left.1 h] using hu)
    have hsub : φ '' (T ×ˢ S) ⊆ dimStratum dim q :=
      dimStratum_eq_of_mem hy ▸ hpre.subset_connectedComponentIn hy' h2
    refine ⟨hsub, fun r hr => closure_mono hsub ?_⟩
    have hr0 : (r 0 : ℝ) - g (r 1) = 0 := sub_eq_zero.2 ((ht r hr.1.1 hr.1.2).2.2.1.1 hr.2)
    rw [← hφq r hr.1]
    refine image_closure_subset_closure_image hφ ⟨_, ?_, rfl⟩
    rw [closure_prod_eq, hr0]
    exact ⟨subset_closure (hT r hr.1), hS0'⟩
  refine ⟨W, hWo, hcW, φ ((c 1 : ℝ), -ε / 2), φ ((c 1 : ℝ), ε / 2), fun q hq ⟨y, hy, hyW⟩ => ?_⟩
  have hy2 : dim y = 2 := (dim_eq_of_mem_dimStratum hy).trans hq
  have hne : (y 0 : ℝ) - g (y 1) ≠ 0 := fun h => by
    have := (ht y hyW.1 hyW.2).2.2.1.2 (sub_eq_zero.1 h)
    omega
  rcases hne.lt_or_gt with h | h
  · obtain ⟨hs, hcl⟩ := side (Ioo (-ε) 0) isPreconnected_Ioo
      (Ioo_subset_Ioo_right hε.le) (fun h => lt_irrefl _ h.2)
      (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩) q hq
      ⟨y, hy, _, ⟨hT y hyW, (abs_lt.1 hyW.2).1, h⟩, hφq y hyW⟩
    exact ⟨.inl (dimStratum_eq_of_mem (hs ⟨_, ⟨hT c hcW, by linarith, by linarith⟩, rfl⟩)).symm,
      hcl⟩
  · obtain ⟨hs, hcl⟩ := side (Ioo 0 ε) isPreconnected_Ioo
      (Ioo_subset_Ioo_left (by linarith)) (fun h => lt_irrefl _ h.1)
      (by rw [closure_Ioo hε.ne]; exact ⟨le_rfl, hε.le⟩) q hq
      ⟨y, hy, _, ⟨hT y hyW, h, (abs_lt.1 hyW.2).2⟩, hφq y hyW⟩
    exact ⟨.inr (dimStratum_eq_of_mem (hs ⟨_, ⟨hT c hcW, by linarith, by linarith⟩, rfl⟩)).symm,
      hcl⟩

/-- A line meeting the closure of a region lies in it. -/
theorem line_subset_closure {c q : Fin 2 → I} (hc : dim c = 1) (hq : dim q = 2)
    (h : (dimStratum dim c ∩ closure (dimStratum dim q)).Nonempty) :
    dimStratum dim c ⊆ closure (dimStratum dim q) := by
  set R := closure (dimStratum dim q)
  have hopen : ∀ r ∈ dimStratum dim c, ∃ W, IsOpen W ∧ r ∈ W ∧
      ((dimStratum dim c ∩ W) ⊆ R ∨ Disjoint W R) := fun r hr => by
    obtain ⟨W, hWo, hrW, _, _, h⟩ := H.exists_sides ((dim_eq_of_mem_dimStratum hr).trans hc)
    refine ⟨W, hWo, hrW, ?_⟩
    by_cases hmeet : (dimStratum dim q ∩ W).Nonempty
    · exact .inl fun s hs =>
        (h q hq hmeet).2 ⟨hs.2, (dim_eq_of_mem_dimStratum hs.1).trans hc⟩
    · refine .inr ((Set.not_nonempty_iff_eq_empty.1 hmeet |> disjoint_iff_inter_eq_empty.2).symm
        |>.closure_right hWo)
  intro r hr
  by_contra hrR
  obtain ⟨z, hz, hzR⟩ := h
  obtain ⟨s, hs, ⟨⟨W, ⟨hWo, hW⟩, hsW⟩, hs2⟩⟩ := (isPreconnected_connectedComponentIn
    (F := {x | dim x = dim c}) (x := c))
    (⋃₀ {W | IsOpen W ∧ dimStratum dim c ∩ W ⊆ R}) Rᶜ
    (isOpen_sUnion fun W hW => hW.1) isClosed_closure.isOpen_compl
    (fun s hs => by
      by_cases hsR : s ∈ R
      · obtain ⟨W, hWo, hsW, hW | hW⟩ := hopen s hs
        · exact .inl ⟨W, ⟨hWo, hW⟩, hsW⟩
        · exact absurd hsR (disjoint_left.1 hW hsW)
      · exact .inr hsR)
    (by
      obtain ⟨W, hWo, hzW, hW | hW⟩ := hopen z hz
      · exact ⟨z, hz, W, ⟨hWo, hW⟩, hzW⟩
      · exact absurd hzR (disjoint_left.1 hW hzW))
    ⟨r, hr, hrR⟩
  exact hs2 (hW ⟨hs, hsW⟩)

/-- Each region is open. -/
theorem isOpen_region {q : Fin 2 → I} (hq : dim q = 2) : IsOpen (dimStratum dim q) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1
    (H.eventually_two ((dim_eq_of_mem_dimStratum hy).trans hq))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo y hyU
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y hε) fun z hz => ?_
  set γ : ℝ → Fin 2 → I := fun t =>
    squarePoint ((1 - t) * (y 0 : ℝ) + t * z 0) ((1 - t) * (y 1 : ℝ) + t * z 1)
  have hγc : Continuous γ := continuous_squarePoint.comp
    ((by fun_prop : Continuous fun t : ℝ => ((1 - t) * (y 0 : ℝ) + t * z 0,
      (1 - t) * (y 1 : ℝ) + t * z 1)))
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, dim (γ t) = 2 := fun t ht => by
    refine hU _ (hball ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have key : ∀ a b : I, dist (projIcc 0 1 zero_le_one ((1 - t) * (a : ℝ) + t * b)) a ≤ dist b a :=
      fun a b => by
        have hm : (1 - t) * (a : ℝ) + t * b ∈ Icc (0 : ℝ) 1 :=
          convex_Icc (0 : ℝ) 1 a.2 b.2 (by linarith [ht.2]) ht.1 (by ring)
        rw [Subtype.dist_eq, Subtype.dist_eq, projIcc_of_mem _ hm, Real.dist_eq, Real.dist_eq,
          show (1 - t) * (a : ℝ) + t * b - a = t * (b - a) by ring, abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have hzi : ∀ i, dist (z i) (y i) < ε := fun i => (dist_le_pi_dist z y i).trans_lt hz
    fin_cases i
    · exact (key _ _).trans_lt (hzi 0)
    · exact (key _ _).trans_lt (hzi 1)
  have := ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγc.continuousOn
    ).subset_connectedComponentIn (x := y) (F := {r | dim r = dim y})
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, squarePoint_coe]⟩
    (image_subset_iff.2 fun t ht => (hγd t ht).trans
      ((dim_eq_of_mem_dimStratum hy).trans hq).symm)
  exact dimStratum_eq_of_mem hy ▸ this ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ, squarePoint_coe]⟩

/-- The square has finitely many regions. -/
theorem finite_regions : (dimStratum dim '' {q | dim q = 2}).Finite := by
  have hh : ∀ c : Fin 2 → I, ∃ S : Set (Set (Fin 2 → I)), S.Finite ∧ (dim c = 1 →
      ∀ q, dim q = 2 → c ∈ closure (dimStratum dim q) → dimStratum dim q ∈ S) := fun c => by
    by_cases hc : dim c = 1
    swap
    · exact ⟨∅, finite_empty, fun h => absurd h hc⟩
    obtain ⟨W, hWo, hcW, Rl, Rr, h⟩ := H.exists_sides hc
    refine ⟨{dimStratum dim Rl, dimStratum dim Rr}, by simp, fun _ q hq hcq => ?_⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcq W hWo hcW
    exact (h q hq ⟨y, hy', hy⟩).1
  choose S hSf hS using hh
  choose! w hw using fun L (hL : L ∈ dimStratum dim '' {c : Fin 2 → I | dim c = 1}) => hL
  refine ((finite_singleton (dimStratum dim (squarePoint 0 (1 / 2)))).union
    (H.finite_lines.biUnion fun L _ => hSf (w L))).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  have hP : ((fun r : Fin 2 → I => r 1) '' {p | dim p = 0}).Finite := H.finite_points.image _
  obtain ⟨y, hy, hyP⟩ : ∃ y ∈ dimStratum dim q, y 1 ∉ (fun r : Fin 2 → I => r 1) '' {p | dim p = 0}
      := by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (H.isOpen_region hq) q (mem_dimStratum q)
    have hinf : (Ioo (max 0 ((q 1 : ℝ) - η)) (min 1 ((q 1 : ℝ) + η))).Infinite :=
      Ioo_infinite (max_lt (lt_min one_pos (by linarith [(q 1).2.1]))
        (lt_min (by linarith [(q 1).2.2]) (by linarith)))
    obtain ⟨t, ht, htP⟩ := (hinf.sdiff (hP.image ((↑) : I → ℝ))).nonempty
    simp only [mem_Ioo, max_lt_iff, lt_min_iff] at ht
    refine ⟨squarePoint (q 0) t, hball ?_, fun h => htP ⟨_, h, squarePoint_one _ ⟨ht.1.1.le,
      ht.2.1.le⟩⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hη]
    intro i
    fin_cases i <;> rw [Subtype.dist_eq, Real.dist_eq]
    · simpa [squarePoint_zero _ (q 0).2] using hη
    · simp only [Fin.mk_one, squarePoint_one _ ⟨ht.1.1.le, ht.2.1.le⟩]
      rw [abs_lt]; constructor <;> linarith
  rw [← dimStratum_eq_of_mem hy]
  have hy2 : dim y = 2 := (dim_eq_of_mem_dimStratum hy).trans hq
  set h : ℝ := (y 1 : ℝ)
  set Z : Set ℝ := Icc (0 : ℝ) (y 0) ∩ {x | dim (squarePoint x h) ≤ 1}
  have hγ : Continuous fun x : ℝ => squarePoint x h :=
    continuous_squarePoint.comp (continuous_id.prodMk continuous_const)
  have hZ : IsCompact Z := isCompact_Icc.inter_right ((H.isClosed_skeleton 1).preimage hγ)
  have htop : squarePoint (y 0) h = y := squarePoint_coe y
  rcases Z.eq_empty_or_nonempty with hZe | hZn
  · left
    have h2 : ∀ x ∈ Icc (0 : ℝ) (y 0), dim (squarePoint x h) = 2 := fun x hx => by
      have := H.dim_le (squarePoint x h)
      have : ¬ dim (squarePoint x h) ≤ 1 := fun h' => (hZe ▸ ⟨hx, h'⟩ : x ∈ (∅ : Set ℝ))
      omega
    have hleft : ∀ t : ℝ, dim (squarePoint 0 t) = 2 := fun t => by
      by_contra hne
      have := H.boundary (squarePoint 0 t) 0 (by have := H.dim_le (squarePoint 0 t); simp; omega)
      rw [squarePoint_zero _ ⟨le_rfl, zero_le_one⟩] at this
      exact lt_irrefl _ this.1
    have e1 : squarePoint 0 h ∈ dimStratum dim y :=
      ((isPreconnected_Icc.image _ hγ.continuousOn).subset_connectedComponentIn
        (F := {r | dim r = dim y}) ⟨_, ⟨(y 0).2.1, le_rfl⟩, htop⟩
        (image_subset_iff.2 fun x hx => (h2 x hx).trans hy2.symm))
        ⟨0, ⟨le_rfl, (y 0).2.1⟩, rfl⟩
    have e2 : squarePoint 0 (1 / 2) ∈ dimStratum dim (squarePoint 0 h) :=
      ((isPreconnected_univ.image (fun t : ℝ => squarePoint 0 t) (continuous_squarePoint.comp
        (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
        (F := {r | dim r = dim (squarePoint 0 h)}) ⟨h, trivial, rfl⟩
        (image_subset_iff.2 fun t _ => (hleft t).trans (hleft h).symm)) ⟨1 / 2, trivial, rfl⟩
    rw [dimStratum_eq_of_mem e1 |>.symm, mem_singleton_iff, dimStratum_eq_of_mem e2]
  · right
    obtain ⟨x, hxZ, hmax⟩ := hZ.exists_isGreatest hZn
    have hlt : x < y 0 := hxZ.1.2.lt_of_ne fun e => by
      have := hxZ.2.out
      rw [e, htop] at this
      omega
    have hseg : (fun x => squarePoint x h) '' Ioc x (y 0) ⊆ dimStratum dim y :=
      (isPreconnected_Ioc.image _ hγ.continuousOn).subset_connectedComponentIn
        ⟨_, ⟨hlt, le_rfl⟩, htop⟩ (image_subset_iff.2 fun u hu => by
          have : ¬ dim (squarePoint u h) ≤ 1 := fun h' =>
            hu.1.not_ge (hmax ⟨⟨hxZ.1.1.trans hu.1.le, hu.2⟩, h'⟩)
          have := H.dim_le (squarePoint u h)
          show dim (squarePoint u h) = dim y
          omega)
    have hxc : squarePoint x h ∈ closure (dimStratum dim y) :=
      closure_mono hseg (image_closure_subset_closure_image hγ
        ⟨x, by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩, rfl⟩)
    have hx1 : dim (squarePoint x h) = 1 := by
      refine le_antisymm hxZ.2 (Nat.one_le_iff_ne_zero.2 fun h0 => hyP ⟨_, h0, ?_⟩)
      exact Subtype.ext (squarePoint_one _ (y 1).2)
    have hL : dimStratum dim (squarePoint x h) ∈ dimStratum dim '' {c | dim c = 1} :=
      ⟨_, hx1, rfl⟩
    refine mem_iUnion₂.2 ⟨_, hL, ?_⟩
    obtain ⟨hw1, hwe⟩ := hw _ hL
    refine hS _ hw1 y hy2 (H.line_subset_closure hx1 hy2 ⟨_, mem_dimStratum _, hxc⟩ ?_)
    conv_lhs => rw [← hwe]
    exact mem_dimStratum _

/-- Finitely many strata and the frontier condition follow in the square. -/
theorem isProgressiveStratification : IsGraphStratification dim := by
  refine IsGraphStratification.intro ?dim_le ?finite_strata ?frontier ?exists_graph ?boundary
  case dim_le =>
    exact H.dim_le
  case exists_graph =>
    exact H.exists_graph
  case boundary =>
    exact H.boundary
  case finite_strata =>
    refine ((H.finite_points.image (dimStratum dim)).union
      (H.finite_lines.union H.finite_regions)).subset ?_
    rintro _ ⟨p, rfl⟩
    have := H.dim_le p
    rcases (by omega : dim p = 0 ∨ dim p = 1 ∨ dim p = 2) with h | h | h
    exacts [.inl ⟨p, h, rfl⟩, .inr (.inl ⟨p, h, rfl⟩), .inr (.inr ⟨p, h, rfl⟩)]
  case frontier =>
    intro p q h
    refine ⟨IsGraphStratification.dim_le_of_nonempty H.isClosed_skeleton h, ?_⟩
    obtain ⟨z, hzp, hzq⟩ := h
    have hz : dim z = dim p := dim_eq_of_mem_dimStratum hzp
    have hzq' : dim z ≤ dim q := closure_minimal
      (fun r hr => (dim_eq_of_mem_dimStratum hr).le) (H.isClosed_skeleton (dim q)) hzq
    have hp2 := H.dim_le p
    have hq2 := H.dim_le q
    rcases (by omega : dim p = 0 ∨ dim p = 2 ∧ dim q = 2 ∨ dim p = 1 ∧ dim q = 1 ∨
        dim p = 1 ∧ dim q = 2) with h | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · have hsub : (dimStratum dim p).Subsingleton :=
        Set.not_nontrivial_iff.1 fun hn => (isPreconnected_connectedComponentIn
          (F := {r | dim r = dim p}) (x := p)).infinite_of_nontrivial hn
            (H.finite_points.subset fun r hr => (dim_eq_of_mem_dimStratum hr).trans h)
      exact fun r hr => hsub hr hzp ▸ hzq
    · obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hzq _ (H.isOpen_region h) hzp
      rw [← dimStratum_eq_of_mem hr, dimStratum_eq_of_mem hr']
      exact subset_closure
    · have hz' := mem_dimStratum_of_mem_closure hzq ((hz.trans h).trans h'.symm)
      rw [← dimStratum_eq_of_mem hzp, dimStratum_eq_of_mem hz']
      exact subset_closure
    · exact H.line_subset_closure h h' ⟨z, hzp, hzq⟩

end IsLocallyProgressiveSquare

end Square

section Slice

variable {dim : (Fin 3 → I) → ℕ}

namespace IsGraphStratification

/-- The pullback of a progressive stratification of the cube to a rectangle orthogonal to the
coordinate `k`, one dimension lower, is a progressive stratification of the square, provided that
every stratum meeting it has `k` among its regular coordinates and that the boundary condition
holds on the rectangle. -/
theorem slice (H : IsGraphStratification dim) (e : (Fin 2 → I) → Fin 3 → I) (k : Fin 3)
    (t : ℝ) (a s : Fin 2 → ℝ) (hs : ∀ i, 0 < s i) (he : Continuous e)
    (hk : ∀ q, (e q k : ℝ) = t) (he' : ∀ q i, (e q (k.succAbove i) : ℝ) = a i + s i * q i)
    (hdim : ∀ q, 1 ≤ dim (e q) ∧ 3 ≤ dim (e q) + k.val)
    (hb : ∀ q (i : Fin 2), i.val < 3 - dim (e q) → (q i : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsGraphStratification fun q => dim (e q) - 1 := by
  refine IsLocallyProgressiveSquare.isProgressiveStratification
    ⟨fun q => by have := H.dim_le (e q); omega, fun j => ?_, fun q => ?_, fun q i hi =>
      hb q i (by have := (hdim q).1; omega)⟩
  · simp only [Nat.sub_le_iff_le_add]
    exact (H.isClosed_skeleton (j + 1)).preimage he
  obtain ⟨f, hf, hdep, hev⟩ := H.exists_graph (e q)
  obtain ⟨h1, h3⟩ := hdim q
  set E : (Fin 2 → ℝ) → Fin 3 → ℝ := fun x => k.insertNth t fun i => a i + s i * x i with hE
  have hEs : ContDiff ℝ ∞ E := by
    refine contDiff_pi' (Fin.succAboveCases k ?_ fun i => ?_)
    · simpa [hE] using contDiff_const
    · simpa [hE] using contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))
  have hEq : ∀ q', E (fun i => (q' i : ℝ)) = fun l => (e q' l : ℝ) := fun q' => by
    funext l
    induction l using Fin.succAboveCases k with
    | x => simp [hE, hk]
    | p i => simp [hE, he']
  have hlow : ∀ i : Fin 2, i.val < 3 - dim (e q) → (k.succAbove i).val = i.val := fun i hi => by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h
    · rfl
    · omega
  refine ⟨fun x i => (f (E x) (k.succAbove i) - a i) / s i,
    contDiff_pi' fun i => ((((contDiff_apply ℝ ℝ _).comp (hf.comp hEs)).sub
      contDiff_const).div_const
      _), fun x y hxy => ?_, ?_⟩
  · funext i
    dsimp only
    rw [hdep (E x) (E y) fun l hl => ?_]
    induction l using Fin.succAboveCases k with
    | x => simp [hE]
    | p i =>
      simp only [hE, Fin.insertNth_apply_succAbove]
      rw [hxy i (by
        by_contra hi
        have := hlow i (by omega)
        omega)]
  filter_upwards [he.continuousAt.eventually hev] with q' hq'
  have := (hdim q').1
  rw [show dim (e q') - 1 = dim (e q) - 1 ↔ dim (e q') = dim (e q) by omega, hq']
  constructor
  · intro h i hi
    rw [hEq, ← h _ (by rw [hlow i (by omega)]; omega), he',
      add_sub_cancel_left, mul_div_cancel_left₀ _ (hs i).ne']
  · intro h l hl
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove k l
    · omega
    have hi : i.val < 3 - dim (e q) := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at hl
      split_ifs at hl <;> simp_all <;> omega
    have := h i (by omega)
    rw [hEq, eq_div_iff (hs i).ne'] at this
    rw [he']
    linarith

/-- At a boundary value of a coordinate, that coordinate is regular. -/
theorem one_le_dim_of_boundary (H : IsGraphStratification dim) {p : Fin 3 → I} {i : Fin 3}
    (hi : (p i : ℝ) = 0 ∨ (p i : ℝ) = 1) : 3 ≤ dim p + i.val := by
  by_contra h
  have := H.boundary p i (by omega)
  rcases hi with hi | hi <;> rw [hi] at this
  exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]

/-- The side faces of a progressive stratification of the cube. -/
theorem side (H : IsGraphStratification dim) (t : I) (ht : t = 0 ∨ t = 1) :
    IsGraphStratification fun q : Fin 2 → I => dim ![q 0, t, q 1] - 1 := by
  have h2 : ∀ q : Fin 2 → I, 3 ≤ dim ![q 0, t, q 1] + 1 := fun q =>
    H.one_le_dim_of_boundary (i := 1) (by rcases ht with rfl | rfl <;> simp)
  refine H.slice (fun q => ![q 0, t, q 1]) 1 t (fun _ => 0) (fun _ => 1) (fun _ => one_pos)
    (continuous_pi fun i => ?_) (fun q => rfl) (fun q i => ?_)
    (fun q => ⟨by have := h2 q; omega, h2 q⟩) fun q i hi => ?_
  · fin_cases i
    exacts [continuous_apply 0, continuous_const, continuous_apply 1]
  · fin_cases i <;> simp
  · have := h2 q
    fin_cases i
    · exact H.boundary ![q 0, t, q 1] 0 (by simpa using hi)
    · simp at hi
      omega

end IsGraphStratification

end Slice

end CategoryTheory
