/-
The covering homotopy property over a compact space of parameters.
-/
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval

/-!
# Homotopies of maps of a compact space lift

A map with local transports lifts every homotopy of maps of a compact Hausdorff space, with given
start.  The time is advanced one piece at a time, each piece being cut off by a partition of
unity so that it moves the points inside one open set with a transport.

## Main results

* `HandleCalculus.exists_lift_homotopy_of_compactSpace`: the covering homotopy property.
-/

open Set Filter Topology unitInterval

namespace HandleCalculus

open ContinuousMap

variable {Y P B : Type*} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace B] {π : P → B}

/-- A lift is pushed along a change of the map which is supported where both maps lie in one open
set with a transport. -/
theorem exists_lift_of_eqOn_compl {U : Set B} {T : P → B → P}
    (hT : ContinuousOn (fun z : P × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U})
    (hπT : ∀ q b, π q ∈ U → b ∈ U → π (T q b) = b) (hTπ : ∀ q, π q ∈ U → T q (π q) = q)
    (a b : C(Y, B)) (G : C(Y, P)) (hG : ∀ y, π (G y) = a y) {O V : Set Y} (hO : IsOpen O)
    (hV : IsClosed V) (hVO : V ⊆ O) (hab : ∀ y ∉ V, a y = b y)
    (haU : ∀ y ∈ O, a y ∈ U ∧ b y ∈ U) :
    ∃ G' : C(Y, P), (∀ y, π (G' y) = b y) ∧ ∀ y, a y = b y → G' y = G y := by
  classical
  let f : Y → P := fun y => if y ∈ V then T (G y) (b y) else G y
  have hfO : EqOn f (fun y => T (G y) (b y)) O := fun y hy => by
    by_cases h : y ∈ V
    · exact if_pos h
    · show (if y ∈ V then _ else _) = T (G y) (b y)
      rw [if_neg h, ← hab y h, ← hG y, hTπ _ (hG y ▸ (haU y hy).1)]
  have hTO : ContinuousOn (fun y => T (G y) (b y)) O :=
    hT.comp (G.continuous.prodMk b.continuous).continuousOn fun y hy =>
      ⟨show π (G y) ∈ U from hG y ▸ (haU y hy).1, (haU y hy).2⟩
  have hf : Continuous f := continuous_iff_continuousAt.2 fun y => by
    by_cases h : y ∈ V
    · exact ((hTO.congr hfO).continuousAt (hO.mem_nhds (hVO h)))
    · exact G.continuous.continuousAt.congr
        (eventually_of_mem (hV.isOpen_compl.mem_nhds h) fun z hz => (if_neg hz).symm)
  refine ⟨⟨f, hf⟩, fun y => ?_, fun y hy => ?_⟩
  · show π (if y ∈ V then _ else _) = _
    split_ifs with h
    · exact hπT _ _ (hG y ▸ (haU y (hVO h)).1) (haU y (hVO h)).2
    · exact (hG y).trans (hab y h)
  · show (if y ∈ V then _ else _) = _
    split_ifs with h
    · rw [← hy, ← hG y, hTπ _ (hG y ▸ (haU y (hVO h)).1)]
    · rfl

/-- **Covering homotopy.**  A map with local transports lifts a homotopy of maps of a compact
Hausdorff space with a given lift at the start. -/
theorem exists_lift_homotopy_of_compactSpace [CompactSpace Y] [T2Space Y]
    (hπ : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : P → B → P,
      ContinuousOn (fun z : P × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', π q ∈ U → b' ∈ U → π (T q b') = b') ∧ ∀ q, π q ∈ U → T q (π q) = q)
    (h : C(Y × I, B)) (f₀ : C(Y, P)) (hf₀ : ∀ y, π (f₀ y) = h (y, 0)) :
    ∃ H : C(Y × I, P), (∀ y, H (y, 0) = f₀ y) ∧ ∀ z, π (H z) = h z := by
  classical
  choose U hUo hbU T hT hπT hTπ using hπ
  let h' : C(Y × ℝ, B) := ⟨fun x => h (x.1, projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  -- finitely many boxes, each of which goes into one of the open sets
  have hbox : ∀ x : Y × ℝ, ∃ O : Set Y, IsOpen O ∧ x.1 ∈ O ∧ ∃ ε > (0 : ℝ),
      ∀ y ∈ O, ∀ t, dist t x.2 < 2 * ε → h' (y, t) ∈ U (h' x) := fun x => by
    obtain ⟨O, J, hO, hJ, hx, hxJ, hsub⟩ :=
      isOpen_prod_iff.1 ((hUo (h' x)).preimage h'.continuous) x.1 x.2 (hbU (h' x))
    obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ x.2 hxJ
    exact ⟨O, hO, hx, ε / 2, by positivity, fun y hy t ht =>
      hsub ⟨hy, hεJ (by simpa [mul_div_cancel₀] using ht)⟩⟩
  choose O hO hxO ε hε hOU using hbox
  obtain ⟨s, hs⟩ :=
    (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).elim_finite_subcover
    (fun x : Y × ℝ => O x ×ˢ Metric.ball x.2 (ε x))
    (fun x => (hO x).prod Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, hxO x, Metric.mem_ball_self (hε x)⟩
  obtain ⟨n, hn, hδ⟩ : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, (1 : ℝ) / n < ε x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ x ∈ s, 1 / ε x)
    refine ⟨n + 1, by omega, fun x hx => ?_⟩
    have h1 : 1 / ε x ≤ ∑ x ∈ s, 1 / ε x :=
      Finset.single_le_sum (f := fun x => 1 / ε x) (fun z _ => (one_div_pos.2 (hε z)).le) hx
    rw [one_div_lt (by positivity) (hε x)]
    push_cast
    linarith
  -- for every step of the time a partition of the parameters
  have hpart : ∀ i : ℕ, ∃ ρ : PartitionOfUnity ↥s Y univ, i < n →
      ρ.IsSubordinate fun x => O x.1 ∩ {_y | dist ((i : ℝ) / n) x.1.2 < ε x.1} := fun i => by
    have hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ∃ x : ↥s, y ∈ O x.1 ∧ dist t x.1.2 < ε x.1 :=
      fun t ht y => by
        obtain ⟨x, hx, hy, hxt⟩ := mem_iUnion₂.1 (hs (mk_mem_prod (mem_univ y) ht))
        exact ⟨⟨x, hx⟩, hy, hxt⟩
    by_cases hi : i < n
    · have hi1 : ((i : ℝ) / n) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi.le) (by positivity)⟩
      obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
        (fun x : ↥s => O x.1 ∩ {_y | dist ((i : ℝ) / n) x.1.2 < ε x.1})
        (fun x => (hO x.1).inter isOpen_const) fun y _ => mem_iUnion.2 (hcover _ hi1 y)
      exact ⟨ρ, fun _ => hρ⟩
    · obtain ⟨ρ, -⟩ := PartitionOfUnity.exists_isSubordinate (X := Y) isClosed_univ
        (fun _ : ↥s => (univ : Set Y)) (fun _ => isOpen_univ) fun y _ =>
          mem_iUnion.2 ⟨(hcover 0 (left_mem_Icc.2 zero_le_one) y).choose, trivial⟩
      exact ⟨ρ, fun hi' => absurd hi' hi⟩
  choose ρ hρ using hpart
  -- the time reached at a point after a step
  let S : ℕ → Finset ↥s → C(Y, ℝ) := fun i u => ∑ x ∈ u, ρ i x
  have hS : ∀ i u y, 0 ≤ S i u y ∧ S i u y ≤ 1 := fun i u y => by
    have h1 : ∑ x, ρ i x y = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact (ρ i).sum_eq_one (mem_univ y)
    simp only [S, coe_sum, Finset.sum_apply]
    exact ⟨Finset.sum_nonneg fun x _ => (ρ i).nonneg x y, (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ u) fun x _ _ => (ρ i).nonneg x y).trans h1.le⟩
  let τ : ℕ → Finset ↥s → C(Y × I, ℝ) := fun i u =>
    ⟨fun z => min (z.2 : ℝ) (((i : ℝ) + S i u z.1) / n), by fun_prop⟩
  let Lifts : ℕ → Finset ↥s → Prop := fun i u =>
    ∃ G : C(Y × I, P), (∀ y, G (y, 0) = f₀ y) ∧ ∀ z, π (G z) = h' (z.1, τ i u z)
  have hstep : ∀ i < n, ∀ u x, x ∉ u → Lifts i u → Lifts i (insert x u) := by
    rintro i hi u x hx ⟨G, hG0, hG⟩
    have hτ0 : ∀ v y, τ i v (y, 0) = 0 := fun v y =>
      min_eq_left (by have := (hS i v y).1; positivity)
    by_cases hd : dist ((i : ℝ) / n) x.1.2 < ε x.1
    swap
    · have hρ0 : ∀ y, ρ i x y = 0 := fun y => image_eq_zero_of_notMem_tsupport fun hy =>
        hd (hρ i hi x hy).2
      refine ⟨G, hG0, fun z => (hG z).trans ?_⟩
      simp [τ, S, Finset.sum_insert hx, hρ0]
    let V : Set (Y × I) := tsupport (ρ i x) ×ˢ {t : I | (i : ℝ) / n ≤ t}
    let O' : Set (Y × I) := O x.1 ×ˢ {t : I | (i : ℝ) / n - 1 / n < t}
    have hO' : IsOpen O' :=
      (hO x.1).prod (isOpen_lt continuous_const continuous_subtype_val)
    have hV : IsClosed V :=
      (isClosed_tsupport _).prod (isClosed_le continuous_const continuous_subtype_val)
    have h1n : (0 : ℝ) < 1 / n := by positivity
    have hmem : ∀ v, ∀ z ∈ O', h' (z.1, τ i v z) ∈ U (h' x.1) := fun v z hz => by
      refine hOU x.1 z.1 hz.1 _ ?_
      have h1 : τ i v z ≤ (i : ℝ) / n + 1 / n := by
        rw [← add_div]
        exact (min_le_right _ _).trans
          (div_le_div_of_nonneg_right (by linarith [(hS i v z.1).2]) (by positivity))
      have h2 : (i : ℝ) / n - 1 / n < τ i v z := by
        refine lt_min hz.2 ((sub_lt_self _ h1n).trans_le ?_)
        exact div_le_div_of_nonneg_right (by linarith [(hS i v z.1).1]) (by positivity)
      have h3 := hδ x.1 x.2
      rw [Real.dist_eq, abs_lt] at hd ⊢
      constructor <;> linarith
    have hab : ∀ z ∉ V, h' (z.1, τ i u z) = h' (z.1, τ i (insert x u) z) := fun z hz => by
      by_cases hy : z.1 ∈ tsupport (ρ i x)
      · have ht : (z.2 : ℝ) < (i : ℝ) / n := lt_of_not_ge fun h => hz ⟨hy, h⟩
        have hz2 : ∀ v, τ i v z = z.2 := fun v => min_eq_left (ht.le.trans
          (div_le_div_of_nonneg_right (by linarith [(hS i v z.1).1]) (by positivity)))
        rw [hz2, hz2]
      · simp [τ, S, Finset.sum_insert hx, image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨G', hG', hGG'⟩ := exists_lift_of_eqOn_compl (hT (h' x.1)) (hπT (h' x.1)) (hTπ (h' x.1))
      ⟨fun z => h' (z.1, τ i u z), by fun_prop⟩
      ⟨fun z => h' (z.1, τ i (insert x u) z), by fun_prop⟩ G hG hO' hV
      (fun z hz => ⟨(hρ i hi x hz.1).1, by
        show (i : ℝ) / n - 1 / n < z.2
        have : (i : ℝ) / n ≤ z.2 := hz.2
        linarith⟩)
      hab fun z hz => ⟨hmem u z hz, hmem _ z hz⟩
    refine ⟨G', fun y => ?_, hG'⟩
    rw [hGG' (y, 0) (by simp [hτ0]), hG0]
  have hall : ∀ i ≤ n, Lifts i ∅ := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨f₀.comp ⟨Prod.fst, continuous_fst⟩, fun y => rfl, fun z => ?_⟩
      show π (f₀ z.1) = h (z.1, _)
      simp [τ, S, hf₀, z.2.2.1]
    | succ i ih =>
      have hfull : ∀ u, Lifts i u := fun u => by
        induction u using Finset.induction with
        | empty => exact ih (by omega)
        | insert x u hx hu => exact hstep i (by omega) u x hx hu
      obtain ⟨G, hG0, hG⟩ := hfull Finset.univ
      refine ⟨G, hG0, fun z => (hG z).trans (congrArg h' (Prod.ext rfl ?_))⟩
      have h1 : ∑ x, ρ i x z.1 = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact (ρ i).sum_eq_one (mem_univ _)
      simp [τ, S, -Finset.univ_eq_attach, h1]
  obtain ⟨G, hG0, hG⟩ := hall n le_rfl
  refine ⟨G, hG0, fun z => (hG z).trans ?_⟩
  show h (z.1, _) = h z
  simp [τ, S, hn.ne', min_eq_left z.2.2.2]

end HandleCalculus
