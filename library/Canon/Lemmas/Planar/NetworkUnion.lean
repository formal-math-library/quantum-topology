import Canon.Skein.Planar.Tangle

/-!
# Two planar networks side by side

Two planar networks with boxes, curves and positive regions in the two sides of a vertical line
together form a planar network.

## Main definitions

* `PlanarAlgebra.CurveSystem.besides`: two curve systems in the two half planes, as one.
* `PlanarAlgebra.PlanarNetwork.besides`: two networks in the two half planes, as one.
* `PlanarAlgebra.LabelledPlanarNetwork.besides`: the same with the labels of both.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace PlanarAlgebra

variable {r : ℝ}

/-- The points on the left of the vertical line at `r`. -/
def leftSide (r : ℝ) : Set ℂ := {z | z.re < r}

/-- The points on the right of the vertical line at `r`. -/
def rightSide (r : ℝ) : Set ℂ := {z | r < z.re}

/-- The two sides of a line do not meet. -/
theorem disjoint_sides (r : ℝ) : Disjoint (leftSide r) (rightSide r) :=
  Set.disjoint_left.2 fun z (h : z.re < r) (h' : r < z.re) => lt_asymm h h'

/-- The curves of two systems in the two sides of a line, as one system. -/
def CurveSystem.besides (C D : CurveSystem) (hC : C.support ⊆ leftSide r)
    (hD : D.support ⊆ rightSide r) : CurveSystem where
  m := C.m + D.m
  l := C.l + D.l
  curve := Sum.elim (Fin.addCases (fun a => C.curve (.inl a)) fun a => D.curve (.inl a))
    (Fin.addCases (fun a => C.curve (.inr a)) fun a => D.curve (.inr a))
  smooth := by
    rintro (a | a) <;> refine Fin.addCases ?_ ?_ a <;> intro i <;> simp [C.smooth, D.smooth]
  regular := by
    rintro (a | a) <;> refine Fin.addCases ?_ ?_ a <;> intro i t <;> simp [C.regular, D.regular]
  injOn_arc a := by
    refine Fin.addCases ?_ ?_ a <;> intro i <;> simp [C.injOn_arc, D.injOn_arc]
  periodic a := by
    refine Fin.addCases ?_ ?_ a <;> intro i
    · simpa using C.periodic i
    · simpa using D.periodic i
  injOn_loop a := by
    refine Fin.addCases ?_ ?_ a <;> intro i <;> simp [C.injOn_loop, D.injOn_loop]
  disjoint := by
    have hs : ∀ (E : CurveSystem) (s : Fin E.m ⊕ Fin E.l), E.curve s '' Icc 0 1 ⊆ E.support :=
      fun E s => subset_iUnion (fun s => E.curve s '' Icc 0 1) s
    have hCD : ∀ s s', Disjoint (C.curve s '' Icc 0 1) (D.curve s' '' Icc 0 1) := fun s s' =>
      (disjoint_sides r).mono ((hs C s).trans hC) ((hs D s').trans hD)
    rintro (a | a) (b | b) <;> revert a b <;> intro a b <;>
      refine Fin.addCases ?_ ?_ a <;> refine Fin.addCases ?_ ?_ b <;>
      intro i j h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.addCases_left, Fin.addCases_right]
    all_goals first
      | exact hCD _ _
      | exact (hCD _ _).symm
      | (refine C.disjoint ?_; intro e; apply h; cases e <;> rfl)
      | (refine D.disjoint ?_; intro e; apply h; cases e <;> rfl)

variable {C D : CurveSystem} {hC : C.support ⊆ leftSide r} {hD : D.support ⊆ rightSide r}

/-- The joint system covers what the two systems cover. -/
theorem CurveSystem.support_besides :
    (C.besides D hC hD).support = C.support ∪ D.support := by
  ext z
  simp only [CurveSystem.support, mem_union, mem_iUnion]
  constructor
  · rintro ⟨a | a, ha⟩ <;> revert ha <;> refine Fin.addCases ?_ ?_ a <;> intro i ha
    · exact Or.inl ⟨.inl i, by simpa [CurveSystem.besides] using ha⟩
    · exact Or.inr ⟨.inl i, by simpa [CurveSystem.besides] using ha⟩
    · exact Or.inl ⟨.inr i, by simpa [CurveSystem.besides] using ha⟩
    · exact Or.inr ⟨.inr i, by simpa [CurveSystem.besides] using ha⟩
  · rintro (⟨s | s, hs⟩ | ⟨s | s, hs⟩)
    · exact ⟨.inl (Fin.castAdd _ s), by simpa [CurveSystem.besides] using hs⟩
    · exact ⟨.inr (Fin.castAdd _ s), by simpa [CurveSystem.besides] using hs⟩
    · exact ⟨.inl (Fin.natAdd _ s), by simpa [CurveSystem.besides] using hs⟩
    · exact ⟨.inr (Fin.natAdd _ s), by simpa [CurveSystem.besides] using hs⟩

/-- An end of an arc of the left system is an end of the joint system. -/
theorem CurveSystem.endpoint_besides_left (a : Fin C.m) (b : Bool) :
    (C.besides D hC hD).endpoint (Fin.castAdd D.m a, b) = C.endpoint (a, b) := by
  simp [CurveSystem.endpoint, CurveSystem.besides]

/-- An end of an arc of the right system is an end of the joint system. -/
theorem CurveSystem.endpoint_besides_right (a : Fin D.m) (b : Bool) :
    (C.besides D hC hD).endpoint (Fin.natAdd C.m a, b) = D.endpoint (a, b) := by
  simp [CurveSystem.endpoint, CurveSystem.besides]

/-- The ends of the joint system are those of both. -/
theorem CurveSystem.range_endpoint_besides :
    range (C.besides D hC hD).endpoint = range C.endpoint ∪ range D.endpoint := by
  ext z
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    revert a
    refine fun a => Fin.addCases ?_ ?_ a <;> intro i
    · exact Or.inl ⟨(i, b), (endpoint_besides_left i b).symm⟩
    · exact Or.inr ⟨(i, b), (endpoint_besides_right i b).symm⟩
  · rintro (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · exact ⟨(Fin.castAdd _ a, b), endpoint_besides_left a b⟩
    · exact ⟨(Fin.natAdd _ a, b), endpoint_besides_right a b⟩

/-- Two networks in the two sides of a line, with their positive regions there. -/
structure PlanarNetwork.Apart (N M : PlanarNetwork) (r : ℝ) : Prop where
  /-- The curves of the first network are on the left. -/
  left_curves : N.curves.support ⊆ leftSide r
  /-- The boxes of the first network are on the left. -/
  left_boxes : boxUnion N.size N.chart ⊆ leftSide r
  /-- The curves of the second network are on the right. -/
  right_curves : M.curves.support ⊆ rightSide r
  /-- The boxes of the second network are on the right. -/
  right_boxes : boxUnion M.size M.chart ⊆ rightSide r
  /-- The first network has a coherent orientation with its positive regions on the left. -/
  left_coherent : ∃ P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ P ⊆ leftSide r
  /-- The second network has a coherent orientation with its positive regions on the right. -/
  right_coherent : ∃ P, M.curves.IsCoherent (boxUnion M.size M.chart) P ∧ P ⊆ rightSide r

/-- The union of the boxes of two families is the union of both. -/
theorem boxUnion_append {b b' : ℕ} (s : Fin b → ℕ) (s' : Fin b' → ℕ) (c : Fin b → ℂ ≃ₜ ℂ)
    (c' : Fin b' → ℂ ≃ₜ ℂ) :
    boxUnion (Fin.addCases s s') (Fin.addCases c c') = boxUnion s c ∪ boxUnion s' c' := by
  ext z
  simp only [boxUnion, mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases ?_ ?_ i <;> intro j hj
    · exact Or.inl ⟨j, by simpa using hj⟩
    · exact Or.inr ⟨j, by simpa using hj⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd _ j, by simpa using hj⟩
    · exact ⟨Fin.natAdd _ j, by simpa using hj⟩

/-- A marked point of a standard box lies in the box. -/
theorem standardBoxMark_mem (k : ℕ) (i : Fin (2 * k)) : standardBoxMark k i ∈ standardBox k := by
  have hi := i.isLt
  unfold standardBoxMark
  split_ifs with hlt
  · have h : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    exact ⟨⟨by positivity, by show ((i : ℕ) : ℝ) + 1 ≤ _; linarith⟩, ⟨zero_le_one, le_rfl⟩⟩
  · have h : (((2 * k - i : ℕ)) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 2 * k - (i : ℕ) ≤ k)
    exact ⟨⟨Nat.cast_nonneg _, by show (((2 * k - i : ℕ)) : ℝ) ≤ _; linarith⟩,
      ⟨le_rfl, zero_le_one⟩⟩

/-- The ends of the arcs are in the support. -/
theorem CurveSystem.endpoint_mem_support (C : CurveSystem) (x : Fin C.m × Bool) :
    C.endpoint x ∈ C.support :=
  mem_iUnion.2 ⟨.inl x.1, bif x.2 then 1 else 0, by cases x.2 <;> simp, rfl⟩

/-- The marked points of a network lie in its boxes. -/
theorem PlanarNetwork.mark_mem_boxes (N : PlanarNetwork) (i : Fin N.b)
    (j : Fin (2 * N.size i)) :
    N.chart i (standardBoxMark _ j) ∈ boxUnion N.size N.chart :=
  mem_iUnion.2 ⟨i, mem_image_of_mem _ (standardBoxMark_mem _ j)⟩

/-- The marked points of a box do not depend on how its size is written. -/
theorem mark_congr {k k' : ℕ} (e : k' = k) {φ φ' : ℂ ≃ₜ ℂ} (eφ : φ' = φ) (j : Fin (2 * k')) :
    ∃ j' : Fin (2 * k), (j' : ℕ) = j ∧ φ' (standardBoxMark k' j) = φ (standardBoxMark k j') := by
  subst e eφ
  exact ⟨j, rfl, rfl⟩

/-- A marked point of a box of the first of two networks, seen among the boxes of both. -/
theorem PlanarNetwork.mark_append_left (N M : PlanarNetwork) (i : Fin N.b)
    (j : Fin (2 * Fin.addCases (motive := fun _ => ℕ) N.size M.size (Fin.castAdd M.b i))) :
    ∃ j' : Fin (2 * N.size i), (j' : ℕ) = j ∧
      Fin.addCases (motive := fun _ => ℂ ≃ₜ ℂ) N.chart M.chart (Fin.castAdd M.b i)
        (standardBoxMark _ j) = N.chart i (standardBoxMark _ j') :=
  mark_congr (Fin.addCases_left i) (Fin.addCases_left i) j

/-- A marked point of a box of the second of two networks, seen among the boxes of both. -/
theorem PlanarNetwork.mark_append_right (N M : PlanarNetwork) (i : Fin M.b)
    (j : Fin (2 * Fin.addCases (motive := fun _ => ℕ) N.size M.size (Fin.natAdd N.b i))) :
    ∃ j' : Fin (2 * M.size i), (j' : ℕ) = j ∧
      Fin.addCases (motive := fun _ => ℂ ≃ₜ ℂ) N.chart M.chart (Fin.natAdd N.b i)
        (standardBoxMark _ j) = M.chart i (standardBoxMark _ j') :=
  mark_congr (Fin.addCases_right i) (Fin.addCases_right i) j

/-- Coherence beside a second closed picture on the other side. -/
theorem CurveSystem.IsCoherent.beside {C : CurveSystem} {B P U V K P' : Set ℂ}
    (h : C.IsCoherent B P) (hU : IsOpen U) (hUV : Disjoint U V) (hC : C.support ⊆ U)
    (hP : P ⊆ U) (hK : K ⊆ V) (hP' : P' ⊆ V) :
    P ⊆ (C.support ∪ B ∪ K)ᶜ ∧
      (∀ x ∈ P, connectedComponentIn (C.support ∪ B ∪ K)ᶜ x ⊆ P) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, C.curve s t ∉ range C.endpoint →
        ∀ᶠ r : ℝ in 𝓝[>] 0, C.curve s t + r * Complex.I * deriv (C.curve s) t ∈ P ∧
          C.curve s t - r * Complex.I * deriv (C.curve s) t ∈
            (C.support ∪ B ∪ K)ᶜ \ (P ∪ P') := by
  refine ⟨fun x hx hxK => ?_, fun x hx => ?_, fun s t ht hne => ?_⟩
  · rcases hxK with hxK | hxK
    · exact h.1 hx hxK
    · exact Set.disjoint_left.1 hUV (hP hx) (hK hxK)
  · exact (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left)).trans
      (h.2.1 x hx)
  · have hpt : C.curve s t ∈ U :=
      hC (mem_iUnion.2 ⟨s, mem_image_of_mem _ ht⟩)
    have hcont : ContinuousAt
        (fun r : ℝ => C.curve s t - r * Complex.I * deriv (C.curve s) t) 0 := by fun_prop
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        C.curve s t - r * Complex.I * deriv (C.curve s) t ∈ U :=
      (hcont.eventually (hU.mem_nhds (by simpa using hpt))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h.2.2 s t ht hne, hev] with ρ hρ hρU
    refine ⟨hρ.1, ?_, ?_⟩
    · rintro (hK' | hK')
      · exact hρ.2.1 hK'
      · exact Set.disjoint_left.1 hUV hρU (hK hK')
    · rintro (hP'' | hP'')
      · exact hρ.2.2 hP''
      · exact Set.disjoint_left.1 hUV hρU (hP' hP'')

/-- Two networks in the two sides of a line, as one network. -/
def PlanarNetwork.besides (N M : PlanarNetwork) {r : ℝ} (h : N.Apart M r) : PlanarNetwork where
  b := N.b + M.b
  size := Fin.addCases N.size M.size
  chart := Fin.addCases N.chart M.chart
  chart_diffeo i := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [N.chart_diffeo, M.chart_diffeo]
  disjoint := by
    have hd : ∀ i j, Disjoint (N.chart i '' standardBox (N.size i))
        (M.chart j '' standardBox (M.size j)) := fun i j =>
      (disjoint_sides r).mono
        ((subset_iUnion (fun i => N.chart i '' standardBox (N.size i)) i).trans h.left_boxes)
        ((subset_iUnion (fun i => M.chart i '' standardBox (M.size i)) j).trans h.right_boxes)
    intro i j
    refine Fin.addCases ?_ ?_ i <;> refine Fin.addCases ?_ ?_ j <;> intro a b hab <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact N.disjoint fun e => hab (by rw [e])
    · exact hd _ _
    · exact (hd _ _).symm
    · exact M.disjoint fun e => hab (by rw [e])
  curves := N.curves.besides M.curves h.left_curves h.right_curves
  interior := by
    rw [CurveSystem.support_besides, CurveSystem.range_endpoint_besides, boxUnion_append,
      Set.disjoint_left]
    rintro z ⟨hz, hne⟩ hB
    rcases hz with hz | hz <;> rcases hB with hB | hB
    · exact Set.disjoint_left.1 N.interior ⟨hz, fun e => hne (Or.inl e)⟩ hB
    · exact Set.disjoint_left.1 (disjoint_sides r) (h.left_curves hz) (h.right_boxes hB)
    · exact Set.disjoint_left.1 (disjoint_sides r) (h.left_boxes hB) (h.right_curves hz)
    · exact Set.disjoint_left.1 M.interior ⟨hz, fun e => hne (Or.inr e)⟩ hB
  transversal := by
    rintro ⟨a, b⟩ i
    refine Fin.addCases ?_ ?_ i <;> refine Fin.addCases ?_ ?_ a <;> intro a' i' j he
    · obtain ⟨j', -, hj⟩ := N.mark_append_left M i' j
      rw [hj, CurveSystem.endpoint_besides_left] at he
      simpa [CurveSystem.besides, CurveSystem.endpoint] using N.transversal (a', b) i' j' he
    · obtain ⟨j', -, hj⟩ := N.mark_append_left M i' j
      rw [hj, CurveSystem.endpoint_besides_right] at he
      exact absurd (h.left_boxes (N.mark_mem_boxes i' j')) (fun hL =>
        Set.disjoint_left.1 (disjoint_sides r) hL
          (he ▸ h.right_curves (M.curves.endpoint_mem_support (a', b))))
    · obtain ⟨j', -, hj⟩ := N.mark_append_right M i' j
      rw [hj, CurveSystem.endpoint_besides_left] at he
      exact absurd (h.right_boxes (M.mark_mem_boxes i' j')) (fun hR =>
        Set.disjoint_left.1 (disjoint_sides r)
          (he ▸ h.left_curves (N.curves.endpoint_mem_support (a', b))) hR)
    · obtain ⟨j', -, hj⟩ := N.mark_append_right M i' j
      rw [hj, CurveSystem.endpoint_besides_right] at he
      simpa [CurveSystem.besides, CurveSystem.endpoint] using M.transversal (a', b) i' j' he
  ends := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ -
      refine Fin.addCases ?_ ?_ a <;> intro a'
      · obtain ⟨i, j, hj⟩ := N.ends.mapsTo (mem_univ (a', b))
        obtain ⟨j', -, hj'⟩ := mark_congr
          (Fin.addCases_left (motive := fun _ => ℕ) (right := M.size) i).symm
          (Fin.addCases_left (motive := fun _ => ℂ ≃ₜ ℂ) (right := M.chart) i).symm j
        exact ⟨Fin.castAdd _ i, j',
          hj'.symm.trans (hj.trans (CurveSystem.endpoint_besides_left a' b).symm)⟩
      · obtain ⟨i, j, hj⟩ := M.ends.mapsTo (mem_univ (a', b))
        obtain ⟨j', -, hj'⟩ := mark_congr
          (Fin.addCases_right (motive := fun _ => ℕ) (left := N.size) i).symm
          (Fin.addCases_right (motive := fun _ => ℂ ≃ₜ ℂ) (left := N.chart) i).symm j
        exact ⟨Fin.natAdd _ i, j',
          hj'.symm.trans (hj.trans (CurveSystem.endpoint_besides_right a' b).symm)⟩
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ -
      have hd : ∀ x y, N.curves.endpoint x ≠ M.curves.endpoint y := fun x y e =>
        Set.disjoint_left.1 (disjoint_sides r) (h.left_curves (N.curves.endpoint_mem_support x))
          (e.symm ▸ h.right_curves (M.curves.endpoint_mem_support y))
      refine Fin.addCases ?_ ?_ a <;> refine Fin.addCases ?_ ?_ a' <;> intro i j he <;>
        simp only [CurveSystem.endpoint_besides_left, CurveSystem.endpoint_besides_right] at he
      · cases N.ends.injOn (mem_univ _) (mem_univ _) he
        rfl
      · exact absurd he (hd _ _)
      · exact absurd he.symm (hd _ _)
      · cases M.ends.injOn (mem_univ _) (mem_univ _) he
        rfl
    · rintro _ ⟨i, j, rfl⟩
      revert j
      refine Fin.addCases ?_ ?_ i <;> intro i' j
      · obtain ⟨j', -, hj⟩ := N.mark_append_left M i' j
        obtain ⟨⟨a, b⟩, -, ha⟩ := N.ends.surjOn ⟨i', j', rfl⟩
        exact ⟨(Fin.castAdd _ a, b), mem_univ _,
          ((CurveSystem.endpoint_besides_left a b).trans ha).trans hj.symm⟩
      · obtain ⟨j', -, hj⟩ := N.mark_append_right M i' j
        obtain ⟨⟨a, b⟩, -, ha⟩ := M.ends.surjOn ⟨i', j', rfl⟩
        exact ⟨(Fin.natAdd _ a, b), mem_univ _,
          ((CurveSystem.endpoint_besides_right a b).trans ha).trans hj.symm⟩
  exits := by
    intro a i
    refine Fin.addCases ?_ ?_ i <;> refine Fin.addCases ?_ ?_ a <;> intro a' i' j hev he
    · obtain ⟨j', hv, hj⟩ := N.mark_append_left M i' j
      rw [hj, CurveSystem.endpoint_besides_left] at he
      exact N.exits a' i' j' (hv ▸ hev) he
    · obtain ⟨j', -, hj⟩ := N.mark_append_left M i' j
      rw [hj, CurveSystem.endpoint_besides_right] at he
      exact Set.disjoint_left.1 (disjoint_sides r) (h.left_boxes (N.mark_mem_boxes i' j'))
        (he ▸ h.right_curves (M.curves.endpoint_mem_support (a', true)))
    · obtain ⟨j', -, hj⟩ := N.mark_append_right M i' j
      rw [hj, CurveSystem.endpoint_besides_left] at he
      exact Set.disjoint_left.1 (disjoint_sides r)
        (he ▸ h.left_curves (N.curves.endpoint_mem_support (a', true)))
        (h.right_boxes (M.mark_mem_boxes i' j'))
    · obtain ⟨j', hv, hj⟩ := N.mark_append_right M i' j
      rw [hj, CurveSystem.endpoint_besides_right] at he
      exact M.exits a' i' j' (hv ▸ hev) he
  coherent := by
    obtain ⟨P, hP, hPs⟩ := h.left_coherent
    obtain ⟨Q, hQ, hQs⟩ := h.right_coherent
    have hUo : IsOpen (leftSide r) := isOpen_lt Complex.continuous_re continuous_const
    have hVo : IsOpen (rightSide r) := isOpen_lt continuous_const Complex.continuous_re
    obtain ⟨p₁, p₂, p₃⟩ := hP.beside hUo (disjoint_sides r) h.left_curves hPs
      (union_subset h.right_curves h.right_boxes) hQs
    obtain ⟨q₁, q₂, q₃⟩ := hQ.beside hVo (disjoint_sides r).symm h.right_curves hQs
      (union_subset h.left_curves h.left_boxes) hPs
    have hK : (N.curves.besides M.curves h.left_curves h.right_curves).support ∪
        boxUnion (Fin.addCases N.size M.size) (Fin.addCases N.chart M.chart) =
        N.curves.support ∪ boxUnion N.size N.chart ∪
          (M.curves.support ∪ boxUnion M.size M.chart) := by
      rw [CurveSystem.support_besides, boxUnion_append]
      simp only [union_comm, union_left_comm, union_assoc]
    have hK' := union_comm (N.curves.support ∪ boxUnion N.size N.chart)
      (M.curves.support ∪ boxUnion M.size M.chart)
    refine ⟨P ∪ Q, ?_⟩
    unfold CurveSystem.IsCoherent
    rw [hK]
    refine ⟨union_subset p₁ (hK' ▸ q₁), ?_, ?_⟩
    · rintro x (hx | hx)
      · exact (p₂ x hx).trans subset_union_left
      · exact hK' ▸ (q₂ x hx).trans subset_union_right
    · intro s t ht hne
      rw [CurveSystem.range_endpoint_besides] at hne
      rcases s with a | a <;> revert hne <;> refine Fin.addCases ?_ ?_ a <;> intro a' hne <;>
        simp only [CurveSystem.besides, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
          Fin.addCases_right] at hne ⊢
      · filter_upwards [p₃ (.inl a') t ht fun e => hne (Or.inl e)] with ρ hρ
        exact ⟨Or.inl hρ.1, hρ.2⟩
      · filter_upwards [q₃ (.inl a') t ht fun e => hne (Or.inr e)] with ρ hρ
        exact ⟨Or.inr hρ.1, hK'.symm ▸ union_comm Q P ▸ hρ.2⟩
      · filter_upwards [p₃ (.inr a') t ht fun e => hne (Or.inl e)] with ρ hρ
        exact ⟨Or.inl hρ.1, hρ.2⟩
      · filter_upwards [q₃ (.inr a') t ht fun e => hne (Or.inr e)] with ρ hρ
        exact ⟨Or.inr hρ.1, hK'.symm ▸ union_comm Q P ▸ hρ.2⟩

/-- Two labelled networks in the two sides of a line, as one labelled network. -/
def LabelledPlanarNetwork.besides {L : ℕ → Type*} (N M : LabelledPlanarNetwork L) {r : ℝ}
    (h : N.Apart M.toPlanarNetwork r) : LabelledPlanarNetwork L :=
  { N.toPlanarNetwork.besides M.toPlanarNetwork h with
    label := Fin.addCases
      (motive := fun i =>
        Nonempty (L (Fin.addCases (motive := fun _ => ℕ) N.size M.size i)) →
          L (Fin.addCases (motive := fun _ => ℕ) N.size M.size i))
      (fun i hne => cast (congrArg L
          (Fin.addCases_left (motive := fun _ => ℕ) (right := M.size) i).symm)
        (N.label i ((congrArg (fun k => Nonempty (L k))
          (Fin.addCases_left (motive := fun _ => ℕ) (right := M.size) i)).mp hne)))
      (fun i hne => cast (congrArg L
          (Fin.addCases_right (motive := fun _ => ℕ) (left := N.size) i).symm)
        (M.label i ((congrArg (fun k => Nonempty (L k))
          (Fin.addCases_right (motive := fun _ => ℕ) (left := N.size) i)).mp hne))) }

end PlanarAlgebra
