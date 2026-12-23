/-
The boundary of the 4-simplex as a charged D-triangulation.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.Sphere

/-!
# A D-triangulation with five vertices and ten faces

The boundary of the 4-simplex with the pentagon `0 1 2 3 4` as link, the increasing order as
branching, the coboundary of the translations by the labels as cocycle and the charge `1` on the
edges `v₀v₂`, `v₁v₃` of every tetrahedron: five vertices and ten faces.

## Main definitions

* `SpineCalculus.Pentachoron.dTriangulation`: the charged D-triangulation.
* `SpineCalculus.Pentachoron.withCharge`: the same with another charge.
* `SpineCalculus.Pentachoron.chargedTriangulation`: the same with the charge `movedCharge`.
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus.Pentachoron

open DoubledSphere (S3)

/-- The charge: `1` on the edges `v₀v₂` and `v₁v₃`, `0` on the others. -/
def charge (_t : Fin 5) (s : TetEdge) : ℤ :=
  if s.1 = {0, 2} ∨ s.1 = {1, 3} then 1 else 0

/-- The five sides of the pentagon, by the labels of their ends. -/
def pentagon : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}}

/-- The edges of the pentagon. -/
def cycleEdges : Set tri.Edge :=
  {e | ∃ (t : Fin 5) (s : TetEdge), edgeLabels t s ∈ pentagon ∧ e = tri.edge t s}

theorem edge_mem_cycleEdges_iff (t : Fin 5) (s : TetEdge) :
    tri.edge t s ∈ cycleEdges ↔ edgeLabels t s ∈ pentagon :=
  ⟨fun ⟨_, _, h, he⟩ => edge_eq_iff.1 he ▸ h, fun h => ⟨t, s, h, rfl⟩⟩

/-- The link: the union of the five edges of the pentagon. -/
def link : Set S3 :=
  {p | ∃ (t : Fin 5) (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2),
    tri.edge t ⟨{a, b}, hab⟩ ∈ cycleEdges ∧ p ∈ Set.range (edgePath tri not_ideal t a b)}

theorem exists_pentagon_neighbour : ∀ (t : Fin 5) (a : Fin 4), ∃ b : Fin 4,
    ∃ h : ({a, b} : Finset (Fin 4)).card = 2, edgeLabels t ⟨{a, b}, h⟩ ∈ pentagon := by
  decide

theorem corner_mem_link (t : Fin 5) (a : Fin 4) : corner tri not_ideal t a ∈ link := by
  obtain ⟨b, h, hb⟩ := exists_pentagon_neighbour t a
  exact ⟨t, a, b, h, (edge_mem_cycleEdges_iff t _).2 hb, 0, (edgePath tri not_ideal t a b).source⟩

theorem isBranching : IsBranching tri fun _ => 1 := by
  have key : ∀ (f : Pair) (b c : Fin 4), b ≠ (side (f, false)).2 → c ≠ (side (f, false)).2 →
      (perm f b < perm f c ↔ b < c) := by decide
  exact key

/-- Around an edge of the pentagon the charges have the sum `0`, around another the sum `2`. -/
theorem sum_charge_labels : ∀ (t : Fin 5) (s : TetEdge),
    (∑ x ∈ Finset.univ.filter (fun x : Fin 5 × TetEdge => edgeLabels x.1 x.2 = edgeLabels t s),
      charge x.1 x.2) = if edgeLabels t s ∈ pentagon then 0 else 2 := by
  decide +kernel

/-- The charge is odd exactly at two sides with places of one parity. -/
theorem parity_charge (e l : Fin 4) (s : TetEdge) (hne : e ≠ l) (he : e ∉ s.1) (hl : l ∉ s.1)
    (t : Fin 5) : (charge t s : ZMod 2) = 1 + (e.1 : ZMod 2) + (l.1 : ZMod 2) := by
  revert e l s; revert t; decide

/-- The two sides of a face have labels and places of different parity. -/
theorem parity_side : ∀ (f : Pair) (b : Bool),
    ((side (f, b)).1.1 : ZMod 2) + ((side (f, b)).2.1 : ZMod 2) +
      (((side (f, !b)).1.1 : ZMod 2) + ((side (f, !b)).2.1 : ZMod 2)) = 1 := by
  decide

/-- A charge of the parity of the first one, with the same sums at the vertices of every
tetrahedron and around every edge, is an integral charge. -/
theorem isIntegralCharge_of {c : Fin 5 → TetEdge → ℤ}
    (hopp : ∀ (t : Fin 5) (s s' : TetEdge), Disjoint s.1 s'.1 → c t s = c t s')
    (hvert : ∀ (t : Fin 5) (a : Fin 4),
      ∑ s ∈ Finset.univ.filter (fun s : TetEdge => a ∈ s.1), c t s = 1)
    (hedge : ∀ (t : Fin 5) (s : TetEdge),
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 × TetEdge => edgeLabels x.1 x.2 = edgeLabels t s),
        c x.1 x.2) = if edgeLabels t s ∈ pentagon then 0 else 2)
    (hparity : ∀ t s, (c t s : ZMod 2) = (charge t s : ZMod 2)) :
    IsIntegralCharge tri cycleEdges c := by
  classical
  refine ⟨hopp, hvert, fun e => ?_, ?_⟩
  · obtain ⟨⟨t₀, s₀⟩, rfl⟩ := Quot.exists_rep e
    rw [show (∑ x ∈ Finset.univ.filter (fun x : tri.Tet × TetEdge => tri.edge x.1 x.2 =
      Quot.mk tri.EdgeStep (t₀, s₀)), c x.1 x.2) = ∑ x ∈ Finset.univ.filter
      (fun x : Fin 5 × TetEdge => edgeLabels x.1 x.2 = edgeLabels t₀ s₀), c x.1 x.2 from
      Finset.sum_congr (Finset.ext fun x => by
        rw [Finset.mem_filter]
        refine ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, edge_eq_iff.1 h.2⟩,
          fun h => ⟨Finset.mem_univ _, edge_eq_iff.2 (Finset.mem_filter.1 h).2⟩⟩) fun _ _ => rfl]
    exact (hedge t₀ s₀).trans (if_congr (edge_mem_cycleEdges_iff t₀ s₀).symm rfl rfl)
  · intro m _ tet enter leave s hloop hs
    have hstep : ∀ i, ((tet i : Fin 5).1 : ZMod 2) + ((leave i).1 : ZMod 2) +
        (((tet (i + 1) : Fin 5).1 : ZMod 2) + ((enter (i + 1)).1 : ZMod 2)) = 1 := fun i => by
      obtain ⟨-, f, b, h1, h2⟩ := hloop i
      have := parity_side f b
      rw [show side (f, b) = (tet i, leave i) from h1,
        show side (f, !b) = (tet (i + 1), enter (i + 1)) from h2] at this
      exact this
    have hshift : ∀ g : Fin m → ZMod 2, ∑ i, g (i + 1) = ∑ i, g i := fun g =>
      Equiv.sum_comp (Equiv.addRight (1 : Fin m)) g
    have hsum : ((∑ i, c (tet i) (s i) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl fun i _ =>
        (hparity _ _).trans (parity_charge _ _ _ (hloop i).1 (hs i).1 (hs i).2 (tet i))]
      have h := Fintype.sum_congr _ _ hstep
      simp only [Finset.sum_add_distrib] at h ⊢
      rw [hshift fun i => ((tet i : Fin 5).1 : ZMod 2),
        hshift fun i => ((enter i).1 : ZMod 2)] at h
      linear_combination h + CharTwo.add_self_eq_zero (∑ _i : Fin m, (1 : ZMod 2)) -
        CharTwo.add_self_eq_zero (∑ i, ((tet i : Fin 5).1 : ZMod 2))
    exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hsum)

theorem isIntegralCharge : IsIntegralCharge tri cycleEdges charge :=
  isIntegralCharge_of (by decide) (by decide) sum_charge_labels fun _ _ => rfl

/-- The translation by the label of a vertex, as an element of `SL(2, ℂ)`. -/
def shift (a : Fin 5) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, ((a : ℕ) : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The cocycle: the coboundary of the translations. -/
def cocycle (t : Fin 5) (a b : Fin 4) : PSL2 :=
  (QuotientGroup.mk (shift (t.succAbove a)) : PSL2)⁻¹ * QuotientGroup.mk (shift (t.succAbove b))

theorem isCocycle : IsCocycle tri cocycle := by
  refine ⟨fun _ _ _ _ => by simp [cocycle, mul_assoc], fun f a b ha hb => ?_⟩
  change cocycle (side (f, true)).1 (perm f a) (perm f b) = cocycle (side (f, false)).1 a b
  simp only [cocycle, succAbove_perm f a ha, succAbove_perm f b hb]

open Classical in
/-- The label of a vertex of the sphere. -/
def label (p : S3) : Fin 5 :=
  if h : ∃ (t : Fin 5) (a : Fin 4), p = corner tri not_ideal t a then
    h.choose.succAbove h.choose_spec.choose
  else 0

theorem label_corner (t : Fin 5) (a : Fin 4) :
    label (corner tri not_ideal t a) = t.succAbove a := by
  have h : ∃ (u : Fin 5) (b : Fin 4), corner tri not_ideal t a = corner tri not_ideal u b :=
    ⟨t, a, rfl⟩
  rw [label, dif_pos h]
  exact (corner_eq_iff.1 h.choose_spec.choose_spec).symm

theorem represents {x₀ : S3} : Represents tri not_ideal cocycle
    (1 : FundamentalGroup S3 x₀ →* PSL2) :=
  ⟨fun p _ => QuotientGroup.mk (shift (label p)), fun t a b _ => by
    change (QuotientGroup.mk (shift (label (corner tri not_ideal t b))) : PSL2) =
      QuotientGroup.mk (shift (label (corner tri not_ideal t a))) * cocycle t a b
    rw [label_corner t a, label_corner t b]
    exact (mul_inv_cancel_left _ _).symm, fun _ _ _ => by simp⟩

/-- The lift of a value of the cocycle carries `(0, 1)` to `± (b - a, 1)` for the labels of the
ends. -/
theorem exists_moveVec_cocycle (t : Fin 5) (a b : Fin 4) :
    ∃ r : ℂ, (r = 1 ∨ r = -1) ∧ moveVec (cocycle t a b) ![0, 1] =
      r • ![((t.succAbove b : ℕ) : ℂ) - ((t.succAbove a : ℕ) : ℂ), 1] := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center _)
    ((shift (t.succAbove a))⁻¹ * shift (t.succAbove b))
  obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h.2
  refine ⟨r, sq_eq_one_iff.1 (by simpa using hr), ?_⟩
  change moveVec (QuotientGroup.mk ((shift (t.succAbove a))⁻¹ * shift (t.succAbove b))) ![0, 1] = _
  simp only [moveVec, hh, Matrix.SpecialLinearGroup.coe_mul, ← hr', Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one, Matrix.smul_mulVec]
  congr 1
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext i
  fin_cases i <;> simp [shift, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- The five labels as points of `ℂ`. -/
def points (a : Fin 5) : ℂ := ((a : ℕ) : ℂ)

theorem injective_points : Function.Injective points := fun _ _ h =>
  Fin.ext (Nat.cast_injective (R := ℂ) h)

/-- The boundary of the 4-simplex with the pentagon as link and trivial character, as a charged
D-triangulation. -/
def dTriangulation (x₀ : S3) :
    DTriangulation S3 link (1 : FundamentalGroup S3 x₀ →* PSL2) where
  tri := tri
  not_ideal := not_ideal
  corner_ne _ _ _ h e := h (Fin.succAbove_right_injective (corner_eq_iff.1 e))
  H := cycleEdges
  link_eq := rfl
  corner_mem := corner_mem_link
  rank _ := 1
  isBranching := isBranching
  z := cocycle
  isCocycle := isCocycle
  represents := represents
  ne_infty t j := by
    obtain ⟨r, hr, e⟩ := exists_moveVec_cocycle t 0 j
    change moveVec (cocycle t 0 j) ![0, 1] 1 ≠ 0
    rw [e]
    rcases hr with rfl | rfl <;> simp
  full t j k hjk := by
    obtain ⟨r, hr, e⟩ := exists_moveVec_cocycle t 0 j
    obtain ⟨s, hs, e'⟩ := exists_moveVec_cocycle t 0 k
    change det2 (moveVec (cocycle t 0 j) ![0, 1]) (moveVec (cocycle t 0 k) ![0, 1]) ≠ 0
    rw [e, e', show det2 _ _ = r * s * (points (Fin.succAbove t j) - points (Fin.succAbove t k)) by
      simp [det2, points]; ring]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.2
      (injective_points.ne (Fin.succAbove_right_injective.ne hjk)))
    · rcases hr with rfl | rfl <;> simp
    · rcases hs with rfl | rfl <;> simp
  charge := charge
  isIntegralCharge := isIntegralCharge

/-- The D-triangulation with another integral charge. -/
def withCharge (x₀ : S3) (c : Fin 5 → TetEdge → ℤ) (h : IsIntegralCharge tri cycleEdges c) :
    DTriangulation S3 link (1 : FundamentalGroup S3 x₀ →* PSL2) :=
  { dTriangulation x₀ with charge := c, isIntegralCharge := h }

/-- A second charge: `2, -2, 1` on the pairs `v₀v₁, v₂v₃`, `v₁v₂, v₀v₃` and `v₀v₂, v₁v₃` of the
tetrahedra `0` and `4`, `-2, 0, 3` on those of `2`, and `0, 0, 1` on those of `1` and `3`. -/
def movedCharge (t : Fin 5) (s : TetEdge) : ℤ :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then ![2, 0, -2, 0, 2] t
  else if s.1 = {1, 2} ∨ s.1 = {0, 3} then ![-2, 0, 0, 0, -2] t else ![1, 1, 3, 1, 1] t

theorem isIntegralCharge_movedCharge : IsIntegralCharge tri cycleEdges movedCharge :=
  isIntegralCharge_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The boundary of the 4-simplex with the second charge. -/
def chargedTriangulation (x₀ : S3) :
    DTriangulation S3 link (1 : FundamentalGroup S3 x₀ →* PSL2) :=
  withCharge x₀ movedCharge isIntegralCharge_movedCharge

end SpineCalculus.Pentachoron

end
