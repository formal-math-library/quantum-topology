/-
The links of the explicit H-triangulations of the 3-sphere.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.SpineCalculus.MoveModels.States

/-!
# The links of the examples

The points of a chosen edge are the directions of the non-negative combinations of the vectors of
its ends. So the square before the lune move is the square after it, the pentagon before the 2–3
move is the one after it, and an isotopy, a shear of `ℝ⁴`, carries the square before the bubble to
the pentagon after it. After the lune move the two copies of `0 1` and the two copies of `2 3`
make a second H-triangulation, whose link is disconnected, and a renumbered copy of the first
double is given.

## Main definitions

* `SpineCalculus.MoveModels.shearIsotopy`: the isotopy that bends the edge `1 2`.
* `SpineCalculus.MoveModels.openedHopf`: the two bigons after the lune move.
* `SpineCalculus.MoveModels.renumberedH`: the double with renamed tetrahedra and vertices.
-/

noncomputable section

open Set Equiv TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.MoveModels

/-! ### The shear -/

/-- The height of the bend. -/
def bend (u : Space) : ℝ := max 0 (u 0 + u 1 - u 2 - |u 0 - u 1|)

/-- The shear, which keeps the height of the bend. -/
def shear (s : ℝ) (u : Space) : Space :=
  !₂[u 0 - s * bend u / 2, u 1 - s * bend u / 2, u 2 - s * bend u, u 3]

/-- The shear keeps the height of the bend. -/
theorem bend_shear (s : ℝ) (u : Space) : bend (shear s u) = bend u := by
  have h : ∀ g : ℝ, u 0 - g / 2 - (u 1 - g / 2) = u 0 - u 1 := fun g => by ring
  simp only [bend, shear, PiLp.toLp_apply, Matrix.cons_val]
  rw [h]
  congr 1
  ring

/-- Shears add. -/
theorem shear_shear (r s : ℝ) (u : Space) : shear r (shear s u) = shear (r + s) u := by
  ext i
  rw [shear, bend_shear]
  fin_cases i <;> simp [shear] <;> ring

/-- No shear. -/
theorem shear_zero (u : Space) : shear 0 u = u := by
  ext i
  fin_cases i <;> simp [shear]

/-- The shear is positively homogeneous. -/
theorem shear_smul (s c : ℝ) (u : Space) (hc : 0 ≤ c) : shear s (c • u) = c • shear s u := by
  have h : bend (c • u) = c * bend u := by
    simp only [bend, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc, mul_zero]
    congr 1
    ring
  ext i
  fin_cases i <;> simp [shear, h] <;> ring

/-- The shear is continuous in both arguments. -/
theorem continuous_shear : Continuous fun p : ℝ × Space => shear p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp [bend] <;> fun_prop)

/-- A shear vanishes only at the origin. -/
theorem shear_ne_zero (s : ℝ) (p : Sphere) : shear s p ≠ 0 := fun h => by
  have := congrArg (shear (-s)) h
  rw [shear_shear, neg_add_cancel, shear_zero, show shear (-s) (0 : Space) = 0 by
    ext i; fin_cases i <;> simp [shear, bend]] at this
  exact coe_ne_zero p this

/-- The map of the sphere given by a shear. -/
def shearMap (s : ℝ) (p : Sphere) : Sphere :=
  direction (shear s p) (shear_ne_zero s p)

/-- The opposite shear undoes a shear. -/
theorem shearMap_shearMap {r s : ℝ} (h : r + s = 0) (p : Sphere) :
    shearMap r (shearMap s p) = p := by
  refine (direction_eq_of_smul (coe_ne_zero p) _
    (inv_pos.2 (norm_pos_iff.2 (shear_ne_zero s p))) ?_).trans (direction_coe p)
  show shear r (‖shear s p‖⁻¹ • shear s p) = _
  rw [shear_smul _ _ _ (inv_nonneg.2 (norm_nonneg _)), shear_shear, h, shear_zero]

/-- The map of the sphere given by a shear is continuous. -/
theorem continuous_shearMap (s : ℝ) : Continuous (shearMap s) :=
  continuous_direction (continuous_shear.comp
    ((continuous_const (y := s)).prodMk continuous_subtype_val)) _

/-- The isotopy that bends the edge `1 2`. -/
def shearIsotopy (r : I) : Sphere ≃ₜ Sphere where
  toFun := shearMap r
  invFun := shearMap (-r)
  left_inv := shearMap_shearMap (neg_add_cancel _)
  right_inv := shearMap_shearMap (add_neg_cancel _)
  continuous_toFun := continuous_shearMap r
  continuous_invFun := continuous_shearMap _

/-- The isotopy is continuous. -/
theorem continuous_shearIsotopy : Continuous fun p : I × Sphere => shearIsotopy p.1 p.2 :=
  continuous_direction (continuous_shear.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    fun p : I × Sphere => shear_ne_zero (p.1 : ℝ) p.2

/-- The isotopy starts at the identity. -/
theorem shearIsotopy_zero : shearIsotopy 0 = Homeomorph.refl Sphere := by
  ext p : 1
  refine (direction_eq_of_smul (coe_ne_zero p) (shear_ne_zero _ p) one_pos ?_).trans
    (direction_coe p)
  rw [one_smul]
  exact shear_zero _

/-! ### Points of edges -/

namespace SphereChart

variable {Tet Face : Type} [Fintype Tet] [Fintype Face] (C : SphereChart Tet Face)

/-- A vector on the cone over the edge `a b` of the tetrahedron `t`. -/
def OnEdge (t : Tet) (a b : Fin 4) (w : Space) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ C.vec t (Pi.single (C.lab t a) c + Pi.single (C.lab t b) d) = w

/-- The labelled weights of a point of an edge. -/
theorem push_pair (t : Tet) {a b : Fin 4} (h : a ≠ b) {x : Fin 4 → ℝ}
    (hx : ∀ c ∉ ({a, b} : Finset (Fin 4)), x c = 0) :
    push (C.lab t) x = Pi.single (C.lab t a) (x a) + Pi.single (C.lab t b) (x b) := by
  funext k
  by_cases hk : ∃ c, C.lab t c = k
  · obtain ⟨c, rfl⟩ := hk
    rw [push_apply (C.lab_injective t)]
    rcases eq_or_ne c a with rfl | hca
    · simp [Pi.single_eq_of_ne ((C.lab_injective t).ne h)]
    rcases eq_or_ne c b with rfl | hcb
    · simp [Pi.single_eq_of_ne ((C.lab_injective t).ne h.symm)]
    simp [hx c (by simp [hca, hcb]), (C.lab_injective t).ne hca, (C.lab_injective t).ne hcb]
  · simp only [not_exists] at hk
    simp [push_eq_zero _ hk, Ne.symm (hk a), Ne.symm (hk b)]

/-- The points of an edge are the points of its cone. -/
theorem mem_edgePart_iff (t : Tet) {a b : Fin 4} (h : a ≠ b) (p : Sphere) :
    p ∈ C.edgePart (t, side2 a b h) ↔ C.OnEdge t a b p := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hv := C.vec_ne_zero t z.2.1
    set v := C.vec t (push (C.lab t) z) with hvdef
    refine ⟨‖v‖⁻¹ * (z : Fin 4 → ℝ) a, ‖v‖⁻¹ * (z : Fin 4 → ℝ) b,
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (z.2.1.1 a),
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (z.2.1.1 b), ?_⟩
    show _ = ‖v‖⁻¹ • v
    refine Eq.trans ?_ (C.vec_smul t ‖v‖⁻¹ (push (C.lab t) z) (inv_nonneg.2 (norm_nonneg _)))
    congr 1
    rw [C.push_pair t h hz, smul_add, ← Pi.single_smul, ← Pi.single_smul]
    rfl
  · rintro ⟨c, d, hc, hd, hp⟩
    have hs : 0 < c + d := (add_nonneg hc hd).lt_of_ne fun hs => coe_ne_zero p (by
      obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hc hd).1 hs.symm
      rw [← hp, Pi.single_zero, Pi.single_zero, add_zero]
      simpa using C.vec_smul t 0 0 le_rfl)
    have hmem : (fun k => (c + d)⁻¹ * (Pi.single a c + Pi.single b d : Fin 4 → ℝ) k) ∈
        TuraevViro.truncatedTetrahedron fun _ : Fin 4 => False := by
      refine ⟨⟨fun k => mul_nonneg (inv_nonneg.2 hs.le) (add_nonneg ?_ ?_), ?_⟩,
        fun _ h => h.elim⟩
      · rw [Pi.single_apply]; split_ifs <;> linarith
      · rw [Pi.single_apply]; split_ifs <;> linarith
      · rw [← Finset.mul_sum]
        simp [Finset.sum_add_distrib, hs.ne']
    refine ⟨⟨_, hmem⟩, fun k hk => ?_, ?_⟩
    · simp only [side2, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    · refine (direction_eq_of_smul (coe_ne_zero p) (C.vec_ne_zero t hmem.1) (inv_pos.2 hs) ?_).trans
        (direction_coe p)
      show C.vec t (push (C.lab t) _) = _
      rw [C.push_pair t h fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2], ← hp, ← C.vec_smul _ _ _ (inv_nonneg.2 hs.le)]
      congr 1
      rw [smul_add, ← Pi.single_smul, ← Pi.single_smul]
      simp [h, h.symm]

variable [DecidableEq Tet]

omit [DecidableEq Tet] in
/-- A point is on the link exactly when it is on a chosen edge. -/
theorem mem_carrier_iff (S : Finset (Tet × TetEdge)) (p : Sphere) :
    p ∈ C.carrier S ↔ ∃ r ∈ S, p ∈ C.edgePart r := by
  simp only [carrier, chosen, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, ⟨r, hr, rfl⟩, hp⟩
    exact ⟨r, hr, by rwa [edgeSet_edge] at hp⟩
  · rintro ⟨r, hr, hp⟩
    exact ⟨_, ⟨r, hr, rfl⟩, by rwa [edgeSet_edge]⟩

omit [DecidableEq Tet] in
/-- An edge is connected. -/
theorem isPreconnected_edgePart (t : Tet) {a b : Fin 4} (h : a ≠ b) :
    IsPreconnected (C.edgePart (t, side2 a b h)) := by
  let f : I → Tetra := fun r => ⟨Pi.single a (1 - (r : ℝ)) + Pi.single b (r : ℝ),
    ⟨fun k => add_nonneg (by rw [Pi.single_apply]; split_ifs <;> linarith [r.2.2])
      (by rw [Pi.single_apply]; split_ifs <;> linarith [r.2.1]),
      by simp [Finset.sum_add_distrib]⟩, fun _ h => h.elim⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  have heq : C.edgePart (t, side2 a b h) = Set.range fun r => C.point t (f r) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨(z : Fin 4 → ℝ) b, z.2.1.1 b, ?_⟩,
        congrArg (C.point t) (Subtype.ext (funext fun k => ?_))⟩
      · exact (Finset.single_le_sum (fun k _ => z.2.1.1 k) (Finset.mem_univ b)).trans z.2.1.2.le
      · have hs : (z : Fin 4 → ℝ) a + (z : Fin 4 → ℝ) b = 1 := by
          rw [← z.2.1.2, ← Finset.sum_pair h]
          exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hz k hk
        show (Pi.single a (1 - (z : Fin 4 → ℝ) b) + Pi.single b _ : Fin 4 → ℝ) k = _
        rcases eq_or_ne k a with rfl | hka
        · simp [h]; linarith
        rcases eq_or_ne k b with rfl | hkb
        · simp [hka]
        simp [hka, hkb, hz k (by simp [side2, hka, hkb])]
    · rintro ⟨r, rfl⟩
      refine ⟨f r, fun k hk => ?_, rfl⟩
      simp only [side2, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, hk.1, hk.2]
  rw [heq]
  exact isPreconnected_range ((C.continuous_point t).comp hf)

end SphereChart

/-! ### The cones over the links -/

/-- The cone over the square on the first double. -/
def SquareCone (w : Space) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
    (w = !₂[d - c, -c, 0, 0] ∨ w = !₂[c, d, 0, 0] ∨ w = !₂[0, c, d, 0] ∨ w = !₂[-c, -c, d, 0])

/-- The cone over the pentagon. -/
def PentagonCone (w : Space) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
    (w = !₂[d - c, -c, 0, 0] ∨ w = !₂[0, c, d, 0] ∨ w = !₂[-c, -c, d, 0] ∨
      w = !₂[c, 0, -d, 0] ∨ w = !₂[0, c, -d, 0])

/-- The cone over the crossed square. -/
def CrossedCone (w : Space) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
    (w = !₂[c, d, 0, 0] ∨ w = !₂[-c, d, 0, 0] ∨ w = !₂[-c, -d, 0, 0] ∨ w = !₂[c, -d, 0, 0])

/-- The square on the first double. -/
theorem mem_square_iff (p : Sphere) : p ∈ doubleB.carrier square ↔ SquareCone p := by
  simp only [SphereChart.mem_carrier_iff, square, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, SphereChart.mem_edgePart_iff, SphereChart.OnEdge,
    SquareCone, ← exists_or]
  refine exists_congr fun c => exists_congr fun d => ?_
  rw [← and_or_left, ← and_or_left, ← and_or_left, ← and_or_left, ← and_or_left, ← and_or_left]
  refine and_congr_right fun hc => and_congr_right fun hd => ?_
  simp [fourLabels, low, hc, hd, eq_comm]

/-- The pentagon after the bubble. -/
theorem mem_bubbledPentagon_iff (p : Sphere) :
    p ∈ bubbled.carrier bubbledPentagon ↔ PentagonCone p := by
  simp only [SphereChart.mem_carrier_iff, bubbledPentagon, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, SphereChart.mem_edgePart_iff,
    SphereChart.OnEdge, PentagonCone, ← exists_or]
  refine exists_congr fun c => exists_congr fun d => ?_
  simp only [← and_or_left]
  refine and_congr_right fun hc => and_congr_right fun hd => ?_
  simp [bubbledLab, fourLabels, low, hc, hd, eq_comm]

/-- The pentagon after the exchange. -/
theorem mem_exchangedPentagon_iff (p : Sphere) :
    p ∈ exchanged.carrier exchangedPentagon ↔ PentagonCone p := by
  simp only [SphereChart.mem_carrier_iff, exchangedPentagon, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, SphereChart.mem_edgePart_iff,
    SphereChart.OnEdge, PentagonCone, ← exists_or]
  refine exists_congr fun c => exists_congr fun d => ?_
  simp only [← and_or_left]
  refine and_congr_right fun hc => and_congr_right fun hd => ?_
  simp [exchangedLab, low, hc, hd, eq_comm]

/-- The crossed square before the lune move. -/
theorem mem_crossedSquare_iff (p : Sphere) :
    p ∈ doubleL.carrier crossedSquare ↔ CrossedCone p := by
  simp only [SphereChart.mem_carrier_iff, crossedSquare, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, SphereChart.mem_edgePart_iff,
    SphereChart.OnEdge, CrossedCone, ← exists_or]
  refine exists_congr fun c => exists_congr fun d => ?_
  simp only [← and_or_left]
  refine and_congr_right fun hc => and_congr_right fun hd => ?_
  simp [fourLabels, hc, hd, eq_comm]

/-- The crossed square after the lune move. -/
theorem mem_openedCrossed_iff (p : Sphere) :
    p ∈ opened.carrier openedCrossed ↔ CrossedCone p := by
  simp only [SphereChart.mem_carrier_iff, openedCrossed, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, SphereChart.mem_edgePart_iff,
    SphereChart.OnEdge, CrossedCone, ← exists_or]
  refine exists_congr fun c => exists_congr fun d => ?_
  simp only [← and_or_left]
  refine and_congr_right fun hc => and_congr_right fun hd => ?_
  simp [fourLabels, hc, hd, eq_comm]

/-- The pentagon is the same before and after the exchange. -/
theorem carrier_exchangedPentagon :
    exchanged.carrier exchangedPentagon = bubbled.carrier bubbledPentagon :=
  Set.ext fun p => (mem_exchangedPentagon_iff p).trans (mem_bubbledPentagon_iff p).symm

/-- The crossed square is the same before and after the lune move. -/
theorem carrier_openedCrossed : opened.carrier openedCrossed = doubleL.carrier crossedSquare :=
  Set.ext fun p => (mem_openedCrossed_iff p).trans (mem_crossedSquare_iff p).symm

/-- A multiple of a vector of the square's cone is in it. -/
theorem SquareCone.smul {k : ℝ} (hk : 0 ≤ k) {w : Space} (h : SquareCone w) :
    SquareCone (k • w) := by
  obtain ⟨c, d, hc, hd, h⟩ := h
  refine ⟨k * c, k * d, mul_nonneg hk hc, mul_nonneg hk hd, ?_⟩
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [← WithLp.toLp_smul, Matrix.smul_cons, mul_sub]

/-- A multiple of a vector of the pentagon's cone is in it. -/
theorem PentagonCone.smul {k : ℝ} (hk : 0 ≤ k) {w : Space} (h : PentagonCone w) :
    PentagonCone (k • w) := by
  obtain ⟨c, d, hc, hd, h⟩ := h
  refine ⟨k * c, k * d, mul_nonneg hk hc, mul_nonneg hk hd, ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [← WithLp.toLp_smul, Matrix.smul_cons, mul_sub]

/-- The shear bends the square into the pentagon. -/
theorem pentagonCone_shear {w : Space} (h : SquareCone w) : PentagonCone (shear 1 w) := by
  obtain ⟨c, d, hc, hd, rfl | rfl | rfl | rfl⟩ := h
  · refine ⟨c, d, hc, hd, Or.inl ?_⟩
    have hb : bend !₂[d - c, -c, 0, 0] = 0 := by
      simp [bend, show d - c - -c = d by ring, abs_of_nonneg hd]; linarith
    ext i
    fin_cases i <;> simp [shear, hb]
  · rcases le_total d c with h | h
    · refine ⟨c - d, 2 * d, sub_nonneg.2 h, by linarith, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      have hb : bend !₂[c, d, 0, 0] = 2 * d := by
        simp [bend, abs_of_nonneg (sub_nonneg.2 h), show c + d - (c - d) = 2 * d by ring, hd]
      ext i
      fin_cases i <;> simp [shear, hb]
    · refine ⟨d - c, 2 * c, sub_nonneg.2 h, by linarith, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      have hb : bend !₂[c, d, 0, 0] = 2 * c := by
        simp [bend, abs_of_nonpos (sub_nonpos.2 h), show c + d - (d - c) = 2 * c by ring, hc]
      ext i
      fin_cases i <;> simp [shear, hb]
  · refine ⟨c, d, hc, hd, Or.inr (Or.inl ?_)⟩
    have hb : bend !₂[0, c, d, 0] = 0 := by
      simp [bend, abs_of_nonneg hc]; linarith
    ext i
    fin_cases i <;> simp [shear, hb]
  · refine ⟨c, d, hc, hd, Or.inr (Or.inr (Or.inl ?_))⟩
    have hb : bend !₂[-c, -c, d, 0] = 0 := by
      simp [bend]; linarith
    ext i
    fin_cases i <;> simp [shear, hb]

/-- The opposite shear straightens the pentagon. -/
theorem squareCone_shear {w : Space} (h : PentagonCone w) : SquareCone (shear (-1) w) := by
  obtain ⟨c, d, hc, hd, rfl | rfl | rfl | rfl | rfl⟩ := h
  · refine ⟨c, d, hc, hd, Or.inl ?_⟩
    have hb : bend !₂[d - c, -c, 0, 0] = 0 := by
      simp [bend, show d - c - -c = d by ring, abs_of_nonneg hd]; linarith
    ext i
    fin_cases i <;> simp [shear, hb]
  · refine ⟨c, d, hc, hd, Or.inr (Or.inr (Or.inl ?_))⟩
    have hb : bend !₂[0, c, d, 0] = 0 := by
      simp [bend, abs_of_nonneg hc]; linarith
    ext i
    fin_cases i <;> simp [shear, hb]
  · refine ⟨c, d, hc, hd, Or.inr (Or.inr (Or.inr ?_))⟩
    have hb : bend !₂[-c, -c, d, 0] = 0 := by
      simp [bend]; linarith
    ext i
    fin_cases i <;> simp [shear, hb]
  · refine ⟨c + d / 2, d / 2, by linarith, by linarith, Or.inr (Or.inl ?_)⟩
    have hb : bend !₂[c, 0, -d, 0] = d := by
      simp [bend, abs_of_nonneg hc, hd]
    ext i
    fin_cases i <;> simp [shear, hb] <;> ring
  · refine ⟨d / 2, c + d / 2, by linarith, by linarith, Or.inr (Or.inl ?_)⟩
    have hb : bend !₂[0, c, -d, 0] = d := by
      simp [bend, abs_of_nonneg hc, hd]
    ext i
    fin_cases i <;> simp [shear, hb] <;> ring

/-- The isotopy carries the square before the bubble to the pentagon after it. -/
theorem shearIsotopy_image_square :
    shearIsotopy 1 '' doubleB.carrier square = bubbled.carrier bubbledPentagon := by
  refine Subset.antisymm ?_ fun p hp => ⟨(shearIsotopy 1).symm p, ?_, by simp⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (mem_bubbledPentagon_iff _).2 (PentagonCone.smul (inv_nonneg.2 (norm_nonneg _))
      (pentagonCone_shear ((mem_square_iff p).1 hp)))
  · exact (mem_square_iff _).2 (SquareCone.smul (inv_nonneg.2 (norm_nonneg _))
      (squareCone_shear ((mem_bubbledPentagon_iff p).1 hp)))

/-- The square before the bubble is ambient isotopic to the pentagon after it. -/
theorem ambientIsotopic_bubbledPentagon :
    Knot.AmbientIsotopic (doubleB.carrier square) (bubbled.carrier bubbledPentagon) :=
  ⟨shearIsotopy, continuous_shearIsotopy, shearIsotopy_zero, shearIsotopy_image_square⟩

/-! ### A second link after the lune move -/

/-- The two copies of `0 1` and the two copies of `2 3`. -/
def bigons : Finset ((Bool × Bool) × TetEdge) :=
  {((false, false), side2 0 1), ((false, true), side2 0 1), ((false, false), side2 2 3),
    ((true, false), side2 2 3)}

/-- The four tetrahedra after the lune move with the two bigons. -/
@[reducible] def openedHopf : HTriangulation Sphere (opened.carrier bigons) :=
  SphereChart.hTri isKey_opened bigons vec_single.2.2.2.2 (by decide +kernel)

/-- The two bigons are not connected. -/
theorem not_isPreconnected_bigons : ¬IsPreconnected (opened.carrier bigons) := by
  intro h
  let A : Set Sphere := {p | (p : Space) 1 = 0 ∧ (p : Space) 2 = 0}
  let B : Set Sphere := {p | (p : Space) 0 = 0 ∧ (p : Space) 3 = 0}
  have hcoord : ∀ i, Continuous fun p : Sphere => (p : Space) i := fun i => by fun_prop
  have hA : IsClosed A := (isClosed_eq (hcoord 1) continuous_const).inter
    (isClosed_eq (hcoord 2) continuous_const)
  have hB : IsClosed B := (isClosed_eq (hcoord 0) continuous_const).inter
    (isClosed_eq (hcoord 3) continuous_const)
  have hsub : opened.carrier bigons ⊆ A ∪ B := by
    intro p hp
    simp only [SphereChart.mem_carrier_iff, bigons, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, SphereChart.mem_edgePart_iff, SphereChart.OnEdge] at hp
    rcases hp with ⟨c, d, hc, hd, h⟩ | ⟨c, d, hc, hd, h⟩ | ⟨c, d, hc, hd, h⟩ | ⟨c, d, hc, hd, h⟩
    · exact Or.inl (by rw [Set.mem_ofPred_eq, ← h]; simp [fourLabels])
    · exact Or.inl (by rw [Set.mem_ofPred_eq, ← h]; simp [fourLabels])
    · exact Or.inr (by rw [Set.mem_ofPred_eq, ← h]; simp [fourLabels])
    · exact Or.inr (by rw [Set.mem_ofPred_eq, ← h]; simp [fourLabels])
  let x : Tetra := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩
  let y : Tetra := ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2, fun _ h => h.elim⟩
  have hx : opened.point (false, false) x ∈ opened.carrier bigons :=
    (opened.mem_carrier_iff bigons _).2 ⟨_, Finset.mem_insert_self _ _, x,
      fun a ha => Pi.single_eq_of_ne (fun e => ha (by simp [side2, e])) _, rfl⟩
  have hy : opened.point (false, false) y ∈ opened.carrier bigons :=
    (opened.mem_carrier_iff bigons _).2 ⟨((false, false), side2 2 3), by simp [bigons], y,
      fun a ha => Pi.single_eq_of_ne (fun e => ha (by simp [side2, e])) _, rfl⟩
  obtain ⟨p, hp, ⟨h1, h2⟩, h0, h3⟩ := isPreconnected_closed_iff.1 h A B hA hB hsub
    ⟨_, hx, by simp [A, x, SphereChart.point, direction, push, fourLabels, Fin.sum_univ_four]⟩
    ⟨_, hy, by simp [B, y, SphereChart.point, direction, push, fourLabels, Fin.sum_univ_four]⟩
  exact coe_ne_zero p (by ext i; fin_cases i <;> simp_all)

/-- The square after the lune move is connected. -/
theorem isPreconnected_openedSquare : IsPreconnected (opened.carrier openedSquare) := by
  let v : Fin 4 → Sphere := fun a => opened.point (false, false)
    ⟨Pi.single a 1, single_mem_stdSimplex ℝ a, fun _ h => h.elim⟩
  let E : ∀ a b : Fin 4, a ≠ b → Set Sphere := fun a b h =>
    opened.edgePart ((false, false), side2 a b h)
  have hv : ∀ a b : Fin 4, ∀ h : a ≠ b, v a ∈ E a b h ∧ v b ∈ E a b h := fun a b h =>
    ⟨⟨_, fun c hc => Pi.single_eq_of_ne (fun e => hc (by simp [side2, e])) _, rfl⟩,
      ⟨_, fun c hc => Pi.single_eq_of_ne (fun e => hc (by simp [side2, e])) _, rfl⟩⟩
  have heq : opened.carrier openedSquare = E 0 1 (by decide) ∪ E 1 2 (by decide) ∪
      E 2 3 (by decide) ∪ E 0 3 (by decide) := by
    ext p
    simp [SphereChart.mem_carrier_iff, openedSquare, E, or_assoc]
  have hE := fun a b h => opened.isPreconnected_edgePart (false, false) (a := a) (b := b) h
  rw [heq]
  exact (((hE 0 1 _).union (v 1) (hv 0 1 _).2 (hv 1 2 _).1 (hE 1 2 _)).union (v 2)
    (Or.inr (hv 1 2 _).2) (hv 2 3 _).1 (hE 2 3 _)).union (v 3)
    (Or.inr (hv 2 3 _).2) (hv 0 3 _).2 (hE 0 3 _)

/-! ### A renumbered double -/

/-- Renamed tetrahedra are linked as before. -/
theorem linked_renumbered : ∀ (t t' : Bool) (S : Finset (Fin 5)),
    Linked (Equiv.prodComm (Fin 4) Bool) (fun _ => fourLabels) (!t) (!t') S →
      Linked (Equiv.prodComm (Fin 4) Bool) (fun _ => fourLabels ∘ swap 0 1) t t' S := by
  decide +kernel

/-- The double with its tetrahedra exchanged and the vertices `0` and `1` of each renamed. -/
@[reducible] def renumbered : SphereChart Bool (Fin 4) where
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  lab _ := fourLabels ∘ swap 0 1
  lab_injective _ := (Fin.castSucc_injective 4).comp (swap (0 : Fin 4) 1).injective
  lab_perm _ _ _ := rfl
  vec c := doubleB.vec (!c)
  continuous_vec c := doubleB.continuous_vec _
  vec_smul c := doubleB.vec_smul _
  coord := doubleB.coord
  coord_smul := doubleB.coord_smul
  coord_vec c y hy hsup := doubleB.coord_vec _ y hy fun k hk =>
    hsup k fun a => hk (swap 0 1 a)
  vec_face f y hy hsup h0 := (doubleB.vec_face (swap 0 1 f) y hy
    (fun k hk => hsup k fun a => hk (swap 0 1 a)) h0).symm
  exists_tet w := by
    obtain ⟨t, hn, hsup, hv⟩ := doubleB.exists_tet w
    refine ⟨!t, hn, fun k hk => hsup k fun a => ?_, by simpa using hv⟩
    simpa using hk (swap 0 1 a)
  sep t t' y hy hsup hsup' he S hS := linked_renumbered t t' S
    (doubleB.sep (!t) (!t') y hy (fun k hk => hsup k fun a => hk (swap 0 1 a))
      (fun k hk => hsup' k fun a => hk (swap 0 1 a)) he S hS)

/-- The labels tell the edges of the renumbered double apart. -/
theorem isKey_renumbered : renumbered.IsKey fun _ => false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The square in the new numbering. -/
def renumberedSquare : Finset (Bool × TetEdge) :=
  {(true, side2 1 0), (true, side2 0 2), (true, side2 2 3), (true, side2 1 3)}

/-- The renumbered double with the square. -/
@[reducible] def renumberedH : HTriangulation Sphere (renumbered.carrier renumberedSquare) :=
  SphereChart.hTri isKey_renumbered renumberedSquare
    (fun t a u b h => vec_single.1 (!t) (swap 0 1 a) (!u) (swap 0 1 b) h) (by decide +kernel)

end SpineCalculus.MoveModels
