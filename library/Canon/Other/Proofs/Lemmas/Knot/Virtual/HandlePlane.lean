import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Manifold.InvolutionGluing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A surface with a handle for each edge of a Gauss diagram

The crossings of the code drawn from a Gauss diagram are put at the points `4a` of the complex
plane, with a port one unit away in each of the four directions. A disc of radius `1/3` is taken
out at each port and the annuli of radii `1/3` and `2/3` round the two ports of an edge are
identified so that the segment into the one continues out of the other. A further handle joins
the rim of a large disc to a small circle round `-4`, which makes the surface closed.

## Main definition

* `Canon.GaussDiagram.handleGluing`: this gluing.
-/

noncomputable section

open Set Filter Function Complex Module
open scoped Topology ContDiff ComplexConjugate

namespace Canon.GaussDiagram

variable (G : GaussDiagram)

/-- The direction in which a slot lies from its crossing, anticlockwise from `-1`. -/
def slotDir (s : Fin 4) : ℂ := ![-1, -I, 1, I] s

/-- The point of the plane at which a crossing is put. -/
def crossingPoint (a : Fin G.numArrows) : ℂ := ((4 * (a : ℕ) : ℝ) : ℂ)

/-- The centre of the port of a slot. -/
def port (h : Fin G.numArrows × Fin 4) : ℂ := G.crossingPoint h.1 + slotDir h.2

/-- The radius of the disc that holds the whole picture. -/
def outerRadius : ℝ := 8 * (G.numArrows + G.numEmptyCircles : ℕ) + 16

/-- The part of the plane that is folded up. -/
def handleDomain : Set ℂ :=
  {z | ‖z‖ < 2 * G.outerRadius ∧ 1 / 4 < ‖z + 4‖ ∧ ∀ h, 1 / 3 < ‖z - G.port h‖}

/-- The annulus round a port. -/
def portAnnulus (h : Fin G.numArrows × Fin 4) : Set ℂ :=
  {z | 1 / 3 < ‖z - G.port h‖ ∧ ‖z - G.port h‖ < 2 / 3}

/-- The annulus at the rim of the large disc. -/
def rimAnnulus : Set ℂ := {z | G.outerRadius < ‖z‖ ∧ ‖z‖ < 2 * G.outerRadius}

/-- The annulus round `-4`. -/
def holeAnnulus : Set ℂ := {z | 1 / 4 < ‖z + 4‖ ∧ ‖z + 4‖ < 1 / 2}

/-- The points that are identified with other points. -/
def handleOverlap : Set ℂ := G.rimAnnulus ∪ holeAnnulus ∪ ⋃ h, G.portAnnulus h

/-- The exchange of the inside and the outside of the unit circle's middle, `w ↦ w̄ (1 - |w|)/|w|`,
which turns a ray into the ray of the conjugate direction. -/
def turnInside (w : ℂ) : ℂ := conj w * ((‖w‖⁻¹ - 1 : ℝ) : ℂ)

/-- The identification of the annulus round a port with the one at the other end of its edge. -/
def portMap (h : Fin G.numArrows × Fin 4) (z : ℂ) : ℂ :=
  G.port (G.edgeFun h) + slotDir h.2 * slotDir (G.edgeFun h).2 * turnInside (z - G.port h)

open scoped Classical in
/-- The identifying involution. -/
def handleFlip (z : ℂ) : ℂ :=
  if G.outerRadius < ‖z‖ then ((4 * G.outerRadius)⁻¹ : ℝ) * z - 4
  else if ‖z + 4‖ < 1 / 2 then ((4 * G.outerRadius : ℝ) : ℂ) * (z + 4)
  else if hz : ∃ h, ‖z - G.port h‖ < 2 / 3 then G.portMap hz.choose z
  else z

/-- The slot directions are unit vectors. -/
theorem norm_slotDir (s : Fin 4) : ‖slotDir s‖ = 1 := by
  fin_cases s <;> simp [slotDir]

/-- No slot direction is zero. -/
theorem slotDir_ne_zero (s : Fin 4) : slotDir s ≠ 0 := fun h => by
  simpa [h] using norm_slotDir s

/-- A slot direction times its conjugate is one. -/
theorem slotDir_mul_conj (s : Fin 4) : slotDir s * conj (slotDir s) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_slotDir]; simp

/-- The crossing points lie within four times the number of arrows of the origin. -/
theorem norm_crossingPoint_le (a : Fin G.numArrows) :
    ‖G.crossingPoint a‖ ≤ 4 * (G.numArrows : ℝ) := by
  rw [crossingPoint, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : ((a : ℕ) : ℝ) ≤ G.numArrows := by exact_mod_cast a.2.le
  linarith

/-- The large radius is at least sixteen. -/
theorem sixteen_le_outerRadius : 16 ≤ G.outerRadius := by
  have : (0 : ℝ) ≤ (G.numArrows + G.numEmptyCircles : ℕ) := Nat.cast_nonneg _
  unfold outerRadius
  linarith

/-- The large radius is positive. -/
theorem outerRadius_pos : 0 < G.outerRadius := by linarith [G.sixteen_le_outerRadius]

/-- The ports lie at least eight units inside the large circle. -/
theorem norm_port_add_le (h : Fin G.numArrows × Fin 4) :
    ‖G.port h‖ + 8 ≤ G.outerRadius := by
  have h₁ := norm_add_le (G.crossingPoint h.1) (slotDir h.2)
  have h₂ := G.norm_crossingPoint_le h.1
  have h₃ : (0 : ℝ) ≤ G.numEmptyCircles := Nat.cast_nonneg _
  have h₄ := norm_slotDir h.2
  have h₅ : (0 : ℝ) ≤ G.numArrows := Nat.cast_nonneg _
  unfold outerRadius port
  push_cast
  linarith

/-- The ports are at least three units from `-4`. -/
theorem three_le_norm_port_add_four (h : Fin G.numArrows × Fin 4) : 3 ≤ ‖G.port h + 4‖ := by
  refine le_trans ?_ (re_le_norm _)
  have h₁ : -1 ≤ (slotDir h.2).re := by
    rw [← norm_slotDir h.2]
    exact (abs_le.1 (abs_re_le_norm _)).1
  have h₂ : (0 : ℝ) ≤ (h.1 : ℕ) := Nat.cast_nonneg _
  simp [port, crossingPoint]
  linarith

/-- Different ports are at least `7/5` apart. -/
theorem port_separated {h h' : Fin G.numArrows × Fin 4} (hne : h ≠ h') :
    7 / 5 ≤ ‖G.port h - G.port h'‖ := by
  obtain ⟨a, s⟩ := h
  obtain ⟨b, t⟩ := h'
  by_cases hab : a = b
  · subst hab
    have hst : s ≠ t := fun e => hne (by rw [e])
    rw [show G.port (a, s) - G.port (a, t) = slotDir s - slotDir t by simp [port]]
    have h2 : (2 : ℝ) ≤ ‖slotDir s - slotDir t‖ ^ 2 := by
      rw [← normSq_eq_norm_sq]
      fin_cases s <;> fin_cases t <;> simp_all [slotDir, normSq_apply] <;> norm_num
    nlinarith [norm_nonneg (slotDir s - slotDir t)]
  · have h₁ : 4 ≤ ‖G.crossingPoint a - G.crossingPoint b‖ := by
      rw [crossingPoint, crossingPoint, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← mul_sub,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hne' : ((a : ℕ) : ℤ) ≠ (b : ℕ) := by simpa [Fin.val_inj] using hab
      have : (1 : ℤ) ≤ |((a : ℕ) : ℤ) - (b : ℕ)| := Int.one_le_abs (sub_ne_zero.2 hne')
      have : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - (b : ℕ)| := by exact_mod_cast this
      linarith
    have h₂ : ‖G.crossingPoint a - G.crossingPoint b‖ ≤
        ‖G.port (a, s) - G.port (b, t)‖ + ‖slotDir s - slotDir t‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      congr 1
      simp [port]; ring
    have h₃ := norm_sub_le (slotDir s) (slotDir t)
    rw [norm_slotDir, norm_slotDir] at h₃
    linarith

/-- A point is within `2/3` of at most one port. -/
theorem port_unique {z : ℂ} {h h' : Fin G.numArrows × Fin 4} (hz : ‖z - G.port h‖ < 2 / 3)
    (hz' : ‖z - G.port h'‖ < 2 / 3) : h = h' := by
  by_contra hne
  have := G.port_separated hne
  linarith [norm_sub_le_norm_sub_add_norm_sub (G.port h) z (G.port h'),
    norm_sub_rev z (G.port h)]

/-- A point near a port is far from the rim and from `-4`. -/
theorem near_port {z : ℂ} {h : Fin G.numArrows × Fin 4} (hz : ‖z - G.port h‖ ≤ 1) :
    ‖z‖ + 7 ≤ G.outerRadius ∧ 2 ≤ ‖z + 4‖ := by
  refine ⟨?_, ?_⟩
  · linarith [norm_le_norm_add_norm_sub' z (G.port h), G.norm_port_add_le h]
  · have := G.three_le_norm_port_add_four h
    have h' := norm_sub_le (z + 4) (z - G.port h)
    rw [show z + 4 - (z - G.port h) = G.port h + 4 by ring] at h'
    linarith

/-- A point near `-4` is far from the ports and from the rim. -/
theorem near_hole {z : ℂ} (hz : ‖z + 4‖ ≤ 1) :
    ‖z‖ ≤ 5 ∧ ∀ h, 1 < ‖z - G.port h‖ := by
  refine ⟨?_, fun h => ?_⟩
  · have := norm_sub_le (z + 4) 4
    simp at this
    linarith
  · by_contra hc
    linarith [(G.near_port (not_lt.1 hc)).2]

/-- The involution at the rim. -/
theorem handleFlip_of_rim {z : ℂ} (hz : G.outerRadius < ‖z‖) :
    G.handleFlip z = ((4 * G.outerRadius)⁻¹ : ℝ) * z - 4 := if_pos hz

/-- The involution near `-4`. -/
theorem handleFlip_of_hole {z : ℂ} (hz : ‖z + 4‖ < 1 / 2) :
    G.handleFlip z = ((4 * G.outerRadius : ℝ) : ℂ) * (z + 4) := by
  have := (G.near_hole (hz.le.trans (by norm_num))).1
  rw [handleFlip, if_neg (by linarith [G.sixteen_le_outerRadius]), if_pos hz]

/-- The involution near a port. -/
theorem handleFlip_of_port {z : ℂ} {h : Fin G.numArrows × Fin 4}
    (hz : ‖z - G.port h‖ < 2 / 3) : G.handleFlip z = G.portMap h z := by
  have hn := G.near_port (hz.le.trans (by norm_num))
  have hex : ∃ h', ‖z - G.port h'‖ < 2 / 3 := ⟨h, hz⟩
  rw [handleFlip, if_neg (by linarith), if_neg (by linarith), dif_pos hex,
    G.port_unique hex.choose_spec hz]

/-- An edge joins two different slots. -/
theorem edgeFun_ne (h : Fin G.numArrows × Fin 4) : G.edgeFun h ≠ h := G.toLinkDiagram.edge_ne h

/-- The exchange turns the distance `r` into `1 - r`. -/
theorem norm_turnInside {w : ℂ} (h₀ : 0 < ‖w‖) (h₁ : ‖w‖ ≤ 1) :
    ‖turnInside w‖ = 1 - ‖w‖ := by
  rw [turnInside, norm_mul, norm_conj, norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · field_simp
  · linarith [(one_le_inv₀ h₀).2 h₁]

/-- A port map turns the distance `r` from a port into `1 - r` from the other port. -/
theorem norm_portMap_sub {z : ℂ} {h : Fin G.numArrows × Fin 4} (h₀ : 0 < ‖z - G.port h‖)
    (h₁ : ‖z - G.port h‖ ≤ 1) :
    ‖G.portMap h z - G.port (G.edgeFun h)‖ = 1 - ‖z - G.port h‖ := by
  rw [portMap, add_sub_cancel_left, norm_mul, norm_mul, norm_slotDir, norm_slotDir,
    norm_turnInside h₀ h₁, one_mul, one_mul]

/-- A port map carries one annulus into the other. -/
theorem portMap_mem {z : ℂ} {h : Fin G.numArrows × Fin 4} (hz : z ∈ G.portAnnulus h) :
    G.portMap h z ∈ G.portAnnulus (G.edgeFun h) := by
  have := G.norm_portMap_sub (by linarith [hz.1]) (by linarith [hz.2])
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- The two port maps of an edge are inverse to each other. -/
theorem portMap_portMap {z : ℂ} {h : Fin G.numArrows × Fin 4} (hz : z ∈ G.portAnnulus h) :
    G.portMap (G.edgeFun h) (G.portMap h z) = z := by
  have h₀ : 0 < ‖z - G.port h‖ := by linarith [hz.1]
  have hn := G.norm_portMap_sub h₀ (by linarith [hz.2])
  have hne : (1 : ℝ) - ‖z - G.port h‖ ≠ 0 := by linarith [hz.2]
  conv_lhs => rw [portMap, turnInside, hn, portMap, add_sub_cancel_left, G.edgeFun_edgeFun]
  rw [turnInside]
  set w := z - G.port h with hw
  set d := slotDir h.2
  set d' := slotDir (G.edgeFun h).2
  have hd : d * conj d = 1 := slotDir_mul_conj _
  have hd' : d' * conj d' = 1 := slotDir_mul_conj _
  have hr : ((‖w‖⁻¹ - 1 : ℝ) : ℂ) * (((1 - ‖w‖)⁻¹ - 1 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← ofReal_one, ofReal_inj]
    field_simp
    ring
  simp only [map_mul, conj_conj, conj_ofReal]
  linear_combination (d' * conj d' * (d * conj d) * w) * hr + (d' * conj d' * w) * hd +
    w * hd' + hw

/-- The overlap lies in the region. -/
theorem handleOverlap_subset : G.handleOverlap ⊆ G.handleDomain := by
  have hR := G.sixteen_le_outerRadius
  rintro z ((hz | hz) | hz)
  · refine ⟨hz.2, ?_, fun h => ?_⟩
    · by_contra hc
      linarith [(G.near_hole (z := z) (by linarith)).1, hz.1]
    · by_contra hc
      linarith [(G.near_port (z := z) (h := h) (by linarith)).1, hz.1]
  · exact ⟨by linarith [(G.near_hole (z := z) (by linarith [hz.2])).1], hz.1,
      fun h => by linarith [(G.near_hole (z := z) (by linarith [hz.2])).2 h]⟩
  · obtain ⟨h, hz⟩ := mem_iUnion.1 hz
    have hn := G.near_port (z := z) (h := h) (by linarith [hz.2])
    refine ⟨by linarith, by linarith, fun h' => ?_⟩
    by_contra hc
    obtain rfl := G.port_unique hz.2 (show ‖z - G.port h'‖ < 2 / 3 by linarith)
    exact hc hz.1

/-- An open round annulus is open. -/
theorem isOpen_norm_annulus (c : ℂ) (a b : ℝ) : IsOpen {z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b} :=
  (isOpen_Ioo (a := a) (b := b)).preimage (f := fun z : ℂ => ‖z - c‖) (by fun_prop)

/-- The annulus at the rim is open. -/
theorem isOpen_rimAnnulus : IsOpen G.rimAnnulus := by
  simpa [rimAnnulus] using isOpen_norm_annulus 0 G.outerRadius (2 * G.outerRadius)

/-- The annulus round `-4` is open. -/
theorem isOpen_holeAnnulus : IsOpen holeAnnulus := by
  simpa [holeAnnulus] using isOpen_norm_annulus (-4) (1 / 4) (1 / 2)

/-- The annulus round a port is open. -/
theorem isOpen_portAnnulus (h : Fin G.numArrows × Fin 4) : IsOpen (G.portAnnulus h) :=
  isOpen_norm_annulus _ _ _

/-- The region is open. -/
theorem isOpen_handleDomain : IsOpen G.handleDomain := by
  simp only [handleDomain, ofPred_and, ofPred_forall]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (isOpen_iInter_of_finite fun h => ?_))
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The overlap is open. -/
theorem isOpen_handleOverlap : IsOpen G.handleOverlap :=
  (G.isOpen_rimAnnulus.union isOpen_holeAnnulus).union (isOpen_iUnion G.isOpen_portAnnulus)

/-- The three kinds of points of the overlap, with what the involution does to each. -/
theorem handleOverlap_cases {z : ℂ} (hz : z ∈ G.handleOverlap) :
    (z ∈ G.rimAnnulus ∧ G.handleFlip z ∈ holeAnnulus ∧
      G.handleFlip =ᶠ[𝓝 z] fun w => ((4 * G.outerRadius)⁻¹ : ℝ) * w - 4) ∨
    (z ∈ holeAnnulus ∧ G.handleFlip z ∈ G.rimAnnulus ∧
      G.handleFlip =ᶠ[𝓝 z] fun w => ((4 * G.outerRadius : ℝ) : ℂ) * (w + 4)) ∨
    ∃ h, z ∈ G.portAnnulus h ∧ G.handleFlip z ∈ G.portAnnulus (G.edgeFun h) ∧
      G.handleFlip =ᶠ[𝓝 z] G.portMap h := by
  have hR := G.outerRadius_pos
  rcases hz with (hz | hz) | hz
  · refine .inl ⟨hz, ?_, eventually_of_mem (G.isOpen_rimAnnulus.mem_nhds hz)
      fun w hw => G.handleFlip_of_rim hw.1⟩
    rw [G.handleFlip_of_rim hz.1, holeAnnulus, mem_ofPred_eq, sub_add_cancel, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · refine .inr (.inl ⟨hz, ?_, eventually_of_mem (isOpen_holeAnnulus.mem_nhds hz)
      fun w hw => G.handleFlip_of_hole hw.2⟩)
    rw [G.handleFlip_of_hole hz.2, rimAnnulus, mem_ofPred_eq, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    constructor <;> nlinarith [hz.1, hz.2]
  · obtain ⟨h, hz⟩ := mem_iUnion.1 hz
    exact .inr (.inr ⟨h, hz, G.handleFlip_of_port hz.2 ▸ G.portMap_mem hz,
      eventually_of_mem ((G.isOpen_portAnnulus h).mem_nhds hz)
        fun w hw => G.handleFlip_of_port hw.2⟩)

/-- The involution maps the overlap to itself. -/
theorem mapsTo_handleFlip : MapsTo G.handleFlip G.handleOverlap G.handleOverlap := fun z hz => by
  rcases G.handleOverlap_cases hz with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h', -, h, -⟩
  exacts [.inl (.inr h), .inl (.inl h), .inr (mem_iUnion.2 ⟨_, h⟩)]

/-- The involution is its own inverse on the overlap. -/
theorem handleFlip_handleFlip {z : ℂ} (hz : z ∈ G.handleOverlap) :
    G.handleFlip (G.handleFlip z) = z := by
  have hR := G.outerRadius_pos
  rcases G.handleOverlap_cases hz with ⟨hz, h, -⟩ | ⟨hz, h, -⟩ | ⟨h', hz, h, -⟩
  · rw [G.handleFlip_of_hole h.2, G.handleFlip_of_rim hz.1, sub_add_cancel, ← mul_assoc,
      ← ofReal_mul, mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]
  · rw [G.handleFlip_of_rim h.1, G.handleFlip_of_hole hz.2, ← mul_assoc, ← ofReal_mul,
      inv_mul_cancel₀ (by positivity), ofReal_one, one_mul, add_sub_cancel_right]
  · rw [G.handleFlip_of_port h.2, G.handleFlip_of_port hz.2, G.portMap_portMap hz]

/-- The involution moves every point by a fixed distance at least. -/
theorem dist_handleFlip {z : ℂ} (hz : z ∈ G.handleOverlap) :
    1 / 15 ≤ dist z (G.handleFlip z) := by
  have hR := G.sixteen_le_outerRadius
  rw [dist_eq_norm]
  rcases G.handleOverlap_cases hz with ⟨hz, h, -⟩ | ⟨hz, h, -⟩ | ⟨h', hz, h, -⟩
  · linarith [(G.near_hole (h.2.le.trans (by norm_num))).1, hz.1,
      norm_le_norm_add_norm_sub' z (G.handleFlip z)]
  · linarith [(G.near_hole (hz.2.le.trans (by norm_num))).1, h.1,
      norm_le_norm_add_norm_sub' (G.handleFlip z) z, norm_sub_rev z (G.handleFlip z)]
  · linarith [G.port_separated (G.edgeFun_ne h'), hz.2, h.2,
      norm_sub_le_norm_sub_add_norm_sub (G.port (G.edgeFun h')) z (G.port h'),
      norm_sub_le_norm_sub_add_norm_sub (G.port (G.edgeFun h')) (G.handleFlip z) z,
      norm_sub_rev (G.port (G.edgeFun h')) (G.handleFlip z), norm_sub_rev z (G.handleFlip z)]

/-- A port map is smooth away from the centre of its port. -/
theorem contDiffAt_portMap {z : ℂ} {h : Fin G.numArrows × Fin 4} (hz : z - G.port h ≠ 0) :
    ContDiffAt ℝ ∞ (G.portMap h) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w - G.port h‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ hz
  unfold portMap turnInside
  exact contDiffAt_const.add (contDiffAt_const.mul
    ((conjCLE.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)).mul
      (ofRealCLM.contDiff.contDiffAt.comp z
        ((h₁.inv (norm_ne_zero_iff.2 hz)).sub contDiffAt_const))))

/-- The involution is smooth on the overlap. -/
theorem contDiffAt_handleFlip {z : ℂ} (hz : z ∈ G.handleOverlap) :
    ContDiffAt ℝ ∞ G.handleFlip z := by
  rcases G.handleOverlap_cases hz with ⟨-, -, he⟩ | ⟨-, -, he⟩ | ⟨h', hz, -, he⟩
  · exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) he
  · exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) he
  · exact ((G.contDiffAt_portMap (norm_pos_iff.1 (by linarith [hz.1]))).congr_of_eventuallyEq he)

/-- Multiplication by a complex number has determinant its squared modulus. -/
theorem det_lsmul (c : ℂ) :
    LinearMap.det (ContinuousLinearMap.mul ℝ ℂ c).toLinearMap = normSq c := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, normSq_apply]

/-- Inside the unit disc the exchange has positive Jacobian determinant. -/
theorem exists_hasFDerivAt_turnInside {w : ℂ} (h₀ : w ≠ 0) (h₁ : ‖w‖ < 1) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt turnInside L w ∧ 0 < LinearMap.det L.toLinearMap := by
  have hu : 0 < ‖w‖ := norm_pos_iff.2 h₀
  have hnorm : HasFDerivAt (fun x : ℂ => ‖x‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
    have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt (by positivity)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => (Real.sqrt_sq
      (norm_nonneg x)).symm)).congr_fderiv ?_
    rw [Real.sqrt_sq hu.le]
    ext v
    simp
    field_simp
  have hs := ((hasDerivAt_inv hu.ne').hasFDerivAt.comp w hnorm).sub_const (1 : ℝ)
  have h := conjCLE.hasFDerivAt.mul (ofRealCLM.hasFDerivAt.comp w hs)
  refine ⟨_, h, ?_⟩
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.inner, -ofReal_pow]
  have hsq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [← normSq_eq_norm_sq, normSq_apply]
  field_simp
  have key : (-w.re ^ 2 + ‖w‖ ^ 2 * (1 - ‖w‖)) * (w.im ^ 2 + ‖w‖ ^ 2 * (‖w‖ - 1)) +
      w.re ^ 2 * w.im ^ 2 = ‖w‖ ^ 5 * (1 - ‖w‖) := by
    linear_combination -(‖w‖ ^ 2 * (1 - ‖w‖)) * hsq
  nlinarith [key, mul_pos (pow_pos hu 5) (sub_pos.2 h₁)]

/-- The involution preserves the orientation of the plane. -/
theorem det_fderiv_handleFlip {z : ℂ} (hz : z ∈ G.handleOverlap) :
    0 < LinearMap.det (fderiv ℝ G.handleFlip z).toLinearMap := by
  have hR := G.outerRadius_pos
  rcases G.handleOverlap_cases hz with ⟨-, -, he⟩ | ⟨-, -, he⟩ | ⟨h, hz, -, he⟩
  · have hd := (ContinuousLinearMap.mul ℝ ℂ
      (((4 * G.outerRadius)⁻¹ : ℝ) : ℂ)).hasFDerivAt.sub_const (x := z) (4 : ℂ)
    rw [show fderiv ℝ G.handleFlip z = _ from he.fderiv_eq.trans hd.fderiv, det_lsmul]
    exact normSq_pos.2 (ofReal_ne_zero.2 (by positivity))
  · have hd := ((ContinuousLinearMap.mul ℝ ℂ (((4 * G.outerRadius : ℝ)) : ℂ)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (4 : ℂ)))
    rw [show fderiv ℝ G.handleFlip z = _ from he.fderiv_eq.trans hd.fderiv,
      ContinuousLinearMap.comp_id, det_lsmul]
    exact normSq_pos.2 (ofReal_ne_zero.2 (by positivity))
  · have hn : z - G.port h ≠ 0 := norm_pos_iff.1 (by linarith [hz.1])
    obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_turnInside hn (by linarith [hz.2])
    have hd := ((ContinuousLinearMap.mul ℝ ℂ
      (slotDir h.2 * slotDir (G.edgeFun h).2)).hasFDerivAt.comp z
      (hL.comp z ((hasFDerivAt_id z).sub_const (G.port h)))).const_add (G.port (G.edgeFun h))
    rw [show fderiv ℝ G.handleFlip z = _ from he.fderiv_eq.trans hd.fderiv,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      det_lsmul]
    exact mul_pos (normSq_pos.2 (mul_ne_zero (slotDir_ne_zero _) (slotDir_ne_zero _))) hdet

/-- The graph of the involution is closed in the square of the region. -/
theorem isClosed_handleGraph :
    IsClosed {p : G.handleDomain × G.handleDomain |
      (p.1 : ℂ) ∈ G.handleOverlap ∧ G.handleFlip p.1 = p.2} := by
  have hR := G.outerRadius_pos
  let S : Set (ℂ × ℂ) := {p | G.outerRadius ≤ ‖p.1‖ ∧
      p.2 + 4 = ((4 * G.outerRadius)⁻¹ : ℝ) * p.1} ∪
    {p | ‖p.1 + 4‖ ≤ 1 / 2 ∧ p.2 = ((4 * G.outerRadius : ℝ) : ℂ) * (p.1 + 4)} ∪
    ⋃ h, {p | ‖p.1 - G.port h‖ ≤ 2 / 3 ∧
      ‖p.1 - G.port h‖ + ‖p.2 - G.port (G.edgeFun h)‖ = 1 ∧
      (‖p.1 - G.port h‖ : ℂ) * (p.2 - G.port (G.edgeFun h)) =
        slotDir h.2 * slotDir (G.edgeFun h).2 * conj (p.1 - G.port h) *
          ((1 - ‖p.1 - G.port h‖ : ℝ) : ℂ)}
  have hS : IsClosed S := by
    refine (IsClosed.union ?_ ?_).union (isClosed_iUnion_of_finite fun h => ?_)
    · simp only [ofPred_and]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [ofPred_and]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [ofPred_and]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
  have he : {p : G.handleDomain × G.handleDomain |
      (p.1 : ℂ) ∈ G.handleOverlap ∧ G.handleFlip p.1 = p.2} =
      (fun p : G.handleDomain × G.handleDomain => ((p.1 : ℂ), (p.2 : ℂ))) ⁻¹' S := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [mem_ofPred_eq, mem_preimage, S, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hA, rfl⟩
      rcases G.handleOverlap_cases hA with ⟨hz, -, -⟩ | ⟨hz, -, -⟩ | ⟨h, hz, -, -⟩
      · exact .inl (.inl ⟨hz.1.le, by rw [G.handleFlip_of_rim hz.1, sub_add_cancel]⟩)
      · exact .inl (.inr ⟨hz.2.le, G.handleFlip_of_hole hz.2⟩)
      · have h₀ : 0 < ‖a - G.port h‖ := by linarith [hz.1]
        refine .inr ⟨h, hz.2.le, ?_, ?_⟩
        · rw [G.handleFlip_of_port hz.2, G.norm_portMap_sub h₀ (by linarith [hz.2])]
          ring
        · have h' : (‖a - G.port h‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₀.ne'
          rw [G.handleFlip_of_port hz.2, portMap, add_sub_cancel_left, turnInside]
          push_cast
          field_simp
    · rintro ((⟨hz, he⟩ | ⟨hz, he⟩) | ⟨h, hz, hsum, he⟩)
      · have hlt : G.outerRadius < ‖a‖ := by
          refine lt_of_le_of_ne hz fun e => ?_
          have := hb.2.1
          rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← e] at this
          field_simp at this
          linarith
        exact ⟨.inl (.inl ⟨hlt, ha.1⟩),
          by rw [G.handleFlip_of_rim hlt, ← he, add_sub_cancel_right]⟩
      · have hlt : ‖a + 4‖ < 1 / 2 := by
          refine lt_of_le_of_ne hz fun e => ?_
          have := hb.1
          rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), e] at this
          linarith
        exact ⟨.inl (.inr ⟨ha.2.1, hlt⟩), by rw [G.handleFlip_of_hole hlt, ← he]⟩
      · have hlt : ‖a - G.port h‖ < 2 / 3 := by linarith [hb.2.2 (G.edgeFun h)]
        refine ⟨.inr (mem_iUnion.2 ⟨h, ha.2.2 h, hlt⟩), ?_⟩
        have h' : (‖a - G.port h‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [ha.2.2 h])
        rw [G.handleFlip_of_port hlt, portMap, turnInside, ← eq_sub_iff_add_eq']
        refine mul_left_cancel₀ h' (Eq.trans ?_ he.symm)
        push_cast
        field_simp
  exact he ▸ hS.preimage (by fun_prop)

/-- The compact part of the plane region that meets every class. -/
def handleCore : Set ℂ :=
  {z | ‖z‖ ≤ 3 / 2 * G.outerRadius ∧ 3 / 8 ≤ ‖z + 4‖ ∧ ∀ h, 1 / 2 ≤ ‖z - G.port h‖}

/-- The core is compact. -/
theorem isCompact_handleCore : IsCompact G.handleCore := by
  refine (isCompact_closedBall (0 : ℂ) (3 / 2 * G.outerRadius)).of_isClosed_subset ?_
    fun z hz => by simpa using hz.1
  simp only [handleCore, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_iInter fun h => ?_))
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

/-- The core lies in the region. -/
theorem handleCore_subset : G.handleCore ⊆ G.handleDomain := fun z hz =>
  ⟨by linarith [hz.1, G.outerRadius_pos], by linarith [hz.2.1], fun h => by linarith [hz.2.2 h]⟩

/-- Every point of the region is in the core or goes into it. -/
theorem handleDomain_covered {z : ℂ} (hz : z ∈ G.handleDomain) :
    z ∈ G.handleCore ∨ z ∈ G.handleOverlap ∧ G.handleFlip z ∈ G.handleCore := by
  have hR := G.sixteen_le_outerRadius
  rcases lt_or_ge (3 / 2 * G.outerRadius) ‖z‖ with h₁ | h₁
  · have h₁' : G.outerRadius < ‖z‖ := by linarith
    have hb : ‖G.handleFlip z + 4‖ = ‖z‖ / (4 * G.outerRadius) := by
      rw [G.handleFlip_of_rim h₁', sub_add_cancel, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), inv_mul_eq_div]
    have h2 : ‖z‖ / (4 * G.outerRadius) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [hz.1]
    have h3 : 3 / 8 ≤ ‖z‖ / (4 * G.outerRadius) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hn := G.near_hole (z := G.handleFlip z) (by rw [hb]; linarith)
    exact .inr ⟨.inl (.inl ⟨h₁', hz.1⟩), by linarith [hn.1], by rw [hb]; exact h3,
      fun h => by linarith [hn.2 h]⟩
  rcases lt_or_ge ‖z + 4‖ (3 / 8) with h₂ | h₂
  · have hb : ‖G.handleFlip z‖ = 4 * G.outerRadius * ‖z + 4‖ := by
      rw [G.handleFlip_of_hole (by linarith), norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hz2 := hz.2.1
    have hlow : G.outerRadius < ‖G.handleFlip z‖ := by rw [hb]; nlinarith
    refine .inr ⟨.inl (.inr ⟨hz2, by linarith⟩), by rw [hb]; nlinarith, ?_, fun h => ?_⟩
    · by_contra hc
      linarith [(G.near_hole (z := G.handleFlip z) (by linarith)).1]
    · by_contra hc
      linarith [(G.near_port (z := G.handleFlip z) (h := h) (by linarith)).1]
  by_cases h₃ : ∃ h, ‖z - G.port h‖ < 1 / 2
  · obtain ⟨h, h₃⟩ := h₃
    have hlt : ‖z - G.port h‖ < 2 / 3 := by linarith
    have hb : ‖G.handleFlip z - G.port (G.edgeFun h)‖ = 1 - ‖z - G.port h‖ := by
      rw [G.handleFlip_of_port hlt, G.norm_portMap_sub (by linarith [hz.2.2 h]) (by linarith)]
    have hn := G.near_port (z := G.handleFlip z) (h := G.edgeFun h)
      (by rw [hb]; linarith [hz.2.2 h])
    refine .inr ⟨.inr (mem_iUnion.2 ⟨h, hz.2.2 h, hlt⟩), by linarith [hn.1], by linarith [hn.2],
      fun h' => ?_⟩
    by_contra hc
    have : G.edgeFun h = h' :=
      G.port_unique (z := G.handleFlip z) (by rw [hb]; linarith [hz.2.2 h]) (by linarith)
    subst this
    linarith
  · push Not at h₃
    exact .inl ⟨h₁, h₂, h₃⟩

/-- The complex numbers as the Euclidean plane. -/
abbrev toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr

/-- The folding of the plane region into the surface with a handle for each edge. -/
def handleGluing : InvolutionGluing where
  domain := ⟨toPlane.symm ⁻¹' G.handleDomain,
    G.isOpen_handleDomain.preimage toPlane.symm.continuous⟩
  overlap := toPlane.symm ⁻¹' G.handleOverlap
  flip z := toPlane (G.handleFlip (toPlane.symm z))
  core := toPlane '' G.handleCore
  isOpen_overlap := G.isOpen_handleOverlap.preimage toPlane.symm.continuous
  overlap_subset := preimage_mono G.handleOverlap_subset
  mapsTo_flip z hz := by
    rw [mem_preimage, LinearIsometryEquiv.symm_apply_apply]
    exact G.mapsTo_handleFlip hz
  flip_flip z hz := by
    rw [LinearIsometryEquiv.symm_apply_apply, G.handleFlip_handleFlip hz,
      LinearIsometryEquiv.apply_symm_apply]
  contDiffOn_flip z hz := (toPlane.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    ((G.contDiffAt_handleFlip hz).comp z
      toPlane.symm.toContinuousLinearEquiv.contDiff.contDiffAt)).contDiffWithinAt
  det_pos z hz := by
    have h₁ : DifferentiableAt ℝ G.handleFlip (toPlane.symm z) :=
      (G.contDiffAt_handleFlip hz).differentiableAt (by simp)
    have hd := (toPlane.toContinuousLinearEquiv.hasFDerivAt).comp z
      (h₁.hasFDerivAt.comp z toPlane.symm.toContinuousLinearEquiv.hasFDerivAt)
    rw [show fderiv ℝ (fun w => toPlane (G.handleFlip (toPlane.symm w))) z = _ from hd.fderiv]
    refine lt_of_lt_of_eq (G.det_fderiv_handleFlip hz) ?_
    exact (LinearMap.det_conj _ toPlane.toLinearEquiv).symm
  exists_gap := ⟨1 / 15, by norm_num, fun z hz => by
    rw [← toPlane.symm.dist_map, LinearIsometryEquiv.symm_apply_apply]
    exact G.dist_handleFlip hz⟩
  isClosed_graph := by
    let φ : ↥(toPlane.symm ⁻¹' G.handleDomain) → G.handleDomain :=
      fun z => ⟨toPlane.symm z, z.2⟩
    have hφ : Continuous φ :=
      (toPlane.symm.continuous.comp continuous_subtype_val).subtype_mk _
    refine (congrArg IsClosed ?_).mp (G.isClosed_handleGraph.preimage (hφ.prodMap hφ))
    ext p
    simp only [mem_ofPred_eq, mem_preimage, φ, Prod.map_fst, Prod.map_snd]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h; rw [h, LinearIsometryEquiv.apply_symm_apply]
    · intro h; rw [← h, LinearIsometryEquiv.symm_apply_apply]
  isCompact_core := G.isCompact_handleCore.image toPlane.continuous
  core_subset := by
    rintro - ⟨z, hz, rfl⟩
    simpa using G.handleCore_subset hz
  covers z hz := by
    rcases G.handleDomain_covered hz with h | ⟨h, h'⟩
    · exact .inl ⟨_, h, toPlane.apply_symm_apply z⟩
    · exact .inr ⟨h, _, h', rfl⟩

end Canon.GaussDiagram

end
