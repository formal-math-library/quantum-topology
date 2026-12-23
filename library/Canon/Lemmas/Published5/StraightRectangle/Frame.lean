/-
The straight rectangle has a frame, and its operator is the Cauchy-Riemann operator.
-/
import Canon.Lemmas.Published5.RegularRectangle.Frames
import Canon.Lemmas.Published5.StraightRectangle.Direction
import Canon.Lemmas.Published5.StraightRectangle.Disk
import Canon.Lemmas.Published5.StraightRectangle.Target

/-!
# The frame of the straight rectangle

## Main definitions

* `Published5.StraightRectangle.straightRep`: the map onto the straight rectangle, with the frame
  given by the direction of its velocity.

## Main results

* `Published5.StraightRectangle.isRectangleFrame_straightRep`: this is a frame along the rectangle.
-/

open scoped ContDiff Real Topology ComplexConjugate Manifold
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle

noncomputable section

namespace Published5.StraightRectangle

variable {h k : ℝ} {d : ℕ}

/-- The map `m` in all entries, with the frame given by the direction of its velocity. -/
def straightRep (d : ℕ) (h : ℝ) (m : ℝ × ℝ → ℂ) : StripRep d (Fin d → ℂ) :=
  (fun p _ => m p, fun p => turn d (direction h p), fun p => turn d (direction h p)⁻¹,
    fun p => turn d ((direction h p)⁻¹ * dbar (direction h) p))

variable {m : ℝ × ℝ → ℂ}

theorem frameStructure_straightRep (p : ℝ × ℝ) :
    frameStructure (straightRep d h m) (flat d) p = turn d I := by
  refine ContinuousLinearMap.ext fun v => funext fun j => ?_
  show (direction h p)⁻¹ * (I * (direction h p * v j)) = I * v j
  have := direction_ne_zero h p
  field_simp

/-- In a frame in which the structure is the multiplication by `i` the operator is the
Cauchy-Riemann operator, if the potential is that of the frame. -/
theorem rectangleOperator_turn {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {r : StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {D : ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hr : frameStructure r K p = turn d I)
    (hB : r.potential p = turn d ((D p)⁻¹ * dbar D p)) (hD0 : D p ≠ 0)
    (hD : DifferentiableWithinAt ℝ D strip p) (hp : p ∈ strip \ {(0, 0), (0, h)})
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : DifferentiableWithinAt ℝ ξ strip p) (j : Fin d) :
    rectangleOperator r K h ξ p j = triangleWeight (p - (0, h)) * triangleWeight p *
      ((D p)⁻¹ * dbar (fun q => D q * ξ q j) p) := by
  rw [rectangleOperator_of_mem hp, hr, hB]
  have h1 := hasFDerivWithinAt_pi'.1 hξ.hasFDerivWithinAt j
  have h2 : dbar (fun q => ξ q j) p =
      fderivWithin ℝ ξ strip p (1, 0) j + I * fderivWithin ℝ ξ strip p (0, 1) j := by
    rw [dbar, h1.fderivWithin (uniqueDiffOn_strip p hp.1)]
    rfl
  rw [dbar_mul hp.1 hD h1.differentiableWithinAt, h2]
  show ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ) *
    (fderivWithin ℝ ξ strip p (1, 0) j + I * fderivWithin ℝ ξ strip p (0, 1) j +
      (D p)⁻¹ * dbar D p * ξ p j) = _
  rw [ofReal_mul]
  congr 1
  field_simp

/-- The operator of the frame is the Cauchy-Riemann operator. -/
theorem rectangleOperator_straightRep {ξ : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ}
    (hp : p ∈ strip \ {(0, 0), (0, h)}) (hξ : DifferentiableWithinAt ℝ ξ strip p) (j : Fin d) :
    rectangleOperator (straightRep d h m) (flat d) h ξ p j =
      triangleWeight (p - (0, h)) * triangleWeight p *
        ((direction h p)⁻¹ * dbar (fun q => direction h q * ξ q j) p) :=
  rectangleOperator_turn (frameStructure_straightRep p) rfl (direction_ne_zero h p)
    (differentiableWithinAt_marked (contDiffOn_direction h) hp) hp hξ j

theorem differentiableWithinAt_direction (h : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ strip \ {(0, 0), (0, h)}) : DifferentiableWithinAt ℝ (direction h) strip p :=
  differentiableWithinAt_marked (contDiffOn_direction h) hp

/-- On the edges the directions are horizontal or vertical. -/
theorem direction_edge (hh : 0 < h) (t : ℝ) : direction h (1, t) = 1 ∧
    (t < 0 → direction h (0, t) = I) ∧ (0 < t → t < h → direction h (0, t) = 1) ∧
    (h < t → direction h (0, t) = -I) := by
  have key : ∀ {r : ℝ} {c : ℂ}, 0 < r → ‖c‖ = 1 → (‖(r * c : ℂ)‖ / (r * c) : ℂ) = c⁻¹ :=
    fun {r c} hr hc => by
      rw [norm_mul, hc, mul_one, norm_real, Real.norm_of_nonneg hr.le,
        div_mul_cancel_left₀ (ofReal_ne_zero.2 hr.ne')]
  obtain ⟨h1, h2, h3⟩ := exists_slowness_left hh t
  refine ⟨?_, fun ht => ?_, fun ht ht' => ?_, fun ht => ?_⟩
  · obtain ⟨r, hr, e⟩ := exists_slowness_right h t
    rw [direction, e, ← mul_one (r : ℂ), key hr norm_one, inv_one]
  · obtain ⟨r, hr, e⟩ := h3 ht
    rw [direction, e, ← mul_neg, key hr (by simp), inv_neg, inv_I, neg_neg]
  · obtain ⟨r, hr, e⟩ := h1 ht ht'
    rw [direction, e, ← mul_one (r : ℂ), key hr norm_one, inv_one]
  · obtain ⟨r, hr, e⟩ := h2 ht
    rw [direction, e, key hr (by simp), inv_I]

/-- The frame carries the real vectors to the tangent spaces of the products of lines. -/
theorem image_turn {c : ℂ} (L : ℂ →L[ℝ] ℝ) {a : ℝ} {q : Fin d → ℂ} (hq : ∀ j, L (q j) = a)
    (hc : c ≠ 0) (hL : ∀ z : ℂ, L (c * z) = 0 ↔ z.im = 0) :
    turn d c '' realVectors d = tangentVectors {w : Fin d → ℂ | ∀ j, L (w j) = a} q := by
  ext v
  rw [mem_tangentVectors_iff L hq]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact (hL _).2 (hx j)
  · intro hv
    have e : ∀ j, c * (c⁻¹ * v j) = v j := fun j => mul_inv_cancel_left₀ hc _
    exact ⟨turn d c⁻¹ v, fun j => (hL _).1 ((congrArg L (e j)).trans (hv j)), funext e⟩

theorem scaleBy_turn_I (c : ℂ) : scaleBy c (turn d I) = turn d c := by
  refine ContinuousLinearMap.ext fun v => funext fun j => ?_
  show c.re • v j + c.im • (I * v j) = c * v j
  conv_rhs => rw [← re_add_im c]
  simp only [real_smul]
  ring

/-- The end at the end `σ` of the strip. -/
theorem hasEnd_straightRep {σ : ℤˣ} {z : ℂ} (hz : EndLimit m (fun _ => z) σ) :
    (straightRep d h m).HasEnd (fun _ => z) σ := by
  obtain ⟨l, hl, hl0, hK⟩ := exists_endLimit_slowness h σ
  obtain ⟨l', hl', hl0', hD⟩ := exists_endLimit_direction
    (e := fun p => Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2)))) (fun _ => Real.exp_pos _) hK hl hl0
  exact hasEnd_of_endLimit (R := 0) (hz.comp_contDiff (Φ := fun w (_ : Fin d) => w)
    (contDiff_pi.2 fun _ => contDiff_id)).convergesAtEnd hD hl' hl0' (fun _ _ _ => rfl)
      fun _ _ _ => rfl

/-- The potential of such a frame in the coordinates of a marked point. -/
theorem potential_vertexRep {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {r : StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {D : ℝ × ℝ → ℂ}
    {q : ℝ × ℝ} (hq : q ∈ strip) (hq0 : q.2 < 0)
    (hr : frameStructure r K (cornerPoint q + (0, k)) = turn d I)
    (hB : r.potential (cornerPoint q + (0, k)) =
      turn d ((D (cornerPoint q + (0, k)))⁻¹ * dbar D (cornerPoint q + (0, k))))
    (hD : DifferentiableWithinAt ℝ D strip (cornerPoint q + (0, k))) :
    (vertexRep r K k).potential q = turn d ((D (cornerPoint q + (0, k)))⁻¹ *
      dbar (fun q => D (cornerPoint q + (0, k))) q) := by
  have h3 : DifferentiableWithinAt ℝ (fun p => D (p + (0, k))) strip (cornerPoint q) :=
    hD.comp (cornerPoint q) (differentiableWithinAt_id.add_const _)
      (show MapsTo (fun p : ℝ × ℝ => p + (0, k)) strip strip
        from fun p hp => ⟨by simpa using hp.1, mem_univ _⟩)
  have h4 : dbar (fun q => D (cornerPoint q + (0, k))) q =
      conj (cornerDerivative q) * dbar D (cornerPoint q + (0, k)) :=
    (dbar_comp_cornerPoint hq hq0 h3).trans (by rw [dbar_comp_add])
  show (scaleBy (conj (cornerDerivative q)) (frameStructure r K (cornerPoint q + (0, k)))).comp
    (r.potential (cornerPoint q + (0, k))) = _
  rw [hr, hB, scaleBy_turn_I, turn_comp, h4]
  congr 1
  ring

/-- The end at a marked point. -/
theorem hasEnd_vertexRep (hh : 0 < h) (hk : k = 0 ∨ k = h) {z : ℂ}
    (hz : EndLimit (fun q => m (cornerPoint q + (0, k))) (fun _ => z) (-1)) :
    (vertexRep (straightRep d h m) (flat d) k).HasEnd (fun _ => z) (-1) := by
  obtain ⟨l, hl, hl0, hK⟩ := exists_endLimit_slowness_corner hh hk
  obtain ⟨l', hl', hl0', hD⟩ := exists_endLimit_direction
    (e := fun p => Real.exp (-(π / 2 * p.2))) (fun _ => Real.exp_pos _) hK hl hl0
  obtain ⟨T, -, hT⟩ := exists_corner_mem hh hk
  refine hasEnd_of_endLimit (R := T) (hz.comp_contDiff (Φ := fun w (_ : Fin d) => w)
    (contDiff_pi.2 fun _ => contDiff_id)).convergesAtEnd hD hl' hl0' (fun _ _ _ => rfl)
      fun q hq ht => ?_
  obtain ⟨h1, h2⟩ := hT q hq (by simpa using ht)
  exact potential_vertexRep (r := straightRep d h m) (K := flat d) (D := direction h) hq h1
    (frameStructure_straightRep _) rfl (differentiableWithinAt_direction h h2)

/-- **The frame along the straight rectangle.** -/
theorem isRectangleFrame_straightRep (hh : 0 < h) {A B : ℝ}
    {u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)}
    (hu : ∀ p ∈ strip \ {(0, 0), (0, h)}, diskExtension u (stripPoint p) = fun _ => m p)
    (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p)
    (he : ∀ t : ℝ, (m (1, t)).im = 0 ∧ (t < 0 → (m (0, t)).re = 0) ∧
      (0 < t → t < h → (m (0, t)).im = A) ∧ (h < t → (m (0, t)).re = B))
    (hx : EndLimit m (fun _ => 0) (-1))
    (hy : EndLimit (fun q => m (cornerPoint q + (0, 0))) (fun _ => A * I) (-1))
    (hv : EndLimit (fun q => m (cornerPoint q + (0, h))) (fun _ => B + A * I) (-1))
    (hw : EndLimit m (fun _ => B) 1) :
    IsRectangleFrame (straightRep d h m) (flat d) h (level d 0) (column d 0) (level d A)
      (column d B) 0 (fun _ => A * I) (fun _ => B + A * I) (fun _ => B) u := by
  have hms := contDiffOn_map hm
  refine ⟨fun p hp => (hu p hp).symm, fun p _ => ⟨?_, ?_⟩, ?_, ?_, fun t => ⟨?_, fun ht => ?_,
    fun ht ht' => ?_, fun ht => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun ξ hξ p hp => ?_⟩
  · exact (turn_comp _ _).trans (by rw [mul_inv_cancel₀ (direction_ne_zero h p), turn_one])
  · exact (turn_comp _ _).trans (by rw [inv_mul_cancel₀ (direction_ne_zero h p), turn_one])
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨(((contDiffOn_pi.2 fun _ => hms).comp contDiffOn_fst fun a ha => ha.1) b
      hb).contMDiffWithinAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    refine contMDiffWithinAt_iff_contDiffWithinAt.2 (ContDiffWithinAt.clm_apply ?_
      contDiffWithinAt_snd)
    exact ((turn d).contDiff.comp_contDiffOn ((contDiffOn_direction h).comp contDiffOn_fst
      fun a ha => ha.1)) b hb
  · exact (turn d).contDiff.comp_contDiffOn (((contDiffOn_direction h).inv
      fun p _ => direction_ne_zero h p).mul (contDiffOn_dbar (contDiffOn_direction h)))
  · show turn d (direction h (1, t)) '' _ = _
    rw [(direction_edge hh t).1]
    exact image_turn imCLM (fun _ => (he t).1) one_ne_zero (by simp)
  · show turn d (direction h (0, t)) '' _ = _
    rw [(direction_edge hh t).2.1 ht]
    exact image_turn reCLM (fun _ => (he t).2.1 ht) I_ne_zero (by simp)
  · show turn d (direction h (0, t)) '' _ = _
    rw [(direction_edge hh t).2.2.1 ht ht']
    exact image_turn imCLM (fun _ => (he t).2.2.1 ht ht') one_ne_zero (by simp)
  · show turn d (direction h (0, t)) '' _ = _
    rw [(direction_edge hh t).2.2.2 ht]
    exact image_turn reCLM (fun _ => (he t).2.2.2 ht) (neg_ne_zero.2 I_ne_zero) (by simp)
  · exact hasEnd_straightRep hx
  · exact hasEnd_vertexRep hh (Or.inl rfl) hy
  · exact hasEnd_vertexRep hh (Or.inr rfl) hv
  · exact hasEnd_straightRep hw
  · have hpS := mem_rectangleStrip_of_mem_interior (h := h) hp
    have hS : rectangleStrip h ∈ 𝓝 p := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => mem_rectangleStrip_of_mem_interior hq
    have hξd : DifferentiableAt ℝ ξ p := (hξ.1.2.1.contDiffAt hS).differentiableAt (by simp)
    have hνd : DifferentiableAt ℝ (fun q => (straightRep d h m).frame q (ξ q)) p :=
      ((turn d).differentiableAt.comp p (((contDiffOn_direction h).contDiffAt
        hS).differentiableAt (by simp))).clm_apply hξd
    rw [linearizedEquation_flat]
    funext j
    show direction h p * rectangleOperator (straightRep d h m) (flat d) h ξ p j = _
    have h1 : fderivWithin ℝ (fun q => direction h q * ξ q j) strip p = _ :=
      (hasFDerivAt_pi'.1 hνd.hasFDerivAt j).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_strip p hpS.1)
    rw [rectangleOperator_straightRep hpS hξd.differentiableWithinAt, dbar, h1, mul_left_comm,
      mul_inv_cancel_left₀ (direction_ne_zero h p), ← ofReal_mul, ← real_smul]
    rfl

end Published5.StraightRectangle

end
