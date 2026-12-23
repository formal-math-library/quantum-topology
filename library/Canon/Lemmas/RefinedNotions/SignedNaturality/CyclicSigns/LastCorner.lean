/-
The orientations of triangles in frames that are turned at the last corner.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.TrianglePaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.CornerEdges

/-!
# Frames turned at the last corner

Let two triples of frames along three subsets be equal at the first two corners of a triangle, and
at the last one be joined by a turn.  Then the operator over the triangle has the same orientation
in both up to a sign that depends on the turn alone.

## Main definitions

* `RefinedNotions.SignedNaturality.IsEqualBeforeLast`: triples that are equal at the first two corners.

## Main results

* `RefinedNotions.SignedNaturality.triangleOrientationSign_eq_of_turn`: the law of signs.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FarFloer.Signs FloerAnalysis.Orientation
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip triangleOperator triangleSections
  triangleTargets triangleForms cornerPoint)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {L M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R ρ ρ' T T' : ℝ}

/-- Such changes are made one after the other. -/
theorem IsTailChange.mul (hM : IsTailChange M m ρ T) (hL : IsTailChange L l ρ' T') :
    IsTailChange (fun p => M p * L p) (fun s => m s * l s) (min ρ ρ') (max T T') where
  contDiffOn := hM.contDiffOn.mul hL.contDiffOn
  isUnit p hp := (hM.isUnit p hp).mul (hL.isUnit p hp)
  commute p hp := (hM.commute p hp).mul_left (hL.commute p hp)
  mem_realVectors p hp he v hv :=
    hM.mem_realVectors p hp he _ (hL.mem_realVectors p hp he v hv)
  left := (hM.left.mul hL.left).congr_limit fun _ _ => (mul_one _).symm
  right := hM.right.mul hL.right
  isUnit_left _ _ := isUnit_one
  isUnit_right s hs := (hM.isUnit_right s hs).mul (hL.isUnit_right s hs)
  pos := lt_min hM.pos hL.pos
  near p hp h := by
    rw [hM.near p hp (h.trans_le (min_le_left _ _)), hL.near p hp (h.trans_le (min_le_right _ _)),
      one_mul]
  early p hp h := by
    rw [hM.early p hp (by linarith [le_max_left T T']),
      hL.early p hp (by linarith [le_max_right T T']), one_mul]

/-- The border read through two changes, one after the other. -/
theorem changeBorder_mul {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ triangleTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ triangleForms d) (hM : ∀ p ∈ triangleStrip, IsUnit (M p))
    (hL : ∀ p ∈ triangleStrip, IsUnit (L p)) :
    changeBorder (fun p => M p * L p) (fun p => Ring.inverse (M p * L p)) f =
      changeBorder L (fun p => Ring.inverse (L p))
        (changeBorder M (fun p => Ring.inverse (M p)) f) := by
  rw [changeBorder, changeBorder, changeBorder, transport_transport]
  refine changeBorder_congr_triangle (G := fun p => M p * L p)
    (H := fun p => Ring.inverse (L p) * Ring.inverse (M p)) hψ hQ (fun p _ => rfl) fun p hp => ?_
  obtain ⟨m, hm⟩ := hM p hp
  obtain ⟨l, hl⟩ := hL p hp
  beta_reduce
  rw [← hm, ← hl, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    mul_inv_rev, Units.val_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X} {F F' : FramedTriple (d := d) Tα Tβ Tγ} {k k' : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- At the first two corners the framed triples have the same frames and angles. -/
structure IsEqualBeforeLast (F F' : FramedTriple (d := d) Tα Tβ Tγ) (x y : X) : Prop where
  angle_ab : F'.ab.angle x = F.ab.angle x
  angle_bc : F'.bc.angle y = F.bc.angle y
  frame_ab : F'.ab.frameβ x = F.ab.frameβ x
  frame_bc : F'.bc.frameβ y = F.bc.frameβ y

/-- A gauge followed by a change that is one near the first two corners is a gauge for the changed
frames. -/
theorem isTriangleGauge_mul_tail (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hc : IsEqualBeforeLast F F' x y) (he : IsEdgeChange F F' r M) (hM : IsTailChange M m ρ T)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      F.ac.frameβ v (TR.endRotation (shiftEnd k (F.ac.angle v)) s (m s w)) =
        F'.ac.frameβ v (TR.endRotation (shiftEnd k' (F'.ac.angle v)) s w)) :
    IsTriangleGauge F' r x y v k' fun p => G p * M p where
  contDiffOn := hG.contDiffOn.clm_comp (hM.contDiffOn.mono sdiff_subset)
  bijective p hp :=
    ContinuousLinearMap.isUnit_iff_bijective.1 ((hG.isUnit hp).mul (hM.isUnit p hp.1))
  map_smul_I p hp w := by
    show r.frame p (G p (M p (Complex.I • w))) = Complex.I • r.frame p (G p (M p w))
    rw [commute_mulI_iff.1 (hM.commute p hp.1), hG.map_smul_I p hp]
  edge_one t w := (hG.edge_one t _).trans (he.one t w).symm
  edge_lower t ht w := (hG.edge_lower t ht _).trans (he.lower t ht w).symm
  edge_upper t ht w := (hG.edge_upper t ht _).trans (he.upper t ht w).symm
  left := by
    rw [hc.frame_ab, hc.angle_ab]
    refine EndLimit.convergesAtEnd
      ((hG.endLimits_chart hr).1.congr (T₀ := T + 1) fun p hp h => ?_)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    show r.frameInChart x p * (G p * M p) = _
    rw [hM.early p hp (by linarith), mul_one]
  corner := by
    rw [hc.frame_bc, hc.angle_bc]
    obtain ⟨R, hR⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hM.pos
    refine EndLimit.convergesAtEnd ((hG.endLimits_chart hr).2.2.congr (T₀ := max R 1)
      fun q hq h => ?_)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    show r.frameInChart y (cornerPoint q) * (G (cornerPoint q) * M (cornerPoint q)) = _
    rw [hM.near _ (cornerPoint_mem hq (by linarith [le_max_right R 1])).1.1
      (hR q (by linarith [le_max_left R 1])), mul_one]
  right := EndLimit.convergesAtEnd ((((hG.endLimits_chart hr).2.1.mul hM.right).congr (T₀ := 0)
    fun p _ _ => (mul_assoc _ _ _).symm).congr_limit fun s hs =>
      ContinuousLinearMap.ext fun w => (hv s hs w).symm)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {A B E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q q' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {δ δ' R' R₁ : ℝ} {j : ℤ}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **The orientation in frames turned at the last corner**, at a complex family. -/
theorem exists_triangleGaugeSign_eq (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K)
    (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    (hG : IsTriangleGauge F r x y v k G) (hc : IsEqualBeforeLast F F' x y)
    (hA : IsCornerEdge A q δ R) (hB : IsCornerEdge B q' δ' R') (hδ : 0 < δ')
    (hE : IsCornerMove E R₁ j (F.ac.angle v) (F'.ac.angle v) q q')
    (hv : ∀ w, F'.ac.frameβ v w = F.ac.frameβ v (q' 1 w))
    (he : ∀ M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ t, M (1, t) = A (1, t) ∧ M (0, t) = B (1, t)) → IsEdgeChange F F' r M) :
    ∃ G' f, IsTriangleGauge F' r x y v (k + j) G' ∧
      f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      triangleGaugeSign sgn F' r x y v (k + j) G' f =
        s (F.ac.angle v) (shiftEnd j (F'.ac.angle v))
          (gaugedPotential E fun _ => diagI (F.ac.angle v)) (noBorder d) *
            triangleGaugeSign sgn F r x y v k G f := by
  obtain ⟨f, ρ, hf, hw⟩ := hG.exists_framing_windowed hr hK
  have hS := hG.isTrianglePotential hr hK
  have hf' := hG.isTriangleFraming hr hK hf
  obtain ⟨gx, gy, gv⟩ := isGeneric_corners (F := F) hr k
  have gv0 : IsGeneric (F.ac.angle v) := by
    simpa [shiftEnd_zero] using (isGeneric_corners (F := F) hr 0).2.2
  have gv' := (isGeneric_corners (F := F') hr j).2.2
  have hEk := hE.isEndMove.turn k
  have hη := hE.isEndMove.sign_turn hs gv0 gv' hE.nonneg k
  set Ek : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 *
      (E p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) with hEkd
  obtain ⟨T₀, hT₀⟩ := hEk.exists_sign_eq hE.nonneg hs hsgn gx gy gv (isGeneric_shiftEnd k gv') hS
    hf' (hw.changeBorder _ _)
  obtain ⟨T, h₀, h₁, h₂, h₃, h₄⟩ : ∃ T, T₀ ≤ T ∧ R₁ + 1 ≤ T ∧ ρ ≤ T ∧ |R| ≤ T ∧ |R'| ≤ T :=
    ⟨max T₀ (max (R₁ + 1) (max ρ (max |R| |R'|))), by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨hP, hfr, hsg⟩ := hT₀ T h₀
  obtain ⟨Λ, V, ρ', hΛ, hρ', h0, hedge⟩ := exists_isChangePath_corner hA hB hδ (T := T)
    (E := Ek) (fun t => ⟨ContinuousLinearMap.ext fun w => by
        simp only [hEkd, mul_apply_eq_comp, endRotation_shiftEnd_edge _ (Or.inr rfl),
          (hE.edges t).1], ContinuousLinearMap.ext fun w => by
        simp only [hEkd, mul_apply_eq_comp, endRotation_shiftEnd_edge _ (Or.inl rfl),
          (hE.edges t).2]⟩)
      (by linarith [le_abs_self R, abs_nonneg R]) (by linarith [le_abs_self R', abs_nonneg R'])
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hM := hEk.isTailChange hE.nonneg h₁
  have hL := isTailChange_of_path hΛ hρ' m1 (h0 1)
  have gv'' := isGeneric_shiftEnd k gv'
  have hsm := hsgn.isModelSign _ _ _ gx gy gv''
  have key := sign_gaugedPotential_of_path hΛ hP gx gy gv'' hsm hρ' (fun u _ => h0 u) hfr
  have hadd : shiftEnd (k + j) (F'.ac.angle v) = shiftEnd k (shiftEnd j (F'.ac.angle v)) := by
    rw [← shiftEnd_add_turn, ← shiftEnd_eq_add]
  have hrot : ∀ s, TR.endRotation (shiftEnd k (F.ac.angle v)) s *
      (TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s * (TR.endRotation (-F.ac.angle v) s *
        (q' 1 * TR.endRotation (shiftEnd j (F'.ac.angle v)) s) *
          TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s)) =
      q' 1 * TR.endRotation (shiftEnd (k + j) (F'.ac.angle v)) s := fun s => by
    have e : TR.endRotation (0 : Fin d → ℝ) s = 1 := by
      ext
      simp
    rw [← mul_assoc, endRotation_mul_endRotation, shiftEnd_add_turn, neg_add_cancel, shiftEnd_zero,
      mul_assoc, ← mul_assoc, endRotation_mul_endRotation, add_neg_cancel, e, one_mul, mul_assoc,
      endRotation_mul_endRotation, shiftEnd_add_turn]
  have hG' := isTriangleGauge_mul_tail (k' := k + j) hG hr hc (he _ hedge) (hM.mul hL)
    fun s _ w => by
      rw [mul_one, hv]
      exact congrArg (F.ac.frameβ v) (DFunLike.congr_fun (hrot s) w)
  have hlim := endLimit_gaugedPotential_of_path hΛ hP m1
  have hpot : EqOn (gaugePotential r fun p => G p * (lateField Ek T p * Λ (1, p)))
      (gaugedPotential (fun p => Λ (1, p)) (gaugedPotential (lateField Ek T) (gaugePotential r G)))
      triangleStrip := fun p hp =>
    (gaugePotential_mul_triangle hr hG ((hM.mul hL).contDiffOn.mono sdiff_subset)
      (fun p hp => (hM.mul hL).isUnit p hp.1) (fun _ _ => rfl) hp).trans
      ((gaugedPotential_eq ((hM.mul hL).isUnit p hp.1) ((hM.mul hL).commute p hp.1)).symm.trans
        (gaugedPotential_mul hp.1 hM.contDiffOn hL.contDiffOn (hM.isUnit p hp.1)
          (hL.isUnit p hp.1) (hM.commute p hp.1) (hL.commute p hp.1)))
  refine ⟨_, f, hG', hf, ?_⟩
  rw [triangleGaugeSign, hc.angle_ab, hc.angle_bc, hadd, changeBorder_mul hf.1 hf.2.1
    (fun p hp => hG.isUnit hp) fun p hp => (hM.isUnit p hp.1).mul (hL.isUnit p hp.1),
    changeBorder_mul hf'.1 hf'.2.1 (fun p hp => hM.isUnit p hp.1) fun p hp => hL.isUnit p hp.1,
    changeBorder_eq_self hf' (hw.changeBorder _ _) (ρ := ρ) fun q hq hqT => ?_,
    hsm.congr gx gy gv'' (hL.isTrianglePotential hP hlim) hpot (hL.isTriangleFraming hP hlim hfr),
    key, hsg, hη, triangleGaugeSign]
  have e : lateField Ek T q = 1 := hEk.early _ ⟨hq.1.1, mem_univ _⟩ (by
    simp only
    linarith [le_abs_self q.2, hE.nonneg])
  exact ⟨e, by rw [e, Ring.inverse_one]⟩

/-- **The orientation in frames turned at the last corner** changes by the sign of the corner. -/
theorem triangleOrientationSign_eq_of_turn (hr : IsOverTriangle r K ψ)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hsgn : IsTriangleSignSystem s sgn) (hc : IsEqualBeforeLast F F' x y)
    (hA : IsCornerEdge A q δ R) (hB : IsCornerEdge B q' δ' R') (hδ : 0 < δ')
    (hE : IsCornerMove E R₁ j (F.ac.angle v) (F'.ac.angle v) q q')
    (hv : ∀ w, F'.ac.frameβ v w = F.ac.frameβ v (q' 1 w))
    (he : ∀ M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ t, M (1, t) = A (1, t) ∧ M (0, t) = B (1, t)) → IsEdgeChange F F' r M)
    (b : StripBorder d) :
    triangleOrientationSign sgn F' x y v K r b =
      s (F.ac.angle v) (shiftEnd j (F'.ac.angle v))
        (gaugedPotential E fun _ => diagI (F.ac.angle v)) (noBorder d) *
          triangleOrientationSign sgn F x y v K r b := by
  have hr0 := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  have hI := isComplexFamily_scaledFamily_zero K
  have hline := isTriangleFredholmFamily_scalingOperator hK hr hF
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hr0 hI
  obtain ⟨G', f, hG', hf, e⟩ := exists_triangleGaugeSign_eq hr0 hI hs hsgn hG hc hA hB hδ hE hv
    fun M hM => ⟨(he M hM).one, (he M hM).lower, (he M hM).upper⟩
  obtain ⟨σ, hσ⟩ := hline.exists_transportSign f b
  rw [triangleOrientationSign_eq hr0 hline hsgn.isModelSign hG' hf hσ,
    triangleOrientationSign_eq hr0 hline hsgn.isModelSign hG hf hσ, e]
  ring

end RefinedNotions.SignedNaturality

end
