import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CriticalRevolution
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Examples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TubeSlices
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Examples

/-!
# Elementary pieces of the standard cobordisms

The cylinder over the round unknot and the straight and turning tubes change their drawings by
isotopies only; the cap is a birth of a circle in the empty picture. A round sphere is a birth
followed by a death.
-/

noncomputable section

open Set
open scoped ContDiff
open Canon.Link (unlink)

namespace Canon

/-- The closure of an open round disc lies in the closed one. -/
theorem closure_openRoundDisc_subset (o : ℝ × ℝ) (r : ℝ) :
    closure (openRoundDisc o r) ⊆ roundDisc o r :=
  closure_minimal (fun p h => (show (p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2 < r ^ 2 from h).le)
    (isClosed_le (by fun_prop) continuous_const)

end Canon

namespace Canon.LinkCobordism

open KnotExample (circlesDrawing)

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ}

/-- Where the slices rest, the constant family follows them. -/
def constantSweep (hab : a ≤ b) (h : ∀ τ ∈ Icc a b, T.IsSliceAt τ L) : T.Sweep a b L L where
  le := hab
  link _ := L
  component _ := Equiv.refl _
  final := Equiv.refl _
  start_eq _ _ := rfl
  final_eq _ := ⟨.id, fun _ => rfl⟩
  continuousOn i := ((L.smooth i).continuous.comp continuous_snd).continuousOn
  continuousOn_deriv i :=
    (((L.smooth i).continuous_deriv (by simp)).comp continuous_snd).continuousOn
  isSliceAt := h

/-- A handle piece projects injectively to the plane and time. -/
theorem IsHandlePiece.injOn {centre : ℝ × ℝ} {radius : ℝ}
    (h : T.IsHandlePiece a b L centre radius) :
    InjOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => ((q.1 0, q.1 1), q.2))
      {q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc centre radius) ∧ q.2 ∈ Icc a b} := by
  obtain ⟨-, -, ⟨height, -, hh⟩, -⟩ := h
  intro p hp q hq e
  simp only [Prod.mk.injEq] at e
  refine Prod.ext (PiLp.ext fun j => ?_) e.2
  fin_cases j
  · exact e.1.1
  · exact e.1.2
  · exact (hh p hp).trans (by rw [e.1.1, e.1.2, e.2]; exact (hh q hq).symm)

/-- A sweep covers every slice. -/
theorem Sweep.slice_eq {L' : Link} (γ : T.Sweep a b L L') :
    ∀ τ ∈ Icc a b, T.slice τ = (γ.link τ).image :=
  fun τ hτ => (γ.isSliceAt τ hτ).1

/-- Where the slices rest, every drawing changes by an isotopy only, with its places kept. -/
theorem isPlanarIsotopyPiece_of_forall_isSliceAt {D D' : LinkDiagram} (hab : a ≤ b)
    (h : ∀ τ ∈ Icc a b, T.IsSliceAt τ L) {V : D.Drawing L} {V' : D'.Drawing L}
    {M : D.Relabelling D'} (hc : ∀ c, V'.crossingPoint (M.crossing c) = V.crossingPoint c)
    (hk : ∀ k, ((V'.freeCircle (M.circle k)).1 : Fin L.numComponents) = (V.freeCircle k).1) :
    T.IsPlanarIsotopyPiece a b V V' M :=
  ⟨constantSweep hab h, fun _ => V,
    fun c => ⟨continuousOn_const (c := V.crossingPoint c), rfl, (hc c).symm⟩,
    fun k => ⟨fun _ _ => rfl, hk k⟩⟩

/-- Each slice of the straight tubes is the standard two-component unlink. -/
theorem slice_tubes_straight {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (tubes 0 (Or.inl rfl)).slice τ = (unlink 2).image :=
  (Tubes.slice_unlink_two hτ (Or.inl rfl) (by simp) (by simp)).1

/-- The cylinder cuts the round unknot, orientation included. -/
theorem isSliceAt_cylinder {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : cylinder.IsSliceAt τ (unlink 1) :=
  Revolution.isOrientedSlice_unlink_one contDiff_const hτ rfl

/-- The straight tubes cut the standard two-component unlink, orientation included. -/
theorem isSliceAt_tubes_straight {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (tubes 0 (Or.inl rfl)).IsSliceAt τ (unlink 2) :=
  Tubes.slice_unlink_two hτ (Or.inl rfl) (by simp) (by simp)

/-- The turning tubes cut two circles, orientation included. -/
theorem isSliceAt_turning {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (tubes Real.pi (Or.inr rfl)).IsSliceAt τ (Tubes.sliceLink Real.pi τ) :=
  ⟨Tubes.slice_eq_sliceLink Real.pi hτ, fun i s => Tubes.exists_rising_sliceLink Real.pi hτ i s⟩

/-- The circles of the turning tubes, followed from the bottom to the top. -/
def turningSweep : (tubes Real.pi (Or.inr rfl)).Sweep 0 1 (unlink 2) (unlink 2) where
  le := zero_le_one
  link τ := Tubes.sliceLink Real.pi τ
  component _ := Equiv.refl (Fin 2)
  final := show Equiv.Perm (Fin 2) from Equiv.swap 0 1
  start_eq i s := Tubes.sliceLink_zero Real.pi i s
  final_eq i := ⟨.id, fun s => (Tubes.sliceLink_pi_one i s).symm⟩
  continuousOn i := by
    refine Continuous.continuousOn ?_
    change Fin 2 at i
    have h : Continuous fun p : ℝ × ℝ =>
        (!₂[Tubes.centreX Real.pi (2 * (i : ℝ) - 1) p.1 + Real.cos (2 * Real.pi * p.2),
          Tubes.centreY Real.pi (2 * (i : ℝ) - 1) p.1 + Real.sin (2 * Real.pi * p.2), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      simp only [Tubes.centreX, Tubes.centreY]
      fun_prop
    exact h.congr fun p => (Tubes.sliceLink_curve Real.pi p.1 i p.2).symm
  continuousOn_deriv i := by
    refine Continuous.continuousOn ?_
    show Continuous fun p : ℝ × ℝ => deriv (fun s => (unlink 2).curve i s +
      Tubes.shift Real.pi p.1 i) p.2
    simp only [deriv_add_const]
    exact (((unlink 2).smooth i).continuous_deriv (by simp)).comp continuous_snd
  isSliceAt _ hτ := isSliceAt_turning hτ

/-- The cylinder changes the drawing of the round unknot by an isotopy only. -/
theorem cylinder_isPlanarIsotopyPiece :
    cylinder.IsPlanarIsotopyPiece 0 1 (circlesDrawing 1) (circlesDrawing 1)
      (LinkDiagram.circlesRelabelling (Equiv.refl _)) :=
  isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one
    (fun _ hτ => isSliceAt_cylinder hτ)
    (fun c => c.elim0) fun _ => rfl

/-- The turning tubes exchange the two circles by an isotopy of the plane. -/
theorem turning_isPlanarIsotopyPiece :
    (tubes Real.pi (Or.inr rfl)).IsPlanarIsotopyPiece 0 1 (circlesDrawing 2) (circlesDrawing 2)
      (LinkDiagram.circlesRelabelling (Equiv.swap (0 : Fin 2) 1)) :=
  ⟨turningSweep, fun τ => FlatLink.drawing (Tubes.sliceLink_flat Real.pi τ), fun c => c.elim0,
    fun _ => ⟨fun _ _ => rfl, rfl⟩⟩

/-- Every slice of the empty cobordism is empty. -/
theorem isSliceAt_empty (t : ℝ) : empty.IsSliceAt t (unlink 0) :=
  Revolution.isOrientedSlice_unlink_zero (w := fun _ => (-1 : ℝ)) (by norm_num)

/-- The cap is empty before its birth time. -/
theorem isSliceAt_cap {t : ℝ} (ht : t < 1 / 2) : cap.IsSliceAt t (unlink 0) :=
  Revolution.isOrientedSlice_unlink_zero (by simp [Revolution.capRadiusSq]; linarith)

variable (T)

/-- Over a disc that holds the unit disc inside, a surface of revolution of squared radius at most
one changes nothing outside and projects injectively. -/
theorem isHandlePiece_revolution {w : ℝ → ℝ} {radius : ℝ} (hr : 1 < radius)
    (hT : T.carrier = Revolution.surface w)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ 1)
    (e : Nonempty ({q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc (0, 0) radius) ∧ q.2 ∈ Icc a b} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hone : T.HasOneCriticalPointOver a b (0, 0) radius) :
    T.IsHandlePiece a b (unlink 0) (0, 0) radius := by
  refine ⟨one_pos.trans hr, fun τ _ => ?_, ⟨fun _ => 0, contDiff_const,
    fun q hq => (hT ▸ hq.1 : _ ∈ Revolution.surface w).1⟩, e, hone⟩
  · rw [show (Link.unlink 0).image = ∅ by simp [Link.image, Link.unlink], empty_sdiff]
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨h, hx⟩
    obtain ⟨-, ht, he⟩ : (x, τ) ∈ Revolution.surface w := hT ▸ h
    refine hx ?_
    show (x 0 - 0) ^ 2 + (x 1 - 0) ^ 2 < radius ^ 2
    have := hw τ ht
    simp at he
    nlinarith

/-- A piece of a surface of revolution on which `g` gives the time at each squared radius up to
one is a disc. -/
theorem nonempty_homeomorph_revolution {w g : ℝ → ℝ} {radius : ℝ} (hr : 1 < radius)
    (hT : T.carrier = Revolution.surface w)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ 1) (hg : ContinuousOn g (Icc 0 1))
    (hmem : ∀ v ∈ Icc (0 : ℝ) 1, g v ∈ Icc a b ∩ Icc 0 1 ∧ w (g v) = v)
    (hinv : ∀ t ∈ Icc a b ∩ Icc 0 1, 0 ≤ w t → g (w t) = t) :
    Nonempty ({q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc (0, 0) radius) ∧ q.2 ∈ Icc a b} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨?_⟩
  exact
    { toFun := fun q => ⟨!₂[q.1.1 0, q.1.1 1], by
        obtain ⟨-, ht, he⟩ : q.1 ∈ Revolution.surface w := hT ▸ q.2.1
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
        simp [Fin.sum_univ_two]
        linarith [hw _ ht]⟩
      invFun := fun v => ⟨(!₂[v.1 0, v.1 1, 0], g (v.1 0 ^ 2 + v.1 1 ^ 2)), by
        have hv : v.1 0 ^ 2 + v.1 1 ^ 2 ≤ 1 := by
          have h := v.2
          rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one] at h
          simpa [Fin.sum_univ_two] using h
        obtain ⟨⟨hab, h01⟩, hwg⟩ := hmem _ ⟨by positivity, hv⟩
        refine ⟨hT ▸ (show _ ∈ Revolution.surface w from ⟨by simp, h01, by simp [hwg]⟩), ?_, hab⟩
        show (_ - 0 : ℝ) ^ 2 + (_ - 0) ^ 2 ≤ radius ^ 2
        simp
        nlinarith⟩
      left_inv := fun q => by
        obtain ⟨hz, ht, he⟩ : q.1 ∈ Revolution.surface w := hT ▸ q.2.1
        refine Subtype.ext (Prod.ext (PiLp.ext fun j => ?_) ?_)
        · fin_cases j <;> simp [hz]
        · have := hinv _ ⟨q.2.2.2, ht⟩ (he ▸ by positivity)
          simpa [he] using this
      right_inv := fun v => Subtype.ext (PiLp.ext fun j => by fin_cases j <;> simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine (Continuous.prodMk (by fun_prop)
          (hg.comp_continuous (by fun_prop) fun v => ?_)).subtype_mk _
        refine ⟨by positivity, ?_⟩
        have h := v.2
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one] at h
        simpa [Fin.sum_univ_two] using h }

/-- On such a piece, if `g` is smooth with non-zero derivative at nought, the time has one
critical point, on the axis, and it is non-degenerate. -/
theorem hasOneCriticalPointOver_revolution {w g : ℝ → ℝ} {radius : ℝ}
    (hT : T.carrier = Revolution.surface w)
    (hw : ContDiff ℝ ∞ w) (hg : ContDiffAt ℝ ∞ g 0) (hg' : deriv g 0 ≠ 0)
    (h0 : g 0 ∈ Ioo (0 : ℝ) 1)
    (hmem : ∀ v ∈ Icc (0 : ℝ) 1, g v ∈ Icc a b ∩ Icc 0 1 ∧ w (g v) = v)
    (hinv : ∀ t ∈ Icc a b ∩ Icc 0 1, 0 ≤ w t → g (w t) = t) :
    T.HasOneCriticalPointOver a b (0, 0) radius :=
  ⟨(0, g 0), T.isNondegenerateCriticalPoint_revolution hT hg hg' h0
      (fun v hv => ⟨(hmem v hv).1.2, (hmem v hv).2⟩),
    by simp [cylinderOver, roundDisc, sq_nonneg], (hmem 0 ⟨le_rfl, zero_le_one⟩).1.1,
    fun _ hq _ hqt => hq.eq_of_revolution hT hw fun ht => hinv _ ⟨hqt, ht⟩⟩

/-- Such a piece is a circle piece for the round unknot and the empty link. -/
theorem isCirclePiece_revolution {w g : ℝ → ℝ} (hT : T.carrier = Revolution.surface w)
    (hcw : ContDiff ℝ ∞ w) (hg₀ : ContDiffAt ℝ ∞ g 0) (hg' : deriv g 0 ≠ 0)
    (h0 : g 0 ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ 1) (hg : ContinuousOn g (Icc 0 1))
    (hmem : ∀ v ∈ Icc (0 : ℝ) 1, g v ∈ Icc a b ∩ Icc 0 1 ∧ w (g v) = v)
    (hinv : ∀ t ∈ Icc a b ∩ Icc 0 1, 0 ≤ w t → g (w t) = t)
    (hends : T.IsSliceAt a (unlink 0) ∧ T.IsSliceAt b (unlink 1) ∨
      T.IsSliceAt a (unlink 1) ∧ T.IsSliceAt b (unlink 0)) :
    T.IsCirclePiece a b (circlesDrawing 0)
      (circlesDrawing 1 : (LinkDiagram.circles 0).addCircle.Drawing (unlink 1)) :=
  ⟨hends, (0, 0), 2, T.isHandlePiece_revolution one_lt_two hT hw
      (T.nonempty_homeomorph_revolution one_lt_two hT hw hg hmem hinv)
      (T.hasOneCriticalPointOver_revolution hT hcw hg₀ hg' h0 hmem hinv),
    fun i => Fin.elim0 (show Fin 0 from i),
    ⟨fun c => c.elim0, fun c hc => absurd hc (Finset.notMem_empty c),
      fun c hc => absurd hc (Finset.notMem_empty c), fun k => k.elim0, by
      ext x
      simp only [Link.image, mem_sdiff, mem_iUnion, mem_range]
      refine iff_of_false (fun h => h.1.elim fun i _ => Fin.elim0 (show Fin 0 from i)) ?_
      rintro ⟨⟨i, s, rfl⟩, h⟩
      change Fin 1 at i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine h ?_
      show ((unlink 1).shadow (0 : Fin 1) s) ∈ openRoundDisc (0, 0) 2
      simp [openRoundDisc, Link.shadow, Link.unlink, Link.unitCircleAt]⟩,
    fun s => by simp [openRoundDisc, Link.shadow, Link.unlink, Link.unitCircleAt]⟩

private theorem capTime_spec :
    ∀ v ∈ Icc (0 : ℝ) 1, (1 + v) / 2 ∈ Icc (0 : ℝ) 1 ∩ Icc 0 1 ∧
      Revolution.capRadiusSq ((1 + v) / 2) = v := fun v hv =>
  ⟨⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, by linarith [hv.1], by linarith [hv.2]⟩,
    by simp [Revolution.capRadiusSq]; ring⟩

/-- Over any disc whose interior holds the unit disc, the cap is a disc with an injective
projection. -/
theorem cap_isHandlePiece {radius : ℝ} (hr : 1 < radius) :
    cap.IsHandlePiece 0 1 (unlink 0) (0, 0) radius :=
  cap.isHandlePiece_revolution hr rfl
    (fun t ht => by simp [Revolution.capRadiusSq]; linarith [ht.2])
    (cap.nonempty_homeomorph_revolution hr rfl
      (fun t ht => by simp [Revolution.capRadiusSq]; linarith [ht.2]) (by fun_prop) capTime_spec
      fun t _ _ => by simp [Revolution.capRadiusSq])
    (cap.hasOneCriticalPointOver_revolution (g := fun v => (1 + v) / 2) rfl
      Revolution.contDiff_capRadiusSq (by fun_prop)
      (by
        rw [(((hasDerivAt_id' (0 : ℝ)).const_add 1).div_const 2).deriv]
        norm_num)
      (by norm_num) capTime_spec fun t _ _ => by simp [Revolution.capRadiusSq])

/-- The cap is a birth in the empty picture. -/
theorem cap_isCirclePiece :
    cap.IsCirclePiece 0 1 (circlesDrawing 0)
      (circlesDrawing 1 : (LinkDiagram.circles 0).addCircle.Drawing (unlink 1)) :=
  cap.isCirclePiece_revolution (g := fun v => (1 + v) / 2) rfl Revolution.contDiff_capRadiusSq
    (by fun_prop)
    (by
      rw [(((hasDerivAt_id' (0 : ℝ)).const_add 1).div_const 2).deriv]
      norm_num)
    (by norm_num)
    (fun t ht => by simp [Revolution.capRadiusSq]; linarith [ht.2]) (by fun_prop) capTime_spec
    (fun t _ _ => by simp [Revolution.capRadiusSq]) (Or.inl ⟨cap.slice_zero, cap.slice_one⟩)

private theorem sphere_le_one (t : ℝ) : 16 * Revolution.sphereRadiusSq t ≤ 1 := by
  simp [Revolution.sphereRadiusSq]
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- The sphere is a birth until time one half. -/
theorem isCirclePiece_birth_unitSphere :
    unitSphere.IsCirclePiece 0 (1 / 2) (circlesDrawing 0)
      (circlesDrawing 1 : (LinkDiagram.circles 0).addCircle.Drawing (unlink 1)) :=
  unitSphere.isCirclePiece_revolution (g := fun v => 1 / 2 - Real.sqrt (1 - v) / 4) rfl
    (contDiff_const.mul Revolution.contDiff_sphereRadiusSq)
    (contDiffAt_const.sub (((contDiffAt_const.sub contDiffAt_id).sqrt (by norm_num)).div_const 4))
    (by
      rw [((((hasDerivAt_id' (0 : ℝ)).const_sub 1).sqrt (by norm_num)).div_const 4 |>.const_sub
        (1 / 2)
        ).deriv]
      norm_num)
    (by norm_num)
    (fun t _ => sphere_le_one t) (by fun_prop)
    (fun v hv => by
      have h0 := Real.sqrt_nonneg (1 - v)
      have h1 : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hv.1])
      refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      simp [Revolution.sphereRadiusSq]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v by linarith [hv.2])])
    (fun t ht hp => by
      have e : 1 - 16 * Revolution.sphereRadiusSq t = (4 * (1 / 2 - t)) ^ 2 := by
        simp [Revolution.sphereRadiusSq]; ring
      rw [e, Real.sqrt_sq (by linarith [ht.1.2])]
      ring)
    (Or.inl ⟨unitSphere.slice_zero, isSliceAt_unitSphere⟩)

/-- The sphere is a death from time one half. -/
theorem isCirclePiece_death_unitSphere :
    unitSphere.IsCirclePiece (1 / 2) 1 (circlesDrawing 0)
      (circlesDrawing 1 : (LinkDiagram.circles 0).addCircle.Drawing (unlink 1)) :=
  unitSphere.isCirclePiece_revolution (g := fun v => 1 / 2 + Real.sqrt (1 - v) / 4) rfl
    (contDiff_const.mul Revolution.contDiff_sphereRadiusSq)
    (contDiffAt_const.add (((contDiffAt_const.sub contDiffAt_id).sqrt (by norm_num)).div_const 4))
    (by
      rw [((((hasDerivAt_id' (0 : ℝ)).const_sub 1).sqrt (by norm_num)).div_const 4 |>.const_add
        (1 / 2)
        ).deriv]
      norm_num)
    (by norm_num)
    (fun t _ => sphere_le_one t) (by fun_prop)
    (fun v hv => by
      have h0 := Real.sqrt_nonneg (1 - v)
      have h1 : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hv.1])
      refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      simp [Revolution.sphereRadiusSq]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v by linarith [hv.2])])
    (fun t ht hp => by
      have e : 1 - 16 * Revolution.sphereRadiusSq t = (4 * (t - 1 / 2)) ^ 2 := by
        simp [Revolution.sphereRadiusSq]; ring
      rw [e, Real.sqrt_sq (by linarith [ht.1.1])]
      ring)
    (Or.inr ⟨isSliceAt_unitSphere, unitSphere.slice_one⟩)

end Canon.LinkCobordism
