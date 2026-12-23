/-
The action of an integral swirl on the fundamental group of a punctured surface.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.StableMappingClass.Bridge.PlaneSwirl
import Canon.Other.Proofs.Lemmas.Topology.PuncturedDiscRetraction

/-!
# Swirls act by conjugation

The complement of the centre of an embedded plane deforms onto the complement of the disc of
radius `4`, which swirls leave fixed.  A loop at a point of the unit circle is therefore a loop
outside that disc carried along a radius, and the swirl by `k` turns adds `k` turns to the radius:
it conjugates by the `k`-th power of the circle.

## Main results

* `StableMappingClass.fromPath_segment_eq_zpow`: the turns of a periodic line are powers.
* `StableMappingClass.exists_loop_notMem_ball`: loops outside a disc.
* `StableMappingClass.mapOfEq_swirl`: the action.
-/

open Set Function Metric Topology
open scoped unitInterval Manifold
open FundamentalGroup
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace StableMappingClass

variable {Y : Type*} [TopologicalSpace Y]

/-- A path is homotopic to a composite when lifts of the three to a simply connected space have
the same ends. -/
theorem mk_trans_eq_of_lift {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (F : C(Z, Y)) {a b c : Y} {p : Path a b} {q : Path b c} {r : Path a c} {u v w : Z}
    (P : Path u v) (Q : Path v w) (R : Path u w) (hp : ∀ t, p t = F (P t))
    (hq : ∀ t, q t = F (Q t)) (hr : ∀ t, r t = F (R t)) : (mk p).trans (mk q) = mk r := by
  obtain rfl : F u = a := by rw [← p.source, hp, P.source]
  obtain rfl : F v = b := by rw [← p.target, hp, P.target]
  obtain rfl : F w = c := by rw [← q.target, hq, Q.target]
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq,
    show p = P.map F.continuous from Path.ext (funext hp),
    show q = Q.map F.continuous from Path.ext (funext hq),
    show r = R.map F.continuous from Path.ext (funext hr), ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map F

/-- A periodic line read up to an integer is the power of the loop it makes over one period. -/
theorem fromPath_segment_eq_zpow (F : C(ℝ, Y)) (hF : ∀ (u : ℝ) (m : ℤ), F (u + m) = F u) {y : Y}
    (h0 : F 0 = y) (l : Path y y) (hl : ∀ t : I, l t = F t) (k : ℤ) (p : Path y y)
    (hp : ∀ t : I, p t = F ((k : ℝ) * t)) :
    fromPath (mk p) = fromPath (mk l) ^ k := by
  let line : ℤ → Path y y := fun m =>
    { toFun := fun t => F ((m : ℝ) * t)
      continuous_toFun := F.continuous.comp (continuous_const.mul continuous_subtype_val)
      source' := by simpa using h0
      target' := by simpa using ((hF 0 m).trans h0) }
  have hline : ∀ (m : ℤ) (t : I), line m t = F ((m : ℝ) * t) := fun _ _ => rfl
  let e : Multiplicative ℤ →* FundamentalGroup Y y :=
    MonoidHom.mk' (fun m => fromPath (mk (line m.toAdd))) fun a b => by
      rw [FundamentalGroup.mul_def]
      refine (mk_trans_eq_of_lift F (Path.segment (0 : ℝ) b.toAdd)
        (Path.segment (b.toAdd : ℝ) ((a * b).toAdd : ℤ)) (Path.segment (0 : ℝ) ((a * b).toAdd : ℤ))
        (fun t => ?_) (fun t => ?_) fun t => ?_).symm
      · rw [hline]
        simp [AffineMap.lineMap_apply_module, mul_comm]
      · rw [hline, ← hF _ b.toAdd]
        simp [AffineMap.lineMap_apply_module]
        ring_nf
      · rw [hline]
        simp [AffineMap.lineMap_apply_module, mul_comm]
  have h1 : fromPath (mk l) = e (Multiplicative.ofAdd 1) :=
    congrArg (fun q => fromPath (mk q)) (Path.ext (funext fun t => by
      rw [hl, hline]
      simp))
  have hz : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    rw [← ofAdd_zsmul]
    simp
  rw [h1, ← map_zpow, hz]
  exact congrArg (fun q => fromPath (mk q)) (Path.ext (funext fun t => by rw [hp, hline]; simp))

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : EuclideanSpace ℝ (Fin 2) → X}

/-- A loop in the complement of the centre is homotopic to one outside a disc, when its base
point is outside. -/
theorem exists_loop_notMem_ball (hD : IsOpenEmbedding D) {r : ℝ} (hr : 0 < r)
    {y : ({D 0}ᶜ : Set X)} (hy : (y : X) ∉ D '' ball 0 r)
    (a : FundamentalGroup ({D 0}ᶜ : Set X) y) :
    ∃ w : Path y y, (∀ t, (w t : X) ∉ D '' ball 0 r) ∧ a = fromPath (mk w) := by
  let φ : EuclideanSpace ℝ (Fin 2) → X := fun z => D (r • z)
  have hφ : IsOpenEmbedding φ := hD.comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding
  have h0 : φ 0 = D 0 := by simp [φ]
  have hball : φ '' ball 0 1 = D '' ball 0 r := by
    rw [show φ = D ∘ (r • ·) from rfl, image_comp, image_smul, smul_unitBall_of_pos hr]
  let e : ({φ 0}ᶜ : Set X) ≃ₜ ({D 0}ᶜ : Set X) := Homeomorph.setCongr (by rw [h0])
  let y₁ : ((φ '' ball 0 1)ᶜ : Set X) := ⟨y, by rw [hball]; exact hy⟩
  obtain ⟨a', ha'⟩ := (map_homeomorph_bijective e (Canon.complBallToPunctured φ y₁)).2 a
  obtain ⟨b, rfl⟩ := (Canon.bijective_map_compl_image_ball hφ y₁).2 a'
  induction b using Path.Homotopic.Quotient.ind with | mk w => ?_
  refine ⟨(w.map (Canon.complBallToPunctured φ).continuous).map e.continuous, fun t h => ?_,
    ha'.symm.trans ?_⟩
  · rw [← hball] at h
    exact (w t).2 h
  · simp only [FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map]
    rfl

/-- **An integral swirl acts by conjugation with a power of the circle.** -/
theorem mapOfEq_swirl (hD : IsOpenEmbedding D) (k : ℤ)
    (T : C(({D 0}ᶜ : Set X), ({D 0}ᶜ : Set X))) (hT : ∀ x, (T x : X) = swirl D k x)
    (γ : C(Circle, ({D 0}ᶜ : Set X))) (hγ : ∀ z, (γ z : X) = D (Surface.circlePlane z))
    (hfix : T (γ 1) = γ 1) (a : FundamentalGroup ({D 0}ᶜ : Set X) (γ 1)) :
    mapOfEq T hfix a = circleClass γ ^ k * a * (circleClass γ ^ k)⁻¹ := by
  let F : C(ℝ × ℝ, ({D 0}ᶜ : Set X)) :=
    ⟨fun q => ⟨D (Real.exp q.2 • Surface.circlePlane (Circle.exp (2 * Real.pi * q.1))),
      fun h => by
        have h1 := congrArg norm (hD.injective (mem_singleton_iff.1 h))
        rw [norm_smul, Surface.norm_circlePlane, norm_zero, mul_one, norm_eq_zero] at h1
        exact Real.exp_ne_zero _ h1⟩,
      (hD.continuous.comp ((Real.continuous_exp.comp continuous_snd).smul
        (Surface.continuous_circlePlane.comp
          (Circle.exp.continuous.comp (continuous_const.mul continuous_fst))))).subtype_mk _⟩
  have hF : ∀ u s (m : ℤ), F (u + m, s) = F (u, s) := fun u s m => Subtype.ext (by
    show D (Real.exp s • Surface.circlePlane (Circle.exp (2 * Real.pi * (u + m)))) =
      D (Real.exp s • Surface.circlePlane (Circle.exp (2 * Real.pi * u)))
    rw [mul_add, show 2 * Real.pi * (m : ℝ) = m * (2 * Real.pi) by ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
  have hF0 : ∀ u, F (u, 0) = γ (Circle.exp (2 * Real.pi * u)) := fun u => Subtype.ext (by
    rw [hγ]
    show D (Real.exp 0 • _) = _
    rw [Real.exp_zero, one_smul])
  have hTF : ∀ u s, T (F (u, s)) =
      F (u + k * Real.smoothTransition (2 - 3 * (Real.exp s / 4) ^ 2), s) := fun u s =>
    Subtype.ext (by
      rw [hT]
      show swirl D k (D _) = D _
      rw [swirl_apply hD.injective, planeSwirl_smul_circlePlane _ _ (Real.exp_pos s).le])
  set ρ : ℝ := Real.log 4 with hρdef
  have hρ : Real.exp ρ = 4 := Real.exp_log (by norm_num)
  have hout : ∀ x : ({D 0}ᶜ : Set X), (x : X) ∉ D '' ball 0 4 → T x = x := fun x hx =>
    Subtype.ext ((hT x).trans (swirl_of_notMem hD.injective _ hx))
  have hy : (F (0, ρ) : X) ∉ D '' ball 0 4 := by
    rintro ⟨z, hz, hzy⟩
    rw [mem_ball_zero_iff] at hz
    have := congrArg norm (hD.injective hzy)
    rw [norm_smul, Surface.norm_circlePlane, mul_one, hρ] at this
    norm_num at this
    linarith
  let seg : Path (γ 1) (F (0, ρ)) :=
    { toFun := fun t => F (0, (t : ℝ) * ρ)
      continuous_toFun := by fun_prop
      source' := by simp [hF0]
      target' := by simp }
  let line : Path (γ 1) (γ 1) :=
    { toFun := fun t => F ((k : ℝ) * t, 0)
      continuous_toFun := by fun_prop
      source' := by simp [hF0]
      target' := by
        simp only [Icc.coe_one, mul_one]
        rw [← zero_add (k : ℝ), hF, hF0]
        simp }
  have hline : fromPath (mk line) = circleClass γ ^ k :=
    fromPath_segment_eq_zpow ⟨fun u => F (u, 0), by fun_prop⟩ (fun u m => hF u 0 m)
      (by simp [hF0]) (circleLoop γ) (fun t => (hF0 t).symm) k line fun t => rfl
  have hTy : T (F (0, ρ)) = F (0, ρ) := hout _ hy
  let tseg : Path (γ 1) (F (0, ρ)) := (seg.map T.continuous).cast hfix.symm hTy.symm
  have hlift : (mk line).trans (mk tseg) = mk seg := by
    let R : Path ((k : ℝ), (0 : ℝ)) (0, ρ) :=
      { toFun := fun t =>
          ((k : ℝ) * Real.smoothTransition (2 - 3 * (Real.exp ((t : ℝ) * ρ) / 4) ^ 2), (t : ℝ) * ρ)
        continuous_toFun := by
          have := Real.smoothTransition.continuous
          fun_prop
        source' := by
          rw [Real.smoothTransition.one_of_one_le (by norm_num)]
          simp
        target' := by
          rw [Icc.coe_one, one_mul, hρ, Real.smoothTransition.zero_of_nonpos (by norm_num)]
          simp }
    refine mk_trans_eq_of_lift F (Path.segment ((0 : ℝ), (0 : ℝ)) ((k : ℝ), 0)) R
      (Path.segment ((0 : ℝ), (0 : ℝ)) (0, ρ)) (fun t => ?_) (fun t => ?_) fun t => ?_
    · exact congrArg F (by simp [AffineMap.lineMap_apply_module, mul_comm])
    · show T (F (0, (t : ℝ) * ρ)) = F (R t)
      rw [hTF, zero_add]
      rfl
    · exact congrArg F (by simp [AffineMap.lineMap_apply_module, mul_comm])
  -- every loop is a loop far out carried along the radius
  obtain ⟨w, hw, hwa⟩ := exists_loop_notMem_ball hD (by norm_num) hy
    (fromPath ((mk seg).symm.trans ((toPath a).trans (mk seg))))
  have ha : toPath a = (mk seg).trans ((mk w).trans (mk seg).symm) := by
    rw [show mk w = (mk seg).symm.trans ((toPath a).trans (mk seg)) from hwa.symm]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_symm_trans, Path.Homotopic.Quotient.trans_refl]
  obtain rfl : a = fromPath (mk (seg.trans (w.trans seg.symm))) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, ← ha]
  have hmap : mapOfEq T hfix (fromPath (mk (seg.trans (w.trans seg.symm)))) =
      fromPath (mk (tseg.trans (w.trans tseg.symm))) := by
    rw [mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg (fun p => fromPath (mk p)) (Path.ext (funext fun t => ?_))
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, tseg]
    split_ifs
    · rfl
    · exact hout _ (hw _)
    · rfl
  have htseg : mk tseg = (mk line).symm.trans (mk seg) := by
    rw [← hlift, Path.Homotopic.Quotient.symm_trans_trans]
  rw [hmap, ← hline, FundamentalGroup.inv_def, FundamentalGroup.mul_def, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
  have hsymm : (mk tseg).symm = (mk seg).symm.trans (mk line) := by
    have h : (mk tseg).trans ((mk seg).symm.trans (mk line)) = (mk tseg).trans (mk tseg).symm := by
      rw [Path.Homotopic.Quotient.trans_symm, htseg, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm_trans, Path.Homotopic.Quotient.symm_trans]
    simpa [Path.Homotopic.Quotient.symm_trans_trans] using
      congrArg (fun q => (mk tseg).symm.trans q) h.symm
  change (mk tseg).trans ((mk w).trans (mk tseg).symm) = _
  rw [hsymm, htseg]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end StableMappingClass
