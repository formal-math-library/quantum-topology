/-
Holomorphic families of pointed tori.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.TorusFamily

/-!
# Families of pointed tori

The pointed tori `ℂ / (ℤ + τ(b) ℤ)` with marks at `a_j(b)`, for analytic `τ` and `a_j` on the ball,
are the fibres of a holomorphic family: the quotient of the plane bundle by the moving lattice,
which the shear makes a product with a fixed torus.

## Main definitions

* `tubeOpens`, `tubePoint`, `tubeMap`: the plane bundle over the ball and its quotient map.

## Main results

* `isBallFamily_of_tori`.
-/

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d n : ℕ}

/-- The points of `ℂ^(d+1)` over the ball: the plane bundle over the ball. -/
def tubeOpens (d : ℕ) : TopologicalSpace.Opens (Fin (d + 1) → ℂ) :=
  ⟨{v | Fin.tail v ∈ ball (0 : Fin d → ℂ) 1}, isOpen_ball.preimage (by fun_prop)⟩

/-- The point of the ball under a point of the plane bundle. -/
def tubeBase (v : tubeOpens d) : ball (0 : Fin d → ℂ) 1 :=
  ⟨Fin.tail v.1, v.2⟩

/-- The point `z` of the plane over `b`. -/
def tubePoint (z : ℂ) (b : ball (0 : Fin d → ℂ) 1) : tubeOpens d :=
  ⟨(Fin.cons z b.1 : Fin (d + 1) → ℂ), by
    show Fin.tail (Fin.cons z b.1 : Fin (d + 1) → ℂ) ∈ ball (0 : Fin d → ℂ) 1
    rw [Fin.tail_cons]
    exact b.2⟩

/-- It lies over `b`. -/
theorem tubeBase_tubePoint (z : ℂ) (b : ball (0 : Fin d → ℂ) 1) : tubeBase (tubePoint z b) = b :=
  Subtype.ext (Fin.tail_cons (α := fun _ => ℂ) z b.1)

/-- Its coordinate in the plane is `z`. -/
theorem tubePoint_zero (z : ℂ) (b : ball (0 : Fin d → ℂ) 1) : (tubePoint z b).1 0 = z := by
  show (Fin.cons z b.1 : Fin (d + 1) → ℂ) 0 = z
  rw [Fin.cons_zero]

/-- Every point is one of these. -/
theorem tubePoint_eta (v : tubeOpens d) : tubePoint (v.1 0) (tubeBase v) = v :=
  Subtype.ext (Fin.cons_self_tail (α := fun _ => ℂ) v.1)

variable {X : Type}

/-- The map of the plane bundle to the product with a fixed torus. -/
def tubeMap (τ : (Fin d → ℂ) → ℂ) (p₀ : ℂ → X) (v : tubeOpens d) :
    ball (0 : Fin d → ℂ) 1 × X :=
  (tubeBase v, p₀ (shearMap (τ (tubeBase v)) Complex.I (v.1 0)))

variable {τ : (Fin d → ℂ) → ℂ} {p₀ : ℂ → X}

/-- The value at the point `z` over `b`. -/
theorem tubeMap_point (z : ℂ) (b : ball (0 : Fin d → ℂ) 1) :
    tubeMap τ p₀ (tubePoint z b) = (b, p₀ (shearMap (τ b) Complex.I z)) := by
  rw [tubeMap, tubeBase_tubePoint, tubePoint_zero]

variable [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **The quotient map is a local homeomorphism onto the product.** -/
theorem isLocalHomeomorph_tubeMap (hτ : ContinuousOn τ (ball 0 1))
    (him : ∀ b ∈ ball (0 : Fin d → ℂ) 1, 0 < (τ b).im) (hp₀ : IsTorusMap Complex.I p₀) :
    IsLocalHomeomorph (tubeMap τ p₀) := by
  have hτne : ∀ b : ball (0 : Fin d → ℂ) 1, (τ b).im ≠ 0 := fun b => (him b b.2).ne'
  have hIne : Complex.I.im ≠ 0 := by simp
  have hbase : Continuous (tubeBase (d := d)) :=
    Continuous.subtype_mk (by fun_prop) _
  have hτc : Continuous fun v : tubeOpens d => τ (tubeBase v) :=
    hτ.comp_continuous (continuous_subtype_val.comp hbase) fun v => (tubeBase v).2
  have hτc' : Continuous fun x : ball (0 : Fin d → ℂ) 1 × ℂ => τ x.1 :=
    hτ.comp_continuous (continuous_subtype_val.comp continuous_fst) fun x => x.1.2
  have hv0 : Continuous fun v : tubeOpens d => v.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  let h : tubeOpens d ≃ₜ ball (0 : Fin d → ℂ) 1 × ℂ :=
    { toFun := fun v => (tubeBase v, shearMap (τ (tubeBase v)) Complex.I (v.1 0))
      invFun := fun x => tubePoint (shearMap Complex.I (τ x.1) x.2) x.1
      left_inv := fun v => by
        dsimp only
        rw [shearMap_shearMap (hτne (tubeBase v)) hIne, tubePoint_eta]
      right_inv := fun x => by
        dsimp only
        rw [tubeBase_tubePoint, tubePoint_zero, shearMap_shearMap hIne (hτne x.1)]
      continuous_toFun := by
        refine hbase.prodMk ?_
        simp only [shearMap, Complex.real_smul]
        exact hv0.add ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hv0)).mul
          ((continuous_const.sub hτc).div (Complex.continuous_ofReal.comp
            (Complex.continuous_im.comp hτc)) fun v =>
              Complex.ofReal_ne_zero.2 (hτne (tubeBase v))))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        simp only [shearMap, Complex.real_smul]
        exact Continuous.finCons (continuous_snd.add
          ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd)).mul
            ((hτc'.sub continuous_const).div_const _)))
          (continuous_subtype_val.comp continuous_fst) }
  have hprod : IsLocalHomeomorph (Prod.map (id : ball (0 : Fin d → ℂ) 1 → _) p₀) := fun x => by
    obtain ⟨P, hz, hP⟩ := hp₀.isLocalHomeomorph x.2
    exact ⟨(OpenPartialHomeomorph.refl _).prod P, ⟨mem_univ _, hz⟩, by rw [hP]; rfl⟩
  exact hprod.comp h.isLocalHomeomorph

/-- It is onto. -/
theorem surjective_tubeMap (him : ∀ b ∈ ball (0 : Fin d → ℂ) 1, 0 < (τ b).im)
    (hp₀ : IsTorusMap Complex.I p₀) : Surjective (tubeMap τ p₀) := fun y => by
  obtain ⟨w, hw⟩ := hp₀.surjective y.2
  exact ⟨tubePoint (shearMap Complex.I (τ y.1) w) y.1, by
    rw [tubeMap_point, shearMap_shearMap (by simp) (him _ y.1.2).ne', hw]⟩

/-- It identifies exactly the points differing by periods. -/
theorem tubeMap_eq_iff (him : ∀ b ∈ ball (0 : Fin d → ℂ) 1, 0 < (τ b).im)
    (hp₀ : IsTorusMap Complex.I p₀) (v w : tubeOpens d) :
    tubeMap τ p₀ v = tubeMap τ p₀ w ↔ tubeBase v = tubeBase w ∧
      ∃ m k : ℤ, w.1 0 - v.1 0 = m + k * τ (tubeBase v) := by
  have hne := (him _ (tubeBase v).2).ne'
  rw [tubeMap, tubeMap, Prod.ext_iff]
  refine and_congr_right fun h1 => ?_
  dsimp only at h1 ⊢
  rw [← h1, hp₀.eq_iff]
  refine exists_congr fun m => exists_congr fun k => ⟨fun h => ?_, shearMap_sub hne Complex.I⟩
  have := shearMap_sub (τ := Complex.I) (by simp) (τ (tubeBase v)) h
  rwa [shearMap_shearMap hne (by simp), shearMap_shearMap hne (by simp)] at this

/-- Points with the same image are exchanged by analytic maps over the quotient map. -/
theorem exists_deck_tubeMap (hτ : ContDiffOn ℂ ω τ (ball 0 1))
    (him : ∀ b ∈ ball (0 : Fin d → ℂ) 1, 0 < (τ b).im) (hp₀ : IsTorusMap Complex.I p₀)
    (x y : tubeOpens d) (h : tubeMap τ p₀ x = tubeMap τ p₀ y) : ∃ φ : tubeOpens d → tubeOpens d,
      ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω φ x ∧ φ x = y ∧
        ∀ᶠ z in 𝓝 x, tubeMap τ p₀ (φ z) = tubeMap τ p₀ z := by
  obtain ⟨hb, m, k, hmk⟩ := (tubeMap_eq_iff him hp₀ x y).1 h
  let A : (Fin (d + 1) → ℂ) → Fin (d + 1) → ℂ := fun v =>
    Fin.cons (v 0 + (m + k * τ (Fin.tail v))) (Fin.tail v)
  let φ : tubeOpens d → tubeOpens d := fun v =>
    tubePoint (v.1 0 + (m + k * τ (tubeBase v))) (tubeBase v)
  have hA : ContDiffAt ℂ ω A x.1 := by
    refine contDiffAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [A, Fin.cons_zero]
      refine (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ)
        0).contDiff.contDiffAt.add (contDiffAt_const.add
        (contDiffAt_const.mul (((hτ.contDiffAt (isOpen_ball.mem_nhds x.2)).comp x.1 ?_))))
      exact contDiffAt_pi.2 fun j => (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (d + 1) => ℂ) j.succ).contDiff.contDiffAt
    · simp only [A, Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (d + 1) => ℂ) i.succ).contDiff.contDiffAt
  refine ⟨φ, ?_, ?_, Eventually.of_forall fun v => ?_⟩
  · refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff φ univ x).1 ?_
    show ContMDiffAt _ _ ω (A ∘ Subtype.val) x
    exact (contMDiffAt_iff_contDiffAt.2 hA).comp x (contMDiff_subtype_val x)
  · show tubePoint _ _ = y
    rw [← tubePoint_eta y, ← hb]
    congr 1
    linear_combination -hmk
  · refine ((tubeMap_eq_iff him hp₀ _ _).2 ⟨?_, -m, -k, ?_⟩)
    · exact tubeBase_tubePoint _ _
    · rw [tubePoint_zero, tubeBase_tubePoint]
      push_cast
      ring

/-- A map into the plane bundle is differentiable when its value in `ℂ^(d+1)` is. -/
theorem mdifferentiableAt_tubeOpens {H : Type} [TopologicalSpace H] {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {I' : ModelWithCorners ℂ E' H} {M' : Type}
    [TopologicalSpace M'] [ChartedSpace H M'] {f : M' → tubeOpens d} {x : M'}
    (h : MDifferentiableAt I' 𝓘(ℂ, Fin (d + 1) → ℂ) (fun y => (f y).1) x) :
    MDifferentiableAt I' 𝓘(ℂ, Fin (d + 1) → ℂ) f x :=
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f _ _).1 h

/-- **Pointed tori with analytic moduli and marks form a ball family.** -/
theorem isBallFamily_of_tori {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve 1 n}
    {τ : (Fin d → ℂ) → ℂ} {a : Fin n → (Fin d → ℂ) → ℂ}
    (hτ : ContDiffOn ℂ ω τ (ball 0 1)) (him : ∀ b ∈ ball (0 : Fin d → ℂ) 1, 0 < (τ b).im)
    (ha : ∀ j, ContDiffOn ℂ ω (a j) (ball 0 1))
    (hC : ∀ b, (C b).nodes = 0 ∧ ∃ p : ℂ → (C b).carrier,
      IsTorusMap (τ b) p ∧ ∀ j, (C b).mark j = p (a j b)) :
    StableNodalCurve.IsBallFamily d C := by
  classical
  obtain ⟨X, _, _, _, _, p₀, hp₀⟩ := exists_isTorusMap_torus (τ := Complex.I) (by simp)
  choose hnodes p hp hmark using hC
  have hτne : ∀ b : ball (0 : Fin d → ℂ) 1, (τ b).im ≠ 0 := fun b => (him b b.2).ne'
  have hq := isLocalHomeomorph_tubeMap hτ.continuousOn him hp₀
  have hqs := surjective_tubeMap him hp₀
  have hdeck := exists_deck_tubeMap hτ him hp₀
  have hg : RightInverse (surjInv hqs) (tubeMap τ p₀) := surjInv_eq hqs
  let cs : ChartedSpace (Fin (d + 1) → ℂ) (ball (0 : Fin d → ℂ) 1 × X) :=
    hq.chartedSpaceOfRightInverse hg
  have hE := hq.isManifold_of_chartedSpaceOfRightInverse hg rfl hdeck
  have hqd : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (tubeMap τ p₀) :=
    (hq.contMDiff_of_chartedSpaceOfRightInverse hg rfl hdeck).mdifferentiable (by simp)
  -- the local section through a point
  have hsec : ∀ u : tubeOpens d, MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ)
      𝓘(ℂ, Fin (d + 1) → ℂ) (fun y => ((hq.localInverseAt u) y).1) (tubeMap τ p₀ u) ∧
        ∀ᶠ v in 𝓝 u, hq.localInverseAt u (tubeMap τ p₀ v) = v := fun u => by
    refine ⟨?_, hq.localInverseAt_comp_eventuallyEq (φ := id) continuousAt_id rfl
      (Eventually.of_forall fun _ => rfl) hq.self_mem_localInverseAt_target⟩
    have h := ((hq.contMDiffOn_localInverseAt hg rfl hdeck u).contMDiffAt
      ((hq.localInverseAt u).open_source.mem_nhds hq.apply_self_mem_localInverseAt_source))
    exact ((contMDiff_subtype_val _).comp _ h).mdifferentiableAt (by simp)
  have hπd : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ)
      fun y : ball (0 : Fin d → ℂ) 1 × X => (y.1 : Fin d → ℂ) := fun y => by
    obtain ⟨u, rfl⟩ := hqs y
    obtain ⟨hs, -⟩ := hsec u
    have hL : Differentiable ℂ fun v : Fin (d + 1) → ℂ => Fin.tail v :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine ((mdifferentiableAt_iff_differentiableAt.2 (hL _)).comp _ hs).congr_of_eventuallyEq ?_
    filter_upwards [(hq.localInverseAt u).open_source.mem_nhds
      (hq.apply_self_mem_localInverseAt_source (x := u))] with y hy
    conv_lhs => rw [← hq.apply_localInverseAt_of_mem hy]
    rfl
  let i : ∀ b : ball (0 : Fin d → ℂ) 1, (C b).carrier → ball (0 : Fin d → ℂ) 1 × X := fun b x =>
    tubeMap τ p₀ (tubePoint (surjInv (hp b).surjective x) b)
  have hip : ∀ b z, i b (p b z) = tubeMap τ p₀ (tubePoint z b) := fun b z => by
    show tubeMap τ p₀ (tubePoint _ b) = _
    rw [tubeMap_point, tubeMap_point, apply_shearMap (hτne b) (hp b) hp₀
      (surjInv_eq (hp b).surjective _)]
  have hid : ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) := fun b x => by
    obtain ⟨z, rfl⟩ := (hp b).surjective x
    obtain ⟨P, hz, hP, hPd⟩ := (hp b).exists_localInverse z
    have hmem : p b z ∈ P.target := hP ▸ P.map_source hz
    have hcons : DifferentiableAt ℂ (fun w => (Fin.cons w b.1 : Fin (d + 1) → ℂ))
        (P.symm (p b z)) :=
      DifferentiableAt.finCons differentiableAt_id (differentiableAt_const b.1)
    refine (MDifferentiableAt.comp _ (hqd _) (mdifferentiableAt_tubeOpens
      (f := fun x => tubePoint (P.symm x) b) ((mdifferentiableAt_iff_differentiableAt.2 hcons).comp _
        ((hPd _ hmem).mdifferentiableAt (P.open_target.mem_nhds hmem))))).congr_of_eventuallyEq ?_
    filter_upwards [P.open_target.mem_nhds hmem] with y hy
    show i b y = tubeMap τ p₀ (tubePoint (P.symm y) b)
    rw [← hip]
    refine congrArg (i b) ?_
    rw [← hP, P.right_inv hy]
  refine ⟨hnodes, ball (0 : Fin d → ℂ) 1 × X, inferInstance, inferInstance, cs, hE,
    fun y => y.1.1, fun j b => tubeMap τ p₀ (if hb : b ∈ ball (0 : Fin d → ℂ) 1
      then tubePoint (a j b) ⟨b, hb⟩ else tubePoint 0 ⟨0, by simp⟩),
    i, ?_, hπd, ?_, ?_, fun j => ⟨?_, ?_⟩, fun b => ⟨hid b, ?_, ?_, ?_, fun j => ?_⟩⟩
  · rintro _ ⟨y, rfl⟩
    exact y.1.2
  · intro y
    obtain ⟨u, rfl⟩ := hqs y
    let sec : (Fin d → ℂ) → tubeOpens d := fun b =>
      if hb : b ∈ ball (0 : Fin d → ℂ) 1 then tubePoint (u.1 0) ⟨b, hb⟩ else u
    have hsec0 : sec (tubeBase u) = u := by
      show dite _ _ _ = _
      rw [dif_pos (tubeBase u).2]
      exact tubePoint_eta u
    have hsd : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) sec (tubeBase u) := by
      refine mdifferentiableAt_tubeOpens ((mdifferentiableAt_iff_differentiableAt.2
        (DifferentiableAt.finCons (F' := fun _ : Fin (d + 1) => ℂ)
          (differentiableAt_const (u.1 0)) differentiableAt_id)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds (tubeBase u).2] with b hb
      simp only [sec, dif_pos hb]
      rfl
    have hid' : (fun y : ball (0 : Fin d → ℂ) 1 × X => (y.1 : Fin d → ℂ)) ∘ tubeMap τ p₀ ∘ sec
        =ᶠ[𝓝 (tubeBase u : Fin d → ℂ)] id := by
      filter_upwards [isOpen_ball.mem_nhds (tubeBase u).2] with b hb
      simp only [comp_apply, sec, dif_pos hb, tubeMap_point]
      rfl
    have hcomp := mfderiv_comp (tubeBase u : Fin d → ℂ) (hπd _) ((hqd _).comp _ hsd)
    rw [hid'.mfderiv_eq, mfderiv_id, show (tubeMap τ p₀ ∘ sec) (tubeBase u) = tubeMap τ p₀ u from
      congrArg _ hsec0] at hcomp
    exact fun w => ⟨_, (congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => L w) hcomp).symm⟩
  · intro K hK hKb
    have hK' : IsCompact ((Subtype.val : ball (0 : Fin d → ℂ) 1 → Fin d → ℂ) ⁻¹' K) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 hKb]
      exact hK
    convert hK'.prod (isCompact_univ (X := X)) using 1
    ext y
    simp
  · intro b hb
    refine (MDifferentiableAt.comp b (hqd _) (mdifferentiableAt_tubeOpens
      ?_)).mdifferentiableWithinAt
    refine (mdifferentiableAt_iff_differentiableAt.2 (DifferentiableAt.finCons
      (F' := fun _ : Fin (d + 1) => ℂ)
      (((ha j).differentiableOn (by simp) b hb).differentiableAt (isOpen_ball.mem_nhds hb))
      differentiableAt_id)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hb] with c hc
    simp only [dif_pos hc]
    rfl
  · intro b hb
    simp only [dif_pos hb, tubeMap_point]
  · intro x x' h
    obtain ⟨z, rfl⟩ := (hp b).surjective x
    obtain ⟨z', rfl⟩ := (hp b).surjective x'
    rw [hip, hip] at h
    obtain ⟨-, m, k, hmk⟩ := (tubeMap_eq_iff him hp₀ _ _).1 h
    rw [tubePoint_zero, tubePoint_zero, tubeBase_tubePoint] at hmk
    exact ((hp b).eq_iff z z').2 ⟨m, k, hmk⟩
  · intro x
    obtain ⟨z, rfl⟩ := (hp b).surjective x
    obtain ⟨hs, hev⟩ := hsec (tubePoint z b)
    obtain ⟨P, hz, hP, hPd⟩ := (hp b).exists_localInverse z
    have hmem : p b z ∈ P.target := hP ▸ P.map_source hz
    let G : ball (0 : Fin d → ℂ) 1 × X → (C b).carrier :=
      fun y => p b ((hq.localInverseAt (tubePoint z b) y).1 0)
    have hGd : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) G (i b (p b z)) := by
      rw [hip]
      exact ((hp b).mdifferentiable _).comp _
        ((mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_apply 0 _)).comp _ hs)
    have hGi : G ∘ i b =ᶠ[𝓝 (p b z)] id := by
      have hsz : P.symm (p b z) = z := by rw [← hP, P.left_inv hz]
      have hcw : Continuous fun w : ℂ => tubePoint w b :=
        Continuous.subtype_mk (Continuous.finCons (A := fun _ : Fin (d + 1) => ℂ) continuous_id
          continuous_const) _
      have hc : ContinuousAt (fun y => tubePoint (P.symm y) b) (p b z) :=
        hcw.continuousAt.comp (P.continuousOn_symm.continuousAt (P.open_target.mem_nhds hmem))
      filter_upwards [hc.eventually (show ∀ᶠ v in 𝓝 (tubePoint (P.symm (p b z)) b),
          hq.localInverseAt (tubePoint z b) (tubeMap τ p₀ v) = v from hsz.symm ▸ hev),
        P.open_target.mem_nhds hmem]
        with y hy hy'
      have hpy : p b (P.symm y) = y := by rw [← hP, P.right_inv hy']
      show p b ((hq.localInverseAt (tubePoint z b) (i b y)).1 0) = y
      conv_lhs => rw [← hpy, hip, hy, tubePoint_zero, hpy]
    have hcomp := mfderiv_comp (p b z) hGd (hid b _)
    rw [hGi.mfderiv_eq, mfderiv_id] at hcomp
    intro v w hvw
    exact (congrArg (fun L => L v) hcomp).trans
      ((congrArg (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) G (i b (p b z))) hvw).trans
        (congrArg (fun L => L w) hcomp).symm)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := (hp b).surjective x
      simp [hip, tubeMap_point]
    · intro hy
      obtain ⟨u, rfl⟩ := hqs y
      have hu : tubeBase u = b := Subtype.ext (mem_singleton_iff.1 hy)
      exact ⟨p b (u.1 0), by rw [hip, ← hu, tubePoint_eta]⟩
  · rw [hmark, hip]
    exact (congrArg (tubeMap τ p₀) (dif_pos b.2)).symm

end StableMappingClass.Moduli
