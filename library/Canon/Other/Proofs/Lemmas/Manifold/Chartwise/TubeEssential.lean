import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TubeTorus
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.CircleWinding
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel

/-!
# A smooth disc in a tube with an essential rim

The end surface of the punctured solid torus round a circle in a tube is not injective on
fundamental groups into the tube less the circle, as the longitude dies there. The lower side of
the surface is inside the solid torus, so the loop theorem gives a smooth disc on the upper side,
and its rim, which turns no times round the circle, turns round the axis.

## Main results

* `Canon.GraphThickening.exists_tubeLevelDisc`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The loop once round the circle is essential. -/
private theorem not_homotopic_refl_turn {z : Circle} {γ : Path z z}
    (h : ∀ t : I, γ t = z * Circle.exp (2 * Real.pi * t)) : ¬ γ.Homotopic (Path.refl z) := by
  intro hn
  obtain ⟨K⟩ := hn
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  obtain ⟨L, hL, hd⟩ := Circle.exists_lift_of_free_homotopy K.toContinuousMap (fun t => by simp)
    ⟨fun s => a + 2 * Real.pi * s, by fun_prop⟩ (fun s => by simp [Circle.exp_add, ha, h])
  have hc : (L : I → ℝ) = fun _ => L 0 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq L.continuous continuous_const
      (funext fun s => by simp [hL]) 0 rfl
  rw [congr_fun hc 1, sub_self] at hd
  simp [Real.pi_ne_zero] at hd

/-- A map of the circle to a space, null-homotopic after a map that is injective on fundamental
groups, is null-homotopic. -/
private theorem nullhomotopic_of_comp_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (hf : ∀ x, Function.Injective (FundamentalGroup.map f x))
    {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, X)} (h : (f.comp R).Nullhomotopic) :
    R.Nullhomotopic := by
  refine nullhomotopic_of_rim_homotopic_refl (Path.Homotopic.Quotient.eq.1 ?_)
  refine (fundamentalGroup_map_injective_iff _ _).1 (hf _) _ (Path.Homotopic.Quotient.eq.2 ?_)
  exact homotopic_refl_of_rim_nullhomotopic h fun θ => rfl

/-- The direction of a point of the rim of the disc. -/
private def rimDir : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
  ⟨fun z => circleDir (Complex.orthonormalBasisOneI.repr.symm z.1),
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := circleDir)
      (f := fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        Complex.orthonormalBasisOneI.repr.symm z.1)
      (continuousAt_circleDir fun h0 => one_ne_zero (α := ℝ) <| by
        rw [← mem_sphere_zero_iff_norm.1 z.2,
          ← Complex.orthonormalBasisOneI.repr.symm.norm_map z.1, h0, norm_zero])
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).continuousAt⟩

private theorem coe_rimDir (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (rimDir z : ℂ) = Complex.orthonormalBasisOneI.repr.symm z.1 := by
  have h := norm_mul_circleDir (Complex.orthonormalBasisOneI.repr.symm z.1)
  rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 z.2, Complex.ofReal_one,
    one_mul] at h
  exact h

private theorem rimDir_rimLoop (t : I) :
    rimDir (rimLoop t) = Circle.exp (2 * Real.pi * t) := Circle.ext <| by
  rw [coe_rimDir, Circle.coe_exp]
  change Complex.orthonormalBasisOneI.repr.symm (turnPolar ((t : ℝ), 1)) = _
  simp [turnPolar]

/-- The compact neighbourhoods of the circle in the tube. -/
private def ringTube {N : Type*} [TopologicalSpace N] (T : GraphThickening N) (i : Fin T.edgeCount)
    (r ρ : ℝ) : Set N :=
  (T.tubeCoords i).symm '' {q | ‖ringPos r q‖ ≤ ρ}

private theorem isCompact_ringTube {N : Type*} [TopologicalSpace N] {T : GraphThickening N}
    {i : Fin T.edgeCount} {r η : ℝ} (hη : η < r) (hr : r + η ≤ 1) {ρ : ℝ} (hρ : ρ < η) :
    IsCompact (ringTube T i r ρ) ∧ ∀ y, y ∈ ringTube T i r ρ ↔
      y ∈ (T.tube i).target ∧ ‖ringPos r (T.tubeCoords i y)‖ ≤ ρ := by
  set coords := T.tubeCoords i
  have hbox : {q | ‖ringPos r q‖ ≤ ρ} ⊆
      closedBall (0 : ℂ) (r + ρ) ×ˢ Icc (1 / 2 - ρ) (1 / 2 + ρ) := fun q hq => by
    obtain ⟨ha, hb⟩ := abs_le_norm_ringPos r q
    have ha' := abs_le.1 (ha.trans (show ‖ringPos r q‖ ≤ ρ from hq))
    have hb' := abs_le.1 (hb.trans (show ‖ringPos r q‖ ≤ ρ from hq))
    exact ⟨mem_closedBall_zero_iff.2 (by linarith [ha'.2]), by linarith [hb'.1],
      by linarith [hb'.2]⟩
  have hsub : {q | ‖ringPos r q‖ ≤ ρ} ⊆ coords.target := fun q hq => by
    obtain ⟨ha, hb, hb'⟩ := hbox hq
    rw [mem_closedBall_zero_iff] at ha
    rw [T.tubeCoords_target]
    exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩
  refine ⟨(((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
    (isClosed_le (continuous_ringPos r).norm continuous_const) hbox).image_of_continuousOn
      (coords.continuousOn_symm.mono hsub), fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨T.tubeCoords_source i ▸ coords.map_target (hsub hq),
      by rw [coords.right_inv (hsub hq)]; exact hq⟩
  · rintro ⟨hy, hy'⟩
    exact ⟨coords y, hy', coords.left_inv ((T.tubeCoords_source i).symm ▸ hy)⟩

/-- A longitude of the punctured solid torus is null-homotopic in the tube less the circle: it
moves to the inner side and contracts there. -/
private theorem nullhomotopic_longitude {N : Type*} [TopologicalSpace N] {T : GraphThickening N}
    {i : Fin T.edgeCount} {r : ℝ} (hr : r < 1) {W : Set N}
    (hW : ∀ y ∈ (T.tube i).target, ringPos r (T.tubeCoords i y) ≠ 0 → y ∈ W)
    {e : C((Circle × Circle) × ℝ, W)} (he : ∀ p, (e p : N) ∈ (T.tube i).target)
    (hdir : ∀ p, circleDir (T.tubeCoords i (e p)).1 = p.1.1)
    (hturn : ∀ θ θ' φ s,
      ‖(T.tubeCoords i (e ((θ, φ), s))).1‖ = ‖(T.tubeCoords i (e ((θ', φ), s))).1‖)
    (hin : ∀ θ s, ‖(T.tubeCoords i (e ((θ, -1), s))).1‖ < r ∧
      (T.tubeCoords i (e ((θ, -1), s))).2 = 1 / 2) (θ₀ φ₀ : Circle) (σ₀ : ℝ) :
    (⟨fun z => e ((θ₀ * rimDir z, φ₀), σ₀), by fun_prop⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, W)).Nullhomotopic := by
  set coords := T.tubeCoords i
  obtain ⟨a, ha⟩ := Circle.exp_surjective φ₀
  have hπ : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  obtain ⟨hν, -⟩ := hin θ₀ σ₀
  set ν := ‖(coords (e ((θ₀, -1), σ₀))).1‖
  let q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ × ℝ := fun z =>
    ((ν : ℂ) * θ₀ * Complex.orthonormalBasisOneI.repr.symm z.1, 1 / 2)
  have hq : ∀ z, q z ∈ coords.target ∧ ‖(q z).1‖ < r := fun z => by
    have hle : ‖(q z).1‖ < r := by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm,
        LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (mem_closedBall_zero_iff.1 z.2)).trans_lt hν
    refine ⟨?_, hle⟩
    rw [T.tubeCoords_target]
    exact ⟨mem_ball_zero_iff.2 (hle.trans hr), by norm_num [q], by norm_num [q]⟩
  have hqW : ∀ z, coords.symm (q z) ∈ W := fun z => by
    refine hW _ (T.tubeCoords_source i ▸ coords.map_target (hq z).1) ?_
    rw [coords.right_inv (hq z).1]
    intro h0
    have h1 := congrArg Complex.re h0
    simp [ringPos] at h1
    linarith [(hq z).2]
  let Fd : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, W) :=
    ⟨fun z => ⟨coords.symm (q z), hqW z⟩, (coords.continuousOn_symm.comp_continuous
      (by fun_prop) fun z => (hq z).1).subtype_mk _⟩
  obtain ⟨w, hw⟩ : (⟨fun z => e ((θ₀ * rimDir z, -1), σ₀), by fun_prop⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, W)).Nullhomotopic :=
    nullhomotopic_of_disc Fd fun z => by
      refine Subtype.ext ?_
      change (e ((θ₀ * rimDir z, -1), σ₀) : N) = coords.symm (q _)
      rw [← coords.left_inv (x := (e ((θ₀ * rimDir z, -1), σ₀) : N))
        ((T.tubeCoords_source i).symm ▸ he _)]
      congr 1
      refine Prod.ext ?_ (hin _ _).2
      rw [← norm_mul_circleDir (coords _).1, hdir, hturn (θ₀ * rimDir z) θ₀,
        Circle.coe_mul, coe_rimDir, ← mul_assoc]
  refine ⟨w, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun p => e ((θ₀ * rimDir p.2, Circle.exp ((1 - (p.1 : ℝ)) * a + p.1 * Real.pi)), σ₀)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => by simp [ha]
    map_one_left := fun z => by simp [hπ] }⟩ hw⟩

/-- A surface which is injective into a part of an open set that holds all of one side, while some
loop of that part dies in the open set, has an essential loop bounding a disc on the other
side. -/
private theorem exists_upper_disc {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {W P : Set N} (hW : IsOpen W) (hPW : P ⊆ W)
    {H : N → ℝ} (hH : ContinuousOn H W) (hlow : ∀ y ∈ W, H y ≤ 0 → y ∈ P)
    {cS : {x | x ∈ W ∧ H x = 0} × Ioo (-1 : ℝ) 1 → N} (hcS : IsOpenEmbedding cS)
    (hcSW : range cS ⊆ W)
    (hsign : ∀ s (t : Ioo (-1 : ℝ) 1), ((t : ℝ) < 0 → H (cS (s, t)) < 0) ∧
      (0 < (t : ℝ) → 0 < H (cS (s, t))))
    (hcS0 : ∀ s, cS (s, ⟨0, by simp⟩) = s) (hSP : {x | x ∈ W ∧ H x = 0} ⊆ P)
    (hbij : ∀ x, Function.Bijective (FundamentalGroup.map
      (⟨inclusion hSP, continuous_inclusion _⟩ : C({x | x ∈ W ∧ H x = 0}, P)) x))
    {x₀ : {x | x ∈ W ∧ H x = 0}} (ℓ : Path (inclusion hSP x₀) (inclusion hSP x₀))
    (hℓP : ¬ ℓ.Homotopic (Path.refl _))
    (hℓW : (ℓ.map (continuous_inclusion hPW)).Homotopic (Path.refl _)) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → N)
      (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | x ∈ W ∧ H x = 0})),
      ContinuousOn F (closedBall 0 1) ∧
      (∀ p ∈ closedBall 0 1, F p ∈ W) ∧ (∀ p ∈ closedBall 0 1, 0 ≤ H (F p)) ∧
      (∀ z, (R z : N) = F z) ∧ ¬ R.Nullhomotopic := by
  let j : C({x | x ∈ W ∧ H x = 0}, P) := ⟨inclusion hSP, continuous_inclusion _⟩
  let k : C(P, W) := ⟨inclusion hPW, continuous_inclusion _⟩
  by_contra hnone
  obtain ⟨g, hg⟩ := (hbij x₀).2 (FundamentalGroup.fromPath (.mk ℓ))
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  have hg' : (γ.map j.continuous).Homotopic ℓ := Path.Homotopic.Quotient.eq.1 hg
  have hinj := injective_of_level_slab hH hW hcS hcSW hsign hcS0
    (fun F R hF hFW hside hR => ?_) x₀
  · have hγW := (hg'.map k).trans hℓW
    have hγ : γ.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1
      ((fundamentalGroup_map_injective_iff _ _).1 hinj _ (Path.Homotopic.Quotient.eq.2 hγW))
    exact hℓP (hg'.symm.trans (hγ.map j))
  by_contra hess
  rcases hside with hup | hdown
  · exact hnone ⟨F, R, hF, hFW, hup, hR, hess⟩
  refine hess (nullhomotopic_of_comp_injective (f := j) (fun x => (hbij x).1) ?_)
  let Fd : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, P) :=
    ⟨fun p => ⟨F p, hlow _ (hFW p p.2) (hdown p p.2)⟩,
      (hF.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _⟩
  exact nullhomotopic_of_disc Fd fun z => Subtype.ext (hR z)

namespace GraphThickening

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- In every tube there is a smooth disc cut out by a function, with rim above height `c`, which
turns essentially round the axis. -/
theorem exists_tubeLevelDisc (T : GraphThickening N) (i : Fin T.edgeCount) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c < 1) :
    ∃ (O : Set N) (G H : N → ℝ) (φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
      (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)),
      IsOpen O ∧ O ⊆ (T.tube i).target ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O ∧ Continuous φ ∧ Function.Injective φ ∧
      range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y} ∧
      (∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      (∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      (∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ)) ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        c < T.height (φ ⟨z, sphere_subset_closedBall z.2⟩) ∧
          R z = circleDir (T.tubeCoords i (φ ⟨z, sphere_subset_closedBall z.2⟩)).1) ∧
      ¬ R.Nullhomotopic := by
  classical
  set r : ℝ := (1 + c) / 2 with hr
  set η : ℝ := (1 - c) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨e, he, hran, hdir, hturn, hin, hfar⟩ := T.exists_tubeTorus (i := i) (r := r) hη0
    (by rw [hη, hr]; linarith) (by rw [hη, hr]; linarith)
  set coords := T.tubeCoords i
  have hsrc : coords.source = (T.tube i).target := T.tubeCoords_source i
  have htgt : coords.target = ball 0 1 ×ˢ Ioo 0 1 := T.tubeCoords_target i
  have hP : ContinuousOn (fun y => ringPos r (coords y)) (T.tube i).target :=
    (continuous_ringPos r).comp_continuousOn (hsrc ▸ coords.continuousOn)
  -- the tube less the circle
  set W : Set N := (T.tube i).target \ ringTube T i r 0
  have hηr : η < r := by rw [hη, hr]; linarith
  have hBd : ∀ ρ < η, IsCompact (ringTube T i r ρ) ∧ ∀ y, y ∈ ringTube T i r ρ ↔
      y ∈ (T.tube i).target ∧ ‖ringPos r (coords y)‖ ≤ ρ := fun ρ hρ =>
    isCompact_ringTube hηr (by rw [hη, hr]; linarith) hρ
  have hW : IsOpen W := (T.tube i).open_target.sdiff (hBd 0 hη0).1.isClosed
  have hWP : ∀ y, y ∈ W ↔ y ∈ (T.tube i).target ∧ ringPos r (coords y) ≠ 0 := fun y =>
    ⟨fun h => ⟨h.1, fun h0 => h.2 (((hBd 0 hη0).2 y).2 ⟨h.1, by simp [h0]⟩)⟩,
      fun h => ⟨h.1, fun h0 => h.2 (norm_le_zero_iff.1 (((hBd 0 hη0).2 y).1 h0).2)⟩⟩
  have hrW : range e ⊆ W := fun y hy => (hWP y).2 (by rw [hran] at hy; exact ⟨hy.1, hy.2.1⟩)
  have hhigh : ∀ y ∈ range e, c < T.height y := fun y hy => by
    rw [hran] at hy
    have h := abs_lt.1 ((abs_le_norm_ringPos r (coords y)).1.trans_lt hy.2.2)
    rw [← T.norm_tubeCoords hy.1]
    linarith [h.1, hη, hr]
  -- the end surface, extended by one
  obtain ⟨H₀, h⟩ := exists_isEndSurface he
  obtain ⟨R₀, hR₀⟩ := h.eq_sign
  obtain ⟨ρ, hρ, hfar⟩ := hfar R₀
  let H : N → ℝ := fun y => if y ∈ range e then H₀ y else 1
  have hHe : ∀ y ∈ range e, H =ᶠ[𝓝 y] H₀ := fun y hy =>
    eventuallyEq_of_mem (he.isOpen_range.mem_nhds hy) fun x hx => if_pos hx
  have hHs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W := fun y hy => ContMDiffAt.contMDiffWithinAt <| by
    by_cases hye : y ∈ range e
    · exact (h.smooth.contMDiffAt (he.isOpen_range.mem_nhds hye)).congr_of_eventuallyEq (hHe y hye)
    · have hyB : y ∉ (ringTube T i r ρ) := fun hb => hye <| by
        rw [hran]
        exact ⟨hy.1, ((hWP y).1 hy).2, (((hBd ρ hρ).2 y).1 hb).2.trans_lt hρ⟩
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (eventuallyEq_of_mem
        ((hW.inter (hBd ρ hρ).1.isClosed.isOpen_compl).mem_nhds ⟨hy, hyB⟩) ?_)
      rintro x ⟨hxW, hxB⟩
      simp only [H]
      split_ifs with hx
      · obtain ⟨⟨p, t⟩, rfl⟩ := hx
        refine (hR₀ p t).2 (not_lt.1 fun ht => hxB (((hBd ρ hρ).2 _).2 ⟨hxW.1, ?_⟩))
        exact hfar _ ht.le
      · rfl
  have hZe : {x | x ∈ W ∧ H x = 0} = endZeros e H₀ := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      simp only [H] at hx
      split_ifs at hx with hxe
      · exact ⟨hxe, hx⟩
      · norm_num at hx
    · rintro ⟨hxe, hx⟩
      exact ⟨hrW hxe, by simp only [H, if_pos hxe, hx]⟩
  have hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hxW hx => by
    obtain ⟨hxe, hx0⟩ := hZe.subset ⟨hxW, hx⟩
    rw [(hHe x hxe).mfderiv_eq]
    exact h.regular x hxe hx0
  set S : Set N := {x | x ∈ W ∧ H x = 0}
  have hSe : S ⊆ range e := fun x hx => (hZe.subset hx).1
  let j : C(S, range e) := ⟨inclusion hSe, continuous_inclusion _⟩
  have hbij : ∀ x, Function.Bijective (FundamentalGroup.map j x) := by
    have key : ∀ (S' : Set N) (hS : S' = endZeros e H₀) (hS' : S' ⊆ range e) (x : S'),
        Function.Bijective (FundamentalGroup.map
          (⟨inclusion hS', continuous_inclusion _⟩ : C(S', range e)) x) := by
      rintro S' rfl hS' x
      exact h.bijective x
    exact key S hZe hSe
  let ψ : (Circle × Circle) × ℝ ≃ₜ range e := he.isEmbedding.toHomeomorph
  have hψ : ∀ p, (ψ p : N) = e p := fun p => rfl
  let axis : C(range e, Circle) := ⟨fun y => (ψ.symm y).1.1, by fun_prop⟩
  have haxis : ∀ y : range e, axis y = circleDir (coords y).1 := fun y => by
    conv_rhs => rw [← ψ.apply_symm_apply y, hψ]
    exact (hdir _).1.symm
  -- a singular disc on the upper side
  obtain ⟨ε, cS, hε, hcS, hcSe, hcSH, hcS0⟩ := h.toIsEndLevel.exists_slab he
  obtain ⟨x₀, hx₀⟩ := hZe ▸ h.isConnected_zeros.nonempty
  obtain ⟨⟨⟨θ₀, φ₀⟩, σ₀⟩, hp⟩ := ψ.surjective (j ⟨x₀, hx₀⟩)
  let ℓ : Path (j ⟨x₀, hx₀⟩) (j ⟨x₀, hx₀⟩) :=
    { toFun := fun t => ψ ((θ₀ * Circle.exp (2 * Real.pi * t), φ₀), σ₀)
      continuous_toFun := ψ.continuous.comp (by fun_prop)
      source' := by simpa using hp
      target' := by simpa using hp }
  have hℓP : ¬ ℓ.Homotopic (Path.refl _) := fun hn => by
    refine not_homotopic_refl_turn (γ := ℓ.map axis.continuous) (fun t => ?_) (hn.map axis)
    have h0 : axis (j ⟨x₀, hx₀⟩) = θ₀ := by
      rw [← hp]
      change (ψ.symm (ψ _)).1.1 = _
      rw [ψ.symm_apply_apply]
    change (ψ.symm (ψ _)).1.1 = _
    rw [ψ.symm_apply_apply, h0]
  have hℓW : (ℓ.map (continuous_inclusion hrW)).Homotopic (Path.refl _) :=
    homotopic_refl_of_rim_nullhomotopic (nullhomotopic_longitude (W := W) (by linarith [hr])
      (fun y hy hy0 => (hWP y).2 ⟨hy, hy0⟩)
      (e := ⟨fun p => inclusion hrW (ψ p), (continuous_inclusion hrW).comp ψ.continuous⟩)
      (fun p => (hrW (mem_range_self p)).1) (fun p => (hdir p).1)
      (fun θ θ' φ s => (hturn θ θ' φ s).1) hin θ₀ φ₀ σ₀) fun t => by
      change inclusion hrW (ψ ((θ₀ * rimDir (rimLoop t), φ₀), σ₀)) = inclusion hrW (ℓ t)
      rw [rimDir_rimLoop]
      rfl
  let φS : S ≃ₜ endZeros e H₀ := Homeomorph.setCongr hZe
  obtain ⟨F, R, hF, hFW, hup, hRF, hess⟩ := exists_upper_disc hW hrW hHs.continuousOn
    (fun y _ hy => by
      by_contra hne
      simp only [H, if_neg hne] at hy
      linarith)
    (hcS.comp (φS.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
    ((range_comp_subset_range _ _).trans (hcSe.trans hrW)) (fun s t => by
      change (_ → H (cS (φS s, t)) < 0) ∧ (_ → 0 < H (cS (φS s, t)))
      simp only [H, if_pos (hcSe (mem_range_self _)), hcSH]
      exact ⟨fun ht => mul_neg_of_pos_of_neg hε ht, mul_pos hε⟩)
    (fun s => hcS0 (φS s)) hSe hbij ℓ hℓP hℓW
  -- its rim turns round the axis
  have hturns : ¬ ((axis.comp j).comp R).Nullhomotopic := by
    intro hax
    let mer : C(W, Circle) := ⟨fun y => circleDir (ringPos r (coords y)),
      continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := circleDir)
        (continuousAt_circleDir ((hWP y).1 y.2).2)
        ((hP.comp_continuous continuous_subtype_val fun y => ((hWP y).1 y.2).1).continuousAt)⟩
    let circ : C(range e, Circle) := ⟨fun y => (ψ.symm y).1.2, by fun_prop⟩
    have hcirc : ((circ.comp j).comp R).Nullhomotopic := nullhomotopic_of_disc
      (mer.comp ⟨fun p => ⟨F p, hFW p p.2⟩,
        (hF.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _⟩) fun z => by
        change (ψ.symm (j (R z))).1.2 = circleDir (ringPos r (coords (F z)))
        rw [← hRF z, ← (hdir _).2, ← hψ, ψ.apply_symm_apply]
        rfl
    refine hess (nullhomotopic_of_comp_injective (f := j) (fun x => (hbij x).1) ?_)
    let ht : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
      ⟨fun z => (ψ.symm (j (R z))).2, by fun_prop⟩
    obtain ⟨a, ha⟩ := hax
    obtain ⟨b, hb⟩ := hcirc
    obtain ⟨t₀, ht₀⟩ : ht.Nullhomotopic := (id_nullhomotopic ℝ).comp_left ht
    have hall : (((axis.comp j).comp R).prodMk ((circ.comp j).comp R)).prodMk ht |>.Nullhomotopic :=
      ⟨((a, b), t₀), (ha.prodMk hb).prodMk ht₀⟩
    have hψR := hall.comp_right (ψ : C((Circle × Circle) × ℝ, range e))
    convert hψR using 1
    exact ContinuousMap.ext fun z => (ψ.apply_symm_apply (j (R z))).symm
  -- the loop theorem
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hφr, hrim, hdG, hind, hδφ, hδ⟩ :=
    exists_smooth_levelDisc_of_map hW hHs hreg hF (fun p hp => ⟨hFW p hp, hup p hp⟩) R hRF
      (axis.comp j) hturns
  refine ⟨O, G, H, φ, (axis.comp j).comp δ, hO, fun y hy => (hOW hy).1, hG, hHs.mono hOW, hφ, hφi,
    hφr, hrim, hdG, hind, fun y hy h0 => ?_, fun z => ?_, hδ⟩
  · by_contra! hv
    exact hreg y (hOW (hφr.subset hy).1) h0 (ContinuousLinearMap.ext hv)
  · rw [← hδφ z]
    exact ⟨hhigh _ (hSe (δ z).2), haxis _⟩

end GraphThickening

end Canon

end
