/-
The limit forms of a family have the shape of a face.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceForms

/-!
# The shape of the forms of a family on a face

The limit forms of a family on a face of a piece do not see the vectors invisible to their edge,
the two orders of a pair agree, and inside a finite block and between two finite blocks they are
one function of the places and the rays.

## Main results

* `Manifold3.KKT.BlockMap.hasFaceShape_faceForms`: the shape.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- A multiple of the first vector comes out of a two-form. -/
theorem twoForm_smul_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (α : X [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (u v : X) : α ![c • u, v] = c * α ![u, v] := by
  simp only [← twoFormBilin_apply, map_smul, smul_apply, smul_eq_mul]

/-- The solid angle form kills the radial vector. -/
theorem solidAngleForm_radial (d v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    solidAngleForm d ![c • d, v] = 0 := by
  have h := SolidAngle.apply_add_radial d 0 v c 0
  rw [zero_add, zero_smul, add_zero] at h
  exact h.trans ((solidAngleForm d).map_coord_zero 0 rfl)

/-- The direction at infinity of two points is homogeneous of degree three in their offsets. -/
theorem fasterInfinityDirection_smul (k : ℝ) (α β : EuclideanSpace ℝ (Fin 3)) :
    fasterInfinityDirection 1 (k • α) (k • β) = k ^ 3 • fasterInfinityDirection 1 α β := by
  simp only [fasterInfinityDirection, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_mul,
    smul_smul, smul_sub]
  ring_nf

/-- A direction multiplied along a line gives a radial derivative. -/
theorem fderiv_eq_smul_of_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → EuclideanSpace ℝ (Fin 3)} {q w : X} (hG : DifferentiableAt ℝ G q) {k : ℝ → ℝ}
    {k' : ℝ} (hk : HasDerivAt k k' 0) (h : ∀ s : ℝ, G (q + s • w) = k s • G q) :
    fderiv ℝ G q w = k' • G q := by
  have hl : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have h1 : HasDerivAt (fun s : ℝ => G (q + s • w)) (fderiv ℝ G q w) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [funext h] at h1
  exact h1.unique (hk.smul_const (G q))

section Directions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The framed image of a multiple of a vector. -/
theorem symm_mfderiv_smul
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (P : E3 → M) (u : E3)
    (k : ℝ) (w : E3) : (τ (P u)).symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) P u (k • w)) =
      k • (τ (P u)).symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) P u w) :=
  (congrArg (τ (P u)).symm
    ((mfderiv 𝓘(ℝ, E3) (𝓡 3) P u : E3 →L[ℝ] E3).map_smul k w)).trans
      ((τ (P u)).symm.map_smul k _)

/-- The derivative of the scaling of the direction. -/
theorem hasMFDerivAt_scaleDirection (σ : ℝ) (p : ℝ × (M × EuclideanSpace ℝ (Fin 3))) :
    HasMFDerivAt familyModel familyModel
      (fun p : ℝ × (M × EuclideanSpace ℝ (Fin 3)) => (p.1, p.2.1, σ • p.2.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ (E3 × E3)).prod
        (((ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ (E3 × E3))).prod
          (σ • (ContinuousLinearMap.snd ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ (E3 × E3))))) :=
  (hasMFDerivAt_fst p).prodMk
    (((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) p.2).comp p (hasMFDerivAt_snd p)).prodMk
      (((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) p.2).comp p (hasMFDerivAt_snd p)).const_smul σ))

variable [IsManifold (𝓡 3) ∞ M] {e : E3 → M}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

/-- Boundary data at a multiple of a direction. -/
theorem IsBoundaryData.smul (h : IsBoundaryData e B) {p : ℝ × (M × EuclideanSpace ℝ (Fin 3))}
    (hx : p.2.1 ≠ e 0) (hd : p.2.2 ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) (u v : ℝ × E3 × E3) :
    B (p.1, p.2.1, σ • p.2.2) ![(u.1, u.2.1, σ • u.2.2), (v.1, v.2.1, σ • v.2.2)] =
      Real.sign σ * B p ![u, v] := by
  rcases hσ.lt_or_gt with hneg | hpos
  · obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ σ = -c := ⟨-σ, neg_pos.2 hneg, (neg_neg σ).symm⟩
    have h1 := h.odd p.1 p.2.1 (c • p.2.2) hx (smul_ne_zero hc.ne' hd) u.1 v.1 u.2.1 v.2.1
      (c • u.2.2) (c • v.2.2)
    rw [h.scale p.1 p.2.1 p.2.2 c hx hd hc] at h1
    let B' : ℝ × (M × E3) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => B v
    show B' _ _ = _ * B' p _
    rw [Real.sign_of_neg hneg, neg_one_mul, neg_smul, neg_smul, neg_smul]
    exact h1
  · rw [Real.sign_of_pos hpos, one_mul]
    exact h.scale p.1 p.2.1 p.2.2 σ hx hd hpos _ _ _ _ _ _

end Directions

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M} {U : Set (Fin m → E3)} {q : Fin m → E3}
  (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε)
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b)
  (hU : ∀ x ∈ U, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε) (f : BlockMap cl)
  (hq : q ∈ f.genericSet U)
include hΩ hε hcl hU hq

/-- At small positive scales different points, infinity included, are apart. -/
theorem eventually_placeMap_scaleMap_ne {c d : Option (Fin m)} (hcd : c ≠ d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), placeMap e (place e z c) (position c (f.scaleMap s q)) ≠
      placeMap e (place e z d) (position d (f.scaleMap s q)) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hlim : ∀ a, Tendsto (fun s : ℝ => position a (f.scaleMap s q)) (𝓝 0)
      (𝓝 (position (f.first a) q)) := fun a => by
    simp only [position_scaleMap]
    exact (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  have hsm : ∀ a, ∀ᶠ w in 𝓝 (position (f.first a) q),
      ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (place e z a)) w := fun a =>
    eventually_contMDiffAt_placeMap he hr hε (f.position_first_mem_ball hε hU hq a)
  by_cases h : f.first c = f.first d
  · have hpl := f.place_eq_of_first_eq hcl h
    have hu := f.position_first_mem_ball hε hU hq c
    set x := place e z c with hx
    obtain ⟨V, hV, hinj⟩ : ∃ V ∈ 𝓝 (position (f.first c) q), InjOn (placeMap e x) V := by
      by_cases hi : x = e 0
      · rw [hi, placeMap_infinity]
        exact ⟨_, Metric.isOpen_ball.mem_nhds (norm_lt_of_mem_ball hr hε hi hu).2, he.2.1⟩
      · rw [placeMap_finite hi]
        exact ⟨_, (isOpen_extChartAt_target x).mem_nhds (hε.mem_target c hi _ hu),
          (extChartAt (𝓡 3) x).symm.injOn⟩
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    filter_upwards [hpos, ((hlim c).eventually hV).filter_mono nhdsWithin_le_nhds,
      ((h ▸ hlim d).eventually hV).filter_mono nhdsWithin_le_nhds] with s hs hc hd
    rw [← hpl]
    intro heq
    refine smul_ne_zero hs.ne' (f.offsetVector_ne_zero hq hcd h) ?_
    rw [← pairVector_scaleMap_of_eq f s (c := (c, d)) h]
    show position c _ - position d _ = 0
    rw [hinj hc hd heq, sub_self]
  · have hne := f.placeMap_first_ne hε hU hq he hr hcl h
    exact ((((hsm c).self_of_nhds.continuousAt.tendsto.comp (hlim c)).prodMk_nhds
      ((hsm d).self_of_nhds.continuousAt.tendsto.comp (hlim d))).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)).filter_mono nhdsWithin_le_nhds

/-- The two orders of a pair have opposite limit forms. -/
theorem faceTwoForm_swap {a b : Fin m} (hab : a ≠ b) (t : ℝ) :
    f.faceTwoForm e z τ B Ω b a (t, q) = -f.faceTwoForm e z τ B Ω a b (t, q) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  refine tendsto_nhds_unique ((hasPairLimit_faceTwoForm hΩ hε hcl hU f hq hab.symm).tendsto t) ?_
  refine (((hasPairLimit_faceTwoForm hΩ hε hcl hU f hq hab).tendsto t).neg).congr' ?_
  have hA := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr a
  have hB := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr b
  have hs : Tendsto (fun s : ℝ => (s, q)) (𝓝 0) (𝓝 ((0 : ℝ), q)) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  filter_upwards [(hs.eventually (hA.and hB)).filter_mono nhdsWithin_le_nhds,
    f.eventually_placeMap_scaleMap_ne hΩ hε hcl hU hq (c := some a) (d := some b)
      (fun h => hab (Option.some_inj.1 h)),
    f.eventually_placeMap_scaleMap_ne hΩ hε hcl hU hq (c := some a) (d := none) (by simp),
    f.eventually_placeMap_scaleMap_ne hΩ hε hcl hU hq (c := some b) (d := none) (by simp)]
    with s ⟨h1, h2⟩ hne hna hnb
  have hι : MDifferentiableAt 𝓘(ℝ, Fin m → E3) 𝓘(ℝ, ℝ × (Fin m → E3))
      (fun x : Fin m → E3 => (s, x)) q :=
    ((differentiableAt_const _).prodMk differentiableAt_id).mdifferentiableAt
  rw [show place e z none = e 0 from rfl, placeMap_infinity] at hna hnb
  change f.scaledPoint e z a (s, q) ≠ f.scaledPoint e z b (s, q) at hne
  change f.scaledPoint e z a (s, q) ≠ e 0 at hna
  change f.scaledPoint e z b (s, q) ≠ e 0 at hnb
  refine (familyPull_swap (w := (t, q))
    (fun u u' x y x' y' => hΩ.antisymm t _ _ hne hna hnb u u' x y x' y')
    (MDifferentiableAt.comp (g := f.scaledPoint e z a) (f := fun x => (s, x)) q
      (h1.2.mdifferentiableAt (by simp)) hι)
    (MDifferentiableAt.comp (g := f.scaledPoint e z b) (f := fun x => (s, x)) q
      (h2.2.mdifferentiableAt (by simp)) hι)).symm

/-- The place and the direction inside a finite block are differentiable, the place is away from
infinity and the direction is not zero. -/
theorem blockPoint_regular {a b : Fin m} (hab : a ≠ b) (ha : f.first (some a) ≠ none)
    (heq : f.first (some a) = f.first (some b)) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel (f.blockPoint e z τ a b) (t, q) ∧
      (f.blockPoint e z τ a b (t, q)).2.1 ≠ e 0 ∧ (f.blockPoint e z τ a b (t, q)).2.2 ≠ 0 := by
  obtain ⟨he, hr0, hr, -⟩ := hΩ.frame
  set P := placeMap e (z a) with hP
  set pos : (Fin m → E3) →L[ℝ] E3 := position (f.first (some a)) with hpos
  set δ : (Fin m → E3) →L[ℝ] E3 := f.offsetVector (some b, some a) with hδ
  have hmem : pos q ∈ Metric.closedBall (placeCentre e (z a)) ε :=
    f.position_first_mem_ball hε hU hq (some a)
  have hne : P (pos q) ≠ e 0 := by
    rw [hP, hpos, ← f.scaledPoint_zero]
    exact f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl ha
  have hd0 : δ q ≠ 0 := f.offsetVector_ne_zero hq (fun h => hab (Option.some_inj.1 h).symm) heq.symm
  refine ⟨?_, hne, ?_⟩
  swap
  · show (τ (P (pos q))).symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) P (pos q) (δ q)) ≠ 0
    exact fun h => mfderiv_placeMap_ne_zero he hr hε a hmem hd0
      ((τ (P (pos q))).symm.map_eq_zero_iff.1 h)
  set x₀ := P (pos q) with hx₀
  set φ := extChartAt (𝓡 3) x₀ ∘ P with hφ
  have hPs : ∀ᶠ u in 𝓝 (pos q), ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ P u ∧
      P u ∈ (extChartAt (𝓡 3) x₀).source := by
    have h1 := eventually_contMDiffAt_placeMap he hr hε (a := some a) hmem
    exact h1.and (h1.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)))
  have hφs : ContDiffAt ℝ ∞ φ (pos q) := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hPs.self_of_nhds.2)).comp
      (pos q) hPs.self_of_nhds.1)
  let ψ : ℝ × (Fin m → E3) → ℝ × E3 × ℝ × E3 := fun v =>
    (v.1, φ (pos v.2), 0, fderiv ℝ φ (pos v.2) (δ v.2))
  have h2 : DifferentiableAt ℝ (fun v : ℝ × (Fin m → E3) => pos v.2) (t, q) :=
    pos.differentiableAt.comp (t, q) differentiableAt_snd
  have hψ : DifferentiableAt ℝ ψ (t, q) :=
    differentiableAt_fst.prodMk ((DifferentiableAt.comp (g := φ) (t, q)
      (hφs.differentiableAt (by simp)) h2).prodMk ((differentiableAt_const _).prodMk
        ((DifferentiableAt.comp (g := fderiv ℝ φ) (t, q)
          ((hφs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) h2).clm_apply
            (δ.differentiableAt.comp (t, q) differentiableAt_snd))))
  have hsrc := hPs.self_of_nhds.2
  have hfp := (mdifferentiableAt_framedPoint hΩ.frame x₀ (q := ψ (t, q))
    ((extChartAt (𝓡 3) x₀).map_source hsrc)
    (((extChartAt (𝓡 3) x₀).left_inv hsrc).trans_ne hne)).1
  refine (hfp.comp (t, q) hψ.mdifferentiableAt).congr_of_eventuallyEq ?_
  have htend : Tendsto (fun v : ℝ × (Fin m → E3) => pos v.2) (𝓝 (t, q)) (𝓝 (pos q)) :=
    (pos.continuous.comp continuous_snd).tendsto' _ _ rfl
  filter_upwards [htend.eventually hPs] with v hv
  have hsymm : (extChartAt (𝓡 3) x₀).symm (φ (pos v.2)) = P (pos v.2) :=
    (extChartAt (𝓡 3) x₀).left_inv hv.2
  have hd : fderiv ℝ φ (pos v.2) = placeDeriv e (z a) x₀ (pos v.2) := by
    have hm : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) P (pos v.2) := hv.1.mdifferentiableAt (by simp)
    have hD := Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) hm hv.2
    exact HasFDerivAt.fderiv (𝕜 := ℝ) (E := E3) (F := E3) hD
  show (v.1, P (pos v.2), _) = (v.1, (extChartAt (𝓡 3) x₀).symm (φ (pos v.2)),
    framedDirection x₀ τ (φ (pos v.2), fderiv ℝ φ (pos v.2) (δ v.2)))
  rw [framedDirection_of_eq hsymm, hsymm, hd]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (congrArg (τ (P (pos v.2))).symm
    (tangentCoordChange_placeDeriv (e := e) (x := z a) (c := x₀) (u := pos v.2) hv.2 (δ v.2))).symm

omit [DecidableEq ι] [IsManifold (𝓡 3) ∞ M] [T2Space M] hΩ hε hcl hU hq in
/-- The forms at the block of the point at infinity kill their invisible vectors. -/
theorem faceTwoForm_killed_none {a b : Fin m}
    (h : f.first (some a) = none ∨ f.first (some b) = none) {w : ℝ × (Fin m → E3)}
    (hw : f.Invisible q (some a) (some b) w) (t : ℝ) (v : ℝ × (Fin m → E3)) :
    f.faceTwoForm e z τ B Ω a b (t, q) ![w, v] = 0 := by
  rw [BlockMap.Invisible, if_pos h] at hw
  obtain ⟨c, hca, hcb⟩ := hw
  rw [faceTwoForm, if_pos h]
  set G := f.faceDirection (some a) (some b) with hG
  have hval : ∃ c' : ℝ, fderiv ℝ G q w.2 = c' • G q := by
    by_cases ha : f.first (some a) = none
    · by_cases hb : f.first (some b) = none
      · have hGe : G = fun x =>
            fasterInfinityDirection 1 (f.offset (some a) x) (f.offset (some b) x) := by
          funext x; simp [hG, faceDirection, ha, hb]
        refine ⟨3 * c, fderiv_eq_smul_of_line ?_ (k := fun s => (1 + s * c) ^ 3) ?_ fun s => ?_⟩
        · rw [hGe]
          exact (((differentiableAt_const 1).mul ((f.offset _).differentiableAt.norm_sq ℝ)).smul
            (f.offset _).differentiableAt).sub
              (((f.offset _).differentiableAt.norm_sq ℝ).smul (f.offset _).differentiableAt)
        · have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1).pow 3
          exact (h1.congr_deriv (by simp)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => rfl)
        · have hl : ∀ d : Option (Fin m), f.offset d w.2 = c • f.offset d q →
              f.offset d (q + s • w.2) = (1 + s * c) • f.offset d q := fun d hd => by
            rw [map_add, map_smul, hd, add_smul, one_smul, smul_smul]
          simp only [hGe, hl _ (hca ha), hl _ (hcb hb), fasterInfinityDirection_smul]
      · have hGe : G = ⇑(-f.offset (some a)) := by
          funext x; simp [hG, faceDirection, ha, hb]
        exact ⟨c, by rw [hGe, ContinuousLinearMap.fderiv]; simp [hca ha]⟩
    · have hb : f.first (some b) = none := h.resolve_left ha
      have hGe : G = ⇑(f.offset (some b)) := by
        funext x; simp [hG, faceDirection, ha]
      exact ⟨c, by rw [hGe, ContinuousLinearMap.fderiv]; exact hcb hb⟩
  obtain ⟨c', hc'⟩ := hval
  show solidAngleForm (G q) (fun i => fderiv ℝ G q ((![w, v] i).2)) = 0
  have e' : (fun i => fderiv ℝ G q ((![w, v] i).2)) = ![c' • G q, fderiv ℝ G q v.2] := by
    funext i
    fin_cases i
    · exact hc'
    · rfl
  rw [e']
  exact solidAngleForm_radial _ _ _

/-- The forms inside a finite block kill their invisible vectors. -/
theorem faceTwoForm_killed_block {a b : Fin m} (hab : a ≠ b) (ha : f.first (some a) ≠ none)
    (heq : f.first (some a) = f.first (some b)) {w : ℝ × (Fin m → E3)}
    (hw : f.Invisible q (some a) (some b) w) (t : ℝ) (v : ℝ × (Fin m → E3)) :
    f.faceTwoForm e z τ B Ω a b (t, q) ![w, v] = 0 := by
  have hn : ¬(f.first (some a) = none ∨ f.first (some b) = none) :=
    not_or.2 ⟨ha, heq ▸ ha⟩
  rw [BlockMap.Invisible, if_neg hn] at hw
  obtain ⟨hw1, hwa, -, hwc⟩ := hw
  obtain ⟨c, hc⟩ := hwc heq
  obtain ⟨hd, hne, hne0⟩ := f.blockPoint_regular hΩ hε hcl hU hq hab ha heq t
  rw [faceTwoForm, if_neg hn, if_pos heq]
  let F := f.blockPoint e z τ a b
  have hδ : f.offsetVector (some b, some a) w.2 = c • f.offsetVector (some b, some a) q := by
    have e' : ∀ x, f.offsetVector (some b, some a) x = -f.offsetVector (some a, some b) x :=
      fun x => by simp [offsetVector]
    rw [e', e', hc, smul_neg]
  let ℓ : ℝ → ℝ × (Fin m → E3) := fun s => (t, q + s • w.2)
  have hℓ : HasFDerivAt ℓ ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), w.2)) (0 : ℝ) := by
    refine HasDerivAt.hasFDerivAt ?_
    simpa using (hasDerivAt_const (0 : ℝ) t).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const w.2).const_add q)
  have hline : F ∘ ℓ = fun s : ℝ => (t, (F (t, q)).2.1, (1 + s * c) • (F (t, q)).2.2) := by
    funext s
    have hp : position (f.first (some a)) (q + s • w.2) = position (f.first (some a)) q := by
      simp [map_add, map_smul, hwa]
    have hv : f.offsetVector (some b, some a) (q + s • w.2) =
        (1 + s * c) • f.offsetVector (some b, some a) q := by
      rw [map_add, map_smul, hδ, smul_smul, add_smul, one_smul]
    let Φ : E3 → E3 → ℝ × (M × E3) := fun u x => (t, placeMap e (z a) u,
      (τ (placeMap e (z a) u)).symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z a)) u x))
    show Φ (position (f.first (some a)) (q + s • w.2))
      (f.offsetVector (some b, some a) (q + s • w.2)) = _
    rw [hp, hv]
    exact Prod.ext rfl (Prod.ext rfl (symm_mfderiv_smul τ _ _ _ _))
  have hchain := mfderiv_comp (0 : ℝ)
    (show MDifferentiableAt 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F (ℓ 0) by simpa [ℓ] using hd)
    hℓ.differentiableAt.mdifferentiableAt
  have hright : HasMFDerivAt 𝓘(ℝ, ℝ) familyModel
      (fun s : ℝ => (t, (F (t, q)).2.1, (1 + s * c) • (F (t, q)).2.2)) 0
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] E3).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (c • (F (t, q)).2.2)))) := by
    refine (hasMFDerivAt_const t _).prodMk ((hasMFDerivAt_const _ _).prodMk ?_)
    have hder : HasDerivAt (𝕜 := ℝ) (F := E3) (fun s : ℝ => (1 + s * c) • (F (t, q)).2.2)
        (c • (F (t, q)).2.2) 0 := by
      simpa using HasDerivAt.smul_const (F := E3) (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1)
        ((F (t, q)).2.2 : E3)
    exact hder.hasFDerivAt.hasMFDerivAt
  rw [hline, hright.mfderiv, mfderiv_eq_fderiv, hℓ.fderiv] at hchain
  have hFw : (mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F (t, q) w : ℝ × E3 × E3) =
      c • ((0 : ℝ), (0 : E3), (F (t, q)).2.2) := by
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ × E3 × E3 => L 1) hchain
    have e0 : ℓ 0 = (t, q) := by simp [ℓ]
    rw [e0] at h1
    have ew : w = ((0 : ℝ), w.2) := Prod.ext hw1 rfl
    let D : ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 × E3 :=
      mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F (t, q)
    calc D w = D ((1 : ℝ) • ((0 : ℝ), w.2)) := by rw [one_smul, ← ew]
      _ = ((0 : ℝ), (0 : E3), (1 : ℝ) • c • (F (t, q)).2.2) := h1.symm
      _ = c • ((0 : ℝ), (0 : E3), (F (t, q)).2.2) := by simp
  let B' : ℝ × (M × E3) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => B v
  let D : ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 × E3 :=
    mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F (t, q)
  show B' (F (t, q)) (fun i => D (![w, v] i)) = 0
  have e' : (fun i => D (![w, v] i)) = ![c • ((0 : ℝ), (0 : E3), (F (t, q)).2.2), D v] := by
    funext i
    fin_cases i
    · exact hFw
    · rfl
  rw [e', twoForm_smul_left]
  exact mul_eq_zero_of_right c (hΩ.data.radial t _ _ hne hne0 (D v).1 (D v).2.1 (D v).2.2)

omit [T2Space M] hcl in
/-- The forms between two finite blocks kill their invisible vectors. -/
theorem faceTwoForm_killed_apart {a b : Fin m} (ha : f.first (some a) ≠ none)
    (hb : f.first (some b) ≠ none) (hne : f.first (some a) ≠ f.first (some b))
    {w : ℝ × (Fin m → E3)} (hw : f.Invisible q (some a) (some b) w) (t : ℝ)
    (v : ℝ × (Fin m → E3)) : f.faceTwoForm e z τ B Ω a b (t, q) ![w, v] = 0 := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hn : ¬(f.first (some a) = none ∨ f.first (some b) = none) := not_or.2 ⟨ha, hb⟩
  rw [BlockMap.Invisible, if_neg hn] at hw
  obtain ⟨hw1, hwa, hwb, -⟩ := hw
  rw [faceTwoForm, if_neg hn, if_neg hne]
  have hd : ∀ c : Fin m, MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z c))
      (position (f.first (some c)) q) := fun c =>
    (contMDiffAt_placeMap he hr hε (a := some c)
      (f.position_first_mem_ball hε hU hq (some c))).mdifferentiableAt (by simp)
  have hfun : ∀ c : Fin m, (fun x => f.scaledPoint e z c (0, x)) =
      placeMap e (z c) ∘ position (f.first (some c)) := fun c => funext fun x => f.scaledPoint_zero c
  rw [hfun, hfun]
  unfold familyPull Manifold.pullback
  rw [mfderiv_parameterPair ((hd a).comp q (position _).differentiableAt.mdifferentiableAt)
      ((hd b).comp q (position _).differentiableAt.mdifferentiableAt),
    mfderiv_comp q (hd a) (position _).differentiableAt.mdifferentiableAt,
    mfderiv_comp q (hd b) (position _).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  let Ω' : ℝ × (M × M) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => Ω v
  let La : E3 →L[ℝ] E3 :=
    mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z a)) (position (f.first (some a)) q)
  let Lb : E3 →L[ℝ] E3 :=
    mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z b)) (position (f.first (some b)) q)
  let D : ℝ × (Fin m → E3) → ℝ × E3 × E3 := fun x =>
    (x.1, La (position (f.first (some a)) x.2), Lb (position (f.first (some b)) x.2))
  show Ω' (t, placeMap e (z a) (position (f.first (some a)) q),
    placeMap e (z b) (position (f.first (some b)) q)) (fun i => D (![w, v] i)) = 0
  refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) ?_
  show (w.1, La (position (f.first (some a)) w.2), Lb (position (f.first (some b)) w.2)) = 0
  rw [hw1, hwa, hwb, map_zero, map_zero]
  rfl

/-- Two edges inside a finite block. -/
theorem faceTwoForm_inner {a b a' b' : Fin m} (hab : a ≠ b) (hab' : a' ≠ b')
    (hb : f.first (some b) = f.first (some a)) (ha' : f.first (some a') = f.first (some a))
    (hb' : f.first (some b') = f.first (some a)) (ha : f.first (some a) ≠ none)
    (g : (Fin m → E3) →L[ℝ] Fin m → E3) {σ : ℝ} (hσ : σ ≠ 0)
    (hg : ∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w ∧
      f.offsetVector (some a', some b') (g w) = σ • f.offsetVector (some a, some b) w)
    (hgq : g q ∈ f.genericSet U) (t : ℝ) (x y : ℝ × (Fin m → E3)) :
    f.faceTwoForm e z τ B Ω a' b' (t, g q) ![(x.1, g x.2), (y.1, g y.2)] =
      Real.sign σ * f.faceTwoForm e z τ B Ω a b (t, q) ![x, y] := by
  have hne : ∀ {c : Fin m}, f.first (some c) = f.first (some a) → f.first (some c) ≠ none :=
    fun {c} h => h ▸ ha
  rw [faceTwoForm, if_neg (not_or.2 ⟨hne ha', hne hb'⟩), if_pos (ha'.trans hb'.symm), faceTwoForm,
    if_neg (not_or.2 ⟨ha, hne hb⟩), if_pos hb.symm]
  obtain ⟨hd, hx0, hd0⟩ := f.blockPoint_regular hΩ hε hcl hU hq hab ha hb.symm t
  obtain ⟨hd', -, -⟩ :=
    f.blockPoint_regular hΩ hε hcl hU hgq hab' (hne ha') (ha'.trans hb'.symm) t
  let F := f.blockPoint e z τ a b
  let F' := f.blockPoint e z τ a' b'
  let φ : ℝ × (Fin m → E3) →L[ℝ] ℝ × (Fin m → E3) := (ContinuousLinearMap.id ℝ ℝ).prodMap g
  let S : ℝ × (M × E3) → ℝ × (M × E3) := fun p => (p.1, p.2.1, σ • p.2.2)
  have hza : z a' = z a := f.place_eq_of_first_eq hcl ha'
  have hfac : F' ∘ φ = S ∘ F := by
    funext p
    have hδ : f.offsetVector (some b', some a') (g p.2) =
        σ • f.offsetVector (some b, some a) p.2 := by
      have e' : ∀ (c d : Option (Fin m)) (x : Fin m → E3),
          f.offsetVector (c, d) x = -f.offsetVector (d, c) x := fun c d x => by simp [offsetVector]
      rw [e' (some b'), e' (some b), (hg p.2).2, smul_neg]
    let Φ : M → E3 → E3 → ℝ × (M × E3) := fun x u w => (p.1, placeMap e x u,
      (τ (placeMap e x u)).symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) u w))
    show Φ (z a') (position (f.first (some a')) (g p.2)) (f.offsetVector (some b', some a') (g p.2)) =
      _
    rw [hza, ha', (hg p.2).1, hδ]
    exact Prod.ext rfl (Prod.ext rfl (symm_mfderiv_smul τ _ _ _ _))
  have hS := hasMFDerivAt_scaleDirection σ (F (t, q))
  have hchain : mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel (F' ∘ φ) (t, q) =
      mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel (S ∘ F) (t, q) := by rw [hfac]
  rw [mfderiv_comp (t, q) (show MDifferentiableAt 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F' (φ (t, q))
      from hd') φ.differentiableAt.mdifferentiableAt,
    mfderiv_comp (t, q) hS.mdifferentiableAt hd, hS.mfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv] at hchain
  let B' : ℝ × (M × E3) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => B v
  let D : ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 × E3 :=
    mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F (t, q)
  let D' : ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 × E3 :=
    mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel F' (φ (t, q))
  have hD : ∀ u, D' (φ u) = ((D u).1, (D u).2.1, σ • (D u).2.2) := fun u =>
    DFunLike.congr_fun hchain u
  show B' (F' (φ (t, q))) (fun i => D' (![φ x, φ y] i)) =
    Real.sign σ * B' (F (t, q)) (fun i => D (![x, y] i))
  have e₁ : (fun i => D' (![φ x, φ y] i)) =
      ![((D x).1, (D x).2.1, σ • (D x).2.2), ((D y).1, (D y).2.1, σ • (D y).2.2)] := by
    funext i; fin_cases i <;> exact hD _
  have e₂ : (fun i => D (![x, y] i)) = ![D x, D y] := by funext i; fin_cases i <;> rfl
  rw [e₁, e₂, show F' (φ (t, q)) = S (F (t, q)) from congrFun hfac (t, q)]
  exact hΩ.data.smul hx0 hd0 hσ (D x) (D y)

omit [T2Space M] hq in
/-- Two edges between the same finite blocks. -/
theorem faceTwoForm_cross {a b a' b' : Fin m} (hab : f.first (some a) ≠ f.first (some b))
    (ha : f.first (some a) ≠ none) (hb : f.first (some b) ≠ none)
    (ha' : f.first (some a') = f.first (some a)) (hb' : f.first (some b') = f.first (some b))
    (g : (Fin m → E3) →L[ℝ] Fin m → E3)
    (hg : ∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w ∧
      position (f.first (some b)) (g w) = position (f.first (some b)) w)
    (hgq : g q ∈ f.genericSet U) (t : ℝ) (x y : ℝ × (Fin m → E3)) :
    f.faceTwoForm e z τ B Ω a' b' (t, g q) ![(x.1, g x.2), (y.1, g y.2)] =
      f.faceTwoForm e z τ B Ω a b (t, q) ![x, y] := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  rw [faceTwoForm, if_neg (not_or.2 ⟨ha' ▸ ha, hb' ▸ hb⟩), if_neg (by rw [ha', hb']; exact hab),
    faceTwoForm, if_neg (not_or.2 ⟨ha, hb⟩), if_neg hab]
  have hsm : ∀ c : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x => f.scaledPoint e z c (0, x)) (g q) := fun c =>
    MDifferentiableAt.comp (g := f.scaledPoint e z c) (f := fun x => ((0 : ℝ), x)) (g q)
      ((f.eventually_contMDiffAt_scaledPoint hε hU hgq he hr c).self_of_nhds.2.mdifferentiableAt
        (by simp))
      ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id).mdifferentiableAt
  have hcomp := familyPull_comp (Ω := Ω) (t := t) (hsm a') (hsm b') g.differentiableAt
  have e₁ : (fun x => f.scaledPoint e z a' (0, x)) ∘ g = fun x => f.scaledPoint e z a (0, x) := by
    funext w
    simp only [Function.comp_apply, f.scaledPoint_zero, ha', (hg w).1,
      show z a' = z a from f.place_eq_of_first_eq hcl ha']
  have e₂ : (fun x => f.scaledPoint e z b' (0, x)) ∘ g = fun x => f.scaledPoint e z b (0, x) := by
    funext w
    simp only [Function.comp_apply, f.scaledPoint_zero, hb', (hg w).2,
      show z b' = z b from f.place_eq_of_first_eq hcl hb']
  rw [e₁, e₂, ContinuousLinearMap.fderiv] at hcomp
  rw [hcomp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

omit hq in
/-- **The limit forms of a family have the shape of a face.** -/
theorem hasFaceShape_faceForms (I : Set ℝ) :
    f.HasFaceShape (f.faceForms e z τ B Ω) I U where
  symm t _ q hq a b hab x y := by
    simp only [faceForms, twoFormBilin_apply, f.faceTwoForm_swap hΩ hε hcl hU hq hab t,
      ContinuousAlternatingMap.neg_apply]
    rw [show (![y, x] : Fin 2 → ℝ × (Fin m → E3)) = ![x, y] ∘ ⇑(Equiv.swap 0 1) from
      funext fun i => by fin_cases i <;> rfl]
    exact ((f.faceTwoForm e z τ B Ω a b (t, q)).toAlternatingMap.map_swap _
      (show (0 : Fin 2) ≠ 1 by decide)).symm
  killed t _ q hq a b hab w hw := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [faceForms, twoFormBilin_apply, zero_apply]
    by_cases hn : f.first (some a) = none ∨ f.first (some b) = none
    · exact f.faceTwoForm_killed_none hn hw t v
    obtain ⟨ha, hb⟩ := not_or.1 hn
    by_cases heq : f.first (some a) = f.first (some b)
    · exact f.faceTwoForm_killed_block hΩ hε hcl hU hq hab ha heq hw t v
    · exact f.faceTwoForm_killed_apart hΩ hε hU hq ha hb heq hw t v
  inner t _ a b a' b' hab hab' hb ha' hb' ha g σ hσ hg q hq hgq x y := by
    simp only [faceForms, twoFormBilin_apply]
    exact f.faceTwoForm_inner hΩ hε hcl hU hq hab hab' hb ha' hb' ha g hσ hg hgq t x y
  cross t _ a b a' b' hab ha hb ha' hb' g hg q hq hgq x y := by
    simp only [faceForms, twoFormBilin_apply]
    exact f.faceTwoForm_cross hΩ hε hcl hU hab ha hb ha' hb' g hg hgq t x y

end BlockMap

end Manifold3.KKT

end
