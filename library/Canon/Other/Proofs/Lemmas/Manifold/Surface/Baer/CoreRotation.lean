import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.BandMoves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.GraphFixed
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Other.Proofs.Lemmas.Topology.EquivariantLift

/-!
# Turning a circle of a necklace back in the universal covering

A map which carries a circle to itself and whose equivariant lift carries a line over the circle
to itself is followed by a rotation of the band so that the lift fixes every point over the
circle. The rotation fixes every set over which the lift was already the identity.

## Main results

* `Canon.exists_isEquivariantLift_of_isotopic`: the lift of the end of an isotopy;
* `Canon.IsAnnularBand.exists_rotation_lift`: rotations with their lifts;
* `Canon.Necklace.exists_fix_core`: the lift is made the identity over one more circle.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The end of an isotopy is a diffeomorphism. -/
theorem IsSmoothlyIsotopicToId.exists_diffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {P : Set M} {h : M → M}
    (hh : IsSmoothlyIsotopicToId I P h) : ∃ φ : M ≃ₘ⟮I, I⟯ M, ⇑φ = h := by
  obtain ⟨F, G, hF, hG, hGF, hFG, -, -, h1⟩ := hh
  exact ⟨⟨⟨fun x => F (1, x), fun x => G (1, x), hGF 1, hFG 1⟩,
    hF.comp (contMDiff_const.prodMk contMDiff_id),
    hG.comp (contMDiff_const.prodMk contMDiff_id)⟩, funext h1⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type*} [TopologicalSpace E] {p : E → F}

/-- The end of an isotopy from the identity has an equivariant lift which fixes every point over
the points fixed by the isotopy. -/
theorem exists_isEquivariantLift_of_isotopic (hp : IsCoveringMap p) {P : Set F} {h : F → F}
    (hh : IsSmoothlyIsotopicToId (𝓡 2) P h) :
    ∃ K : E → E, IsEquivariantLift p h K ∧ ∀ z, p z ∈ P → K z = z := by
  obtain ⟨H, G, hH, -, -, -, hP, h0, h1⟩ := hh
  obtain ⟨K, -, hK, hKP⟩ := exists_isEquivariantLift_homotopy hp
    ⟨fun q => H ((q.1 : ℝ), q.2), hH.continuous.comp (by fun_prop)⟩ h0
  refine ⟨fun z => K (1, z), ?_, fun z hz => hKP z (fun t => hP _ _ hz) 1⟩
  convert hK 1 using 1
  exact funext fun x => (h1 x).symm

variable [T2Space F]

/-- An increasing change of the parameter of the core of a band commuting with the period is
undone by the end of an isotopy, whose lift carries each line over the core back along itself,
and which fixes the sets meeting the band only over parameters which are fixed. -/
theorem IsAnnularBand.exists_rotation_lift {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hp : IsCoveringMap p) {C : ℝ → E} (hC : Continuous C) (hpC : ∀ x, p (C x) = e (x, 0))
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hper : ∀ x, a (x + 1) = a x + 1)
    (hpos : ∀ x, 0 < deriv a x) {P : Set F} (hP : ∀ x t, e (x, t) ∈ P → a x = x) :
    ∃ (h : F → F) (K : E → E), IsSmoothlyIsotopicToId (𝓡 2) P h ∧ IsEquivariantLift p h K ∧
      (∀ z, p z ∈ P → K z = z) ∧ ∀ x, K (C (a x)) = C x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set w : ℝ × ℝ → ℝ := fun q => (a q.1 - q.1) * χ q.2 with hw
  have hws : ContDiff ℝ ∞ w :=
    ((ha.comp contDiff_fst).sub contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have hwp : ∀ q, w (q + (1, 0)) = w q := fun q => by simp [hw, hper]
  have hw0 : ∀ q : ℝ × ℝ, 1 ≤ |q.2| → w q = 0 := fun q hq => by
    rw [hw]
    simp [χ.zero_of_le_dist (x := q.2) (by rwa [Real.dist_eq, sub_zero])]
  have hwd : ∀ q, 0 < 1 + fderiv ℝ w q (1, 0) := fun q => by
    have h1 := (((ha.differentiable (by simp) q.1).hasDerivAt.sub (hasDerivAt_id q.1)
      ).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).mul
      (((χ.contDiff (n := ⊤)).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    rw [show w = ((fun x => a x - x) ∘ Prod.fst) * (χ ∘ Prod.snd) from rfl]
    erw [h1.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', comp_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
    have h4 : 0 < deriv a q.1 := hpos q.1
    rcases (χ.nonneg (x := q.2)).eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h h4, χ.le_one (x := q.2)]
  obtain ⟨H, G, T, hH, hG, hGH, hHG, h0, hT, hT0, hT1, hTc, hHe, hout⟩ :=
    he.exists_isotopy_along_band hws hwp hw0 (1, 0) hwd
  have hfix : ∀ τ, ∀ y ∈ P, H (τ, y) = y := fun τ y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      obtain ⟨c, hc⟩ := hTc τ q
      rw [hHe, hc]
      simp [hw, hP q.1 q.2 hy]
    · exact hout τ y hr
  have hG0 : ∀ y, G (0, y) = y := fun y => by rw [← h0 (G (0, y)), hHG]
  have hGfix : ∀ τ, ∀ y ∈ P, G (τ, y) = y := fun τ y hy => by
    conv_lhs => rw [← hfix τ y hy]
    exact hGH τ y
  obtain ⟨K, hK0, hK, hKP⟩ := exists_isEquivariantLift_homotopy hp
    ⟨fun q => G ((q.1 : ℝ), q.2), hG.continuous.comp (by fun_prop)⟩ hG0
  refine ⟨fun y => G (1, y), fun z => K (1, z),
    ⟨G, H, hG, hH, hHG, hGH, hGfix, hG0, fun _ => rfl⟩, by simpa using hK 1,
    fun z hz => hKP z (fun t => hGfix _ _ hz) 1, fun x => ?_⟩
  -- on the core the lift follows the line
  have hT2 : ∀ τ, T τ (x, 0) = ((T τ (x, 0)).1, 0) := fun τ => by
    obtain ⟨c, hc⟩ := hTc τ (x, 0)
    rw [hc]
    simp
  set L : unitInterval → E := fun t => K (t, C (T (t : ℝ) (x, 0)).1)
  have hL : Continuous L := K.continuous.comp (continuous_id.prodMk (hC.comp
    (continuous_fst.comp (hT.continuous.comp (continuous_subtype_val.prodMk continuous_const)))))
  have hpL : p ∘ L = p ∘ fun _ => C x := funext fun t => by
    show p (K (t, _)) = p (C x)
    rw [(hK t).proj_apply, hpC, hpC, ← hT2, ← hHe]
    exact hGH _ _
  have h := congrFun (hp.eq_of_comp_eq hL continuous_const hpL 0
    (by simp [L, hK0, hT0])) 1
  have hx : (T 1 (x, 0)).1 = a x := by
    rw [hT1]
    simp [hw, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
  simpa [L, hx] using h

namespace Necklace

variable [IsManifold (𝓡 2) ∞ F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {n : ℕ}
  (N : Necklace F n)

/-- If the lift of a map carrying a circle to itself carries a line over the circle to itself, a
rotation makes the lift the identity over the circle; it fixes the other sets over which the
lift was the identity. -/
theorem exists_fix_core (hp : IsCoveringMap p) (i : ZMod n) (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {F' : E → E}
    (hF : IsEquivariantLift p f F') (hcore : f '' N.core i = N.core i) {C : ℝ → E}
    (hC : Continuous C) (hpC : ∀ x, p (C x) = N.band i (x, 0)) (hinj : Injective C) {d : E → E}
    (hd : Continuous d) (hpd : ∀ z, p (d z) = p z) (hdC : ∀ x, C (x + 1) = d (C x)) {y : ℝ}
    (hy : F' (C 0) = C y) {P : Set F} (hP : ∀ x t, N.band i (x, t) ∈ P → F' (C x) = C x) :
    ∃ (h : F → F) (K : E → E), IsSmoothlyIsotopicToId (𝓡 2) P h ∧ IsEquivariantLift p h K ∧
      (∀ z, p z ∈ P → K z = z) ∧ ∀ z, p z ∈ N.core i → K (F' z) = z := by
  have hb := N.isAnnularBand i
  obtain ⟨σ, τ, hσ, -, G, δ, hδ, hGs, hGe, hGp, hG0, hGpos, -⟩ :=
    (hb.diffeomorph_comp f).exists_oriented_transition hb
      ((range_comp f fun x => N.band i (x, 0)).trans hcore)
  have hmem : ∀ x : ℝ, (x, (0 : ℝ)) ∈ {q : ℝ × ℝ | |q.2| < δ} := fun x => by simp [hδ]
  set α : ℝ → ℝ := fun x => (G (x, 0)).1 with hαdef
  have hα : ∀ x, N.band i (α x, 0) = f (N.band i (σ * x, 0)) := fun x => by
    rw [show (α x, (0 : ℝ)) = G (x, 0) from Prod.ext rfl (hG0 x).symm, hGe _ (hmem x)]
    simp
  have hαs : ContDiff ℝ ∞ α :=
    (hGs.comp_contDiff (contDiff_id.prodMk contDiff_const) hmem).fst
  have hαp : ∀ x, α (x + 1) = α x + 1 := fun x => by
    simpa [hαdef] using congrArg Prod.fst (hGp (x, 0))
  have hαd : ∀ x, 0 < deriv α x := fun x => by
    have hd := ((hGs.contDiffAt ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (hmem x))).differentiableAt (by simp)).hasFDerivAt
    have hd' : HasDerivAt α (fderiv ℝ G (x, 0) (1, 0)).1 x :=
      hasFDerivAt_fst.comp_hasDerivAt (f := fun y => G (y, 0)) x
        (hd.comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x
          (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ))))
    rw [hd'.deriv]
    exact hGpos x
  -- the integer which makes the parameter that of the lift
  obtain ⟨m, hm⟩ : ∃ m : ℤ, y = α 0 + m := by
    have h : N.band i (α 0, 0) = N.band i (y, 0) := by
      rw [hα, mul_zero, ← hpC y, ← hy, hF.proj_apply, hpC]
    exact (hb.injective_mod _ _ h).2
  set β : ℝ → ℝ := fun x => α x + m with hβ
  have hline : ∀ x, C (β x) = F' (C (σ * x)) := congrFun <| hp.eq_of_comp_eq
    (hC.comp (hαs.continuous.add continuous_const))
    (hF.continuous.comp (hC.comp (continuous_const.mul continuous_id)))
    (funext fun x => by
      show p (C (α x + m)) = p (F' (C (σ * x)))
      rw [hpC, hb.apply_add_int, hα, hF.proj_apply, hpC]) 0
    (by show C (α 0 + m) = F' (C (σ * 0)); rw [mul_zero, hy, hm])
  have hβp : ∀ x, β (x + 1) = β x + 1 := fun x => by simp only [hβ, hαp]; ring
  -- the sense of the circle
  obtain rfl : σ = 1 := by
    rcases hσ with rfl | rfl
    · rfl
    exfalso
    have h1 : C (β 0 + 1) = F' (C 1) := by
      rw [hdC, hline, ← hF.comm d hd hpd, ← hdC]
      norm_num
    have h2 : C (β 0 - 1) = F' (C 1) := by
      have h := hβp (-1)
      rw [show (-1 : ℝ) + 1 = 0 by norm_num] at h
      rw [show β 0 - 1 = β (-1) by linarith, hline]
      norm_num
    have := hinj (h1.trans h2.symm)
    linarith
  obtain ⟨h, K, hh, hK, hKP, hKC⟩ := hb.exists_rotation_lift hp hC hpC (a := β)
    (hαs.add contDiff_const) hβp (fun x => by simpa [hβ] using hαd x) (P := P)
    fun x t hx => hinj (by rw [hline, one_mul, hP x t hx])
  refine ⟨h, K, hh, hK, hKP, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := hz
  obtain ⟨γ, hγ, hpγ, rfl⟩ := exists_deck hp (x := C x) (y := z) (by rw [hpC]; exact hx)
  rw [hF.comm γ hγ hpγ, hK.comm γ hγ hpγ, ← one_mul x, ← hline, hKC, one_mul]

end Necklace

end Canon

end
