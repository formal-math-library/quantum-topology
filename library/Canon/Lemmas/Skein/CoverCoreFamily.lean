/-
Moving the cores of framed links through a covering: the framing follows.
-/
import Canon.Lemmas.Skein.CoverFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Families of cores through a covering

Let `π : V → M` be a map from an inner product space to a manifold whose fibres are the cosets
of an additive subgroup `Γ` (`Skein.IsLatticeCover`).  A framed link of `M` is the image of a
family of bands modulo `Γ`; its cores are the curves `s ↦ b i (s, 0)`.

This file shows that a framed link can be dragged along any smooth family of cores: if the
curves `K u i`, `0 ≤ u ≤ 1`, are immersed, closed up by fixed period vectors, embedded and
pairwise disjoint modulo `Γ`, then every family of bands on the cores `K 0` is isotopic to a
family of bands on the cores `K 1`, of the form `(s, t) ↦ K 1 i s + t • w i s` for a smooth
periodic field `w`.  The framing cannot be followed along the family by one formula; but a field
orthogonal to the core stays transverse for a short time, and isotopy is transitive.

## Main results

* `Skein.IsLatticeCover.exists_pos_forall_isBandFamilyMod_thinBand`: thin bands around a family
  of band germs modulo `Γ` are families of bands modulo `Γ`, with a uniform width.
* `Skein.IsLatticeCover.exists_isotopic_of_coreFamily_step`: one short step.
* `Skein.IsLatticeCover.exists_isotopic_of_coreFamily`: the general statement.
* `Skein.IsLatticeCover.exists_isotopic_single_of_coreFamily`: the case of one component.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Thin bands upstairs, with a uniform width.**  For a jointly smooth family `F u` of band
germs modulo `Γ`, `u ∈ [0, 1]`, there is `ε > 0` such that for every `u ∈ [0, 1]` and every
`0 < w ≤ ε` the thinner bands `(s, t) ↦ F u i (s, w * t)` form a family of bands modulo `Γ`. -/
theorem IsLatticeCover.exists_pos_forall_isBandFamilyMod_thinBand [T2Space M] {π : W → M}
    {Γ : AddSubgroup W} (hπ : IsLatticeCover I π Γ) {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → W}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod Γ (F u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBandFamilyMod Γ (thinBand w (F u)) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand (I := I)
    (Φ := fun u i p => π (F u i p)) (fun i => hπ.1.comp (hF i).contMDiff)
    (fun u hu => hπ.isBandGerm (hgerm u hu))
  refine ⟨ε, hε, fun u hu w hw hwε => ?_⟩
  exact hπ.isBandFamilyMod_of_isBandFamily
    (fun i => ((hgerm u hu).1 i).comp (contDiff_widthAffine 0 w)) (h u hu w hw hwε)

/-- The derivative of a map of the plane along the first coordinate, read on a horizontal
line. -/
theorem fderiv_apply_one_zero_eq {f : ℝ × ℝ → W} {s t : ℝ}
    (hf : DifferentiableAt ℝ f (s, t)) {g : ℝ → W} {g' : W} (hg : HasDerivAt g g' s)
    (h : ∀ r, f (r, t) = g r) : fderiv ℝ f (s, t) (1, 0) = g' := by
  have hline : HasDerivAt (fun r : ℝ => ((r, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have d1 : HasDerivAt (fun r : ℝ => f (r, t)) (fderiv ℝ f (s, t) (1, 0)) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hline
  have e : (fun r : ℝ => f (r, t)) = g := funext h
  rw [e] at d1
  exact d1.unique hg

/-- The derivative of a map of the plane along the second coordinate, read on a vertical
line. -/
theorem fderiv_apply_zero_one_eq {f : ℝ × ℝ → W} {s t : ℝ}
    (hf : DifferentiableAt ℝ f (s, t)) {g : ℝ → W} {g' : W} (hg : HasDerivAt g g' t)
    (h : ∀ r, f (s, r) = g r) : fderiv ℝ f (s, t) (0, 1) = g' := by
  have hline : HasDerivAt (fun r : ℝ => ((s, r) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have d1 : HasDerivAt (fun r : ℝ => f (s, r)) (fderiv ℝ f (s, t) (0, 1)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hline
  have e : (fun r : ℝ => f (s, r)) = g := funext h
  rw [e] at d1
  exact d1.unique hg

/-- **Moving the cores, one short step.**  Let `K u i` be a jointly smooth family of closed
curves upstairs with period vectors `v i`, embedded and pairwise disjoint modulo `Γ` for
`u ∈ [0, 1]`, whose velocities keep a positive inner product with the velocities at `u = 0`.
Then every family of bands modulo `Γ` on the cores `K 0` with period vectors `v` is carried to
some family of bands modulo `Γ` on the cores `K 1`, with the same period vectors and an
isotopic framed link downstairs. -/
theorem IsLatticeCover.exists_isotopic_of_coreFamily_step [T2Space M] {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {n : ℕ} {K : ℝ → Fin n → ℝ → V}
    (hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 i p.2) {v : Fin n → V}
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, K u i (s + 1) = K u i s + v i)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, 0 < ⟪deriv (K u i) s, deriv (K 0 i) s⟫_ℝ)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', K u i s - K u j s' ∈ Γ →
      i = j ∧ ∃ k : ℤ, s' = s + k)
    {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamilyMod Γ b) (hcore : ∀ i s, b i (s, 0) = K 0 i s)
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t) + v i) :
    ∃ w : Fin n → ℝ → V, (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i s, w i (s + 1) = w i s) ∧
      ∃ hb' : IsBandFamilyMod Γ fun i (p : ℝ × ℝ) => K 1 i p.1 + p.2 • w i p.1,
        (hπ.link hb).IsotopicB (hπ.link hb') := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv : ∀ i, v i ∈ Γ := fun i => by
    have h := hb.2.1 i 0 0
    rwa [hbper, add_sub_cancel_left] at h
  have hKu : ∀ u i, ContDiff ℝ ∞ (K u i) := fun u i =>
    (hK i).comp (contDiff_const.prodMk contDiff_id)
  have hKd : ∀ u i s, HasDerivAt (K u i) (deriv (K u i) s) s := fun u i s =>
    ((hKu u i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hbd : ∀ i p, DifferentiableAt ℝ (b i) p := fun i p =>
    ((hb.1 i).differentiable (by simp)).differentiableAt
  -- the velocity of the cores at time `0` and the transverse derivative of the bands
  set τ : Fin n → ℝ → V := fun i s => deriv (K 0 i) s with hτ
  set ν : Fin n → ℝ → V := fun i s => fderiv ℝ (b i) (s, 0) (0, 1) with hν
  have hτsm : ∀ i, ContDiff ℝ ∞ (τ i) := fun i => (contDiff_infty_iff_deriv.1 (hKu 0 i)).2
  have hνsm : ∀ i, ContDiff ℝ ∞ (ν i) := fun i => by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ (b i)) := (hb.1 i).fderiv_right (by simp)
    exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hττ : ∀ i s, 0 < ⟪τ i s, τ i s⟫_ℝ := fun i s => hpos 0 h0mem i s
  have hτb : ∀ i s, fderiv ℝ (b i) (s, 0) (1, 0) = τ i s := fun i s =>
    fderiv_apply_one_zero_eq (hbd i _) (hKd 0 i s) (fun r => hcore i r)
  have hτper : ∀ i s, τ i (s + 1) = τ i s := fun i s => by
    have e : (fun r => K 0 i (r + 1)) = fun r => K 0 i r + v i :=
      funext fun r => hper 0 h0mem i r
    have h1 : deriv (fun r => K 0 i (r + 1)) s = deriv (K 0 i) (s + 1) :=
      deriv_comp_add_const _ _ _
    rw [hτ]
    simp only
    rw [← h1, e, deriv_add_const]
  have hνper : ∀ i s, ν i (s + 1) = ν i s := fun i s => by
    have e : (fun p : ℝ × ℝ => b i (p + (1, 0))) = fun p => b i p + v i :=
      funext fun p => by
        have e0 : p + ((1 : ℝ), (0 : ℝ)) = (p.1 + 1, p.2) := by
          ext <;> simp
        rw [e0]
        exact hbper i p.1 p.2
    have h1 : fderiv ℝ (fun p : ℝ × ℝ => b i (p + (1, 0))) (s, 0) =
        fderiv ℝ (b i) ((s, 0) + (1, 0)) := fderiv_comp_add_right _
    rw [hν]
    simp only
    have h2 : ((s + 1, 0) : ℝ × ℝ) = (s, 0) + (1, 0) := by simp
    rw [h2, ← h1, e, fderiv_add_const]
  -- the transverse field, made orthogonal to the velocity
  set w : Fin n → ℝ → V := fun i s => ν i s - (⟪ν i s, τ i s⟫_ℝ / ⟪τ i s, τ i s⟫_ℝ) • τ i s
    with hw
  have hwsm : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    (hνsm i).sub ((((hνsm i).inner ℝ (hτsm i)).div ((hτsm i).inner ℝ (hτsm i))
      (fun s => (hττ i s).ne')).smul (hτsm i))
  have hwτ : ∀ i s, ⟪w i s, τ i s⟫_ℝ = 0 := fun i s => by
    simp only [hw, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [div_mul_cancel₀ _ (hττ i s).ne', sub_self]
  have hwper : ∀ i s, w i (s + 1) = w i s := fun i s => by
    simp only [hw, hνper, hτper]
  have hw0 : ∀ i s, w i s ≠ 0 := fun i s h0 => by
    have hinj' := hb.2.2.1 i s 0 (by simp)
    set c := ⟪ν i s, τ i s⟫_ℝ / ⟪τ i s, τ i s⟫_ℝ with hc
    have key : fderiv ℝ (b i) (s, 0) ((-c, 1) : ℝ × ℝ) = 0 := by
      have e2 : ((-c, 1) : ℝ × ℝ) = (-c) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
        simp
      rw [e2, map_add, map_smul, map_smul, hτb]
      have : w i s = ν i s - c • τ i s := rfl
      rw [this] at h0
      rw [one_smul, neg_smul, neg_add_eq_sub]
      exact h0
    have hz := hinj' (a₂ := 0) (by rw [key, map_zero])
    rw [Prod.mk_eq_zero] at hz
    exact one_ne_zero hz.2
  -- the family of band germs
  set F : ℝ → Fin n → ℝ × ℝ → V := fun u i p => K u i p.1 + p.2 • w i p.1 with hFdef
  have hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := fun i =>
    ((hK i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      ((contDiff_snd.comp contDiff_snd).smul ((hwsm i).comp (contDiff_fst.comp contDiff_snd)))
  have hFu : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    ((hKu u i).comp contDiff_fst).add (contDiff_snd.smul ((hwsm i).comp contDiff_fst))
  have hFd : ∀ u i p, DifferentiableAt ℝ (F u i) p := fun u i p =>
    ((hFu u i).differentiable (by simp)).differentiableAt
  have hFper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, F u i (s + 1, t) = F u i (s, t) + v i := by
    intro u hu i s t
    simp only [hFdef, hper u hu, hwper]
    abel
  have hF1 : ∀ u i s, fderiv ℝ (F u i) (s, 0) (1, 0) = deriv (K u i) s := fun u i s =>
    fderiv_apply_one_zero_eq (hFd u i _) (hKd u i s) (fun r => by simp [hFdef])
  have hF2 : ∀ u i s (a : ℝ), fderiv ℝ (fun p : ℝ × ℝ => F u i (p.1, a * p.2)) (s, 0) (0, 1) =
      a • w i s := fun u i s a => by
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => F u i (p.1, a * p.2)) (s, 0) := by
      have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F u i (p.1, a * p.2)) :=
        (hFu u i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
      exact (this.differentiable (by simp)).differentiableAt
    have hg : HasDerivAt (fun r : ℝ => K u i s + (a * r) • w i s) (a • w i s) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => a * r) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      simpa using (h1.smul_const (w i s)).const_add (K u i s)
    exact fderiv_apply_zero_one_eq hd hg (fun r => by simp [hFdef])
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod Γ (F u) := by
    intro u hu
    refine ⟨hFu u, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_⟩
    · rw [hFper u hu, add_sub_cancel_left]
      exact hv i
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      have hxy' : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        simp
      have h2 := hF2 u i s 1
      simp only [one_mul, one_smul] at h2
      rw [hxy', map_add, map_smul, map_smul, hF1, h2] at hxy
      have hx : x = 0 := by
        have h3 := congrArg (fun z => ⟪z, τ i s⟫_ℝ) hxy
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hwτ, mul_zero,
          add_zero, inner_zero_left] at h3
        exact (mul_eq_zero.1 h3).resolve_right (hpos u hu i s).ne'
      rw [hx, zero_smul, zero_add] at hxy
      have hy : y = 0 := (smul_eq_zero.1 hxy).resolve_right (hw0 i s)
      rw [hx, hy]
      rfl
    · refine hinj u hu i j s s' ?_
      simpa [hFdef] using h
  obtain ⟨ε, hε, hthin⟩ := hπ.exists_pos_forall_isBandFamilyMod_thinBand hF hgerm
  have hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => thinBand ε (F p.1) i p.2 := fun i =>
    (hF i).comp (contDiff_fst.prodMk ((contDiff_widthAffine 0 ε).comp contDiff_snd))
  have hb0 := hthin 0 h0mem ε hε le_rfl
  have hb1 := hthin 1 h1mem ε hε le_rfl
  have e1 : thinBand ε (F 1) = fun i (p : ℝ × ℝ) => K 1 i p.1 + p.2 • (ε • w i p.1) := by
    funext i p
    rw [← Prod.mk.eta (p := p), thinBand_apply]
    simp only [hFdef]
    rw [smul_smul, mul_comm]
  have hb1' : IsBandFamilyMod Γ fun i (p : ℝ × ℝ) => K 1 i p.1 + p.2 • (ε • w i p.1) :=
    e1 ▸ hb1
  refine ⟨fun i s => ε • w i s, fun i => (hwsm i).const_smul ε,
    fun i s => congrArg (ε • ·) (hwper i s), hb1', ?_⟩
  have hstep : (hπ.link hb0).IsotopicB (hπ.link hb1') :=
    (hπ.bandIsotopic (F := fun u => thinBand ε (F u)) hG
      (fun u hu => hthin u hu ε hε le_rfl) (hπ.coe_link hb0)
      (by rw [hπ.coe_link, e1])).isotopic
  have hjoin : (hπ.link hb).IsotopicB (hπ.link hb0) := by
    refine hπ.isotopic_of_core_eq_of_pos hb hb0 (fun i s t => ?_) (fun i s => ?_)
      (fun i s => ?_) (hπ.coe_link hb) (hπ.coe_link hb0)
    · rw [thinBand_apply, thinBand_apply, hFper 0 h0mem, hbper, add_sub_cancel_left,
        add_sub_cancel_left]
    · rw [thinBand_apply, hcore]
      simp [hFdef]
    · refine ⟨ε, hε, -(ε * (⟪ν i s, τ i s⟫_ℝ / ⟪τ i s, τ i s⟫_ℝ)), ?_⟩
      have e : thinBand ε (F 0) i = fun p : ℝ × ℝ => F 0 i (p.1, ε * p.2) := by
        funext p
        exact thinBand_apply ε (F 0) i p.1 p.2
      rw [e, hF2, hτb]
      simp only [hw]
      module
  exact Relation.EqvGen.trans _ _ _ hjoin hstep

/-- Along a jointly smooth family of immersed closed curves, two velocities at nearby times have
a positive inner product, uniformly: there is `δ > 0` such that for times `u, u' ∈ [0, 1]` with
`|u - u'| < δ` the velocities of `K u` and `K u'` at every parameter have a positive inner
product. -/
theorem exists_pos_forall_inner_deriv_pos {K : ℝ → ℝ → V}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 p.2) {v : V}
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, K u (s + 1) = K u s + v)
    (hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (K u) s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| < δ →
      ∀ s, 0 < ⟪deriv (K u) s, deriv (K u') s⟫_ℝ := by
  have hKu : ∀ u, ContDiff ℝ ∞ (K u) := fun u => hK.comp (contDiff_const.prodMk contDiff_id)
  -- the velocity is continuous in both variables
  have hT : Continuous fun p : ℝ × ℝ => deriv (K p.1) p.2 := by
    have e : (fun p : ℝ × ℝ => deriv (K p.1) p.2) =
        fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => K q.1 q.2) p (0, 1) := by
      funext p
      rw [← Prod.mk.eta (p := p)]
      exact (fderiv_apply_zero_one_eq ((hK.differentiable (by simp)).differentiableAt)
        (((hKu p.1).differentiable (by simp)).differentiableAt.hasDerivAt) (fun r => rfl)).symm
    rw [e]
    exact (hK.continuous_fderiv (by simp)).clm_apply continuous_const
  -- and has period `1` in the parameter of the curve
  have hTper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (K u) (s + 1) = deriv (K u) s := by
    intro u hu s
    have e : (fun r => K u (r + 1)) = fun r => K u r + v := funext fun r => hper u hu r
    have h1 : deriv (fun r => K u (r + 1)) s = deriv (K u) (s + 1) := deriv_comp_add_const _ _ _
    rw [← h1, e, deriv_add_const]
  set φ : ℝ × ℝ × ℝ → ℝ := fun x => ⟪deriv (K x.1) x.2.2, deriv (K x.2.1) x.2.2⟫_ℝ with hφ
  have hφc : Continuous φ :=
    (hT.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inner
      (hT.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
  set C : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1) with hC
  have hCc : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set D : Set (ℝ × ℝ × ℝ) := C ∩ φ ⁻¹' Iic 0 with hD
  have hDc : IsCompact D := hCc.inter_right (isClosed_Iic.preimage hφc)
  -- it suffices to treat parameters in `[0, 1]`
  have hred : ∀ δ : ℝ, (∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| < δ →
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < φ (u, u', s)) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      |u - u'| < δ → ∀ s, 0 < ⟪deriv (K u) s, deriv (K u') s⟫_ℝ := by
    intro δ h u hu u' hu' hlt s
    have hp : Function.Periodic (fun s => ⟪deriv (K u) s, deriv (K u') s⟫_ℝ) 1 := fun r => by
      simp only [hTper u hu, hTper u' hu']
    obtain ⟨y, hy, hsy⟩ := hp.exists_mem_Ico₀ one_pos s
    rw [hsy]
    exact h u hu u' hu' hlt y ⟨hy.1, hy.2.le⟩
  rcases D.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, hred 1 fun u hu u' hu' _ s hs => ?_⟩
    by_contra hcon
    have : ((u, u', s) : ℝ × ℝ × ℝ) ∈ D := ⟨⟨hu, hu', hs⟩, not_lt.1 hcon⟩
    rw [hemp] at this
    exact this
  · obtain ⟨x₀, hx₀, hmin⟩ := hDc.exists_isMinOn hne
      (f := fun x : ℝ × ℝ × ℝ => |x.1 - x.2.1|) (by fun_prop)
    have hδ : 0 < |x₀.1 - x₀.2.1| := by
      rw [abs_pos, sub_ne_zero]
      intro heq
      have h1 : φ x₀ ≤ 0 := hx₀.2
      have h2 : 0 < φ x₀ := by
        simp only [hφ]
        rw [← heq]
        exact real_inner_self_pos.2 (hder x₀.1 hx₀.1.1 x₀.2.2)
      exact absurd h1 (not_le.2 h2)
    refine ⟨|x₀.1 - x₀.2.1|, hδ, hred _ fun u hu u' hu' hlt s hs => ?_⟩
    by_contra hcon
    have hmem : ((u, u', s) : ℝ × ℝ × ℝ) ∈ D := ⟨⟨hu, hu', hs⟩, not_lt.1 hcon⟩
    have := hmin hmem
    simp only at this
    exact absurd hlt (not_lt.2 this)

/-- **Moving the cores.**  Let `π : V → M` have the cosets of `Γ` as fibres and let `K u i`,
`i : Fin n`, be a jointly smooth family of closed curves upstairs: going once around `K u i` adds
the period vector `v i`, and for `0 ≤ u ≤ 1` the velocities vanish nowhere and two points of the
curves differ by an element of `Γ` only on the same curve, at parameters differing by an integer.
Then every family of bands modulo `Γ` with cores `K 0` and period vectors `v` is isotopic
downstairs to a family of bands modulo `Γ` with cores `K 1`, of the form
`(s, t) ↦ K 1 i s + t • w i s` for smooth fields `w i` of period `1`.  Only the cores are given
along the family; the framing at the end is whatever the isotopy makes of it. -/
theorem IsLatticeCover.exists_isotopic_of_coreFamily [T2Space M] {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {n : ℕ} {K : ℝ → Fin n → ℝ → V}
    (hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 i p.2) {v : Fin n → V}
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, K u i (s + 1) = K u i s + v i)
    (hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, deriv (K u i) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', K u i s - K u j s' ∈ Γ →
      i = j ∧ ∃ k : ℤ, s' = s + k)
    {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamilyMod Γ b) (hcore : ∀ i s, b i (s, 0) = K 0 i s)
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t) + v i) :
    ∃ w : Fin n → ℝ → V, (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i s, w i (s + 1) = w i s) ∧
      ∃ hb' : IsBandFamilyMod Γ fun i (p : ℝ × ℝ) => K 1 i p.1 + p.2 • w i p.1,
        (hπ.link hb).IsotopicB (hπ.link hb') := by
  -- a uniform number of time steps
  have hδ : ∀ i, ∃ N : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      |u - u'| ≤ 1 / ((N : ℝ) + 1) → ∀ s, 0 < ⟪deriv (K u i) s, deriv (K u' i) s⟫_ℝ := by
    intro i
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_inner_deriv_pos (K := fun u => K u i) (hK i)
      (fun u hu s => hper u hu i s) (fun u hu s => hder u hu i s)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun u hu u' hu' hle s => h u hu u' hu' (hle.trans_lt hN) s⟩
  choose N₀ hN₀ using hδ
  set N : ℕ := ∑ i, N₀ i with hNdef
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hstepN : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ 1 / ((N : ℝ) + 1) →
      ∀ s, 0 < ⟪deriv (K u i) s, deriv (K u' i) s⟫_ℝ := by
    intro i u hu u' hu' hle s
    refine hN₀ i u hu u' hu' (hle.trans ?_) s
    have h1 : (N₀ i : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (N₀ j)) (Finset.mem_univ i)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- the times `j / (N + 1)` lie in `[0, 1]`
  have hmem : ∀ (j : ℕ), j + 1 ≤ N + 1 → ∀ u ∈ Icc (0 : ℝ) 1,
      ((j : ℝ) + u) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
    intro j hj u hu
    have hj' : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    refine ⟨div_nonneg (by linarith [hu.1]) hNpos.le, ?_⟩
    rw [div_le_one hNpos]
    linarith [hu.2]
  -- one step, from the time `j / (N + 1)` to the next
  have adv : ∀ (j : ℕ), j + 1 ≤ N + 1 → ∀ (b₀ : Fin n → ℝ × ℝ → V)
      (hb₀ : IsBandFamilyMod Γ b₀), (∀ i s, b₀ i (s, 0) = K ((j : ℝ) / ((N : ℝ) + 1)) i s) →
      (∀ i s t, b₀ i (s + 1, t) = b₀ i (s, t) + v i) → (hπ.link hb).IsotopicB (hπ.link hb₀) →
      ∃ w : Fin n → ℝ → V, (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i s, w i (s + 1) = w i s) ∧
        ∃ hb' : IsBandFamilyMod Γ fun i (p : ℝ × ℝ) =>
            K (((j : ℝ) + 1) / ((N : ℝ) + 1)) i p.1 + p.2 • w i p.1,
          (hπ.link hb).IsotopicB (hπ.link hb') := by
    intro j hj b₀ hb₀ hcore₀ hbper₀ hiso
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨w, hw, hwp, hb', hiso'⟩ := hπ.exists_isotopic_of_coreFamily_step
      (K := fun u => K (((j : ℝ) + u) / ((N : ℝ) + 1)))
      (fun i => by
        have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((j : ℝ) + p.1) / ((N : ℝ) + 1), p.2) := by
          fun_prop
        exact (hK i).comp h)
      (fun u hu i s => hper _ (hmem j hj u hu) i s)
      (fun u hu i s => hstepN i _ (hmem j hj u hu) _ (hmem j hj 0 h0mem) (by
        rw [← sub_div, add_sub_add_left_eq_sub, sub_zero, abs_of_nonneg
          (div_nonneg hu.1 hNpos.le)]
        exact div_le_div_of_nonneg_right hu.2 hNpos.le) s)
      (fun u hu i i' s s' h => hinj _ (hmem j hj u hu) i i' s s' h) hb₀
      (fun i s => by rw [hcore₀, add_zero]) hbper₀
    exact ⟨w, hw, hwp, hb', Relation.EqvGen.trans _ _ _ hiso hiso'⟩
  -- induction on the steps
  have key : ∀ j : ℕ, j + 1 ≤ N + 1 →
      ∃ w : Fin n → ℝ → V, (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i s, w i (s + 1) = w i s) ∧
        ∃ hb' : IsBandFamilyMod Γ fun i (p : ℝ × ℝ) =>
            K (((j : ℝ) + 1) / ((N : ℝ) + 1)) i p.1 + p.2 • w i p.1,
          (hπ.link hb).IsotopicB (hπ.link hb') := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine adv 0 hj b hb (fun i s => ?_) hbper (Relation.EqvGen.refl _)
      rw [hcore, Nat.cast_zero, zero_div]
    | succ j ih =>
      intro hj
      obtain ⟨w, hw, hwp, hb', hiso⟩ := ih (by omega)
      have hjmem := hmem j (by omega) 1 ⟨zero_le_one, le_rfl⟩
      have := adv (j + 1) hj _ hb' (fun i s => by
        simp only [zero_smul, add_zero, Nat.cast_add, Nat.cast_one]) (fun i s t => by
        simp only [hper _ hjmem, hwp]
        abel) hiso
      simpa only [Nat.cast_add, Nat.cast_one] using this
  have hfin := key N le_rfl
  rw [div_self hNpos.ne'] at hfin
  exact hfin

/-- **Moving the core of a framed knot.**  The case of one component of
`Skein.IsLatticeCover.exists_isotopic_of_coreFamily`, for a band along the core `K 0` in the
direction of a periodic field `w`: it is isotopic downstairs to a band along the core `K 1` in
the direction of some smooth periodic field. -/
theorem IsLatticeCover.exists_isotopic_single_of_coreFamily [T2Space M] {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {K : ℝ → ℝ → V}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 p.2) {v : V}
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, K u (s + 1) = K u s + v)
    (hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (K u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', K u s - K u s' ∈ Γ → ∃ k : ℤ, s' = s + k)
    {w : ℝ → V} (hwp : ∀ s, w (s + 1) = w s)
    (hb : IsBandFamilyMod Γ ![fun p : ℝ × ℝ => K 0 p.1 + p.2 • w p.1]) :
    ∃ w' : ℝ → V, ContDiff ℝ ∞ w' ∧ (∀ s, w' (s + 1) = w' s) ∧
      ∃ hb' : IsBandFamilyMod Γ ![fun p : ℝ × ℝ => K 1 p.1 + p.2 • w' p.1],
        (hπ.link hb).IsotopicB (hπ.link hb') := by
  obtain ⟨w', hw', hwp', hb', hiso⟩ := hπ.exists_isotopic_of_coreFamily
    (K := fun u (_ : Fin 1) => K u) (v := fun _ => v) (fun _ => hK)
    (fun u hu _ s => hper u hu s) (fun u hu _ s => hder u hu s)
    (fun u hu i j s s' h => ⟨Subsingleton.elim i j, hinj u hu s s' h⟩) hb
    (fun i s => by simp [Fin.fin_one_eq_zero i])
    (fun i s t => by
      simp [Fin.fin_one_eq_zero i, hper 0 ⟨le_rfl, zero_le_one⟩, hwp, add_right_comm])
  have e : (fun (i : Fin 1) (p : ℝ × ℝ) => K 1 p.1 + p.2 • w' i p.1) =
      ![fun p : ℝ × ℝ => K 1 p.1 + p.2 • w' 0 p.1] := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hb'' : IsBandFamilyMod Γ ![fun p : ℝ × ℝ => K 1 p.1 + p.2 • w' 0 p.1] := e ▸ hb'
  refine ⟨w' 0, hw' 0, hwp' 0, hb'', ?_⟩
  have hlink : hπ.link hb'' = hπ.link hb' := by
    apply SetLike.coe_injective
    rw [hπ.coe_link, hπ.coe_link, e]
  rw [hlink]
  exact hiso

end Skein
