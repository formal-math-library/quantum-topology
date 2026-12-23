/-
Framed links along a smooth family of core curves.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.BandPerturbation
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Skein.Fibred.PeriodicPartition
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Framed links along a family of cores

Along a smooth family `C u`, `0 ≤ u ≤ 1`, of systems of disjoint embedded closed curves in the
interior of a manifold, every framed link with cores `C 0` is isotopic to a framed link with
cores `C 1`.  Hence the span of the classes of the framed links with cores `C u` does not depend
on `u`.

The framing is carried along by a formula on the parameters of the bands, without ambient
isotopies, so that the model vector space may be any normed space.  In a chart in which a piece
of the moving curve is a graph over a linear coordinate `ℓ`, a band `β` on the curve `γ₀` is
moved to the curve `γ₁` by `β + (γ₁ - γ₀) + ℓ (β - γ₀) • (γ₁' - γ₀') / ℓ γ₀'`: the first order
expansion of the diffeomorphism that moves the curves along the levels of `ℓ`.  It keeps every
transverse direction transverse.  A general family of cores is cut, near each time, into moves of
one such piece at a time by letting the time depend on the point of the curve.

## Main results

* `Skein.Fibred.exists_pos_forall_isCoreSystem`: core systems are stable under small
  perturbations with finitely many parameters.
* `Skein.Fibred.exists_isotopic_of_window`: moving one piece of the cores inside a chart.
* `Skein.Fibred.CoresCarried I c c'`: every framed link with cores `c` is isotopic to a framed
  link with cores `c'`, by an isotopy which keeps the numbering of the bands.
* `Skein.Fibred.coresCarried_of_isCoreFamily`: every framed link with cores `C 0` is isotopic
  to one with cores `C 1`, and conversely.
* `Skein.Fibred.coreSpan_eq_of_isCoreFamily`: the spans of the classes agree.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Closed curves with finitely many parameters -/

omit [IsManifold I ∞ M] in
/-- A map of the line with period `1` has the same values at parameters differing by an
integer. -/
theorem apply_add_int_of_periodic_curve {X : Type*} {f : ℝ → X} (hper : ∀ s, f (s + 1) = f s)
    (k : ℤ) (s : ℝ) : f (s + k) = f s := by
  have h : Function.Periodic f 1 := hper
  simpa using h.int_mul k s

omit [IsManifold I ∞ M] in
/-- A smooth curve with period `1` has injective differential at `s + k` as soon as it has at
`s`, for every integer `k`. -/
theorem injective_mfderiv_add_int_of_periodic_curve {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f)
    (hper : ∀ s, f (s + 1) = f s) (k : ℤ) {s : ℝ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I f s)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) I f (s + k)) := by
  set T : ℝ → ℝ := fun p => p + (k : ℝ) with hT
  have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ ℝ) s := (hasFDerivAt_id s).add_const _
  have hTm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) T s := hTd.differentiableAt.mdifferentiableAt
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) I f (T s) := hf.mdifferentiableAt (by simp)
  have e : f ∘ T = f := funext fun p => apply_add_int_of_periodic_curve hper k p
  have hcomp := mfderiv_comp s hfd hTm
  rw [e, mfderiv_eq_fderiv, hTd.fderiv] at hcomp
  rw [hcomp] at h
  intro a b hab
  exact h hab

/-- Immersion near a core system.  Let `Γ p` be a jointly smooth family of curves of period `1`,
with `Γ 0` a core system.  Then there is `η > 0` such that for `‖p‖ ≤ η` the differential of
`Γ p i` is injective at every parameter and the curves lie in the interior. -/
theorem exists_pos_forall_injective_mfderiv_of_isCoreSystem {n : ℕ} {Γ : P → Fin n → ℝ → M}
    (hΓ : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) I ∞ fun x : P × ℝ => Γ x.1 i x.2)
    (hper : ∀ p i s, Γ p i (s + 1) = Γ p i s) (h0 : IsCoreSystem I (Γ 0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : P, ‖p‖ ≤ η → ∀ (i : Fin n) (s : ℝ),
      Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (Γ p i) s) ∧ I.IsInteriorPoint (Γ p i s) := by
  have key : ∀ i : Fin n, ∃ η : ℝ, 0 < η ∧ ∀ p : P, ‖p‖ ≤ η → ∀ s : ℝ,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (Γ p i) s) ∧ I.IsInteriorPoint (Γ p i s) := by
    intro i
    set Q : Set (P × ℝ) := {x | Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) I (fun q : ℝ => Γ x.1 i q) x.2) ∧ I.IsInteriorPoint (Γ x.1 i x.2)} with hQ
    set K₀ : Set (P × ℝ) := {0} ×ˢ Icc 0 1 with hK₀
    have hK₀c : IsCompact K₀ := isCompact_singleton.prod isCompact_Icc
    have hsub : K₀ ⊆ interior Q := by
      rintro ⟨p, s⟩ ⟨hp, -⟩
      have hp0 : p = 0 := hp
      subst hp0
      rw [mem_interior_iff_mem_nhds]
      have h1 := eventually_injective_mfderiv_slice_prod (hΓ i) (x₀ := ((0 : P), s))
        (h0.2.2.1 i s)
      have hopen : IsOpen ((fun x : P × ℝ => Γ x.1 i x.2) ⁻¹' I.interior M) :=
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).preimage (hΓ i).continuous
      have h2 : ∀ᶠ x : P × ℝ in 𝓝 ((0 : P), s), I.IsInteriorPoint (Γ x.1 i x.2) :=
        hopen.mem_nhds (h0.2.2.2.2 i s)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
    refine ⟨δ / 2, by positivity, fun p hp s => ?_⟩
    set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
    have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
      have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
      have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
      rw [zsmul_eq_mul, mul_one] at this
      exact this.symm
    have hx : ((p, s₀) : P × ℝ) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(0, s₀), ⟨rfl, hs₀mem⟩, ?_⟩
      have hd : dist ((p, s₀) : P × ℝ) (0, s₀) = ‖p‖ := by
        simp [Prod.dist_eq]
      rw [hd]
      linarith
    obtain ⟨hx1, hx2⟩ := interior_subset (hδsub hx)
    have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Γ p i) := contMDiff_slice_prod (hΓ i) p
    rw [hs]
    refine ⟨injective_mfderiv_add_int_of_periodic_curve hsm (hper p i) _ hx1, ?_⟩
    rw [apply_add_int_of_periodic_curve (hper p i)]
    exact hx2
  choose ε hε hεi using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun p hp i s => hεi i p (hp.trans (hδi i)) s⟩

/-- Injectivity near a core system.  Let `Γ p` be a jointly smooth family of curves of period
`1`, with `Γ 0` a core system.  Then there is `η > 0` such that for `‖p‖ ≤ η` two points of the
curves `Γ p i` coincide only on the same curve, at parameters differing by an integer. -/
theorem exists_pos_forall_eq_of_isCoreSystem [T2Space M] [FiniteDimensional ℝ P] {n : ℕ}
    {Γ : P → Fin n → ℝ → M}
    (hΓ : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) I ∞ fun x : P × ℝ => Γ x.1 i x.2)
    (hper : ∀ p i s, Γ p i (s + 1) = Γ p i s) (h0 : IsCoreSystem I (Γ 0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : P, ‖p‖ ≤ η → ∀ (i j : Fin n) (s s' : ℝ),
      Γ p i s = Γ p j s' → i = j ∧ ∃ k : ℤ, s' = s + k := by
  set Ψ : Fin n → P × ℝ → P × M := fun i x => (x.1, Γ x.1 i x.2) with hΨ
  have hΨc : ∀ i, Continuous (Ψ i) := fun i => continuous_fst.prodMk (hΓ i).continuous
  set τ : ℤ → P × ℝ → P × ℝ := fun k x => (x.1, x.2 + k) with hτ
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  set K : Set (P × ℝ) := Metric.closedBall 0 1 ×ˢ Icc 0 1 with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 1).prod isCompact_Icc
  set h : P × ℝ → ℝ := fun x => ‖x.1‖ with hh
  have hhc : Continuous h := continuous_fst.norm
  have h0' : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set (P × ℝ)), IsOpen U ∧ InjOn (Ψ i) U ∧ x ∈ U ∧ τ k y ∈ U := by
    rintro i j ⟨p, s⟩ - ⟨p', s'⟩ - hp hp' heq
    have hp0 : p = 0 := norm_le_zero_iff.1 hp
    have hp0' : p' = 0 := norm_le_zero_iff.1 hp'
    subst hp0 hp0'
    simp only [hΨ, Prod.mk.injEq, true_and] at heq
    obtain ⟨hij, k, hk⟩ := h0.2.2.2.1 i j s s' heq
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderiv_slice_prod (hΓ i)
      (x₀ := ((0 : P), s)) (h0.2.2.1 i s)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨hij, -k, U, hUo, hU₀inj.mono hUU₀, hU, ?_⟩
    have : s' + ((-k : ℤ) : ℝ) = s := by
      rw [hk]
      push_cast
      ring
    show (((0 : P), s' + ((-k : ℤ) : ℝ)) : P × ℝ) ∈ U
    rw [this]
    exact hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc hτc hK hhc h0'
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun p hp i j s s' heq => ?_⟩
  have hperk : ∀ (i : Fin n) (k : ℤ) (s : ℝ), Γ p i (s + k) = Γ p i s :=
    fun i k s => apply_add_int_of_periodic_curve (hper p i) k s
  set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
  set s₀' := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s' with hs₀'
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs₀mem' : s₀' ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s'
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  have hs' : s' = s₀' + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s'
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  have hp1 : p ∈ Metric.closedBall (0 : P) 1 := by
    rw [mem_closedBall_zero_iff]
    exact hp.trans (min_le_right _ _)
  have hxK : ((p, s₀) : P × ℝ) ∈ K := ⟨hp1, hs₀mem⟩
  have hyK : ((p, s₀') : P × ℝ) ∈ K := ⟨hp1, hs₀mem'⟩
  have hxy : Ψ i (p, s₀) = Ψ j (p, s₀') := by
    simp only [hΨ, Prod.mk.injEq, true_and]
    rw [← hperk i (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s) s₀,
      ← hperk j (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s') s₀', ← hs, ← hs']
    exact heq
  obtain ⟨hij, k, U, hUo, hUinj, hxU, hyU⟩ :=
    hmain i j _ hxK _ hyK (hp.trans (min_le_left _ _)) (hp.trans (min_le_left _ _)) hxy
  subst hij
  have hval : Ψ i (p, s₀) = Ψ i (τ k (p, s₀')) := by
    rw [hxy]
    simp only [hΨ, hτ, Prod.mk.injEq, true_and]
    exact (hperk i k s₀').symm
  have hpair := hUinj hxU hyU hval
  simp only [hτ, Prod.mk.injEq, true_and] at hpair
  refine ⟨rfl, toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' - toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s
    - k, ?_⟩
  push_cast
  rw [hs', hs] at *
  linarith

/-- **Core systems are stable under small perturbations.**  Let `Γ p` be a family of curves
depending jointly smoothly on a parameter `p` of a finite-dimensional normed space, of period
`1`, with `Γ 0` a core system.  Then there is `η > 0` such that `Γ p` is a core system for every
`p` with `‖p‖ ≤ η`. -/
theorem exists_pos_forall_isCoreSystem [T2Space M] [FiniteDimensional ℝ P] {n : ℕ}
    {Γ : P → Fin n → ℝ → M}
    (hΓ : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) I ∞ fun x : P × ℝ => Γ x.1 i x.2)
    (hper : ∀ p i s, Γ p i (s + 1) = Γ p i s) (h0 : IsCoreSystem I (Γ 0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : P, ‖p‖ ≤ η → IsCoreSystem I (Γ p) := by
  obtain ⟨η₁, hη₁, hA⟩ := exists_pos_forall_eq_of_isCoreSystem hΓ hper h0
  obtain ⟨η₂, hη₂, hB⟩ := exists_pos_forall_injective_mfderiv_of_isCoreSystem hΓ hper h0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun p hp => ?_⟩
  have hp1 : ‖p‖ ≤ η₁ := hp.trans (min_le_left _ _)
  have hp2 : ‖p‖ ≤ η₂ := hp.trans (min_le_right _ _)
  exact ⟨fun i => contMDiff_slice_prod (hΓ i) p, hper p, fun i s => (hB p hp2 i s).1, hA p hp1,
    fun i s => (hB p hp2 i s).2⟩

/-! ### Moving one piece of the cores -/

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **Transport of a band to first order.**  Let `β` be a map of the plane with injective
derivative at `(s, 0)`, where its value is `γ s`, and let the curves `D`, `Q` satisfy
`D' s = ℓ (γ' s) • Q s` and `1 + ℓ (Q s) ≠ 0` for a linear functional `ℓ`.  Then the transported
map `β + D + ℓ (β - γ) • Q` has injective derivative at `(s, 0)`: its derivative there is that
of `β` followed by the injective linear map `x ↦ x + ℓ x • Q s`. -/
theorem injective_fderiv_transport {β : ℝ × ℝ → E} {γ D Q : ℝ → E} {ℓ : E →L[ℝ] ℝ} {s : ℝ}
    (hβ : DifferentiableAt ℝ β (s, 0)) (hγ : DifferentiableAt ℝ γ s)
    (hD : DifferentiableAt ℝ D s) (hQ : DifferentiableAt ℝ Q s) (hβγ : β (s, 0) = γ s)
    (hDQ : deriv D s = ℓ (deriv γ s) • Q s) (hpos : 1 + ℓ (Q s) ≠ 0)
    (hinj : Function.Injective (fderiv ℝ β (s, 0))) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => β p + D p.1 + ℓ (β p - γ p.1) • Q p.1) (s, 0)) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, (0 : ℝ)) :=
    hasFDerivAt_fst
  have hD' : HasFDerivAt (fun p : ℝ × ℝ => D p.1)
      ((fderiv ℝ D s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) :=
    HasFDerivAt.comp (s, (0 : ℝ)) (by exact hD.hasFDerivAt) hfst
  have hγ' : HasFDerivAt (fun p : ℝ × ℝ => γ p.1)
      ((fderiv ℝ γ s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) :=
    HasFDerivAt.comp (s, (0 : ℝ)) (by exact hγ.hasFDerivAt) hfst
  have hQ' : HasFDerivAt (fun p : ℝ × ℝ => Q p.1)
      ((fderiv ℝ Q s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) :=
    HasFDerivAt.comp (s, (0 : ℝ)) (by exact hQ.hasFDerivAt) hfst
  have ha : HasFDerivAt (fun p : ℝ × ℝ => ℓ (β p - γ p.1))
      (ℓ.comp (fderiv ℝ β (s, 0) - (fderiv ℝ γ s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (s, 0) :=
    ℓ.hasFDerivAt.comp (s, (0 : ℝ)) (hβ.hasFDerivAt.sub hγ')
  have hT : HasFDerivAt (fun p : ℝ × ℝ => β p + D p.1 + ℓ (β p - γ p.1) • Q p.1) _ (s, 0) :=
    (hβ.hasFDerivAt.add hD').add (ha.smul hQ')
  rw [hT.fderiv, injective_iff_map_eq_zero]
  intro v hv
  set z : E := fderiv ℝ β (s, 0) v with hz
  have h0 : ℓ (β (s, 0) - γ s) = 0 := by rw [hβγ, sub_self, map_zero]
  have hv' : z + ℓ z • Q s = 0 := by
    have e : z + ℓ z • Q s = z + v.1 • deriv D s + (ℓ z - v.1 * ℓ (deriv γ s)) • Q s := by
      rw [hDQ, sub_smul, smul_smul]
      abel
    rw [e, ← hv]
    simp [h0, hz, fderiv_eq_smul_deriv]
  have hℓ : ℓ z = 0 := by
    have h1 : ℓ (z + ℓ z • Q s) = 0 := by rw [hv', map_zero]
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : ℓ z * (1 + ℓ (Q s)) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 hpos
  rw [hℓ, zero_smul, add_zero] at hv'
  exact (injective_iff_map_eq_zero _).1 hinj v hv'

/-- **Moving one piece of the cores inside a chart.**  Let `c v` be a jointly smooth family of
core systems which moves only the part of the curve `i₀` with parameters in a closed set `S` of
period `1`.  Suppose that for all `v` this part lies in the domain of one chart, where it is a
graph over a linear coordinate: `ℓ` is positive on its velocity read in the chart.  Then every
framed link with cores `c 0` is isotopic to a framed link with cores `c 1`.

In the chart, the band `β` on the curve `g 0` is moved to the curve `g v` by
`β + (g v - g 0) + ℓ (β - g 0) • ((g v)' - (g 0)') / ℓ (g 0)'`.  Along the core its differential
is that of `β` followed by an injective linear map carrying the velocity of `g 0` to that of
`g v`, so these maps are germs of bands, and thin bands around their cores are bands. -/
theorem exists_isotopic_of_window [T2Space M] {n : ℕ} {c : ℝ → Fin n → ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hcore : ∀ v, IsCoreSystem I (c v)) (i₀ : Fin n) {S : Set ℝ} (hS : IsClosed S)
    (hSper : ∀ s, s + 1 ∈ S ↔ s ∈ S)
    (hfix : ∀ v i s, i ≠ i₀ ∨ s ∉ S → c v i s = c 0 i s) (x₀ : M)
    (hU : ∀ v, ∀ s ∈ S, c v i₀ s ∈ (extChartAt I x₀).source) (ℓ : E →L[ℝ] ℝ)
    (hℓ : ∀ v, ∀ s ∈ S, 0 < ℓ (deriv (fun r => extChartAt I x₀ (c v i₀ r)) s))
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c 0 i s)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M) (hb' : IsBandFamily I b'),
      (L' : Set M) = bandSet b' ∧ (∀ i s, b' i (s, 0) = c 1 i s) ∧ L.IsotopicB L' ∧
        OrientedFramedLink.Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, b', hb'⟩ := by
  classical
  set φ := extChartAt I x₀ with hφ
  set V : Set E := interior φ.target with hV
  have hVo : IsOpen V := isOpen_interior
  have hcper : ∀ w i s, c w i (s + 1) = c w i s := fun w => (hcore w).2.1
  have hcint : ∀ w i s, I.IsInteriorPoint (c w i s) := fun w => (hcore w).2.2.2.2
  -- the cores and the band in the chart
  set g : ℝ × ℝ → E := fun q => φ (c q.1 i₀ q.2) with hg
  set O₁ : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => c q.1 i₀ q.2) ⁻¹' φ.source with hO₁
  have hO₁o : IsOpen O₁ := isOpen_preimage_extChartAt_source (hc i₀).continuous x₀
  have hgs : ContDiffOn ℝ ∞ g O₁ := contDiffOn_extChartAt_comp (hc i₀) x₀
  set g₂ : ℝ × ℝ → E := fun q => fderiv ℝ g q (0, 1) with hg₂
  have hg₂s : ContDiffOn ℝ ∞ g₂ O₁ :=
    (hgs.fderiv_of_isOpen hO₁o (by simp)).clm_apply contDiffOn_const
  set β : ℝ × ℝ → E := fun x => φ (b i₀ x) with hβ
  set O₂ : Set (ℝ × ℝ) := b i₀ ⁻¹' φ.source with hO₂
  have hO₂o : IsOpen O₂ := isOpen_preimage_extChartAt_source (hb.1 i₀).continuous x₀
  have hβs : ContDiffOn ℝ ∞ β O₂ := contDiffOn_extChartAt_comp (hb.1 i₀) x₀
  have hgd : ∀ w s, (w, s) ∈ O₁ → DifferentiableAt ℝ g (w, s) := fun w s hq =>
    (hgs.contDiffAt (hO₁o.mem_nhds hq)).differentiableAt (by simp)
  have hg₂d : ∀ w s, (w, s) ∈ O₁ → HasDerivAt (fun r => g (w, r)) (g₂ (w, s)) s := by
    intro w s hq
    have hline : HasDerivAt (fun r : ℝ => ((w, r) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s w).prodMk (hasDerivAt_id s)
    exact (hgd w s hq).hasFDerivAt.comp_hasDerivAt s hline
  have hSO₁ : ∀ w, ∀ s ∈ S, (w, s) ∈ O₁ := fun w s hs => hU w s hs
  have hℓ' : ∀ w, ∀ s ∈ S, 0 < ℓ (g₂ (w, s)) := fun w s hs => by
    rw [← (hg₂d w s (hSO₁ w s hs)).deriv]
    exact hℓ w s hs
  have hβ0 : ∀ s, β (s, 0) = g (0, s) := fun s => by
    show φ (b i₀ (s, 0)) = φ (c 0 i₀ s)
    rw [hbc]
  -- periodicity
  have hgper : ∀ w s, g (w, s + 1) = g (w, s) := fun w s => by
    show φ (c w i₀ (s + 1)) = φ (c w i₀ s)
    rw [hcper]
  have hg₂per : ∀ w s, g₂ (w, s + 1) = g₂ (w, s) := by
    intro w s
    have e : (fun q : ℝ × ℝ => g (q + (0, 1))) = g := by
      funext q
      have : q + ((0 : ℝ), (1 : ℝ)) = (q.1, q.2 + 1) := by
        ext <;> simp
      rw [this]
      exact hgper q.1 q.2
    have h1 : fderiv ℝ (fun q : ℝ × ℝ => g (q + (0, 1))) (w, s) =
        fderiv ℝ g ((w, s) + (0, 1)) := fderiv_comp_add_right _
    have h2 : ((w, s) : ℝ × ℝ) + (0, 1) = (w, s + 1) := by simp
    show fderiv ℝ g (w, s + 1) (0, 1) = fderiv ℝ g (w, s) (0, 1)
    rw [← h2, ← h1, e]
  have hβper : ∀ s t, β (s + 1, t) = β (s, t) := fun s t => by
    show φ (b i₀ (s + 1, t)) = φ (b i₀ (s, t))
    rw [hb.2.1]
  -- the transported band in the chart
  set Z : ℝ × ℝ × ℝ → E := fun y => β y.2 + (g (y.1, y.2.1) - g (0, y.2.1)) +
    ℓ (β y.2 - g (0, y.2.1)) • ((ℓ (g₂ (0, y.2.1)))⁻¹ • (g₂ (y.1, y.2.1) - g₂ (0, y.2.1)))
    with hZ
  have hZper : ∀ w s t, Z (w, s + 1, t) = Z (w, s, t) := fun w s t => by
    simp only [hZ, hgper, hg₂per, hβper]
  have hZ0 : ∀ w s, Z (w, s, 0) = g (w, s) := fun w s => by
    simp only [hZ, hβ0, sub_self, map_zero, zero_smul, add_zero]
    abel
  have hZzero : ∀ s t, Z (0, s, t) = β (s, t) := fun s t => by
    simp only [hZ, sub_self, smul_zero, add_zero]
  set A₁ : Set (ℝ × ℝ × ℝ) := (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) ⁻¹' O₁ with hA₁
  set A₂ : Set (ℝ × ℝ × ℝ) := (fun y : ℝ × ℝ × ℝ => ((0 : ℝ), y.2.1)) ⁻¹' O₁ with hA₂
  set A₃ : Set (ℝ × ℝ × ℝ) := (fun y : ℝ × ℝ × ℝ => y.2) ⁻¹' O₂ with hA₃
  have hA₁o : IsOpen A₁ := hO₁o.preimage (by fun_prop)
  have hA₂o : IsOpen A₂ := hO₁o.preimage (by fun_prop)
  have hA₃o : IsOpen A₃ := hO₂o.preimage (by fun_prop)
  have hcont₂ : ContinuousOn (fun y : ℝ × ℝ × ℝ => ℓ (g₂ (0, y.2.1))) A₂ :=
    ℓ.continuous.comp_continuousOn
      (hg₂s.continuousOn.comp (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ =>
        ((0 : ℝ), y.2.1)).continuousOn fun y hy => hy)
  set O₃ : Set (ℝ × ℝ × ℝ) :=
    (A₁ ∩ A₃) ∩ (A₂ ∩ (fun y : ℝ × ℝ × ℝ => ℓ (g₂ (0, y.2.1))) ⁻¹' {0}ᶜ) with hO₃
  have hO₃o : IsOpen O₃ :=
    (hA₁o.inter hA₃o).inter (hcont₂.isOpen_inter_preimage hA₂o isOpen_compl_singleton)
  have hZs : ContDiffOn ℝ ∞ Z O₃ := by
    have c1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => β y.2) O₃ :=
      hβs.comp contDiff_snd.contDiffOn fun y hy => hy.1.2
    have c2 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => g (y.1, y.2.1)) O₃ :=
      hgs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun y hy => hy.1.1
    have c3 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => g (0, y.2.1)) O₃ :=
      hgs.comp (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun y hy => hy.2.1
    have c4 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => g₂ (y.1, y.2.1)) O₃ :=
      hg₂s.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun y hy => hy.1.1
    have c5 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => g₂ (0, y.2.1)) O₃ :=
      hg₂s.comp (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun y hy => hy.2.1
    have c6 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => (ℓ (g₂ (0, y.2.1)))⁻¹) O₃ :=
      (ℓ.contDiff.comp_contDiffOn c5).inv fun y hy => hy.2.2
    exact (c1.add (c2.sub c3)).add
      ((ℓ.contDiff.comp_contDiffOn (c1.sub c3)).smul (c6.smul (c4.sub c5)))
  set O₄ : Set (ℝ × ℝ × ℝ) := O₃ ∩ Z ⁻¹' V with hO₄
  have hO₄o : IsOpen O₄ := hZs.continuousOn.isOpen_inter_preimage hO₃o hVo
  have hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun y => φ.symm (Z y)) O₄ :=
    (contMDiffOn_extChartAt_symm x₀).comp (hZs.mono inter_subset_left).contMDiffOn
      fun y hy => (interior_subset (s := φ.target) hy.2 : Z y ∈ φ.target)
  -- periodicity of the domain of the transported band
  have hO₄per : ∀ w s t, (w, s + 1, t) ∈ O₄ ↔ (w, s, t) ∈ O₄ := fun w s t => by
    simp only [hO₄, hO₃, hA₁, hA₂, hA₃, hO₁, hO₂, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, hcper, hg₂per, hZper, hb.2.1]
  -- where nothing moves the transported band is the band
  have hZfix : ∀ w s t, s ∉ S → (w, s, t) ∈ O₃ → Z (w, s, t) = β (s, t) := by
    intro w s t hs hy
    have hq : (w, s) ∈ O₁ := hy.1.1
    have hq0 : ((0 : ℝ), s) ∈ O₁ := hy.2.1
    have e1 : g (w, s) = g (0, s) := by
      show φ (c w i₀ s) = φ (c 0 i₀ s)
      rw [hfix w i₀ s (Or.inr hs)]
    have e2 : g₂ (w, s) = g₂ (0, s) := by
      have hev : (fun r => g (w, r)) =ᶠ[𝓝 s] fun r => g (0, r) := by
        filter_upwards [hS.isOpen_compl.mem_nhds hs] with r hr
        show φ (c w i₀ r) = φ (c 0 i₀ r)
        rw [hfix w i₀ r (Or.inr hr)]
      rw [← (hg₂d w s hq).deriv, ← (hg₂d 0 s hq0).deriv]
      exact hev.deriv_eq
    simp only [hZ, e1, e2, sub_self, smul_zero, add_zero]
  -- a width for which the band stays in the domain
  obtain ⟨ε, hε, hε1, hεO⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ S, ∀ t : ℝ,
      |t| ≤ ε → (w, s, t) ∈ O₄ := by
    set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ ((S ∩ Icc 0 1) ×ˢ {0}) with hK₀
    have hK₀c : IsCompact K₀ :=
      isCompact_Icc.prod ((isCompact_Icc.inter_left hS).prod isCompact_singleton)
    have hsub : K₀ ⊆ O₄ := by
      rintro ⟨w, s, t⟩ ⟨-, ⟨hs, -⟩, ht⟩
      have ht0 : t = 0 := ht
      subst ht0
      have hq : (w, s) ∈ O₁ := hSO₁ w s hs
      have hq0 : ((0 : ℝ), s) ∈ O₁ := hSO₁ 0 s hs
      refine ⟨⟨⟨hq, ?_⟩, hq0, (hℓ' 0 s hs).ne'⟩, ?_⟩
      · show b i₀ (s, 0) ∈ φ.source
        rw [hbc]
        exact hq0
      · show Z (w, s, 0) ∈ V
        rw [hZ0]
        exact Manifold.extChartAt_mem_interior_target hq (hcint w i₀ s)
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open hO₄o hsub
    refine ⟨min (δ / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _,
      fun w hw s hs t ht => ?_⟩
    have hper : Function.Periodic (fun r : ℝ => (r ∈ S, (w, r, t) ∈ O₄)) 1 := fun r => by
      simp only [hSper, hO₄per]
    obtain ⟨s₀, hs₀, hs₀eq⟩ := hper.exists_mem_Ico₀ one_pos s
    simp only [Prod.mk.injEq, eq_iff_iff] at hs₀eq
    rw [hs₀eq.2]
    apply hδsub
    rw [Metric.mem_thickening_iff]
    refine ⟨(w, s₀, 0), ⟨hw, ⟨hs₀eq.1.1 hs, hs₀.1, hs₀.2.le⟩, rfl⟩, ?_⟩
    have hd : dist ((w, s₀, t) : ℝ × ℝ × ℝ) (w, s₀, 0) = |t| := by
      simp [Prod.dist_eq]
    rw [hd]
    have := ht.trans (min_le_left _ _)
    linarith
  -- a clamp of the transverse parameter, and of the time
  obtain ⟨χ, hχ, hχ1, hχid⟩ := exists_contDiff_retract_ball (P := ℝ) one_pos
  have hχ0 : χ 0 = 0 := hχid 0 (by norm_num)
  have hχε : ∀ t, |ε * χ t| ≤ ε := fun t => by
    have h1 : |χ t| ≤ 1 := by
      have := (hχ1 t).le
      rwa [Real.norm_eq_abs] at this
    rw [abs_mul, abs_of_pos hε]
    nlinarith
  have hχt : ∀ t : ℝ, |t| ≤ 1 / 3 → χ t = t := fun t ht => hχid t (by
    rw [Real.norm_eq_abs]
    exact ht)
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσmem : ∀ v, σ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  -- the family of band germs
  set F : ℝ → Fin n → ℝ × ℝ → M := fun v i x =>
    if i = i₀ ∧ x.1 ∈ S then φ.symm (Z (σ v, x.1, ε * χ x.2)) else b i (x.1, ε * χ x.2) with hF
  have hFpos : ∀ v s t, s ∈ S → F v i₀ (s, t) = φ.symm (Z (σ v, s, ε * χ t)) := fun v s t hs => by
    show (if i₀ = i₀ ∧ s ∈ S then φ.symm (Z (σ v, s, ε * χ t)) else b i₀ (s, ε * χ t)) = _
    rw [if_pos ⟨rfl, hs⟩]
  have hFneg : ∀ v i s t, i ≠ i₀ ∨ s ∉ S → F v i (s, t) = b i (s, ε * χ t) := fun v i s t h => by
    show (if i = i₀ ∧ s ∈ S then φ.symm (Z (σ v, s, ε * χ t)) else b i (s, ε * χ t)) = _
    rw [if_neg fun h' => h.elim (fun h1 => h1 h'.1) fun h2 => h2 h'.2]
  have hκ : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => ((σ y.1, y.2.1, ε * χ y.2.2) : ℝ × ℝ × ℝ)) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.mul (hχ.comp (contDiff_snd.comp contDiff_snd))))
  have hκ₂ : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => ((y.2.1, ε * χ y.2.2) : ℝ × ℝ)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.mul (hχ.comp (contDiff_snd.comp contDiff_snd)))
  have hκO : ∀ v s t, s ∈ S → (σ v, s, ε * χ t) ∈ O₄ := fun v s t hs =>
    hεO _ (hσmem v) s hs _ (hχε t)
  have hψβ : ∀ x ∈ O₂, φ.symm (β x) = b i₀ x := fun x hx => φ.left_inv hx
  have hFsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun y : ℝ × ℝ × ℝ => F y.1 i y.2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      intro y
      by_cases hs : y.2.1 ∈ S
      · have hmem : (fun y : ℝ × ℝ × ℝ => ((σ y.1, y.2.1, ε * χ y.2.2) : ℝ × ℝ × ℝ)) ⁻¹' O₄ ∈
            𝓝 y := (hO₄o.preimage hκ.continuous).mem_nhds (hκO y.1 y.2.1 y.2.2 hs)
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
            (fun y : ℝ × ℝ × ℝ => φ.symm (Z (σ y.1, y.2.1, ε * χ y.2.2))) y :=
          (hΨ.comp hκ.contMDiff.contMDiffOn fun y hy => hy).contMDiffAt hmem
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hmem] with y' hy'
        by_cases hs' : y'.2.1 ∈ S
        · exact hFpos y'.1 y'.2.1 y'.2.2 hs'
        · show F y'.1 i₀ (y'.2.1, y'.2.2) = _
          rw [hFneg y'.1 i₀ y'.2.1 y'.2.2 (Or.inr hs'), hZfix _ _ _ hs' hy'.1]
          exact (hψβ _ hy'.1.1.2).symm
      · have hmem : {y : ℝ × ℝ × ℝ | y.2.1 ∉ S} ∈ 𝓝 y :=
          (hS.isOpen_compl.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ =>
            y.2.1)).mem_nhds hs
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
            (fun y : ℝ × ℝ × ℝ => b i₀ (y.2.1, ε * χ y.2.2)) y :=
          ((hb.1 i₀).comp hκ₂.contMDiff) y
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hmem] with y' hy'
        exact hFneg y'.1 i₀ y'.2.1 y'.2.2 (Or.inr hy')
    · have e : (fun y : ℝ × ℝ × ℝ => F y.1 i y.2) = fun y => b i (y.2.1, ε * χ y.2.2) :=
        funext fun y => hFneg y.1 i y.2.1 y.2.2 (Or.inl hi)
      rw [e]
      exact (hb.1 i).comp hκ₂.contMDiff
  have hFv : ∀ v i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (F v i) := fun v i => contMDiff_slice (hFsm i) v
  -- its cores
  have hFcore : ∀ v i s, F v i (s, 0) = c (σ v) i s := by
    intro v i s
    by_cases h : i = i₀ ∧ s ∈ S
    · obtain ⟨hi, hs⟩ := h
      rw [hi, hFpos v s 0 hs, hχ0, mul_zero, hZ0]
      exact φ.left_inv (hSO₁ (σ v) s hs)
    · have h' : i ≠ i₀ ∨ s ∉ S := by
        by_contra hcon
        push Not at hcon
        exact h hcon
      rw [hFneg v i s 0 h', hχ0, mul_zero, hbc, hfix (σ v) i s h']
  have hFper : ∀ v i s t, F v i (s + 1, t) = F v i (s, t) := by
    intro v i s t
    by_cases h : i = i₀ ∧ s ∈ S
    · obtain ⟨hi, hs⟩ := h
      rw [hi, hFpos v s t hs, hFpos v (s + 1) t ((hSper s).2 hs), hZper]
    · have h' : i ≠ i₀ ∨ s ∉ S := by
        by_contra hcon
        push Not at hcon
        exact h hcon
      have h'' : i ≠ i₀ ∨ s + 1 ∉ S := h'.imp id fun hs hs1 => hs ((hSper s).1 hs1)
      rw [hFneg v i s t h', hFneg v i (s + 1) t h'', hb.2.1]
  have hthinb : IsBandFamily I (thinBand ε b) := hb.thinBand hε hε1
  have hnear : ∀ s₁ : ℝ, {p : ℝ × ℝ | |p.2| < 1 / 3} ∈ 𝓝 ((s₁, (0 : ℝ)) : ℝ × ℝ) := fun s₁ =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
  -- the differential along the cores
  have hFinj : ∀ v i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F v i) (s, 0)) := by
    intro v i s
    by_cases h : i = i₀ ∧ s ∈ S
    · obtain ⟨hi, hs⟩ := h
      rw [hi]
      have hw := hσmem v
      set w := σ v with hwdef
      have hq : (w, s) ∈ O₁ := hSO₁ w s hs
      have hq0 : ((0 : ℝ), s) ∈ O₁ := hSO₁ 0 s hs
      have hsrc : F v i₀ (s, 0) ∈ (extChartAt I x₀).source := by
        rw [hFcore]
        exact hq
      rw [injective_mfderiv_iff_fderiv_extChartAt_comp (hFv v i₀) x₀ hsrc]
      have hev : (extChartAt I x₀ ∘ F v i₀) =ᶠ[𝓝 (s, 0)]
          fun p : ℝ × ℝ => Z (w, p.1, ε * p.2) := by
        have hmem1 : (fun p : ℝ × ℝ => ((w, p.1, ε * p.2) : ℝ × ℝ × ℝ)) ⁻¹' O₄ ∈
            𝓝 ((s, 0) : ℝ × ℝ) := by
          refine (hO₄o.preimage (by fun_prop)).mem_nhds ?_
          show (w, s, ε * 0) ∈ O₄
          rw [mul_zero]
          exact hεO w hw s hs 0 (by simpa using hε.le)
        filter_upwards [hmem1, hnear s] with p hp1 hp2
        have hχp : χ p.2 = p.2 := hχt p.2 (le_of_lt hp2)
        show φ (F v i₀ (p.1, p.2)) = Z (w, p.1, ε * p.2)
        by_cases hs' : p.1 ∈ S
        · rw [hFpos v p.1 p.2 hs', hχp]
          exact φ.right_inv (interior_subset (s := φ.target) hp1.2)
        · rw [hFneg v i₀ p.1 p.2 (Or.inr hs'), hχp, hZfix w p.1 (ε * p.2) hs' hp1.1]
      rw [hev.fderiv_eq]
      have hb0 : DifferentiableAt ℝ β (s, ε * 0) := by
        rw [mul_zero]
        refine (hβs.contDiffAt (hO₂o.mem_nhds ?_)).differentiableAt (by simp)
        show b i₀ (s, 0) ∈ φ.source
        rw [hbc]
        exact hq0
      have hlin : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1, ε * p.2) : ℝ × ℝ)) (s, 0) := by
        fun_prop
      have hβ' : DifferentiableAt ℝ (fun p : ℝ × ℝ => β (p.1, ε * p.2)) (s, 0) :=
        DifferentiableAt.comp (g := β) (f := fun p : ℝ × ℝ => ((p.1, ε * p.2) : ℝ × ℝ))
          (s, (0 : ℝ)) hb0 hlin
      have hγ : DifferentiableAt ℝ (fun r => g (0, r)) s := (hg₂d 0 s hq0).differentiableAt
      have hD : DifferentiableAt ℝ (fun r => g (w, r) - g (0, r)) s :=
        (hg₂d w s hq).differentiableAt.sub hγ
      have hg₂diff : ∀ w', (w', s) ∈ O₁ → DifferentiableAt ℝ (fun r => g₂ (w', r)) s :=
        fun w' hw' => DifferentiableAt.comp s
          (by exact (hg₂s.contDiffAt (hO₁o.mem_nhds hw')).differentiableAt (by simp))
          (by fun_prop)
      have hQ : DifferentiableAt ℝ
          (fun r => (ℓ (g₂ (0, r)))⁻¹ • (g₂ (w, r) - g₂ (0, r))) s :=
        ((ℓ.differentiableAt.comp s (hg₂diff 0 hq0)).inv (hℓ' 0 s hs).ne').smul
          ((hg₂diff w hq).sub (hg₂diff 0 hq0))
      have hβγ : β (s, ε * 0) = g (0, s) := by rw [mul_zero, hβ0]
      have hDQ : deriv (fun r => g (w, r) - g (0, r)) s =
          ℓ (deriv (fun r => g (0, r)) s) • ((ℓ (g₂ (0, s)))⁻¹ • (g₂ (w, s) - g₂ (0, s))) := by
        have hsub : HasDerivAt (fun r => g (w, r) - g (0, r)) (g₂ (w, s) - g₂ (0, s)) s :=
          (hg₂d w s hq).sub (hg₂d 0 s hq0)
        rw [hsub.deriv, (hg₂d 0 s hq0).deriv, smul_smul, mul_inv_cancel₀ (hℓ' 0 s hs).ne',
          one_smul]
      have hpos : 1 + ℓ ((ℓ (g₂ (0, s)))⁻¹ • (g₂ (w, s) - g₂ (0, s))) ≠ 0 := by
        have ha := hℓ' 0 s hs
        have hb' := hℓ' w s hs
        rw [map_smul, map_sub, smul_eq_mul]
        have e : 1 + (ℓ (g₂ (0, s)))⁻¹ * (ℓ (g₂ (w, s)) - ℓ (g₂ (0, s))) =
            ℓ (g₂ (w, s)) / ℓ (g₂ (0, s)) := by
          field_simp
          ring
        rw [e]
        positivity
      have hinj : Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => β (p.1, ε * p.2)) (s, 0)) := by
        have e : (fun p : ℝ × ℝ => β (p.1, ε * p.2)) = extChartAt I x₀ ∘ thinBand ε b i₀ := by
          funext p
          show φ (b i₀ (p.1, ε * p.2)) = φ (thinBand ε b i₀ (p.1, p.2))
          rw [thinBand_apply]
        have hsrc' : thinBand ε b i₀ (s, 0) ∈ (extChartAt I x₀).source := by
          rw [thinBand_apply, mul_zero, hbc]
          exact hq0
        rw [e]
        exact (injective_mfderiv_iff_fderiv_extChartAt_comp (hthinb.1 i₀) x₀ hsrc').1
          (hthinb.2.2.1 i₀ s 0 (by simp))
      exact injective_fderiv_transport (β := fun p : ℝ × ℝ => β (p.1, ε * p.2))
        (γ := fun r => g (0, r)) (D := fun r => g (w, r) - g (0, r))
        (Q := fun r => (ℓ (g₂ (0, r)))⁻¹ • (g₂ (w, r) - g₂ (0, r))) hβ' hγ hD hQ hβγ hDQ hpos
        hinj
    · have h' : i ≠ i₀ ∨ s ∉ S := by
        by_contra hcon
        push Not at hcon
        exact h hcon
      have hN : {p : ℝ × ℝ | i ≠ i₀ ∨ p.1 ∉ S} ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
        rcases h' with hi | hs
        · exact univ_mem' fun p => Or.inl hi
        · exact mem_of_superset ((hS.isOpen_compl.preimage continuous_fst).mem_nhds hs)
            fun p hp => Or.inr hp
      have hev : F v i =ᶠ[𝓝 (s, 0)] thinBand ε b i := by
        filter_upwards [hN, hnear s] with p hp1 hp2
        show F v i (p.1, p.2) = thinBand ε b i (p.1, p.2)
        rw [hFneg v i p.1 p.2 hp1, hχt p.2 (le_of_lt hp2), thinBand_apply]
      rw [hev.mfderiv_eq]
      exact hthinb.2.2.1 i s 0 (by simp)
  have hgerm : ∀ v ∈ Icc (0 : ℝ) 1, IsBandGerm I (F v) := fun v _ =>
    ⟨hFv v, hFper v, hFinj v, fun i j s s' h => by
      rw [hFcore, hFcore] at h
      exact (hcore (σ v)).2.2.2.1 i j s s' h, fun i s => by
      rw [hFcore]
      exact hcint (σ v) i s⟩
  -- thin bands of the family
  obtain ⟨ε₀, hε₀, hthin⟩ := exists_pos_forall_isBandFamily_thinBand hFsm hgerm
  set w := min ε₀ (1 / 3) with hw
  have hw0 : 0 < w := lt_min hε₀ (by norm_num)
  have hwε₀ : w ≤ ε₀ := min_le_left _ _
  have hw3 : w ≤ 1 / 3 := min_le_right _ _
  have hb' : IsBandFamily I (thinBand w (F 1)) := hthin 1 ⟨zero_le_one, le_rfl⟩ w hw0 hwε₀
  have hF0 : ∀ i s t, F 0 i (s, t) = b i (s, ε * χ t) := by
    intro i s t
    by_cases h : i = i₀ ∧ s ∈ S
    · obtain ⟨hi, hs⟩ := h
      have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
      have hmem := hκO 0 s t hs
      rw [hσ0] at hmem
      rw [hi, hFpos 0 s t hs, hσ0, hZzero]
      exact hψβ _ hmem.1.1.2
    · have h' : i ≠ i₀ ∨ s ∉ S := by
        by_contra hcon
        push Not at hcon
        exact h hcon
      exact hFneg 0 i s t h'
  have hεw : 0 < ε * w := mul_pos hε hw0
  have hεw1 : ε * w ≤ 1 := by nlinarith
  have hpt : ∀ i s t, |t| ≤ 1 → thinBand w (F 0) i (s, t) = thinBand (ε * w) b i (s, t) := by
    intro i s t ht
    have hwt : |w * t| ≤ 1 / 3 := by
      rw [abs_mul, abs_of_pos hw0]
      nlinarith [abs_nonneg t]
    rw [thinBand_apply, thinBand_apply, hF0, hχt (w * t) hwt, mul_assoc]
  have hset : bandSet (thinBand (ε * w) b) = bandSet (thinBand w (F 0)) := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, hpt i s t ht⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hpt i s t ht).symm⟩
  set L₁ : FramedLink I M :=
    ⟨bandSet (thinBand (ε * w) b), n, thinBand (ε * w) b, hb.thinBand hεw hεw1, rfl⟩ with hL₁
  set L' : FramedLink I M := ⟨bandSet (thinBand w (F 1)), n, thinBand w (F 1), hb', rfl⟩
    with hL'
  refine ⟨thinBand w (F 1), L', hb', rfl, fun i s => ?_, ?_, ?_⟩
  · rw [thinBand_apply, mul_zero, hFcore, show σ 1 = 1 from Real.smoothTransition.one]
  · have h1 : L.BandIsotopic L₁ := FramedLink.bandIsotopic_thinBand hb hεw hεw1 hL rfl
    have h2 : L₁.BandIsotopic L' := by
      refine ⟨n, fun v => thinBand w (F v), fun i => ?_, fun v hv => hthin v hv w hw0 hwε₀,
        hset, rfl⟩
      have hcomp : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => ((y.1, y.2.1, w * y.2.2) : ℝ × ℝ × ℝ)) := by
        fun_prop
      have e : (fun p : ℝ × ℝ × ℝ => thinBand w (F p.1) i p.2) =
          fun y : ℝ × ℝ × ℝ => F y.1 i (y.2.1, w * y.2.2) :=
        funext fun y => thinBand_apply w (F y.1) i y.2.1 y.2.2
      rw [e]
      exact (hFsm i).comp hcomp.contMDiff
    exact Relation.EqvGen.trans _ _ _ h1.isotopic h2.isotopic
  · have hcomp : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => ((y.1, y.2.1, w * y.2.2) : ℝ × ℝ × ℝ)) := by
      fun_prop
    refine (OrientedFramedLink.isotopic_thinBand hb hεw hεw1).trans
      ((OrientedFramedLink.isotopic_of_eqOn_strip _ (hthin 0 ⟨le_rfl, zero_le_one⟩ w hw0 hwε₀)
        hpt).trans (OrientedFramedLink.isotopic_of_family _ _ (F := fun v => thinBand w (F v))
          (fun i => ?_) (fun v hv => hthin v hv w hw0 hwε₀) rfl rfl))
    have e : (fun p : ℝ × ℝ × ℝ => thinBand w (F p.1) i p.2) =
        fun y : ℝ × ℝ × ℝ => F y.1 i (y.2.1, w * y.2.2) :=
      funext fun y => thinBand_apply w (F y.1) i y.2.1 y.2.2
    rw [e]
    exact (hFsm i).comp hcomp.contMDiff

/-! ### Framed links carried from cores to cores -/

/-- Every framed link with cores `c` is isotopic to a framed link with cores `c'`: for every
family of bands on the curves `c i` there is a family of bands on the curves `c' i` which sweeps
out an isotopic framed link and is isotopic to it as a numbered family of bands. -/
def CoresCarried (I : ModelWithCorners ℝ E H) {n : ℕ} (c c' : Fin n → ℝ → M) : Prop :=
  ∀ (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M) (hb : IsBandFamily I b),
    (L : Set M) = bandSet b → (∀ i s, b i (s, 0) = c i s) →
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M) (hb' : IsBandFamily I b'),
      (L' : Set M) = bandSet b' ∧ (∀ i s, b' i (s, 0) = c' i s) ∧ L.IsotopicB L' ∧
        OrientedFramedLink.Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, b', hb'⟩

omit [IsManifold I ∞ M] in
/-- Framed links are carried from cores to the same cores. -/
theorem CoresCarried.refl {n : ℕ} (c : Fin n → ℝ → M) : CoresCarried I c c :=
  fun b L hb hL hc => ⟨b, L, hb, hL, hc, Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩

omit [IsManifold I ∞ M] in
/-- Carrying framed links from cores to cores is transitive. -/
theorem CoresCarried.trans {n : ℕ} {c c' c'' : Fin n → ℝ → M} (h : CoresCarried I c c')
    (h' : CoresCarried I c' c'') : CoresCarried I c c'' := fun b L hb hL hc => by
  obtain ⟨b', L', hb', hL', hc', hiso, hnum⟩ := h b L hb hL hc
  obtain ⟨b'', L'', hb'', hL'', hc'', hiso', hnum'⟩ := h' b' L' hb' hL' hc'
  exact ⟨b'', L'', hb'', hL'', hc'', Relation.EqvGen.trans _ _ _ hiso hiso', hnum.trans hnum'⟩

/-- If every framed link with cores `c` is isotopic to one with cores `c'`, the span of the
classes of the framed links with cores `c` lies in that of the framed links with cores `c'`. -/
theorem CoresCarried.coreSpan_le {n : ℕ} {c c' : Fin n → ℝ → M} (h : CoresCarried I c c')
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) :
    coreSpan o R A c ≤ coreSpan o R A c' := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨b, L, hb, hL, hc, rfl⟩
  obtain ⟨b', L', hb', hL', hc', hiso, -⟩ := h b L hb hL hc
  rw [SetLike.mem_coe, SkeinModule.mk_eq_of_isotopic o R A hiso]
  exact Submodule.subset_span ⟨b', L', hb', hL', hc', rfl⟩

/-- **Moving one piece of the cores, with parameters.**  Let `Γ p` be a jointly smooth family of
curves and `p`, `p'` two parameters such that along the segment from `p` to `p'` the curves form
core systems which differ from `Γ p` only on the part of the curve `i₀` with parameters in a
closed set `S` of period `1`, this part lying in the domain of one chart in which it is a graph
over the linear coordinate `ℓ`.  Then every framed link with cores `Γ p` is isotopic to a framed
link with cores `Γ p'`. -/
theorem coresCarried_of_window [T2Space M] {n : ℕ} {Γ : P → Fin n → ℝ → M}
    (hΓ : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) I ∞ fun x : P × ℝ => Γ x.1 i x.2) {p p' : P}
    (hcore : ∀ t ∈ Icc (0 : ℝ) 1, IsCoreSystem I (Γ (p + t • (p' - p)))) (i₀ : Fin n)
    {S : Set ℝ} (hS : IsClosed S) (hSper : ∀ s, s + 1 ∈ S ↔ s ∈ S)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, i ≠ i₀ ∨ s ∉ S → Γ (p + t • (p' - p)) i s = Γ p i s)
    (x₀ : M) (ℓ : E →L[ℝ] ℝ)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ S, Γ (p + t • (p' - p)) i₀ s ∈ (extChartAt I x₀).source ∧
      0 < ℓ (deriv (fun r => extChartAt I x₀ (Γ (p + t • (p' - p)) i₀ r)) s)) :
    CoresCarried I (Γ p) (Γ p') := by
  intro b L hb hL hbc
  have hσ : ∀ v : ℝ, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  set c : ℝ → Fin n → ℝ → M := fun v => Γ (p + Real.smoothTransition v • (p' - p)) with hc
  have hc0 : c 0 = Γ p := by
    show Γ (p + Real.smoothTransition 0 • (p' - p)) = Γ p
    rw [Real.smoothTransition.zero, zero_smul, add_zero]
  have hc1 : c 1 = Γ p' := by
    show Γ (p + Real.smoothTransition 1 • (p' - p)) = Γ p'
    rw [Real.smoothTransition.one, one_smul, add_sub_cancel]
  have hcsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c q.1 i q.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        ((p + Real.smoothTransition q.1 • (p' - p), q.2) : P × ℝ) :=
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        contDiff_const)).prodMk contDiff_snd
    exact (hΓ i).comp h1.contMDiff
  obtain ⟨b', L', hb', hL', hc', hiso⟩ := exists_isotopic_of_window hcsm
    (fun v => hcore _ (hσ v)) i₀ hS hSper
    (fun v i s h => by rw [hc0]; exact hfix _ (hσ v) i s h) x₀
    (fun v s hs => (hU _ (hσ v) s hs).1) ℓ (fun v s hs => (hU _ (hσ v) s hs).2) hb
    (fun i s => by rw [hc0]; exact hbc i s) hL
  exact ⟨b', L', hb', hL', fun i s => by rw [hc' i s, hc1], hiso⟩

/-- **Graphs over a coordinate are stable.**  Let `Γ p` be a jointly smooth family of curves of
period `1`, `S` a closed set of parameters of period `1`, and suppose that the part of `Γ 0` with
parameters in `S` lies in the domain of the chart at `x₀` and is there a graph over the linear
coordinate `ℓ`: `ℓ` is positive on the velocity read in the chart.  Then the same holds for
`Γ p` as soon as `‖p‖ ≤ η`, for some `η > 0`. -/
theorem exists_pos_forall_graph {Γ : P → ℝ → M}
    (hΓ : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ fun x : P × ℝ => Γ x.1 x.2)
    (hper : ∀ p s, Γ p (s + 1) = Γ p s) (x₀ : M) (ℓ : E →L[ℝ] ℝ) {S : Set ℝ} (hS : IsClosed S)
    (hSper : ∀ s, s + 1 ∈ S ↔ s ∈ S)
    (h0 : ∀ s ∈ S, Γ 0 s ∈ (extChartAt I x₀).source ∧
      0 < ℓ (deriv (fun r => extChartAt I x₀ (Γ 0 r)) s)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : P, ‖p‖ ≤ η → ∀ s ∈ S, Γ p s ∈ (extChartAt I x₀).source ∧
      0 < ℓ (deriv (fun r => extChartAt I x₀ (Γ p r)) s) := by
  set φ := extChartAt I x₀ with hφ
  set g : P × ℝ → E := fun x => φ (Γ x.1 x.2) with hg
  set W : Set (P × ℝ) := (fun x : P × ℝ => Γ x.1 x.2) ⁻¹' φ.source with hW
  have hWo : IsOpen W := isOpen_preimage_extChartAt_source hΓ.continuous x₀
  have hgs : ContDiffOn ℝ ∞ g W := contDiffOn_extChartAt_comp hΓ x₀
  set g₂ : P × ℝ → E := fun x => fderiv ℝ g x (0, 1) with hg₂
  have hg₂c : ContinuousOn g₂ W :=
    ((hgs.fderiv_of_isOpen hWo (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hg₂d : ∀ p s, (p, s) ∈ W → HasDerivAt (fun r => g (p, r)) (g₂ (p, s)) s := by
    intro p s hq
    have hd : DifferentiableAt ℝ g (p, s) :=
      (hgs.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
    have hline : HasDerivAt (fun r : ℝ => ((p, r) : P × ℝ)) ((0 : P), (1 : ℝ)) s :=
      (hasDerivAt_const s p).prodMk (hasDerivAt_id s)
    exact hd.hasFDerivAt.comp_hasDerivAt s hline
  have hgper : ∀ p s, g (p, s + 1) = g (p, s) := fun p s => by
    show φ (Γ p (s + 1)) = φ (Γ p s)
    rw [hper]
  have hg₂per : ∀ p s, g₂ (p, s + 1) = g₂ (p, s) := by
    intro p s
    have e : (fun q : P × ℝ => g (q + (0, 1))) = g := by
      funext q
      have : q + ((0 : P), (1 : ℝ)) = (q.1, q.2 + 1) := by
        ext <;> simp
      rw [this]
      exact hgper q.1 q.2
    have h1 : fderiv ℝ (fun q : P × ℝ => g (q + (0, 1))) (p, s) =
        fderiv ℝ g ((p, s) + (0, 1)) := fderiv_comp_add_right _
    have h2 : ((p, s) : P × ℝ) + (0, 1) = (p, s + 1) := by simp
    show fderiv ℝ g (p, s + 1) (0, 1) = fderiv ℝ g (p, s) (0, 1)
    rw [← h2, ← h1, e]
  set Q : Set (P × ℝ) := W ∩ (fun x => ℓ (g₂ x)) ⁻¹' Ioi 0 with hQ
  have hQo : IsOpen Q := (ℓ.continuous.comp_continuousOn hg₂c).isOpen_inter_preimage hWo isOpen_Ioi
  have hQper : ∀ p s, (p, s + 1) ∈ Q ↔ (p, s) ∈ Q := fun p s => by
    simp only [hQ, hW, mem_inter_iff, mem_preimage, mem_Ioi, hper, hg₂per]
  set K₀ : Set (P × ℝ) := {0} ×ˢ (S ∩ Icc 0 1) with hK₀
  have hK₀c : IsCompact K₀ := isCompact_singleton.prod (isCompact_Icc.inter_left hS)
  have hsub : K₀ ⊆ Q := by
    rintro ⟨p, s⟩ ⟨hp, hs, -⟩
    have hp0 : p = 0 := hp
    subst hp0
    have hq : ((0 : P), s) ∈ W := (h0 s hs).1
    refine ⟨hq, ?_⟩
    show 0 < ℓ (g₂ (0, s))
    rw [← (hg₂d 0 s hq).deriv]
    exact (h0 s hs).2
  obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open hQo hsub
  refine ⟨δ / 2, by positivity, fun p hp s hs => ?_⟩
  have hperS : Function.Periodic (fun r : ℝ => (r ∈ S, (p, r) ∈ Q)) 1 := fun r => by
    simp only [hSper, hQper]
  obtain ⟨s₀, hs₀, hs₀eq⟩ := hperS.exists_mem_Ico₀ one_pos s
  simp only [Prod.mk.injEq, eq_iff_iff] at hs₀eq
  have hmem : (p, s) ∈ Q := by
    rw [hs₀eq.2]
    apply hδsub
    rw [Metric.mem_thickening_iff]
    refine ⟨(0, s₀), ⟨rfl, hs₀eq.1.1 hs, hs₀.1, hs₀.2.le⟩, ?_⟩
    have hd : dist ((p, s₀) : P × ℝ) (0, s₀) = ‖p‖ := by
      simp [Prod.dist_eq]
    rw [hd]
    linarith
  refine ⟨hmem.1, ?_⟩
  have h2 : 0 < ℓ (g₂ (p, s)) := hmem.2
  rwa [← (hg₂d p s hmem.1).deriv] at h2

/-! ### Families of cores -/

/-- **Framed links along a family of cores, locally in time.**  Let `C u` be a jointly smooth
family of core systems, for all real `u`.  Every time `u₀` has a neighbourhood such that for
`a`, `a'` in it every framed link with cores `C a` is isotopic to one with cores `C a'`.

Near `u₀` the curves are covered by finitely many pieces, each in a chart in which it is a graph
over a coordinate; with a partition of unity `ρ k` on the parameters subordinate to the pieces,
the curves `s ↦ C (u₀ + ∑ k, p k * ρ k i s) i s` form a family with one parameter `p k` for each
piece, and changing one parameter moves one piece. -/
theorem exists_pos_coresCarried_near [T2Space M] {n : ℕ} {C : ℝ → Fin n → ℝ → M}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (u₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a a' : ℝ, |a - u₀| < δ → |a' - u₀| < δ →
      CoresCarried I (C a) (C a') := by
  classical
  have hCu : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (C u₀ i) := (hcore u₀).1
  have hper₀ : ∀ i s, C u₀ i (s + 1) = C u₀ i s := (hcore u₀).2.1
  -- a chart and a coordinate at each point of the curves
  have hwin : ∀ (i : Fin n) (s₀ : ℝ), ∃ ℓ : E →L[ℝ] ℝ,
      0 < ℓ (deriv (fun r => extChartAt I (C u₀ i s₀) (C u₀ i r)) s₀) := by
    intro i s₀
    have hsrc : C u₀ i s₀ ∈ (extChartAt I (C u₀ i s₀)).source := mem_extChartAt_source _
    have hinj := (injective_mfderiv_iff_fderiv_extChartAt_comp (hCu i) (C u₀ i s₀) hsrc).1
      ((hcore u₀).2.2.1 i s₀)
    have hne : deriv (fun r => extChartAt I (C u₀ i s₀) (C u₀ i r)) s₀ ≠ 0 := by
      intro h0
      have h1 : fderiv ℝ (extChartAt I (C u₀ i s₀) ∘ C u₀ i) s₀ 1 = 0 := by
        rw [fderiv_apply_one_eq_deriv]
        exact h0
      exact one_ne_zero (hinj (h1.trans (map_zero _).symm))
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hne)
    refine ⟨ℓ, ?_⟩
    rw [hℓ]
    exact_mod_cast norm_pos_iff.2 hne
  choose ℓ hℓ using hwin
  set G : Fin n → ℝ → Set ℝ := fun i s₀ => {s | C u₀ i s ∈ (extChartAt I (C u₀ i s₀)).source ∧
      0 < ℓ i s₀ (deriv (fun r => extChartAt I (C u₀ i s₀) (C u₀ i r)) s)} with hG
  have hGo : ∀ i s₀, IsOpen (G i s₀) := by
    intro i s₀
    have hW : IsOpen (C u₀ i ⁻¹' (extChartAt I (C u₀ i s₀)).source) :=
      isOpen_preimage_extChartAt_source (hCu i).continuous _
    have hcd : ContDiffOn ℝ ∞ (extChartAt I (C u₀ i s₀) ∘ C u₀ i)
        (C u₀ i ⁻¹' (extChartAt I (C u₀ i s₀)).source) := contDiffOn_extChartAt_comp (hCu i) _
    have hcont : ContinuousOn
        (fun s => ℓ i s₀ (deriv (extChartAt I (C u₀ i s₀) ∘ C u₀ i) s))
        (C u₀ i ⁻¹' (extChartAt I (C u₀ i s₀)).source) :=
      (ℓ i s₀).continuous.comp_continuousOn (hcd.continuousOn_deriv_of_isOpen hW (by simp))
    exact hcont.isOpen_inter_preimage hW isOpen_Ioi
  have hGmem : ∀ i s₀, s₀ ∈ G i s₀ := fun i s₀ => ⟨mem_extChartAt_source _, hℓ i s₀⟩
  have hGper : ∀ i s₀ s, s + 1 ∈ G i s₀ ↔ s ∈ G i s₀ := by
    intro i s₀ s
    have hp : Function.Periodic (fun r => extChartAt I (C u₀ i s₀) (C u₀ i r)) 1 := fun r => by
      simp only [hper₀]
    have hd := NormalBand.periodic_deriv hp s
    simp only [hG, mem_ofPred_eq, hper₀, hd]
  obtain ⟨K, ρ, S, hρsm, hρper, hSc, hSper, hSG, hρ0, hsum, -⟩ :=
    exists_periodic_partition G hGo hGmem hGper
  -- the family with one time for each piece
  set τ : (K → ℝ) → Fin n → ℝ → ℝ := fun p i s => u₀ + ∑ k : K, p k * ρ k i s with hτ
  set Γ : (K → ℝ) → Fin n → ℝ → M := fun p i s => C (τ p i s) i s with hΓdef
  have hτsm : ∀ i, ContDiff ℝ ∞ fun x : (K → ℝ) × ℝ => τ x.1 i x.2 := by
    intro i
    refine contDiff_const.add (ContDiff.sum fun k _ => ?_)
    exact ((contDiff_apply ℝ ℝ k).comp contDiff_fst).mul ((hρsm k i).comp contDiff_snd)
  have hΓ : ∀ i, ContMDiff 𝓘(ℝ, (K → ℝ) × ℝ) I ∞ fun x : (K → ℝ) × ℝ => Γ x.1 i x.2 :=
    fun i => (hC i).comp ((hτsm i).prodMk contDiff_snd).contMDiff
  have hτper : ∀ p i s, τ p i (s + 1) = τ p i s := fun p i s => by
    simp only [hτ, hρper]
  have hΓper : ∀ p i s, Γ p i (s + 1) = Γ p i s := fun p i s => by
    show C (τ p i (s + 1)) i (s + 1) = C (τ p i s) i s
    rw [hτper, (hcore _).2.1]
  have hτconst : ∀ (a : ℝ) i s, τ (fun _ => a) i s = u₀ + a := fun a i s => by
    show u₀ + ∑ k : K, a * ρ k i s = u₀ + a
    rw [← Finset.mul_sum, Finset.sum_coe_sort K (fun k => ρ k i s), hsum, mul_one]
  have hΓconst : ∀ a : ℝ, Γ (fun _ => a - u₀) = C a := fun a => by
    funext i s
    show C (τ (fun _ => a - u₀) i s) i s = C a i s
    rw [hτconst, add_sub_cancel]
  have hΓ0 : Γ 0 = C u₀ := by
    have e : (0 : K → ℝ) = fun _ => u₀ - u₀ := by
      funext k
      simp
    rw [e, hΓconst]
  obtain ⟨η₁, hη₁, hcoreΓ⟩ := exists_pos_forall_isCoreSystem hΓ hΓper (by
    rw [hΓ0]
    exact hcore u₀)
  -- each piece stays a graph in its chart
  have htube : ∀ k : K, ∃ η : ℝ, 0 < η ∧ ∀ p : K → ℝ, ‖p‖ ≤ η → ∀ s ∈ S k,
      Γ p k.1.1 s ∈ (extChartAt I (C u₀ k.1.1 k.1.2)).source ∧
      0 < ℓ k.1.1 k.1.2 (deriv (fun r => extChartAt I (C u₀ k.1.1 k.1.2) (Γ p k.1.1 r)) s) := by
    intro k
    refine exists_pos_forall_graph (Γ := fun p s => Γ p k.1.1 s) (hΓ k.1.1)
      (fun p s => hΓper p k.1.1 s) _ _ (hSc k) (hSper k) fun s hs => ?_
    have hmem := hSG k hs
    rw [hΓ0]
    exact hmem
  choose ηk hηk htk using htube
  obtain ⟨η₂, hη₂, hη₂le⟩ := NormalBand.exists_pos_forall_le ηk hηk
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun a a' ha ha' => ?_⟩
  -- change the times of the pieces one by one
  set pT : Finset K → K → ℝ := fun T k => if k ∈ T then a' - u₀ else a - u₀ with hpT
  have hnorm : ∀ T, ‖pT T‖ ≤ min η₁ η₂ := by
    intro T
    rw [pi_norm_le_iff_of_nonneg (lt_min hη₁ hη₂).le]
    intro k
    show ‖if k ∈ T then a' - u₀ else a - u₀‖ ≤ min η₁ η₂
    split_ifs
    · exact ha'.le
    · exact ha.le
  have hchain : ∀ T : Finset K, CoresCarried I (C a) (Γ (pT T)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : pT ∅ = fun _ => a - u₀ := by
        funext k
        simp [hpT]
      rw [e, hΓconst]
      exact CoresCarried.refl _
    | insert k T hk ih =>
      refine ih.trans ?_
      have hdiff : ∀ j, j ≠ k → pT (insert k T) j = pT T j := fun j hj => by
        simp [hpT, Finset.mem_insert, hj]
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖pT T + t • (pT (insert k T) - pT T)‖ ≤ min η₁ η₂ := fun t ht => by
        have := (convex_closedBall (0 : K → ℝ) (min η₁ η₂)).add_smul_sub_mem
          (mem_closedBall_zero_iff.2 (hnorm T)) (mem_closedBall_zero_iff.2 (hnorm (insert k T)))
          ht
        exact mem_closedBall_zero_iff.1 this
      have hτfix : ∀ (t : ℝ) i s, ρ k i s = 0 →
          τ (pT T + t • (pT (insert k T) - pT T)) i s = τ (pT T) i s := by
        intro t i s h0
        show u₀ + ∑ j : K, (pT T + t • (pT (insert k T) - pT T)) j * ρ j i s =
          u₀ + ∑ j : K, pT T j * ρ j i s
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = k
        · rw [hj, h0, mul_zero, mul_zero]
        · simp [hdiff j hj]
      exact coresCarried_of_window hΓ
        (fun t ht => hcoreΓ _ ((hseg t ht).trans (min_le_left _ _))) k.1.1 (hSc k) (hSper k)
        (fun t _ i s h => by
          show C (τ (pT T + t • (pT (insert k T) - pT T)) i s) i s = C (τ (pT T) i s) i s
          rw [hτfix t i s (hρ0 k i s h)])
        (C u₀ k.1.1 k.1.2) (ℓ k.1.1 k.1.2)
        (fun t ht s hs => htk k _ ((hseg t ht).trans ((min_le_right _ _).trans (hη₂le k))) s hs)
  have e : pT Finset.univ = fun _ => a' - u₀ := by
    funext k
    simp [hpT]
  have hfin := hchain Finset.univ
  rw [e, hΓconst] at hfin
  exact hfin

/-- **Framed links along a family of cores.**  Let `C u` be a jointly smooth family of core
systems, for all real `u`.  Then for any two times `a`, `a'` every framed link with cores `C a`
is isotopic to a framed link with cores `C a'`. -/
theorem coresCarried_of_forall_isCoreSystem [T2Space M] {n : ℕ} {C : ℝ → Fin n → ℝ → M}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (a a' : ℝ) : CoresCarried I (C a) (C a') := by
  set T : Set ℝ := {x | CoresCarried I (C a) (C x) ∧ CoresCarried I (C x) (C a)} with hT
  have hclopen : IsClopen T := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro x hx
      obtain ⟨δ, hδ, hloc⟩ := exists_pos_coresCarried_near hC hcore x
      obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx δ hδ
      have hyx' : |y - x| < δ := by
        rw [← Real.dist_eq, dist_comm]
        exact hyx
      have hxx : |x - x| < δ := by simpa using hδ
      exact ⟨hy.1.trans (hloc y x hyx' hxx), (hloc x y hxx hyx').trans hy.2⟩
    · rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨δ, hδ, hloc⟩ := exists_pos_coresCarried_near hC hcore x
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have hyx : |y - x| < δ := by
        rw [← Real.dist_eq]
        exact hy
      have hxx : |x - x| < δ := by simpa using hδ
      exact ⟨hx.1.trans (hloc x y hxx hyx), (hloc y x hyx hxx).trans hx.2⟩
  have huniv : T = univ := hclopen.eq_univ ⟨a, CoresCarried.refl _, CoresCarried.refl _⟩
  have ha' : a' ∈ T := huniv ▸ mem_univ a'
  exact ha'.1

/-- **Framed links along a family of cores.**  Along a smooth family `C u`, `0 ≤ u ≤ 1`, of core
systems, every framed link with cores `C 0` is isotopic to a framed link with cores `C 1`, and
every framed link with cores `C 1` is isotopic to a framed link with cores `C 0`. -/
theorem coresCarried_of_isCoreFamily [T2Space M] {n : ℕ} {C : ℝ → Fin n → ℝ → M}
    (hC : IsCoreFamily I C) : CoresCarried I (C 0) (C 1) ∧ CoresCarried I (C 1) (C 0) := by
  -- run through the family by a smooth function with values in `[0, 1]`
  set C' : ℝ → Fin n → ℝ → M := fun u => C (Real.smoothTransition u) with hC'
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C' q.1 i q.2 := by
    intro i
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((Real.smoothTransition q.1, q.2) : ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hC.1 i).comp h.contMDiff
  have hcore : ∀ u, IsCoreSystem I (C' u) := fun u =>
    hC.2 _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have h0 : C' 0 = C 0 := by
    show C (Real.smoothTransition 0) = C 0
    rw [Real.smoothTransition.zero]
  have h1 : C' 1 = C 1 := by
    show C (Real.smoothTransition 1) = C 1
    rw [Real.smoothTransition.one]
  have h01 := coresCarried_of_forall_isCoreSystem hsm hcore 0 1
  have h10 := coresCarried_of_forall_isCoreSystem hsm hcore 1 0
  rw [h0, h1] at h01
  rw [h0, h1] at h10
  exact ⟨h01, h10⟩

/-- **The span of the framed links along a family of cores.**  Along a smooth family of core
systems the span of the classes of the framed links with cores `C u` is the same at `u = 0` and
`u = 1`. -/
theorem coreSpan_eq_of_isCoreFamily [T2Space M] (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) :
    coreSpan o R A (C 0) = coreSpan o R A (C 1) :=
  le_antisymm ((coresCarried_of_isCoreFamily hC).1.coreSpan_le o R A)
    ((coresCarried_of_isCoreFamily hC).2.coreSpan_le o R A)

end Skein.Fibred
