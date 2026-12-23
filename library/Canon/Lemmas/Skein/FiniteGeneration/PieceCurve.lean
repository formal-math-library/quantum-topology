/-
A closed curve glued from finitely many arcs.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.PieceGluing

/-!
# Closed curves glued from arcs

Finitely many smooth arcs `c p : ℝ → M`, of lengths `ℓ p`, each continued at its end by the next
arc `c (ν p)` for a permutation `ν` of the arcs, are the pieces of a smooth closed curve, which
runs through each arc of the cycle of a first arc at constant speed.  This is the cut-and-paste of
core curves: the curve obtained from a closed curve by cutting it at two points and closing one of
the two parts by a new arc is glued from two arcs.  The change of parameter from the closed curve
to its arcs depends only on the lengths and the permutation, so that arcs depending smoothly on a
time are glued to closed curves depending smoothly on the time.

## Main definitions

* `Skein.Fibred.pieceCurve c ℓ ν p₀`: the closed curve glued from the arcs `c p`, starting with
  the arc `c p₀`.

## Main results

* `Skein.Fibred.exists_eventually_pieceCurve_eq`: near every parameter the glued curve is one of
  the arcs, up to an affine change of parameter.
* `Skein.Fibred.exists_pieceCurve_eq`: every arc of the cycle is run through by an affine change
  of parameter.
* `Skein.Fibred.isCoreSystem_pieceCurve`: the glued curve is a core system of one curve.
* `Skein.Fibred.contMDiff_pieceCurve`: arcs depending smoothly on a time are glued to curves
  depending smoothly on the time.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

section Combinatorial

variable {V : Type*} {P : Type*}

/-- The closed curve glued from the arcs `c p`, of lengths `ℓ p`, the arc `c p` being followed by
the arc `c (ν p)`: it starts with the arc `c p₀`, runs through the arcs of the cycle of `p₀` at
constant speed and has period `1`. -/
def pieceCurve (c : P → ℝ → V) (ℓ : P → ℝ) (ν : Equiv.Perm P) (p₀ : P) (s : ℝ) : V :=
  PieceGluing.bandMap (fun p q => c p q.1) ℓ ν p₀ (s, 0)

/-- The glued curve has period `1`. -/
theorem pieceCurve_add_one (c : P → ℝ → V) (ℓ : P → ℝ) (ν : Equiv.Perm P) (p₀ : P) (s : ℝ) :
    pieceCurve c ℓ ν p₀ (s + 1) = pieceCurve c ℓ ν p₀ s :=
  PieceGluing.bandMap_add_one ν p₀ s 0

/-- The curve glued from arcs depending on a time, at a given time, is the curve glued from the
arcs at this time. -/
theorem pieceCurve_apply {U : Type*} (c : P → ℝ → U → V) (ℓ : P → ℝ) (ν : Equiv.Perm P) (p₀ : P)
    (s : ℝ) (u : U) :
    pieceCurve c ℓ ν p₀ s u = pieceCurve (fun p x => c p x u) ℓ ν p₀ s :=
  rfl

variable [Fintype P]

/-- A positive lower bound of the lengths of finitely many arcs. -/
theorem exists_pos_le_length {ℓ : P → ℝ} (hℓ : ∀ p, 0 < ℓ p) (p₀ : P) :
    ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ ℓ p := by
  have hne : (Finset.univ : Finset P).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
  refine ⟨Finset.univ.inf' hne ℓ, ?_, fun p => Finset.inf'_le ℓ (Finset.mem_univ p)⟩
  rw [Finset.lt_inf'_iff]
  exact fun p _ => hℓ p

/-- Near every parameter the glued curve is one of the arcs, up to an affine change of
parameter. -/
theorem exists_eventually_pieceCurve_eq (c : P → ℝ → V) {ℓ : P → ℝ} (ν : Equiv.Perm P) (p₀ : P)
    {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x, |x| < ρ → c (ν p) x = c p (ℓ p + x)) (s : ℝ) :
    ∃ (p : P) (a w : ℝ), 0 < w ∧ a + w * s ∈ Icc 0 (ℓ p) ∧
      ∀ᶠ s' in 𝓝 s, pieceCurve c ℓ ν p₀ s' = c p (a + w * s') := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_length hℓ p₀
  have hK : 0 < minimalPeriod ν p₀ := PieceGluing.minimalPeriod_pos ν p₀
  set Λ : ℝ := PieceGluing.offset ℓ ν p₀ (minimalPeriod ν p₀) with hΛ_def
  have hΛ : 0 < Λ := by
    have := PieceGluing.offset_strictMono ν hℓ p₀ hK
    rwa [PieceGluing.offset_zero] at this
  set z : ℤ := ⌊s⌋ - 1 with hz_def
  have hz : (z : ℝ) < s := by
    rw [hz_def]
    push_cast
    linarith [Int.floor_le s]
  have hx₀ : 0 ≤ Λ * (s - z) := mul_nonneg hΛ.le (sub_nonneg.2 hz.le)
  obtain ⟨h1, h2⟩ := PieceGluing.index_spec ν hm0 hm p₀ hx₀
  set k : ℕ := PieceGluing.index ℓ ν p₀ (Λ * (s - z)) with hk_def
  have hev := PieceGluing.eventually_bandMap_eq (R := fun p (q : ℝ × ℝ) => c p q.1) ν hρ hm0 hm
    (fun p x _ hx _ => hjoin p x hx) p₀ hK hz h1 h2.le
  refine ⟨ν^[k] p₀, -Λ * z - PieceGluing.offset ℓ ν p₀ k, Λ, hΛ, ⟨by linarith, ?_⟩, ?_⟩
  · rw [PieceGluing.offset_succ] at h2
    linarith
  · filter_upwards [hev] with s' hs'
    have h3 := hs' 0 (by simp)
    rw [pieceCurve, h3]
    congr 1
    ring

/-- Every arc of the cycle of the first arc is run through by the glued curve by an affine
change of parameter. -/
theorem exists_pieceCurve_eq (c : P → ℝ → V) {ℓ : P → ℝ} (ν : Equiv.Perm P) (p₀ : P) {ρ : ℝ}
    (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p) (hjoin : ∀ p x, |x| < ρ → c (ν p) x = c p (ℓ p + x))
    {p : P} (hp : ∃ k : ℕ, ν^[k] p₀ = p) :
    ∃ a w : ℝ, 0 < w ∧ ∀ y ∈ Icc 0 (ℓ p), pieceCurve c ℓ ν p₀ (a + w * y) = c p y := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_length hℓ p₀
  have hK : 0 < minimalPeriod ν p₀ := PieceGluing.minimalPeriod_pos ν p₀
  set Λ : ℝ := PieceGluing.offset ℓ ν p₀ (minimalPeriod ν p₀) with hΛ_def
  have hΛ : 0 < Λ := by
    have := PieceGluing.offset_strictMono ν hℓ p₀ hK
    rwa [PieceGluing.offset_zero] at this
  obtain ⟨k₀, hk₀⟩ := hp
  set k : ℕ := k₀ % minimalPeriod ν p₀ with hk_def
  have hk : ν^[k] p₀ = p := by
    rw [hk_def, Function.iterate_mod_minimalPeriod_eq, hk₀]
  have hklt : k < minimalPeriod ν p₀ := Nat.mod_lt _ hK
  refine ⟨PieceGluing.offset ℓ ν p₀ k / Λ, 1 / Λ, by positivity, fun y hy => ?_⟩
  have h1 := PieceGluing.bandMap_of_piece_closed (R := fun p (q : ℝ × ℝ) => c p q.1) ν hρ hm0 hm
    (fun p x _ hx _ => hjoin p x hx) p₀ hklt hy.1 (by rw [hk]; exact hy.2) (t := 0) (by simp)
  rw [hk] at h1
  have h2 : PieceGluing.offset ℓ ν p₀ k / Λ + 1 / Λ * y =
      (PieceGluing.offset ℓ ν p₀ k + y) / Λ := by
    field_simp
  rw [h2]
  exact h1

/-- Every point of the glued curve is a point of one of the arcs, at a parameter of its
half-open interval. -/
theorem exists_pieceCurve_eq_apply (c : P → ℝ → V) {ℓ : P → ℝ} (ν : Equiv.Perm P) (p₀ : P)
    (hℓ : ∀ p, 0 < ℓ p) (s : ℝ) :
    ∃ (p : P) (y : ℝ), 0 ≤ y ∧ y < ℓ p ∧ pieceCurve c ℓ ν p₀ s = c p y := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_length hℓ p₀
  obtain ⟨k, -, y, hy0, hy, -, hval⟩ :=
    PieceGluing.bandMap_eq_piece (R := fun p (q : ℝ × ℝ) => c p q.1) ν hm0 hm p₀
      (PieceGluing.minimalPeriod_pos ν p₀) s 0
  exact ⟨ν^[k] p₀, y, hy0, hy, hval⟩

/-- The points of the glued curve are the points of the arcs, when every arc lies in the cycle of
the first one. -/
theorem mem_range_pieceCurve_iff (c : P → ℝ → V) {ℓ : P → ℝ} (ν : Equiv.Perm P) (p₀ : P)
    (hν : ∀ p, ∃ k : ℕ, ν^[k] p₀ = p) {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x, |x| < ρ → c (ν p) x = c p (ℓ p + x)) {x : V} :
    x ∈ range (pieceCurve c ℓ ν p₀) ↔ ∃ p, ∃ y ∈ Icc 0 (ℓ p), c p y = x := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨p, y, hy0, hy, hval⟩ := exists_pieceCurve_eq_apply c ν p₀ hℓ s
    exact ⟨p, y, ⟨hy0, hy.le⟩, hval.symm⟩
  · rintro ⟨p, y, hy, rfl⟩
    obtain ⟨a, w, -, hval⟩ := exists_pieceCurve_eq c ν p₀ hρ hℓ hjoin (hν p)
    exact ⟨a + w * y, hval y hy⟩

/-- Two parameters at which the glued curve has the same value, up to a map `f` which separates
the points of the half-open arcs, differ by an integer. -/
theorem exists_eq_add_intCast_of_pieceCurve {W : Type*} (f : V → W) (c : P → ℝ → V) {ℓ : P → ℝ}
    (ν : Equiv.Perm P) (p₀ : P) (hℓ : ∀ p, 0 < ℓ p)
    (hinj : ∀ p q x y, 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → f (c p x) = f (c q y) →
      p = q ∧ x = y) {s s' : ℝ}
    (h : f (pieceCurve c ℓ ν p₀ s) = f (pieceCurve c ℓ ν p₀ s')) : ∃ k : ℤ, s' = s + k := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_length hℓ p₀
  have hK : 0 < minimalPeriod ν p₀ := PieceGluing.minimalPeriod_pos ν p₀
  set Λ : ℝ := PieceGluing.offset ℓ ν p₀ (minimalPeriod ν p₀) with hΛ_def
  have hΛ : 0 < Λ := by
    have := PieceGluing.offset_strictMono ν hℓ p₀ hK
    rwa [PieceGluing.offset_zero] at this
  obtain ⟨k, hk, y, hy0, hy, hky, hval⟩ :=
    PieceGluing.bandMap_eq_piece (R := fun p (q : ℝ × ℝ) => c p q.1) ν hm0 hm p₀ hK s 0
  obtain ⟨k', hk', y', hy0', hy', hky', hval'⟩ :=
    PieceGluing.bandMap_eq_piece (R := fun p (q : ℝ × ℝ) => c p q.1) ν hm0 hm p₀ hK s' 0
  have heq : f (c (ν^[k] p₀) y) = f (c (ν^[k'] p₀) y') := by
    rw [pieceCurve, pieceCurve, hval, hval'] at h
    exact h
  obtain ⟨hpp, hyy⟩ := hinj _ _ y y' hy0 hy hy0' hy' heq
  have hkk : k = k' :=
    Function.iterate_injOn_Iio_minimalPeriod (f := ν) (x := p₀) hk hk' hpp
  subst hkk
  subst hyy
  refine ⟨⌊s'⌋ - ⌊s⌋, ?_⟩
  have h3 : Λ * (s - ⌊s⌋) = Λ * (s' - ⌊s'⌋) := hky.trans hky'.symm
  have h4 := mul_left_cancel₀ hΛ.ne' h3
  push_cast
  linarith

end Combinatorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [Fintype P]

/-- **A closed curve glued from arcs is a core curve.**  Let `c p : ℝ → M` be finitely many
smooth curves and `ν` a permutation of their indices such that the curve `c (ν p)` continues the
curve `c p` beyond the parameter `ℓ p`: `c (ν p) x = c p (ℓ p + x)` for `|x| < ρ`.  Let the arcs
`c p` on `[0, ℓ p]` be immersed, in the interior of `M`, and let the half-open arcs on
`[0, ℓ p)` be injective and pairwise disjoint.  Then the glued curve is a core system. -/
theorem isCoreSystem_pieceCurve (c : P → ℝ → M) {ℓ : P → ℝ} (ν : Equiv.Perm P) (p₀ : P) {ρ : ℝ}
    (hρ : 0 < ρ) (hc : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c p)) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x, |x| < ρ → c (ν p) x = c p (ℓ p + x))
    (himm : ∀ p x, 0 ≤ x → x ≤ ℓ p → Injective (mfderiv 𝓘(ℝ, ℝ) I (c p) x))
    (hinj : ∀ p q x y, 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → c p x = c q y → p = q ∧ x = y)
    (hint : ∀ p x, 0 ≤ x → x ≤ ℓ p → I.IsInteriorPoint (c p x)) :
    IsCoreSystem I (fun _ : Fin 1 => pieceCurve c ℓ ν p₀) := by
  have hloc := exists_eventually_pieceCurve_eq c ν p₀ hρ hℓ hjoin
  refine ⟨fun _ => ?_, fun _ s => pieceCurve_add_one c ℓ ν p₀ s, fun _ s => ?_,
    fun _ _ s s' hss' => ⟨Subsingleton.elim _ _, ?_⟩, fun _ s => ?_⟩
  · -- smooth
    intro s
    obtain ⟨p, a, w, -, -, hev⟩ := hloc s
    have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s' : ℝ => c p (a + w * s') :=
      (hc p).comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)
    exact (h1 s).congr_of_eventuallyEq hev
  · -- immersed
    obtain ⟨p, a, w, hw, hmem, hev⟩ := hloc s
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (c p) (a + w * s) :=
      (hc p).mdifferentiableAt (by simp)
    have haff : HasDerivAt (fun s' : ℝ => a + w * s') w s := by
      simpa using ((hasDerivAt_id s).const_mul w).const_add a
    have h1 : mfderiv 𝓘(ℝ, ℝ) I (pieceCurve c ℓ ν p₀) s =
        mfderiv 𝓘(ℝ, ℝ) I (fun s' : ℝ => c p (a + w * s')) s :=
      Filter.EventuallyEq.mfderiv_eq hev
    have h2 : mfderiv 𝓘(ℝ, ℝ) I (fun s' : ℝ => c p (a + w * s')) s =
        (mfderiv 𝓘(ℝ, ℝ) I (c p) (a + w * s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s' : ℝ => a + w * s') s) :=
      mfderiv_comp s hcd haff.differentiableAt.mdifferentiableAt
    rw [h1, h2]
    refine (himm p _ hmem.1 hmem.2).comp ?_
    rw [mfderiv_eq_fderiv, haff.hasFDerivAt.fderiv]
    have hinjw : Function.Injective (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) := by
      intro x y hxy
      have h3 : x * w = y * w := by simpa using hxy
      exact mul_right_cancel₀ hw.ne' h3
    exact hinjw
  · -- injective on a period
    exact exists_eq_add_intCast_of_pieceCurve id c ν p₀ hℓ hinj hss'
  · -- interior
    obtain ⟨p, a, w, -, hmem, hev⟩ := hloc s
    show I.IsInteriorPoint (pieceCurve c ℓ ν p₀ s)
    rw [hev.self_of_nhds]
    exact hint p _ hmem.1 hmem.2

/-- **Gluing arcs which depend on a time.**  Let the arcs `x ↦ c p x u` depend smoothly on the
time `u` and the parameter `x`, the arc `c (ν p)` continuing the arc `c p` beyond the parameter
`ℓ p` at all times.  Then the glued curves depend smoothly on the time and the parameter. -/
theorem contMDiff_pieceCurve (c : P → ℝ → ℝ → M) {ℓ : P → ℝ} (ν : Equiv.Perm P) (p₀ : P)
    {ρ : ℝ} (hρ : 0 < ρ) (hc : ∀ p, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c p q.2 q.1)
    (hℓ : ∀ p, 0 < ℓ p) (hjoin : ∀ p x, |x| < ρ → c (ν p) x = c p (ℓ p + x)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      fun q : ℝ × ℝ => pieceCurve (fun p x => c p x q.1) ℓ ν p₀ q.2 := by
  rintro ⟨u₀, s₀⟩
  obtain ⟨p, a, w, -, -, hev⟩ := exists_eventually_pieceCurve_eq c ν p₀ hρ hℓ hjoin s₀
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c p (a + w * q.2) q.1 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, a + w * q.2) : ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
    exact (hc p).comp h2.contMDiff
  refine (h1 (u₀, s₀)).congr_of_eventuallyEq ?_
  have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (u₀, s₀)) (𝓝 s₀) :=
    continuous_snd.continuousAt
  filter_upwards [hsnd.eventually hev] with q hq
  rw [← pieceCurve_apply c ℓ ν p₀ q.2 q.1, hq]

end Skein.Fibred
