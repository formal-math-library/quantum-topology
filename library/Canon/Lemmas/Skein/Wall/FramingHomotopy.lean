/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ChartMix
import Canon.Lemmas.Skein.Wall.GermJoin
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Skein.Fibred.PeriodicPartition

/-!
# Framings which are not opposite are in the same class

Two germs of tangles (`Skein.KRel.IsTangleGerm`) with the same cores are *framings in the same
class* (`Skein.KRel.FramingHomotopic`) when they are joined by a family of germs of tangles with
constant cores.  This file proves that this is the case as soon as the two framings are nowhere
opposite: along every core, the transversal derivative of the second germ is not a combination
of the velocity of the core and of the transversal derivative of the first germ with a
nonpositive coefficient of the latter (`Skein.KRel.framingHomotopic_of_not_opposite`).  The
tangent planes of the two germs along the cores need not be the same.

The first germ is mixed with the second in charts of the thickened surface, near the cores and
over one window of the parameters at a time (`Manifold.mixMap`); every convex combination of
the differentials of the two germs along the cores is injective, so all the intermediate maps
are germs of tangles.  After finitely many windows the germ agrees with the second one near
the cores, and germs which agree near the cores are framings in the same class
(`Skein.KRel.IsTangleGerm.framingHomotopic_of_eqOn`).

## Main definitions

* `Skein.KRel.IsFramingStage I X c c' a a' γ`: the maps `γ k` are a germ of a tangle in the
  framing class of `(c, a)` whose differentials along the cores are convex combinations of
  those of `(c, a)` and `(c', a')`.
* `Skein.KRel.AgreeNear γ γ' T`: the maps `γ k` and `γ' k` agree near the core points of the
  parameters in `T`.

## Main results

* `Skein.KRel.IsTangleGerm.of_sameCores`: a germ of a tangle from its cores and its
  differentials along them.
* `Skein.KRel.injective_combo_of_not_opposite`: the linear algebra of two framings which are not
  opposite.
* `Skein.KRel.IsFramingStage.exists_step`: one window.
* `Skein.KRel.framingHomotopic_of_not_opposite`: framings which are not opposite are in the same
  class.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-! ### The strips of the components -/

/-- The parameters of a component have unique differentials. -/
theorem uniqueDiffOn_coreDom (k : Fin n ⊕ Fin m) : UniqueDiffOn ℝ (coreDom k) := by
  rcases k with i | j
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc zero_lt_one

/-- The strip over the parameters of a component has unique differentials. -/
theorem uniqueDiffOn_coreDom_prod (k : Fin n ⊕ Fin m) :
    UniqueDiffOn ℝ (coreDom k ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_coreDom k).prod uniqueDiffOn_univ

/-- **A germ of a tangle from its cores and its differentials along them.**  Maps `γ k` of the
strips which are smooth, periodic for the closed components, have the cores of a germ of a
tangle and injective differentials along them, and whose transversals of the arcs meet the
boundary exactly at the two ends, where they are vertical and upward, form a germ of a
tangle. -/
theorem IsTangleGerm.of_sameCores {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) {γ : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ}
    (hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) (coreDom k ×ˢ univ))
    (hper : ∀ i s t, γ (Sum.inl i) (s + 1, t) = γ (Sum.inl i) (s, t))
    (hcore : ∀ k, ∀ s ∈ coreDom k, γ k (s, 0) = core c a k s)
    (hinj : ∀ k, ∀ s ∈ coreDom k, Function.Injective
      (modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (γ k) (coreDom k ×ˢ univ) (s, 0)))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (γ (Sum.inr j) (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1))
    (hvert : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s,
      (γ (Sum.inr j) (t, s)).1 = (γ (Sum.inr j) (t, 0)).1)
    (hup : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), 0 < deriv (fun s => (γ (Sum.inr j) (t, s)).2) 0) :
    IsTangleGerm I X (fun i => γ (Sum.inl i)) fun j => γ (Sum.inr j) := by
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hci : ∀ i s, γ (Sum.inl i) (s, 0) = c i (s, 0) := fun i s =>
    hcore (Sum.inl i) s (mem_univ s)
  have hcj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ (Sum.inr j) (t, 0) = a j (t, 0) := fun j t ht =>
    hcore (Sum.inr j) t ht
  refine ⟨⟨fun i => ?_, hper, fun i s => ?_, fun i j s s' e => ?_, fun i s => ?_⟩,
    fun j => hsm (Sum.inr j), fun j t ht => hinj (Sum.inr j) t ht,
    fun j j' t ht t' ht' e => ?_, fun i s j t ht => ?_, hbd, fun j t ht s => ?_, hup,
    fun j j' t ht t' ht' hcomp hh => ?_⟩
  · have h := hsm (Sum.inl i)
    rw [coreDom_inl, univ_prod_univ, contMDiffOn_univ] at h
    exact h
  · have h := hinj (Sum.inl i) s (mem_univ s)
    rw [modelDerivWithin, coreDom_inl, univ_prod_univ, mfderivWithin_univ] at h
    exact h
  · beta_reduce at e
    rw [hci, hci] at e
    exact hg.closed.2.2.2.1 i j s s' e
  · beta_reduce
    rw [hci]
    exact hg.closed.2.2.2.2 i s
  · beta_reduce at e
    rw [hcj j t ht, hcj j' t' ht'] at e
    exact hg.arc_injective j j' t ht t' ht' e
  · rw [hci, hcj j t ht]
    exact hg.closed_ne_arc i s j t ht
  · refine ⟨hvert j t ht s, ?_⟩
    rw [hcj j t (hend t ht)]
    exact (hg.end_vertical j t ht 0).2
  · beta_reduce at hcomp hh
    rw [hcj j t (hend t ht), hcj j' t' (hend t' ht')] at hcomp hh
    exact hg.end_height j j' t ht t' ht' hcomp hh

/-! ### The differential along the core -/

variable [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- The differential of a map of the strip of a component, at a point of the core and along the
core, is the velocity of the core. -/
theorem modelDerivWithin_core (k : Fin n ⊕ Fin m) {f : ℝ × ℝ → S × ℝ} {s : ℝ}
    (hs : s ∈ coreDom k)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (coreDom k ×ˢ univ) (s, 0)) :
    modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) f (coreDom k ×ˢ univ) (s, 0) (1, 0) =
      modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (fun s' : ℝ => f (s', 0)) (coreDom k) s 1 := by
  have hι : HasFDerivWithinAt (fun s' : ℝ => (s', (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ)
      (coreDom (n := n) (m := m) k) s := (hasFDerivAt_prodMk_left s (0 : ℝ)).hasFDerivWithinAt
  have hU : UniqueDiffWithinAt ℝ (coreDom (n := n) (m := m) k) s := uniqueDiffOn_coreDom k s hs
  have hcomp := mfderivWithin_comp s (g := f) (f := fun s' : ℝ => (s', (0 : ℝ)))
    (u := coreDom k ×ˢ univ) hf hι.differentiableWithinAt.mdifferentiableWithinAt
    (fun s' hs' => ⟨hs', mem_univ _⟩) hU.uniqueMDiffWithinAt
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s' : ℝ => (s', (0 : ℝ)))
      (coreDom (n := n) (m := m) k) s = ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hι.fderivWithin hU
  rw [h1] at hcomp
  have h2 := DFunLike.congr_fun hcomp (1 : ℝ)
  exact h2.symm

omit [IsManifold I ∞ S] in
/-- Two maps of the strip of a component with the same core have the same differential along
the core. -/
theorem modelDerivWithin_core_congr (k : Fin n ⊕ Fin m) {f f' : ℝ × ℝ → S × ℝ} {s : ℝ}
    (hs : s ∈ coreDom k)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (coreDom k ×ˢ univ) (s, 0))
    (hf' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f' (coreDom k ×ˢ univ) (s, 0))
    (h : ∀ s' ∈ coreDom (n := n) (m := m) k, f (s', 0) = f' (s', 0)) :
    modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) f (coreDom k ×ˢ univ) (s, 0) (1, 0) =
      modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) f' (coreDom k ×ˢ univ) (s, 0) (1, 0) := by
  rw [modelDerivWithin_core k hs hf, modelDerivWithin_core k hs hf']
  have h1 : modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (fun s' : ℝ => f (s', 0)) (coreDom k) s =
      modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (fun s' : ℝ => f' (s', 0)) (coreDom k) s :=
    mfderivWithin_congr (fun s' hs' => h s' hs') (h s hs)
  rw [h1]

/-! ### Framings which are not opposite -/

/-- Linear algebra of two framings of one curve which are not opposite: let `A`, `B` be linear
maps of the plane with the same value on the first basis vector, `A` injective, such that the
value of `B` on the second basis vector is not a combination of the values of `A` on the two
basis vectors with a nonpositive coefficient of the second.  Then all the convex combinations
of `A` and `B` are injective. -/
theorem injective_combo_of_not_opposite {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : ℝ × ℝ →L[ℝ] V} (hA : Function.Injective A) (hT : B (1, 0) = A (1, 0))
    (hno : ∀ α β : ℝ, B (0, 1) = α • A (1, 0) + β • A (0, 1) → 0 < β) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : Function.Injective ((1 - l) • A + l • B) := by
  have hz : ∀ x y : ℝ, ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    intro x y
    ext <;> simp
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ h
  have h1 : x • A (1, 0) + y • ((1 - l) • A (0, 1) + l • B (0, 1)) = 0 := by
    rw [← h, hz x y]
    simp only [add_apply, smul_apply, map_add, map_smul, hT]
    module
  by_cases hy : y = 0
  · subst hy
    rw [zero_smul, add_zero, ← map_smul] at h1
    have h2 := hA (h1.trans (map_zero A).symm)
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_eq_zero, and_true] at h2
    rw [h2]
    rfl
  · exfalso
    by_cases hl0 : l = 0
    · subst hl0
      rw [sub_zero, one_smul, zero_smul, add_zero, ← map_smul, ← map_smul, ← map_add, ← hz] at h1
      have h2 := hA (h1.trans (map_zero A).symm)
      exact hy (Prod.mk_eq_zero.1 h2).2
    · have hlpos : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl0)
      have hne : l * y ≠ 0 := mul_ne_zero hl0 hy
      have h2 : (l * y) • B (0, 1) = (-x) • A (1, 0) + (-(y * (1 - l))) • A (0, 1) := by
        linear_combination (norm := module) h1
      have h3 : B (0, 1) = (-x / (l * y)) • A (1, 0) + (-(1 - l) / l) • A (0, 1) := by
        apply smul_right_injective V hne
        beta_reduce
        rw [h2, smul_add, smul_smul, smul_smul]
        have e1 : l * y * (-x / (l * y)) = -x := by field_simp
        have e2 : l * y * (-(1 - l) / l) = -(y * (1 - l)) := by field_simp
        rw [e1, e2]
      have h4 := hno _ _ h3
      have h5 : -(1 - l) / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hl.2]) hl.1
      exact absurd h4 (not_lt.2 h5)

/-! ### A bump of the transversal variable and the width of a window -/

/-- A smooth bump of the transversal variable: `1` for `|t| ≤ η / 2` and `0` for `|t| ≥ η`. -/
def transBump (η t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * (t / η) ^ 2)

/-- The bump is smooth. -/
theorem contDiff_transBump (η : ℝ) : ContDiff ℝ ∞ (transBump η) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.div_const η).pow 2)))

/-- The bump takes its values in `[0, 1]`. -/
theorem transBump_mem_Icc (η t : ℝ) : transBump η t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The bump is `1` for `|t| ≤ η / 2`. -/
theorem transBump_of_abs_le {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : |t| ≤ η / 2) :
    transBump η t = 1 := by
  have h1 : t ^ 2 ≤ (η / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 ht).1]) (abs_le.1 ht).2
  have h2 : (t / η) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The bump vanishes for `|t| ≥ η`. -/
theorem transBump_of_le_abs {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : η ≤ |t|) :
    transBump η t = 0 := by
  have h1 : η ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ hη.le ht 2
  have h2 : 1 ≤ (t / η) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A set of real numbers which is invariant under `s ↦ s + 1` is invariant under the
translations by the integers. -/
theorem add_intCast_mem_iff {Sμ : Set ℝ} (h : ∀ s, s + 1 ∈ Sμ ↔ s ∈ Sμ) (z : ℤ) (s : ℝ) :
    s + z ∈ Sμ ↔ s ∈ Sμ := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show s + (((k : ℤ) + 1 : ℤ) : ℝ) = s + ((k : ℤ) : ℝ) + 1 by push_cast; ring, h, ih]
  | pred k ih =>
    rw [← ih, ← h (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))]
    rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring]

/-- **The width of a window.**  Let `f` be a continuous map of the strip of the component `k₀`
(periodic for a closed component) and `Sμ` a closed set of parameters (invariant under
`s ↦ s + 1` for a closed component) whose core points are sent by `f` into an open set `U`.
Then `f` sends into `U` the transversals of the parameters of `Sμ` up to some positive
distance from the core. -/
theorem exists_pos_forall_mem_of_core_mem (k₀ : Fin n ⊕ Fin m) {Sμ : Set ℝ} (hS : IsClosed Sμ)
    (hSper : k₀.isLeft → ∀ s, s + 1 ∈ Sμ ↔ s ∈ Sμ) {f : ℝ × ℝ → S × ℝ}
    (hf : ContinuousOn f (coreDom k₀ ×ˢ univ))
    (hfper : k₀.isLeft → ∀ s t, f (s + 1, t) = f (s, t)) {U : Set (S × ℝ)} (hU : IsOpen U)
    (h0 : ∀ s ∈ Sμ ∩ coreDom k₀, f (s, 0) ∈ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Sμ ∩ coreDom k₀, ∀ t, |t| ≤ η → f (s, t) ∈ U := by
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hf U hU
  have hK : IsCompact (Sμ ∩ Icc (0 : ℝ) 1) := isCompact_Icc.inter_left hS
  have hKD : Sμ ∩ Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k₀ := by
    rcases k₀ with i | j
    · exact fun _ _ => mem_univ _
    · exact fun _ hs => hs.2
  have hKV : (Sμ ∩ Icc (0 : ℝ) 1) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : t = 0 := ht
    subst ht0
    have h1 : ((s, 0) : ℝ × ℝ) ∈ f ⁻¹' U ∩ coreDom k₀ ×ˢ univ :=
      ⟨h0 s ⟨hs.1, hKD hs⟩, hKD hs, mem_univ _⟩
    rw [hVeq] at h1
    exact h1.1
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hV hKV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have key : ∀ s ∈ Sμ ∩ Icc (0 : ℝ) 1, ∀ t, |t| ≤ ε / 2 → f (s, t) ∈ U := by
    intro s hs t ht
    have h1 : ((s, t) : ℝ × ℝ) ∈ V ∩ coreDom k₀ ×ˢ univ := by
      refine ⟨huv ⟨hKu hs, hball ?_⟩, hKD hs, mem_univ _⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      linarith
    rw [← hVeq] at h1
    exact h1.1
  refine ⟨ε / 2, by positivity, ?_⟩
  rintro s ⟨hsS, hsD⟩ t ht
  rcases k₀ with i | j
  · have hs' : s - ⌊s⌋ ∈ Sμ ∩ Icc (0 : ℝ) 1 := by
      refine ⟨?_, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      have h1 := (add_intCast_mem_iff (hSper rfl) (-⌊s⌋) s).2 hsS
      rwa [show s + ((-⌊s⌋ : ℤ) : ℝ) = s - ⌊s⌋ by push_cast; ring] at h1
    have h2 := key _ hs' t ht
    have h3 := apply_add_int_of_periodic (hfper rfl) ⌊s⌋ (s - ⌊s⌋) t
    rw [sub_add_cancel] at h3
    rwa [h3]
  · exact key s ⟨hsS, hsD⟩ t ht

/-! ### Mixing an arc of a germ with an arc of another germ with the same cores -/

section Arc

variable {g c' : Fin n → ℝ × ℝ → S × ℝ} {b a' : Fin m → ℝ × ℝ → S × ℝ} {q₀ : S × ℝ} {r : ℝ}
  {w : ℝ × ℝ → ℝ} {j₀ : Fin m}

omit [IsManifold I ∞ S] in
/-- At the two ends, the mixed arc has the shadow of the end of the arc. -/
theorem mixMap_arc_fst_end (hgb : IsTangleGerm I X g b) (hg' : IsTangleGerm I X c' a')
    (hcore : SameCores g c' b a')
    (hmix : IsMixData (I.prod 𝓘(ℝ, ℝ)) q₀ r (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀)) (v : ℝ)
    {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (s : ℝ) :
    (mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀) v (t, s)).1 =
      (b j₀ (t, 0)).1 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h0 : b j₀ (t, 0) = a' j₀ (t, 0) := hcore (Sum.inr j₀) t ht'
  have h1 : (b j₀ (t, s)).1 = (a' j₀ (t, s)).1 := by
    rw [(hgb.end_vertical j₀ t ht s).1, (hg'.end_vertical j₀ t ht s).1, h0]
  rw [hmix.mixMap_fst_of_eq h1 v, (hgb.end_vertical j₀ t ht s).1]

/-- A transversal of the mixed arc lies on the boundary exactly when it is one of the two
ends. -/
theorem mixMap_arc_mem_boundary_iff (hgb : IsTangleGerm I X g b) (hg' : IsTangleGerm I X c' a')
    (hcore : SameCores g c' b a')
    (hmix : IsMixData (I.prod 𝓘(ℝ, ℝ)) q₀ r (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀) v (t, s) ∈
      (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hbd
    by_contra hne
    have hi : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (b j₀ (t, s)) := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => hne ((hgb.mem_boundary_iff j₀ t ht s).1 hb)
    have hi' : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (a' j₀ (t, s)) := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => hne ((hg'.mem_boundary_iff j₀ t ht s).1 hb)
    have h1 := hmix.isInteriorPoint_mixMap (p := (t, s)) hi hi' hv
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h1
    exact h1 hbd
  · intro hend
    have hend' : t ∈ ({0, 1} : Set ℝ) := hend
    rw [mem_boundary_prod_iff, mixMap_arc_fst_end hgb hg' hcore hmix v hend' s,
      ← mem_boundary_prod_iff]
    exact (hgb.mem_boundary_iff j₀ t ht 0).2 hend

omit [IsManifold I ∞ S] in
/-- The ends of the mixed arc are run through upwards. -/
theorem mixMap_arc_deriv_snd_pos (hgb : IsTangleGerm I X g b) (hg' : IsTangleGerm I X c' a')
    (hcore : SameCores g c' b a')
    (hmix : IsMixData (I.prod 𝓘(ℝ, ℝ)) q₀ r (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    0 < deriv (fun s =>
      (mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀) v (t, s)).2) 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hD : ∀ s : ℝ, ((t, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun s =>
    ⟨ht', mem_univ _⟩
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((t, s) : ℝ × ℝ) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hsnd : ∀ {f : ℝ × ℝ → S × ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) →
      DifferentiableAt ℝ (fun s => (f (t, s)).2) 0 := by
    intro f hf
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => f (t, s) :=
      hf.comp_contMDiff hι hD
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => (f (t, s)).2 := contMDiff_snd.comp h1
    exact (contMDiff_iff_contDiff.1 h2).differentiable (by simp) 0
  have h1 := (hsnd (hgb.contMDiffOn j₀)).hasDerivAt
  have h2 := (hsnd (hg'.contMDiffOn j₀)).hasDerivAt
  have hw : HasDerivAt (fun s => v * w (t, s)) (deriv (fun s => v * w (t, s)) 0) 0 := by
    have hw' : ContDiff ℝ ∞ fun s : ℝ => v * w (t, s) :=
      contDiff_const.mul (hmix.contDiff.comp (contDiff_const.prodMk contDiff_id))
    exact (hw'.differentiable (by simp) 0).hasDerivAt
  have hform : (fun s =>
      (mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ (Icc (0 : ℝ) 1 ×ˢ univ) w (b j₀) (a' j₀) v (t, s)).2) =
      fun s => (1 - v * w (t, s)) * (b j₀ (t, s)).2 + v * w (t, s) * (a' j₀ (t, s)).2 :=
    funext fun s => mixMap_snd (hD s) v
  have h0 : b j₀ (t, 0) = a' j₀ (t, 0) := hcore (Sum.inr j₀) t ht'
  have h3 : HasDerivAt
      (fun s => (1 - v * w (t, s)) * (b j₀ (t, s)).2 + v * w (t, s) * (a' j₀ (t, s)).2)
      ((0 - deriv (fun s => v * w (t, s)) 0) * (b j₀ (t, 0)).2 +
        (1 - v * w (t, 0)) * deriv (fun s => (b j₀ (t, s)).2) 0 +
        (deriv (fun s => v * w (t, s)) 0 * (a' j₀ (t, 0)).2 +
          v * w (t, 0) * deriv (fun s => (a' j₀ (t, s)).2) 0)) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hw).mul h1).add (hw.mul h2)
  rw [hform, h3.deriv, h0]
  have hb := hgb.end_upward j₀ t ht
  have ha := hg'.end_upward j₀ t ht
  have hA0 : 0 ≤ v * w (t, 0) := mul_nonneg hv.1 (hmix.mem_Icc _).1
  have hA1 : v * w (t, 0) ≤ 1 := mul_le_one₀ hv.2 (hmix.mem_Icc _).1 (hmix.mem_Icc _).2
  have e : (0 - deriv (fun s => v * w (t, s)) 0) * (a' j₀ (t, 0)).2 +
      (1 - v * w (t, 0)) * deriv (fun s => (b j₀ (t, s)).2) 0 +
      (deriv (fun s => v * w (t, s)) 0 * (a' j₀ (t, 0)).2 +
        v * w (t, 0) * deriv (fun s => (a' j₀ (t, s)).2) 0) =
      (1 - v * w (t, 0)) * deriv (fun s => (b j₀ (t, s)).2) 0 +
        v * w (t, 0) * deriv (fun s => (a' j₀ (t, s)).2) 0 := by ring
  rw [e]
  rcases hA1.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hb) (mul_nonneg hA0 ha.le)
  · rw [h, sub_self, zero_mul, zero_add, one_mul]
    exact ha

end Arc

/-! ### Stages of the passage from one framing to another -/

section Stage

variable {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

omit [IsManifold I ∞ S] in
/-- The maps of a germ of a tangle are smooth on the strips of the components. -/
theorem IsTangleGerm.contMDiffOn_sum {γ : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X (fun i => γ (Sum.inl i)) fun j => γ (Sum.inr j))
    (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) (coreDom k ×ˢ univ) := by
  rcases k with i | j
  · exact (hg.closed.1 i).contMDiffOn
  · exact hg.contMDiffOn j

variable (I X c c' a a') in
/-- The maps `γ k` are a *stage* of the passage from the germ `(c, a)` to the germ `(c', a')`
with the same cores: a germ of a tangle which is a framing in the class of `(c, a)` and whose
differentials along the cores are convex combinations of those of the two germs. -/
structure IsFramingStage (γ : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The stage is a framing in the class of the first germ. -/
  framing : FramingHomotopic I X c (fun i => γ (Sum.inl i)) a fun j => γ (Sum.inr j)
  /-- Its differentials along the cores are convex combinations of those of the two germs. -/
  combo : ∀ k, ∀ s ∈ coreDom k, ∃ l ∈ Icc (0 : ℝ) 1,
    modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (γ k) (coreDom k ×ˢ univ) (s, 0) =
      (1 - l) • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (coreDom k ×ˢ univ) (s, 0) +
        l • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c' a' k) (coreDom k ×ˢ univ) (s, 0)

omit [IsManifold I ∞ S] in
/-- A stage has the cores of the first germ. -/
theorem IsFramingStage.core_eq {γ : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ}
    (h : IsFramingStage I X c c' a a' γ) (k : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ coreDom k) :
    γ k (s, 0) = core c a k s := by
  have h1 := h.framing.sameCores k s hs
  rcases k with i | j
  · exact h1
  · exact h1

/-- The maps `γ k` agree with the maps `γ' k` near the core points of the parameters in `T`, up
to one positive distance from the cores. -/
def AgreeNear (γ γ' : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ) (T : Set ((Fin n ⊕ Fin m) × ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k s, (k, s) ∈ T → s ∈ coreDom k → ∀ t, |t| ≤ δ → γ k (s, t) = γ' k (s, t)

/-- **One window.**  A stage of the passage from the germ `(c, a)` to the germ `(c', a')` which
agrees with `(c', a')` near the core points of the parameters in `T` is followed by a stage
which agrees with `(c', a')` also near the core points of the component `k₀` where the bump
`μ` is `1`.  The bump lives on a closed set `Sμ` of parameters whose core points lie in a small
disc of one chart; the component `k₀` is mixed there with that of `(c', a')`, near the core. -/
theorem IsFramingStage.exists_step (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a')
    (hcore : SameCores c c' a a')
    (hH : ∀ k, ∀ s ∈ coreDom k, ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective
      ((1 - l) • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (coreDom k ×ˢ univ) (s, 0) +
        l • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c' a' k) (coreDom k ×ˢ univ) (s, 0)))
    {γ : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ} (hγ : IsFramingStage I X c c' a a' γ)
    {T : Set ((Fin n ⊕ Fin m) × ℝ)} (hT : AgreeNear γ (Sum.elim c' a') T)
    (k₀ : Fin n ⊕ Fin m) {q₀ : S × ℝ} {r : ℝ}
    (hr : Metric.ball (extChartAt (I.prod 𝓘(ℝ, ℝ)) q₀ q₀) r ∩ range (I.prod 𝓘(ℝ, ℝ)) ⊆
      (extChartAt (I.prod 𝓘(ℝ, ℝ)) q₀).target)
    {μ : ℝ → ℝ} {Sμ : Set ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ01 : ∀ s, μ s ∈ Icc (0 : ℝ) 1)
    (hS : IsClosed Sμ) (hμS : ∀ s, μ s ≠ 0 → s ∈ Sμ)
    (hper : k₀.isLeft → (∀ s, μ (s + 1) = μ s) ∧ ∀ s, s + 1 ∈ Sμ ↔ s ∈ Sμ)
    (hdisc : ∀ s ∈ Sμ ∩ coreDom k₀, core c a k₀ s ∈ chartDisc (I.prod 𝓘(ℝ, ℝ)) q₀ r) :
    ∃ γ₁, IsFramingStage I X c c' a a' γ₁ ∧
      AgreeNear γ₁ (Sum.elim c' a') (T ∪ {x | x.1 = k₀ ∧ μ x.2 = 1}) := by
  have hgγ : IsTangleGerm I X (fun i => γ (Sum.inl i)) fun j => γ (Sum.inr j) :=
    hγ.framing.isTangleGerm_right
  have hcoreγ : ∀ k, ∀ s ∈ coreDom k, γ k (s, 0) = Sum.elim c' a' k (s, 0) := by
    intro k s hs
    rw [hγ.core_eq k hs]
    have h1 := hcore k s hs
    rcases k with i | j
    · exact h1
    · exact h1
  have hcore' : SameCores (fun i => γ (Sum.inl i)) c' (fun j => γ (Sum.inr j)) a' :=
    hγ.framing.sameCores.trans hcore
  have hsmγ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (γ k) (coreDom k ×ˢ univ) :=
    hgγ.contMDiffOn_sum
  have hsmγ' : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c' a' k)
      (coreDom k ×ˢ univ) :=
    IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c' a') hg'
  have hperγ : k₀.isLeft → ∀ s t, γ k₀ (s + 1, t) = γ k₀ (s, t) := by
    intro h
    obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 h
    exact hgγ.closed.2.1 i
  have hperγ' : k₀.isLeft → ∀ s t, Sum.elim c' a' k₀ (s + 1, t) = Sum.elim c' a' k₀ (s, t) := by
    intro h
    obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 h
    exact hg'.closed.2.1 i
  -- the width of the window
  obtain ⟨η₁, hη₁, hη₁U⟩ := exists_pos_forall_mem_of_core_mem k₀ hS (fun h => (hper h).2)
    (hsmγ k₀).continuousOn hperγ (isOpen_chartDisc q₀ r) (fun s hs => by
      rw [hγ.core_eq k₀ hs.2]
      exact hdisc s hs)
  obtain ⟨η₂, hη₂, hη₂U⟩ := exists_pos_forall_mem_of_core_mem k₀ hS (fun h => (hper h).2)
    (hsmγ' k₀).continuousOn hperγ' (isOpen_chartDisc q₀ r) (fun s hs => by
      rw [← hcoreγ k₀ s hs.2, hγ.core_eq k₀ hs.2]
      exact hdisc s hs)
  obtain ⟨η, hη, hηU⟩ : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Sμ ∩ coreDom k₀, ∀ t, |t| ≤ η →
      γ k₀ (s, t) ∈ chartDisc (I.prod 𝓘(ℝ, ℝ)) q₀ r ∧
        Sum.elim c' a' k₀ (s, t) ∈ chartDisc (I.prod 𝓘(ℝ, ℝ)) q₀ r :=
    ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs t ht =>
      ⟨hη₁U s hs t (ht.trans (min_le_left _ _)), hη₂U s hs t (ht.trans (min_le_right _ _))⟩⟩
  -- the weight and the data of the mix
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℝ, ∀ p, w p = μ p.1 * transBump η p.2 := ⟨_, fun _ => rfl⟩
  have hw01 : ∀ p, w p ∈ Icc (0 : ℝ) 1 := fun p => by
    rw [hw]
    exact ⟨mul_nonneg (hμ01 _).1 (transBump_mem_Icc _ _).1,
      mul_le_one₀ (hμ01 _).2 (transBump_mem_Icc _ _).1 (transBump_mem_Icc _ _).2⟩
  have hmix : IsMixData (I.prod 𝓘(ℝ, ℝ)) q₀ r (coreDom k₀ ×ˢ univ) w (γ k₀)
      (Sum.elim c' a' k₀) := by
    refine ⟨hr, ?_, hw01, hsmγ k₀, hsmγ' k₀, Sμ ×ˢ Icc (-η) η, hS.prod isClosed_Icc,
      fun p hp => ?_, fun p hp => ?_⟩
    · have h1 : w = fun p => μ p.1 * transBump η p.2 := funext hw
      rw [h1]
      exact (hμ.comp contDiff_fst).mul ((contDiff_transBump η).comp contDiff_snd)
    · rw [hw] at hp
      refine ⟨hμS _ (left_ne_zero_of_mul hp), ?_⟩
      have h1 : |p.2| < η := by
        by_contra h2
        exact right_ne_zero_of_mul hp (transBump_of_le_abs hη (not_lt.1 h2))
      exact ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩
    · exact hηU p.1 ⟨hp.1.1, hp.2.1⟩ p.2 (abs_le.2 hp.1.2)
  -- the family
  have hθ01 : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ, ∀ u, Γ u = Function.update γ k₀
      (mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ (coreDom k₀ ×ˢ univ) w (γ k₀) (Sum.elim c' a' k₀)
        (Real.smoothTransition u)) := ⟨_, fun _ => rfl⟩
  have hΓ₀ : ∀ u, Γ u k₀ = mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ (coreDom k₀ ×ˢ univ) w (γ k₀)
      (Sum.elim c' a' k₀) (Real.smoothTransition u) := fun u => by
    rw [hΓ, Function.update_self]
  have hΓne : ∀ k, k ≠ k₀ → ∀ u, Γ u k = γ k := fun k hk u => by
    rw [hΓ, Function.update_of_ne hk]
  -- smoothness of the family
  have hF1 : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => Γ q.1 k q.2) (univ ×ˢ (coreDom k ×ˢ univ)) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [hΓ₀]
      exact hmix.contMDiffOn_mixMap Real.smoothTransition.contDiff hθ01
    · simp only [hΓne k hk]
      exact (hsmγ k).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  have hF1' : ∀ u k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Γ u k)
      (coreDom k ×ˢ univ) := by
    intro u k
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (hF1 k).comp h2.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
  -- periodicity
  have hF2 : ∀ u i s t, Γ u (Sum.inl i) (s + 1, t) = Γ u (Sum.inl i) (s, t) := by
    intro u i s t
    by_cases hk : Sum.inl i = k₀
    · subst hk
      rw [hΓ₀]
      have hDinv : ∀ p : ℝ × ℝ,
          (p.1 + 1, p.2) ∈ coreDom (n := n) (m := m) (Sum.inl i) ×ˢ (univ : Set ℝ) ↔
            p ∈ coreDom (n := n) (m := m) (Sum.inl i) ×ˢ (univ : Set ℝ) := fun p =>
        ⟨fun _ => ⟨mem_univ _, mem_univ _⟩, fun _ => ⟨mem_univ _, mem_univ _⟩⟩
      exact mixMap_comp_eq (τ := fun p : ℝ × ℝ => (p.1 + 1, p.2)) hDinv
        (fun p => by rw [hw, hw, (hper rfl).1])
        (fun p => hgγ.closed.2.1 i p.1 p.2) (fun p => hg'.closed.2.1 i p.1 p.2) _ (s, t)
    · rw [hΓne _ hk]
      exact hgγ.closed.2.1 i s t
  -- the cores
  have hF3 : ∀ u k, ∀ s ∈ coreDom k, Γ u k (s, 0) = γ k (s, 0) := by
    intro u k s hs
    by_cases hk : k = k₀
    · subst hk
      rw [hΓ₀]
      exact hmix.mixMap_of_eq (hcoreγ k s hs) _
    · rw [hΓne k hk]
  -- the differentials along the cores
  have hF4 : ∀ u k, ∀ s ∈ coreDom k, ∃ l ∈ Icc (0 : ℝ) 1,
      modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Γ u k) (coreDom k ×ˢ univ) (s, 0) =
        (1 - l) • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (coreDom k ×ˢ univ) (s, 0) +
          l • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c' a' k) (coreDom k ×ˢ univ)
            (s, 0) := by
    intro u k s hs
    by_cases hk : k = k₀
    · subst hk
      obtain ⟨l₀, hl₀, e₀⟩ := hγ.combo k s hs
      have e := hmix.modelDerivWithin_mixMap (p := (s, 0)) ⟨hs, mem_univ _⟩
        (uniqueDiffOn_coreDom_prod k _ ⟨hs, mem_univ _⟩) (hcoreγ k s hs) (hθ01 u)
      have hA := hw01 (s, 0)
      have hθ := hθ01 u
      refine ⟨(1 - Real.smoothTransition u * w (s, 0)) * l₀ + Real.smoothTransition u * w (s, 0),
        ⟨?_, ?_⟩, ?_⟩
      · have h1 : 0 ≤ Real.smoothTransition u * w (s, 0) := mul_nonneg hθ.1 hA.1
        have h2 : Real.smoothTransition u * w (s, 0) ≤ 1 := mul_le_one₀ hθ.2 hA.1 hA.2
        nlinarith [hl₀.1, hl₀.2]
      · have h1 : 0 ≤ Real.smoothTransition u * w (s, 0) := mul_nonneg hθ.1 hA.1
        have h2 : Real.smoothTransition u * w (s, 0) ≤ 1 := mul_le_one₀ hθ.2 hA.1 hA.2
        nlinarith [hl₀.1, hl₀.2]
      · rw [hΓ₀, e, e₀]
        module
    · rw [hΓne k hk]
      exact hγ.combo k s hs
  -- the arcs
  have hF5 : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (Γ u (Sum.inr j) (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1) := by
    intro u j t ht s
    by_cases hk : Sum.inr j = k₀
    · subst hk
      rw [hΓ₀]
      exact mixMap_arc_mem_boundary_iff hgγ hg' hcore' hmix (hθ01 u) ht s
    · rw [hΓne _ hk]
      exact hgγ.mem_boundary_iff j t ht s
  have hF6 : ∀ u j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s,
      (Γ u (Sum.inr j) (t, s)).1 = (Γ u (Sum.inr j) (t, 0)).1 := by
    intro u j t ht s
    by_cases hk : Sum.inr j = k₀
    · subst hk
      rw [hΓ₀]
      exact (mixMap_arc_fst_end hgγ hg' hcore' hmix _ ht s).trans
        (mixMap_arc_fst_end hgγ hg' hcore' hmix _ ht 0).symm
    · rw [hΓne _ hk]
      exact (hgγ.end_vertical j t ht s).1
  have hF7 : ∀ u j, ∀ t ∈ ({0, 1} : Set ℝ), 0 < deriv (fun s => (Γ u (Sum.inr j) (t, s)).2) 0 := by
    intro u j t ht
    by_cases hk : Sum.inr j = k₀
    · subst hk
      rw [hΓ₀]
      exact mixMap_arc_deriv_snd_pos hgγ hg' hcore' hmix (hθ01 u) ht
    · rw [hΓne _ hk]
      exact hgγ.end_upward j t ht
  -- every member of the family is a germ of a tangle
  have hG : ∀ u, IsTangleGerm I X (fun i => Γ u (Sum.inl i)) fun j => Γ u (Sum.inr j) := by
    intro u
    refine hg.of_sameCores (γ := Γ u) (hF1' u) (hF2 u) (fun k s hs => ?_) (fun k s hs => ?_)
      (hF5 u) (hF6 u) (hF7 u)
    · rw [hF3 u k s hs, hγ.core_eq k hs]
    · obtain ⟨l, hl, e⟩ := hF4 u k s hs
      rw [e]
      exact hH k s hs l hl
  have hfam : IsTangleGermFamily I X (fun u i => Γ u (Sum.inl i)) fun u j => Γ u (Sum.inr j) := by
    refine ⟨fun i => ?_, fun j => hF1 (Sum.inr j), fun u _ => hG u⟩
    have h := hF1 (Sum.inl i)
    rw [coreDom_inl, univ_prod_univ, univ_prod_univ, contMDiffOn_univ] at h
    exact h
  have hΓzero : Γ 0 = γ := by
    funext k
    by_cases hk : k = k₀
    · subst hk
      rw [hΓ₀, Real.smoothTransition.zero]
      funext p
      exact hmix.mixMap_zero p
    · rw [hΓne k hk]
  have hstep : FramingHomotopic I X (fun i => γ (Sum.inl i)) (fun i => Γ 1 (Sum.inl i))
      (fun j => γ (Sum.inr j)) fun j => Γ 1 (Sum.inr j) := by
    refine ⟨fun u i => Γ u (Sum.inl i), fun u j => Γ u (Sum.inr j), hfam, ?_, ?_, rfl, rfl,
      fun u _ => ?_⟩
    · beta_reduce
      rw [hΓzero]
    · beta_reduce
      rw [hΓzero]
    · rintro (i | j) s hs
      · exact hF3 u (Sum.inl i) s hs
      · exact hF3 u (Sum.inr j) s hs
  refine ⟨Γ 1, ⟨hγ.framing.trans hstep, hF4 1⟩, ?_⟩
  obtain ⟨δ, hδ, hTδ⟩ := hT
  refine ⟨min δ (η / 2), lt_min hδ (by positivity), ?_⟩
  rintro k s (hkT | ⟨hk, hμ1⟩) hs t ht
  · have e := hTδ k s hkT hs t (ht.trans (min_le_left _ _))
    by_cases hk : k = k₀
    · subst hk
      rw [hΓ₀, hmix.mixMap_of_eq e]
      exact e
    · rw [hΓne k hk]
      exact e
  · have hk' : k = k₀ := hk
    subst hk'
    have hμ1' : μ s = 1 := hμ1
    rw [hΓ₀, Real.smoothTransition.one]
    refine hmix.mixMap_one ⟨hs, mem_univ _⟩ ?_
    rw [hw, hμ1', transBump_of_abs_le hη (ht.trans (min_le_right _ _)), mul_one]

omit [IsManifold I ∞ S] in
/-- **Windows.**  Around every parameter `s₀` of a component of a germ of a tangle there is a
window: a small disc of the preferred chart at the core point of `s₀`, and a smooth bump `μ`
with values in `[0, 1]` (periodic for a closed component) which is `1` near `s₀` and vanishes
outside a closed set `Sμ` of parameters whose core points lie in the disc. -/
theorem IsTangleGerm.exists_window (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {s₀ : ℝ}
    (hs₀ : s₀ ∈ coreDom k) :
    ∃ (r : ℝ) (μ : ℝ → ℝ) (Sμ : Set ℝ),
      Metric.ball (extChartAt (I.prod 𝓘(ℝ, ℝ)) (core c a k s₀) (core c a k s₀)) r ∩
          range (I.prod 𝓘(ℝ, ℝ)) ⊆ (extChartAt (I.prod 𝓘(ℝ, ℝ)) (core c a k s₀)).target ∧
        ContDiff ℝ ∞ μ ∧ (∀ s, μ s ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ s in 𝓝 s₀, μ s = 1) ∧ IsClosed Sμ ∧
        (∀ s, μ s ≠ 0 → s ∈ Sμ) ∧
        (k.isLeft → (∀ s, μ (s + 1) = μ s) ∧ ∀ s, s + 1 ∈ Sμ ↔ s ∈ Sμ) ∧
        ∀ s ∈ Sμ ∩ coreDom k,
          core c a k s ∈ chartDisc (I.prod 𝓘(ℝ, ℝ)) (core c a k s₀) r := by
  obtain ⟨r, hr, hball⟩ :=
    exists_pos_ball_inter_range_subset_target (J := I.prod 𝓘(ℝ, ℝ)) (core c a k s₀)
  have hU := isOpen_chartDisc (J := I.prod 𝓘(ℝ, ℝ)) (core c a k s₀) r
  have hq := mem_chartDisc_self (J := I.prod 𝓘(ℝ, ℝ)) (core c a k s₀) hr
  rcases k with i | j
  · simp only [core_inl] at hball hU hq ⊢
    have hcont : Continuous fun s : ℝ => c i (s, 0) :=
      (hg.closed.1 i).continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨μ, Sμ, hμ, hμper, -, hμ1, hS, hSper, hSG, hμS⟩ :=
      Skein.Fibred.exists_periodic_bump (G := {s | c i (s, 0) ∈
        chartDisc (I.prod 𝓘(ℝ, ℝ)) (c i (s₀, 0)) r}) (hU.preimage hcont) (s₀ := s₀) hq
        (fun s => by simp only [mem_ofPred_eq, hg.closed.2.1 i s 0])
    refine ⟨r, fun s => Real.smoothTransition (μ s), Sμ, hball,
      Real.smoothTransition.contDiff.comp hμ,
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, hS,
      fun s hs => ?_, fun _ => ⟨fun s => by simp only [hμper], hSper⟩, fun s hs => hSG hs.1⟩
    · filter_upwards [hμ1] with s hs
      rw [hs, Real.smoothTransition.one]
    · by_contra hsS
      exact hs (by simp only [hμS s hsS, Real.smoothTransition.zero])
  · simp only [core_inr, coreDom_inr] at hball hU hq hs₀ ⊢
    have hcont : ContinuousOn (fun t : ℝ => a j (t, 0)) (Icc (0 : ℝ) 1) :=
      (hg.contMDiffOn j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, mem_univ _⟩
    obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hcont _ hU
    have hsV : s₀ ∈ V := by
      have h1 : s₀ ∈ (fun t : ℝ => a j (t, 0)) ⁻¹'
          chartDisc (I.prod 𝓘(ℝ, ℝ)) (a j (s₀, 0)) r ∩ Icc (0 : ℝ) 1 := ⟨hq, hs₀⟩
      rw [hVeq] at h1
      exact h1.1
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV s₀ hsV
    have hε2 : 0 < ε / 2 := by positivity
    refine ⟨r, fun s => transBump (ε / 2) (s - s₀), {s | |s - s₀| ≤ ε / 2}, hball,
      (contDiff_transBump _).comp (contDiff_id.sub contDiff_const),
      fun s => transBump_mem_Icc _ _, ?_,
      isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const,
      fun s hs => ?_, fun h => by simp at h, fun s hs => ?_⟩
    · have hopen : IsOpen {s : ℝ | |s - s₀| < ε / 2 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (show |s₀ - s₀| < ε / 2 / 2 by
        rw [sub_self, abs_zero]; positivity)] with s hs
      exact transBump_of_abs_le hε2 (le_of_lt hs)
    · by_contra hsS
      exact hs (transBump_of_le_abs hε2 (le_of_lt (not_le.1 hsS)))
    · have h1 : s ∈ V ∩ Icc (0 : ℝ) 1 := by
        refine ⟨hεV ?_, hs.2⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have h2 : |s - s₀| ≤ ε / 2 := hs.1
        linarith
      rw [← hVeq] at h1
      exact h1.1

/-- **Framings which are not opposite are in the same class.**  Let `(c, a)` and `(c', a')` be
germs of tangles with the same cores such that, along every core, the transversal derivative of
`(c', a')` is not a combination of the velocity of the core and of the transversal derivative
of `(c, a)` with a nonpositive coefficient of the latter.  Then `(c, a)` and `(c', a')` are
joined by a family of germs of tangles with constant cores.  (The germ `(c, a)` is mixed with
`(c', a')` in charts, one window of the cores at a time, near the cores; the result agrees with
`(c', a')` near the cores.) -/
theorem framingHomotopic_of_not_opposite (hg : IsTangleGerm I X c a)
    (hg' : IsTangleGerm I X c' a') (hcore : SameCores c c' a a')
    (hc : ∀ i s, ∀ α β : ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' i) (s, 0) (0, 1) =
        α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (1, 0) +
          β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (0, 1) → 0 < β)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β) :
    FramingHomotopic I X c c' a a' := by
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k)
      (coreDom k ×ˢ univ) := IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c a) hg
  have hsm' : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c' a' k)
      (coreDom k ×ˢ univ) := IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c' a') hg'
  -- all convex combinations of the differentials along the cores are injective
  have hH : ∀ k, ∀ s ∈ coreDom k, ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective
      ((1 - l) • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (coreDom k ×ˢ univ) (s, 0) +
        l • modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c' a' k) (coreDom k ×ˢ univ)
          (s, 0)) := by
    intro k s hs l hl
    have hps : ((s, 0) : ℝ × ℝ) ∈ coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ) :=
      ⟨hs, mem_univ _⟩
    refine injective_combo_of_not_opposite ?_ ?_ ?_ hl
    · rcases k with i | j
      · have h := hg.closed.2.2.1 i s
        rw [← mfderivWithin_univ, ← univ_prod_univ] at h
        exact h
      · exact hg.injective_mfderivWithin j s hs
    · refine modelDerivWithin_core_congr k hs ((hsm' k).mdifferentiableOn (by simp) _ hps)
        ((hsm k).mdifferentiableOn (by simp) _ hps) fun s' hs' => ?_
      have h1 := hcore k s' hs'
      rcases k with i | j
      · exact h1.symm
      · exact h1.symm
    · rcases k with i | j
      · intro α β h
        refine hc i s α β ?_
        simp only [modelDerivWithin, coreDom_inl, univ_prod_univ, mfderivWithin_univ,
          Sum.elim_inl] at h
        exact h
      · exact ha j s hs
  -- the windows
  have hwin : ∀ x : (Fin n ⊕ Fin m) × ℝ, ∃ (r : ℝ) (μ : ℝ → ℝ) (Sμ : Set ℝ),
      x.2 ∈ coreDom x.1 →
      Metric.ball (extChartAt (I.prod 𝓘(ℝ, ℝ)) (core c a x.1 x.2) (core c a x.1 x.2)) r ∩
          range (I.prod 𝓘(ℝ, ℝ)) ⊆ (extChartAt (I.prod 𝓘(ℝ, ℝ)) (core c a x.1 x.2)).target ∧
        ContDiff ℝ ∞ μ ∧ (∀ s, μ s ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ s in 𝓝 x.2, μ s = 1) ∧ IsClosed Sμ ∧
        (∀ s, μ s ≠ 0 → s ∈ Sμ) ∧
        (x.1.isLeft → (∀ s, μ (s + 1) = μ s) ∧ ∀ s, s + 1 ∈ Sμ ↔ s ∈ Sμ) ∧
        ∀ s ∈ Sμ ∩ coreDom x.1,
          core c a x.1 s ∈ chartDisc (I.prod 𝓘(ℝ, ℝ)) (core c a x.1 x.2) r := by
    intro x
    by_cases hx : x.2 ∈ coreDom x.1
    · obtain ⟨r, μ, Sμ, h⟩ := hg.exists_window x.1 hx
      exact ⟨r, μ, Sμ, fun _ => h⟩
    · exact ⟨0, fun _ => 0, ∅, fun h => absurd h hx⟩
  choose r μ Sμ hwin using hwin
  have hIcc : ∀ k : Fin n ⊕ Fin m, Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k := by
    rintro (i | j)
    · exact fun _ _ => mem_univ _
    · exact fun _ h => h
  -- finitely many windows cover the cores
  have hcov : ∀ k : Fin n ⊕ Fin m, ∃ F : Finset ℝ, (∀ s₀ ∈ F, s₀ ∈ Icc (0 : ℝ) 1) ∧
      Icc (0 : ℝ) 1 ⊆ ⋃ s₀ ∈ F, {s | μ (k, s₀) s = 1} := fun k =>
    isCompact_Icc.elim_nhds_subcover (fun s₀ => {s | μ (k, s₀) s = 1})
      fun s₀ hs₀ => (hwin (k, s₀) (hIcc k hs₀)).2.2.2.1
  choose F hFmem hFcov using hcov
  -- the stages, one window after the other
  have hind : ∀ W : Finset ((Fin n ⊕ Fin m) × ℝ), (∀ x ∈ W, x.2 ∈ coreDom x.1) →
      ∃ γ, IsFramingStage I X c c' a a' γ ∧
        AgreeNear γ (Sum.elim c' a') (⋃ x ∈ W, {y | y.1 = x.1 ∧ μ x y.2 = 1}) := by
    classical
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨Sum.elim c a, ⟨FramingHomotopic.refl hg, fun k s _ =>
        ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [sub_zero, one_smul, zero_smul, add_zero]⟩⟩,
        1, one_pos, fun k s h => ?_⟩
      simp at h
    | insert x W _ ih =>
      intro hW
      obtain ⟨γ, hγ, hT⟩ := ih fun y hy => hW y (Finset.mem_insert_of_mem hy)
      have hx := hW x (Finset.mem_insert_self x W)
      obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := hwin x hx
      obtain ⟨γ₁, hγ₁, hT₁⟩ := hγ.exists_step hg hg' hcore hH hT x.1 h1 h2 h3 h5 h6 h7 h8
      refine ⟨γ₁, hγ₁, ?_⟩
      rw [Finset.set_biUnion_insert, union_comm]
      exact hT₁
  obtain ⟨γ, hγ, δ, hδ, hagree⟩ := hind
    ((Finset.univ : Finset (Fin n ⊕ Fin m)).biUnion fun k => (F k).image (Prod.mk k))
    (by
      classical
      intro x hx
      obtain ⟨k, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.1 hx
      exact hIcc k (hFmem k s₀ hs₀))
  have hgγ : IsTangleGerm I X (fun i => γ (Sum.inl i)) fun j => γ (Sum.inr j) :=
    hγ.framing.isTangleGerm_right
  have key : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ δ → γ k (s, t) = Sum.elim c' a' k (s, t) := by
    classical
    intro k s hs t ht
    obtain ⟨s₀, hs₀, hμ1⟩ := mem_iUnion₂.1 (hFcov k hs)
    refine hagree k s (mem_iUnion₂.2 ⟨(k, s₀), ?_, rfl, hμ1⟩) (hIcc k hs) t ht
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_image.2 ⟨s₀, hs₀, rfl⟩⟩
  refine hγ.framing.trans (hgγ.framingHomotopic_of_eqOn hg' hδ (fun i s t ht => ?_)
    fun j t ht s hs => (key (Sum.inr j) t ht s hs).symm)
  have hs' : s - ⌊s⌋ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have h1 := apply_add_int_of_periodic (hg'.closed.2.1 i) ⌊s⌋ (s - ⌊s⌋) t
  have h2 := apply_add_int_of_periodic (hgγ.closed.2.1 i) ⌊s⌋ (s - ⌊s⌋) t
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2]
  exact (key (Sum.inl i) _ hs' t ht).symm

end Stage

end Skein.KRel
