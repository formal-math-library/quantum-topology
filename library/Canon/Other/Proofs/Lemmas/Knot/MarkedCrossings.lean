import Canon.Other.Proofs.Knot.Surface.MarkedDiagram
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Compactness.Compact

/-!
# Crossings and Tait numbers of marked diagrams

The self-crossings of a component form a finite set. A correspondence of parameters that respects
crossings and marked corners keeps the Tait number; hence reversal of directions and isotopy of
the surface keep it.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

lemma injOn_nhds_of_hasStrictFDerivAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y} {L : X →L[ℝ] Y}
    {a : X} (hG : HasStrictFDerivAt G L a) (hL : Function.Injective L) :
    ∃ s ∈ 𝓝 a, InjOn G s := by
  obtain ⟨K, hK, hanti⟩ :=
    L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hc : (0 : NNReal) < K⁻¹ / 2 := by positivity
  obtain ⟨s, hs, ha⟩ := hG.approximates_deriv_on_nhds (c := K⁻¹ / 2) (Or.inr hc)
  refine ⟨s, hs, fun x hx y hy hxy => ?_⟩
  have h₁ : dist x y ≤ K * ‖L (x - y)‖ := by
    have h := hanti.le_mul_dist x y
    rwa [dist_eq_norm (L.toLinearMap x), ← map_sub] at h
  have h₂ : ‖L (x - y)‖ ≤ (K⁻¹ / 2 : NNReal) * ‖x - y‖ := by
    have h := ha x hx y hy
    rw [hxy, sub_self, zero_sub, norm_neg] at h
    exact h
  rw [dist_eq_norm] at h₁
  have hK' : (0 : ℝ) < K := hK
  have : ‖x - y‖ ≤ ‖x - y‖ / 2 := by
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ K.coe_nonneg).trans_eq ?_)
    push_cast
    field_simp
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  (D : MarkedDiagram I F)

lemma curve_eq_of_sameParam {p q : Fin D.numComponents × ℝ} (h : SameParam p q) :
    D.curve p.1 p.2 = D.curve q.1 q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk]
  simpa using ((D.periodic p.1).int_mul k p.2).symm

/-- Near a parameter, the component read in the chart at its point. -/
lemma hasStrictDerivAt_chart (i : Fin D.numComponents) (a : ℝ) :
    HasStrictDerivAt (fun t => extChartAt I (D.curve i a) (D.curve i t))
      (curveVelocity I (D.curve i) a : E) a := by
  have hmd : MDifferentiableAt 𝓘(ℝ) I (D.curve i) a := (D.smooth i).mdifferentiable (by simp) a
  have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ (extChartAt I (D.curve i a) ∘ D.curve i) a :=
    (contMDiffAt_extChartAt (n := ∞)).comp a (D.smooth i a)
  have e : (curveVelocity I (D.curve i) a : E) =
      deriv (extChartAt I (D.curve i a) ∘ D.curve i) a := by
    rw [curveVelocity, hmd.mfderiv]
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := extChartAt I (D.curve i a) ∘ D.curve i) (x := a)
  rw [e]
  exact h1.contDiffAt.hasStrictDerivAt (by simp)

/-- A component is injective near each parameter. -/
lemma eventually_injOn (i : Fin D.numComponents) (a : ℝ) :
    ∃ s ∈ 𝓝 a, InjOn (D.curve i) s := by
  obtain ⟨s, hs, hinj⟩ := injOn_nhds_of_hasStrictFDerivAt
    (D.hasStrictDerivAt_chart i a).hasStrictFDerivAt fun x y hxy =>
      (smul_left_inj (m := (curveVelocity I (D.curve i) a : E)) (D.velocity_ne_zero i a)).1 hxy
  exact ⟨s, hs, fun x hx y hy h => hinj hx hy (congrArg (extChartAt I (D.curve i a)) h)⟩

/-- Near a crossing the two branches meet only there. -/
lemma eventually_meet_once {p q : Fin D.numComponents × ℝ}
    (h : D.curve p.1 p.2 = D.curve q.1 q.2) (hne : ¬SameParam p q) :
    ∃ s ∈ 𝓝 (p.2, q.2), ∀ z ∈ s, D.curve p.1 z.1 = D.curve q.1 z.2 → z = (p.2, q.2) := by
  have hp := (D.hasStrictDerivAt_chart p.1 p.2).hasStrictFDerivAt
  have hq := (D.hasStrictDerivAt_chart q.1 q.2).hasStrictFDerivAt
  rw [← h] at hq
  have hG := (hp.comp (p.2, q.2) (hasStrictFDerivAt_fst : HasStrictFDerivAt
      (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (p.2, q.2))).sub
    (hq.comp (p.2, q.2) (hasStrictFDerivAt_snd : HasStrictFDerivAt
      (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (p.2, q.2)))
  obtain ⟨s, hs, hinj⟩ := injOn_nhds_of_hasStrictFDerivAt hG fun x y hxy => by
    have hlin := LinearIndependent.pair_iff.1 (D.transverse p q h hne) (x.1 - y.1) (-(x.2 - y.2))
    obtain ⟨h₁, h₂⟩ := hlin (by
      have key : ∀ v w : E, x.1 • v - x.2 • w = y.1 • v - y.2 • w →
          (x.1 - y.1) • v + -(x.2 - y.2) • w = 0 := fun v w e => by
        rw [sub_smul, neg_smul, sub_smul, ← sub_eq_zero_of_eq e]
        abel
      exact key _ _ hxy)
    exact Prod.ext (sub_eq_zero.1 h₁) (sub_eq_zero.1 (neg_eq_zero.1 h₂))
  refine ⟨s, hs, fun z hz hz' => hinj hz (mem_of_mem_nhds hs) ?_⟩
  simp [hz', h]

/-- The pairs of parameters in `[0, 1)` at which a component crosses itself, each once. -/
def taitPairs (i : Fin D.numComponents) : Set (ℝ × ℝ) :=
  {st | 0 ≤ st.1 ∧ st.1 < st.2 ∧ st.2 < 1 ∧ D.curve i st.1 = D.curve i st.2}

lemma not_sameParam_of_mem_taitPairs {i : Fin D.numComponents} {st : ℝ × ℝ}
    (h : st ∈ D.taitPairs i) : ¬SameParam (i, st.1) (i, st.2) := by
  rintro ⟨-, k, hk⟩
  obtain ⟨h0, h1, h2, -⟩ := h
  dsimp only at hk
  have a : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
  have b : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at a b
  omega

/-- A component crosses itself only finitely often. -/
lemma finite_taitPairs (i : Fin D.numComponents) :
    (D.taitPairs i).Finite := by
  have hfin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∃ U ∈ 𝓝 z, (U ∩ D.taitPairs i).Finite := by
    rintro ⟨a, b⟩ -
    by_cases hne : D.curve i a = D.curve i b
    · by_cases hsame : ∃ k : ℤ, b = a + k
      · obtain ⟨k, rfl⟩ := hsame
        obtain ⟨s, hs, hinj⟩ := D.eventually_injOn i a
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
        refine ⟨Metric.ball a δ ×ˢ Metric.ball (a + k) δ, prod_mem_nhds (Metric.ball_mem_nhds _ hδ)
          (Metric.ball_mem_nhds _ hδ), Set.Finite.subset Set.finite_empty ?_⟩
        rintro ⟨u, v⟩ ⟨⟨hu, hv⟩, hmem⟩
        refine D.not_sameParam_of_mem_taitPairs hmem ⟨rfl, k, ?_⟩
        have hv' : v - k ∈ s := hball (by
          rw [Metric.mem_ball, Real.dist_eq] at hv ⊢
          rwa [show v - k - a = v - (a + k) by ring])
        have heq : D.curve i u = D.curve i (v - k) := by
          rw [show D.curve i (v - k) = D.curve i v by
            simpa using (D.periodic i).sub_int_mul_eq (x := v) k]
          exact hmem.2.2.2
        linarith [hinj (hball hu) hv' heq]
      · obtain ⟨s, hs, hmeet⟩ := D.eventually_meet_once (p := (i, a)) (q := (i, b)) hne
          fun h => hsame h.2
        exact ⟨s, hs, (Set.finite_singleton (a, b)).subset fun z ⟨hz, hz'⟩ =>
          hmeet z hz hz'.2.2.2⟩
    · have hopen : IsOpen {z : ℝ × ℝ | D.curve i z.1 ≠ D.curve i z.2} :=
        (isClosed_eq ((D.smooth i).continuous.comp continuous_fst)
          ((D.smooth i).continuous.comp continuous_snd)).isOpen_compl
      exact ⟨_, hopen.mem_nhds hne, Set.Finite.subset Set.finite_empty fun z ⟨hz, hz'⟩ =>
        hz hz'.2.2.2⟩
  choose! U hU hUfin using hfin
  obtain ⟨t, ht, hcover⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover U hU
  refine ((t.finite_toSet.biUnion fun z hz => hUfin z (ht z hz))).subset fun z hz => ?_
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hcover (show z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
    ⟨⟨hz.1, by linarith [hz.2.1, hz.2.2.1]⟩, ⟨by linarith [hz.1, hz.2.1], hz.2.2.1.le⟩⟩))
  exact Set.mem_iUnion₂.2 ⟨w, hw, hzw, hz⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  [IsManifold I' ∞ F'] [T2Space F']

/-- Send an unordered pair of parameters to its representative in `[0, 1)`. -/
def sortPair (g : ℝ → ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (min (Int.fract (g st.1)) (Int.fract (g st.2)), max (Int.fract (g st.1)) (Int.fract (g st.2)))

/-- A bijection of parameters modulo one that respects crossings and marked corners keeps the
Tait number. -/
theorem taitNumber_congr (D' : MarkedDiagram I' F') {i : Fin D.numComponents}
    {j : Fin D'.numComponents} {g : ℝ → ℝ}
    (hg : ∀ s t, (∃ k : ℤ, g t = g s + k) ↔ ∃ k : ℤ, t = s + k) (hsurj : Function.Surjective g)
    (hc : ∀ s t, D.curve i s = D.curve i t ↔ D'.curve j (g s) = D'.curve j (g t))
    (hm : ∀ s t, D.IsDouble (i, s) (i, t) →
      (D.IsMarked (i, s) (i, t) ↔ D'.IsMarked (j, g s) (j, g t))) :
    D.taitNumber i = D'.taitNumber j := by
  classical
  have hfr : ∀ t : ℝ, ∃ k : ℤ, t = Int.fract t + k := fun t => ⟨⌊t⌋, (Int.fract_add_floor t).symm⟩
  have same : ∀ (n : ℕ) (l : Fin n) (t : ℝ), SameParam (l, Int.fract t) (l, t) := fun _ l t =>
    ⟨rfl, hfr t⟩
  have hne : ∀ {s t : ℝ}, (∀ k : ℤ, t ≠ s + k) → Int.fract (g s) ≠ Int.fract (g t) := by
    intro s t h he
    obtain ⟨k, hk⟩ := (hg s t).1 ⟨⌊g t⌋ - ⌊g s⌋, by
      push_cast
      linarith [Int.fract_add_floor (g s), Int.fract_add_floor (g t)]⟩
    exact h k hk
  have hmapsTo : MapsTo (sortPair g) (D.taitPairs i) (D'.taitPairs j) := by
    rintro ⟨s, t⟩ hst
    have hns : ∀ k : ℤ, t ≠ s + k := fun k hk =>
      D.not_sameParam_of_mem_taitPairs hst ⟨rfl, k, hk⟩
    have e : D'.curve j (Int.fract (g s)) = D'.curve j (Int.fract (g t)) :=
      (D'.curve_eq_of_sameParam (same _ j (g s))).trans (((hc s t).1 hst.2.2.2).trans
        (D'.curve_eq_of_sameParam (same _ j (g t))).symm)
    refine ⟨le_min (Int.fract_nonneg _) (Int.fract_nonneg _), min_lt_max.2 (hne hns),
      max_lt (Int.fract_lt_one _) (Int.fract_lt_one _), ?_⟩
    rcases le_total (Int.fract (g s)) (Int.fract (g t)) with h | h
    · simpa [sortPair, h] using e
    · simpa [sortPair, h] using e.symm
  have hcls : ∀ {s s' : ℝ}, Int.fract (g s) = Int.fract (g s') → ∃ k : ℤ, s' = s + k :=
    fun {s s'} h => (hg s s').1 ⟨⌊g s'⌋ - ⌊g s⌋, by
      push_cast; linarith [Int.fract_add_floor (g s), Int.fract_add_floor (g s')]⟩
  have hint : ∀ {s s' : ℝ}, 0 ≤ s → s < 1 → 0 ≤ s' → s' < 1 → (∃ k : ℤ, s' = s + k) → s' = s := by
    rintro s s' a b c d ⟨k, hk⟩
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    simpa using hk
  have hinj : InjOn (sortPair g) (D.taitPairs i) := by
    rintro ⟨s, t⟩ ⟨s0, st, t1, -⟩ ⟨s', t'⟩ ⟨s0', st', t1', -⟩ h
    simp only [sortPair, Prod.mk.injEq] at h
    dsimp only at *
    obtain ⟨hmin, hmax⟩ := h
    have key : (Int.fract (g s) = Int.fract (g s') ∧ Int.fract (g t) = Int.fract (g t')) ∨
        (Int.fract (g s) = Int.fract (g t') ∧ Int.fract (g t) = Int.fract (g s')) := by
      rcases le_total (Int.fract (g s)) (Int.fract (g t)) with a | a <;>
        rcases le_total (Int.fract (g s')) (Int.fract (g t')) with b | b <;>
        simp only [a, b, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hmin hmax <;>
        tauto
    rcases key with ⟨a, b⟩ | ⟨a, b⟩
    · rw [hint s0 (by linarith) s0' (by linarith) (hcls a),
        hint (by linarith) t1 (by linarith) t1' (hcls b)]
    · exfalso
      linarith [hint s0 (by linarith) (by linarith) t1' (hcls a),
        hint (by linarith) t1 s0' (by linarith) (hcls b)]
  have hsurjOn : SurjOn (sortPair g) (D.taitPairs i) (D'.taitPairs j) := by
    rintro ⟨u, v⟩ huv
    obtain ⟨u0, uv, v1, he⟩ := huv
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨b, rfl⟩ := hsurj v
    dsimp only at *
    obtain ⟨ka, hka⟩ := (hg (Int.fract a) a).2 (hfr a)
    obtain ⟨kb, hkb⟩ := (hg (Int.fract b) b).2 (hfr b)
    have fa : Int.fract (g (Int.fract a)) = g a := by
      rw [show g (Int.fract a) = g a + ((-ka : ℤ) : ℝ) by push_cast; linarith,
        Int.fract_add_intCast]
      exact Int.fract_eq_self.2 ⟨u0, by linarith⟩
    have fb : Int.fract (g (Int.fract b)) = g b := by
      rw [show g (Int.fract b) = g b + ((-kb : ℤ) : ℝ) by push_cast; linarith,
        Int.fract_add_intCast]
      exact Int.fract_eq_self.2 ⟨by linarith, v1⟩
    have hcd : D.curve i (Int.fract a) = D.curve i (Int.fract b) :=
      (D.curve_eq_of_sameParam (same _ i a)).trans (((hc a b).2 he).trans
        (D.curve_eq_of_sameParam (same _ i b)).symm)
    have hnab : Int.fract a ≠ Int.fract b := fun h => by
      rw [h, fb] at fa
      linarith
    rcases hnab.lt_or_gt with h | h
    · refine ⟨(Int.fract a, Int.fract b), ⟨Int.fract_nonneg _, h, Int.fract_lt_one _, hcd⟩, ?_⟩
      simp [sortPair, fa, fb, uv.le]
    · refine ⟨(Int.fract b, Int.fract a),
        ⟨Int.fract_nonneg _, h, Int.fract_lt_one _, hcd.symm⟩, ?_⟩
      simp [sortPair, fa, fb, uv.le]
  refine finsum_mem_eq_of_bijOn (sortPair g) ⟨hmapsTo, hinj, hsurjOn⟩ fun st hst => ?_
  obtain ⟨s, t⟩ := st
  have hd : D.IsDouble (i, s) (i, t) := ⟨hst.2.2.2, D.not_sameParam_of_mem_taitPairs hst⟩
  refine if_congr ((hm s t hd).trans ?_) rfl rfl
  rcases le_total (Int.fract (g s)) (Int.fract (g t)) with h | h
  · simp only [sortPair, min_eq_left h, max_eq_right h]
    exact ⟨D'.marked_congr _ _ _ _ (same _ j _).symm (same _ j _).symm,
      D'.marked_congr _ _ _ _ (same _ j _) (same _ j _)⟩
  · simp only [sortPair, min_eq_right h, max_eq_left h]
    exact ⟨fun h' => D'.marked_symm _ _
        (D'.marked_congr _ _ _ _ (same _ j _).symm (same _ j _).symm h'),
      fun h' => D'.marked_congr _ _ _ _ (same _ j _) (same _ j _) (D'.marked_symm _ _ h')⟩

open PlaneDiagram (flipParam)

/-- The Tait number of a component does not depend on the directions. -/
theorem taitNumber_reverseComponents (r : Fin D.numComponents → Bool) (i : Fin D.numComponents) :
    (D.reverseComponents r).taitNumber i = D.taitNumber i := by
  refine taitNumber_congr (D.reverseComponents r) D (g := flipParam (r i)) (fun s t => ?_)
    (fun u => ⟨flipParam (r i) u, PlaneDiagram.flipParam_flipParam _ _⟩) (fun s t => Iff.rfl)
    fun s t h => ?_
  · cases r i
    · simp [flipParam]
    · simp only [flipParam, if_true]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by push_cast; linarith⟩
  · constructor
    · exact fun h' => h'.2.2 rfl
    · intro h'
      exact ⟨D.marked_double _ _ h', iff_of_true h' rfl⟩

/-- An isotopy of the surface keeps the Tait numbers. -/
theorem IsIsotopicVia.taitNumber_eq {D D' : MarkedDiagram I F}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} (h : IsIsotopicVia D D' e)
    (i : Fin D.numComponents) : D'.taitNumber (e i) = D.taitNumber i := by
  obtain ⟨ψ, χ, g, r, -, -, hinv, -, hcurve, hmark⟩ := h
  symm
  refine D.taitNumber_congr D' (g := fun t => flipParam (r i) ((g i).toFun t)) (fun s t => ?_)
    (fun u => ?_) (fun s t => ?_) fun s t hd => ?_
  · have key : (∃ k : ℤ, (g i).toFun t = (g i).toFun s + k) ↔ ∃ k : ℤ, t = s + k := by
      refine ⟨fun ⟨k, hk⟩ => ⟨k, (g i).strictMono.injective ?_⟩, fun ⟨k, hk⟩ => ⟨k, ?_⟩⟩
      · rw [hk, (g i).map_add_int]
      · rw [hk, (g i).map_add_int]
    rw [← key]
    cases r i
    · simp [flipParam]
    · simp only [flipParam, if_true]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by push_cast; linarith⟩
  · obtain ⟨t, ht⟩ := (g i).surjective (flipParam (r i) u)
    exact ⟨t, by simp [ht]⟩
  · rw [← hcurve, ← hcurve]
    exact ⟨fun h => by rw [h], fun h => by
      have := congrArg (fun x => χ (1, x)) h
      simpa [(hinv 1 _).1] using this⟩
  · rw [hmark (i, s) (i, t) hd]
    exact ⟨fun h => h.2 rfl, fun h => iff_of_true h rfl⟩

end MarkedDiagram

end Canon
