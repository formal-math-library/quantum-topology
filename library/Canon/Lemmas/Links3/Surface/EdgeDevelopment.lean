/-
The words in which a closed curve crosses the edges of an ideal triangulation.
-/
import Canon.Lemmas.Links3.GroupTheory.LetterCount
import Canon.Lemmas.Links3.Surface.EdgeCollar
import Canon.Lemmas.Links3.Topology.TwoSetCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Developments of closed curves on a triangulated surface

Glue the open faces and the collars of the edges of an ideal triangulation by the generators of the
free group on the sides of the faces.  Along a closed curve, and along a homotopy of closed curves,
this has a solution, a *development*.  Its monodromy is the same for homotopic curves.  It is read
off from the sides by which the curve enters and leaves the faces.

## Main definitions and results

* `Published3.NormalPosition.IsDevelopment`: developments of a closed curve.
* `Published3.NormalPosition.exists_isDevelopment`: homotopic closed curves have developments with
  the same monodromy.
* `Published3.NormalPosition.IsDevelopment.exists_letterCount_le`: a closed curve crosses an edge at
  least half as often as some conjugate of its monodromy has letters from this edge.
-/

open Surface Set Filter Topology

namespace Published3.NormalPosition

/-- A distance that vanishes near the points off `D` and is at most one near those of `D` grows by
at most two at each point of `D`. -/
theorem le_two_mul_ncard {d : ℝ → ℝ → ℕ} (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {D : Set ℝ} (h₀ : ∀ t ∉ D, ∀ᶠ u in 𝓝 t, d u t = 0)
    (h₁ : ∀ t ∈ D, ∀ᶠ u in 𝓝 t, d u t ≤ 1) {u v : ℝ} (huv : u ≤ v) (hu : u ∉ D) (hv : v ∉ D)
    (hfin : (D ∩ Icc u v).Finite) : d u v ≤ 2 * (D ∩ Icc u v).ncard := by
  have hzero : ∀ {x y : ℝ}, x ≤ y → D ∩ Icc x y = ∅ → d x y = 0 := by
    intro x y hxy he
    refine isPreconnected_Icc.induction₂ (s := Icc x y) (fun p q => d p q = 0) (fun p hp => ?_)
      (fun p q r _ _ _ h h' => ?_) (fun p q _ _ h => (hsymm q p).trans h) (left_mem_Icc.2 hxy)
      (right_mem_Icc.2 hxy)
    · refine nhdsWithin_le_nhds ((h₀ p fun hpD => ?_).mono fun q hq => (hsymm p q).trans hq)
      exact (he ▸ ⟨hpD, hp⟩ : p ∈ (∅ : Set ℝ))
    · have := htri p q r
      omega
  induction hn : (D ∩ Icc u v).ncard generalizing u with
  | zero => exact (hzero huv ((ncard_eq_zero hfin).1 hn)).le
  | succ n ih =>
    obtain ⟨p, hp, hmin⟩ := hfin.isCompact.exists_isLeast
      (nonempty_of_ncard_ne_zero (by omega))
    have hup : u < p := hp.2.1.lt_of_ne fun h => hu (h ▸ hp.1)
    have hpv : p < v := hp.2.2.lt_of_ne fun h => hv (h ▸ hp.1)
    have hcl : IsClosed ((D ∩ Icc u v) \ {p}) := hfin.sdiff.isClosed
    have hev : ∀ᶠ x in 𝓝 p, d x p ≤ 1 ∧ x ∉ (D ∩ Icc u v) \ {p} ∧ u < x ∧ x < v := by
      filter_upwards [h₁ p hp.1, hcl.isOpen_compl.mem_nhds fun h => h.2 rfl, lt_mem_nhds hup,
        gt_mem_nhds hpv] with x a b c d using ⟨a, b, c, d⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hl := hball (y := p - ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hr := hball (y := p + ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hrD : p + ε / 2 ∉ D := fun h =>
      hr.2.1 ⟨⟨h, hr.2.2.1.le, hr.2.2.2.le⟩, fun h => by
        have := mem_singleton_iff.1 h
        linarith⟩
    have hset : D ∩ Icc (p + ε / 2) v = (D ∩ Icc u v) \ {p} := by
      ext x
      constructor
      · rintro ⟨hx, hx1, hx2⟩
        exact ⟨⟨hx, by linarith, hx2⟩, fun h => by
          have := mem_singleton_iff.1 h
          linarith⟩
      · rintro ⟨hx, hxp⟩
        have h1 := hmin hx
        refine ⟨hx.1, ?_, hx.2.2⟩
        by_contra! h2
        exact (hball (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2.1
          ⟨hx, hxp⟩
    have h2 := ih hr.2.2.2.le hrD (hset ▸ hfin.sdiff)
      (by rw [hset, ncard_sdiff_singleton_of_mem hp, hn]; rfl)
    have h3 : d u (p - ε / 2) = 0 := hzero hl.2.2.1.le (by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx1, hx2⟩
      have := hmin ⟨hx, hx1, by linarith⟩
      linarith)
    have h4 := htri u (p - ε / 2) v
    have h5 := htri (p - ε / 2) p v
    have h6 := htri p (p + ε / 2) v
    have h7 := hsymm p (p + ε / 2)
    omega

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The functions `a`, on the open faces, and `b`, on the collars of the edges, are a *development*
of the closed curve `c` of period one with the monodromy `τ`: they are locally constant, they differ
by the generator of a side on the half collar of this side, and they change by `τ` in a period. -/
structure IsDevelopment (c : ℝ → S) (a b : ℝ → FreeGroup (F × Fin 3))
    (τ : FreeGroup (F × Fin 3)) : Prop where
  face : ∀ t, c t ∈ openFaces T → ∀ᶠ u in 𝓝 t, a u = a t
  collar : ∀ t e, c t ∈ collar T e → ∀ᶠ u in 𝓝 t, b u = b t
  side : ∀ t p, c t ∈ halfCollar T p → b t = FreeGroup.of p * a t
  face_add : ∀ t, c t ∈ openFaces T → a (t + 1) = a t * τ
  collar_add : ∀ t e, c t ∈ NormalPosition.collar T e → b (t + 1) = b t * τ

variable {T}

/-- **Homotopic closed curves have developments with the same monodromy.** -/
theorem exists_isDevelopment {H : ℝ × ℝ → S} (hH : Continuous H)
    (hper : ∀ s t, H (s, t + 1) = H (s, t)) :
    ∃ (τ : FreeGroup (F × Fin 3)) (a b : ℝ × ℝ → FreeGroup (F × Fin 3)), ∀ s,
      IsDevelopment T (fun t => H (s, t)) (fun t => a (s, t)) (fun t => b (s, t)) τ := by
  classical
  let φ : S → FreeGroup (F × Fin 3) := fun x =>
    if h : ∃ p, x ∈ halfCollar T p then FreeGroup.of h.choose else 1
  have hφ : ∀ p, ∀ x ∈ halfCollar T p, φ x = FreeGroup.of p := fun p x hx => by
    have h : ∃ p, x ∈ halfCollar T p := ⟨p, hx⟩
    simp only [φ, dif_pos h, eq_of_mem_halfCollar h.choose_spec hx]
  have hφ' : ∀ x ∈ openFaces T, x ∈ ⋃ e, collar T e → ∀ᶠ y in 𝓝 x, φ y = φ x := fun x hx hx' => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hx'
    obtain ⟨p, -, hp⟩ := exists_mem_halfCollar hx he
    filter_upwards [(isOpen_halfCollar p).mem_nhds hp] with y hy
    rw [hφ p y hy, hφ p x hp]
  have hopen : IsOpen (⋃ e, collar T e) := isOpen_iUnion isOpen_collar
  obtain ⟨a, b, ha, hb, hab⟩ := exists_eventually_eq_of_cover (φ := φ ∘ H)
    (isOpen_openFaces.preimage hH) (hopen.preimage hH)
    (fun z => (mem_openFaces_or_mem_edgeSet T (H z)).imp_right fun ⟨e, he⟩ =>
      mem_iUnion.2 ⟨e, edgeSet_subset_collar e he⟩)
    fun z hz hz' => hH.continuousAt.eventually (hφ' _ hz hz')
  have hU : ∀ {z : ℝ × ℝ}, H z ∈ ⋃ e, collar T e → ∀ p, H z ∈ halfCollar T p →
      b z = FreeGroup.of p * a z := fun {z} hz p hp => by
    rw [← hφ p _ hp]
    exact hab z (halfCollar_subset_openFaces p hp) hz
  let next : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + 1)
  have hnext : Continuous next := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hHn : ∀ z, H (next z) = H z := fun z => hper z.1 z.2
  -- the change in one period
  let τ : ℝ × ℝ → FreeGroup (F × Fin 3) := fun z =>
    if H z ∈ openFaces T then (a z)⁻¹ * a (next z) else (b z)⁻¹ * b (next z)
  have hτ : ∀ z, H z ∈ ⋃ e, collar T e → τ z = (b z)⁻¹ * b (next z) := fun z hz => by
    by_cases h : H z ∈ openFaces T
    · have h1 : b z = φ (H z) * a z := hab z h hz
      have h2 : b (next z) = φ (H (next z)) * a (next z) :=
        hab (next z) (show H (next z) ∈ openFaces T by rwa [hHn])
          (show H (next z) ∈ ⋃ e, collar T e by rwa [hHn])
      rw [hHn] at h2
      simp only [τ, if_pos h, h1, h2]
      group
    · simp only [τ, if_neg h]
  have hconst : IsLocallyConstant τ := by
    refine (IsLocallyConstant.iff_eventually_eq τ).2 fun z => ?_
    by_cases h : H z ∈ openFaces T
    · filter_upwards [ha z h, hnext.continuousAt.eventually (ha (next z)
        (show H (next z) ∈ openFaces T by rwa [hHn])), (isOpen_openFaces.preimage hH).mem_nhds h]
        with w h1 h2 h3
      simp only [τ, if_pos h, if_pos (show H w ∈ openFaces T from h3), h1, h2]
    · have hz : H z ∈ ⋃ e, collar T e := by
        obtain ⟨e, he⟩ := (mem_openFaces_or_mem_edgeSet T (H z)).resolve_left h
        exact mem_iUnion.2 ⟨e, edgeSet_subset_collar e he⟩
      filter_upwards [hb z hz, hnext.continuousAt.eventually (hb (next z)
        (show H (next z) ∈ ⋃ e, collar T e by rwa [hHn])), (hopen.preimage hH).mem_nhds hz]
        with w h1 h2 h3
      rw [hτ w h3, hτ z hz, h1, h2]
  have hτ0 : ∀ z, τ z = τ 0 := fun z => hconst.apply_eq_of_preconnectedSpace z 0
  refine ⟨τ 0, a, b, fun s => ⟨fun t ht => ?_, fun t e ht => ?_, fun t p ht => ?_, fun t ht => ?_,
    fun t e ht => ?_⟩⟩
  · exact (Continuous.prodMk_right s).continuousAt.eventually (ha (s, t) ht)
  · exact (Continuous.prodMk_right s).continuousAt.eventually (hb (s, t) (mem_iUnion.2 ⟨e, ht⟩))
  · exact hU (mem_iUnion.2 ⟨_, halfCollar_subset_collar p ht⟩) p ht
  · rw [← hτ0 (s, t)]
    simp only [τ, if_pos ht, next]
    group
  · rw [← hτ0 (s, t), hτ (s, t) (mem_iUnion.2 ⟨e, ht⟩)]
    simp only [next]
    group

variable {c : ℝ → S} {a b : ℝ → FreeGroup (F × Fin 3)} {τ : FreeGroup (F × Fin 3)}

open Classical in
/-- **A closed curve crosses an edge at least as often as its monodromy.**  If a closed curve meets
an edge at finitely many times in a period, then some conjugate of its monodromy has at most twice
as many letters from the sides on this edge. -/
theorem IsDevelopment.exists_letterCount_le (h : IsDevelopment T c a b τ) (hc : Continuous c)
    (hper : ∀ t, c (t + 1) = c t) (e : E) {t₀ : ℝ} (h₀ : c t₀ ∉ T.edgeSet e)
    (hfin : (c ⁻¹' T.edgeSet e ∩ Icc t₀ (t₀ + 1)).Finite) :
    ∃ g, letterCount (fun p : F × Fin 3 => T.side p.1 p.2 = e) (g * τ * g⁻¹) ≤
      2 * (c ⁻¹' T.edgeSet e ∩ Icc t₀ (t₀ + 1)).ncard := by
  let P : F × Fin 3 → Prop := fun p => T.side p.1 p.2 = e
  let g : ℝ → FreeGroup (F × Fin 3) := fun t => if c t ∈ openFaces T then a t else b t
  let d : ℝ → ℝ → ℕ := fun x y => letterCount P (g x * (g y)⁻¹)
  have hg : ∀ t, g (t + 1) = g t * τ := fun t => by
    by_cases ht : c t ∈ openFaces T
    · simp only [g, hper, if_pos ht, h.face_add t ht]
    · obtain ⟨e', he'⟩ := (mem_openFaces_or_mem_edgeSet T (c t)).resolve_left ht
      simp only [g, hper, if_neg ht, h.collar_add t e' (edgeSet_subset_collar e' he')]
  -- near a point on an edge
  have hnear : ∀ t e', c t ∈ T.edgeSet e' → ∀ᶠ u in 𝓝 t, d u t ≤ if e' = e then 1 else 0 := by
    intro t e' ht
    have hgt : g t = b t := if_neg (notMem_openFaces ht)
    filter_upwards [h.collar t e' (edgeSet_subset_collar e' ht),
      hc.continuousAt.eventually ((isOpen_collar e').mem_nhds (edgeSet_subset_collar e' ht))]
      with u hu hu'
    by_cases hf : c u ∈ openFaces T
    · obtain ⟨p, hp, hpu⟩ := exists_mem_halfCollar hf hu'
      have h1 : g u * (g t)⁻¹ = (FreeGroup.of p)⁻¹ := by
        have h2 := h.side u p hpu
        simp only [g, if_pos hf]
        rw [if_neg (notMem_openFaces ht), ← hu, h2]
        group
      simp only [d, h1, letterCount_inv, letterCount_of, P, hp]
      exact le_rfl
    · have h1 : g u * (g t)⁻¹ = 1 := by
        simp only [g, if_neg hf, if_neg (notMem_openFaces ht), hu, mul_inv_cancel]
      simp only [d, h1, letterCount_one]
      exact Nat.zero_le _
  have hsymm : ∀ x y, d x y = d y x := fun x y => by
    simp only [d]
    rw [← letterCount_inv, mul_inv_rev, inv_inv]
  refine ⟨g t₀, ?_⟩
  have h1 : letterCount P (g t₀ * τ * (g t₀)⁻¹) = d t₀ (t₀ + 1) := by rw [hsymm, ← hg]
  rw [h1]
  refine le_two_mul_ncard hsymm (fun x y z => ?_) (fun t ht => ?_) (fun t ht => ?_) (by linarith)
    h₀ (by rwa [mem_preimage, hper]) hfin
  · have h2 : g x * (g z)⁻¹ = g x * (g y)⁻¹ * (g y * (g z)⁻¹) := by group
    simp only [d]
    rw [h2]
    exact letterCount_mul_le _ _
  · rcases mem_openFaces_or_mem_edgeSet T (c t) with hf | ⟨e', he'⟩
    · filter_upwards [h.face t hf, hc.continuousAt.eventually (isOpen_openFaces.mem_nhds hf)]
        with u hu (hu' : c u ∈ openFaces T)
      simp only [d, g, if_pos hf, if_pos hu', hu, mul_inv_cancel, letterCount_one]
    · filter_upwards [hnear t e' he'] with u hu
      rwa [if_neg fun h : e' = e => ht (h ▸ he'), Nat.le_zero] at hu
  · filter_upwards [hnear t e ht] with u hu
    rwa [if_pos rfl] at hu

end Published3.NormalPosition
