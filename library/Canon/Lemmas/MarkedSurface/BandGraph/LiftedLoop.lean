/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.LoopDeck
import Canon.Lemmas.MarkedSurface.ArcCurve.Lift
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.MarkedSurface.BandGraph.Loop

/-!
# The lift of a loop along a closed path of triangles

A curve that runs around a closed path of triangles, possibly crossing itself, lifts through a chain of lifted triangles,
the last being a translate of the first by the deck transformation of the curve.

## Main results

* `MarkedSurface.CrossingPath.exists_liftedChain`: the chain of a path.
* `MarkedSurface.CrossingPath.FollowsLoop.exists_isLoopDeck`: the deck transformation.
* `MarkedSurface.CrossingPath.RunsAround`: a parametrisation of an essential loop runs around.
-/

open Set Filter Topology Surface Surface.TriangleDisc FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}

/-- **The chain of lifted triangles of a path.** -/
theorem exists_liftedChain (c : CrossingPath R.triangulation.side d)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π) :
    ∃ cl : ℕ → Fin 3 → C, (∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i)) ∧
      ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
        cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩) := by
  suffices key : ∀ k ≤ d, ∃ cl : ℕ → Fin 3 → C,
      (∀ i (hi : i < d + 1), i ≤ k → L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i)) ∧
      ∀ i (hi : i < d), i < k → cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
        cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩) by
    obtain ⟨cl, h1, h2⟩ := key d le_rfl
    exact ⟨cl, fun i hi => h1 i hi (by omega), fun i hi => h2 i hi hi⟩
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨c₀, hc₀⟩ := exists_isLiftedFace hπ (c.face 0)
    exact ⟨fun _ => c₀, fun i hi hik => by
      obtain rfl := Nat.le_zero.1 hik
      exact hc₀, fun i hi hik => absurd hik (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨cl, hcl, hlink⟩ := ih (by omega)
    obtain ⟨c', hc', h0, h1⟩ := exists_adjacent_liftedFace hπ (c.exit_ne_entry ⟨k, hk⟩)
      ((c.side_exit ⟨k, hk⟩).trans (c.side_entry ⟨k, hk⟩).symm) (hcl k (by omega) le_rfl)
    refine ⟨Function.update cl (k + 1) c', fun i hi hik => ?_, fun i hi hik => ?_⟩
    · rcases eq_or_lt_of_le hik with rfl | h
      · rw [Function.update_self]
        exact hc'
      · rw [Function.update_of_ne h.ne]
        exact hcl i hi (by omega)
    · rw [Function.update_of_ne (show i ≠ k + 1 by omega)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hik) with rfl | h
      · rw [Function.update_self]
        exact ⟨h0, h1⟩
      · rw [Function.update_of_ne (show i + 1 ≠ k + 1 by omega)]
        exact hlink i hi h

/-- The point of the triangle with given coordinates. -/
noncomputable def facePoint (x : Fin 3 → ℝ) : idealTriangle := by
  classical
  exact if h : x ∈ idealTriangle then ⟨x, h⟩
    else ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- A point of the closed triangle on an open side is the point of that side. -/
theorem OnSide.eq_sideAt {k : Fin 3} {x : Fin 3 → ℝ} (h : OnSide k x)
    (hs : x 0 + x 1 + x 2 = 1) :
    0 < x (k + 1) ∧ x (k + 1) < 1 ∧ x = sideAt k (x (k + 1)) := by
  obtain ⟨h2, h0, h1⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · fin_cases k <;> simp at h0 h1 h2 ⊢ <;> linarith
  · funext i
    fin_cases k <;> fin_cases i <;> simp [sideAt] at h0 h1 h2 ⊢ <;> linarith

/-- A closed parametrisation of an essential loop runs around the closed path `c`. -/
def RunsAround (c : CrossingPath R.triangulation.side d) (ℓ : EssentialLoop (𝓡∂ 2) M) : Prop :=
  c.IsClosed ∧ ∃ ζ, ℓ.IsParametrisation ζ ∧ ∃ η, ζ.Homotopic η ∧ c.FollowsLoop η

/-- The periodic curve of a map of the circle. -/
noncomputable def loopCurve {X : Type*} (ζ : Circle → X) (s : ℝ) : X :=
  ζ (Circle.exp (2 * Real.pi * s))

/-- The periodic curve has period one. -/
theorem periodic_loopCurve {X : Type*} (ζ : Circle → X) : Function.Periodic (loopCurve ζ) 1 :=
  fun s => by simp [loopCurve, mul_add, Circle.exp_add]

/-- The periodic curve of a continuous map is continuous. -/
theorem continuous_loopCurve {X : Type*} [TopologicalSpace X] {ζ : Circle → X} (h : Continuous ζ) :
    Continuous (loopCurve ζ) :=
  h.comp (Circle.exp.continuous.comp (by fun_prop))

/-- The periodic curve of an injective map repeats itself only after whole periods. -/
theorem eq_add_int_of_loopCurve_eq {X : Type*} {ζ : Circle → X} (h : Function.Injective ζ)
    (s t : ℝ) (e : loopCurve ζ s = loopCurve ζ t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h e)
  exact ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩

/-- A loop that passes through the triangles of a closed path from its point at angle `0`
follows the path. -/
theorem followsLoop_of_passesThrough {c : CrossingPath R.triangulation.side d}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} {t : Fin (d + 2) → ℝ}
    {h : Fin (d + 1) → ℝ → Fin 3 → ℝ} (hcl : c.IsClosed)
    (hP : c.PassesThrough (fun s => (ζ (Circle.exp (2 * Real.pi * s))).1) t h)
    (hh : h 0 0 = h (Fin.last d) 1) (hpos : ∀ i, 0 < h 0 0 i) : c.FollowsLoop ζ :=
  ⟨hcl, 0, t, h, by simpa only [zero_add] using hP, hh, hpos⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] in
/-- A turn of the circle gives a homotopic loop. -/
theorem homotopic_turn (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (θ : ℝ) :
    ζ.Homotopic (ζ.comp (ContinuousMap.mulLeft (Circle.exp θ))) := by
  refine ⟨⟨⟨fun q => ζ (Circle.exp (q.1 * θ) * q.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact ζ.continuous.comp ((Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul continuous_snd)
  · simp
  · simp

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- A point of a representative of an essential loop is not marked. -/
theorem notMem_of_mem_representative {ℓ : EssentialLoop (𝓡∂ 2) M} {K : Set S}
    (h : ℓ.IsRepresentative K) {x : S} (hx : x ∈ K) : x ∉ (↑M : Set S) := by
  obtain ⟨⟨f, -, hf, hoff, -⟩, -⟩ := h
  obtain ⟨z, rfl⟩ : x ∈ range f := hf ▸ hx
  exact fun hm => (hoff z).1 hm

/-- A simple closed parametrisation of a representative that passes through the triangles of a
closed path shows that the loop runs around it. -/
theorem runsAround_of_curve {c : CrossingPath R.triangulation.side d}
    {ℓ : EssentialLoop (𝓡∂ 2) M}
    (H : c.IsClosed ∧ ∃ (g : ℝ → S) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
      c.PassesThrough g t h ∧ ℓ.IsRepresentative (g '' Icc 0 1) ∧ InjOn g (Ico 0 1) ∧
      g 0 = g 1 ∧ h 0 0 = h (Fin.last d) 1 ∧ ∀ i, 0 < h 0 0 i) : c.RunsAround ℓ := by
  obtain ⟨hcl, g, t, h, hP, hrep, hinj, h01, hh, hpos⟩ := H
  obtain ⟨hg, ht, ht0, htl, hhc, hin, hside⟩ := hP
  have hfr : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  let η : Circle → {x : S // x ∉ (↑M : Set S)} := fun z =>
    ⟨g (Int.fract (Complex.arg (z : ℂ) / (2 * Real.pi))),
      notMem_of_mem_representative hrep (mem_image_of_mem g (hfr _))⟩
  have hval : ∀ s : ℝ, (η (Circle.exp (2 * Real.pi * s))).1 = g (Int.fract s) := fun s => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * s)))
    refine congrArg g ?_
    rw [hk, show (2 * Real.pi * s + k * (2 * Real.pi)) / (2 * Real.pi) = s + k by field_simp,
      Int.fract_add_intCast]
  have heq : EqOn (fun s => (η (Circle.exp (2 * Real.pi * s))).1) g (Icc 0 1) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hval 1).trans (by rw [Int.fract_one, h01])
    · exact (hval s).trans (by rw [Int.fract_eq_self.2 ⟨hs.1, hlt⟩])
  have hη : Continuous η := by
    refine Continuous.subtype_mk ?_ _
    have hq : Topology.IsQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
      Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap.comp
        (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isQuotientMap
    rw [hq.continuous_iff]
    exact (hg.comp_fract'' h01).congr fun s => (hval s).symm
  have hr : range (fun z => (η z).1) = g '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem g (hfr _)
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, heq hs⟩
  refine ⟨hcl, ⟨η, hη⟩, ⟨fun z w e => ?_, by rwa [ContinuousMap.coe_mk, hr]⟩, ⟨η, hη⟩,
    ContinuousMap.Homotopic.refl _, followsLoop_of_passesThrough (h := h) hcl
      ⟨hg.congr heq, ht, ht0, htl, hhc, fun j s hs => ?_, hside⟩ hh hpos⟩
  · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (hinj
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (congrArg Subtype.val e))
    rw [← Circle.exp_arg z, ← Circle.exp_arg w]
    refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
    field_simp at hk
    linarith
  · obtain ⟨hx, hp, e⟩ := hin j s hs
    exact ⟨hx, hp, e.trans (heq ⟨ht0.symm.le.trans ((ht.monotone (Fin.zero_le _)).trans hs.1.le),
      (hs.2.le.trans (ht.monotone (Fin.le_last _))).trans htl.le⟩).symm⟩

variable [T2Space S]

/-- **The deck transformation of a followed closed path.**  The deck transformation of the
periodic curve of a followed closed loop translates the first lifted triangle of the path onto the
last. -/
theorem FollowsLoop.exists_isLoopDeck {c : CrossingPath R.triangulation.side d}
    {ζ η₀ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hc : c.FollowsLoop η₀)
    (hom₀ : ζ.Homotopic η₀)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π) :
    ∃ (g : G) (cl : ℕ → Fin 3 → C), IsLoopDeck p (loopCurve ζ) g ∧
      (∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i)) ∧
      (∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
        cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩)) ∧
      ∀ k, cl d k = g • cl 0 k := by
  classical
  obtain ⟨⟨-, hclosed, -⟩, θ, t, h, hpass, hh01, hh0⟩ := hc
  obtain ⟨η, hom, hη⟩ : ∃ η : C(Circle, {x : S // x ∉ (↑M : Set S)}), ζ.Homotopic η ∧
      (fun s => (η (Circle.exp (2 * Real.pi * s))).1) =
        fun s => (η₀ (Circle.exp (θ + 2 * Real.pi * s))).1 :=
    ⟨_, hom₀.trans (homotopic_turn η₀ θ), funext fun s => by simp [Circle.exp_add]⟩
  rw [← hη] at hpass
  set γ : ℝ → S := fun s => (loopCurve η s).1
  replace hpass : c.PassesThrough γ t h := hpass
  have hγ01 : γ 0 = γ 1 := by simp [γ, loopCurve]
  obtain ⟨hγ, ht, ht0, htl, hh, hin, hside⟩ := hpass
  obtain ⟨cl, hcl, hlink⟩ := c.exists_liftedChain (L := L) hπ
  choose LF hLF hLFp hLFt using fun j : Fin (d + 1) => (hcl j j.2).exists_lift hL
  -- the translation of the first lifted triangle onto the last
  obtain ⟨g, hg⟩ : ∃ g : G, ∀ k, cl d k = g • cl 0 k := by
    obtain ⟨ha, hb⟩ := hcl 0 (by omega) 0
    obtain ⟨ha', hb'⟩ := hcl d (by omega) 0
    obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ ha ha').1 (hb.trans (Eq.trans
      (congrArg (fun f => (f, (0 : Fin 3))) (show c.face ⟨0, by omega⟩ = c.face ⟨d, by omega⟩ from
        hclosed)) hb'.symm))
    refine ⟨g, fun k => ?_⟩
    fin_cases k
    exacts [(congrArg Prod.fst hg).symm, (congrArg (fun q => q.2.1) hg).symm,
      (congrArg (fun q => q.2.2) hg).symm]
  have hlast : ∀ z, LF (Fin.last d) z = g • LF 0 z := by
    obtain ⟨k, hk⟩ := L.exists_smul_eq_lift (hLF 0) (hLF (Fin.last d)) fun z => by
      rw [hLFp, hLFp]
      exact congrArg
        (fun f => (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _)
          |>.faceMap f z) hclosed
    have := L.isFareyAction
    have hk' : ∀ i, k • cl 0 i = cl d i := fun i => by
      have := neBot_comap_coord i
      exact L.eq_of_tendsto_cusp ((L.tendsto_smul_cusp k (hLFt 0 i)).congr hk)
        (hLFt (Fin.last d) i)
    have : g⁻¹ * k = 1 := IsFareyAction.eq_one_of_smul_eq (g⁻¹ * k) _ _
      ((hcl 0 (by omega)).ne 0) (by rw [mul_smul, hk', hg, inv_smul_smul])
      (by rw [mul_smul, hk', hg, inv_smul_smul])
    intro z
    rw [← hk z, ← inv_mul_eq_one.1 this]
  -- the pieces in the closed triangle
  have hmem : ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      (∀ i, 0 ≤ h j s i) ∧ h j s 0 + h j s 1 + h j s 2 = 1 := by
    intro j s hs
    have hlt : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hK : _root_.IsClosed {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    rw [← closure_Ioo hlt.ne] at hs
    refine closure_minimal ?_ hK (((hh j).mono (by rw [closure_Ioo hlt.ne])).image_closure
      ⟨s, hs, rfl⟩)
    rintro _ ⟨s', hs', rfl⟩
    obtain ⟨hx, -, -⟩ := hin j s' hs'
    exact ⟨hx.1.1, by rw [← Fin.sum_univ_three]; exact hx.1.2⟩
  have hfp : ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ), h j s ∈ idealTriangle := by
    intro j s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · induction j using Fin.cases with
      | zero =>
        refine ⟨⟨(hmem _ _ hs).1, by rw [Fin.sum_univ_three]; exact (hmem _ _ hs).2⟩, fun i => ?_⟩
        have := (hmem _ _ hs).2
        rw [Fin.castSucc_zero, ht0] at this ⊢
        have e1 := hh0 (i + 1)
        have e2 := hh0 (i + 2)
        fin_cases i <;> simp at e1 e2 ⊢ <;> linarith
      | succ j =>
        obtain ⟨u0, u1, hu⟩ := (hside j).2.eq_sideAt (hmem _ _ hs).2
        rw [hu]
        exact sideAt_mem _ u0 u1
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · induction j using Fin.lastCases with
      | last =>
        refine ⟨⟨(hmem _ _ hs).1, by rw [Fin.sum_univ_three]; exact (hmem _ _ hs).2⟩, fun i => ?_⟩
        have := (hmem _ _ hs).2
        rw [Fin.succ_last, htl] at this ⊢
        rw [hh01] at hh0
        have e1 := hh0 (i + 1)
        have e2 := hh0 (i + 2)
        fin_cases i <;> simp at e1 e2 ⊢ <;> linarith
      | cast j =>
        obtain ⟨u0, u1, hu⟩ := (hside j).1.eq_sideAt (hmem _ _ hs).2
        rw [hu]
        exact sideAt_mem _ u0 u1
    exact (hin j s ⟨h1, h2⟩).1
  have hcont : ∀ j, ContinuousOn (fun s => facePoint (h j s)) (Icc (t j.castSucc) (t j.succ)) :=
    fun j => Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((hh j).congr fun s hs => by
      simp [facePoint, hfp j s hs])
  have hover : ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      (p (LF j (facePoint (h j s)))).1 = γ s := by
    intro j
    have hlt : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc 0 1 :=
      Icc_subset_Icc (ht0 ▸ ht.monotone (Fin.zero_le _)) (htl ▸ ht.monotone (Fin.le_last _))
    have hcp : Continuous fun z => (p (LF j z)).1 :=
      continuous_subtype_val.comp
        (L.isQuotientCoveringMap.isCoveringMap.continuous.comp (hLF j))
    refine EqOn.of_subset_closure (fun s hs => ?_) (hcp.comp_continuousOn (hcont j))
      (hγ.mono hsub) Ioo_subset_Icc_self (closure_Ioo hlt.ne).ge
    obtain ⟨hx, -, e⟩ := hin j s hs
    rw [← e, show facePoint (h j s) = ⟨h j s, hx⟩ by simp [facePoint, hx], hLFp]
  -- consecutive pieces meet in the cover
  have hjoin : ∀ j : Fin d, LF j.castSucc (facePoint (h j.castSucc (t j.castSucc.succ))) =
      LF j.succ (facePoint (h j.succ (t j.succ.castSucc))) := by
    intro j
    obtain ⟨hl, hl'⟩ := hlink j j.2
    have ha : t j.castSucc.succ ∈ Icc (t j.castSucc.castSucc) (t j.castSucc.succ) :=
      right_mem_Icc.2 (ht.monotone Fin.castSucc_lt_succ.le)
    have hb : t j.succ.castSucc ∈ Icc (t j.succ.castSucc) (t j.succ.succ) :=
      left_mem_Icc.2 (ht.monotone Fin.castSucc_lt_succ.le)
    obtain ⟨u0, u1, hu⟩ := (hside j).1.eq_sideAt (hmem _ _ ha).2
    obtain ⟨v0, v1, hv⟩ := (hside j).2.eq_sideAt (hmem _ _ hb).2
    set u := h j.castSucc (t j.castSucc.succ) (c.exit j + 1)
    set v := h j.succ (t j.succ.castSucc) (c.entry j + 1)
    have eu : facePoint (h j.castSucc (t j.castSucc.succ)) =
        FareySet.sideArc (c.exit j) ⟨u, u0, u1⟩ := by
      rw [hu]; simp [facePoint, sideAt_mem _ u0 u1, FareySet.sideArc]
    have ev : facePoint (h j.succ (t j.succ.castSucc)) =
        FareySet.sideArc (c.entry j) ⟨v, v0, v1⟩ := by
      rw [hv]; simp [facePoint, sideAt_mem _ v0 v1, FareySet.sideArc]
    have heq := (hover _ _ ha).trans
      ((congrArg γ (congrArg t (Fin.castSucc_succ j).symm)).trans (hover _ _ hb).symm)
    rw [eu, ev, hLFp, hLFp] at heq
    have hvu : v = 1 - u := by
      rcases (discMap_sideArc_eq_iff (M := (↑M : Set S)) u0 u1 v0 v1).1
          ((discMap_sideArc (M := (↑M : Set S)) (T := R.triangulation) _ _ u0 u1).trans
            (heq.trans (discMap_sideArc (M := (↑M : Set S)) (T := R.triangulation) _ _ v0 v1).symm))
        with ⟨e, -⟩ | ⟨-, -, e⟩
      · exact absurd e (c.exit_ne_entry j)
      · exact e
    rw [eu, ev, lift_sideArc_eq (c.exit_ne_entry j)
      ((c.side_exit j).trans (c.side_entry j).symm) (hcl _ j.castSucc.2) hl hl' (hLF j.castSucc)
      (hLF j.succ) (hLFp _) (hLFp _) (hLFt _) (hLFt _)]
    congr 2
    exact Subtype.ext hvu.symm
  -- the lift of the whole curve
  have hκ : ∀ j : Fin (d + 1), ∃ κ : ℝ → E, ContinuousOn κ (Icc 0 (t j.succ)) ∧
      (∀ s ∈ Icc 0 (t j.succ), (p (κ s)).1 = γ s) ∧ κ 0 = LF 0 (facePoint (h 0 0)) ∧
      κ (t j.succ) = LF j (facePoint (h j (t j.succ))) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have e : t (0 : Fin (d + 1)).castSucc = 0 := by rw [Fin.castSucc_zero, ht0]
      refine ⟨fun s => LF 0 (facePoint (h 0 s)), ?_, fun s hs => ?_, rfl, rfl⟩
      · rw [← e]
        exact (hLF 0).comp_continuousOn (hcont 0)
      · rw [← e] at hs
        exact hover 0 s hs
    | succ j ih =>
      obtain ⟨κ, hκc, hκp, hκ0, hκ1⟩ := ih
      have hm : t j.castSucc.succ = t j.succ.castSucc := congrArg t (Fin.castSucc_succ j).symm
      have h0m : (0 : ℝ) ≤ t j.succ.castSucc := ht0 ▸ ht.monotone (Fin.zero_le _)
      have hm1 : t j.succ.castSucc < t j.succ.succ := ht Fin.castSucc_lt_succ
      rw [hm] at hκc hκp hκ1
      let κ' : ℝ → E := fun s =>
        if s ≤ t j.succ.castSucc then κ s else LF j.succ (facePoint (h j.succ s))
      have e1 : EqOn κ' κ (Icc 0 (t j.succ.castSucc)) := fun s hs => if_pos hs.2
      have e2 : EqOn κ' (fun s => LF j.succ (facePoint (h j.succ s)))
          (Icc (t j.succ.castSucc) (t j.succ.succ)) := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · exact (if_pos le_rfl).trans (hκ1.trans (hm ▸ hjoin j))
        · exact if_neg hlt.not_ge
      refine ⟨κ', ?_, fun s hs => ?_, (if_pos h0m).trans hκ0, e2 (right_mem_Icc.2 hm1.le)⟩
      · rw [← Icc_union_Icc_eq_Icc h0m hm1.le]
        exact (hκc.congr e1).union_of_isClosed
          (((hLF _).comp_continuousOn (hcont _)).congr e2) isClosed_Icc isClosed_Icc
      · rcases le_total s (t j.succ.castSucc) with hle | hle
        · rw [e1 ⟨hs.1, hle⟩]
          exact hκp s ⟨hs.1, hle⟩
        · rw [e2 ⟨hle, hs.2⟩]
          exact hover _ s ⟨hle, hs.2⟩
  obtain ⟨κ, hκc, hκp, hκ0, hκ1⟩ := hκ (Fin.last d)
  rw [Fin.succ_last, htl] at hκc hκp hκ1
  rw [← hh01, hlast, ← hκ0] at hκ1
  -- the periodic parametrisation
  let f : ℝ → {x : S // x ∉ (↑M : Set S)} := (fun s => p (κ s)) ∘ Int.fract
  have hfval : ∀ s, (f s).1 = γ (Int.fract s) := fun s =>
    hκp _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hpc : Continuous p := L.isQuotientCoveringMap.isCoveringMap.continuous
  have hfc : Continuous f := (hpc.comp_continuousOn hκc).comp_fract'' (by
    simp only [Function.comp_apply]
    rw [hκ1, L.isQuotientCoveringMap.map_smul])
  have hper : Function.Periodic f 1 := fun s => congrArg (fun r => p (κ r)) (Int.fract_add_one s)
  have hdeck : IsLoopDeck p f g := by
    obtain ⟨g', K, hK, hKp, hKg⟩ := L.exists_isLoopDeck hfc hper
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
    obtain ⟨k, hk⟩ := L.exists_smul_eq_lift (L := fun s : Icc (0 : ℝ) 1 => κ s)
      (L' := fun s : Icc (0 : ℝ) 1 => K s) (hκc.domRestrict) (hK.comp continuous_subtype_val)
      fun s => by
        rw [hKp]
        refine Subtype.ext ((hκp _ s.2).trans ?_)
        rw [hfval]
        rcases eq_or_lt_of_le s.2.2 with e | e
        · rw [e, Int.fract_one, hγ01]
        · rw [Int.fract_eq_self.2 ⟨s.2.1, e⟩]
    have := L.isQuotientCoveringMap.isCancelSMul
    have := L.isQuotientCoveringMap.toContinuousConstSMul
    have h0 : k • κ 0 = K 0 := hk ⟨0, left_mem_Icc.2 zero_le_one⟩
    have h1 : k • κ 1 = K 1 := hk ⟨1, right_mem_Icc.2 zero_le_one⟩
    have hg' : g' * k = k * g := IsCancelSMul.right_cancel _ _ (κ 0) (by
      rw [mul_smul, mul_smul, h0, ← hκ1, h1, ← hKg 0, zero_add])
    refine ⟨fun s => k⁻¹ • K s, hK.const_smul _,
      fun s => by rw [L.isQuotientCoveringMap.map_smul, hKp], fun s => ?_⟩
    simp only
    rw [hKg, ← mul_smul, ← mul_smul, show k⁻¹ * g' = g * k⁻¹ by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, hg', inv_mul_cancel_left]]
  have hf : f = loopCurve η := funext fun s => Subtype.ext ((hfval s).trans
    (congrArg Subtype.val (show loopCurve η (Int.fract s) = loopCurve η s by
      rw [← Int.self_sub_floor]
      simpa using (periodic_loopCurve η).sub_int_mul_eq ⌊s⌋ (x := s))))
  -- the homotopy carries the deck transformation to the given loop
  obtain ⟨F⟩ := hom
  let H : ℝ × ℝ → {x : S // x ∉ (↑M : Set S)} := fun q =>
    F (projIcc 0 1 zero_le_one q.2, Circle.exp (2 * Real.pi * q.1))
  have hH : Continuous H := F.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)))
  obtain ⟨g₀, hg₀⟩ := L.exists_isLoopDeck_homotopy hH fun u v => by
    simp [H, mul_add, Circle.exp_add]
  have h0 : (fun u => H (u, 0)) = loopCurve ζ := funext fun u => by simp [H, loopCurve]
  have h1 : (fun u => H (u, 1)) = loopCurve η := funext fun u => by simp [H, loopCurve]
  obtain ⟨k, hk⟩ := L.exists_eq_conj (h1 ▸ hg₀ 1) (hf ▸ hdeck)
  refine ⟨g₀, fun i j => k⁻¹ • cl i j, h0 ▸ hg₀ 0, fun i hi j => ?_, fun i hi => ?_, fun j => ?_⟩
  · obtain ⟨hj, hj'⟩ := hcl i hi j
    have := L.isFareyAction
    exact ⟨isCorner_smul L.label_smul _ hj, ((hπ.eq_iff _ _ _ _ _ _ hj
      (isCorner_smul L.label_smul _ hj)).2 ⟨k⁻¹, rfl⟩).symm.trans hj'⟩
  · exact ⟨congrArg (k⁻¹ • ·) (hlink i hi).1, congrArg (k⁻¹ • ·) (hlink i hi).2⟩
  · show k⁻¹ • cl d j = g₀ • k⁻¹ • cl 0 j
    rw [hg, hk, ← mul_smul, ← mul_smul]
    congr 1
    group

/-- **The deck transformation of a closed path of an essential loop.**  An injective periodic
parametrisation of the loop has a deck transformation that translates the first lifted triangle
of the path onto the last. -/
theorem RunsAround.exists_isLoopDeck {c : CrossingPath R.triangulation.side d}
    {ℓ : EssentialLoop (𝓡∂ 2) M} (hc : c.RunsAround ℓ)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π) :
    ∃ (f : ℝ → {x : S // x ∉ (↑M : Set S)}) (g : G) (cl : ℕ → Fin 3 → C),
      Continuous f ∧ Function.Periodic f 1 ∧
      (∀ s t, f s = f t → ∃ k : ℤ, t = s + k) ∧
      ℓ.IsRepresentative (range fun s => (f s).1) ∧ IsLoopDeck p f g ∧
      (∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i)) ∧
      (∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
        cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩)) ∧
      ∀ k, cl d k = g • cl 0 k := by
  obtain ⟨-, ζ, ⟨hinj, hrep⟩, η, hom, hc⟩ := hc
  obtain ⟨g, cl, hdeck, h⟩ := hc.exists_isLoopDeck hom hπ hL
  refine ⟨_, g, cl, continuous_loopCurve ζ.continuous, periodic_loopCurve ζ,
    eq_add_int_of_loopCurve_eq hinj, ?_, hdeck, h⟩
  convert hrep using 1
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
    simp [loopCurve, mul_div_cancel₀, Real.pi_ne_zero, Circle.exp_arg]

end MarkedSurface.CrossingPath
