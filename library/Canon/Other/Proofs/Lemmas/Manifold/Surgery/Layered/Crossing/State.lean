import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Graphs

/-!
# Stages of a slide of one letter over the next

Between the layered links before and after a slide of a letter over the next one, the core of the
lower letter follows, near each crossing, its own shift along the upper band and its own height,
and is framed along that band there. Smooth families of such stages give isotopic links.

## Main definitions

* `SignedBand.Crossings.Stage`: the data of a stage;
* `LayerCollar.stageLink`: its framed link.

## Main results

* `LayerCollar.isIsotopic_stageLink`: families of stages give isotopic links.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace SignedBand.Crossings

variable {a b : SignedBand F}

/-- At each crossing a shift along the crossed band, integral beyond height one, and a height
relative to that band, `-1` beyond height one; and how the crossed band is started and framed. -/
structure Stage (C : Crossings a b) where
  /-- The shift along the crossed band. -/
  shift : Fin C.num → ℝ → ℝ
  /-- The height relative to the crossed band. -/
  height : Fin C.num → ℝ → ℝ
  contDiff_shift : ∀ l, ContDiff ℝ ∞ (shift l)
  contDiff_height : ∀ l, ContDiff ℝ ∞ (height l)
  of_out : ∀ l p, 1 < |p| → height l p = -1 ∧ ∃ m : ℤ, shift l p = m
  height_mem : ∀ l p, height l p ∈ Ico (-1 : ℝ) 1
  height_zero_ne : ∀ l, height l 0 ≠ 0
  apart : ∀ l l' p (m : ℤ), l ≠ l' →
    C.place l' + (b.sign : ℤ) * shift l' p = C.place l + (b.sign : ℤ) * shift l p + m →
      height l p ≠ height l' p
  /-- Where the crossed band starts. -/
  offset : ℝ
  /-- The angle of its framing. -/
  angle : ℝ → ℝ
  contDiff_angle : ContDiff ℝ ∞ angle
  angle_add_one : ∀ t, angle (t + 1) = angle t - (b.sign : ℤ)
  /-- The length of its framing. -/
  size : ℝ
  size_pos : 0 < size

variable {C : Crossings a b} (S : C.Stage) (c : LayerCollar F) (k : ℕ)

/-- The core of the lower letter at level `k`, moved near the crossings. -/
def Stage.lowerCurve : ℝ → EuclideanSpace ℝ (Fin 3) :=
  C.patch 1 (fun l p => c.thickBand b ((k : ℝ) + 1)
      ((C.place l + (b.sign : ℤ) * S.shift l p, p), S.height l p))
    fun t => c.thickBand a k ((t, 0), 0)

/-- Its field, along the crossed band near the crossings. -/
def Stage.lowerFraming : ℝ → EuclideanSpace ℝ (Fin 3) :=
  C.patch 1 (fun l p => fderiv ℝ (c.thickBand b ((k : ℝ) + 1))
      ((C.place l + (b.sign : ℤ) * S.shift l p, p), S.height l p) ((((b.sign : ℤ) : ℝ), 0), 0))
    fun t => fderiv ℝ (c.thickBand a k) ((t, 0), 0) (C.levelTurn c 1 t)

/-- The core of the upper letter. -/
def Stage.upperCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  c.thickBand b ((k : ℝ) + 1) ((t + S.offset, 0), 0)

/-- Its field. -/
def Stage.upperFraming (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (c.thickBand b ((k : ℝ) + 1)) ((t + S.offset, 0), 0)
    ((0, S.size * cos (2 * π * S.angle t)), S.size * sin (2 * π * S.angle t))

/-- Beyond height one nothing is moved. -/
theorem Stage.agree (l : Fin C.num) (n : ℤ) {p : ℝ} (h : 1 < |p|) :
    c.thickBand b ((k : ℝ) + 1) ((C.place l + (b.sign : ℤ) * S.shift l p, p), S.height l p) =
      c.thickBand a k ((C.time l p + n, 0), 0) := by
  obtain ⟨hh, m, hm⟩ := S.of_out l p h
  simp only [LayerCollar.thickBand, hh, hm, C.band_time_add, ← Int.cast_mul,
    b.isAnnularBand.apply_add_int]
  ring_nf

theorem Stage.agree_framing (l : Fin C.num) (n : ℤ) {p : ℝ} (h : 1 < |p|) (h2 : |p| < 1 + 1) :
    fderiv ℝ (c.thickBand b ((k : ℝ) + 1))
        ((C.place l + (b.sign : ℤ) * S.shift l p, p), S.height l p) ((((b.sign : ℤ) : ℝ), 0), 0) =
      fderiv ℝ (c.thickBand a k) ((C.time l p + n, 0), 0) (C.levelTurn c 1 (C.time l p + n)) := by
  obtain ⟨hh, m, hm⟩ := S.of_out l p h
  rw [C.fderiv_levelTurn_one c (by linarith : |p| ≤ 2)
    (show (k : ℝ) = ((k : ℝ) + 1) + (-1) by ring), hh, hm, ← Int.cast_mul]
  have hk := c.fderiv_thickBand_add_int b ((k : ℝ) + 1) ((C.place l, p), (-1 : ℝ))
    ((b.sign : ℤ) * m)
  simp only [Prod.mk_add_mk, add_zero] at hk
  rw [hk]

variable [T2Space F]

/-- The two ways the moved core can run at a time. -/
theorem Stage.lower_cases (t : ℝ) :
    (∃ l p, ∃ n : ℤ, t = C.time l p + n ∧ |p| ≤ 1 ∧
      S.lowerCurve c k =ᶠ[𝓝 t] (fun s => c.thickBand b ((k : ℝ) + 1)
        ((C.place l + (b.sign : ℤ) * S.shift l (C.height s), C.height s),
          S.height l (C.height s))) ∧
      S.lowerFraming c k t = fderiv ℝ (c.thickBand b ((k : ℝ) + 1))
        ((C.place l + (b.sign : ℤ) * S.shift l p, p), S.height l p)
          ((((b.sign : ℤ) : ℝ), 0), 0)) ∨
    (a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-1) 1) ∧
      S.lowerCurve c k =ᶠ[𝓝 t] (fun s => c.thickBand a k ((s, 0), 0)) ∧
      S.lowerFraming c k t = fderiv ℝ (c.thickBand a k) ((t, 0), 0) (C.levelTurn c 1 t)) := by
  rcases C.near_or_out 1 t with ⟨l, p, n, rfl, hp⟩ | h
  · exact .inl ⟨l, p, n, rfl, hp, C.eventuallyEq_left l n hp fun q hq _ => S.agree c k l n hq,
      C.patch_time l n hp⟩
  · exact .inr ⟨h, C.eventuallyEq_right h, C.patch_eq_right fun l n p => C.lt_abs_of_out h l n p⟩

theorem Stage.lowerCurve_mem (t : ℝ) :
    ∃ y, ∃ z ∈ Ico (k : ℝ) (k + 2), S.lowerCurve c k t = c.toFun (y, z) := by
  rcases S.lower_cases c k t with ⟨l, p, n, rfl, -, he, -⟩ | ⟨-, he, -⟩
  · refine ⟨b.band (C.place l + (b.sign : ℤ) * S.shift l p, p), (k : ℝ) + 1 + S.height l p,
      ⟨by linarith [(S.height_mem l p).1], by linarith [(S.height_mem l p).2]⟩, ?_⟩
    rw [he.self_of_nhds]; simp only [C.height_time]; rfl
  · exact ⟨a.band (t, 0), (k : ℝ) + 0, ⟨by simp, by linarith⟩, by rw [he.self_of_nhds]; rfl⟩

theorem Stage.lower_ne_upper (s t : ℝ) : S.lowerCurve c k s ≠ S.upperCurve c k t := by
  rcases S.lower_cases c k s with ⟨l, p, n, rfl, -, he, -⟩ | ⟨-, he, -⟩ <;>
    rw [he.self_of_nhds] <;> intro h <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (c.injective h)
  · obtain ⟨hp, -⟩ := b.isAnnularBand.injective_mod _ _ h1
    simp only [C.height_time] at hp h2
    rw [hp] at h2
    exact S.height_zero_ne l (by linarith)
  · simp at h2

theorem Stage.lower_injective {s t : ℝ} (h : S.lowerCurve c k s = S.lowerCurve c k t) :
    ∃ m : ℤ, t = s + m := by
  rcases S.lower_cases c k s with ⟨l, p, n, rfl, hp, he, -⟩ | ⟨hs, he, -⟩ <;>
    rcases S.lower_cases c k t with ⟨l', p', n', rfl, hp', he', -⟩ | ⟨ht, he', -⟩ <;>
    rw [he.self_of_nhds, he'.self_of_nhds] at h <;>
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (c.injective h)
  · simp only [C.height_time] at h1 h2
    obtain ⟨h3, m, hm⟩ := b.isAnnularBand.injective_mod _ _ h1
    obtain rfl : p = p' := h3
    obtain rfl : l = l' := by
      by_contra hl
      exact S.apart l l' p m hl hm (by linarith)
    exact ⟨n' - n, by push_cast; ring⟩
  · simp only [C.height_time] at h1
    exact absurd ⟨_, ⟨trivial, abs_le.1 hp⟩, h1⟩ ht
  · simp only [C.height_time] at h1
    exact absurd ⟨_, ⟨trivial, abs_le.1 hp'⟩, h1.symm⟩ hs
  · exact (a.isAnnularBand.injective_mod _ _ h1).2

theorem Stage.deriv_lowerCurve (t : ℝ) :
    deriv (S.lowerCurve c k) t ≠ 0 ∧
      ∀ r : ℝ, S.lowerFraming c k t ≠ r • deriv (S.lowerCurve c k) t := by
  rcases S.lower_cases c k t with ⟨l, p, n, rfl, -, he, hf⟩ | ⟨-, he, hf⟩
  · have hσ : deriv C.height (C.time l p + n) ≠ 0 :=
      left_ne_zero_of_mul_eq_one (C.deriv_height_mul l n p)
    have hl : HasDerivAt (fun q : ℝ => ((C.place l + ((b.sign : ℤ) : ℝ) * S.shift l q, q),
      S.height l q))
        (((((b.sign : ℤ) : ℝ) * deriv (S.shift l) p, (1 : ℝ)), deriv (S.height l) p)) p :=
      (((((S.contDiff_shift l).differentiable (by simp) p).hasDerivAt.const_mul _).const_add _).prodMk
        (hasDerivAt_id p)).prodMk ((S.contDiff_height l).differentiable (by simp) p).hasDerivAt
    have hK := HasDerivAt.scomp_of_eq (C.time l p + n)
      (((c.contDiff_thickBand b ((k : ℝ) + 1)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p hl)
      ((C.contDiffAt_height l n p).differentiableAt (by simp)).hasDerivAt (C.height_time l p n).symm
    rw [he.deriv_eq, hf, show deriv (fun s => c.thickBand b ((k : ℝ) + 1)
      ((C.place l + (b.sign : ℤ) * S.shift l (C.height s), C.height s), S.height l (C.height s)))
        (C.time l p + n) = _ from hK.deriv]
    refine ⟨fun h => ?_, fun r h => ?_⟩
    · rw [← map_smul] at h
      have := c.injective_fderiv_thickBand _ _ _ (h.trans (map_zero _).symm)
      simp [hσ] at this
    · rw [smul_smul, ← map_smul] at h
      have := c.injective_fderiv_thickBand _ _ _ h
      simp [hσ] at this
      exact absurd this.1.2 (fun h0 => by simp [h0] at this)
  · rw [he.deriv_eq, hf]
    exact ⟨c.deriv_thickBand_ne_zero a k t, fun r =>
      c.ne_smul_deriv_thickBand_level a (ζ := fun _ => (k : ℝ)) (differentiableAt_const _)
        (C.levelTurn_ne c 1 t) (by simp) r⟩

theorem contDiff_lower {S : ℝ → C.Stage}
    (hs : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1).shift l q.2)
    (hh : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1).height l q.2) :
    ContDiff ℝ ∞ (uncurry fun r => (S r).lowerCurve c k) ∧
      ContDiff ℝ ∞ (uncurry fun r => (S r).lowerFraming c k) := by
  have hl : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((C.place l + ((b.sign : ℤ) : ℝ) * (S q.1).shift l q.2, q.2), (S q.1).height l q.2) :=
    fun l => ((contDiff_const.add (contDiff_const.mul (hs l))).prodMk contDiff_snd).prodMk (hh l)
  have hline : ContDiff ℝ ∞ fun q : ℝ × ℝ => (((q.2, (0 : ℝ)) : ℝ × ℝ), (0 : ℝ)) :=
    (contDiff_snd.prodMk contDiff_const).prodMk contDiff_const
  refine ⟨C.contDiff_patch (fun l => (c.contDiff_thickBand b _).comp (hl l))
      ((c.contDiff_thickBand a k).comp hline) fun r l p n h _ => (S r).agree c k l n h,
    C.contDiff_patch
      (fun l => (((c.contDiff_thickBand b _).fderiv_right le_rfl).comp (hl l)).clm_apply contDiff_const)
      ((((c.contDiff_thickBand a k).fderiv_right le_rfl).comp hline).clm_apply
        (((C.contDiff_levelTurn c).comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).comp
          contDiff_snd))
      fun r l p n h h2 => (S r).agree_framing c k l n h h2⟩

omit [T2Space F] in
theorem Stage.periodic_upper :
    Periodic (S.upperCurve c k) 1 ∧ Periodic (S.upperFraming c k) 1 := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp only [upperCurve, LayerCollar.thickBand, add_right_comm t 1, b.isAnnularBand.periodic]
  · have hk := c.fderiv_thickBand_add_int b ((k : ℝ) + 1) ((t + S.offset, 0), 0) 1
    simp only [Prod.mk_add_mk, add_zero, Int.cast_one] at hk
    simp only [upperFraming, add_right_comm t 1, hk, S.angle_add_one, mul_sub, mul_comm (2 * π)
      ((b.sign : ℤ) : ℝ), cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

omit [T2Space F] in
theorem Stage.hasDerivAt_upper (t : ℝ) : HasDerivAt (S.upperCurve c k)
    (fderiv ℝ (c.thickBand b ((k : ℝ) + 1)) ((t + S.offset, 0), 0) ((1, 0), 0)) t :=
  (c.hasDerivAt_thickBand b _ (t + S.offset)).comp_add_const t S.offset

omit [T2Space F] in
theorem contDiff_upper {S : ℝ → C.Stage} (ho : ContDiff ℝ ∞ fun r => (S r).offset)
    (ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1).angle q.2)
    (hz : ContDiff ℝ ∞ fun r => (S r).size) :
    ContDiff ℝ ∞ (uncurry fun r => (S r).upperCurve c k) ∧
      ContDiff ℝ ∞ (uncurry fun r => (S r).upperFraming c k) := by
  have hline : ContDiff ℝ ∞ fun q : ℝ × ℝ => (((q.2 + (S q.1).offset, (0 : ℝ)) : ℝ × ℝ), (0 : ℝ)) :=
    ((contDiff_snd.add (ho.comp contDiff_fst)).prodMk contDiff_const).prodMk contDiff_const
  have hr := hz.comp (contDiff_fst (E := ℝ) (F := ℝ))
  exact ⟨(c.contDiff_thickBand b _).comp hline,
    (((c.contDiff_thickBand b _).fderiv_right le_rfl).comp hline).clm_apply
      ((contDiff_const.prodMk (hr.mul (contDiff_const.mul ha).cos)).prodMk
        (hr.mul (contDiff_const.mul ha).sin))⟩

end SignedBand.Crossings

namespace LayerCollar

variable (c : LayerCollar F) (u v : List (SignedBand F)) {a b : SignedBand F}
  {C : SignedBand.Crossings a b} [T2Space F]

/-- The framed link of a stage in the word `u ++ a :: b :: v`. -/
def stageLink (S : C.Stage) : SpatialFramedLink where
  numComponents := (u ++ a :: b :: v).length
  curve i := if (i : ℕ) = u.length then S.lowerCurve c u.length
    else if (i : ℕ) = u.length + 1 then S.upperCurve c u.length
    else (c.layeredLink (u ++ a :: b :: v)).curve i
  smooth i := by
    have hl := (SignedBand.Crossings.contDiff_lower c u.length (S := fun _ => S)
      (fun l => (S.contDiff_shift l).comp contDiff_snd)
      (fun l => (S.contDiff_height l).comp contDiff_snd)).1.comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    have hu := (SignedBand.Crossings.contDiff_upper c u.length (S := fun _ => S) contDiff_const
      (S.contDiff_angle.comp contDiff_snd) contDiff_const).1.comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    split_ifs
    exacts [hl, hu, (c.layeredLink _).smooth i]
  periodic i := by
    split_ifs
    exacts [C.periodic_patch (c.periodic_thickBand a u.length), (S.periodic_upper c _).1,
      (c.layeredLink _).periodic i]
  deriv_ne_zero i t := by
    split_ifs
    · exact (S.deriv_lowerCurve c _ t).1
    · rw [(S.hasDerivAt_upper c _ t).deriv, ← (c.hasDerivAt_thickBand b _ _).deriv]
      exact c.deriv_thickBand_ne_zero b _ _
    · exact (c.layeredLink _).deriv_ne_zero i t
  eq_imp i j s t h := by
    have hlev : ∀ (i : Fin (u ++ a :: b :: v).length) s, ∃ y,
        (c.layeredLink (u ++ a :: b :: v)).curve i s = c.toFun (y, ((i : ℕ) : ℝ)) := fun i s =>
      ⟨_, show c.toFun (_, ((i : ℕ) : ℝ) + 0) = _ by rw [add_zero]⟩
    have hlow : ∀ (j : Fin (u ++ a :: b :: v).length) s t, (j : ℕ) ≠ u.length →
        (j : ℕ) ≠ u.length + 1 →
        S.lowerCurve c u.length s ≠ (c.layeredLink (u ++ a :: b :: v)).curve j t := by
      intro j s t h0 h1 h
      obtain ⟨y, z, hz, e⟩ := S.lowerCurve_mem c u.length s
      obtain ⟨y', e'⟩ := hlev j t
      rw [e, e'] at h
      have hj := (Prod.ext_iff.1 (c.injective h)).2
      simp only at hj
      rw [hj] at hz
      have h2 : u.length ≤ (j : ℕ) ∧ (j : ℕ) < u.length + 2 :=
        ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
      omega
    have hup : ∀ (j : Fin (u ++ a :: b :: v).length) s t, (j : ℕ) ≠ u.length + 1 →
        S.upperCurve c u.length s ≠ (c.layeredLink (u ++ a :: b :: v)).curve j t := by
      intro j s t h1 h
      obtain ⟨y', e'⟩ := hlev j t
      rw [e'] at h
      have hj := (Prod.ext_iff.1 (c.injective h)).2
      simp only [add_zero] at hj
      exact h1 (by exact_mod_cast hj.symm)
    split_ifs at h with hi hi' hj hj' hk hk'
    all_goals first
      | exact ⟨Fin.ext (by omega), S.lower_injective c _ h⟩
      | exact absurd h (S.lower_ne_upper c _ s t)
      | exact absurd h.symm (S.lower_ne_upper c _ t s)
      | exact absurd h (hlow j s t (by omega) (by omega))
      | exact absurd h.symm (hlow i t s (by omega) (by omega))
      | exact absurd h (hup j s t (by omega))
      | exact absurd h.symm (hup i t s (by omega))
      | exact (c.layeredLink _).eq_imp i j s t h
      | refine ⟨Fin.ext (by omega), ?_⟩
        obtain ⟨m, hm⟩ := (b.isAnnularBand.injective_mod _ _ (Prod.ext_iff.1 (c.injective h)).1).2
        exact ⟨m, by simp only at hm; linarith⟩
  framing i := if (i : ℕ) = u.length then S.lowerFraming c u.length
    else if (i : ℕ) = u.length + 1 then S.upperFraming c u.length
    else (c.layeredLink (u ++ a :: b :: v)).framing i
  isFraming i := by
    split_ifs with h h'
    · exact ⟨(SignedBand.Crossings.contDiff_lower c u.length (S := fun _ => S)
          (fun l => (S.contDiff_shift l).comp contDiff_snd)
          (fun l => (S.contDiff_height l).comp contDiff_snd)).2.comp
            ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id),
        C.periodic_patch fun t => by
          have hk := c.fderiv_thickBand_add_int a u.length ((t, 0), 0) 1
          simp only [Prod.mk_add_mk, add_zero, Int.cast_one] at hk
          simp only [C.periodic_levelTurn c 1 t, hk],
        fun t => (S.deriv_lowerCurve c _ t).2⟩
    · refine ⟨(SignedBand.Crossings.contDiff_upper c u.length (S := fun _ => S) contDiff_const
        (S.contDiff_angle.comp contDiff_snd) contDiff_const).2.comp
          ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id), (S.periodic_upper c _).2,
            fun t r e => ?_⟩
      rw [(S.hasDerivAt_upper c _ t).deriv,
        SignedBand.Crossings.Stage.upperFraming, ← map_smul] at e
      have := c.injective_fderiv_thickBand _ _ _ e
      simp [S.size_pos.ne'] at this
      have e2 := sin_sq_add_cos_sq (2 * π * S.angle t)
      rw [this.1.2, this.2] at e2
      norm_num at e2
    · exact (c.layeredLink _).isFraming i

/-- Families of stages give isotopic links. -/
theorem isIsotopic_stageLink {S : ℝ → C.Stage}
    (hs : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1).shift l q.2)
    (hh : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1).height l q.2)
    (ho : ContDiff ℝ ∞ fun r => (S r).offset)
    (ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1).angle q.2)
    (hz : ContDiff ℝ ∞ fun r => (S r).size) :
    (c.stageLink u v (S 0)).IsIsotopic (c.stageLink u v (S 1)) := by
  obtain ⟨hl, hlW⟩ := SignedBand.Crossings.contDiff_lower c u.length hs hh
  obtain ⟨hu, huW⟩ := SignedBand.Crossings.contDiff_upper c u.length ho ha hz
  refine ⟨Equiv.refl _, SpatialFramedLink.isIsotopicVia_of_family
    (F := c.stageLink u v (S 0)) (G := c.stageLink u v (S 1)) (Equiv.refl _)
    (H := fun i r => (c.stageLink u v (S r)).curve i)
    (W := fun i r => (c.stageLink u v (S r)).framing i) (fun i => ?_) (fun i => ?_)
    (fun i r => (c.stageLink u v (S r)).periodic i)
    (fun i r => (c.stageLink u v (S r)).deriv_ne_zero i)
    (fun r => (c.stageLink u v (S r)).eq_imp) (fun i r => (c.stageLink u v (S r)).isFraming i)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩
  all_goals
    simp only [stageLink]
    by_cases hi : (i : ℕ) = u.length <;> by_cases hi' : (i : ℕ) = u.length + 1 <;>
      simp only [hi, hi', ↓reduceIte, Nat.succ_ne_self]
  · exact hl
  · exact hl
  · exact hu
  · exact ((c.layeredLink _).smooth i).comp contDiff_snd
  · exact hlW
  · exact hlW
  · exact huW
  · exact ((c.layeredLink _).isFraming i).smooth.comp contDiff_snd

end LayerCollar

end Canon
