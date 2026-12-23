/-
The joins of a smooth family of strand pairs by a smooth family of bands are isotopic.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup
import Canon.Lemmas.Skein.RogerYang.Span.Merge.JoinLink
import Canon.Lemmas.Skein.RogerYang.Span.Straighten
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.BandTaper

/-!
# Resolutions along a family of strand pairs

When a parametrised link, an oriented ball around the line over a puncture and the two standard
strands in it move smoothly with a parameter, so do the resolutions: a joined arc is given by the
joining band, and a joined knot by the joining band read modulo `1` and narrowed, which is
isotopic to the whole resolution.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsPairFamily`, `IsStrandFamily`: a smooth family of strand pairs.
* `Skein.RogerYang.Quantum.IsPairFamily.mk_eq_of_bands`: the classes of their joins by a smooth
  family of inner bands are constant.
* `Skein.RogerYang.Quantum.IsPairFamily.mk_eq`: so are the classes of the resolutions.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {n m : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
  {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ} {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m}
  {c₁ c₂ : ℝ → ℝ} {X : ℝ → ℝ → ℝ}

/-- A link, a ball and the changes of variable at two standard strands move smoothly; the link
has no other point in the part `K` of the ball. -/
structure IsPairFamily (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m) (c₁ c₂ : ℝ → ℝ) (X : ℝ → ℝ → ℝ) :
    Prop where
  deformation : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a
  contMDiff_ball : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
    fun q : ℝ × EuclideanSpace ℝ (Fin 3) => φ q.1 q.2
  continuous_left : Continuous c₁
  continuous_right : Continuous c₂
  contDiff_window : ContDiff ℝ ∞ fun q : ℝ × ℝ => X q.1 q.2
  isStrandPair : ∀ u, IsPairIn o V v (φ u) K (c u) (a u) j₁ j₂ (c₁ u) (c₂ u)
  isWindowScale : ∀ u, IsWindowScale (c₁ u) (c₂ u) (X u)

/-- A smooth family of strand pairs in whole balls. -/
abbrev IsStrandFamily (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m) (c₁ c₂ : ℝ → ℝ) (X : ℝ → ℝ → ℝ) : Prop :=
  IsPairFamily o V v φ standardBall c a j₁ j₂ c₁ c₂ X

/-- The representative of a real number modulo `1` in `[-1/2, 1/2)`. -/
def centred (x : ℝ) : ℝ :=
  x - ⌊x + 1 / 2⌋

theorem centred_mem (x : ℝ) : centred x ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> unfold centred <;> linarith

theorem centred_eq {x : ℝ} {k : ℤ} (h : x - k ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    centred x = x - k := by
  rw [centred, show ⌊x + 1 / 2⌋ = k from Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem centred_add_one (x : ℝ) : centred (x + 1) = centred x := by
  rw [centred, centred, show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring, Int.floor_add_one]
  push_cast
  ring

/-- The transversal of a narrowed band, carried into the open interval. -/
def narrowedLine (t : ℝ) : ℝ :=
  compressLine 1 t / 4

theorem narrowedLine_of_le {t : ℝ} (ht : |t| ≤ 1) : narrowedLine t = t / 4 := by
  rw [narrowedLine, compressLine_of_abs_le one_pos (ht.trans (by norm_num))]

theorem narrowedLine_mem (t : ℝ) : narrowedLine t ∈ Ioo (-1 : ℝ) 1 := by
  have h := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos t)
  constructor <;> unfold narrowedLine <;> linarith [h.1, h.2]

/-- A band read modulo `1`, narrowed. -/
def loopBand (B : ℝ × ℝ → Sbar × ℝ) (p : ℝ × ℝ) : Sbar × ℝ :=
  B (centred p.1, narrowedLine p.2)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A family of bands avoiding the lines over the punctures is a link without arcs. -/
theorem isLinkParam_bands {n' : ℕ} {c' : Fin n' → ℝ × ℝ → Sbar × ℝ}
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c') (hV : ∀ p ∈ bandSet c', p.1 ∉ V) :
    IsLinkParam V c' (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) :=
  ⟨hc, hV, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] in
theorem bandSystemSet_bands {n' : ℕ} (c' : Fin n' → ℝ × ℝ → Sbar × ℝ) :
    bandSystemSet c' (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) = bandSet c' := by
  simp [bandSystemSet, arcBandSet]

namespace IsPairFamily

variable {K : Set (EuclideanSpace ℝ (Fin 3))} {W : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  (h : IsPairFamily o V v φ K c a j₁ j₂ c₁ c₂ X)
  (hWs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => W q.1 q.2) (hW : ∀ u, IsInnerBand K (W u))
include h hWs hW

/-- The joining band is smooth in the parameter. -/
theorem contMDiffOn_join :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => joinBand (φ q.1) (W q.1) (X q.1) (c₁ q.1) (c₂ q.1)
        (a q.1 j₁) (a q.1 j₂) q.2)
      (univ ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) := by
  rintro ⟨u₀, x₀, s₀⟩ ⟨-, hq⟩
  have hx : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => c₁ q.1 := h.continuous_left.comp continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => c₂ q.1 := h.continuous_right.comp continuous_fst
  set S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  rcases lt_or_ge x₀ (-c₁ u₀) with hu | hu
  · have hev : ∀ᶠ q in 𝓝[S] ((u₀, x₀, s₀) : ℝ × ℝ × ℝ), q ∈ S ∧ q.2.1 < -c₁ q.1 :=
      (eventually_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt hx h1.neg).mem_nhds hu))
    refine ContMDiffWithinAt.congr_of_eventuallyEq
      (f := fun q : ℝ × ℝ × ℝ => a q.1 j₁ (1 + q.2.1, q.2.2)) ?_
      (hev.mono fun q hq => (h.isStrandPair q.1).joinBand_left (h.isWindowScale q.1) (hW q.1)
        hq.2.le
        hq.1.2.2) ((h.isStrandPair u₀).joinBand_left (h.isWindowScale u₀) (hW u₀) hu.le hq.2)
    have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, 1 + q.2.1, q.2.2) := by fun_prop
    refine ((h.deformation.2 j₁ (u₀, 1 + x₀, s₀)
      ⟨trivial, ⟨by linarith [hq.1.1], by linarith [(h.isStrandPair u₀).left_mem.1]⟩, hq.2⟩).comp _
      (hcd.contMDiff _).contMDiffWithinAt (s := S ∩ {q | q.2.1 < -c₁ q.1})
      fun q hq => ?_).mono_of_mem_nhdsWithin hev
    exact ⟨trivial, ⟨show 0 ≤ 1 + q.2.1 by linarith [hq.1.2.1.1],
      show 1 + q.2.1 ≤ 1 by
        linarith [show q.2.1 < -c₁ q.1 from hq.2, (h.isStrandPair q.1).left_mem.1]⟩, hq.1.2.2⟩
  rcases lt_or_ge (c₂ u₀) x₀ with hu' | hu'
  · have hev : ∀ᶠ q in 𝓝[S] ((u₀, x₀, s₀) : ℝ × ℝ × ℝ), q ∈ S ∧ c₂ q.1 < q.2.1 :=
      (eventually_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt h2 hx).mem_nhds hu'))
    refine ContMDiffWithinAt.congr_of_eventuallyEq
      (f := fun q : ℝ × ℝ × ℝ => a q.1 j₂ q.2) ?_
      (hev.mono fun q hq => (h.isStrandPair q.1).joinBand_right (h.isWindowScale q.1) (hW q.1)
        hq.2.le
        hq.1.2.2) ((h.isStrandPair u₀).joinBand_right (h.isWindowScale u₀) (hW u₀) hu'.le hq.2)
    refine (h.deformation.2 j₂ (u₀, x₀, s₀)
      ⟨trivial, ⟨by linarith [(h.isStrandPair u₀).right_mem.1], hq.1.2⟩,
        hq.2⟩).mono_of_mem_nhdsWithin
      (hev.mono fun q hq => ?_)
    exact ⟨trivial, ⟨show 0 ≤ q.2.1 by linarith [hq.2, (h.isStrandPair q.1).right_mem.1],
      hq.1.2.1.2⟩, hq.1.2.2⟩
  · have hmid : -(3 * c₁ u₀) < x₀ ∧ x₀ < 3 * c₂ u₀ := by
      constructor <;> linarith [(h.isStrandPair u₀).left_mem.1, (h.isStrandPair u₀).right_mem.1]
    have hev : ∀ᶠ q in 𝓝[S] ((u₀, x₀, s₀) : ℝ × ℝ × ℝ),
        q ∈ S ∧ -(3 * c₁ q.1) < q.2.1 ∧ q.2.1 < 3 * c₂ q.1 :=
      (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds
        (((isOpen_lt (h1.const_mul 3).neg hx).inter (isOpen_lt hx (h2.const_mul 3))).mem_nhds hmid))
    refine ContMDiffWithinAt.congr_of_eventuallyEq
      (f := fun q : ℝ × ℝ × ℝ => φ q.1 (W q.1 (X q.1 q.2.1, q.2.2))) ?_
      (hev.mono fun q hq => (h.isStrandPair q.1).joinBand_mid (h.isWindowScale q.1) (hW q.1)
        ⟨hq.2.1.le, hq.2.2.le⟩ hq.1.2.2)
      ((h.isStrandPair u₀).joinBand_mid (h.isWindowScale u₀) (hW u₀) ⟨hmid.1.le, hmid.2.le⟩ hq.2)
    have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, W q.1 (X q.1 q.2.1, q.2.2)) :=
      contDiff_fst.prodMk (hWs.comp (contDiff_fst.prodMk ((h.contDiff_window.comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd))))
    exact (h.contMDiff_ball.comp hcd.contMDiff _).contMDiffWithinAt

omit hWs in
/-- Near the parameter `x₀` the closed narrowed band is a translate of the joining band or of the
arc. -/
theorem loopBand_cases (heq : j₁ = j₂) (x₀ : ℝ) :
    (∃ k : ℤ, x₀ - k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ ∀ (u x s : ℝ),
        x - k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      loopBand (joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂)) (x, s) =
        joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂) (x - k, narrowedLine s)) ∨
    ∃ k : ℤ, x₀ - k ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ ∀ (u x s : ℝ), x - k ∈ Ioo (1 / 4 : ℝ) (3 / 4) →
      loopBand (joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂)) (x, s) =
        a u j₁ (x - k, narrowedLine s) := by
  set k₀ := ⌊x₀ + 1 / 2⌋
  have hk₀ : x₀ - k₀ ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := centred_mem x₀
  rcases hk₀.1.eq_or_lt with h0 | h0
  · refine Or.inr ⟨k₀ - 1, ⟨by push_cast; linarith, by push_cast; linarith⟩, fun u x s hx => ?_⟩
    have hs := Ioo_subset_Icc_self (narrowedLine_mem s)
    have hp := h.isStrandPair u
    rw [loopBand]
    rcases lt_or_ge (x - ((k₀ - 1 : ℤ) : ℝ)) (1 / 2) with hlt | hge
    · rw [centred_eq ⟨by linarith [hx.1], hlt⟩,
        hp.joinBand_right (h.isWindowScale u) (hW u) (by linarith [hx.1, hp.right_mem.2]) hs, heq]
    · have hx' : x - k₀ ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
        push_cast at hge hx
        constructor <;> linarith [hx.2]
      rw [centred_eq hx', hp.joinBand_left (h.isWindowScale u) (hW u)
        (by push_cast at hx; linarith [hx.2, hp.left_mem.2]) hs]
      congr 2
      push_cast
      ring
  · refine Or.inl ⟨k₀, ⟨h0, hk₀.2⟩, fun u x s hx => ?_⟩
    rw [loopBand, centred_eq (Ioo_subset_Ico_self hx)]

/-- The closed narrowed band is smooth in the parameter. -/
theorem contMDiff_loop (heq : j₁ = j₂) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ =>
      loopBand (joinBand (φ q.1) (W q.1) (X q.1) (c₁ q.1) (c₂ q.1) (a q.1 j₁) (a q.1 j₂)) q.2 := by
  rintro ⟨u₀, x₀, s₀⟩
  have hcd : ∀ k : ℤ, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - k, narrowedLine q.2.2) :=
    fun k => contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
      (((contDiff_compressLine 1).comp (contDiff_snd.comp contDiff_snd)).div_const 4))
  have hopen : ∀ (k : ℤ) (lo hi : ℝ), IsOpen {q : ℝ × ℝ × ℝ | q.2.1 - k ∈ Ioo lo hi} :=
    fun k lo hi => isOpen_Ioo.preimage ((continuous_fst.comp continuous_snd).sub continuous_const)
  rcases h.loopBand_cases hW heq x₀ with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
  · refine ((((h.contMDiffOn_join hWs hW).comp (hcd k).contMDiff.contMDiffOn fun q hq => ?_).congr
      fun q hq => hv q.1 q.2.1 q.2.2 hq).contMDiffAt ((hopen k _ _).mem_nhds hk))
    have hq' : q.2.1 - k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := hq
    exact ⟨trivial, ⟨by linarith [hq'.1], by linarith [hq'.2]⟩,
      Ioo_subset_Icc_self (narrowedLine_mem _)⟩
  · refine ((((h.deformation.2 j₁).comp (hcd k).contMDiff.contMDiffOn fun q hq => ?_).congr
      fun q hq => hv q.1 q.2.1 q.2.2 hq).contMDiffAt ((hopen k _ _).mem_nhds hk))
    have hq' : q.2.1 - k ∈ Ioo (1 / 4 : ℝ) (3 / 4) := hq
    exact ⟨trivial, ⟨by linarith [hq'.1], by linarith [hq'.2]⟩,
      Ioo_subset_Icc_self (narrowedLine_mem _)⟩

/-- Two strands on one arc: the closed narrowed band is a band in the resolution. -/
theorem isBandFamily_loop (heq : j₁ = j₂) (u : ℝ) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 =>
      loopBand (joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂))) := by
  have hp := h.isStrandPair u
  have hX := h.isWindowScale u
  have hl : ((1 / 2 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 / 2 : ℝ) = 1 / 2 ∧ j₁ = j₂) := Or.inr ⟨rfl, heq⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((u, p) : ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk contDiff_id
  refine ⟨fun _ => (h.contMDiff_loop hWs hW heq).comp hsm.contMDiff,
    fun _ x t => by simp only [loopBand, centred_add_one], fun _ x t _ => ?_,
    fun i j x t x' t' ht ht' hxy => ?_, fun _ x t _ => BoundarylessManifold.isInteriorPoint⟩
  · -- the differential
    have key : ∀ (G : ℝ × ℝ → Sbar × ℝ) (D : Set (ℝ × ℝ)) (k : ℤ) (lo hi : ℝ),
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G D →
        (∀ q ∈ D, Function.Injective
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G D q)) →
        x - k ∈ Ioo lo hi → Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1 ⊆ D →
        (∀ y s : ℝ, y - k ∈ Ioo lo hi →
          loopBand (joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂)) (y, s) =
            G (y - k, narrowedLine s)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (loopBand (joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂))) (x, t)) := by
      intro G D k lo hi hG hinj hk hD hv
      set g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - k, narrowedLine p.2) with hg
      have hgt : g (x, t) ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1 := ⟨hk, narrowedLine_mem t⟩
      have hn : D ∈ 𝓝 (g (x, t)) :=
        mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hgt) hD
      have hev : loopBand (joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂))
          =ᶠ[𝓝 (x, t)] G ∘ g :=
        mem_of_superset ((isOpen_Ioo.preimage (continuous_fst.sub continuous_const)).mem_nhds hk)
          fun p hp => hv p.1 p.2 hp
      have hgd : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((deriv (compressLine 1) t / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, t) := by
        refine (hasFDerivAt_fst.sub_const _).prodMk ?_
        have := ((contDiff_compressLine 1).differentiable (by simp) t).hasDerivAt.div_const 4
        exact this.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (x, t) hasFDerivAt_snd
      rw [hev.mfderiv_eq, mfderiv_comp (x, t) ((hG.contMDiffAt hn).mdifferentiableAt (by simp))
        hgd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hgd.fderiv]
      have h1 := hinj _ (hD hgt)
      rw [mfderivWithin_of_mem_nhds hn] at h1
      refine h1.comp fun p q hpq => ?_
      have hd := (deriv_compressLine_pos (ε := 1) one_pos t).ne'
      change ((p.1, deriv (compressLine 1) t / 4 * p.2) : ℝ × ℝ) =
        (q.1, deriv (compressLine 1) t / 4 * q.2) at hpq
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hpq
      exact Prod.ext e1 (mul_left_cancel₀ (div_ne_zero hd four_ne_zero) e2)
    rcases h.loopBand_cases hW heq x with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
    · exact key _ _ k _ _ (hp.contMDiffOn_joinBand hX (hW u))
        (fun q hq => hp.injective_mfderivWithin_joinBand hX (hW u) hq) hk
        (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, Ioo_subset_Icc_self hq.2⟩)
        (hv u)
    · exact key _ _ k _ _ (hp.isLinkParam.2.2.1 j₁) (fun q hq => hp.isLinkParam.2.2.2.1 j₁ q hq) hk
        (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, Ioo_subset_Icc_self hq.2⟩)
        (hv u)
  · refine ⟨Subsingleton.elim i j, ?_⟩
    simp only [loopBand, narrowedLine_of_le ht, narrowedLine_of_le ht'] at hxy
    obtain ⟨ha, hb⟩ := abs_le.1 ht
    obtain ⟨ha', hb'⟩ := abs_le.1 ht'
    obtain ⟨htt, hxx | ⟨-, hxx⟩⟩ := hp.joinBand_inj hX hl (hW u)
      (Ico_subset_Icc_self (centred_mem x)) ⟨by linarith, by linarith⟩
      (Ico_subset_Icc_self (centred_mem x')) ⟨by linarith, by linarith⟩ hxy
    · refine ⟨by linarith, ⌊x' + 1 / 2⌋ - ⌊x + 1 / 2⌋, ?_⟩
      simp only [centred] at hxx
      push_cast
      linarith
    · have h1 := centred_mem x
      have h2 := centred_mem x'
      rcases hxx with hxx | hxx <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit hWs in
/-- At both ends of the period the joining band of one arc takes the same values. -/
theorem joinBand_centred (heq : j₁ = j₂) {u x s : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂) (centred x, s) =
      joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂) (x, s) := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · have hp := h.isStrandPair u
    rw [centred_eq (k := 1) (by norm_num), hp.joinBand_left (h.isWindowScale u) (hW u)
        (by push_cast; linarith [hp.left_mem.2]) hs,
      hp.joinBand_right (h.isWindowScale u) (hW u) (by linarith [hp.right_mem.2]) hs, heq]
    norm_num
  · rw [centred_eq (k := 0) (by rw [Int.cast_zero, sub_zero]; exact ⟨hx.1, hlt⟩),
      Int.cast_zero, sub_zero]

variable [T2Space Sbar]

/-- **The classes of the joins of a family of strand pairs by a family of inner bands are
constant.** -/
theorem mk_eq_of_bands (L : ℝ → Link V)
    (hL : ∀ u, (L u).1 = (bandSystemSet (c u) (a u) \ φ u '' K) ∪
      φ u '' (W u '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    LinkClass.mk (L 0) = LinkClass.mk (L 1) := by
  classical
  set J : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂ with hJ
  set k := J.orderEmbOfFin rfl
  have hk : range k = {j | j ≠ j₁ ∧ j ≠ j₂} := by
    rw [Finset.range_orderEmbOfFin]
    ext j
    simp [hJ]
  have hrest : ∀ u, IsLinkParam V (c u) (fun j => a u (k j)) := fun u =>
    (h.isStrandPair u).isLinkParam.comp_injective k.injective
  have hdrest : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c (fun u j => a u (k j)) :=
    ⟨h.deformation.1, fun j => h.deformation.2 (k j)⟩
  rcases eq_or_ne j₁ j₂ with heq | hne
  · have hl : ((1 / 2 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 / 2 : ℝ) = 1 / 2 ∧ j₁ = j₂) := Or.inr ⟨rfl, heq⟩
    set B := fun u => joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂) with hB
    have hquarter : ∀ {t : ℝ}, |t| ≤ 1 → t / 4 ∈ Icc (-1 : ℝ) 1 := fun {t} ht => by
      obtain ⟨h0, h1⟩ := abs_le.1 ht
      constructor <;> linarith
    have hsub : ∀ u, bandSet (fun _ : Fin 1 => loopBand (B u)) ⊆
        B u '' (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-1) 1) := by
      rintro u _ ⟨i, x, t, ht, rfl⟩
      simp only [loopBand, narrowedLine_of_le ht]
      exact mem_image_of_mem _ ⟨Ico_subset_Icc_self (centred_mem x), hquarter ht⟩
    have hV : ∀ u, ∀ p ∈ B u '' (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-1) 1), p.1 ∉ V := by
      rintro u _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ hp
      rcases (h.isStrandPair u).joinBand_fst_mem (h.isWindowScale u) hl (hW u) hx hs hp with
        rfl | rfl
      · linarith [hx.1]
      · linarith [hx.2]
    -- the narrowed closed link at every parameter
    have hloop : ∀ u, IsLinkParam V (Fin.append (c u) fun _ : Fin 1 => loopBand (B u))
        (Fin.append (fun j => a u (k j)) fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) :=
      fun u => (hrest u).append
        (isLinkParam_bands (h.isBandFamily_loop hWs hW heq u) fun p hp => hV u p (hsub u hp)) <| by
          rw [bandSystemSet_bands]
          exact ((h.isStrandPair u).disjoint_joinBand (h.isWindowScale u) hl (hW u) hk).mono_right
            (hsub u)
    -- it is isotopic to the resolution
    have hnarrow : ∀ u, LinkClass.mk (L u) = LinkClass.mk (linkOf (hloop u)) := by
      intro u
      have hp := h.isStrandPair u
      have hX := h.isWindowScale u
      obtain ⟨n', c', hc', hset, htr, -⟩ := hp.exists_isBandFamily_joinLoop hX heq (hW u)
      set w : ℝ → ℝ := fun r => 1 - 3 / 4 * Real.smoothTransition r
      have hw : ∀ r, 0 < w r ∧ w r ≤ 1 := fun r => by
        have h0 := Real.smoothTransition.nonneg r
        have h1 := Real.smoothTransition.le_one r
        constructor <;> simp only [w] <;> linarith
      set T : ℝ → Fin n' → ℝ × ℝ → Sbar × ℝ := fun r => taperBand (fun _ _ => w r) c'
      have hT : ∀ r, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (T r) := fun r =>
        hc'.taperBand (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => (hw r).1)
          fun _ _ => (hw r).2
      have hTsub : ∀ r, bandSet (T r) ⊆ B u '' (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-1) 1) := by
        rintro r _ ⟨i, x, t, ht, rfl⟩
        refine hset.subset ⟨i, x, w r * t, ?_, rfl⟩
        rw [abs_mul, abs_of_pos (hw r).1]
        exact mul_le_one₀ (hw r).2 (abs_nonneg t) ht
      have hfam : ∀ r, IsLinkParam V (Fin.append (c u) (T r))
          (Fin.append (fun j => a u (k j)) fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) :=
        fun r => (hrest u).append (isLinkParam_bands (hT r) fun p hp => hV u p (hTsub r hp)) <| by
          rw [bandSystemSet_bands]
          exact (hp.disjoint_joinBand hX hl (hW u) hk).mono_right (hTsub r)
      refine Quot.sound ⟨_, _, fun r => Fin.append (c u) (T r), fun _ =>
          Fin.append (fun j => a u (k j)) fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ),
        TangleStack.isSmoothBandDeformation_append (hrest u).isSmoothBandDeformation_const
          ⟨fun i => ?_, fun j => j.elim0⟩, fun r _ => hfam r, ?_, ?_⟩
      · have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1, w q.1 * q.2.2) :=
          (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_const.sub (contDiff_const.mul
            (Real.smoothTransition.contDiff.comp contDiff_fst))).mul
              (contDiff_snd.comp contDiff_snd))
        exact (hc'.1 i).comp hcd.contMDiff
      · rw [hL u, ← hp.union_image_joinBand hX hl (hW u) hk, TangleStack.bandSystemSet_append,
          bandSystemSet_bands, ← hset]
        simp [T, w, taperBand_one, Real.smoothTransition.zero]
      · change bandSystemSet _ _ = bandSystemSet _ _
        rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_append,
          bandSystemSet_bands, bandSystemSet_bands]
        congr 1
        have hw1 : w 1 = 1 / 4 := by simp [w, Real.smoothTransition.one]; norm_num
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨i, x, t, ht, rfl⟩
          simp only [loopBand, narrowedLine_of_le ht]
          obtain ⟨i', x', t', ht', hy⟩ := hset.symm.subset (mem_image_of_mem
            (B u) (mk_mem_prod (Ico_subset_Icc_self (centred_mem x)) (hquarter ht)))
          obtain ⟨y, hy', hyv⟩ := htr i' x' t' ht'
          obtain ⟨rfl, -⟩ := hp.joinBand_inj hX hl (hW u) hy' (abs_le.1 ht')
            (Ico_subset_Icc_self (centred_mem x)) (hquarter ht) (hyv.symm.trans hy)
          refine ⟨i', x', t, ht, ?_⟩
          simp only [T, taperBand_apply, hw1]
          rw [show 1 / 4 * t = t / 4 by ring]
          exact hy
        · rintro _ ⟨i, x, t, ht, rfl⟩
          simp only [T, taperBand_apply, hw1]
          rw [show 1 / 4 * t = t / 4 by ring]
          obtain ⟨y, hy, hyv⟩ := htr i x (t / 4) (abs_le.2 (hquarter ht))
          refine ⟨0, y, t, ht, ?_⟩
          simp only [loopBand, narrowedLine_of_le ht]
          rw [hyv]
          exact h.joinBand_centred hW heq hy (hquarter ht)
    rw [hnarrow 0, hnarrow 1]
    refine Quot.sound ⟨_, _, fun u => Fin.append (c u) fun _ : Fin 1 => loopBand (B u),
      fun u => Fin.append (fun j => a u (k j)) fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ),
      TangleStack.isSmoothBandDeformation_append hdrest
        ⟨fun _ => h.contMDiff_loop hWs hW heq, fun j => j.elim0⟩, fun u _ => hloop u, rfl, rfl⟩
  · have hl : ((1 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 : ℝ) = 1 / 2 ∧ j₁ = j₂) := Or.inl ⟨rfl, hne⟩
    set A := fun (u : ℝ) (_ : Fin 1) (p : ℝ × ℝ) =>
      joinBand (φ u) (W u) (X u) (c₁ u) (c₂ u) (a u j₁) (a u j₂) (2 * p.1 - 1, p.2)
    have hA := fun u => (h.isStrandPair u).isLinkParam_joinArc (h.isWindowScale u) hne (hW u)
    have hset : ∀ u, (L u).1 = bandSystemSet
        (Fin.append (c u) fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (Fin.append (fun j => a u (k j)) (A u)) := fun u => by
      rw [TangleStack.bandSystemSet_append, (hA u).2,
        (h.isStrandPair u).union_image_joinBand (h.isWindowScale u) hl (hW u) hk, hL u]
    refine Quot.sound ⟨_, _,
      fun u => Fin.append (c u) fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ),
      fun u => Fin.append (fun j => a u (k j)) (A u),
      TangleStack.isSmoothBandDeformation_append hdrest ⟨fun i => i.elim0, fun _ => ?_⟩,
      fun u _ => (hrest u).append (hA u).1 ?_, hset 0, hset 1⟩
    · have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, 2 * q.2.1 - 1, q.2.2) := by fun_prop
      refine (h.contMDiffOn_join hWs hW).comp hcd.contMDiff.contMDiffOn fun q hq => ?_
      exact ⟨trivial, ⟨show -1 ≤ 2 * q.2.1 - 1 by linarith [hq.2.1.1],
        show 2 * q.2.1 - 1 ≤ 1 by linarith [hq.2.1.2]⟩, hq.2.2⟩
    · rw [(hA u).2]
      exact (h.isStrandPair u).disjoint_joinBand (h.isWindowScale u) hl (hW u) hk

end IsPairFamily

variable [T2Space Sbar]

/-- **The classes of the resolutions of a family of strand pairs are constant.** -/
theorem IsPairFamily.mk_eq (h : IsStrandFamily o V v φ c a j₁ j₂ c₁ c₂ X) (e : ℝ) (he : |e| = 1)
    (L : ℝ → Link V)
    (hL : ∀ u, (L u).1 = (bandSystemSet (c u) (a u) \ φ u '' standardBall) ∪
      φ u '' (punctureResolution e ∩ standardBall)) :
    LinkClass.mk (L 0) = LinkClass.mk (L 1) :=
  h.mk_eq_of_bands (W := fun _ => resBand e) ((contDiff_resBand e).comp contDiff_snd)
    (fun _ => isInnerBand_resBand he) L fun u => by
      rw [hL u, punctureResolution_inter_standardBall he]

end Skein.RogerYang.Quantum
