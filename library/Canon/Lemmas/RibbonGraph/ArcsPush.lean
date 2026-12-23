/-
The arcs over an object of ribbon diagrams over the square, pushed by two admissible numbers,
form isotopic diagrams (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7: the cap and the cup of an object).
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# The cap and the cup of an object do not depend on the push

The arcs over an object are pushed apart, in the first coordinate direction, by an admissible
number (`RibbonGraphB.Boundary.IsPush`). The admissible numbers of an object form a segment
(`RibbonGraphB.Boundary.IsPush.combo`), and the arcs pushed by two of them form isotopic
diagrams (`RibbonGraphB.isotopic_arcs_of_isPush`): the push is changed by shears of the cube in
the first coordinate direction which, near each arc, depend on the height alone, so that they
keep the framings of the arcs.

The amount of the shear at a point of an arc is the profile `RibbonGraphB.arcBump` of the arc,
written as a function of the depth of the point below the face on which the arc ends
(`RibbonGraphB.exists_contDiff_depthBump`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The profile of the middle of an arc as a function of the depth `arcHeight s` of the arc
below the face of its ends: a smooth function of the depth that vanishes up to the depth
`1 / 6` and from the depth `3 / 4` on. -/
theorem exists_contDiff_depthBump :
    ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ (arcHeight s) = arcBump s) ∧
      (∀ h ≤ 1 / 6, γ h = 0) ∧ ∀ h, 3 / 4 ≤ h → γ h = 0 := by
  refine ⟨fun h => smoothStep (1 / 6) (1 / 3) h * (1 - smoothStep (5 / 8) (3 / 4) h),
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _)),
    fun s hs => ?_, fun h hh => ?_, fun h hh => ?_⟩
  · have hhigh : smoothStep (5 / 8) (3 / 4) (arcHeight s) = 0 :=
      smoothStep_of_le (by norm_num) (by linarith [arcHeight_le_half s])
    simp only [hhigh, sub_zero, mul_one]
    rcases le_total s (1 / 3) with h1 | h1
    · rw [arcHeight_of_le h1, arcBump, smoothStep_of_le (a := 2 / 3) (by norm_num) (by linarith),
        sub_zero]
    · rcases le_total s (2 / 3) with h2 | h2
      · have hge : 1 / 3 ≤ arcHeight s := by
          have h0 : arcHeight (1 / 3) = 1 / 3 := arcHeight_of_le le_rfl
          rcases le_total s (1 / 2) with h3 | h3
          · rcases h1.eq_or_lt with h4 | h4
            · rw [← h4, h0]
            · rw [← h0]
              exact (arcHeight_lt h4 h3).le
          · rw [← arcHeight_one_sub]
            rcases h2.eq_or_lt with h4 | h4
            · rw [h4]
              norm_num [h0]
            · rw [← h0]
              exact (arcHeight_lt (by linarith : (1 : ℝ) / 3 < 1 - s) (by linarith)).le
        rw [smoothStep_of_ge (by norm_num) hge, arcBump_of_mem ⟨h1, h2⟩]
      · have h := smoothStep_one_sub (a := 2 / 3) (b := 5 / 6) (by norm_num) s
        norm_num at h
        rw [arcHeight_of_ge h2, h, arcBump, smoothStep_of_ge (a := 1 / 6) (by norm_num)
          (by linarith)]
  · simp only []
    rw [smoothStep_of_le (by norm_num) hh, zero_mul]
  · simp only []
    rw [smoothStep_of_ge (a := 5 / 8) (by norm_num) hh, sub_self, mul_zero]

section Push

variable {C : Type u}

/-- The admissible pushes of an object form a convex set: every number between two admissible
pushes is admissible. -/
theorem Boundary.IsPush.combo {A : Boundary C} {c c' : ℝ} (hc : A.IsPush c) (hc' : A.IsPush c')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : A.IsPush (c + u * (c' - c)) := by
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  refine ⟨?_, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · nlinarith [mul_nonneg hu1 hc.1, mul_nonneg hu0 hc'.1]
  · have h1 := hc.2.1 a ha
    have h2 := hc'.2.1 a ha
    rcases le_total u (1 / 2) with h | h
    · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h2.le),
        mul_pos (by linarith : (0 : ℝ) < 1 - u) (sub_pos.2 h1)]
    · nlinarith [mul_nonneg hu1 (sub_nonneg.2 h1.le),
        mul_pos (by linarith : (0 : ℝ) < u) (sub_pos.2 h2)]
  · have h1 := hc.2.2 a ha b hb hab
    have h2 := hc'.2.2 a ha b hb hab
    rcases le_total u (1 / 2) with h | h
    · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h2.le),
        mul_pos (by linarith : (0 : ℝ) < 1 - u) (sub_pos.2 h1)]
    · nlinarith [mul_nonneg hu1 (sub_nonneg.2 h1.le),
        mul_pos (by linarith : (0 : ℝ) < u) (sub_pos.2 h2)]

variable [Category.{v} C]

/-- The ribbons of the figure of the arcs over an object: the points of the arcs with the
multiples of their velocities in their directions, their framing vectors and their colours. -/
theorem Boundary.arcsFigure_fst (top : Bool) (c : ℝ) (A : Boundary C) :
    (A.arcsFigure top c).1 = {z | ∃ a ∈ A.pts, ∃ s ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ e : ℝ, z = (arc top c a.1 s,
        (α * -outward a.2.2.2) • deriv (arc top c a.1) s,
        b • arcFraming a.2.1 s + e • deriv (arc top c a.1) s, a.2.2.1)} := by
  ext z
  simp only [Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, arcFigure,
    mem_ofPred_eq, exists_prop]

/-- The figure of the arcs over an object has no coupon. -/
theorem Boundary.arcsFigure_snd (top : Bool) (c : ℝ) (A : Boundary C) :
    (A.arcsFigure top c).2 = ∅ := by
  simp only [Boundary.arcsFigure, Prod.snd_iSup, iSup_eq_iUnion, arcFigure, iUnion_empty]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The arcs over an object pushed by two admissible numbers form isotopic diagrams: the push
is changed along the segment between the two numbers by shears of the cube in the first
coordinate direction, which depend on the height alone near each arc. -/
theorem isotopic_arcs_of_isPush (top : Bool) (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {X Y : Boundary C} {E E' : Diagram X Y}
    (hE : E.figure = P.arcsFigure top c) (hE' : E'.figure = P.arcsFigure top c') :
    E.IsotopicB E' := by
  classical
  obtain ⟨γ, hγ, hγarc, hγlow, hγhigh⟩ := exists_contDiff_depthBump
  have : Finite P.pts := P.finite.to_subtype
  let _ : Fintype P.pts := Fintype.ofFinite _
  -- the middle parts of the arcs and their cut-off functions
  let K : P.pts → Set (ℝ × ℝ × ℝ) := fun a => arc top c a.1.1 '' Icc (1 / 6) (5 / 6)
  have hK : ∀ a, IsCompact (K a) := fun a =>
    isCompact_Icc.image (contDiff_arc top c a.1.1).continuous
  have hKK : ∀ a b, a ≠ b → Disjoint (K a) (K b) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    have h' := arc_push_eq_of_eq (P.mem_openSquare _ b.2) (P.mem_openSquare _ a.2) h
    exact hab (Subtype.ext (hc.injOn a.2 b.2 h'.symm))
  have hKF : ∀ a, Disjoint (K a) openCubeᶜ := by
    intro a
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hn
    exact hn (arc_mem_openCube_of_mem_Ioo top hc.1 (P.mem_openSquare _ a.2) (hc.2.1 _ a.2)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk continuous_snd.fst)).inter (isOpen_Ioo.preimage continuous_snd.snd)
  obtain ⟨χ, hχ, -, hχ1, hχF, hχ0, -⟩ :=
    exists_contDiff_cutoffs hK hopen.isClosed_compl hKK hKF
  -- the shears
  let depth : ℝ × ℝ × ℝ → ℝ := fun q => outward top * (level top - q.2.2)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun q => γ (depth q) * ∑ a : P.pts, χ a q * a.1.1.2
  let H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u q => (q.1 + u * (c' - c) * Φ q, q.2.1, q.2.2)
  have hdepthC : ContDiff ℝ ∞ depth :=
    contDiff_const.mul (contDiff_const.sub contDiff_snd.snd)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (hγ.comp hdepthC).mul (ContDiff.sum fun a _ => (hχ a).mul contDiff_const)
  have hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 :=
    (contDiff_snd.fst.add ((contDiff_fst.mul contDiff_const).mul (hΦ.comp contDiff_snd))).prodMk
      (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd)
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := fun u =>
    (contDiff_fst.add (contDiff_const.mul hΦ)).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have hdepth : ∀ (b : ℝ) (p : ℝ × ℝ) (s : ℝ), depth (arc top b p s) = arcHeight s := by
    intro b p s
    show outward top * (level top - (level top - outward top * arcHeight s)) = _
    linear_combination arcHeight s * outward_mul_self top
  -- the shear function on the arcs
  have hΦarc : ∀ (a : P.pts) (s : ℝ), Φ (arc top c a.1.1 s) = a.1.1.2 * arcBump s := by
    intro a s
    show γ (depth (arc top c a.1.1 s)) * ∑ b : P.pts, χ b (arc top c a.1.1 s) * b.1.1.2 = _
    rw [hdepth]
    by_cases hs : s ∈ Icc (1 / 6 : ℝ) (5 / 6)
    · have hq : arc top c a.1.1 s ∈ K a := mem_image_of_mem _ hs
      rw [hγarc s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        Finset.sum_eq_single a (fun b _ hb => by
          rw [(hχ0 b a hb).self_of_nhdsSet _ hq, zero_mul]) (fun h => absurd (Finset.mem_univ a) h),
        (hχ1 a).self_of_nhdsSet _ hq]
      ring
    · rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · rw [hγlow _ (by rw [arcHeight_of_le (by linarith)]; exact hs.le), arcBump_of_le hs.le]
        ring
      · rw [hγlow _ (by rw [arcHeight_of_ge (by linarith)]; linarith), arcBump_of_ge hs.le]
        ring
  have hHarc : ∀ (a : P.pts) (u s : ℝ),
      H u (arc top c a.1.1 s) = arc top (c + u * (c' - c)) a.1.1 s := by
    intro a u s
    show ((arc top c a.1.1 s).1 + u * (c' - c) * Φ (arc top c a.1.1 s), _, _) = _
    rw [hΦarc]
    refine Prod.ext ?_ rfl
    show a.1.1.1 + c * a.1.1.2 * arcBump s + u * (c' - c) * (a.1.1.2 * arcBump s) =
      a.1.1.1 + (c + u * (c' - c)) * a.1.1.2 * arcBump s
    ring
  -- near an arc the shear function depends on the height alone
  have hΦnear : ∀ (a : P.pts), ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (arc top c a.1.1 s),
      Φ q = γ (depth q) * a.1.1.2 := by
    intro a s hs
    by_cases hs' : s ∈ Icc (1 / 6 : ℝ) (5 / 6)
    · have hq : arc top c a.1.1 s ∈ K a := mem_image_of_mem _ hs'
      have hall : ∀ᶠ q in 𝓝 (arc top c a.1.1 s), ∀ b : P.pts, χ b q = if b = a then 1 else 0 := by
        rw [Filter.eventually_all]
        intro b
        by_cases hb : b = a
        · subst hb
          simpa using (hχ1 b).filter_mono (nhds_le_nhdsSet hq)
        · simpa [hb] using (hχ0 b a hb).filter_mono (nhds_le_nhdsSet hq)
      filter_upwards [hall] with q hq'
      show γ (depth q) * ∑ b : P.pts, χ b q * b.1.1.2 = _
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [hq' b, if_neg hb, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), hq' a, if_pos rfl, one_mul]
    · have hlt : depth (arc top c a.1.1 s) < 1 / 6 := by
        rw [hdepth]
        rw [mem_Icc, not_and_or, not_le, not_le] at hs'
        rcases hs' with h | h
        · rw [arcHeight_of_le (by linarith)]
          exact h
        · rw [arcHeight_of_ge (by linarith)]
          linarith
      have hev : ∀ᶠ q in 𝓝 (arc top c a.1.1 s), depth q < 1 / 6 :=
        hdepthC.continuous.continuousAt.eventually (gt_mem_nhds hlt)
      filter_upwards [hev] with q hq'
      show γ (depth q) * _ = _
      rw [hγlow _ hq'.le, zero_mul, zero_mul]
  -- the derivative of the shears along the arcs
  have htan : ∀ (a : P.pts) (u s : ℝ), fderiv ℝ (H u) (arc top c a.1.1 s)
      (deriv (arc top c a.1.1) s) = deriv (arc top (c + u * (c' - c)) a.1.1) s := by
    intro a u s
    have h1 : HasDerivAt (fun s => H u (arc top c a.1.1 s))
        (fderiv ℝ (H u) (arc top c a.1.1 s) (deriv (arc top c a.1.1) s)) s :=
      ((hHu u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((contDiff_arc top c a.1.1).differentiable (by simp) s).hasDerivAt
    have e : (fun s => H u (arc top c a.1.1 s)) = arc top (c + u * (c' - c)) a.1.1 :=
      funext fun s => hHarc a u s
    rw [e] at h1
    exact h1.deriv.symm
  have hfr : ∀ (a : P.pts), ∀ s ∈ Icc (0 : ℝ) 1, ∀ (u : ℝ) (v : ℝ × ℝ),
      fderiv ℝ (H u) (arc top c a.1.1 s) (arcFraming v s) = arcFraming v s := by
    intro a s hs u v
    set q₀ := arc top c a.1.1 s with hq₀
    set ν := arcFraming v s with hν
    have hν3 : ν.2.2 = 0 := rfl
    have hline : HasDerivAt (fun ε : ℝ => q₀ + ε • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add q₀
    have h1 : HasDerivAt (fun ε : ℝ => H u (q₀ + ε • ν)) (fderiv ℝ (H u) q₀ ν) 0 := by
      have hd : HasFDerivAt (H u) (fderiv ℝ (H u) q₀) (q₀ + (0 : ℝ) • ν) := by
        rw [zero_smul, add_zero]
        exact ((hHu u).differentiable (by simp) q₀).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hline
    have hline' : HasDerivAt (fun ε : ℝ => H u q₀ + ε • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add (H u q₀)
    have htend : Filter.Tendsto (fun ε : ℝ => q₀ + ε • ν) (𝓝 0) (𝓝 q₀) := by
      have := hline.continuousAt.tendsto
      simpa using this
    have h2 : (fun ε : ℝ => H u (q₀ + ε • ν)) =ᶠ[𝓝 0] fun ε => H u q₀ + ε • ν := by
      filter_upwards [htend.eventually (hΦnear a s hs)] with ε hε
      have hd : depth (q₀ + ε • ν) = depth q₀ := by
        show outward top * (level top - (q₀ + ε • ν).2.2) = outward top * (level top - q₀.2.2)
        have : (q₀ + ε • ν).2.2 = q₀.2.2 := by
          simp [hν3]
        rw [this]
      have hΦeq : Φ (q₀ + ε • ν) = Φ q₀ := by
        rw [hε, (hΦnear a s hs).self_of_nhds, hd]
      show ((q₀ + ε • ν).1 + u * (c' - c) * Φ (q₀ + ε • ν), (q₀ + ε • ν).2.1, (q₀ + ε • ν).2.2) =
        (q₀.1 + u * (c' - c) * Φ q₀, q₀.2.1, q₀.2.2) + ε • ν
      rw [hΦeq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      · simp only [Prod.snd_add, Prod.smul_snd]
    exact h1.unique (hline'.congr_of_eventuallyEq h2)
  have hmap : ∀ (a : P.pts) (u : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ (α b e : ℝ) (v : ℝ × ℝ),
      fderiv ℝ (H u) (arc top c a.1.1 s) (α • deriv (arc top c a.1.1) s) =
        α • deriv (arc top (c + u * (c' - c)) a.1.1) s ∧
      fderiv ℝ (H u) (arc top c a.1.1 s) (b • arcFraming v s + e • deriv (arc top c a.1.1) s) =
        b • arcFraming v s + e • deriv (arc top (c + u * (c' - c)) a.1.1) s := by
    intro a u s hs α b e v
    constructor
    · rw [map_smul, htan]
    · rw [map_add, map_smul, map_smul, htan, hfr a s hs]
  have hD : E.figure.2 = ∅ := by rw [hE, Boundary.arcsFigure_snd]
  have hsupp : ∀ q ∈ E.support, ∃ a : P.pts, ∃ s ∈ Icc (0 : ℝ) 1, q = arc top c a.1.1 s := by
    intro q hq
    rw [Diagram.support_eq_image_fst E hD, hE, Boundary.arcsFigure_fst] at hq
    obtain ⟨_, ⟨a, ha, s, hs, α, hα, b, hb, e, rfl⟩, rfl⟩ := hq
    exact ⟨⟨a, ha⟩, s, hs, rfl⟩
  refine Diagram.isotopic_of_maps_of_no_coupon hD hH (fun p => ?_) (fun u q hq => ?_)
    (fun u hu => ⟨?_, ?_, ?_, ?_⟩) ?_
  · show (p.1 + 0 * (c' - c) * Φ p, p.2.1, p.2.2) = p
    simp
  · have hΦ0 : Φ q = 0 := by
      show γ (depth q) * ∑ a : P.pts, χ a q * a.1.1.2 = 0
      rw [Finset.sum_eq_zero (fun a _ => by rw [(hχF a).self_of_nhdsSet q hq, zero_mul]),
        mul_zero]
    show (q.1 + u * (c' - c) * Φ q, q.2.1, q.2.2) = q
    rw [hΦ0]
    simp
  · intro q hq q' hq' h
    obtain ⟨a, s, hs, rfl⟩ := hsupp q hq
    obtain ⟨b, s', hs', rfl⟩ := hsupp q' hq'
    rw [hHarc, hHarc] at h
    have hcu := hc.combo hc' hu
    have hab : a = b := Subtype.ext (hcu.injOn a.2 b.2
      (arc_push_eq_of_eq (P.mem_openSquare _ a.2) (P.mem_openSquare _ b.2) h))
    subst hab
    rw [arc_injOn top _ a.1.1 hs hs' h]
  · refine ⟨1 / 6, by norm_num, fun q hq => ?_⟩
    have hΦ0 : Φ q = 0 := by
      show γ (depth q) * _ = 0
      have hd : depth q ≤ 1 / 6 ∨ 3 / 4 ≤ depth q := by
        show outward top * (level top - q.2.2) ≤ 1 / 6 ∨
          3 / 4 ≤ outward top * (level top - q.2.2)
        cases top
        · simp only [outward, level, Bool.false_eq_true, if_false]
          rcases hq with h | h
          · left
            linarith
          · right
            linarith
        · simp only [outward, level, if_true]
          rcases hq with h | h
          · right
            linarith
          · left
            linarith
      rcases hd with h | h
      · rw [hγlow _ h, zero_mul]
      · rw [hγhigh _ h, zero_mul]
    show (q.1 + u * (c' - c) * Φ q, q.2.1, q.2.2) = q
    rw [hΦ0]
    simp
  · intro q hq hqc
    obtain ⟨a, s, hs, rfl⟩ := hsupp q hq
    rw [hHarc]
    have hcu := hc.combo hc' hu
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [arc_start] at hqc
      have h := hqc.2
      cases top <;> simp [level] at h
    have hs1 : s ≠ 1 := by
      rintro rfl
      rw [arc_finish] at hqc
      have h := hqc.2
      cases top <;> simp [level] at h
    exact arc_mem_openCube_of_mem_Ioo top hcu.1 (P.mem_openSquare _ a.2) (hcu.2.1 _ a.2)
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
  · intro z hz
    rw [hE, Boundary.arcsFigure_fst] at hz
    obtain ⟨a, ha, s, hs, α, hα, b, hb, e, rfl⟩ := hz
    have hm := hmap ⟨a, ha⟩ u s hs (α * -outward a.2.2.2) b e a.2.1
    show LinearIndependent ℝ ![fderiv ℝ (H u) (arc top c a.1 s)
        ((α * -outward a.2.2.2) • deriv (arc top c a.1) s),
      fderiv ℝ (H u) (arc top c a.1 s) (b • arcFraming a.2.1 s + e • deriv (arc top c a.1) s)]
    rw [hm.1, hm.2]
    have hli := linearIndependent_deriv_arc_arcFraming top (c + u * (c' - c)) a.1
      (P.framing_ne_zero a ha) s
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro x y hxy
    have h := hli (x * (α * -outward a.2.2.2) + y * e) (y * b) (by
      rw [← hxy]
      simp only [smul_add, smul_smul, add_smul]
      abel)
    have hy : y = 0 := by
      rcases mul_eq_zero.1 h.2 with h' | h'
      · exact h'
      · exact absurd h' hb.ne'
    refine ⟨?_, hy⟩
    have hx := h.1
    rw [hy, zero_mul, add_zero] at hx
    have ho : outward a.2.2.2 ≠ 0 := by cases a.2.2.2 <;> simp [outward]
    rcases mul_eq_zero.1 hx with h' | h'
    · exact h'
    · exact absurd h' (mul_ne_zero hα.ne' (neg_ne_zero.2 ho))
  · rw [hE', hE]
    have e1 : c + 1 * (c' - c) = c' := by ring
    refine Prod.ext ?_ ?_
    · show (P.arcsFigure top c').1 = (fun z => (H 1 z.1, fderiv ℝ (H 1) z.1 z.2.1,
        fderiv ℝ (H 1) z.1 z.2.2.1, z.2.2.2)) '' (P.arcsFigure top c).1
      rw [Boundary.arcsFigure_fst, Boundary.arcsFigure_fst]
      ext w
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha, s, hs, α, hα, b, hb, e, rfl⟩
        refine ⟨_, ⟨a, ha, s, hs, α, hα, b, hb, e, rfl⟩, ?_⟩
        have hm := hmap ⟨a, ha⟩ 1 s hs (α * -outward a.2.2.2) b e a.2.1
        have hp := hHarc ⟨a, ha⟩ 1 s
        rw [e1] at hm hp
        show (H 1 (arc top c a.1 s), fderiv ℝ (H 1) (arc top c a.1 s)
            ((α * -outward a.2.2.2) • deriv (arc top c a.1) s),
          fderiv ℝ (H 1) (arc top c a.1 s)
            (b • arcFraming a.2.1 s + e • deriv (arc top c a.1) s), a.2.2.1) = _
        rw [hm.1, hm.2, hp]
      · rintro ⟨_, ⟨a, ha, s, hs, α, hα, b, hb, e, rfl⟩, rfl⟩
        refine ⟨a, ha, s, hs, α, hα, b, hb, e, ?_⟩
        have hm := hmap ⟨a, ha⟩ 1 s hs (α * -outward a.2.2.2) b e a.2.1
        have hp := hHarc ⟨a, ha⟩ 1 s
        rw [e1] at hm hp
        show (H 1 (arc top c a.1 s), fderiv ℝ (H 1) (arc top c a.1 s)
            ((α * -outward a.2.2.2) • deriv (arc top c a.1) s),
          fderiv ℝ (H 1) (arc top c a.1 s)
            (b • arcFraming a.2.1 s + e • deriv (arc top c a.1) s), a.2.2.1) = _
        rw [hm.1, hm.2, hp]
    · show (P.arcsFigure top c').2 = (fun w => (H 1 ∘ w.1, w.2)) '' (P.arcsFigure top c).2
      rw [Boundary.arcsFigure_snd, Boundary.arcsFigure_snd, image_empty]

end Push

end RibbonGraphB
