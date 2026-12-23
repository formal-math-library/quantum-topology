/-
Isotopies of boundary tangles of a surface lift to an open subset that contains the interior
and the end locus.
-/
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Lemmas.Skein.TangleEnds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies of tangles over an open subset that contains the interior

Let `V` be an open subset of a surface `N` which contains the interior of `N`, and `X` a part of
the boundary of `N` which lies in `V`.  A boundary tangle of `N` with end locus `X` lies in the
thickening of `V`: its bands meet the boundary only in their ends, which lie over `X`.  So the
stated tangles of `N` with end locus `X` are the stated tangles of `V` with end locus the part
of `X` in `V`, and this file shows that the isotopies are the same: an isotopy of `N` which
starts at a tangle of `V` is an isotopy of `V`.

The parametrisations of an isotopy are maps of the plane which may leave `V` away from the
bands; the closed bands are therefore reparametrised across, by a map which is the identity near
`[-1, 1]` and bounded (`Skein.closedClamp`), and the time is slowed down outside `[0, 1]`.

## Main statements

* `Skein.IsBandFamily.congr_of_eqOn`: a family of annuli depends on its maps only near the
  strips `ℝ × [-1, 1]`.
* `Skein.StatedTangle.IsotopicB.exists_lift_opens`: the lift of an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The clamp across a closed band -/

/-- A smooth function of the variable across a band which is the identity where `s ^ 2 ≤ 1 + η`
and vanishes where `s ^ 2 ≥ 1 + 2 η`. -/
def closedClamp (η s : ℝ) : ℝ :=
  s * (1 - Real.smoothTransition ((s ^ 2 - (1 + η)) / η))

theorem contDiff_closedClamp (η : ℝ) : ContDiff ℝ ∞ (closedClamp η) :=
  contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const η)))

theorem closedClamp_of_sq_le {η s : ℝ} (hη : 0 < η) (hs : s ^ 2 ≤ 1 + η) :
    closedClamp η s = s := by
  have h : (s ^ 2 - (1 + η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [closedClamp, Real.smoothTransition.zero_of_nonpos h, sub_zero, mul_one]

theorem abs_closedClamp_le {η : ℝ} (hη : 0 < η) (s : ℝ) : |closedClamp η s| ≤ 1 + η := by
  have h0 := Real.smoothTransition.nonneg ((s ^ 2 - (1 + η)) / η)
  have h1 := Real.smoothTransition.le_one ((s ^ 2 - (1 + η)) / η)
  rcases le_or_gt (1 + 2 * η) (s ^ 2) with hs | hs
  · have h : 1 ≤ (s ^ 2 - (1 + η)) / η := by
      rw [le_div_iff₀ hη]
      linarith
    rw [closedClamp, Real.smoothTransition.one_of_one_le h, sub_self, mul_zero, abs_zero]
    linarith
  · have hs' : |s| ≤ 1 + η :=
      abs_le.2 (abs_le_of_sq_le_sq' (show s ^ 2 ≤ (1 + η) ^ 2 by nlinarith) (by linarith))
    rw [closedClamp, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    calc |s| * (1 - Real.smoothTransition ((s ^ 2 - (1 + η)) / η)) ≤ |s| * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
      _ ≤ 1 + η := by rw [mul_one]; exact hs'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-! ### Annuli depend on their maps near the strips -/

/-- A family of smooth maps of period `1` which agrees with a family of annuli on the strips
`ℝ × U`, for an open set `U` which contains `[-1, 1]`, is a family of annuli. -/
theorem IsBandFamily.congr_of_eqOn {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {U : Set ℝ} (hU : IsOpen U)
    (h1 : ∀ t : ℝ, |t| ≤ 1 → t ∈ U) (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i))
    (hper : ∀ i s t, b' i (s + 1, t) = b' i (s, t))
    (heq : ∀ i s, ∀ t ∈ U, b' i (s, t) = b i (s, t)) : IsBandFamily I b' := by
  obtain ⟨-, -, hder, hemb, hint⟩ := hb
  refine ⟨hsm, hper, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩
  · have hev : b' i =ᶠ[𝓝 (s, t)] b i := by
      have hN : (univ : Set ℝ) ×ˢ U ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (hU.mem_nhds (h1 t ht))
      filter_upwards [hN] with q hq
      exact heq i q.1 q.2 hq.2
    rw [hev.mfderiv_eq]
    exact hder i s t ht
  · rw [heq i s t (h1 t ht), heq j s' t' (h1 t' ht')] at h
    exact hemb i j s t s' t' ht ht' h
  · rw [heq i s t (h1 t ht)]
    exact hint i s t ht

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A boundary tangle depends on its closed bands only through a family of annuli with the same
points. -/
theorem IsTangleParam.congr_closed {X : Set S} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c') (hset : bandSet c' = bandSet c) :
    IsTangleParam I X c' a := by
  obtain ⟨⟨-, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := h
  refine ⟨⟨hc, hsm, hder, hinj, hbd, ?_⟩, hends, hmono, ?_⟩
  · rw [hset]
    exact hdisj
  · rw [bandSystemSet, hset]
    exact hheight

/-! ### The lift of an isotopy -/

section Lift

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {V : TopologicalSpace.Opens N} {X : Set N} {L : Type*}

/-- **Isotopies lift to an open subset that contains the interior and the end locus.**  Let `V`
be an open subset of the surface `N` which contains the interior of `N` and the end locus `X`.
If the stated tangle `U` of `N` is the image of the stated tangle `T` of `V`, and `U` is
isotopic to `U'` in `N`, then `U'` is the image of a stated tangle `T'` of `V` to which `T` is
isotopic in `V`.  The end locus `Y` of `V` is the part of `X` in `V`. -/
theorem StatedTangle.IsotopicB.exists_lift_opens [Nonempty V]
    (hV : ∀ x : N, I.IsInteriorPoint x → x ∈ V) (hX : X ⊆ V) {Y : Set V}
    (hY : Y = Subtype.val ⁻¹' X) {T : StatedTangle I Y L} {U U' : StatedTangle I X L}
    (hT : U.1.1 = Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) '' T.1.1)
    (hTe : ∀ l, U.1.2 l = Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) '' T.1.2 l)
    (h : U.IsotopicB U') :
    ∃ T' : StatedTangle I Y L,
      U'.1.1 = Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) '' T'.1.1 ∧
        (∀ l, U'.1.2 l = Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) '' T'.1.2 l) ∧
        T.IsotopicB T' := by
  subst hY
  classical
  obtain ⟨n, m, c, a, σ, hdef, hpar, h0, h1⟩ := h
  -- a retraction onto the open subset, and the slowed time
  let r : N → V := fun x => if hx : x ∈ V then ⟨x, hx⟩ else Classical.arbitrary V
  have hr : ∀ x : N, x ∈ V → ((r x : V) : N) = x := fun x hx => by simp [r, hx]
  have hS : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hint : ∀ p : N × ℝ, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p → p.1 ∈ V := by
    intro p hp
    refine hV p.1 ?_
    by_contra hb
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
    exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp
      (TangleStack.mem_boundary_prod_real_iff.2 hb)
  -- the room across the closed bands
  obtain ⟨η, hη, hroom⟩ : ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t s, |s| ≤ 1 + η →
      (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c u i (t, s)) := by
    let W : Set (ℝ × ℝ × ℝ) := ⋂ i, (fun q : ℝ × ℝ × ℝ => c q.1 i q.2) ⁻¹'
      (I.prod 𝓘(ℝ, ℝ)).interior (N × ℝ)
    have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
      ((I.prod 𝓘(ℝ, ℝ)).isOpen_interior (M := N × ℝ) (n := ∞) (by simp)).preimage
        (hdef.1 i).continuous
    let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hKW : K ⊆ W := fun q hq => mem_iInter.2 fun i =>
      (hpar q.1 hq.1).1.1.2.2.2.2 i q.2.1 q.2.2 (abs_le.2 hq.2.2)
    obtain ⟨ρ, hρ, hsub⟩ := hK.exists_thickening_subset_open hW hKW
    refine ⟨ρ / 2, half_pos hρ, fun u hu i t s hs => ?_⟩
    have hper : Function.Periodic (fun t' : ℝ => c u i (t', s)) 1 := fun t' =>
      (hpar u hu).1.1.2.1 i t' s
    obtain ⟨t₀, ht₀, ht₀e⟩ := hper.exists_mem_Ico₀ zero_lt_one t
    have hmem : ((u, t₀, s) : ℝ × ℝ × ℝ) ∈ Metric.thickening ρ K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, t₀, max (-1) (min 1 s)), ⟨hu, ⟨ht₀.1, ht₀.2.le⟩, le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
      rw [abs_le] at hs
      have h3 : |s - max (-1) (min 1 s)| ≤ ρ / 2 := by
        rw [abs_le]
        rcases le_total s (-1) with h4 | h4
        · rw [max_eq_left ((min_le_right _ _).trans h4)]
          constructor <;> linarith
        · rcases le_total s 1 with h5 | h5
          · rw [min_eq_right h5, max_eq_right h4, sub_self]
            constructor <;> linarith
          · rw [min_eq_left h5, max_eq_right (by norm_num)]
            constructor <;> linarith
      have h4 : (0 : ℝ) ≤ ρ / 2 := (half_pos hρ).le
      rw [max_eq_right (le_max_of_le_right (abs_nonneg _)), max_eq_right (abs_nonneg _)]
      linarith
    have h5 := mem_iInter.1 (hsub hmem) i
    change (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c u i (t₀, s)) at h5
    have h6 : c u i (t, s) = c u i (t₀, s) := ht₀e
    rw [h6]
    exact h5
  -- the closed bands, clamped across
  let c' : ℝ → Fin n → ℝ × ℝ → N × ℝ := fun u i p =>
    c (Real.smoothTransition u) i (p.1, closedClamp η p.2)
  have hc'V : ∀ u i p, (c' u i p).1 ∈ V := fun u i p =>
    hint _ (hroom _ (hS u) i p.1 _ (abs_closedClamp_le hη p.2))
  have hc'eq : ∀ u i t s, s ^ 2 ≤ 1 + η →
      c' u i (t, s) = c (Real.smoothTransition u) i (t, s) := by
    intro u i t s hs
    show c (Real.smoothTransition u) i (t, closedClamp η s) = _
    rw [closedClamp_of_sq_le hη hs]
  have hc'sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => c' q.1 i q.2 := fun i =>
    (hdef.1 i).comp (contMDiff_iff_contDiff.2
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          ((contDiff_closedClamp η).comp (contDiff_snd.comp contDiff_snd)))) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun q : ℝ × ℝ × ℝ => (Real.smoothTransition q.1, q.2.1, closedClamp η q.2.2))
  have hpar' : ∀ u : ℝ, IsTangleParam I X (c' u) (a (Real.smoothTransition u)) := by
    intro u
    have hp := hpar _ (hS u)
    refine hp.congr_closed (hp.1.1.congr_of_eqOn (U := {s : ℝ | s ^ 2 < 1 + η})
      (isOpen_lt (continuous_pow 2) continuous_const) (fun t ht => ?_) (fun i => ?_)
      (fun i s t => hp.1.1.2.1 i s _) fun i s t ht => hc'eq u i s t (le_of_lt ht)) ?_
    · have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
      show t ^ 2 < 1 + η
      linarith
    · exact (hc'sm i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p))
    · ext x
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s, t, ht, (hc'eq u i s t (by
          have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
          linarith)).symm⟩
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s, t, ht, hc'eq u i s t (by
          have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
          linarith)⟩
  -- the bands with ends lie over the open subset
  have haV : ∀ u j, ∀ p ∈ bandRect, (a (Real.smoothTransition u) j p).1 ∈ V := by
    intro u j p hp
    have hpu := hpar _ (hS u)
    by_cases hb : a (Real.smoothTransition u) j p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (N × ℝ)
    · have ht : p.1 ∈ ({0, 1} : Set ℝ) := (hpu.1.2.2.2.2.1 j p hp).1 hb
      exact hX (hpu.2.1 j p.1 ht p.2 hp.2).1
    · exact hint _ (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
  -- the lifted family
  let ĉ : ℝ → Fin n → ℝ × ℝ → V × ℝ := fun u i p => (r (c' u i p).1, (c' u i p).2)
  let â : ℝ → Fin m → ℝ × ℝ → V × ℝ := fun u j p =>
    (r (a (Real.smoothTransition u) j p).1, (a (Real.smoothTransition u) j p).2)
  have hĉ : ∀ u i p, (((ĉ u i p).1 : N), (ĉ u i p).2) = c' u i p := fun u i p =>
    Prod.ext (hr _ (hc'V u i p)) rfl
  have hâ : ∀ u j, ∀ p ∈ bandRect,
      (((â u j p).1 : N), (â u j p).2) = a (Real.smoothTransition u) j p := fun u j p hp =>
    Prod.ext (hr _ (haV u j p hp)) rfl
  have hparN : ∀ u : ℝ, IsTangleParam I X (fun i p => (((ĉ u i p).1 : N), (ĉ u i p).2))
      (fun j p => (((â u j p).1 : N), (â u j p).2)) := by
    intro u
    have e : (fun i p => (((ĉ u i p).1 : N), (ĉ u i p).2)) = c' u :=
      funext fun i => funext fun p => hĉ u i p
    rw [e]
    exact (hpar' u).congr_arcs fun j p hp => hâ u j p hp
  have hparV : ∀ u : ℝ, IsTangleParam I (Subtype.val ⁻¹' X : Set V) (ĉ u) (â u) := fun u =>
    IsTangleParam.of_thickened_val (hparN u)
  have hdefV : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) ĉ â := by
    refine ⟨fun i => contMDiff_thickened_of_val ?_, fun j q hq =>
      contMDiffWithinAt_thickened_of_val ?_⟩
    · have e : (fun q : ℝ × ℝ × ℝ => (((ĉ q.1 i q.2).1 : N), (ĉ q.1 i q.2).2)) =
          fun q => c' q.1 i q.2 := funext fun q => hĉ _ _ _
      rw [e]
      exact hc'sm i
    · have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × ℝ × ℝ => a (Real.smoothTransition q.1) j q.2) (univ ×ˢ bandRect) :=
        (hdef.2 j).comp (contMDiff_iff_contDiff.2
          ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd) :
          ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
            fun q : ℝ × ℝ × ℝ => (Real.smoothTransition q.1, q.2)).contMDiffOn
          fun q hq => ⟨mem_univ _, hq.2⟩
      exact (hsm q hq).congr (fun q' hq' => hâ _ j _ hq'.2) (hâ _ j _ hq.2)
  -- the bands and the ends of the lifted family, read in the surface
  have hinj : Function.Injective (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) :=
    Subtype.val_injective.prodMap Function.injective_id
  have hbands : ∀ u : ℝ, Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ''
      bandSystemSet (ĉ u) (â u) =
        bandSystemSet (c (Real.smoothTransition u)) (a (Real.smoothTransition u)) := by
    intro u
    rw [← TangleStack.bandSystemSet_comp]
    have e1 : bandSet (fun i => Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ∘ ĉ u i) =
        bandSet (c (Real.smoothTransition u)) := by
      ext x
      have hsq : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 ≤ 1 + η := fun t ht => by
        have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
        linarith
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s, t, ht, ((hĉ u i (s, t)).trans (hc'eq u i s t (hsq t ht))).symm⟩
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s, t, ht, (hĉ u i (s, t)).trans (hc'eq u i s t (hsq t ht))⟩
    have e2 : arcBandSet (fun j => Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ∘ â u j) =
        arcBandSet (a (Real.smoothTransition u)) := by
      unfold arcBandSet
      exact iUnion_congr fun j => image_congr fun p hp => hâ u j p hp
    rw [bandSystemSet, bandSystemSet, e1, e2]
  have hends : ∀ (u : ℝ) (l : L), Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ''
      bandEnds (â u) σ l = bandEnds (a (Real.smoothTransition u)) σ l := by
    intro u l
    rw [← TangleStack.bandEnds_comp]
    have h0r : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect := fun s hs =>
      ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    have h1r : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ bandRect := fun s hs =>
      ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    ext x
    constructor
    · rintro ⟨j, s, hs, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
      · exact ⟨j, s, hs, Or.inl ⟨e, (hâ u j _ (h0r s hs)).symm⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨e, (hâ u j _ (h1r s hs)).symm⟩⟩
    · rintro ⟨j, s, hs, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
      · exact ⟨j, s, hs, Or.inl ⟨e, hâ u j _ (h0r s hs)⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨e, hâ u j _ (h1r s hs)⟩⟩
  have hT0 : T.1 = (bandSystemSet (ĉ 0) (â 0), bandEnds (â 0) σ) := by
    refine Prod.ext (hinj.image_injective ?_) (funext fun l => hinj.image_injective ?_)
    · rw [← hT, hbands 0, Real.smoothTransition.zero, h0]
    · rw [← hTe l, hends 0 l, Real.smoothTransition.zero, h0]
  refine ⟨⟨(bandSystemSet (ĉ 1) (â 1), bandEnds (â 1) σ), n, m, ĉ 1, â 1, σ, hparV 1, rfl,
    rfl⟩, ?_, fun l => ?_, n, m, ĉ, â, σ, hdefV, fun u _ => hparV u, hT0, rfl⟩
  · show U'.1.1 = Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) '' bandSystemSet (ĉ 1) (â 1)
    rw [hbands 1, Real.smoothTransition.one, h1]
  · show U'.1.2 l = Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) '' bandEnds (â 1) σ l
    rw [hends 1 l, Real.smoothTransition.one, h1]

end Lift

end Skein
