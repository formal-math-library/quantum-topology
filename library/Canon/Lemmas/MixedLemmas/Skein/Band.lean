/-
Links of a marked surface with the same centre lines, one inside the other.
-/
import Canon.Lemmas.Skein.Fibred.ChartFamily
import Canon.Lemmas.Skein.RelFibred.CoreMatching
import Canon.Lemmas.Skein.Wall.Reparam
import Canon.Lemmas.MixedLemmas.Skein.SubStrip
import Canon.Lemmas.MixedLemmas.Skein.UntwistedPart

/-!
# Links with the same centre lines

A link of a marked surface which lies inside another one, with the same centre lines, is isotopic
to it: its bands are widened inside the bands of the other link.

## Main results

* `MixedLemmas.Skein.mk_eq_mk_of_subset`: such links have the same class.
-/

open Set Function _root_.Skein
open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas.Skein

/-! ### The parts of a system of bands -/

section

variable {M : Type*} {n m : ℕ}

/-- The parts of the annuli `c i` and of the rectangles `a j` at the levels in `S` across them. -/
def levelPiece (S : Set ℝ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) :
    Fin n ⊕ Fin m → Set M :=
  Sum.elim (fun i => c i '' (univ ×ˢ S)) fun j => a j '' (Icc 0 1 ×ˢ S)

/-- The centre lines of a system of bands are its parts at the level zero. -/
theorem iUnion_levelPiece_zero (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) :
    ⋃ x, levelPiece {0} c a x = relCoreSet c a := by
  ext x
  simp [levelPiece, relCoreSet, and_assoc]

/-- A system of bands is the union of its parts at all levels. -/
theorem iUnion_levelPiece (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) :
    ⋃ x, levelPiece (Icc (-1) 1) c a x = bandSystemSet c a := by
  rw [iUnion_sum, bandSystemSet, bandSet_eq_iUnion]
  rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The parts of the bands of a system at compact connected levels are connected, closed and
pairwise disjoint. -/
theorem levelPiece_props [T2Space M] {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (h : IsBandSystem I c a) {S : Set ℝ} (hS : S ⊆ Icc (-1) 1) (hSk : IsCompact S)
    (hSc : IsConnected S) : (∀ x, IsConnected (levelPiece S c a x)) ∧
      (∀ x, IsClosed (levelPiece S c a x)) ∧ Pairwise (Disjoint on levelPiece S c a) := by
  have hac : ∀ j, ContinuousOn (a j) (Icc 0 1 ×ˢ S) := fun j =>
    (h.2.1 j).continuousOn.mono (prod_mono_right hS)
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j)
    · exact (isConnected_univ.prod hSc).image _ (h.1.1 i).continuous.continuousOn
    · exact ((isConnected_Icc zero_le_one).prod hSc).image _ (hac j)
  · rintro (i | j)
    · have h1 : c i '' (univ ×ˢ S) = c i '' (Icc 0 1 ×ˢ S) := by
        refine subset_antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
        rintro _ ⟨p, hp, rfl⟩
        have h2 : Function.Periodic (fun t s => c i (t, s)) 1 := fun t => funext fun s =>
          h.1.2.1 i t s
        obtain ⟨t, ht, h3⟩ := h2.exists_mem_Ico₀ one_pos p.1
        exact ⟨(t, p.2), ⟨Ico_subset_Icc_self ht, hp.2⟩, (congrFun h3 p.2).symm⟩
      show IsClosed (c i '' (univ ×ˢ S))
      exact h1 ▸ ((isCompact_Icc.prod hSk).image (h.1.1 i).continuous).isClosed
    · exact ((isCompact_Icc.prod hSk).image_of_continuousOn (hac j)).isClosed
  · have hca : ∀ i j, Disjoint (levelPiece S c a (.inl i)) (levelPiece S c a (.inr j)) := fun i j =>
      h.2.2.2.2.2.mono (by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨i, p.1, p.2, abs_le.2 (hS hp.2), rfl⟩)
        ((image_mono (prod_mono_right hS)).trans (subset_iUnion (fun j => a j '' bandRect) j))
    rintro (i | j) (i' | j') hne
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact hne (congrArg Sum.inl (h.1.2.2.2.1 i i' p.1 p.2 q.1 q.2 (abs_le.2 (hS hp.2))
        (abs_le.2 (hS hq.2)) e.symm).1)
    · exact hca i j'
    · exact (hca i' j).symm
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact hne (congrArg Sum.inr (h.2.2.2.1 j j' p ⟨hp.1, hS hp.2⟩ q ⟨hq.1, hS hq.2⟩ e.symm).1)

/-! ### Bands inside bands -/

/-- A map that carries each unit step along the strip to a unit step does so for all integers. -/
theorem apply_add_int {f : ℝ × ℝ → ℝ × ℝ} (h : ∀ x, f (x.1 + 1, x.2) = f x + (1, 0)) (s t : ℝ)
    (k : ℤ) : f (s + k, t) = f (s, t) + ((k : ℝ), 0) := by
  have h1 : Function.Periodic (fun s => f (s, t) - (s, 0)) 1 := fun s => by
    ext <;> simp [h (s, t)]
  have h2 := h1.int_mul k s
  simp only [mul_one, sub_eq_sub_iff_add_eq_add] at h2
  have h3 : (s + k, (0 : ℝ)) = (s, 0) + ((k : ℝ), 0) := by simp
  rw [h3, ← add_assoc] at h2
  exact add_right_cancel (b := (s, (0 : ℝ))) (h2.trans (add_right_comm _ _ _))

/-- Closed bands inside closed bands, run through once in the same direction. -/
theorem isBandFamily_comp {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hs : ∀ i, ContDiff ℝ ∞ (Φ i)) (h : ∀ i, IsSubStrip univ (Φ i))
    (hper : ∀ i x, Φ i (x.1 + 1, x.2) = Φ i x + (1, 0)) : IsBandFamily I fun i => b i ∘ Φ i := by
  have hmem : ∀ {s t : ℝ}, |t| ≤ 1 → (s, t) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨trivial, abs_le.1 ht⟩
  have hin : ∀ i {s t : ℝ}, |t| ≤ 1 → |(Φ i (s, t)).2| ≤ 1 := fun i s t ht =>
    abs_le.2 ((h i).mapsTo (hmem ht)).2
  refine ⟨fun i => (hb.1 i).comp (hs i).contMDiff, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' he => ?_, fun i s t ht => hb.2.2.2.2 i _ _ (hin i ht)⟩
  · show b i (Φ i (s + 1, t)) = b i (Φ i (s, t))
    rw [hper i (s, t)]
    exact (hb.2.1 i _ _).symm ▸ by simp
  · have h1 := mfderiv_comp (s, t) (((hb.1 i) _).mdifferentiableAt (by simp))
      ((hs i).differentiable (by simp) (s, t)).mdifferentiableAt
    rw [h1, mfderiv_eq_fderiv]
    exact (hb.2.2.1 i _ _ (hin i ht)).comp ((h i).immersion _ (hmem ht))
  · obtain ⟨rfl, h2, k, hk⟩ := hb.2.2.2.1 i j _ _ _ _ (hin i ht) (hin j ht') he
    have h3 := (h i).injOn (hmem ht') (hmem ht) ((Prod.ext hk (by simpa using h2.symm)).trans
      (apply_add_int (hper i) s t k).symm)
    exact ⟨rfl, (congrArg Prod.snd h3).symm, k, congrArg Prod.fst h3⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F} {n m n' m' : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **A link inside a link**, with the same centres of its ends. -/
theorem isMarkedLinkParam_comp [IsManifold I ∞ F] (h : IsMarkedLinkParam I B c a)
    (hB : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hΦs : ∀ i, IsSubStrip univ (Φ i))
    (hper : ∀ i x, Φ i (x.1 + 1, x.2) = Φ i x + (1, 0)) (τ : Fin m' → Fin m) (hτ : Injective τ)
    {Λ : Fin m' → ℝ × ℝ → ℝ × ℝ} (hΛ : ∀ j, ContDiff ℝ ∞ (Λ j))
    (hΛs : ∀ j, IsSubStrip (Icc 0 1) (Λ j))
    (hend : ∀ j, ∀ p ∈ bandRect, (Λ j p).1 = 0 ∨ (Λ j p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) :
    IsMarkedLinkParam I B (fun i => c i ∘ Φ i) fun j => a (τ j) ∘ Λ j := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hh, hB', hU⟩ := h
  have himm : ∀ j, ∀ p ∈ bandRect, Injective (fderivWithin ℝ (Λ j) bandRect p) := fun j p hp => by
    rw [((hΛ j).differentiable (by simp) p).fderivWithin (uniqueDiffOn_bandRect p hp)]
    exact (hΛs j).immersion p hp
  have hm : ∀ j, MapsTo (Λ j) bandRect bandRect := fun j => (hΛs j).mapsTo
  -- an end goes to one end
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hfst : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (Λ j p).1 = (Λ j (p.1, 0)).1 := by
    intro j p hp he
    refine eq_of_continuousOn_of_forall_exists_intCast (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
      (d := fun s => (Λ j (p.1, s)).1)
      (continuous_fst.comp ((hΛ j).continuous.comp (by fun_prop))).continuousOn (fun s hs => ?_)
      hp.2 hz
    rcases (hend j _ (mem_bandRect_end he hs)).2 he with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  refine ⟨⟨isBandFamily_comp h1 hΦ hΦs hper, fun j => ?_, fun j p hp => ?_,
    fun i j p hp q hq e => ?_, fun j p hp => ?_, ?_⟩,
    fun j p hp q hq hpq he => ?_, fun j t ht => ?_, fun j => ?_⟩
  · exact (h2 (τ j)).comp (hΛ j).contMDiff.contMDiffOn (hm j)
  · show Injective (mfderivWithin _ _ (a (τ j) ∘ Λ j) bandRect p)
    rw [mfderivWithin_comp p ((h2 (τ j)).mdifferentiableOn (by simp) _ (hm j hp))
      ((hΛ j).differentiable (by simp) p).mdifferentiableAt.mdifferentiableWithinAt
      (hm j) (TangleStack.uniqueMDiffOn_bandRect p hp), mfderivWithin_eq_fderivWithin]
    exact (h3 (τ j) _ (hm j hp)).comp (himm j p hp)
  · obtain ⟨hij, hpq⟩ := h4 (τ i) (τ j) _ ((hm i) hp) _ (hm j hq) e
    obtain rfl := hτ hij
    exact ⟨rfl, (hΛs i).injOn hp hq hpq⟩
  · exact (h5 (τ j) _ (hm j hp)).trans (hend j p hp)
  · refine h6.mono ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨i, s, t, ht, rfl⟩
      exact ⟨i, _, _, abs_le.2 ((hΦs i).mapsTo ⟨trivial, abs_le.1 ht⟩).2, rfl⟩
    · rw [image_comp]
      exact (image_mono (hm j).image_subset).trans
        (subset_iUnion (fun j => a j '' bandRect) (τ j))
  · refine hh (τ j) _ (hm j hp) _ (hm j hq) ?_ ((hend j p hp).2 he)
    rw [hfst j p hp he, hfst j q hq (hpq ▸ he), hpq]
  · have h0 := mem_bandRect_end (t := t) ht hz
    have h7 : Λ j (t, 0) = ((Λ j (t, 0)).1, 0) := Prod.ext rfl ((hΛs j).core t h0.1)
    have h8 : (Λ j (t, 0)).1 ∈ ({0, 1} : Set ℝ) := (hend j _ h0).2 ht
    have h9 : (a (τ j) (Λ j (t, 0))).1 ∈ B := by
      rw [h7]
      rcases h8 with h8 | h8 <;> rw [h8]
      exacts [(hB (τ j)).1, (hB (τ j)).2]
    refine ⟨(t, 0), ⟨h0, rfl, h9⟩, fun q ⟨hq, hqt, hqB⟩ => (hΛs j).injOn hq h0 ?_⟩
    exact (hB' (τ j) _ h8).unique ⟨(hm j) hq, (hfst j q hq (hqt ▸ ht)).trans (by rw [hqt]),
      hqB⟩ ⟨(hm j) h0, rfl, h9⟩
  · exact isUntwistedBand_comp (hU (τ j)) (hΛ j).contDiffOn (hm j) (hΛs j).injOn
      (himm j) (hend j)

/-- A strip read in another one is immersed if it is. -/
theorem injective_fderiv_of_comp {T : Set ℝ} (hT : UniqueDiffOn ℝ (T ×ˢ Icc (-1 : ℝ) 1))
    {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : MapsTo f (T ×ˢ Icc (-1) 1) (T ×ˢ Icc (-1) 1)) {g g' : ℝ × ℝ → M}
    (hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g' (T ×ˢ Icc (-1) 1))
    (he : ∀ x ∈ T ×ˢ Icc (-1 : ℝ) 1, g' (f x) = g x) {x : ℝ × ℝ} (hx : x ∈ T ×ˢ Icc (-1 : ℝ) 1)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g (T ×ˢ Icc (-1) 1) x)) :
    Injective (fderiv ℝ f x) := by
  have hfd := hf.differentiable (by simp) x
  rw [mfderivWithin_congr (fun y hy => (he y hy).symm) (he x hx).symm,
    show (fun y => g' (f y)) = g' ∘ f from rfl, mfderivWithin_comp x
      (hg'.mdifferentiableOn (by simp) _ (hm hx)) hfd.mdifferentiableAt.mdifferentiableWithinAt hm
      (hT x hx).uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin,
    hfd.fderivWithin (hT x hx)] at hi
  exact Injective.of_comp hi

variable [IsManifold I ∞ M] [T2Space M]

/-- **Widening a rectangle inside a rectangle** with the same centre line. -/
theorem exists_rect_widening {g g' : ℝ × ℝ → M}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g bandRect) (hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g' bandRect)
    (hinj : InjOn g bandRect) (hinj' : InjOn g' bandRect)
    (hd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g bandRect p))
    (hd' : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g' bandRect p))
    (hend : ∀ p ∈ bandRect, ∀ q ∈ bandRect, g' q = g p →
      (q.1 = 0 ∨ q.1 = 1 ↔ p.1 = 0 ∨ p.1 = 1))
    (hcore : (fun s : ℝ => g (s, 0)) '' Icc 0 1 = (fun s : ℝ => g' (s, 0)) '' Icc 0 1)
    (hsub : g '' bandRect ⊆ g' '' bandRect) :
    ∃ Λ : ℝ → ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => Λ q.1 q.2) ∧
      (∀ u, IsSubStrip (Icc 0 1) (Λ u)) ∧
      (∀ u, ∀ p ∈ bandRect, (Λ u p).1 = 0 ∨ (Λ u p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) ∧
      (g' ∘ Λ 0) '' bandRect = g '' bandRect ∧ (g' ∘ Λ 1) '' bandRect = g' '' bandRect := by
  obtain ⟨ψ, hψ, hψm, hψg⟩ := exists_contDiffOn_rect_transition hg hg' hinj' hd' hsub
  obtain ⟨G, hG, hGψ⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn ψ hψ
  have hz : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t, (0 : ℝ)) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num, zero_le_one⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, (ψ (t, 0)).2 = 0 := fun t ht => by
    obtain ⟨t', ht', e⟩ := hcore.subset ⟨t, ht, rfl⟩
    rw [hinj' (hψm (hz ht)) (hz ht') ((hψg _ (hz ht)).trans e.symm)]
  set f : ℝ × ℝ → ℝ × ℝ := fun x => ((G x).1, (G x).2 - (G (x.1, 0)).2) with hfdef
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hfψ : ∀ x ∈ bandRect, f x = ψ x := fun x hx => by
    rw [hfdef]
    simp only [hGψ x hx, hGψ _ (hz hx.1), hc _ hx.1, sub_zero]
  have hfg : ∀ x ∈ bandRect, g' (f x) = g x := fun x hx => by rw [hfψ x hx, hψg x hx]
  have hfm : MapsTo f bandRect bandRect := fun x hx => hfψ x hx ▸ hψm hx
  obtain ⟨σ, H, hσ, hH, hHs, hH0, hH1, hHl, -⟩ := IsSubStrip.exists_widening (T := Icc 0 1)
    ⟨hfm, fun x hx y hy e => hinj hx hy (by rw [← hfg x hx, ← hfg y hy, e]), fun x hx =>
      injective_fderiv_of_comp uniqueDiffOn_bandRect hf hfm hg' hfg hx (hd x hx), fun t _ =>
      sub_self _⟩ hf (fun t => sub_self _) isPreconnected_Icc isCompact_Icc fun t ht => ⟨t, ht, rfl⟩
  refine ⟨H, hH, hHs, fun u p hp => ?_, image_congr fun x hx => ?_, ?_⟩
  · obtain ⟨l, hl, e⟩ := hHl u p
    have hp' : (p.1, l * p.2) ∈ bandRect := ⟨hp.1, abs_le.1 (by
      rw [abs_mul, abs_of_nonneg hl.1]
      exact mul_le_one₀ hl.2 (abs_nonneg _) (abs_le.2 hp.2))⟩
    rw [e]
    exact hend _ hp' _ (hfm hp') (hfg _ hp')
  · rw [comp_apply, hH0, hfg x hx]
  · refine subset_antisymm ?_ ?_
    · rw [image_comp]
      exact image_mono (hHs 1).mapsTo.image_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, ht, e⟩ := hcore.superset ⟨x.1, hx.1, rfl⟩
      have h1 : f (t, 0) = (x.1, 0) := hinj' (hfm (hz ht)) (hz hx.1) ((hfg _ (hz ht)).trans e)
      have h2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      refine ⟨(t, x.2 * σ), ⟨ht, abs_le.1 (by rw [abs_mul, hσ, mul_one]; exact abs_le.2 hx.2)⟩, ?_⟩
      rw [comp_apply, hH1, h1, mul_assoc, h2, mul_one]

/-- **Widening annuli inside annuli** with the same centre lines. -/
theorem exists_loop_widening {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (hcore : ∀ i s, b i (s, 0) = b' i (s, 0)) (i : Fin n)
    (hsub : band b i ⊆ band b' i) :
    ∃ Φ : ℝ → ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ q.1 q.2) ∧
      (∀ u, IsSubStrip univ (Φ u)) ∧ (∀ u x, Φ u (x.1 + 1, x.2) = Φ u x + (1, 0)) ∧
      (b' i ∘ Φ 0) '' (univ ×ˢ Icc (-1) 1) = band b i ∧
      (b' i ∘ Φ 1) '' (univ ×ˢ Icc (-1) 1) = band b' i := by
  obtain ⟨f, k, hf, hfk, hfb⟩ := hb.exists_contDiff_transition hb' hsub
  have hc : ∀ s, (f (s, 0)).2 = 0 ∧ ∃ k : ℤ, (f (s, 0)).1 - s = k := fun s => by
    obtain ⟨h1, h2⟩ := hfb s 0 (by simp)
    obtain ⟨-, h3, k, h4⟩ := hb'.2.2.2.1 i i s 0 (f (s, 0)).1 (f (s, 0)).2 (by simp) h1
      ((hcore i s).symm.trans h2.symm)
    exact ⟨h3.symm, k, by rw [h4, add_sub_cancel_left]⟩
  have hk1 : ∀ s t : ℝ, (f (s, 0)).1 - s = (f (t, 0)).1 - t := fun s t =>
    eq_of_continuousOn_of_forall_exists_intCast (d := fun s : ℝ => (f (s, 0)).1 - s)
      isPreconnected_univ ((continuous_fst.comp (hf.continuous.comp (by fun_prop))).sub
        continuous_id).continuousOn (fun s _ => (hc s).2) trivial trivial
  have hk : (k : ℝ) = 1 := by
    have h1 := hk1 1 0
    have h2 := congrArg Prod.fst (hfk 0 0)
    simp only [zero_add, Prod.fst_add] at h2
    linarith
  rw [hk] at hfk
  have hfs : ∀ x ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, b' i (f x) = b i x := fun x hx =>
    (hfb x.1 x.2 (abs_le.2 hx.2)).2
  have hfm : MapsTo f (univ ×ˢ Icc (-1) 1) (univ ×ˢ Icc (-1) 1) := fun x hx =>
    ⟨trivial, abs_le.1 (hfb x.1 x.2 (abs_le.2 hx.2)).1⟩
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  have hfi : InjOn f (univ ×ˢ Icc (-1) 1) := fun x hx y hy e => by
    obtain ⟨-, h1, l, h2⟩ := hb.2.2.2.1 i i x.1 x.2 y.1 y.2 (abs_le.2 hx.2) (abs_le.2 hy.2)
      ((hfs x hx).symm.trans ((congrArg (b' i) e).trans (hfs y hy)))
    have h3 := apply_add_int (fun x => hfk x.1 x.2) x.1 x.2 l
    rw [show (x.1 + l, x.2) = y from Prod.ext h2.symm h1, ← e] at h3
    have h4 : (l : ℝ) = 0 := by simpa using congrArg Prod.fst h3
    exact Prod.ext (by rw [h2, h4, add_zero]) h1
  obtain ⟨σ, H, hσ, hH, hHs, hH0, hH1, -, hHk⟩ := IsSubStrip.exists_widening (T := univ)
    ⟨hfm, hfi, fun x hx => injective_fderiv_of_comp hu hf hfm (hb'.1 i).contMDiffOn hfs hx (by
      rw [mfderivWithin_eq_mfderiv (hu x hx).uniqueMDiffWithinAt
        ((hb.1 i).mdifferentiableAt (by simp))]
      exact hb.2.2.1 i x.1 x.2 (abs_le.2 hx.2)), fun t _ => (hc t).1⟩ hf (fun t => (hc t).1)
    isPreconnected_univ (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t _ => by
      have h1 : Function.Periodic (fun t s => (f (t, s)).2) 1 := fun t => funext fun s => by
        simp [hfk t s]
      obtain ⟨y, hy, h2⟩ := h1.exists_mem_Ico₀ one_pos t
      exact ⟨y, Ico_subset_Icc_self hy, h2⟩
  refine ⟨H, hH, hHs, hHk 1 fun x => hfk x.1 x.2, image_congr fun x hx => ?_, ?_⟩
  · rw [comp_apply, hH0, hfs x hx]
  · refine subset_antisymm ?_ ?_
    · rw [image_comp]
      exact image_mono (hHs 1).mapsTo.image_subset
    · rintro _ ⟨x, hx, rfl⟩
      have h2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      refine ⟨(x.1 - (f (0, 0)).1, x.2 * σ), ⟨trivial, abs_le.1 (by
        rw [abs_mul, hσ, mul_one]; exact abs_le.2 hx.2)⟩, congrArg (b' i) (Prod.ext ?_ ?_)⟩
      · rw [hH1]
        linarith [hk1 (x.1 - (f (0, 0)).1) 0]
      · rw [hH1]
        linear_combination x.2 * h2

/-! ### Links inside links -/

variable {c' : Fin n' → ℝ × ℝ → F × ℝ}
  {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- Centre lines of rectangles of two links with the same centre lines meet centre lines of
rectangles. -/
theorem exists_levelPiece_inter (h : IsMarkedLinkParam I B c a) (h' : IsMarkedLinkParam I B c' a')
    (hcore : relCoreSet c a = relCoreSet c' a') (j : Fin m) :
    ∃ j', (levelPiece {0} c a (.inr j) ∩ levelPiece {0} c' a' (.inr j')).Nonempty := by
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inl rfl) ⟨by norm_num, zero_le_one⟩
  have hj : a j (0, 0) ∈ relCoreSet c' a' := hcore ▸ Or.inr ⟨j, 0, le_rfl, zero_le_one, rfl⟩
  rcases hj with ⟨i, s, e⟩ | ⟨j', s, hs0, hs1, e⟩
  · have h1 := h'.1.1.2.2.2.2 i s 0 (by simp)
    rw [e] at h1
    exact absurd ((h.1.2.2.2.2.1 j _ hz).2 (.inl rfl))
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h1)
  · exact ⟨j', a j (0, 0), ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩, (s, 0),
      ⟨⟨hs0, hs1⟩, rfl⟩, e⟩

/-- **A link inside a link** with the same centre lines, whose ends are centred over the marked
points, is isotopic to it. -/
theorem mk_eq_mk_of_subset [IsManifold I ∞ F] [T2Space F] {L L' : MarkedLink I B}
    (h : IsMarkedLinkParam I B c a) (h' : IsMarkedLinkParam I B c' a')
    (hL : L.1 = bandSystemSet c a) (hL' : L'.1 = bandSystemSet c' a')
    (hB : ∀ j, (a' j (0, 0)).1 ∈ B ∧ (a' j (1, 0)).1 ∈ B)
    (hcore : relCoreSet c a = relCoreSet c' a') (hsub : L.1 ⊆ L'.1) :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  have h0 : ({0} : Set ℝ) ⊆ Icc (-1) 1 := by simp
  obtain ⟨hP, hPc, hPd⟩ := levelPiece_props h.1 h0 isCompact_singleton isConnected_singleton
  obtain ⟨hP', hPc', hPd'⟩ := levelPiece_props h'.1 h0 isCompact_singleton isConnected_singleton
  obtain ⟨-, hQc', hQd'⟩ := levelPiece_props h'.1 subset_rfl isCompact_Icc
    (isConnected_Icc (by norm_num))
  obtain ⟨σ, τ, hσ, hτ⟩ := RelFibred.exists_equiv_sum_of_iUnion_eq hP hPc hPd hP' hPc' hPd'
    (by rw [iUnion_levelPiece_zero, iUnion_levelPiece_zero, hcore])
    (exists_levelPiece_inter h h' hcore) (exists_levelPiece_inter h' h hcore.symm)
  -- the annuli in the parameters of the centre lines of the second link
  have hrange : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → F × ℝ) i,
      (range fun s : ℝ => b i (s, 0)) = b i '' (univ ×ˢ {0}) := fun b i => by
    ext x
    simp
  have hU : (⋃ i, range fun s : ℝ => c i (s, 0)) = ⋃ i, range fun s : ℝ => c' i (s, 0) := by
    simp only [hrange]
    exact (iUnion_congr hσ).trans (σ.surjective.iUnion_comp fun i => c' i '' (univ ×ˢ {0}))
  obtain ⟨c₁, hc₁, hset, hcore₁⟩ := Fibred.exists_bands_of_iUnion_range_eq
    (Fibred.isCoreSystem_of_isBandFamily h.1.1) (Fibred.isCoreSystem_of_isBandFamily h'.1.1) hU
    h.1.1 fun _ _ => rfl
  -- each band lies in the band with the same centre line
  have hmem : ∀ {s : Set (F × ℝ)} x, IsPreconnected s → s ⊆ L.1 →
      (s ∩ levelPiece {0} c' a' x).Nonempty → s ⊆ levelPiece (Icc (-1) 1) c' a' x := by
    intro s x hs hsL hne
    refine FinitePieces.subset_of_inter_nonempty hQc' hQd' hs
      (hsL.trans (hsub.trans (hL'.trans (iUnion_levelPiece c' a').symm).subset))
      (hne.mono (inter_subset_inter_right _ ?_))
    rcases x with i | j <;> exact image_mono (prod_mono_right h0)
  have hci : ∀ i, band c₁ i ⊆ band c' i := fun i => by
    refine hmem (.inl i) (hc₁.isConnected_band i).isPreconnected ?_
      ⟨c₁ i (0, 0), ⟨(0, 0), ⟨trivial, by simp⟩, rfl⟩, (0, 0), ⟨trivial, rfl⟩, (hcore₁ i 0).symm⟩
    rw [hL, bandSystemSet, ← hset, bandSet_eq_iUnion c₁]
    exact (subset_iUnion (band c₁) i).trans subset_union_left
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have haj : ∀ j, a j '' bandRect ⊆ a' (τ j) '' bandRect := fun j => by
    refine hmem (.inr (τ j)) ((isPreconnected_Icc.prod isPreconnected_Icc).image _
      (h.1.2.1 j).continuousOn) ?_ ⟨a j (0, 0), mem_image_of_mem _ (prod_mono_right h0 hz),
        (hτ j).subset (mem_image_of_mem _ hz)⟩
    rw [hL]
    exact (subset_iUnion (fun j => a j '' bandRect) j).trans subset_union_right
  choose Φ hΦ hΦs hΦp hΦ0 hΦ1 using fun i => exists_loop_widening hc₁ h'.1.1 hcore₁ i (hci i)
  have hline : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → F × ℝ) j,
      (fun s : ℝ => b j (s, 0)) '' Icc 0 1 = b j '' (Icc 0 1 ×ˢ {0}) := fun b j => by
    ext x
    simp [and_assoc]
  choose Λ hΛ hΛs hΛe hΛ0 hΛ1 using fun j => exists_rect_widening (h.1.2.1 j) (h'.1.2.1 (τ j))
    (fun p hp q hq e => (h.1.2.2.2.1 j j p hp q hq e).2)
    (fun p hp q hq e => (h'.1.2.2.2.1 (τ j) (τ j) p hp q hq e).2) (h.1.2.2.1 j) (h'.1.2.2.1 (τ j))
    (fun p hp q hq e => (h'.1.2.2.2.2.1 (τ j) q hq).symm.trans (e ▸ h.1.2.2.2.2.1 j p hp))
    (by rw [hline, hline]; exact hτ j) (haj j)
  refine Quot.sound ⟨n', m, fun u i => c' i ∘ Φ i u, fun u j => a' (τ j) ∘ Λ j u,
    ⟨fun i => (h'.1.1.1 i).comp (hΦ i).contMDiff, fun j => (h'.1.2.1 (τ j)).comp
      (hΛ j).contMDiff.contMDiffOn fun q hq => (hΛs j q.1).mapsTo hq.2⟩,
    fun u _ => isMarkedLinkParam_comp h' hB
      (fun i => (hΦ i).comp (contDiff_const.prodMk contDiff_id)) (fun i => hΦs i u)
      (fun i => hΦp i u) τ τ.injective (fun j => (hΛ j).comp (contDiff_const.prodMk contDiff_id))
      (fun j => hΛs j u) fun j => hΛe j u, ?_, ?_⟩
  · rw [hL, bandSystemSet, bandSystemSet, ← hset, bandSet_eq_iUnion, bandSet_eq_iUnion]
    exact congrArg₂ _ (iUnion_congr fun i => (hΦ0 i).symm) (iUnion_congr fun j => (hΛ0 j).symm)
  · rw [hL', bandSystemSet, bandSystemSet, bandSet_eq_iUnion, bandSet_eq_iUnion]
    exact congrArg₂ _ (iUnion_congr fun i => (hΦ1 i).symm)
      ((τ.surjective.iUnion_comp fun j => a' j '' bandRect).symm.trans
        (iUnion_congr fun j => (hΛ1 j).symm))

end MixedLemmas.Skein
