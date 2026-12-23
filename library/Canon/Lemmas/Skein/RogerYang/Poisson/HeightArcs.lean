/-
Generalized framed links over immersed arcs of the surface, given by their heights.
-/
import Canon.Skein.RogerYang.Simple
import Canon.Lemmas.Skein.RogerYangStack

/-!
# Vertical bands over arcs

Immersed arcs of the surface from puncture to puncture carry generalized framed links with
vertical bands as soon as heights are chosen that keep the bands apart at every double point of
the arcs, their ends at the punctures included.  Smooth families of such data give isotopies;
two choices of heights with the same order at every double point interpolate linearly, so the
isotopy class depends on this order alone.  When the interiors of the arcs are embedded and
disjoint only the order of the ends at each puncture matters and the link is crossingless.

## Main definitions and statements

* `Skein.RogerYang.Poisson.IsArcSystem V k`, `IsHeights k G`, `heightBand k G`.
* `Skein.RogerYang.Poisson.isLinkParam_heightBand`, `IsHeights.isLinkParam`: the link.
* `Skein.RogerYang.Poisson.mk_eq_of_family`: families are isotopies.
* `Skein.RogerYang.Poisson.IsHeights.mk_eq_of_order`: the class depends on the order alone.
* `Skein.RogerYang.Poisson.IsHeights.isCrossingless`: disjoint arcs give crossingless links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {m : ℕ} {k : Fin m → ℝ → Sbar} {G G' : Fin m → ℝ × ℝ → ℝ}

/-- The vertical band over the curve `k` with heights `G`. -/
def heightBand (k : ℝ → Sbar) (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Sbar × ℝ :=
  (k q.1, G q)

/-- Smooth immersed curves over `[0, 1]` that meet `V` exactly at their ends. -/
structure IsArcSystem (V : Set Sbar) (k : Fin m → ℝ → Sbar) : Prop where
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (k j) (Icc 0 1)
  injective_deriv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (k j) (Icc 0 1) t)
  mem_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, k j t ∈ V ↔ t = 0 ∨ t = 1

/-- The interiors of the curves are embedded and disjoint. -/
def HasDisjointInteriors (k : Fin m → ℝ → Sbar) : Prop :=
  ∀ j j', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, k j t = k j' t' → j = j' ∧ t = t'

/-- Heights of vertical bands over the curves `k`, increasing across the bands and with disjoint
intervals at two points of the bands over one point of the surface. -/
structure IsHeights (k : Fin m → ℝ → Sbar) (G : Fin m → ℝ × ℝ → ℝ) : Prop where
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (G j) bandRect
  deriv_pos : ∀ j, ∀ q ∈ bandRect, 0 < fderivWithin ℝ (G j) bandRect q (0, 1)
  separated : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
    (j, t) ≠ (j', t') → G j (t, 1) < G j' (t', -1) ∨ G j' (t', 1) < G j (t, -1)

theorem mem_Icc_of_end {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : t ∈ Icc (0 : ℝ) 1 := by
  rcases ht with rfl | rfl <;> norm_num

/-- A height with positive derivative across a band increases across it. -/
theorem strictMonoOn_height {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g bandRect)
    (hg' : ∀ q ∈ bandRect, 0 < fderivWithin ℝ g bandRect q (0, 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : StrictMonoOn (fun s => g (t, s)) (Icc (-1) 1) := by
  have hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun s => g (t, s))
      (fderivWithin ℝ g bandRect (t, s) (0, 1)) (Icc (-1) 1) s := fun s hs =>
    ((hg.differentiableOn (by simp)) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt s ((hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s _))
        fun x hx => ⟨ht, hx⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun s hs => (hd s hs).continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).mono
      interior_subset) fun s hs => hg' _ ⟨ht, interior_subset hs⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Across a band the height increases. -/
theorem IsHeights.strictMonoOn (hG : IsHeights k G) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => G j (t, s)) (Icc (-1) 1) :=
  strictMonoOn_height (hG.contDiffOn j) (hG.deriv_pos j) ht

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsHeights.le_of_mem (hG : IsHeights k G) (j : Fin m) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) : G j (t, -1) ≤ G j (t, s) ∧ G j (t, s) ≤ G j (t, 1) :=
  ⟨(hG.strictMonoOn j ht).monotoneOn (by norm_num) hs hs.1,
    (hG.strictMonoOn j ht).monotoneOn hs (by norm_num) hs.2⟩

/-- Vertical bands over smooth immersed curves that meet `V` exactly at their ends, with heights
increasing across the bands, form a link as soon as they are embedded. -/
theorem isLinkParam_heightBand [IsManifold (𝓡 2) ∞ Sbar]
    (hk : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (k j) (Icc 0 1))
    (hk' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (k j) (Icc 0 1) t))
    (hV : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, k j t ∈ V ↔ t = 0 ∨ t = 1)
    (hG : ∀ j, ContDiffOn ℝ ∞ (G j) bandRect)
    (hG' : ∀ j, ∀ q ∈ bandRect, 0 < fderivWithin ℝ (G j) bandRect q (0, 1))
    (hinj : ∀ j j', ∀ q ∈ bandRect, ∀ q' ∈ bandRect, k j q.1 = k j' q'.1 → G j q = G j' q' →
      j = j' ∧ q.1 = q'.1) :
    IsLinkParam V (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)) := by
  obtain ⟨g1, g2, -⟩ := isLinkParam_empty (Sbar := Sbar) (V := V)
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn
  have hfst : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => k j q.1) bandRect :=
    fun j => (hk j).comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
  have hsnd : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (G j) bandRect :=
    fun j => (hG j).contMDiffOn
  refine ⟨g1, g2, fun j => (hfst j).prodMk (hsnd j), fun j q hq => ?_,
    fun j j' q hq q' hq' e => ?_, fun j q hq => hV j _ hq.1, fun j t _ s _ => rfl,
    fun j t ht => strictMonoOn_height (hG j) (hG' j) (mem_Icc_of_end ht), by simp [bandSet]⟩
  · have hd₁ := (hfst j).mdifferentiableOn (by simp) q hq
    have hd₂ := (hsnd j).mdifferentiableOn (by simp) q hq
    have hd₃ := (hk j).mdifferentiableOn (by simp) q.1 hq.1
    change Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun x => (k j x.1, G j x)) bandRect q)
    rw [mfderivWithin_prodMk hd₁ hd₂ (hu q hq), show (fun x : ℝ × ℝ => k j x.1) = k j ∘ Prod.fst
      from rfl, mfderivWithin_comp q hd₃
        ((contDiff_fst (n := 1)).contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero q hq)
        (fun x hx => hx.1) (hu q hq), mfderivWithin_eq_fderivWithin, mfderivWithin_eq_fderivWithin,
      fderivWithin_fst (hu q hq).uniqueDiffWithinAt]
    refine (injective_iff_map_eq_zero _).2 fun (w : ℝ × ℝ) hw => ?_
    obtain ⟨h1, h2⟩ : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (k j) (Icc 0 1) q.1 w.1 = 0 ∧
        fderivWithin ℝ (G j) bandRect q w = 0 := Prod.ext_iff.1 hw
    have hw1 : w.1 = 0 := (injective_iff_map_eq_zero _).1 (hk' j q.1 hq.1) _ h1
    have hw2 : w = w.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [hw1]) (by simp)
    rw [hw2, map_smul, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact Prod.ext hw1 h2
    · exact absurd h2 (hG' j q hq).ne'
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨rfl, ht⟩ := hinj j j' q hq q' hq' e1 e2
    refine ⟨rfl, Prod.ext ht ((strictMonoOn_height (hG j) (hG' j) hq.1).injOn hq.2 hq'.2 ?_)⟩
    rw [show ((q.1, q'.2) : ℝ × ℝ) = q' from Prod.ext ht rfl]
    exact e2

/-- **Vertical bands over an arc system form a link.** -/
theorem IsHeights.isLinkParam [IsManifold (𝓡 2) ∞ Sbar] (hk : IsArcSystem V k)
    (hG : IsHeights k G) :
    IsLinkParam V (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)) := by
  refine isLinkParam_heightBand hk.contMDiffOn hk.injective_deriv hk.mem_iff hG.contDiffOn
    hG.deriv_pos fun j j' q hq q' hq' e1 e2 => ?_
  by_cases hne : (j, q.1) = (j', q'.1)
  · exact Prod.ext_iff.1 hne
  have h1 := hG.le_of_mem j hq.1 hq.2
  have h2 := hG.le_of_mem j' hq'.1 hq'.2
  rcases hG.separated j j' _ hq.1 _ hq'.1 e1 hne with h | h <;>
    simp only [Prod.mk.eta] at h1 h2 <;> linarith

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- For disjoint arcs only the ends can share a point of the surface. -/
theorem HasDisjointInteriors.separated {V : Set Sbar}
    (hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, k j t ∈ V ↔ t = 0 ∨ t = 1) (hd : HasDisjointInteriors k)
    (h : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), k j t = k j' t' →
      (j, t) ≠ (j', t') → G j (t, 1) < G j' (t', -1) ∨ G j' (t', 1) < G j (t, -1)) :
    ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
      (j, t) ≠ (j', t') → G j (t, 1) < G j' (t', -1) ∨ G j' (t', 1) < G j (t, -1) := by
  intro j j' t ht t' ht' e hne
  have hi : ∀ {j : Fin m} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → k j t ∉ V → t ∈ Ioo (0 : ℝ) 1 :=
    fun {j t} ht hV => ⟨ht.1.lt_of_ne fun h => hV ((hmem j t ht).2 (Or.inl h.symm)),
      ht.2.lt_of_ne fun h => hV ((hmem j t ht).2 (Or.inr h))⟩
  by_cases hV : k j t ∈ V
  · exact h j j' t ((hmem j t ht).1 hV) t' ((hmem j' t' ht').1 (e ▸ hV)) e hne
  · obtain ⟨rfl, rfl⟩ := hd j j' t (hi ht hV) t' (hi ht' (e ▸ hV)) e
    exact absurd rfl hne

/-- **Vertical bands over disjoint arcs form crossingless links.** -/
theorem IsHeights.isCrossingless [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hk : IsArcSystem V k)
    (hd : HasDisjointInteriors k) (hG : IsHeights k G) {L : Link V}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j))) :
    L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)) := by
  refine ⟨hG.isLinkParam hk, hL, fun i => i.elim0, fun j p _ => rfl, ?_⟩
  simp only [iUnion_of_empty, empty_union, mem_iUnion, mem_image]
  rintro _ ⟨j, t, ht, rfl⟩ _ ⟨j', t', ht', rfl⟩ (e : k j t = k j' t') (hV : k j t ∉ V)
  have hi : ∀ {j : Fin m} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → k j t ∉ V → t ∈ Ioo (0 : ℝ) 1 :=
    fun {j t} ht hV => ⟨ht.1.lt_of_ne fun h => hV ((hk.mem_iff j t ht).2 (Or.inl h.symm)),
      ht.2.lt_of_ne fun h => hV ((hk.mem_iff j t ht).2 (Or.inr h))⟩
  obtain ⟨rfl, rfl⟩ := hd j j' t (hi ht hV) t' (hi ht' (e ▸ hV)) e
  rfl

/-- **A family of vertical bands is an isotopy.** -/
theorem mk_eq_of_family [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {K : ℝ → Fin m → ℝ → Sbar}
    {A : ℝ → Fin m → ℝ × ℝ → ℝ}
    (hK : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => K q.1 j q.2)
      (univ ×ˢ Icc (0 : ℝ) 1))
    (hA : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => A p.1 j p.2) (univ ×ˢ bandRect))
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsArcSystem V (K u) ∧ IsHeights (K u) (A u))
    {L L' : Link V} (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (K 0 j) (A 0 j)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (K 1 j) (A 1 j))) :
    LinkClass.mk L = LinkClass.mk L' := by
  refine Quot.sound ⟨0, m, fun _ i => i.elim0, fun u j => heightBand (K u j) (A u j),
    ⟨fun i => i.elim0, fun j => ?_⟩, fun u hu => (hsys u hu).2.isLinkParam (hsys u hu).1,
    hL, hL'⟩
  exact ((hK j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
    fun p hp => ⟨trivial, hp.2.1⟩).prodMk (hA j).contMDiffOn

/-- **The class depends on the order of the ends at the punctures alone.** -/
theorem IsHeights.mk_eq_of_order [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hk : IsArcSystem V k)
    (hG : IsHeights k G) (hG' : IsHeights k G')
    (hord : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
      (j, t) ≠ (j', t') → G j (t, 1) < G j' (t', -1) → G' j (t, 1) < G' j' (t', -1))
    {L L' : Link V} (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G' j))) :
    LinkClass.mk L = LinkClass.mk L' := by
  let A : ℝ → Fin m → ℝ × ℝ → ℝ := fun u j q => (1 - u) * G j q + u * G' j q
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, IsHeights k (A u) := fun u hu => by
    have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := fun {a b} ha hb => by
      rcases hu.1.eq_or_lt with rfl | h
      · simpa using ha
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) ha.le, mul_pos h hb]
    refine ⟨fun j => ((hG.contDiffOn j).const_smul (1 - u)).add
        ((hG'.contDiffOn j).const_smul u), fun j q hq => ?_, fun j j' t ht t' ht' e hne => ?_⟩
    · have hd := (((hG.contDiffOn j).differentiableOn (by simp) q hq).hasFDerivWithinAt.const_mul
        (1 - u)).add (((hG'.contDiffOn j).differentiableOn (by simp) q
          hq).hasFDerivWithinAt.const_mul u)
      change 0 < fderivWithin ℝ ((fun y => (1 - u) * G j y) + fun y => u * G' j y) bandRect q (0, 1)
      rw [hd.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod
        (uniqueDiffOn_Icc (by norm_num))) q hq)]
      simpa using hpos (hG.deriv_pos j q hq) (hG'.deriv_pos j q hq)
    · rcases hG.separated j j' t ht t' ht' e hne with h | h
      · refine Or.inl ?_
        have := hpos (sub_pos.2 h) (sub_pos.2 (hord j j' t ht t' ht' e hne h))
        simp only [A]
        linarith
      · refine Or.inr ?_
        have := hpos (sub_pos.2 h) (sub_pos.2 (hord j' j t' ht' t ht e.symm (Ne.symm hne) h))
        simp only [A]
        linarith
  refine mk_eq_of_family (K := fun _ => k) (A := A) (fun j => ?_) (fun j => ?_)
    (fun u hu => ⟨hk, hA u hu⟩) (hL.trans (by simp [A])) (hL'.trans (by simp [A]))
  · exact (hk.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  have h1 : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g bandRect →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => g p.2) (univ ×ˢ bandRect) := fun hg =>
    hg.comp contDiff_snd.contDiffOn fun p hp => hp.2
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul (h1 (hG.contDiffOn j))).add
    (contDiff_fst.contDiffOn.mul (h1 (hG'.contDiffOn j)))

end Skein.RogerYang.Poisson
