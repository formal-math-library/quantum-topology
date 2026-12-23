/-
Links made of vertical bands over curves, each curve in a layer of its own.
-/
import Canon.Skein.RogerYang.Simple
import Canon.Skein.VerticalBand
import Canon.Lemmas.Skein.RogerYang.Span.Induction
import Canon.Lemmas.Skein.RogerYang.Span.Straighten
import Canon.Lemmas.Skein.VerticalArcHeight

/-!
# Layered links over curves

Simple loops of a punctured surface and simple arcs between punctures carry generalized framed
links with vertical bands as soon as any two of them are disjoint or lie at different heights.
With one layer for each curve the curves may be moved one by one, through one another.  With
pairwise disjoint curves the heights do not matter, and every crossingless link with at most one
end at every puncture has the class of the layered link over its cores.

## Main definitions

* `Skein.RogerYang.ArcDetermined.IsCurveSystem V γ δ`: loops `γ` and arcs `δ`, each embedded.
* `Skein.RogerYang.ArcDetermined.IsDisjointSystem γ δ`: the curves are pairwise disjoint.
* `Skein.RogerYang.ArcDetermined.layer`: the layered link.

## Main statements

* `Skein.RogerYang.ArcDetermined.mk_layer_eq_of_family`: moving the curves is an isotopy.
* `Skein.RogerYang.ArcDetermined.mk_layer_comp`: the order of disjoint curves does not matter.
* `Skein.RogerYang.ArcDetermined.mk_eq_layer`: the normal form of a crossingless link.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RogerYang.ArcDetermined

open Straighten
open Skein.RogerYang.Span (HasSimpleEnds)

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {γ : Fin n → ℝ → Sbar} {δ : Fin m → ℝ → Sbar}

/-- A smooth simple closed curve of period one that avoids the punctures. -/
structure IsFlatLoop (V : Set Sbar) (γ : ℝ → Sbar) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ
  periodic : Function.Periodic γ 1
  mfderiv_ne : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0
  inj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k
  not_mem : ∀ s, γ s ∉ V

/-- A smoothly embedded arc that meets the punctures exactly in its ends. -/
structure IsFlatArc (V : Set Sbar) (δ : ℝ → Sbar) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ δ (Icc 0 1)
  mfderivWithin_ne : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) δ (Icc 0 1) t ≠ 0
  injOn : InjOn δ (Icc 0 1)
  mem_iff : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ V ↔ t = 0 ∨ t = 1

/-- Loops and arcs, each of them embedded; different ones may meet. -/
structure IsCurveSystem (V : Set Sbar) (γ : Fin n → ℝ → Sbar) (δ : Fin m → ℝ → Sbar) : Prop where
  loop : ∀ i, IsFlatLoop V (γ i)
  arc : ∀ j, IsFlatArc V (δ j)

/-- The curves are pairwise disjoint, ends included. -/
structure IsDisjointSystem (γ : Fin n → ℝ → Sbar) (δ : Fin m → ℝ → Sbar) : Prop where
  loops : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))
  arcs : Pairwise fun j j' => Disjoint (δ j '' Icc 0 1) (δ j' '' Icc 0 1)
  mixed : ∀ i j, Disjoint (range (γ i)) (δ j '' Icc 0 1)

/-- The vertical band over a curve with the height `G`. -/
def bandOver (γ : ℝ → Sbar) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Sbar × ℝ :=
  (γ p.1, G p)

/-- The strip of the plane over which the band of a loop is parametrised. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A height that strictly varies across the band takes each value once. -/
theorem eq_of_height_eq {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {σ : ℝ}
    (hd : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → 0 < σ * fderiv ℝ G p (0, 1)) {s t t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (h : G (s, t) = G (s, t')) : t = t' := by
  have hd' : ∀ x, HasDerivAt (fun x => σ * G (s, x)) (σ * fderiv ℝ G (s, x) (0, 1)) x := fun x =>
    (((hG.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id x)))).const_mul σ
  have hmono : StrictMonoOn (fun x => σ * G (s, x)) (Icc (-1) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x _ => (hd' x).continuousAt.continuousWithinAt)
      (fun x _ => (hd' x).hasDerivWithinAt) fun x hx => hd (s, x) <| by
        have hx' : x ∈ Icc (-1 : ℝ) 1 := interior_subset hx
        exact abs_le.2 hx'
  exact hmono.injOn (abs_le.1 ht) (abs_le.1 ht') (congrArg (σ * ·) h)

/-- The height across the band of an arc increases. -/
theorem strictMonoOn_arc_height {K : ℝ × ℝ → ℝ} (hK : ContDiffOn ℝ ∞ K bandRect)
    (hd : ∀ p ∈ bandRect, 0 < fderivWithin ℝ K bandRect p (0, 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : StrictMonoOn (fun s => K (t, s)) (Icc (-1) 1) := by
  have h : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun s => K (t, s))
      (fderivWithin ℝ K bandRect (t, s) (0, 1)) (Icc (-1) 1) s := fun s hs =>
    ((hK.differentiableOn (by simp) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt).comp_hasDerivWithinAt s
      ((hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s _)) fun y hy => ⟨ht, hy⟩
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun s hs => (h s hs).continuousWithinAt) (fun s hs => (h s (interior_subset hs)).mono
      interior_subset) fun s hs => hd _ ⟨ht, interior_subset hs⟩

/-- **Bands over curves form a link** when any two of the curves are disjoint or lie at different
heights. -/
theorem isLinkParam_bandOver [IsManifold (𝓡 2) ∞ Sbar] (h : IsCurveSystem V γ δ)
    {G : Fin n → ℝ × ℝ → ℝ} {K : Fin m → ℝ × ℝ → ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hGp : ∀ i s t, G i (s + 1, t) = G i (s, t))
    (hGd : ∀ i, ∃ σ : ℝ, ∀ p : ℝ × ℝ, |p.2| ≤ 1 → 0 < σ * fderiv ℝ (G i) p (0, 1))
    (hK : ∀ j, ContDiffOn ℝ ∞ (K j) bandRect)
    (hKd : ∀ j, ∀ p ∈ bandRect, 0 < fderivWithin ℝ (K j) bandRect p (0, 1))
    (hll : ∀ i i', i ≠ i' → Disjoint (range (γ i)) (range (γ i')) ∨
      ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → G i p ≠ G i' q)
    (haa : ∀ j j', j ≠ j' → Disjoint (δ j '' Icc 0 1) (δ j' '' Icc 0 1) ∨
      ∀ p ∈ bandRect, ∀ q ∈ bandRect, K j p ≠ K j' q)
    (hla : ∀ i j, Disjoint (range (γ i)) (δ j '' Icc 0 1) ∨
      ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ∀ q ∈ bandRect, G i p ≠ K j q) :
    IsLinkParam V (fun i => bandOver (γ i) (G i)) (fun j => bandOver (δ j) (K j)) := by
  have hsmc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (bandOver (γ i) (G i)) :=
    fun i => ((h.loop i).contMDiff.comp contDiff_fst.contMDiff).prodMk (hG i).contMDiff
  refine ⟨⟨hsmc, fun i s t => ?_, fun i s t ht => ?_, fun i i' s t s' t' ht ht' e => ?_,
      fun i s t _ => BoundarylessManifold.isInteriorPoint⟩, ?_, fun j =>
      contMDiffOn_curve_height bandRect_subset_fst (h.arc j).contMDiffOn (hK j),
    fun j p hp => ?_, fun j j' p hp q hq e => ?_, fun j p hp => (h.arc j).mem_iff _ hp.1,
    fun j t _ s _ => rfl, fun j t ht => strictMonoOn_arc_height (hK j) (hKd j) ?_, ?_⟩
  · exact Prod.ext ((h.loop i).periodic s) (hGp i s t)
  · obtain ⟨σ, hσ⟩ := hGd i
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (bandOver (γ i) (G i))
        univ (s, t) _ :=
      hasMFDerivWithinAt_curve_height (I := 𝓡 2) (D := univ) (subset_univ _)
        ((h.loop i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
        ((hG i).differentiable (by simp) (s, t)).hasFDerivAt.hasFDerivWithinAt
    rw [(hasMFDerivWithinAt_univ.1 hd).mfderiv]
    exact injective_prod_comp_fst _ _ ((h.loop i).mfderiv_ne s) fun h0 =>
      (hσ (s, t) ht).ne' (by rw [h0, mul_zero])
  · obtain ⟨e1, e2⟩ : γ i s = γ i' s' ∧ G i (s, t) = G i' (s', t') := Prod.ext_iff.1 e
    by_cases hii : i = i'
    · subst hii
      obtain ⟨k, rfl⟩ := (h.loop i).inj s s' e1
      have hper : Function.Periodic (fun x => G i (x, t')) 1 := fun x => hGp i x t'
      have he : G i (s + (k : ℝ), t') = G i (s, t') := by simpa using hper.int_mul k s
      obtain ⟨σ, hσ⟩ := hGd i
      exact ⟨rfl, eq_of_height_eq (hG i) hσ ht ht' (e2.trans he), k, rfl⟩
    · rcases hll i i' hii with hd | hd
      · exact absurd e1.symm fun e' => disjoint_left.1 hd (mem_range_self s) ⟨s', e'⟩
      · exact absurd e2 (hd _ _ ht ht')
  · rintro p ⟨i, s, t, -, rfl⟩
    exact (h.loop i).not_mem s
  · have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (bandOver (δ j) (K j))
        bandRect p _ :=
      hasMFDerivWithinAt_curve_height (I := 𝓡 2) bandRect_subset_fst
        ((h.arc j).contMDiffOn.mdifferentiableOn (by simp) p.1 hp.1).hasMFDerivWithinAt
        ((hK j).differentiableOn (by simp) p hp).hasFDerivWithinAt
    rw [hd.mfderivWithin (uniqueMDiffOn_bandRect p hp)]
    exact injective_prod_comp_fst _ _ ((h.arc j).mfderivWithin_ne p.1 hp.1) (hKd j p hp).ne'
  · obtain ⟨e1, e2⟩ : δ j p.1 = δ j' q.1 ∧ K j p = K j' q := Prod.ext_iff.1 e
    by_cases hjj : j = j'
    · subst hjj
      have h1 : p.1 = q.1 := (h.arc j).injOn hp.1 hq.1 e1
      refine ⟨rfl, Prod.ext h1 ((strictMonoOn_arc_height (hK j) (hKd j) hp.1).injOn hp.2 hq.2 ?_)⟩
      simp only [h1]
      rw [← h1]
      exact e2.trans (congrArg (K j) (Prod.ext h1.symm rfl))
    · rcases haa j j' hjj with hd | hd
      · exact absurd e1.symm fun e' =>
          disjoint_left.1 hd (mem_image_of_mem _ hp.1) ⟨q.1, hq.1, e'⟩
      · exact absurd e2 (hd p hp q hq)
  · rcases ht with rfl | rfl <;> norm_num
  · rw [disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hy
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hy
    obtain ⟨e1, e2⟩ : δ j q.1 = γ i s ∧ K j q = G i (s, t) := Prod.ext_iff.1 e
    rcases hla i j with hd | hd
    · exact disjoint_left.1 hd (mem_range_self s) ⟨q.1, hq.1, e1⟩
    · exact hd (s, t) ht q hq e2.symm

/-- The height interval of the `i`-th loop. -/
def loopHeight (i : Fin n) (p : ℝ × ℝ) : ℝ := 4 * (i : ℕ) + p.2

/-- The height interval of the `j`-th arc. -/
def arcHeight (j : Fin m) (p : ℝ × ℝ) : ℝ := -4 * ((j : ℕ) + 1) + p.2

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The derivative of a constant layer across the band is one. -/
theorem fderiv_add_snd (H : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => H + q.2) p (0, 1) = 1 := by
  rw [(hasFDerivAt_snd.const_add H).fderiv]
  rfl

/-- The derivative of a constant layer across the band of an arc is one. -/
theorem fderivWithin_add_snd (H : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    fderivWithin ℝ (fun q : ℝ × ℝ => H + q.2) bandRect p (0, 1) = 1 := by
  rw [(hasFDerivAt_snd.const_add H).hasFDerivWithinAt.fderivWithin
    (uniqueMDiffOn_bandRect.uniqueDiffOn p hp)]
  rfl

/-- The layered bands over a curve system form a link. -/
theorem isLinkParam_layer [IsManifold (𝓡 2) ∞ Sbar] (h : IsCurveSystem V γ δ) :
    IsLinkParam V (fun i => bandOver (γ i) (loopHeight i))
      (fun j => bandOver (δ j) (arcHeight j)) := by
  have key : ∀ {a b : ℕ}, a ≠ b → 4 ≤ |4 * (a : ℝ) - 4 * b| := fun {a b} hab => by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  refine isLinkParam_bandOver h (fun i => contDiff_const.add contDiff_snd) (fun _ _ _ => rfl)
    (fun i => ⟨1, fun p _ => ?_⟩) (fun j => (contDiff_const.add contDiff_snd).contDiffOn)
    (fun j p hp => ?_) (fun i i' hii => Or.inr fun p q hp hq e => ?_)
    (fun j j' hjj => Or.inr fun p hp q hq e => ?_) fun i j => Or.inr fun p hp q hq e => ?_
  · unfold loopHeight
    rw [fderiv_add_snd, one_mul]
    exact one_pos
  · unfold arcHeight
    rw [fderivWithin_add_snd _ hp]
    exact one_pos
  · have h4 := key (Fin.val_injective.ne hii)
    simp only [loopHeight] at e
    rw [abs_le] at hp hq
    rcases abs_cases (4 * ((i : ℕ) : ℝ) - 4 * (i' : ℕ)) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> linarith
  · have h4 := key (Fin.val_injective.ne hjj)
    simp only [arcHeight] at e
    rcases abs_cases (4 * ((j : ℕ) : ℝ) - 4 * (j' : ℕ)) with ⟨h5, -⟩ | ⟨h5, -⟩ <;>
      linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  · simp only [loopHeight, arcHeight] at e
    rw [abs_le] at hp
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith [hq.2.2]

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The layered link over a curve system. -/
def layer (h : IsCurveSystem V γ δ) : Link V :=
  linkOf (isLinkParam_layer h)

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The points of a layered band system depend on the images of the curves alone. -/
theorem bandSystemSet_layer {γ' : Fin n → ℝ → Sbar} {δ' : Fin m → ℝ → Sbar}
    (hγ : ∀ i, range (γ i) = range (γ' i)) (hδ : ∀ j, δ j '' Icc 0 1 = δ' j '' Icc 0 1) :
    bandSystemSet (fun i => bandOver (γ i) (loopHeight i))
        (fun j => bandOver (δ j) (arcHeight j)) ⊆
      bandSystemSet (fun i => bandOver (γ' i) (loopHeight i))
        (fun j => bandOver (δ' j) (arcHeight j)) := by
  rintro _ (⟨i, s, t, ht, rfl⟩ | hx)
  · obtain ⟨s', hs'⟩ := (hγ i).le (mem_range_self s)
    exact Or.inl ⟨i, s', t, ht, Prod.ext hs' rfl⟩
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨t', ht', hq'⟩ := (hδ j).le (mem_image_of_mem _ hq.1)
    exact Or.inr (mem_iUnion.2 ⟨j, (t', q.2), ⟨ht', hq.2⟩, Prod.ext hq' rfl⟩)

/-- Layered links over curves with the same images are equal. -/
theorem layer_congr {γ' : Fin n → ℝ → Sbar} {δ' : Fin m → ℝ → Sbar} (h : IsCurveSystem V γ δ)
    (h' : IsCurveSystem V γ' δ') (hγ : ∀ i, range (γ i) = range (γ' i))
    (hδ : ∀ j, δ j '' Icc 0 1 = δ' j '' Icc 0 1) : layer h = layer h' :=
  Subtype.ext ((bandSystemSet_layer hγ hδ).antisymm
    (bandSystemSet_layer (fun i => (hγ i).symm) fun j => (hδ j).symm))

/-- **Moving the curves of a layered link is an isotopy.** -/
theorem mk_layer_eq_of_family {Γ : ℝ → Fin n → ℝ → Sbar} {Δ : ℝ → Fin m → ℝ → Sbar}
    (hΓ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hΔ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => Δ p.1 j p.2) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsCurveSystem V (Γ u) (Δ u)) :
    LinkClass.mk (layer (h 0 (left_mem_Icc.2 zero_le_one))) =
      LinkClass.mk (layer (h 1 (right_mem_Icc.2 zero_le_one))) := by
  refine Quot.sound ⟨n, m, fun u i => bandOver (Γ u i) (loopHeight i),
    fun u j => bandOver (Δ u j) (arcHeight j), ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => isLinkParam_layer (h u hu), rfl, rfl⟩
  · exact ((hΓ i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff).prodMk
      ((contDiff_const.add contDiff_snd).comp contDiff_snd).contMDiff
  · exact ((hΔ j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
      fun q hq => ⟨trivial, hq.2.1⟩).prodMk
      ((contDiff_const.add contDiff_snd).comp contDiff_snd).contMDiff.contMDiffOn

/-- **Heights over disjoint curves do not matter**, as long as they vary the same way. -/
theorem mk_eq_of_heights (h : IsCurveSystem V γ δ) (hd : IsDisjointSystem γ δ)
    {G G' : Fin n → ℝ × ℝ → ℝ} {K K' : Fin m → ℝ × ℝ → ℝ} {σ : Fin n → ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hGp : ∀ i s t, G i (s + 1, t) = G i (s, t))
    (hGd : ∀ i, ∀ p : ℝ × ℝ, |p.2| ≤ 1 → 0 < σ i * fderiv ℝ (G i) p (0, 1))
    (hG' : ∀ i, ContDiff ℝ ∞ (G' i)) (hGp' : ∀ i s t, G' i (s + 1, t) = G' i (s, t))
    (hGd' : ∀ i, ∀ p : ℝ × ℝ, |p.2| ≤ 1 → 0 < σ i * fderiv ℝ (G' i) p (0, 1))
    (hK : ∀ j, ContDiffOn ℝ ∞ (K j) bandRect)
    (hKd : ∀ j, ∀ p ∈ bandRect, 0 < fderivWithin ℝ (K j) bandRect p (0, 1))
    (hK' : ∀ j, ContDiffOn ℝ ∞ (K' j) bandRect)
    (hKd' : ∀ j, ∀ p ∈ bandRect, 0 < fderivWithin ℝ (K' j) bandRect p (0, 1))
    {L L' : Link V}
    (hL : L.1 = bandSystemSet (fun i => bandOver (γ i) (G i)) fun j => bandOver (δ j) (K j))
    (hL' : L'.1 = bandSystemSet (fun i => bandOver (γ i) (G' i)) fun j => bandOver (δ j) (K' j)) :
    LinkClass.mk L = LinkClass.mk L' := by
  refine Quot.sound ⟨n, m,
    fun u i => bandOver (γ i) fun p => (1 - u) * G i p + u * G' i p,
    fun u j => bandOver (δ j) fun p => (1 - u) * K j p + u * K' j p,
    ⟨fun i => ?_, fun j => ?_⟩, fun u hu => ?_, ?_, ?_⟩
  · exact ((h.loop i).contMDiff.comp (contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      (((contDiff_const.sub contDiff_fst).mul ((hG i).comp contDiff_snd)).add
        (contDiff_fst.mul ((hG' i).comp contDiff_snd))).contMDiff
  · refine ((h.arc j).contMDiffOn.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
      fun q hq => hq.2.1).prodMk (ContDiffOn.contMDiffOn ?_)
    exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul
      ((hK j).comp contDiff_snd.contDiffOn fun p hp => hp.2)).add
      (contDiff_fst.contDiffOn.mul ((hK' j).comp contDiff_snd.contDiffOn fun p hp => hp.2))
  · have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := fun {a b} ha hb => by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using ha
      · linarith [mul_nonneg (sub_nonneg.2 hu.2) ha.le, mul_pos h0 hb]
    refine isLinkParam_bandOver h
      (fun i => (contDiff_const.mul (hG i)).add (contDiff_const.mul (hG' i)))
      (fun i s t => by simp only [hGp, hGp']) (fun i => ⟨σ i, fun p hp => ?_⟩)
      (fun j => (contDiffOn_const.mul (hK j)).add (contDiffOn_const.mul (hK' j)))
      (fun j p hp => ?_) (fun i i' hii => Or.inl (hd.loops hii))
      (fun j j' hjj => Or.inl (hd.arcs hjj)) fun i j => Or.inl (hd.mixed i j)
    · have hadd := (((hG i).differentiable (by simp) p).hasFDerivAt.const_mul (1 - u)).add
        (((hG' i).differentiable (by simp) p).hasFDerivAt.const_mul u)
      change 0 < σ i * fderiv ℝ ((fun y => (1 - u) * G i y) + fun y => u * G' i y) p (0, 1)
      rw [hadd.fderiv]
      calc 0 < (1 - u) * (σ i * fderiv ℝ (G i) p (0, 1)) +
            u * (σ i * fderiv ℝ (G' i) p (0, 1)) := hpos (hGd i p hp) (hGd' i p hp)
        _ = _ := by simp only [add_apply, smul_apply,
            smul_eq_mul]; ring
    · have hadd := (((hK j).differentiableOn (by simp) p hp).hasFDerivWithinAt.const_mul
        (1 - u)).add (((hK' j).differentiableOn (by simp) p hp).hasFDerivWithinAt.const_mul u)
      change 0 < fderivWithin ℝ ((fun y => (1 - u) * K j y) + fun y => u * K' j y) bandRect p (0, 1)
      rw [hadd.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod
        (uniqueDiffOn_Icc (by norm_num))) p hp)]
      simpa using hpos (hKd j p hp) (hKd' j p hp)
  · simpa using hL
  · simpa using hL'

/-- **The order of disjoint curves does not matter.** -/
theorem mk_layer_comp {γ' : Fin n' → ℝ → Sbar} {δ' : Fin m' → ℝ → Sbar}
    (h' : IsCurveSystem V γ' δ') (hd : IsDisjointSystem γ' δ') (π : Fin n ≃ Fin n')
    (ρ : Fin m ≃ Fin m') (h : IsCurveSystem V (γ' ∘ π) (δ' ∘ ρ)) :
    LinkClass.mk (layer h) = LinkClass.mk (layer h') := by
  have hd' : IsDisjointSystem (γ' ∘ π) (δ' ∘ ρ) := ⟨fun i i' hii => hd.loops (π.injective.ne hii),
    fun j j' hjj => hd.arcs (ρ.injective.ne hjj), fun i j => hd.mixed (π i) (ρ j)⟩
  refine mk_eq_of_heights h hd' (σ := fun _ => 1) (G := loopHeight)
    (G' := fun i => loopHeight (π i)) (K := arcHeight) (K' := fun j => arcHeight (ρ j))
    (fun i => contDiff_const.add contDiff_snd) (fun _ _ _ => rfl) (fun i p _ => ?_)
    (fun i => contDiff_const.add contDiff_snd) (fun _ _ _ => rfl) (fun i p _ => ?_)
    (fun j => (contDiff_const.add contDiff_snd).contDiffOn) (fun j p hp => ?_)
    (fun j => (contDiff_const.add contDiff_snd).contDiffOn) (fun j p hp => ?_) rfl ?_
  · unfold loopHeight; rw [fderiv_add_snd, one_mul]; exact one_pos
  · unfold loopHeight; rw [fderiv_add_snd, one_mul]; exact one_pos
  · unfold arcHeight; rw [fderivWithin_add_snd _ hp]; exact one_pos
  · unfold arcHeight; rw [fderivWithin_add_snd _ hp]; exact one_pos
  · show bandSystemSet _ _ = _
    simp only [bandSystemSet, arcBandSet, bandSet_eq_iUnion, Function.comp_apply]
    congr 1
    · exact (π.surjective.iUnion_comp fun i =>
        band (fun i => bandOver (γ' i) (loopHeight i)) i).symm
    · exact (ρ.surjective.iUnion_comp fun j => bandOver (δ' j) (arcHeight j) '' bandRect).symm

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- The cores of vertical bands are regular and their heights vary across the bands. -/
theorem vertical_ne_zero {A : ℝ × ℝ → Sbar × ℝ} {T : Set (ℝ × ℝ)} {D : Set ℝ}
    (hT : T ⊆ Prod.fst ⁻¹' D) (h0 : ∀ x ∈ D, ((x, 0) : ℝ × ℝ) ∈ T) (hu : UniqueDiffOn ℝ T)
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A T)
    (hinj : ∀ p ∈ T, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A T p))
    (hv : ∀ p ∈ T, (A p).1 = (A (p.1, 0)).1) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun x => (A (x, 0)).1) D ∧
      ContDiffOn ℝ ∞ (fun p => (A p).2) T ∧
      ∀ p ∈ T, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun x => (A (x, 0)).1) D p.1 ≠ 0 ∧
        fderivWithin ℝ (fun p => (A p).2) T p (0, 1) ≠ 0 := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun x => (A (x, 0)).1) D :=
    contMDiff_fst.comp_contMDiffOn
      (hA.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn h0)
  have hG : ContDiffOn ℝ ∞ (fun p => (A p).2) T :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hA)
  refine ⟨hγ, hG, fun p hp => ne_zero_of_injective_prod_comp_fst _ _ ?_⟩
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => ((A (q.1, 0)).1, (A q).2)) T p _ :=
    hasMFDerivWithinAt_curve_height (I := 𝓡 2) hT
      (hγ.mdifferentiableOn (by simp) p.1 (hT hp)).hasMFDerivWithinAt
      (hG.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have e : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A T p :
      ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) = _ :=
    (mfderivWithin_congr (f := fun q : ℝ × ℝ => ((A (q.1, 0)).1, (A q).2)) (f₁ := A)
      (fun q hq => Prod.ext (hv q hq) rfl) (Prod.ext (hv p hp) rfl)).trans
      (hd.mfderivWithin (hu p hp).uniqueMDiffWithinAt)
  exact e ▸ hinj p hp

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A continuous function without zero on a preconnected set has one sign there. -/
theorem exists_sign {f : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)} (hT : IsPreconnected T)
    (hf : ContinuousOn f T) (h0 : ∀ p ∈ T, f p ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ T, 0 < σ * f p := by
  by_cases h : ∀ p ∈ T, 0 < f p
  · exact ⟨1, Or.inl rfl, fun p hp => by rw [one_mul]; exact h p hp⟩
  push Not at h
  obtain ⟨q, hq, hq'⟩ := h
  refine ⟨-1, Or.inr rfl, fun p hp => ?_⟩
  rw [neg_one_mul, neg_pos]
  by_contra hp'
  obtain ⟨r, hr, hr'⟩ := hT.intermediate_value hq hp hf ⟨hq', le_of_not_gt hp'⟩
  exact h0 r hr hr'

/-- The core of a band in the projection. -/
def core (A : ℝ × ℝ → Sbar × ℝ) (t : ℝ) : Sbar := (A (t, 0)).1

variable {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} {L : Link V}

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The ends of the cores are the end points. -/
theorem core_endPoint (A : ℝ × ℝ → Sbar × ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    core A t = endPoint A (decide (t = 1)) := by
  rcases ht with rfl | rfl <;> simp [core, endPoint, endFlip]

/-- **The cores of a crossingless link with simple ends form a disjoint curve system**, and the
link has the class of the layered link over them. -/
theorem mk_eq_layer (hL : L.IsCrossingless c a) (ha : HasSimpleEnds a) :
    ∃ h : IsCurveSystem V (fun i => core (c i)) (fun j => core (a j)),
      IsDisjointSystem (fun i => core (c i)) (fun j => core (a j)) ∧
        LinkClass.mk L = LinkClass.mk (layer h) := by
  obtain ⟨⟨hc, hcV, hsm, hainj, hemb, hmem, -, hmono, hdisj⟩, hset, hcv, hav, hx⟩ := hL
  obtain ⟨hcs, hcp, hci, hce, -⟩ := hc
  have hl := fun i => vertical_ne_zero (T := (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (D := univ)
    (subset_univ _) (fun x _ => ⟨trivial, by norm_num⟩) uniqueDiffOn_strip (hcs i).contMDiffOn
    (fun p hp => by
      rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_strip p hp).uniqueMDiffWithinAt
        ((hcs i).mdifferentiableAt (by simp))]
      exact hci i p.1 p.2 (abs_le.2 hp.2))
    (fun p hp => hcv i p.1 p.2 (abs_le.2 hp.2))
  have hrect : UniqueDiffOn ℝ bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hr := fun j => vertical_ne_zero (T := bandRect) (D := Icc 0 1) bandRect_subset_fst
    (fun x hx => ⟨hx, by norm_num⟩) hrect (hsm j) (hainj j) (hav j)
  have hmemc : ∀ i s, c i (s, 0) ∈
      (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 :=
    fun i s => Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hmema : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∈
      (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 :=
    fun j t ht => Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
  have hV : ∀ i s, core (c i) s ∉ V := fun i s => hcV _ ⟨i, s, 0, by norm_num, rfl⟩
  have h0 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num⟩
  -- two arc cores meet only at one parameter of one arc
  have harc : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      core (a j) t = core (a j') t' → j = j' ∧ t = t' := by
    intro j j' t ht t' ht' e
    by_cases hv : core (a j) t ∈ V
    · have h1 := (hmem j _ (h0 ht)).1 hv
      have h2 := (hmem j' _ (h0 ht')).1 (show core (a j') t' ∈ V from e ▸ hv)
      rw [core_endPoint _ h1, core_endPoint _ h2] at e
      obtain ⟨rfl, he⟩ := Prod.ext_iff.1 (@ha (j, decide (t = 1)) (j', decide (t' = 1)) e)
      refine ⟨rfl, ?_⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only at h1 h2 <;> subst h1 h2 <;>
        first | rfl | simp at he
    · obtain ⟨rfl, h⟩ := hemb j j' _ (h0 ht) _ (h0 ht')
        (hx _ (hmema j t ht) _ (hmema j' t' ht') e hv)
      exact ⟨rfl, congrArg Prod.fst h⟩
  have hsys : IsCurveSystem V (fun i => core (c i)) (fun j => core (a j)) := by
    refine ⟨fun i => ⟨contMDiffOn_univ.1 (hl i).1, fun s => congrArg Prod.fst (hcp i s 0),
      fun s => ?_, fun s t e => ?_, hV i⟩, fun j => ⟨(hr j).1,
      fun t ht => ((hr j).2.2 (t, 0) (h0 ht)).1, fun t ht t' ht' e => (harc j j t ht t' ht' e).2,
      fun t ht => hmem j _ (h0 ht)⟩⟩
    · rw [← mfderivWithin_univ]
      exact ((hl i).2.2 (s, 0) ⟨trivial, by norm_num⟩).1
    · obtain ⟨-, -, k, hk⟩ := hce i i s 0 t 0 (by norm_num) (by norm_num)
        (hx _ (hmemc i s) _ (hmemc i t) e (hV i s))
      exact ⟨k, hk⟩
  have hdis : IsDisjointSystem (fun i => core (c i)) (fun j => core (a j)) := by
    refine ⟨fun i i' hii => disjoint_left.2 ?_, fun j j' hjj => disjoint_left.2 ?_,
      fun i j => disjoint_left.2 ?_⟩
    · rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      exact hii (hce i i' s 0 t 0 (by norm_num) (by norm_num)
        (hx _ (hmemc i s) _ (hmemc i' t) e.symm (hV i s))).1
    · rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      exact hjj (harc j j' t ht t' ht' e.symm).1
    · rintro _ ⟨s, rfl⟩ ⟨t, ht, e⟩
      have he := hx _ (hmema j t ht) _ (hmemc i s) e (fun hv => hV i s (e ▸ hv))
      exact disjoint_left.1 hdisj ⟨i, s, 0, by norm_num, rfl⟩
        (mem_iUnion.2 ⟨j, _, h0 ht, he⟩)
  refine ⟨hsys, hdis, ?_⟩
  -- the signs of the loops
  have hsign : ∀ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      0 < σ * fderiv ℝ (fun p => (c i p).2) p (0, 1) := by
    intro i
    have hG : ContDiff ℝ ∞ fun p => (c i p).2 :=
      contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hcs i))
    have he : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, fderivWithin ℝ (fun p => (c i p).2)
        (univ ×ˢ Icc (-1) 1) p = fderiv ℝ (fun p => (c i p).2) p := fun p hp =>
      (hG.differentiable (by simp) p).fderivWithin (uniqueDiffOn_strip p hp)
    obtain ⟨σ, h1, h2⟩ := exists_sign (isPreconnected_univ.prod isPreconnected_Icc)
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
      (fun p hp => by rw [← he p hp]; exact ((hl i).2.2 p hp).2)
    exact ⟨σ, h1, fun p hp => h2 p ⟨trivial, abs_le.1 hp⟩⟩
  choose σ hσ hσd using hsign
  have hKd : ∀ j, ∀ p ∈ bandRect, 0 < fderivWithin ℝ (fun p => (a j p).2) bandRect p (0, 1) := by
    intro j
    obtain ⟨s, hs, hsd⟩ := exists_sign (isPreconnected_Icc.prod isPreconnected_Icc)
      (((hr j).2.1.continuousOn_fderivWithin hrect (by simp)).clm_apply continuousOn_const)
      (fun p hp => ((hr j).2.2 p hp).2)
    rcases hs with rfl | rfl
    · intro p hp
      simpa using hsd p hp
    exfalso
    have hanti : StrictMonoOn (fun s => -(a j (0, s)).2) (Icc (-1) 1) := by
      refine strictMonoOn_arc_height (K := fun p => -(a j p).2) (hr j).2.1.neg (fun p hp => ?_)
        (left_mem_Icc.2 zero_le_one)
      rw [fderivWithin_fun_neg (hrect p hp)]
      simpa using hsd p hp
    have h1 := hanti (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) (by norm_num)
      (by norm_num : (-1 : ℝ) < 1)
    have h2 := hmono j 0 (Or.inl rfl) (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
      (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) (by norm_num)
    simp only at h1 h2
    linarith
  refine mk_eq_of_heights hsys hdis (σ := σ) (G := fun i p => (c i p).2)
    (G' := fun i p => 4 * ((i : ℕ) : ℝ) + σ i * p.2) (K := fun j p => (a j p).2) (K' := arcHeight)
    (fun i => contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hcs i)))
    (fun i s t => congrArg Prod.snd (hcp i s t)) hσd
    (fun i => contDiff_const.add (contDiff_const.mul contDiff_snd)) (fun _ _ _ => rfl)
    (fun i p _ => ?_) (fun j => (hr j).2.1) hKd
    (fun j => (contDiff_const.add contDiff_snd).contDiffOn) (fun j p hp => ?_) ?_ ?_
  · rw [((hasFDerivAt_snd.const_mul (σ i)).const_add _).fderiv]
    rcases hσ i with h | h <;> simp [h]
  · unfold arcHeight; rw [fderivWithin_add_snd _ hp]; exact one_pos
  · rw [hset]
    ext x
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | hy)
      · exact Or.inl ⟨i, s, t, ht, Prod.ext (hcv i s t ht).symm rfl⟩
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨j, q, hq, Prod.ext (hav j q hq).symm rfl⟩)
    · rintro (⟨i, s, t, ht, rfl⟩ | hy)
      · exact Or.inl ⟨i, s, t, ht, Prod.ext (hcv i s t ht) rfl⟩
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨j, q, hq, Prod.ext (hav j q hq) rfl⟩)
  · show bandSystemSet _ _ = _
    ext x
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | hy)
      · refine Or.inl ⟨i, s, σ i * t, ?_, Prod.ext rfl ?_⟩
        · rcases hσ i with h | h <;> simp [h, ht]
        · rcases hσ i with h | h <;> simp [h, bandOver, loopHeight]
      · exact Or.inr hy
    · rintro (⟨i, s, t, ht, rfl⟩ | hy)
      · refine Or.inl ⟨i, s, σ i * t, ?_, Prod.ext rfl ?_⟩
        · rcases hσ i with h | h <;> simp [h, ht]
        · simp [bandOver, loopHeight]
      · exact Or.inr hy

end Skein.RogerYang.ArcDetermined
