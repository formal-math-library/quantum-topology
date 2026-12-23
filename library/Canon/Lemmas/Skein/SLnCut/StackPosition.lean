/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.LiftsStack
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stacks in position for cutting

Increasing changes of the height move webs by isotopies and keep drawings transverse to a subset
of the surface.  Hence all stacks of two webs are isotopic, and along a cut map two webs and
their stack can be moved to positions with lifts in which the sum over the lifts of the stack is
the product of the two sums.

## Main statements

* `Skein.FramedWeb.IsStack.isotopic`: two stacks of the same webs are isotopic.
* `Skein.IsCutMap.exists_isotopic_stack_lifts`: the stack in position.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map carries the oriented framed points of a curve to those of the image curve. -/
theorem image_framedPoints {φ : M → N} (hφ : ∀ p, MDifferentiableAt J J' φ p)
    {F : ℝ → TangentBundle J M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t) :
    tangentPairMap (J' := J') φ '' framedPoints F s =
      framedPoints (fun t => tangentMap J J' φ (F t)) s := by
  have key : ∀ t ∈ s, ∀ a b c : ℝ, tangentPairMap (J' := J') φ
      ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + c • curveVelocity F s t⟩ = _ :=
    fun t ht a b c => tangentPairMap_framed (G := fun t => tangentMap J J' φ (F t)) rfl
      (curveVelocity_comp_map hφ (hs t ht) ht (hF t ht) fun _ _ => rfl) a b c
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, key t ht a b c⟩
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, key t ht a b c⟩

end Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ} {g : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The oriented framed points of a web with changed heights are the images of those of the
web. -/
theorem webFrames_liftHeight (hg : ContDiff ℝ ∞ g) (h : IsWebParam n c e) :
    webFrames (fun i => liftHeight g (c i)) (fun j => liftHeight g (e j)) =
      tangentPairMap (Prod.map (id : S → S) g) '' webFrames c e := by
  have hΦ : ∀ p : S × ℝ, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (Prod.map (id : S → S) g) p := fun p =>
    (contMDiff_id.prodMap hg.contMDiff).mdifferentiableAt (n := ∞) (by simp)
  rw [webFrames, webFrames, image_union, image_iUnion, image_iUnion]
  exact congrArg₂ (· ∪ ·)
    (iUnion_congr fun i => (image_framedPoints hΦ uniqueDiffOn_univ
      fun t ht => ((h.1 i).1.1 t ht).mdifferentiableWithinAt (by simp)).symm)
    (iUnion_congr fun j => (image_framedPoints hΦ (uniqueDiffOn_Icc zero_lt_one)
      fun t ht => ((h.2.1 j).1.1 t ht).mdifferentiableWithinAt (by simp)).symm)

omit [IsManifold I ∞ S] in
/-- The vertices of edges with changed heights are the images of the vertices. -/
theorem webVertices_liftHeight :
    webVertices (fun j => liftHeight g (e j)) = Prod.map (id : S → S) g '' webVertices e := by
  ext q
  constructor
  · rintro ⟨hq, x, rfl⟩
    exact ⟨(endFrame e x).proj, ⟨hq, x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hq, x, rfl⟩, rfl⟩
    exact ⟨hq, x, rfl⟩

omit [IsManifold I ∞ S] in
/-- The end points of edges with changed heights are the images of the end points. -/
theorem webStates_liftHeight (s : Fin nE → Bool → Fin n) :
    webStates (fun j => liftHeight g (e j)) s =
      fun k => Prod.map (id : S → S) g '' webStates e s k := by
  ext k q
  constructor
  · rintro ⟨hq, x, rfl, hk⟩
    exact ⟨(endFrame e x).proj, ⟨hq, x, rfl, hk⟩, rfl⟩
  · rintro ⟨_, ⟨hq, x, rfl, hk⟩, rfl⟩
    exact ⟨hq, x, rfl, hk⟩

/-- A smooth family of increasing changes of the height keeps families of curves smooth and their
framings continuous. -/
theorem contMDiffOn_liftHeight_family {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2)
    {F : ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set (ℝ × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 p.2).proj) s ∧
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) s) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (liftHeight (G p.1) (F p.1) p.2).proj) s ∧
      ContinuousOn (fun p : ℝ × ℝ => liftHeight (G p.1) (F p.1) p.2) s := by
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Prod.map (id : S → S) (G q.1) q.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (hG.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  refine ⟨?_, (continuous_tangentMap_family (Ψ := fun u => Prod.map id (G u)) hΨ).comp_continuousOn
    (continuousOn_fst.prodMk hF.2)⟩
  refine hΨ.comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (F p.1 p.2).proj)) ?_
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiffOn_fst.prodMk (by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.1)

/-- An increasing change of the height keeps a drawing transverse. -/
theorem IsTransverseDrawing.liftHeight {A : Set S} (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x, 0 < deriv g x) (h : IsWebParam n c e) (hT : IsTransverseDrawing A c e) :
    IsTransverseDrawing A (fun i => Skein.liftHeight g (c i))
      (fun j => Skein.liftHeight g (e j)) := by
  have hΦd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) g) :=
    (contMDiff_id.prodMap hg.contMDiff).mdifferentiable (n := ∞) (by simp)
  have key : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) (t a r : ℝ),
      UniqueDiffWithinAt ℝ s t →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t → 0 < r →
      @Eq (E × ℝ) (F t).2 (a • (show E × ℝ from curveVelocity F s t) + ((0 : E), r)) →
      ∃ a' r' : ℝ, 0 < r' ∧ @Eq (E × ℝ) (Skein.liftHeight g F t).2
        (a' • (show E × ℝ from curveVelocity (Skein.liftHeight g F) s t) + ((0 : E), r')) := by
    intro F s t a r hs hF hr heq
    refine ⟨a, r * deriv g (F t).proj.2, mul_pos hr (hpos _), ?_⟩
    have hv : @Eq (E × ℝ) (curveVelocity (Skein.liftHeight g F) s t)
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g) (F t).proj
          (curveVelocity F s t)) :=
      curveVelocity_tangentMap (hΦd _) hF hs.uniqueMDiffWithinAt
    refine (congrArg (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) g)
      (F t).proj) heq).trans ((map_add _ _ _).trans ?_)
    exact congrArg₂ (fun x y : E × ℝ => x + y)
      ((map_smul _ _ _).trans (congrArg (a • · : E × ℝ → E × ℝ) hv.symm))
      (mfderiv_changeHeight hg _ _ _)
  refine ⟨hT.end_notMem, fun i t hA => ?_, fun j t ht hA => ?_, fun p hp q hq hpA hqA hc he => ?_⟩
  · obtain ⟨htr, a, r, hr, heq⟩ := hT.circle i t hA
    exact ⟨htr, key _ _ t a r (uniqueDiffOn_univ t trivial)
      (((h.1 i).1.1 t trivial).mdifferentiableWithinAt (by simp)) hr heq⟩
  · obtain ⟨htr, a, r, hr, heq⟩ := hT.edge j t ht hA
    exact ⟨htr, key _ _ t a r (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))
      (((h.2.1 j).1.1 t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt (by simp)) hr heq⟩
  · rw [webFrames_liftHeight hg h] at hp hq
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hq
    exact congrArg (Prod.map (id : S → S) g) (hT.heights x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩
      hpA hqA hc ((strictMono_of_deriv_pos hpos).injective he))

namespace FramedWeb

/-- The web with the heights changed by an increasing function. -/
def mapHeight (W : FramedWeb I S n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x, 0 < deriv g x) : FramedWeb I S n where
  frames := tangentPairMap (Prod.map (id : S → S) g) '' W.frames
  vertices := Prod.map (id : S → S) g '' W.vertices
  states k := Prod.map (id : S → S) g '' W.states k
  exists_param := by
    obtain ⟨nC, nE, c, e, s, h, hf, hv, hs⟩ := W.exists_param
    exact ⟨nC, nE, _, _, s, h.liftHeight hg hpos, by rw [hf, webFrames_liftHeight hg h],
      by rw [hv, webVertices_liftHeight], by rw [webStates_liftHeight, hs]⟩

/-- The points of a web with changed heights have their heights in the range of the change. -/
theorem snd_mem_range_of_mem_carrier_mapHeight (W : FramedWeb I S n) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x, 0 < deriv g x) {z : S × ℝ} (hz : z ∈ (W.mapHeight g hg hpos).carrier) :
    z.2 ∈ range g := by
  obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hz
  exact ⟨_, rfl⟩

/-- Changing heights respects isotopy. -/
theorem Isotopic.mapHeight (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < deriv g x)
    {W W' : FramedWeb I S n} (h : W.Isotopic W') :
    (W.mapHeight g hg hpos).Isotopic (W'.mapHeight g hg hpos) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel U U' hd =>
    obtain ⟨nC, nE, c, e, s, hc, he, hp, hf, hv, hs, hf', hv', hs'⟩ := hd
    refine .rel _ _ ⟨nC, nE, fun u i => liftHeight g (c u i), fun u j => liftHeight g (e u j), s,
      fun i => ?_, fun j => contMDiffOn_liftHeight_family (G := fun _ => g)
        (hg.comp contDiff_snd) (F := fun u => e u j) (he j),
      fun u hu => (hp u hu).liftHeight hg hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family (G := fun _ => g) (hg.comp contDiff_snd)
        (F := fun u => c u i) (s := univ) ⟨(hc i).1.contMDiffOn, (hc i).2.continuousOn⟩
      exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
    · rw [webFrames_liftHeight hg (hp 0 ⟨le_rfl, zero_le_one⟩), ← hf]; rfl
    · rw [webVertices_liftHeight, ← hv]; rfl
    · rw [webStates_liftHeight, ← hs]; rfl
    · rw [webFrames_liftHeight hg (hp 1 ⟨zero_le_one, le_rfl⟩), ← hf']; rfl
    · rw [webVertices_liftHeight, ← hv']; rfl
    · rw [webStates_liftHeight, ← hs']; rfl

/-- The changes of height between the identity and `g`. -/
def heightPath (g : ℝ → ℝ) (u x : ℝ) : ℝ :=
  (1 - u) * x + u * g x

/-- The changes of height between the identity and an increasing one are jointly smooth, start
at the identity, end at the given one and increase. -/
theorem heightPath_spec (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < deriv g x) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => heightPath g p.1 p.2) ∧ heightPath g 0 = id ∧
      heightPath g 1 = g ∧ (∀ u, ContDiff ℝ ∞ (heightPath g u)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (heightPath g u) x := by
  refine ⟨((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (hg.comp contDiff_snd)), funext fun x => by simp [heightPath],
    funext fun x => by simp [heightPath],
    fun u => (contDiff_const.mul contDiff_id).add (contDiff_const.mul hg), fun u hu x => ?_⟩
  have hd : HasDerivAt (heightPath g u) ((1 - u) * 1 + u * deriv g x) x :=
    ((hasDerivAt_id x).const_mul (1 - u)).fun_add
      ((hg.differentiable (by simp) x).hasDerivAt.const_mul u)
  rw [hd.deriv]
  rcases eq_or_lt_of_le hu.1 with rfl | hlt
  · norm_num
  · nlinarith [mul_pos hlt (hpos x), hu.2]

/-- A web is isotopic to the web with changed heights. -/
theorem isotopic_mapHeight (W : FramedWeb I S n) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x, 0 < deriv g x) : W.Isotopic (W.mapHeight g hg hpos) := by
  obtain ⟨nC, nE, c, e, s, h, hf, hv, hs⟩ := W.exists_param
  obtain ⟨hG, hG0, hG1, hGd, hGp⟩ := heightPath_spec hg hpos
  have hid : ∀ F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      liftHeight (heightPath g 0) F = F := fun F => funext fun t => by
    rw [hG0]
    exact congrFun (tangentMap_id (I := I.prod 𝓘(ℝ, ℝ)) (M := S × ℝ)) (F t)
  refine .rel _ _ ⟨nC, nE, fun u i => liftHeight (heightPath g u) (c i),
    fun u j => liftHeight (heightPath g u) (e j), s, fun i => ?_,
    fun j => contMDiffOn_liftHeight_family hG (F := fun _ => e j)
      ⟨(h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
        (h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩,
    fun u hu => h.liftHeight (hGd u) (hGp u hu), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family hG (F := fun _ => c i) (s := univ)
      ⟨(h.1 i).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q _ => mem_univ _,
        (h.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => mem_univ _⟩
    exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
  · simpa only [hid] using hf
  · simpa only [hid] using hv
  · simpa only [hid] using hs
  · simp only [hG1]
    rw [webFrames_liftHeight hg h, ← hf]; rfl
  · simp only [hG1]
    rw [webVertices_liftHeight, ← hv]; rfl
  · simp only [hG1]
    rw [webStates_liftHeight, ← hs]; rfl

/-- Two families of webs at heights of opposite signs give a deformation of their unions. -/
theorem deformation_union {kC kE kC' kE' : ℕ}
    {c : ℝ → Fin kC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin kE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin kE → Bool → Fin n}
    {c' : ℝ → Fin kC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e' : ℝ → Fin kE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s' : Fin kE' → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hc' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c' p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c' p.1 i p.2)
    (he' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e' p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e' p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u) ∧ IsWebParam n (c' u) (e' u) ∧
      (∀ i t, 0 < (c u i t).proj.2) ∧ (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (e u j t).proj.2) ∧
      (∀ i t, (c' u i t).proj.2 < 0) ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e' u j t).proj.2 < 0)
    {W W' : FramedWeb I S n}
    (hf : W.frames = webFrames (c 0) (e 0) ∪ webFrames (c' 0) (e' 0))
    (hv : W.vertices = webVertices (e 0) ∪ webVertices (e' 0))
    (hs : ∀ k, W.states k = webStates (e 0) s k ∪ webStates (e' 0) s' k)
    (hf' : W'.frames = webFrames (c 1) (e 1) ∪ webFrames (c' 1) (e' 1))
    (hv' : W'.vertices = webVertices (e 1) ∪ webVertices (e' 1))
    (hs' : ∀ k, W'.states k = webStates (e 1) s k ∪ webStates (e' 1) s' k) :
    W.Deformation W' := by
  refine ⟨_, _, fun u => Fin.append (c u) (c' u), fun u => Fin.append (e u) (e' u),
    Fin.append s s', fun i => ?_, fun j => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [hc i, hc' i]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [he j, he' j]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp u hu
    exact h1.append h2 h3 h4 h5 h6
  · rw [webFrames_append, hf]
  · rw [webVertices_append, hv]
  · funext k; rw [webStates_append, hs]
  · rw [webFrames_append, hf']
  · rw [webVertices_append, hv']
  · funext k; rw [webStates_append, hs']

/-- The change of height into the negative numbers is smooth and increasing. -/
theorem contDiff_neg_exp_neg :
    ContDiff ℝ ∞ (fun x : ℝ => -Real.exp (-x)) ∧
      ∀ x, 0 < deriv (fun x : ℝ => -Real.exp (-x)) x := by
  refine ⟨(contDiff_neg.exp).neg, fun x => ?_⟩
  have hd : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-x)) x := by
    simpa using ((hasDerivAt_id' x).neg.exp).fun_neg
  rw [hd.deriv]
  exact Real.exp_pos _

/-- The exponential function as a change of height is increasing. -/
theorem deriv_exp_pos : ∀ x, 0 < deriv Real.exp x := fun x => by
  rw [Real.deriv_exp]
  exact Real.exp_pos x

/-- **All stacks of two webs are isotopic.** -/
theorem IsStack.isotopic {W₁ W₂ W W' : FramedWeb I S n} (h : IsStack W₁ W₂ W)
    (h' : IsStack W₁ W₂ W') : W.Isotopic W' := by
  obtain ⟨hgn, hgn'⟩ := contDiff_neg_exp_neg
  let P : FramedWeb I S n → FramedWeb I S n := fun U =>
    U.mapHeight Real.exp Real.contDiff_exp deriv_exp_pos
  let N : FramedWeb I S n → FramedWeb I S n := fun U =>
    U.mapHeight (fun x => -Real.exp (-x)) hgn hgn'
  have hP : ∀ U, ∀ z ∈ (P U).carrier, (0 : ℝ) < z.2 := fun U z hz => by
    obtain ⟨x, hx⟩ := snd_mem_range_of_mem_carrier_mapHeight U _ _ hz
    exact hx ▸ Real.exp_pos x
  have hN : ∀ U, ∀ z ∈ (N U).carrier, z.2 < (0 : ℝ) := fun U z hz => by
    obtain ⟨x, hx⟩ := snd_mem_range_of_mem_carrier_mapHeight U _ _ hz
    exact hx ▸ neg_neg_of_pos (Real.exp_pos _)
  choose R hRf hRv hRs using fun U V => exists_union (hP U) (hN V)
  -- changing one of the two webs
  have step₁ : ∀ U U' V, U.Isotopic U' → (R U V).Isotopic (R U' V) := by
    intro U U' V hU
    induction hU with
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    | rel U U' hd =>
      obtain ⟨nC, nE, c, e, s, hc, he, hp, hf, hv, hs, hf', hv', hs'⟩ := hd
      obtain ⟨kC, kE, a, b, t, hab, haf, hav, has⟩ := V.exists_param
      refine .rel _ _ (deformation_union (c := fun u i => liftHeight Real.exp (c u i))
        (e := fun u j => liftHeight Real.exp (e u j)) (s := s)
        (c' := fun _ i => liftHeight (fun x => -Real.exp (-x)) (a i))
        (e' := fun _ j => liftHeight (fun x => -Real.exp (-x)) (b j)) (s' := t)
        (fun i => ?_) (fun j => contMDiffOn_liftHeight_family (G := fun _ => Real.exp)
          (Real.contDiff_exp.comp contDiff_snd) (F := fun u => e u j) (he j))
        (fun i => ?_) (fun j => contMDiffOn_liftHeight_family (G := fun _ x => -Real.exp (-x))
          (hgn.comp contDiff_snd)
          (F := fun _ => b j) ⟨(hab.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn
            fun q hq => hq.2, (hab.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
        (fun u hu => ⟨(hp u hu).liftHeight Real.contDiff_exp deriv_exp_pos,
          hab.liftHeight hgn hgn', fun _ _ => Real.exp_pos _, fun _ _ _ => Real.exp_pos _,
          fun _ _ => neg_neg_of_pos (Real.exp_pos _),
          fun _ _ _ => neg_neg_of_pos (Real.exp_pos _)⟩) ?_ ?_ ?_ ?_ ?_ ?_)
      · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family (G := fun _ => Real.exp)
          (Real.contDiff_exp.comp contDiff_snd) (F := fun u => c u i) (s := univ)
          ⟨(hc i).1.contMDiffOn, (hc i).2.continuousOn⟩
        exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
      · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family (G := fun _ x => -Real.exp (-x))
          (hgn.comp contDiff_snd) (F := fun _ => a i) (s := univ)
          ⟨(hab.1 i).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q _ => mem_univ _,
            (hab.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => mem_univ _⟩
        exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
      · rw [hRf, webFrames_liftHeight Real.contDiff_exp (hp 0 ⟨le_rfl, zero_le_one⟩),
          webFrames_liftHeight hgn hab, ← hf, ← haf]; rfl
      · rw [hRv, webVertices_liftHeight, webVertices_liftHeight, ← hv, ← hav]; rfl
      · intro k; rw [hRs, webStates_liftHeight, webStates_liftHeight, ← hs, ← has]; rfl
      · rw [hRf, webFrames_liftHeight Real.contDiff_exp (hp 1 ⟨zero_le_one, le_rfl⟩),
          webFrames_liftHeight hgn hab, ← hf', ← haf]; rfl
      · rw [hRv, webVertices_liftHeight, webVertices_liftHeight, ← hv', ← hav]; rfl
      · intro k; rw [hRs, webStates_liftHeight, webStates_liftHeight, ← hs', ← has]; rfl
  have step₂ : ∀ U V V', V.Isotopic V' → (R U V).Isotopic (R U V') := by
    intro U V V' hV
    induction hV with
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    | rel V V' hd =>
      obtain ⟨nC, nE, c, e, s, hc, he, hp, hf, hv, hs, hf', hv', hs'⟩ := hd
      obtain ⟨kC, kE, a, b, t, hab, haf, hav, has⟩ := U.exists_param
      refine .rel _ _ (deformation_union (c := fun _ i => liftHeight Real.exp (a i))
        (e := fun _ j => liftHeight Real.exp (b j)) (s := t)
        (c' := fun u i => liftHeight (fun x => -Real.exp (-x)) (c u i))
        (e' := fun u j => liftHeight (fun x => -Real.exp (-x)) (e u j)) (s' := s)
        (fun i => ?_) (fun j => contMDiffOn_liftHeight_family (G := fun _ => Real.exp)
          (Real.contDiff_exp.comp contDiff_snd) (F := fun _ => b j)
          ⟨(hab.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
            (hab.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
        (fun i => ?_) (fun j => contMDiffOn_liftHeight_family (G := fun _ x => -Real.exp (-x))
          (hgn.comp contDiff_snd)
          (F := fun u => e u j) (he j))
        (fun u hu => ⟨hab.liftHeight Real.contDiff_exp deriv_exp_pos,
          (hp u hu).liftHeight hgn hgn', fun _ _ => Real.exp_pos _, fun _ _ _ => Real.exp_pos _,
          fun _ _ => neg_neg_of_pos (Real.exp_pos _),
          fun _ _ _ => neg_neg_of_pos (Real.exp_pos _)⟩) ?_ ?_ ?_ ?_ ?_ ?_)
      · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family (G := fun _ => Real.exp)
          (Real.contDiff_exp.comp contDiff_snd) (F := fun _ => a i) (s := univ)
          ⟨(hab.1 i).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q _ => mem_univ _,
            (hab.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => mem_univ _⟩
        exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
      · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family (G := fun _ x => -Real.exp (-x))
          (hgn.comp contDiff_snd) (F := fun u => c u i) (s := univ)
          ⟨(hc i).1.contMDiffOn, (hc i).2.continuousOn⟩
        exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
      · rw [hRf, webFrames_liftHeight Real.contDiff_exp hab,
          webFrames_liftHeight hgn (hp 0 ⟨le_rfl, zero_le_one⟩), ← hf, ← haf]; rfl
      · rw [hRv, webVertices_liftHeight, webVertices_liftHeight, ← hv, ← hav]; rfl
      · intro k; rw [hRs, webStates_liftHeight, webStates_liftHeight, ← hs, ← has]; rfl
      · rw [hRf, webFrames_liftHeight Real.contDiff_exp hab,
          webFrames_liftHeight hgn (hp 1 ⟨zero_le_one, le_rfl⟩), ← hf', ← haf]; rfl
      · rw [hRv, webVertices_liftHeight, webVertices_liftHeight, ← hv', ← hav]; rfl
      · intro k; rw [hRs, webStates_liftHeight, webStates_liftHeight, ← hs', ← has]; rfl
  -- a union of separated webs and the union of the moved webs
  have base : ∀ U V X : FramedWeb I S n, (∀ z ∈ U.carrier, 0 < z.2) →
      (∀ z ∈ V.carrier, z.2 < 0) → X.frames = U.frames ∪ V.frames →
      X.vertices = U.vertices ∪ V.vertices → (∀ k, X.states k = U.states k ∪ V.states k) →
      X.Isotopic (R U V) := by
    intro U V X hU hV hXf hXv hXs
    obtain ⟨nC, nE, c, e, s, h, hf, hv, hs⟩ := U.exists_param
    obtain ⟨kC, kE, a, b, t, hab, haf, hav, has⟩ := V.exists_param
    obtain ⟨hG, hG0, hG1, hGd, hGp⟩ := heightPath_spec Real.contDiff_exp deriv_exp_pos
    obtain ⟨hK, hK0, hK1, hKd, hKp⟩ := heightPath_spec hgn hgn'
    have hid : ∀ F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        liftHeight id F = F := fun F => funext fun r =>
      congrFun (tangentMap_id (I := I.prod 𝓘(ℝ, ℝ)) (M := S × ℝ)) (F r)
    have hup : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, 0 < x → 0 < heightPath Real.exp u x := by
      intro u hu x hx
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · simpa [heightPath] using hx
      · have h1 := mul_pos hlt (Real.exp_pos x)
        have h2 := mul_nonneg (sub_nonneg.2 hu.2) hx.le
        simp only [heightPath]
        linarith
    have hdown : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, x < 0 →
        heightPath (fun x => -Real.exp (-x)) u x < 0 := by
      intro u hu x hx
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · simpa [heightPath] using hx
      · have h1 := mul_pos hlt (Real.exp_pos (-x))
        have h2 := mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 hx.le)
        simp only [heightPath]
        linarith
    have hcU := fun i r => hU _ ((mem_carrier_iff_of_frames_eq hf).2 (Or.inl ⟨i, r, rfl⟩))
    have heU := fun j r (hr : r ∈ Icc (0 : ℝ) 1) =>
      hU _ ((mem_carrier_iff_of_frames_eq hf).2 (Or.inr ⟨j, r, hr, rfl⟩))
    have hcV := fun i r => hV _ ((mem_carrier_iff_of_frames_eq haf).2 (Or.inl ⟨i, r, rfl⟩))
    have heV := fun j r (hr : r ∈ Icc (0 : ℝ) 1) =>
      hV _ ((mem_carrier_iff_of_frames_eq haf).2 (Or.inr ⟨j, r, hr, rfl⟩))
    refine .rel _ _ (deformation_union (c := fun u i => liftHeight (heightPath Real.exp u) (c i))
      (e := fun u j => liftHeight (heightPath Real.exp u) (e j)) (s := s)
      (c' := fun u i => liftHeight (heightPath (fun x => -Real.exp (-x)) u) (a i))
      (e' := fun u j => liftHeight (heightPath (fun x => -Real.exp (-x)) u) (b j)) (s' := t)
      (fun i => ?_) (fun j => contMDiffOn_liftHeight_family hG (F := fun _ => e j)
        ⟨(h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
          (h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
      (fun i => ?_) (fun j => contMDiffOn_liftHeight_family hK (F := fun _ => b j)
        ⟨(hab.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
          (hab.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
      (fun u hu => ⟨h.liftHeight (hGd u) (hGp u hu), hab.liftHeight (hKd u) (hKp u hu),
        fun i r => hup u hu _ (hcU i r), fun j r hr => hup u hu _ (heU j r hr),
        fun i r => hdown u hu _ (hcV i r), fun j r hr => hdown u hu _ (heV j r hr)⟩)
      ?_ ?_ ?_ ?_ ?_ ?_)
    · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family hG (F := fun _ => c i) (s := univ)
        ⟨(h.1 i).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q _ => mem_univ _,
          (h.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => mem_univ _⟩
      exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
    · obtain ⟨h1, h2⟩ := contMDiffOn_liftHeight_family hK (F := fun _ => a i) (s := univ)
        ⟨(hab.1 i).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q _ => mem_univ _,
          (hab.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => mem_univ _⟩
      exact ⟨contMDiffOn_univ.1 h1, continuousOn_univ.1 h2⟩
    · simp only [hG0, hK0, hid]; rw [hXf, hf, haf]
    · simp only [hG0, hK0, hid]; rw [hXv, hv, hav]
    · intro k; simp only [hG0, hK0, hid]; rw [hXs, hs, has]
    · simp only [hG1, hK1]
      rw [hRf, webFrames_liftHeight Real.contDiff_exp h, webFrames_liftHeight hgn hab, ← hf,
        ← haf]; rfl
    · simp only [hG1, hK1]
      rw [hRv, webVertices_liftHeight, webVertices_liftHeight, ← hv, ← hav]; rfl
    · intro k
      simp only [hG1, hK1]
      rw [hRs, webStates_liftHeight, webStates_liftHeight, ← hs, ← has]; rfl
  obtain ⟨U₁, U₂, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨V₁, V₂, k1, k2, k3, k4, k5, k6, k7⟩ := h'
  exact .trans _ _ _ (base U₁ U₂ W h3 h4 h5 h6 h7) (.trans _ _ _
    (.trans _ _ _ (step₁ U₁ V₁ U₂ (.trans _ _ _ (.symm _ _ h1) k1))
      (step₂ V₁ U₂ V₂ (.trans _ _ _ (.symm _ _ h2) k2)))
    (.symm _ _ (base V₁ V₂ W' k3 k4 k5 k6 k7)))

end FramedWeb

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {pr : S₀ → S}
  {A : Set S}
  {n : ℕ} {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {R : Type*} [CommRing R] {v : Rˣ}

/-- **A stack in position.**  Two webs and their stack are isotopic to webs with lifts such that
the sum of the classes of the lifts of the stack is the product of the sums for the two webs. -/
theorem exists_isotopic_stack_lifts (hj : IsCutMap pr A) (hn : 0 < n)
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (hchart : ∀ x ∈ A, ∃ e ψ, KRel.IsWallChart o A e ψ ∧ x ∈ e.source)
    (W₁ W₂ W : FramedWeb (𝓡∂ 2) S n) (hW : FramedWeb.IsStack W₁ W₂ W) :
    ∃ W₁' W₂' W' : FramedWeb (𝓡∂ 2) S n, W₁.Isotopic W₁' ∧ W₂.Isotopic W₂' ∧ W.Isotopic W' ∧
      (FramedWeb.lifts pr W₁').Nonempty ∧ (FramedWeb.lifts pr W₂').Nonempty ∧
      (FramedWeb.lifts pr W').Nonempty ∧
      ∑ᶠ U ∈ FramedWeb.lifts pr W', StatedSLnSkein.mk o₀ R v U =
        (∑ᶠ U ∈ FramedWeb.lifts pr W₁', StatedSLnSkein.mk o₀ R v U) *
          ∑ᶠ U ∈ FramedWeb.lifts pr W₂', StatedSLnSkein.mk o₀ R v U := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have key : ∀ (U : FramedWeb (𝓡∂ 2) S n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
      (hpos : ∀ x, 0 < deriv g x), ∃ T : FramedWeb (𝓡∂ 2) S n, U.Isotopic T ∧
        (T.lifts pr).Nonempty ∧ ∀ z ∈ T.carrier, z.2 ∈ range g := by
    intro U g hg hpos
    obtain ⟨nC, nE, c, e, s, U', hU', hp, hf, hv, -, hT⟩ :=
      SLnCut.exists_isotopic_isTransverseDrawing hE o hj.isClosed_wall hchart U
    refine ⟨U'.mapHeight g hg hpos, .trans _ _ _ hU' (U'.isotopic_mapHeight hg hpos),
      hj.lifts_nonempty_of_isTransverseDrawing hn (hp.liftHeight hg hpos)
        (hT.liftHeight hg hpos hp) ?_ ?_,
      fun z hz => U'.snd_mem_range_of_mem_carrier_mapHeight hg hpos hz⟩
    · rw [webFrames_liftHeight hg hp, ← hf]; rfl
    · rw [webVertices_liftHeight, ← hv]; rfl
  obtain ⟨T₁, hi₁, hne₁, h₁⟩ := key W₁ Real.exp Real.contDiff_exp FramedWeb.deriv_exp_pos
  obtain ⟨T₂, hi₂, hne₂, h₂⟩ :=
    key W₂ _ FramedWeb.contDiff_neg_exp_neg.1 FramedWeb.contDiff_neg_exp_neg.2
  have h₁' : ∀ z ∈ T₁.carrier, 0 < z.2 := fun z hz => by
    obtain ⟨x, hx⟩ := h₁ z hz
    exact hx ▸ Real.exp_pos x
  have h₂' : ∀ z ∈ T₂.carrier, z.2 < 0 := fun z hz => by
    obtain ⟨x, hx⟩ := h₂ z hz
    exact hx ▸ neg_neg_of_pos (Real.exp_pos _)
  obtain ⟨W', hf, hv, hs⟩ := FramedWeb.exists_union h₁' h₂'
  exact ⟨T₁, T₂, W', hi₁, hi₂, hW.isotopic ⟨T₁, T₂, hi₁, hi₂, h₁', h₂', hf, hv, hs⟩, hne₁, hne₂,
    hj.lifts_nonempty_of_union h₁' h₂' hf hv hs hne₁ hne₂,
    hj.finsum_lifts_mk_union h₁' h₂' hf hv hs hne₁ hne₂⟩

end IsCutMap

end Skein
