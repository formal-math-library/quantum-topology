import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Cancellation
import Canon.Other.Proofs.Lemmas.Knot.ProperImmersion
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Putting other strands in the place of a braid in a link in a manifold

Where a link with arcs in a three-manifold meets the image of a box in a braid, other graphs over
the height may take the place of the strands. The substitution is, near every point of the link,
the restriction of a local diffeomorphism that depends smoothly on the graphs, so it takes proper
immersions to proper immersions, and strands that never meet give a link.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The map of space that moves the graph `S` to the graph `P` parallel to the horizontal
planes. -/
def bend (P S : ℝ → V) (x : V) : V := x + (P (x 2) - S (x 2))

lemma bend_bend {P S : ℝ → V} (hP : ∀ z, P z 2 = z) (hS : ∀ z, S z 2 = z) (x : V) :
    bend S P (bend P S x) = x := by
  have h : bend P S x 2 = x 2 := by simp [bend, hP, hS]
  rw [bend, h, bend]
  abel

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a m : ℕ}

/-- A link meets the image of the box under a chart in the braid of a pure word. -/
structure SeesBraidIn (e : V → M) (w : BraidWord m) (L : ProperLink J M c a) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding e
  contMDiff : ContMDiff (𝓡 3) J ∞ e
  bijective : ∀ x, Function.Bijective (mfderiv (𝓡 3) J e x)
  isPure : BraidGroup.toPerm (BraidGroup.ofWord w) = 1
  inter_box : L.image ∩ e '' box m = e '' geometricBraid w

variable {e : V → M} {w : BraidWord m} {L : ProperLink J M c a}

lemma circle_mem_image (L : ProperLink J M c a) (i : Fin c) (t : ℝ) : L.circle i t ∈ L.image :=
  Or.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)

lemma arc_mem_image (L : ProperLink J M c a) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    L.arc i t ∈ L.image :=
  Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)

namespace SeesBraidIn

lemma relink_strand (h : SeesBraidIn e w L) (P : Fin m → ℝ → V) (p : Fin m) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : relink e (strand w) P (e (strand w p z)) = e (P p z) := by
  have hx : ∃ q y, y ∈ Icc (0 : ℝ) 1 ∧ e (strand w q y) = e (strand w p z) := ⟨p, z, hz, rfl⟩
  rw [relink, dif_pos hx]
  have key : ∀ q y, strand w q y = strand w p z → e (P q y) = e (P p z) := fun q y hq => by
    obtain ⟨rfl, rfl⟩ := strand_injective w hq
    rfl
  exact key _ _ (h.isOpenEmbedding.injective hx.choose_spec.choose_spec.2)

omit [TopologicalSpace M] [T2Space M] in
lemma relink_of_notMem (P : Fin m → ℝ → V) {x : M} (hx : x ∉ e '' box m) :
    relink e (strand w) P x = x :=
  dif_neg fun ⟨p, _, hz, e'⟩ => hx ⟨_, strand_mem w p hz, e'⟩

omit [TopologicalSpace M] [T2Space M] in
lemma relink_self (x : M) : relink e (strand w) (strand w) x = x := by
  unfold relink
  split
  · next h => exact h.choose_spec.choose_spec.2
  · rfl

variable (h : SeesBraidIn e w L)

include h

lemma inside_or_outside {x : M} (hx : x ∈ L.image) :
    (∃ p z, z ∈ Icc (0 : ℝ) 1 ∧ x = e (strand w p z)) ∨ x ∉ e '' box m := by
  by_cases hb : x ∈ e '' box m
  · obtain ⟨y, hy, rfl⟩ := h.inter_box.subset ⟨hx, hb⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl ⟨p, z, hz, rfl⟩
  · exact Or.inr hb

lemma isClosed_image_box : IsClosed (e '' box m) :=
  ((isCompact_box m).image h.isOpenEmbedding.continuous).isClosed

lemma isInteriorPoint (x : V) : J.IsInteriorPoint (e x) :=
  (h.contMDiff.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (h.bijective x).surjective BoundarylessManifold.isInteriorPoint

/-- The inverse of the chart is smooth on its image. -/
lemma contMDiffAt_invFun (x : V) : ContMDiffAt J (𝓡 3) ∞ (Function.invFun e) (e x) := by
  set κ := extChartAt J (e x)
  have hκ : ContMDiffAt J 𝓘(ℝ, V) ∞ κ (e x) := contMDiffAt_extChartAt
  have hf : ContDiffAt ℝ ∞ (κ ∘ e) x := contMDiffAt_iff_contDiffAt.1 (hκ.comp x (h.contMDiff x))
  have hd : fderiv ℝ (κ ∘ e) x = (mfderiv J 𝓘(ℝ, V) κ (e x)).comp (mfderiv (𝓡 3) J e x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x (hκ.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))
  have hbij : Function.Bijective (fderiv ℝ (κ ∘ e) x) := by
    obtain ⟨E, hE⟩ := isInvertible_mfderiv_extChartAt (I := J) (mem_extChartAt_source (e x))
    rw [hd, ← hE]
    exact E.bijective.comp (h.bijective x)
  set D : V ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (fderiv ℝ (κ ∘ e) x).toLinearMap hbij).toContinuousLinearEquiv
  have hD : HasFDerivAt (κ ∘ e) (D : V →L[ℝ] V) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (((hf.to_localInverse hD hn).contMDiffAt).comp (e x) hκ).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpenEmbedding.isOpenMap.image_mem_nhds
    (hf.hasStrictFDerivAt' hD hn).eventually_left_inverse] with y ⟨z, hz, hy⟩
  rw [← hy, Function.leftInverse_invFun h.isOpenEmbedding.injective, Function.comp_apply]
  exact hz.symm

/-- Near each point of the link, substituting curves is a map that depends smoothly on the curves
and is a local diffeomorphism when they are graphs over the height. -/
theorem exists_germ {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z)
    (s₀ : ℝ) {x₀ : M} (hx₀ : x₀ ∈ L.image) :
    ∃ G : ℝ × M → M, ContMDiffAt (𝓘(ℝ).prod J) J ∞ G (s₀, x₀) ∧
      ((∀ p z, P s₀ p z 2 = z) → Function.Injective (mfderiv J J (fun x => G (s₀, x)) x₀)) ∧
      ∀ᶠ x in 𝓝[L.image] x₀, ∀ s, relink e (strand w) (P s) x = G (s, x) := by
  rcases h.inside_or_outside hx₀ with ⟨p, z₀, -, rfl⟩ | hx
  swap
  · refine ⟨Prod.snd, contMDiffAt_snd, ?_, ?_⟩
    · intro _
      show Function.Injective (mfderiv J J id x₀)
      rw [mfderiv_id]
      exact Function.injective_id
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isClosed_image_box.isOpen_compl.mem_nhds hx)]
        with x hx' s
      exact relink_of_notMem _ hx'
  set others : Set V := ⋃ q ∈ {q : Fin m | q ≠ p}, strand w q '' Icc 0 1 with ho
  have hclosed : IsClosed others := ((Set.toFinite _).isCompact_biUnion fun q _ =>
    isCompact_Icc.image (contDiff_strand w q).continuous).isClosed
  have hnot : strand w p z₀ ∉ others := fun hc => by
    obtain ⟨q, hq, z, -, hqz⟩ := mem_iUnion₂.1 hc
    exact hq (strand_injective w hqz).1
  obtain ⟨⟨hx1, hx2⟩, hy1⟩ := strand_mem_box w p (w.length * (1 - z₀))
  rw [abs_le] at hy1
  set U : Set V := ((fun x : V => x 0) ⁻¹' Ioo (0 : ℝ) (m + 1) ∩
    (fun x : V => x 1) ⁻¹' Ioo (-1 : ℝ) 1) ∩ othersᶜ
  have hU : IsOpen U := ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))).inter hclosed.isOpen_compl
  have hmem : strand w p z₀ ∈ U := by
    refine ⟨?_, hnot⟩
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, strand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hy1.1], by linarith [hy1.2]⟩
  have hinv : ∀ y, Function.invFun e (e y) = y :=
    Function.leftInverse_invFun h.isOpenEmbedding.injective
  have hcl : ∀ q : V → V, ContDiff ℝ ∞ q →
      ContMDiffAt J J ∞ (fun x => e (q (Function.invFun e x))) (e (strand w p z₀)) :=
    fun q hq => h.contMDiff.contMDiffAt.comp _ (hq.contMDiff.contMDiffAt.comp _
      (h.contMDiffAt_invFun _))
  have hbend : ∀ Q S : ℝ → V, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ S → ContDiff ℝ ∞ (bend Q S) :=
    fun Q S hQ hS => contDiff_id.add
      ((hQ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).sub
        (hS.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  refine ⟨fun q => e (bend (P q.1 p) (strand w p) (Function.invFun e q.2)), ?_, ?_, ?_⟩
  · have hb : ContDiff ℝ ∞ fun q : ℝ × V => bend (P q.1 p) (strand w p) q.2 := by
      have h2 : ContDiff ℝ ∞ fun q : ℝ × V => q.2 2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
      exact contDiff_snd.add (((hP p).comp (contDiff_fst.prodMk h2)).sub
        ((contDiff_strand w p).comp h2))
    exact h.contMDiff.contMDiffAt.comp _ (hb.contMDiff.contMDiffAt.comp _
      (contMDiffAt_fst.prodMk_space
        ((h.contMDiffAt_invFun (strand w p z₀)).comp (s₀, e (strand w p z₀)) contMDiffAt_snd)))
  · intro hheight
    have hPs : ContDiff ℝ ∞ (P s₀ p) := (hP p).comp (contDiff_const.prodMk contDiff_id)
    set g : M → M := fun x => e (bend (P s₀ p) (strand w p) (Function.invFun e x))
    set y := bend (P s₀ p) (strand w p) (strand w p z₀)
    have hg0 : g (e (strand w p z₀)) = e y := by simp [g, y, hinv]
    set f : M → M := fun x => e (bend (strand w p) (P s₀ p) (Function.invFun e x))
    have hf : MDifferentiableAt J J f (g (e (strand w p z₀))) := by
      rw [hg0]
      exact (h.contMDiff.contMDiffAt.comp _ ((hbend _ _ (contDiff_strand w p) hPs).contMDiff
        |>.contMDiffAt.comp _ (h.contMDiffAt_invFun _))).mdifferentiableAt (by simp)
    have hg : MDifferentiableAt J J g (e (strand w p z₀)) :=
      (hcl _ (hbend _ _ hPs (contDiff_strand w p))).mdifferentiableAt (by simp)
    have hid : f ∘ g =ᶠ[𝓝 (e (strand w p z₀))] id := by
      filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _)] with x ⟨v, hv⟩
      subst hv
      simp [f, g, hinv, bend_bend (hheight p) (strand_two w p)]
    have hcomp := (mfderiv_comp _ hf hg).symm.trans (hid.mfderiv_eq.trans mfderiv_id)
    intro u v huv
    have := congrArg (mfderiv J J f (g (e (strand w p z₀)))) huv
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at this
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (h.isOpenEmbedding.isOpenMap.image_mem_nhds (hU.mem_nhds hmem)), self_mem_nhdsWithin]
      with x ⟨y, ⟨⟨hy0, hy1'⟩, hyo⟩, hxy⟩ hxi s
    subst hxy
    simp only [hinv]
    by_cases hb : y ∈ box m
    · obtain ⟨_, hv, hev⟩ := h.inter_box.subset ⟨hxi, mem_image_of_mem e hb⟩
      obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hv
      obtain rfl := h.isOpenEmbedding.injective hev
      obtain rfl : q = p := by_contra fun hq =>
        hyo (mem_iUnion₂.2 ⟨q, hq, z, hz, rfl⟩)
      rw [h.relink_strand _ _ hz]
      simp [bend, strand_two]
    · have hz : y 2 ∉ Ioo (0 : ℝ) 1 := fun hz =>
        hb ⟨Ioo_subset_Icc_self hy0, Ioo_subset_Icc_self hy1', Ioo_subset_Icc_self hz⟩
      rw [relink_of_notMem _ fun ⟨v, hv, hev⟩ => hb (h.isOpenEmbedding.injective hev ▸ hv)]
      simp [bend, hout s p _ hz, strand_eq_nil w h.isPure p hz]

/-- Substituting a smooth family of graphs is smooth along the link, also in the parameter. -/
theorem contMDiffOn_relink {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z)
    {γ : ℝ → M} {S : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ) J ∞ γ S) (hmem : MapsTo γ S L.image) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q : ℝ × ℝ => relink e (strand w) (P q.1) (γ q.2))
      (univ ×ˢ S) := by
  rintro ⟨s₀, t₀⟩ ⟨-, ht₀⟩
  obtain ⟨G, hG, -, hev⟩ := h.exists_germ hP hout s₀ (hmem ht₀)
  have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ S) S := fun q hq => hq.2
  have hγ2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q : ℝ × ℝ => γ q.2) (univ ×ˢ S) (s₀, t₀) :=
    (hγ t₀ ht₀).comp _ contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt hsnd
  have hpair : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod J) ∞
      (fun q : ℝ × ℝ => (q.1, γ q.2)) (univ ×ˢ S) (s₀, t₀) :=
    contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt.prodMk hγ2
  have hev' : ∀ᶠ q in 𝓝[univ ×ˢ S] (s₀, t₀),
      relink e (strand w) (P q.1) (γ q.2) = G (q.1, γ q.2) := by
    have ht : Tendsto (fun q : ℝ × ℝ => γ q.2) (𝓝[univ ×ˢ S] (s₀, t₀)) (𝓝[L.image] γ t₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ2.continuousWithinAt,
        eventually_nhdsWithin_of_forall fun q hq => hmem hq.2⟩
    exact (ht.eventually hev).mono fun q hq => hq q.1
  exact (hG.comp_contMDiffWithinAt (s₀, t₀) hpair).congr_of_eventuallyEq hev'
    (hev'.self_of_nhdsWithin ⟨mem_univ _, ht₀⟩)

/-- Substituting graphs keeps a velocity from vanishing. -/
theorem mfderivWithin_relink_ne_zero {P : Fin m → ℝ → V} (hP : IsGraphs P) {γ : ℝ → M}
    {S : Set ℝ} {t₀ : ℝ} (hu : UniqueMDiffWithinAt 𝓘(ℝ) S t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ S t₀) (hmem : MapsTo γ S L.image) (ht₀ : t₀ ∈ S)
    (hne : mfderivWithin 𝓘(ℝ) J γ S t₀ (1 : ℝ) ≠ 0) :
    mfderivWithin 𝓘(ℝ) J (fun t => relink e (strand w) P (γ t)) S t₀ (1 : ℝ) ≠ 0 := by
  obtain ⟨G, hG, hinj, hev⟩ := h.exists_germ (P := fun _ => P)
    (fun p => (hP.contDiff p).comp contDiff_snd) (fun _ => hP.straight) 0 (hmem ht₀)
  have hg : MDifferentiableAt J J (fun x => G (0, x)) (γ t₀) :=
    (hG.comp (γ t₀) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hev' : (fun t => relink e (strand w) P (γ t)) =ᶠ[𝓝[S] t₀] fun t => G (0, γ t) :=
    ((tendsto_nhdsWithin_iff.2 ⟨hγ.continuousWithinAt,
      eventually_nhdsWithin_of_forall hmem⟩).eventually hev).mono fun t ht => ht 0
  rw [hev'.mfderivWithin_eq (hev'.self_of_nhdsWithin ht₀)]
  rw [show (fun t => G (0, γ t)) = (fun x => G (0, x)) ∘ γ from rfl,
    mfderiv_comp_mfderivWithin t₀ hg hγ hu]
  exact fun h0 => hne (hinj hP.height (h0.trans (map_zero _).symm))

/-- Two points of the link go to one point only on two strands where the graphs meet. -/
lemma eq_or_meet {P : Fin m → ℝ → V} (hP : IsGraphs P) {x y : M} (hx : x ∈ L.image)
    (hy : y ∈ L.image) (hxy : relink e (strand w) P x = relink e (strand w) P y) :
    x = y ∨ ∃ p q z, p ≠ q ∧ z ∈ Icc (0 : ℝ) 1 ∧ x = e (strand w p z) ∧ y = e (strand w q z) ∧
      P p z = P q z := by
  rcases h.inside_or_outside hx with ⟨p, u, hu, rfl⟩ | hx' <;>
    rcases h.inside_or_outside hy with ⟨q, z, hz, rfl⟩ | hy'
  · rw [h.relink_strand P p hu, h.relink_strand P q hz] at hxy
    have hPe := h.isOpenEmbedding.injective hxy
    obtain rfl : u = z := by rw [← hP.height p u, ← hP.height q z, hPe]
    by_cases hpq : p = q
    · exact Or.inl (by rw [hpq])
    · exact Or.inr ⟨p, q, u, hpq, hu, rfl, rfl, hPe⟩
  · rw [h.relink_strand P p hu, relink_of_notMem P hy'] at hxy
    exact absurd ⟨_, hP.mem p u hu, hxy⟩ hy'
  · rw [h.relink_strand P q hz, relink_of_notMem P hx'] at hxy
    exact absurd ⟨_, hP.mem q z hz, hxy.symm⟩ hx'
  · exact Or.inl (by rwa [relink_of_notMem P hx', relink_of_notMem P hy'] at hxy)

lemma isBoundaryPoint_relink_iff (P : Fin m → ℝ → V) {x : M} (hx : x ∈ L.image) :
    J.IsBoundaryPoint (relink e (strand w) P x) ↔ J.IsBoundaryPoint x := by
  rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx'
  · rw [h.relink_strand P p hz]
    simp only [J.isBoundaryPoint_iff_not_isInteriorPoint, h.isInteriorPoint]
  · rw [relink_of_notMem P hx']

lemma relink_of_isBoundaryPoint (P : Fin m → ℝ → V) {x : M} (hx : J.IsBoundaryPoint x) :
    relink e (strand w) P x = x :=
  relink_of_notMem P fun ⟨y, _, hy⟩ =>
    (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hy ▸ h.isInteriorPoint y)

/-- Substituting graphs gives a proper immersion. -/
theorem isProperImmersionFamily_relink {P : Fin m → ℝ → V} (hP : IsGraphs P) :
    IsProperImmersionFamily J (fun i t => relink e (strand w) P (L.circle i t))
      (fun i t => relink e (strand w) P (L.arc i t)) := by
  have hL := L.isProperLinkFamily
  have hsm : ∀ (γ : ℝ → M) (S : Set ℝ), ContMDiffOn 𝓘(ℝ) J ∞ γ S → MapsTo γ S L.image →
      ContMDiffOn 𝓘(ℝ) J ∞ (fun t => relink e (strand w) P (γ t)) S := fun γ S hγ hmem =>
    (h.contMDiffOn_relink (P := fun _ => P) (fun p => (hP.contDiff p).comp contDiff_snd)
      (fun _ => hP.straight) hγ hmem).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  refine ⟨fun i => contMDiffOn_univ.1 (hsm _ _ (hL.circle_smooth i).contMDiffOn
      fun t _ => circle_mem_image L i t),
    fun i t => congrArg (relink e (strand w) P) (hL.circle_periodic i t), fun i t => ?_,
    fun i t => ?_, fun i => hsm _ _ (hL.arc_smooth i) fun t ht => arc_mem_image L i ht,
    fun i t ht => h.mfderivWithin_relink_ne_zero hP
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
      (((hL.arc_smooth i) t ht).mdifferentiableWithinAt (by simp))
      (fun s hs => arc_mem_image L i hs) ht (hL.arc_velocity i t ht), fun i t ht => ?_,
    fun i t ht => ?_⟩
  · have := h.mfderivWithin_relink_ne_zero hP (uniqueMDiffWithinAt_univ _)
      (((hL.circle_smooth i) t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (fun s _ => circle_mem_image L i s) (mem_univ t)
      (by rw [mfderivWithin_univ]; exact hL.circle_velocity i t)
    rwa [mfderivWithin_univ] at this
  · rw [J.isInteriorPoint_iff_not_isBoundaryPoint,
      h.isBoundaryPoint_relink_iff P (circle_mem_image L i t),
      ← J.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hL.circle_interior i t
  · rw [h.isBoundaryPoint_relink_iff P (arc_mem_image L i ht)]
    exact hL.arc_boundary i t ht
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hout : L.arc i t ∈ (e '' box m)ᶜ := fun ⟨y, _, hy⟩ =>
      (J.isBoundaryPoint_iff_not_isInteriorPoint _).1
        ((hL.arc_boundary i t hI).2 (by rcases ht with rfl | rfl <;> simp))
        (hy ▸ h.isInteriorPoint y)
    have hev : (fun s => relink e (strand w) P (L.arc i s)) =ᶠ[𝓝[Icc 0 1] t] L.arc i :=
      (((hL.arc_smooth i).continuousOn t hI).eventually_mem
        (h.isClosed_image_box.isOpen_compl.mem_nhds hout)).mono fun s hs => relink_of_notMem P hs
    show ¬IsTangentToBoundary J (relink e (strand w) P (L.arc i t))
      (mfderivWithin 𝓘(ℝ) J (fun s => relink e (strand w) P (L.arc i s)) (Icc 0 1) t (1 : ℝ))
    rw [hev.mfderivWithin_eq (relink_of_notMem P hout), relink_of_notMem P hout]
    exact hL.arc_transverse i t ht

/-- Substituting strands that never meet gives a link. -/
theorem isProperLinkFamily_relink {P : Fin m → ℝ → V} (hP : IsStrands P) :
    IsProperLinkFamily J (fun i t => relink e (strand w) P (L.circle i t))
      (fun i t => relink e (strand w) P (L.arc i t)) := by
  have hinj : ∀ {x y : M}, x ∈ L.image → y ∈ L.image →
      relink e (strand w) P x = relink e (strand w) P y → x = y := fun hx hy hxy =>
    (h.eq_or_meet hP.toIsGraphs hx hy hxy).resolve_right fun ⟨p, q, z, hpq, hz, _, _, e'⟩ =>
      hpq (hP.injective p q z hz e')
  have hL := L.isProperLinkFamily
  exact
    { toIsProperImmersionFamily := h.isProperImmersionFamily_relink hP.toIsGraphs
      circle_injective := fun i j s t hst => hL.circle_injective i j s t
        (hinj (circle_mem_image L i s) (circle_mem_image L j t) hst)
      arc_injective := fun i j s hs t ht hst => hL.arc_injective i j s hs t ht
        (hinj (arc_mem_image L i hs) (arc_mem_image L j ht) hst)
      disjoint := fun i j s t ht hst => hL.disjoint i j s t ht
        (hinj (circle_mem_image L i s) (arc_mem_image L j ht) hst) }

/-- The link with other strands in the box. -/
def relinkLink {P : Fin m → ℝ → V} (hP : IsStrands P) : ProperLink J M c a :=
  ⟨_, _, h.isProperLinkFamily_relink hP⟩

/-- A family of strands moves the link by an isotopy that fixes the ends of the arcs. -/
theorem isIsotopic_relinkLink {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s))
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z) :
    (h.relinkLink (hs 0 (by simp))).IsIsotopic (h.relinkLink (hs 1 (by simp))) := by
  set σ := Real.smoothTransition
  have hmem : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hQ : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P (σ x.1) p x.2 := fun p =>
    (hP p).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hL := L.isProperLinkFamily
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞
      fun q : ℝ × ℝ => relink e (strand w) (P (σ q.1)) (L.circle i q.2) := fun i => by
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact h.contMDiffOn_relink (P := fun s => P (σ s)) hQ (fun s => hout _)
      (hL.circle_smooth i).contMDiffOn fun t _ => circle_mem_image L i t
  have hend : ∀ i u, ∀ t ∈ ({0, 1} : Set ℝ),
      relink e (strand w) (P (σ u)) (L.arc i t) = relink e (strand w) (P 0) (L.arc i t) := by
    intro i u t ht
    have hb : J.IsBoundaryPoint (L.arc i t) := by
      rcases ht with rfl | rfl
      · exact (hL.arc_boundary i 0 (by simp)).2 (Or.inl rfl)
      · exact (hL.arc_boundary i 1 (by simp)).2 (Or.inr rfl)
    rw [h.relink_of_isBoundaryPoint _ hb, h.relink_of_isBoundaryPoint _ hb]
  refine .rel _ _ ⟨fun i q => relink e (strand w) (P (σ q.1)) (L.circle i q.2),
    fun i q => relink e (strand w) (P (σ q.1)) (L.arc i q.2), hc,
    fun i => h.contMDiffOn_relink (P := fun s => P (σ s)) hQ (fun s => hout _)
      (hL.arc_smooth i) fun t ht => arc_mem_image L i ht,
    fun u => h.isProperLinkFamily_relink (hs _ (hmem u)),
    fun i u => ⟨hend i u 0 (by simp), hend i u 1 (by simp)⟩, fun i t => ?_, fun i t _ => ?_⟩
  all_goals simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
  all_goals exact ⟨rfl, rfl⟩

end SeesBraidIn

end Canon.BraidWord
