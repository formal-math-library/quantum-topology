/-
Families that move a diagram by a cut-off time, for the locality of skein categories in Cooke,
Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Moves
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Straighten
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily

/-!
# Moving by a cut-off time

Let `G t` be a family of maps near a diagram that is the identity at the time `a`. Near `a`, the
maps `x ↦ G (a + (t - a) f u (height of x)) x` form, in `u`, a family of embeddings of a
neighbourhood of the diagram, which moves the heights by little. Following a family of embeddings
by a horizontal motion gives a family of embeddings.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsEmbeddingFamily.comp_horizontal`
* `RibbonGraphB.SurfaceDiagram.eventually_isEmbeddingFamily_cutOff`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S : SurfaceDiagram U A B} {K F : ℝ → M × ℝ → M × ℝ} {V L : Set (M × ℝ)}

omit [T2Space M] in
/-- A map of an embedding family is differentiable on its domain. -/
theorem IsEmbeddingFamily.mdifferentiableAt (hK : S.IsEmbeddingFamily K V) (u : ℝ) {x : M × ℝ}
    (hx : x ∈ V) : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (K u) x :=
  (contMDiffAt_family (isOpen_univ.prod hK.isOpen) hK.contMDiffOn (p := u)
    (show (u, x) ∈ (univ : Set ℝ) ×ˢ V from ⟨mem_univ _, hx⟩)).self_of_nhds.mdifferentiableAt
      (by simp)

omit [T2Space M] in
/-- **A horizontal motion after a family of embeddings** gives a family of embeddings. -/
theorem IsEmbeddingFamily.comp_horizontal (hK : S.IsEmbeddingFamily K V)
    (hF : IsHorizontalMotion F L) {r s : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s)
    (hrI : ∀ σ ∈ Icc (0 : ℝ) 1, r σ ∈ Icc (0 : ℝ) 1) :
    S.IsEmbeddingFamily (fun σ x => F (s σ) (K (r σ) x)) V := by
  have hd : ∀ σ x, x ∈ V → ∀ v, spaceMapDeriv (fun y => F (s σ) (K (r σ) y)) x v =
      spaceMapCLM (F (s σ)) (K (r σ) x) (spaceMapDeriv (K (r σ)) x v) := fun σ x hx v =>
    spaceMapDeriv_comp ((hF.contMDiff_apply (s σ)).mdifferentiableAt (by simp))
      (hK.mdifferentiableAt (r σ) hx) v
  refine ⟨hK.isOpen, hK.support_subset, ?_, fun σ hσ => ?_, fun σ hσ x hx => ?_,
    fun σ hσ c q hq => ?_⟩
  · exact hF.contMDiff.comp_contMDiffOn
      ((hs.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk
        (hK.contMDiffOn.comp ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
          fun z hz => ⟨mem_univ _, hz.2⟩))
  · exact fun x hx y hy e => hK.injOn _ (hrI σ hσ) hx hy (hF.injective _ e)
  · rw [hd σ x hx, hd σ x hx, hd σ x hx, det3_map]
    exact mul_pos (hF.det3_pos _ _) (hK.det3_pos _ (hrI σ hσ) x hx)
  · rw [hd σ _ (hK.support_subset (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))), spaceMapCLM_apply,
      hF.spaceMapDeriv_height]
    exact hK.upward _ (hrI σ hσ) c q hq

/-- **Moving by a cut-off time.** For times near `a` the cut-off maps form a family of embeddings
near the diagram that moves the heights by less than `η`. -/
theorem eventually_isEmbeddingFamily_cutOff {G : ℝ → M × ℝ → M × ℝ} {a : ℝ}
    (hV : IsOpen V) (hSV : S.support ⊆ V)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) (univ ×ˢ V))
    (hGa : ∀ x ∈ V, G a x = x) {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ fun z : ℝ × ℝ => f z.1 z.2)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 a, ∃ V', S.IsEmbeddingFamily (fun u x => G (a + (t - a) * f u x.2) x) V' ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, |(G (a + (t - a) * f u x.2) x).2 - x.2| < η := by
  set Ĝ : ℝ × ℝ → M × ℝ → M × ℝ := fun p x => G (a + p.1 * f p.2 x.2) x with hĜ
  have hO : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ V) := isOpen_univ.prod hV
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : (ℝ × ℝ) × M × ℝ => Ĝ z.1 z.2) (univ ×ˢ V) := by
    refine hG.comp ((contMDiff_const.add ((contDiff_fst.contMDiff.comp contMDiff_fst).mul
      (hf.contMDiff.comp (((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_snd.comp contMDiff_snd)))))).prodMk contMDiff_snd).contMDiffOn
          fun z hz => ⟨mem_univ _, hz.2⟩
  have hid : ∀ u, ∀ x ∈ V, Ĝ (0, u) x = x := fun u x hx => by simp [hĜ, hGa x hx]
  have hidd : ∀ u, ∀ x ∈ V, ∀ v, spaceMapDeriv (Ĝ (0, u)) x v = v := fun u x hx v =>
    spaceMapDeriv_of_eventually_eq_id (eventually_of_mem (hV.mem_nhds hx) fun y hy => hid u y hy) v
  have hP₀ : IsCompact (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨Q, V', hQ, hV', hP₀Q, hSV', hQV, hgood⟩ := exists_injOn_isLocalDiffeomorphAt hO hsm hP₀
    S.isCompact_support (fun z hz => ⟨mem_univ _, hSV hz.2⟩)
    (by
      rintro ⟨t, u⟩ ⟨ht, -⟩ x hx y hy e
      obtain rfl : t = 0 := ht
      rwa [hid u x (hSV hx), hid u y (hSV hy)] at e)
    (by
      rintro ⟨t, u⟩ ⟨ht, -⟩ x hx
      obtain rfl : t = 0 := ht
      simp [hidd u x (hSV hx), det3])
  have hV'V : V' ⊆ V := fun x hx =>
    (hQV (show ((0, 0), x) ∈ Q ×ˢ V' from ⟨hP₀Q ⟨rfl, le_rfl, zero_le_one⟩, hx⟩)).2
  have hc : Continuous fun t : ℝ => t - a := continuous_id.sub continuous_const
  have hQev : ∀ᶠ t in 𝓝 a, ∀ u ∈ Icc (0 : ℝ) 1, (t - a, u) ∈ Q :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t u => (t - a, u) ∈ Q) fun u hu =>
      (((hc.comp continuous_fst).prodMk continuous_snd).tendsto (a, u)).eventually
        (hQ.mem_nhds (hP₀Q ⟨sub_self a, hu⟩))
  have hup : ∀ᶠ t in 𝓝 a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (Ĝ (t - a, u)) (S.plaque c q)
        (spaceDeriv (S.plaque c) q (0, 1))).2.2 := by
    have h : ∀ c, ∀ᶠ t in 𝓝 a, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ unitSquare,
        0 < (spaceMapDeriv (Ĝ (t - a, z.1)) (S.plaque c z.2)
          (spaceDeriv (S.plaque c) z.2 (0, 1))).2.2 := fun c => by
      refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc :
        IsCompact unitSquare)).eventually_forall_of_forall_eventually
          (P := fun t (z : ℝ × ℝ × ℝ) => 0 < (spaceMapDeriv (Ĝ (t - a, z.1)) (S.plaque c z.2)
            (spaceDeriv (S.plaque c) z.2 (0, 1))).2.2) fun z hz => ?_
      have hm : S.plaque c z.2 ∈ S.support := Or.inr (mem_iUnion.2 ⟨c, z.2, hz.2, rfl⟩)
      have e := eventually_height_spaceDeriv_pos hO hsm (S.contMDiff_plaque c)
        (z₀ := ((0, z.1), z.2)) ⟨mem_univ _, hSV hm⟩ (by
          rw [hidd z.1 _ (hSV hm)]
          exact S.plaque_upward c z.2 hz.2)
      have hc' : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ((p.1 - a, p.2.1), p.2.2) :=
        ((hc.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)
      rw [show (((0 : ℝ), z.1), z.2) = (((a - a, z.1), z.2) : (ℝ × ℝ) × ℝ × ℝ) by rw [sub_self]] at e
      exact (hc'.tendsto (a, z)).eventually e
    filter_upwards [eventually_all.2 h] with t ht u hu c q hq using ht c (u, q) ⟨hu, hq⟩
  have hsmall : ∀ᶠ t in 𝓝 a, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ S.support,
      |(Ĝ (t - a, z.1) z.2).2 - z.2.2| < η := by
    refine (isCompact_Icc.prod S.isCompact_support).eventually_forall_of_forall_eventually
      (P := fun t (z : ℝ × M × ℝ) => |(Ĝ (t - a, z.1) z.2).2 - z.2.2| < η) fun z hz => ?_
    have hat : ContinuousAt (fun p : (ℝ × ℝ) × M × ℝ => |(Ĝ p.1 p.2).2 - p.2.2|)
        ((0, z.1), z.2) :=
      (((hsm.continuousOn.continuousAt (hO.mem_nhds ⟨mem_univ _, hSV hz.2⟩)).snd).sub
        continuousAt_snd.snd).abs
    have hc' : Continuous fun p : ℝ × ℝ × M × ℝ => ((p.1 - a, p.2.1), p.2.2) :=
      ((hc.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
    have e := hat.eventually (gt_mem_nhds (show |(Ĝ (0, z.1) z.2).2 - z.2.2| < η by
      rw [hid z.1 z.2 (hSV hz.2), sub_self, abs_zero]; exact hη))
    rw [show (((0 : ℝ), z.1), z.2) = (((a - a, z.1), z.2) : (ℝ × ℝ) × M × ℝ) by rw [sub_self]] at e
    exact (hc'.tendsto (a, z)).eventually e
  filter_upwards [hQev, hup, hsmall] with t htQ htup htη
  refine ⟨V', ⟨hV', hSV', ?_, fun u hu => (hgood _ (htQ u hu)).1,
    fun u hu x hx => ((hgood _ (htQ u hu)).2 x hx).1, fun u hu c q hq => htup u hu c q hq⟩,
    fun u hu x hx => htη (u, x) ⟨hu, hx⟩⟩
  exact hsm.comp (((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
    fun z hz => ⟨mem_univ _, hV'V hz.2⟩

end RibbonGraphB.SurfaceDiagram

end
