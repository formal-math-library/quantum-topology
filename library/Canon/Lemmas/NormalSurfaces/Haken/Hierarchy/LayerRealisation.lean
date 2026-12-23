/-
A space with a layer is the space of a list with numbers of discs.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.LayerHomeomorph

/-!
# Realising a layer by a list

The layered list, with the numbers of discs of the signs of the copies, realises a space with a
layer: the middle bands of the layer are the flat bands of the numbers.

## Main results

* `NormalSurfaces.Haken.exists_layer_realisation`.
-/

open Set Function Manifold3 NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

variable {n : ℕ}

/-- **A space with a layer is the space of a list, with the middle bands of the layer as the bands
of numbers of discs.** -/
theorem exists_layer_realisation {M : Type*} [TopologicalSpace M] [T2Space M]
    {inS : Fin n → Bool} {Tp Tm Tr : Finset (Finset (Fin n))} {P : (Fin n → ℝ) → M}
    {α γ : M → M} {β : M × ℝ → M} (h : IsLayering inS Tp Tm Tr P α γ β) :
    ∃ (d : ℕ × List (List ℕ))
      (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (e : M ≃ₜ tetrahedraSpace d),
      IsTetrahedronList d ∧
      (∀ t b, cornerLabel (tetraList d) (t : Fin (tetraList d).length) (b : Fin 4) = V t b) ∧
      IsLabelledNumbers V y ∧
      (Subtype.val ∘ e) '' (β '' ((P '' supportedWeights Tr) ×ˢ {1 / 2})) =
        ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand y t {0} ∧
      (Subtype.val ∘ e) '' (β '' ((P '' supportedWeights Tr) ×ˢ Ioo (3 / 8) (5 / 8)))ᶜ =
        cutComplement V y := by
  classical
  have hd : IsTetrahedronList (layerList inS Tp Tm Tr) :=
    isTetrahedronList_layerList inS h.card_plus h.card_minus h.marked
  obtain ⟨V, hlab, hinj, hrange, hmem, hspace⟩ := exists_memberLabels hd
  have hlabelled : IsLabelledNumbers V (signCoords (h.sign V)) := by
    refine isLabelledNumbers_signCoords _ hinj hrange fun t u b c b' c' hb hc => ?_
    rw [h.sign_eq_iff hmem, h.sign_eq_iff hmem, hb, hc]
  have hcompact : CompactSpace (tetrahedraSpace (layerList inS Tp Tm Tr)) := by
    refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ _).of_isClosed_subset ?_
      fun x hx => (mem_space_iff_support.1 hx).1)
    refine (Set.Finite.isClosed_biUnion (s := {l | l ∈ (layerList inS Tp Tm Tr).2})
      (layerList inS Tp Tm Tr).2.finite_toSet fun l _ => ?_)
    simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
    exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const)
  set Φ := layerMap inS Tp Tr P α γ β
  let F : tetrahedraSpace (layerList inS Tp Tm Tr) → M := fun x => Φ x.1
  have hbij : Bijective F :=
    ⟨fun x y e => Subtype.ext (h.injOn_layerMap x.2 y.2 e), fun z =>
      (h.surjOn_layerMap (mem_univ z)).elim fun x hx => ⟨⟨x, hx.1⟩, hx.2⟩⟩
  let e : M ≃ₜ tetrahedraSpace (layerList inS Tp Tm Tr) :=
    (@Continuous.homeoOfEquivCompactToT2 _ _ _ _ hcompact _ (Equiv.ofBijective F hbij)
      h.continuousOn_layerMap.domRestrict).symm
  have he : ∀ x (hx : x ∈ tetrahedraSpace (layerList inS Tp Tm Tr)),
      (e (Φ x) : Fin ((layerList inS Tp Tm Tr).1 + 1) → ℝ) = x := fun x hx =>
    congrArg Subtype.val ((Equiv.ofBijective F hbij).symm_apply_apply ⟨x, hx⟩)
  have hband : ∀ {R : Set ℝ}, (∀ r ∈ R, -r ∈ R) → (∀ r ∈ R, |r| < 1 / 2) → ∀ (S : Set ℝ),
      (∀ τ, τ ∈ S ↔ 2 * τ - 1 ∈ R) →
      (Subtype.val ∘ e) '' (β '' ((P '' supportedWeights Tr) ×ˢ S)) =
        ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
          flatBand (signCoords (h.sign V)) t R := by
    intro R hneg hsmall S hS
    ext x
    refine Iff.trans ?_ (h.iUnion_flatBand_sign hinj hmem hspace hneg hsmall).symm
    constructor
    · rintro ⟨_, ⟨⟨_, τ⟩, ⟨⟨w, hw, rfl⟩, hτ⟩, rfl⟩, rfl⟩
      have hb := abs_lt.1 (hsmall _ ((hS τ).1 hτ))
      obtain ⟨-, u, hu, hsupp⟩ := id hw
      obtain ⟨z, hz, hzw, hzτ⟩ := exists_layerPoint_of_triangle inS (Tp := Tp) (Tm := Tm)
        (fun u hu => (h.marked u hu).2) hu hw.1 hsupp (τ := τ) ⟨by linarith, by linarith⟩
      have hΦ : Φ z = β (P w, τ) := by
        simp only [Φ, layerMap, hzw, hzτ, if_pos (mem_image_of_mem P hw)]
      rw [Function.comp_apply, ← hΦ, he z hz]
      exact ⟨hz, hzw ▸ mem_image_of_mem P hw, hzτ ▸ (hS τ).1 hτ⟩
    · rintro ⟨hx, hp, hR⟩
      refine ⟨Φ x, ⟨(P (mergeWeights inS x), layerHeight inS x), ⟨hp, (hS _).2 hR⟩, ?_⟩, he x hx⟩
      exact (if_pos hp).symm
  refine ⟨_, V, signCoords (h.sign V), e, hd, hlab, hlabelled,
    hband (R := {0}) (by simp) (fun r hr => by simp_all) _ (fun τ => ?_), ?_⟩
  · simp only [mem_singleton_iff]
    constructor <;> intro <;> linarith
  have hR := hband (R := {r : ℝ | |r| < 1 / 4}) (fun r hr => show |(-r)| < 1 / 4 by rwa [abs_neg])
    (fun r hr => lt_trans (show |r| < 1 / 4 from hr) (by norm_num)) (Ioo (3 / 8) (5 / 8))
    fun τ => by
      rw [mem_ofPred_eq, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, y, hy⟩ := (hspace _).1 (e z).2
    refine mem_iUnion.2 ⟨t, y, fun hband => hz ?_, hy⟩
    obtain ⟨z', hz', he'⟩ := hR.superset (mem_iUnion.2 ⟨t, y, hband, hy⟩)
    exact e.injective (Subtype.ext he') ▸ hz'
  · intro hx
    obtain ⟨t, y, hy, rfl⟩ := mem_iUnion.1 hx
    have hmem' := (hspace _).2 ⟨t, y, rfl⟩
    refine ⟨e.symm ⟨_, hmem'⟩, fun hb => ?_, by simp⟩
    obtain ⟨u, y', hy', hye⟩ := mem_iUnion.1 (hR.subset ⟨_, hb, rfl⟩)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at hye
    exact hy ((hlabelled.mem_flatBand_iff (R := {r : ℝ | |r| < 1 / 4})
      (fun r hr => show |(-r)| < 1 / 4 by rwa [abs_neg])
      (fun r hr => lt_trans (show |r| < 1 / 4 from hr) (by norm_num)) hye.symm).1 hy')

end NormalSurfaces.Haken
