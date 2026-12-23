/-
Isotopic ideal triangulations of an oriented surface have the same faces and the same edge form.
-/
import Canon.Lemmas.QuantumTrace.Bridge.IsotopicFaces
import Canon.Lemmas.QuantumTrace.Components.Glue
import Canon.Lemmas.QuantumTrace.Components.RestrictChain
import Canon.Lemmas.Surface.EdgeForm
import Canon.Published3.Surface.TriangulationChain

/-!
# Isotopic ideal triangulations of an oriented surface

`Surface.IdealTriangulation.IsIsotopic` compares the edges of two ideal triangulations.  On an
oriented surface this is enough: when both triangulations are compatible with the orientation, the
isotopy can be chosen to carry the faces to the faces, with the cyclic order of their sides, and the
two have the same edge form.

## Main results

* `Surface.IdealTriangulation.IsSmooth.isIsotopic_iff`: the faces correspond.
* `Surface.IdealTriangulation.IsSmooth.edgeForm_eq_of_isIsotopic`: the edge forms agree.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' E E' : Type*}
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'} {σ : E ≃ E'}

/-- On a component of the surface the isotopy can be chosen to carry faces to faces. -/
private theorem exists_isotopicB_connectedComponent (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (hiso : lam.IsIsotopic lam' σ) (x : S) :
    ∃ k : S ≃ₜ S, (Homeomorph.refl S).IsotopicB k ∧ (∀ y ∉ connectedComponent x, k y = y) ∧
      (∀ e, lam.edgeSet e ⊆ connectedComponent x → k '' lam.edgeSet e = lam'.edgeSet (σ e)) ∧
      ∀ f, lam.faceSet f ⊆ connectedComponent x → ∃ f', k '' lam.faceSet f = lam'.faceSet f' ∧
        ∃ r, ∀ j, lam'.side f' (j + r) = σ (lam.side f j) := by
  have hU : IsClopen (connectedComponent x) := lam.isClopen_connectedComponent x
  let U : Opens S := ⟨connectedComponent x, hU.isOpen⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨g, hg, hedge⟩ := hiso
  obtain ⟨g₀, hg₀, hgg⟩ := hg.exists_restrict_clopen hU
  let T : IdealTriangulation U _ _ := lam.restrictClopen hU
  let T' : IdealTriangulation U _ _ := lam'.restrictClopen hU
  have hr : IsRestriction lam (U : Set S) T Subtype.val Subtype.val :=
    lam.isRestriction_restrictClopen hU
  have hr' : IsRestriction lam' (U : Set S) T' Subtype.val Subtype.val :=
    lam'.isRestriction_restrictClopen hU
  have hgU : ∀ y, g y ∈ connectedComponent x ↔ y ∈ connectedComponent x := fun y =>
    ⟨fun hy => by
      have h1 : g (g₀.symm ⟨g y, hy⟩) = g y := by rw [← hgg, g₀.apply_symm_apply]
      exact g.injective h1 ▸ (g₀.symm ⟨g y, hy⟩).2,
    fun hy => hgg ⟨y, hy⟩ ▸ (g₀ ⟨y, hy⟩).2⟩
  have hσ : ∀ e, lam.edgeSet e ⊆ connectedComponent x ↔
      lam'.edgeSet (σ e) ⊆ connectedComponent x := fun e => by
    rw [← hedge e, image_subset_iff]
    exact forall₂_congr fun y _ => (hgU y).symm
  have hiso₀ : T.IsIsotopic T' (σ.subtypeEquiv hσ) := by
    refine ⟨g₀, hg₀, fun e => Subtype.val_injective.image_injective ?_⟩
    have h1 := hr'.image_edgeSet (σ.subtypeEquiv hσ e)
    have h2 := hr.image_edgeSet e
    refine Eq.trans ?_ (((congrArg (g '' ·) h2).trans (hedge e.1)).trans h1.symm)
    rw [image_image, image_image]
    exact image_congr fun y _ => hgg y
  obtain ⟨τ, k₀, hk₀, he₀, hf₀, hs₀⟩ := IsSmooth.exists_image_faceSet_of_isIsotopic
    (h.of_isRestriction hr) (h'.of_isRestriction hr') hiso₀
  obtain ⟨k, hk, hkU, hkc⟩ := hk₀.exists_extend_clopen hU
  have himg (A : Set U) : k '' (Subtype.val '' A) = Subtype.val '' (k₀ '' A) := by
    rw [image_image, image_image]
    exact image_congr fun y _ => hkU y
  refine ⟨k, hk, hkc, fun e he => ?_, fun f hf => ⟨(τ ⟨f, hf⟩).1, ?_, ?_⟩⟩
  · have h1 := hr.image_edgeSet ⟨e, he⟩
    have h2 := hr'.image_edgeSet (σ.subtypeEquiv hσ ⟨e, he⟩)
    exact ((congrArg (k '' ·) h1).symm.trans (himg _)).trans
      ((congrArg (Subtype.val '' ·) (he₀ ⟨e, he⟩)).trans h2)
  · have h1 := hr.image_faceSet ⟨f, hf⟩
    have h2 := hr'.image_faceSet (τ ⟨f, hf⟩)
    exact ((congrArg (k '' ·) h1).symm.trans (himg _)).trans
      ((congrArg (Subtype.val '' ·) (hf₀ ⟨f, hf⟩)).trans h2)
  · obtain ⟨r, hr₀⟩ := hs₀ ⟨f, hf⟩
    refine ⟨r, fun j => ?_⟩
    have h1 := hr'.side_eq (τ ⟨f, hf⟩) (j + r)
    have h2 := hr.side_eq ⟨f, hf⟩ j
    exact h1.trans ((congrArg Subtype.val (hr₀ j)).trans (congrArg σ h2.symm))

/-- Isotopic ideal triangulations that are compatible with an orientation are isotopic with their
faces. -/
private theorem exists_isFaceIsotopic (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (hiso : lam.IsIsotopic lam' σ) :
    ∃ τ, Published3.IdealTriangulation.IsFaceIsotopic lam lam' σ τ := by
  classical
  have := lam.finite_faces
  have := lam'.finite_faces
  choose K hK hKc hKe hKf using fun c : ConnectedComponents S =>
    exists_isotopicB_connectedComponent h h' hiso (Quotient.out c)
  have hmem (y : S) (c : ConnectedComponents S) :
      y ∈ connectedComponent (Quotient.out c) ↔ (y : ConnectedComponents S) = c := by
    rw [← ConnectedComponents.coe_eq_coe']
    exact Eq.congr_right (Quotient.out_eq c)
  have hsub {A : Set S} (hA : IsPreconnected A) {y : S} (hy : y ∈ A) :
      A ⊆ connectedComponent (Quotient.out (y : ConnectedComponents S)) :=
    (hA.subset_connectedComponent hy).trans (connectedComponent_eq ((hmem y _).2 rfl)).ge
  have hfin : Finite (ConnectedComponents S) := by
    choose z hz using lam.faceSet_nonempty
    refine Finite.of_surjective (fun f => (z f : ConnectedComponents S)) fun c => ?_
    obtain ⟨f, x, hx⟩ := lam.exists_faceMap_eq (Quotient.out c)
    refine ⟨f, (hmem _ c).1 ?_⟩
    exact (lam.isPreconnected_faceSet f).subset_connectedComponent ⟨x, hx⟩ (hz f)
  have hKm (y : S) (c : ConnectedComponents S) :
      (K c y : ConnectedComponents S) = y := by
    by_cases hy : y ∈ connectedComponent (Quotient.out c)
    · rw [(hmem y c).1 hy]
      refine (hmem _ c).1 (by_contra fun hn => hn ?_)
      rwa [(K c).injective (hKc c _ hn)]
    · rw [hKc c y hy]
  have key (t : Finset (ConnectedComponents S)) : ∃ k : S ≃ₜ S, (Homeomorph.refl S).IsotopicB k ∧
      ∀ y : S, k y = if (y : ConnectedComponents S) ∈ t then K y y else y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl S, .refl _, fun y => by simp⟩
    | insert c t hc ih =>
      obtain ⟨k, hk, hky⟩ := ih
      refine ⟨k.trans (K c), hk.trans_homeomorph (hK c), fun y => ?_⟩
      rw [Homeomorph.trans_apply, hky]
      by_cases hy : (y : ConnectedComponents S) = c
      · subst hy
        rw [if_neg hc, if_pos (Finset.mem_insert_self _ _)]
      · have hn (z : S) (hz : (z : ConnectedComponents S) = y) : K c z = z :=
          hKc c z fun hm => hy (hz.symm.trans ((hmem z c).1 hm))
        by_cases hyt : (y : ConnectedComponents S) ∈ t
        · rw [if_pos hyt, if_pos (Finset.mem_insert_of_mem hyt), hn _ (hKm y y)]
        · rw [if_neg hyt, if_neg (by simp [hy, hyt]), hn y rfl]
  have := Fintype.ofFinite (ConnectedComponents S)
  obtain ⟨k, hk, hky⟩ := key Finset.univ
  have himg {A : Set S} (hA : IsPreconnected A) {y : S} (hy : y ∈ A) :
      k '' A = K (y : ConnectedComponents S) '' A := by
    refine image_congr fun z hz => ?_
    rw [hky, if_pos (Finset.mem_univ _), (hmem z _).1 (hsub hA hy hz)]
  have hface (f : F) : ∃ f', k '' lam.faceSet f = lam'.faceSet f' ∧
      ∃ r, ∀ j, lam'.side f' (j + r) = σ (lam.side f j) := by
    obtain ⟨y, hy⟩ := lam.faceSet_nonempty f
    obtain ⟨f', h1, h2⟩ := hKf y f (hsub (lam.isPreconnected_faceSet f) hy)
    exact ⟨f', (himg (lam.isPreconnected_faceSet f) hy).trans h1, h2⟩
  choose τ hτ hr using hface
  have hinj : Function.Injective τ := fun f f' hff => by
    let b : idealTriangle := ⟨fun _ => 1 / 3, mem_idealTriangle_iff.2
      ⟨fun _ => by norm_num, by norm_num, fun _ => by norm_num⟩⟩
    have hs : lam.faceSet f = lam.faceSet f' :=
      k.injective.image_injective ((hτ f).trans (hff ▸ (hτ f').symm))
    obtain ⟨x, hx⟩ := hs.subset ⟨b, rfl⟩
    exact (lam.eq_of_faceMap_eq_of_pos (x := b) (fun _ => by norm_num [b]) hx.symm).1
  refine ⟨.ofBijective τ ((Nat.bijective_iff_injective_and_card τ).2
    ⟨hinj, lam.card_faces_eq_card_faces lam'⟩), k, hk, fun e => ?_, hτ, hr⟩
  obtain ⟨y, hy⟩ := lam.edgeSet_nonempty e
  have hc := (lam.isConnected_edgeSet e).isPreconnected
  exact (himg hc hy).trans (hKe y e (hsub hc hy))

/-- **Isotopic ideal triangulations of an oriented surface are the same triangulation.**  Let two
ideal triangulations be compatible with an orientation of the surface.  If they are isotopic, then
also with their faces and with the cyclic order of the sides of each face. -/
theorem IsSmooth.isIsotopic_iff (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) :
    lam.IsIsotopic lam' σ ↔ ∃ τ, Published3.IdealTriangulation.IsFaceIsotopic lam lam' σ τ :=
  ⟨exists_isFaceIsotopic h h', fun ⟨_, k, hk, he, _⟩ => ⟨k, hk, he⟩⟩

/-- **Isotopic ideal triangulations of an oriented surface have the same edge form**, the exponent
form of the quantum torus of Chekhov and Fock. -/
theorem IsSmooth.edgeForm_eq_of_isIsotopic [Fintype F] [Fintype F'] (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (hiso : lam.IsIsotopic lam' σ) (a b : E' → ℤ) :
    edgeForm lam'.side a b = edgeForm lam.side (a ∘ σ) (b ∘ σ) := by
  obtain ⟨τ, -, -, -, -, hr⟩ := (h.isIsotopic_iff h').1 hiso
  choose r hr using hr
  rw [← edgeForm_equiv lam'.side τ, ← edgeForm_rotate _ r, ← edgeForm_comp]
  simp only [hr]

end IdealTriangulation

end Surface
