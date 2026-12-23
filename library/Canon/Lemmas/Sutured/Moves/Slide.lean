/-
A handleslide between arbitrary diagrams can be made between admissible ones.
-/
import Canon.Lemmas.Sutured.Moves.Transport

/-!
# Handleslides and admissibility

In a handleslide one family of circles stays and the other changes.  An isotopy of the upper
circles puts the diagrams before and after it in admissible position at once: when the upper
circles stay it is found with both systems of lower circles fixed; when they slide it is the
inverse of an isotopy of the lower circles found with both systems of upper circles fixed.

## Main results

* `Sutured.BalancedDiagram.exists_isIsotopy_isAdmissible`: every diagram is isotopic to an
  admissible one.
* `Sutured.BalancedDiagram.exists_admissible_handleslide`: the admissible handleslide.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (circleSet IsAdmissibleDiagram circleSet_comp)
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- When an isotopy of one system makes it admissible with a second one, the inverse isotopy of
the second makes this admissible with the first. -/
theorem admissible_inv (D : BalancedDiagram γ) {L : Set D.Surface} (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) {n : ℕ}
    {a c : Fin n → Circle → D.Surface}
    (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) (hc : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcr : Crosses c fun i => Φ.map 1 ∘ a i)
    (hadm : IsAdmissibleDiagram univ (fun i => Φ.map 1 ∘ a i) c
      (D.reachingPoints ((circleSet fun i => Φ.map 1 ∘ a i) ∪ circleSet c))) :
    Crosses a (fun i => Φ.inv.map 1 ∘ c i) ∧
      IsAdmissibleDiagram univ a (fun i => Φ.inv.map 1 ∘ c i)
        (D.reachingPoints (circleSet a ∪ circleSet fun i => Φ.inv.map 1 ∘ c i)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hback : (fun i => Φ.inv.map 1 ∘ Φ.map 1 ∘ a i) = a :=
    funext fun i => funext fun u => Φ.inv_map 1 (a i u)
  refine ⟨?_, ?_⟩
  · have h := FloerAnalysis.MOV.crosses_comp (Φ.inv.map 1)
      (fun i => (Φ.map 1).contMDiff.comp (ha i)) hc (FloerAnalysis.MOV.crosses_symm hcr)
    rwa [hback] at h
  · have h := hadm.image (Φ.inv.map 1).toHomeomorph.isEmbedding
    simp only [Diffeomorph.coe_toHomeomorph] at h
    rw [image_univ, Function.Surjective.range_eq (f := ⇑(Φ.inv.map 1)) (Φ.inv.map 1).surjective] at h
    rw [D.image_reachingPoints hL Φ.inv, image_union, ← circleSet_comp, ← circleSet_comp,
      hback] at h
    exact h

/-- **Every balanced diagram is isotopic to an admissible one.** -/
theorem exists_isIsotopy_isAdmissible (D : BalancedDiagram γ) :
    ∃ E : BalancedDiagram γ, IsIsotopy D E ∧ E.IsAdmissible := by
  obtain ⟨L, hL, Φ, hcr, -, hadm⟩ := D.exists_admissible_isotopy
  obtain ⟨E, hiso, -, -, -, -, hE⟩ := D.exists_isotoped_upper hL Φ hcr
  exact ⟨E, hiso, hE hadm⟩

/-- **A handleslide is refined by an admissible one**: it is a handleslide between admissible
diagrams preceded and followed by isotopies. -/
theorem exists_admissible_handleslide {D D' : BalancedDiagram γ} (h : IsHandleslide D D') :
    ∃ E E' : BalancedDiagram γ, E.IsAdmissible ∧ E'.IsAdmissible ∧ IsIsotopy D E ∧
      IsIsotopy D' E' ∧ IsHandleslide E E' := by
  obtain ⟨hn, hr, hcase⟩ := h
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : T2Space D'.Surface := D'.t2Space_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq D'.contMDiff D.contMDiff
    D'.isEmbedding D.isEmbedding D'.injective_mfderiv D.injective_mfderiv hr
  set a' := fun i => e ∘ D'.lower (Fin.cast hn.symm i) with ha'
  set c' := fun i => e ∘ D'.upper (Fin.cast hn.symm i) with hc'
  have hsa : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i) := fun i =>
    (D'.lower_isSmoothEmbedding _).diffeomorph_comp e
  have hsc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i) := fun i =>
    (D'.upper_isSmoothEmbedding _).diffeomorph_comp e
  have hD'a : ∀ i, range (D'.lowerInM i) = D.inclusion '' range (a' (Fin.cast hn i)) := fun i => by
    simp [ha', lowerInM, ← range_comp, Function.comp_def, he]
  have hD'c : ∀ i, range (D'.upperInM i) = D.inclusion '' range (c' (Fin.cast hn i)) := fun i => by
    simp [hc', upperInM, ← range_comp, Function.comp_def, he]
  have hreach : ∀ {x : Fin D'.size → Circle → D'.Surface},
      (∀ p ∉ circleSet x, p ∈ D'.reachingPoints (circleSet x)) → ∀ p,
      p ∉ circleSet (fun i => e ∘ x (Fin.cast hn.symm i)) →
      p ∈ D.reachingPoints (circleSet fun i => e ∘ x (Fin.cast hn.symm i)) := by
    intro x hx p hp
    have hcs : (circleSet fun i => e ∘ x (Fin.cast hn.symm i)) = e '' circleSet x := by
      rw [← circleSet_comp]
      exact circleSet_eq_of_equiv (finCongr hn.symm) fun i => rfl
    rw [hcs] at hp ⊢
    obtain ⟨z, rfl⟩ := e.surjective p
    rw [show (e : D'.Surface → D.Surface) = e.toHomeomorph from rfl,
      ← image_reachingPoints_of_inclusion e.toHomeomorph he]
    exact mem_image_of_mem _ (hx z fun hz => hp (mem_image_of_mem _ hz))
  have hda : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)) := fun i j hij => by
    simp only [ha', range_comp]
    exact disjoint_image_of_injective e.injective
      (D'.lower_pairwise_disjoint ((Fin.cast_injective hn.symm).ne hij))
  have hdc : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)) := fun i j hij => by
    simp only [hc', range_comp]
    exact disjoint_image_of_injective e.injective
      (D'.upper_pairwise_disjoint ((Fin.cast_injective hn.symm).ne hij))
  rcases hcase with ⟨hs, heq⟩ | ⟨hs, heq⟩
  · -- the lower circles slide
    set a : Bool → Fin D.size → Circle → D.Surface := fun k => if k then D.lower else a'
    obtain ⟨L, hL, Φ, hΦ⟩ := D.exists_admissible_isotopy_of_families (a := a)
      (fun k => by cases k <;> first | exact D.lower_isSmoothEmbedding | exact hsa)
      (fun k => by cases k <;> first | exact D.lower_pairwise_disjoint | exact hda)
      (fun k => by
        cases k
        exacts [hreach fun p hp => ⟨hp, D'.lower_reaches p hp⟩,
          fun p hp => ⟨hp, D.lower_reaches p hp⟩])
      D.upper_isSmoothEmbedding D.upper_pairwise_disjoint
      (fun p hp => ⟨hp, D.upper_reaches p hp⟩) isCompact_empty isPreconnected_empty
      (fun W _ hW _ => by simpa using hW) (fun _ => empty_disjoint _) (empty_disjoint _)
    set Ψ := Φ.restrict (P := Lᶜ) subset_union_right
    obtain ⟨E, hEa, hEi, hEn, hEr, hEl, hEu⟩ := exists_isotoped_of_range_eq (D' := D) rfl hL Ψ rfl
      D.lower_isSmoothEmbedding D.upper_isSmoothEmbedding (fun i => range_comp _ _)
      (fun i => range_comp _ _) (hΦ true).1 (hΦ true).2.1
    obtain ⟨E', hE'a, hE'i, hE'n, hE'r, hE'l, hE'u⟩ := exists_isotoped_of_range_eq hr hL Ψ hn
      hsa D.upper_isSmoothEmbedding hD'a
      (fun i => (by simpa using heq (Fin.cast hn i) :
        range (D'.upperInM i) = range (D.upperInM (Fin.cast hn i))).trans (range_comp _ _))
      (hΦ false).1 (hΦ false).2.1
    refine ⟨E, E', hEa, hE'a, hEi, hE'i, hE'n.trans hEn.symm, hE'r.trans hEr.symm, Or.inl ⟨?_,
      fun i => ?_⟩⟩
    · rw [hEr]
      refine isCircleHandleslide_congr (finCongr hEn) (fun i => ?_) (fun i => ?_) hs
      · exact (hEl i).trans (range_comp _ _).symm
      · rw [hE'l, hD'a]
        rfl
    · rw [hE'u, hEu]
      rfl
  · -- the upper circles slide
    set c : Bool → Fin D.size → Circle → D.Surface := fun k => if k then D.upper else c'
    obtain ⟨L, hL, Φ, hΦ⟩ := D.exists_admissible_isotopy_of_families (a := c)
      (fun k => by cases k <;> first | exact D.upper_isSmoothEmbedding | exact hsc)
      (fun k => by cases k <;> first | exact D.upper_pairwise_disjoint | exact hdc)
      (fun k => by
        cases k
        exacts [hreach fun p hp => ⟨hp, D'.upper_reaches p hp⟩,
          fun p hp => ⟨hp, D.upper_reaches p hp⟩])
      D.lower_isSmoothEmbedding D.lower_pairwise_disjoint
      (fun p hp => ⟨hp, D.lower_reaches p hp⟩) isCompact_empty isPreconnected_empty
      (fun W _ hW _ => by simpa using hW) (fun _ => empty_disjoint _) (empty_disjoint _)
    set Ψ := Φ.restrict (P := Lᶜ) subset_union_right
    obtain ⟨h1, h1'⟩ := D.admissible_inv hL Ψ (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (D.upper_isSmoothEmbedding i).contMDiff) (hΦ true).1 (hΦ true).2.2
    obtain ⟨h2, h2'⟩ := D.admissible_inv hL Ψ (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (hsc i).contMDiff) (hΦ false).1 (hΦ false).2.2
    obtain ⟨E, hEa, hEi, hEn, hEr, hEl, hEu⟩ := exists_isotoped_of_range_eq (D' := D) rfl hL Ψ.inv
      rfl D.lower_isSmoothEmbedding D.upper_isSmoothEmbedding (fun i => range_comp _ _)
      (fun i => range_comp _ _) h1 h1'
    obtain ⟨E', hE'a, hE'i, hE'n, hE'r, hE'l, hE'u⟩ := exists_isotoped_of_range_eq hr hL Ψ.inv hn
      D.lower_isSmoothEmbedding hsc
      (fun i => (by simpa using heq (Fin.cast hn i) :
        range (D'.lowerInM i) = range (D.lowerInM (Fin.cast hn i))).trans (range_comp _ _))
      hD'c h2 h2'
    refine ⟨E, E', hEa, hE'a, hEi, hE'i, hE'n.trans hEn.symm, hE'r.trans hEr.symm, Or.inr ⟨?_,
      fun i => ?_⟩⟩
    · rw [hEr]
      have hs' : Manifold3.IsCircleHandleslide (range D.inclusion) ∅
          (fun i => D.inclusion ∘ D.upper i) (fun i => D.inclusion ∘ c' i) :=
        isCircleHandleslide_congr (Equiv.refl _) (fun i => rfl)
          (fun i => by simp [hD'c, range_comp]) hs
      refine isCircleHandleslide_congr (finCongr hEn) (fun i => ?_) (fun i => ?_)
        (isCircleHandleslide_image D.isEmbedding (Ψ.inv.map 1).toHomeomorph hs')
      · rw [hEu]
        simp [range_comp]
      · rw [hE'u]
        simp [range_comp]
    · rw [hE'l, hEl]
      rfl

end Sutured.BalancedDiagram
