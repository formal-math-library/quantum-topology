/-
Bands in the graph of a height function project to bands of the surface.
-/
import Canon.Lemmas.Skein.TangleStack

/-!
# Bands in a graph

A system of bands of the thickened surface `F × ℝ` that lies in the graph of a smooth function on
`F` projects to a system of bands of `F`.

## Main results

* `MixedLemmas.Skein.isBandSystem_fst_of_graph`: bands in a graph project to bands.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {η : F → ℝ}

/-- A map into the graph of a smooth function which has an injective differential within a set
keeps it under the projection. -/
theorem injective_mfderivWithin_fst_of_graph {g : ℝ × ℝ → F × ℝ} {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ T) (hT : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) T p)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g T p)
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η (g p).1) (hgr : ∀ q ∈ T, (g q).2 = η (g q).1)
    (hd : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g T p)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q => (g q).1) T p) := by
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (g q).1) T p :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt p hg
  have h2 := (h1.hasMFDerivWithinAt.prodMk
    (hη.hasMFDerivAt.comp_hasMFDerivWithinAt p h1.hasMFDerivWithinAt)).congr_mono
      (fun q hq => (Prod.ext rfl (hgr q hq) : g q = ((g q).1, η (g q).1)))
      (Prod.ext rfl (hgr p hp)) Subset.rfl
  rw [h2.mfderivWithin hT] at hd
  intro v w hvw
  exact hd (Prod.ext hvw (congrArg (mfderiv I 𝓘(ℝ, ℝ) η (g p).1) hvw))

/-- **Bands in a graph project to bands.**  A system of bands of the thickened surface `F × ℝ` that
lies in the graph of a smooth function on `F` projects to a system of bands of `F`. -/
theorem isBandSystem_fst_of_graph {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hgr : ∀ x ∈ bandSystemSet c a, x.2 = η x.1) :
    IsBandSystem I (fun i p => (c i p).1) fun j p => (a j p).1 := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩ := h
  have hηd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) η x := hη.mdifferentiable (by simp)
  have hc : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ bandSystemSet c a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ha : ∀ j, ∀ p ∈ bandRect, a j p ∈ bandSystemSet c a := fun j p hp =>
    Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  have hext : ∀ x ∈ bandSystemSet c a, ∀ y ∈ bandSystemSet c a, x.1 = y.1 → x = y :=
    fun x hx y hy e => Prod.ext e (by rw [hgr x hx, hgr y hy, e])
  refine ⟨⟨fun i => contMDiff_fst.comp (h1 i), fun i s t => congrArg Prod.fst (h2 i s t),
    fun i s t ht => ?_, fun i j s t s' t' ht ht' e =>
      h4 i j s t s' t' ht ht' (hext _ (hc i s t ht) _ (hc j s' t' ht') e), fun i s t ht => ?_⟩,
    fun j => contMDiff_fst.comp_contMDiffOn (h6 j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => h8 j j' p hp p' hp' (hext _ (ha j p hp) _ (ha j' p' hp') e),
    fun j p hp => ?_, ?_⟩
  · have hT : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
      ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn) (s, t)
        ⟨mem_univ _, abs_le.1 ht⟩
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, t) :=
      (h1 i).mdifferentiable (by simp) _
    have h := injective_mfderivWithin_fst_of_graph (T := univ ×ˢ Icc (-1 : ℝ) 1)
      ⟨mem_univ _, abs_le.1 ht⟩ hT hd.mdifferentiableWithinAt (hηd _)
      (fun q hq => hgr _ (hc i q.1 q.2 (abs_le.2 hq.2)))
      (by rw [mfderivWithin_eq_mfderiv hT hd]; exact h3 i s t ht)
    have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (c i q).1) (s, t) :=
      mdifferentiableAt_fst.comp _ hd
    rwa [mfderivWithin_eq_mfderiv hT hd'] at h
  · exact Height.mem_interior_prod_real_iff.1 (h5 i s t ht)
  · exact injective_mfderivWithin_fst_of_graph hp (TangleStack.uniqueMDiffOn_bandRect p hp)
      ((h6 j).mdifferentiableOn (by simp) p hp) (hηd _) (fun q hq => hgr _ (ha j q hq)) (h7 j p hp)
  · rw [← TangleStack.mem_boundary_prod_real_iff]
    exact h9 j p hp
  · rw [disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hx
    refine disjoint_left.1 h10 ⟨i, s, t, ht, rfl⟩ (mem_iUnion.2 ⟨j, p, hp, ?_⟩)
    exact hext _ (ha j p hp) _ (hc i s t ht) e

end MixedLemmas.Skein
