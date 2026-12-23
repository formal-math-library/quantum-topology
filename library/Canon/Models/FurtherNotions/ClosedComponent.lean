/-
Decomposing surfaces with a closed component.
-/
import Canon.Models.FurtherNotions.InnerSphere
import Canon.Sutured.DecomposingSurface

/-!
# Decomposing surfaces with a closed component

A closed surface inside a sutured manifold can be added to a decomposing surface that it misses.
The product neighbourhood of the old surface is made narrower for this, so that it suffices that its
part of width a quarter misses the neighbourhood of the new one.

## Main definitions

* `FurtherNotions.ClosedComponent.sumTube`: the product neighbourhood of the union.
* `FurtherNotions.ClosedComponent.addClosed`: the union, for a sutured manifold without tori.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Sutured Sutured.Test

noncomputable section

namespace FurtherNotions.ClosedComponent

section

variable {M X Y : Type*}

/-- The product neighbourhood `f` of one surface, made narrower, and that of another one. -/
def sumTube (f : X × ℝ → M) (g : Y × ℝ → M) (p : (X ⊕ Y) × ℝ) : M :=
  Sum.elim (fun q => f (q.1, meridianWidth q.2)) g (Equiv.sumProdDistrib X Y ℝ p)

/-- On the first surface the union is the narrower neighbourhood `f`. -/
theorem sumTube_inl (f : X × ℝ → M) (g : Y × ℝ → M) (x : X) (t : ℝ) :
    sumTube f g (Sum.inl x, t) = f (x, meridianWidth t) := rfl

/-- On the second surface the union is the neighbourhood `g`. -/
theorem sumTube_inr (f : X × ℝ → M) (g : Y × ℝ → M) (y : Y) (t : ℝ) :
    sumTube f g (Sum.inr y, t) = g (y, t) := rfl

/-- The surface is the union of the two surfaces. -/
theorem sumTube_image_zero (f : X × ℝ → M) (g : Y × ℝ → M) :
    sumTube f g '' {p | p.2 = 0} = f '' {p | p.2 = 0} ∪ g '' {p | p.2 = 0} := by
  ext q
  constructor
  · rintro ⟨⟨x | y, t⟩, (rfl : t = 0), rfl⟩
    · exact Or.inl ⟨(x, 0), rfl, by rw [sumTube_inl, meridianWidth_zero]⟩
    · exact Or.inr ⟨(y, 0), rfl, rfl⟩
  · rintro (⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ | ⟨⟨y, t⟩, (rfl : t = 0), rfl⟩)
    · exact ⟨(Sum.inl x, 0), rfl, by rw [sumTube_inl, meridianWidth_zero]⟩
    · exact ⟨(Sum.inr y, 0), rfl, rfl⟩

/-- The union of two open embeddings is an open embedding if the part of width a quarter of the
first misses the second. -/
theorem isOpenEmbedding_sumTube [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × ℝ → M} {g : Y × ℝ → M}
    (hf : Topology.IsOpenEmbedding f) (hg : Topology.IsOpenEmbedding g)
    (hd : ∀ x t q, |t| < 1 / 4 → f (x, t) ≠ g q) : Topology.IsOpenEmbedding (sumTube f g) := by
  have hn : Topology.IsOpenEmbedding fun q : X × ℝ => f (q.1, meridianWidth q.2) :=
    hf.comp (Topology.IsOpenEmbedding.id.prodMap isOpenEmbedding_meridianWidth)
  exact (hn.sumElim hg (hn.injective.sumElim hg.injective fun p q =>
    hd p.1 _ q (abs_meridianWidth_lt p.2))).comp Homeomorph.sumProdDistrib.isOpenEmbedding

end

/-- The derivative of the width that makes a neighbourhood narrower is nowhere zero. -/
theorem deriv_meridianWidth_ne_zero (t : ℝ) : deriv meridianWidth t ≠ 0 := fun h => by
  have h1 : HasDerivAt meridianWidth 0 t :=
    h ▸ (contDiff_meridianWidth.differentiable (by simp) t).hasDerivAt
  have h2 := (((contDiffAt_meridianTime (sq_meridianWidth_lt t)).differentiableAt
    (by simp)).hasDerivAt).comp t h1
  rw [mul_zero, show meridianTime ∘ meridianWidth = id from funext meridianTime_meridianWidth] at h2
  exact zero_ne_one (h2.unique (hasDerivAt_id t))

/-- The new width of a nonnegative number is at most the number. -/
theorem meridianWidth_le {t : ℝ} (ht : 0 ≤ t) : meridianWidth t ≤ t := by
  have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have h2 : bandHeight t ≤ t := div_le_self ht h1
  have h3 : 0 ≤ bandHeight t := div_nonneg ht (by positivity)
  rw [meridianWidth]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- The union of two smooth neighbourhoods is smooth. -/
theorem contMDiff_sumTube {f : X × ℝ → M} {g : Y × ℝ → M}
    (hf : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hg : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ g) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (sumTube f g) := by
  have h : sumTube f g = Sum.elim (fun q : ℝ × X => f (q.2, meridianWidth q.1))
      (fun q : ℝ × Y => g (q.2, q.1)) ∘ Equiv.prodSumDistrib ℝ X Y ∘ Prod.swap := by
    funext ⟨x, t⟩; rcases x with x | x <;> rfl
  rw [h]
  exact (ContMDiff.sumElim
    (hf.comp (contMDiff_snd.prodMk (contDiff_meridianWidth.comp_contMDiff contMDiff_fst)))
    (hg.comp (contMDiff_snd.prodMk contMDiff_fst))).comp
      ((Diffeomorph.contMDiff_prodSumDistrib (𝓡∂ 2) 𝓘(ℝ, ℝ) X Y ℝ ∞).comp
        (contMDiff_snd.prodMk contMDiff_fst))

/-- The derivative of the union of two neighbourhoods is bijective if the derivatives of both are.
-/
theorem bijective_mfderiv_sumTube {f : X × ℝ → M} {g : Y × ℝ → M}
    (hf : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hg : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ g)
    (hf' : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p))
    (hg' : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) g p))
    (p : (X ⊕ Y) × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sumTube f g) p) := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 2) Z]
      (ι : Z → X ⊕ Y) (h : Z × ℝ → M) (w : ℝ → ℝ), ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι →
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ h →
      (∀ p, Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) h p)) →
      ContDiff ℝ ∞ w → (∀ t, deriv w t ≠ 0) →
      (∀ q : Z × ℝ, sumTube f g (ι q.1, q.2) = h (q.1, w q.2)) → ∀ q : Z × ℝ,
      Function.Bijective
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sumTube f g) (ι q.1, q.2)) := by
    intro Z _ _ ι h w hι hh hh' hw hw' he q
    have hd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun x : Z × ℝ => (ι x.1, x.2)) q :=
      (((hι.comp contMDiff_fst).prodMk contMDiff_snd) q).mdifferentiableAt (by simp)
    have hwd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) w q.2 :=
      (hw.contMDiff q.2).mdifferentiableAt (by simp)
    have e := mfderiv_comp q ((contMDiff_sumTube hf hg (ι q.1, q.2)).mdifferentiableAt (by simp)) hd
    have e' := mfderiv_comp q ((hh (q.1, w q.2)).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap hwd :
        MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map id w) q)
    rw [show sumTube f g ∘ (fun x : Z × ℝ => (ι x.1, x.2)) = h ∘ Prod.map id w from funext he,
      e', mfderiv_prodMap mdifferentiableAt_id hwd] at e
    have hwb : ∀ b : ℝ, fderiv ℝ w q.2 ((deriv w q.2)⁻¹ * b) = b := fun b => by
      rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ (hw' q.2), one_mul]
    have hsur : Function.Surjective
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sumTube f g) (ι q.1, q.2)) := fun v => by
      obtain ⟨a, ha⟩ := (hh' (q.1, w q.2)).2 v
      refine ⟨_, (congrArg (fun L => L (a.1, (deriv w q.2)⁻¹ * a.2)) e).symm.trans (Eq.trans ?_ ha)⟩
      refine congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) h (q.1, w q.2)) (Prod.ext ?_ ?_)
      · show mfderiv (𝓡∂ 2) (𝓡∂ 2) id q.1 a.1 = a.1
        rw [mfderiv_id]; rfl
      · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) w q.2 ((deriv w q.2)⁻¹ * a.2) = a.2
        rw [mfderiv_eq_fderiv]
        exact hwb a.2
    refine ⟨?_, hsur⟩
    let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sumTube f g) (ι q.1, q.2)).toLinearMap
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).2 hsur
  obtain ⟨x | y, t⟩ := p
  · exact key Sum.inl f meridianWidth ContMDiff.inl hf hf' contDiff_meridianWidth
      deriv_meridianWidth_ne_zero (fun _ => rfl) (x, t)
  · exact key Sum.inr g id ContMDiff.inr hg hg' contDiff_id (by simp) (fun _ => rfl) (y, t)

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The annuli of a sutured manifold lie in its boundary. -/
theorem mem_boundary_of_mem_annulus {q : M} {i : Fin γ.numAnnuli}
    (hq : q ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) : q ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨p, -, rfl⟩ := hq
  exact γ.collar_subset i (mem_range_self p)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 2) Y] in
/-- A circle that is like the suture for a surface stays so for the union with a surface inside. -/
theorem isSutureLikeCircle_sumTube {f : X × ℝ → M} {g : Y × ℝ → M} {i : Fin γ.numAnnuli}
    {C : Set M} (hg : ∀ p, g p ∉ (𝓡∂ 3).boundary M) (hC : C ⊆ (𝓡∂ 3).boundary M)
    (h : IsSutureLikeCircle γ f i C) : IsSutureLikeCircle γ (sumTube f g) i C := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rintro (x | y) z hx
  · rw [sumTube_inl, meridianWidth_zero] at hx
    obtain ⟨ε, hε, h⟩ := h3 x z hx
    exact ⟨ε, hε, fun t ht => h _
      ⟨meridianWidth_pos ht.1, (meridianWidth_le ht.1.le).trans_lt ht.2⟩⟩
  · exact absurd (hC hx) (hg _)

/-- A decomposing surface of a sutured manifold without tori, together with a closed surface inside
the manifold whose neighbourhood misses the part of width a quarter of that of the first one. -/
def addClosed (hγ : γ.tori = ∅) (S : DecomposingSurface γ) [IsManifold (𝓡∂ 2) ∞ Y] [CompactSpace Y]
    [BoundarylessManifold (𝓡∂ 2) Y] (g : Y × ℝ → M)
    (hg : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ g) (hge : Topology.IsOpenEmbedding g)
    (hgd : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) g p))
    (hgb : ∀ p, g p ∉ (𝓡∂ 3).boundary M) (hd : ∀ x t q, |t| < 1 / 4 → S.tube (x, t) ≠ g q) :
    DecomposingSurface γ where
  Surface := S.Surface ⊕ Y
  tube := sumTube S.tube g
  isDecomposingTube := by
    obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := S.isDecomposingTube
    refine ⟨contMDiff_sumTube h1 hg, isOpenEmbedding_sumTube h2 hge hd,
      bijective_mfderiv_sumTube h1 hg h3 hgd, ?_, fun y hy => ?_, ?_, fun i y hy => ?_⟩
    · rintro ⟨x | y, t⟩
      · rw [sumTube_inl, h4, ModelWithCorners.boundary_disjointUnion]; simp
      · rw [sumTube_inr, ModelWithCorners.boundary_disjointUnion]
        simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using hgb (y, t)
    · exact absurd hy.2 (by simp [hγ])
    · rintro (x | y) hx t ht
      · rw [ModelWithCorners.boundary_disjointUnion] at hx
        simp only [sumTube_inl, meridianWidth_zero]
        have hw := abs_lt.1 (abs_meridianWidth_lt t)
        exact h6 x (by simpa using hx) _ ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · rw [ModelWithCorners.boundary_disjointUnion] at hx
        simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    · have he : sumTube S.tube g '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} =
          S.tube '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
        rw [sumTube_image_zero, union_inter_distrib_right, union_eq_left]
        rintro q ⟨⟨p, -, rfl⟩, hq⟩
        exact absurd (mem_boundary_of_mem_annulus hq) (hgb p)
      rw [he] at hy ⊢
      exact (h7 i y hy).imp_right (isSutureLikeCircle_sumTube hgb fun q hq =>
        mem_boundary_of_mem_annulus (connectedComponentIn_subset _ _ hq).2)

end FurtherNotions.ClosedComponent
