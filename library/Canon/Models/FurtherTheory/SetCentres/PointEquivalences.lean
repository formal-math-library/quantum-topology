import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Models.FurtherTheory.SetCentres.PointMaps

/-!
# Natural equivalences of families of sets over the unions of points

## Main results

* `FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_point`: bijections between the values at
  one point that preserve the base points extend to a natural equivalence.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

/-- A homotopy of maps to the nerve of a category is invertible when its morphisms are. -/
theorem isInvertibleTransformation_of_isIso {X : SSet.{1}} {D : Type 1} [Category.{0} D]
    {Φ Ψ : X ⟶ nerve D} {H : X ⊗ Δ[1] ⟶ nerve D} (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ)
    (h : ∀ x, IsIso (nerve.homEquiv (componentEdge H h₀ h₁ x))) : IsInvertibleTransformation H :=
  fun x => isInvertibleEdge_of_edge_eq (f := componentEdge H h₀ h₁ x)
    (component_eq_app_σ H x).symm ((isInvertibleEdge_iff_isIso_homEquiv _).2 (h x))

variable {T : SSet.{1}} {τ : T ⟶ NFin.{1}} {Φ Ψ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}

/-- Bijections between the values at one point, natural along the edges of `T`, that preserve the
elements that come from the family without members extend to a natural equivalence over pointed
finite sets. -/
theorem areNaturallyEquivalentOver_of_point
    (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (hΨ : Ψ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (cΦ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id t) f).edge))
    (cΨ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Ψ.app _ (pairEdge (Edge.id t) f).edge))
    (dΦ : ∀ t j i, Detects Φ t j i) (dΨ : ∀ t j i, Detects Ψ t j i)
    (u : ∀ t, total.obj ((slice Φ t).obj onePoint) ≅ total.obj ((slice Ψ t).obj onePoint))
    (hu : ∀ {t t' : T _⦋0⦌} (e : Edge t t'), total.map ((sliceMap Φ e).app onePoint) ≫ (u t').hom =
      (u t).hom ≫ total.map ((sliceMap Ψ e).app onePoint))
    (hb : ∀ t (f : noPoint ⟶ onePoint) (x x'),
      (u t).hom (total.map ((slice Φ t).map f) x) = total.map ((slice Ψ t).map f) x') :
    AreNaturallyEquivalentOver TypeProd.proj Φ Ψ := by
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  have sΦ := fun t => isSegal_slice hΦ (rectCoCartesian 0) t (cΦ t)
  have sΨ := fun t => isSegal_slice hΨ (rectCoCartesian 0) t (cΨ t)
  obtain ⟨H, h₀, h₁, hH, θ, hθ, hc⟩ := exists_cylinder_of_point hΦ hΨ cΦ cΨ dΨ
    (fun t => (u t).hom) hu hb
  obtain ⟨H', h₀', h₁', hH', θ', hθ', hc'⟩ := exists_cylinder_of_point hΨ hΦ cΨ cΦ dΦ
    (fun t => (u t).inv) (fun {t t'} e => by
      rw [Iso.comp_inv_eq, Category.assoc, hu e, Iso.inv_hom_id_assoc]) fun t f x x' =>
        (congrArg (u t).inv (hb t f x' x).symm).trans
          (ConcreteCategory.congr_hom (u t).hom_inv_id _)
  refine areNaturallyEquivalentOver_of_transformation H h₀ h₁ hH
    (isInvertibleTransformation_of_isIso h₀ h₁ fun x => ?_)
  obtain ⟨t, k⟩ := x
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
  have key : ∀ {Φ Ψ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}
      (_ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
      (_ : IsSegal (RectFam.index 0) (rectCoCartesian 0) (slice Φ t ⋙ total))
      {H H' : (T ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd} (h₀ : ι₀ ≫ H = Φ)
      (h₁ : ι₁ ≫ H = Ψ) (h₀' : ι₀ ≫ H' = Ψ) (h₁' : ι₁ ≫ H' = Φ)
      (_ : H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
      (_ : H' ≫ TypeProd.proj = fst _ _ ≫ Ψ ≫ TypeProd.proj)
      {θ : slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total} {θ' : slice Ψ t ⋙ total ⟶ slice Φ t ⋙ total}
      (_ : θ.app onePoint ≫ θ'.app onePoint = 𝟙 _)
      (_ : total.map (nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm K))) = θ.app K)
      (_ : total.map (nerve.homEquiv (componentEdge H' h₀' h₁' (t, nerveEquiv.symm K))) =
        θ'.app K), nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm K)) ≫
          nerve.homEquiv (componentEdge H' h₀' h₁' (t, nerveEquiv.symm K)) = 𝟙 _ := by
    intro Φ Ψ hΦ sΦ H H' h₀ h₁ h₀' h₁' hH hH' θ θ' hθ hc hc'
    obtain ⟨i, hi⟩ := index_componentEdge h₀ h₁ hH (t, nerveEquiv.symm K)
    obtain ⟨i', hi'⟩ := index_componentEdge h₀' h₁' hH' (t, nerveEquiv.symm K)
    refine hom_ext_total (nonempty_mem hΦ t K) ?_ ?_
    · exact (TypeProd.index.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hi hi').trans
        ((eqToHom_trans i i').trans (TypeProd.index.map_id _).symm))
    · refine (total.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hc hc').trans ?_)
      have e : θ ≫ θ' = 𝟙 (slice Φ t ⋙ total) := hom_ext_of_point sΦ sΦ hθ
      exact (congrArg (fun τ => τ.app K) e).trans (total.map_id _).symm
  exact ⟨_, key hΦ (sΦ t) h₀ h₁ h₀' h₁' hH hH' (by rw [hθ, hθ', Iso.hom_inv_id]) (hc t K) (hc' t K),
    key hΨ (sΨ t) h₀' h₁' h₀ h₁ hH' hH (by rw [hθ, hθ', Iso.inv_hom_id]) (hc' t K) (hc t K)⟩

end FurtherTheory.SetCentres

end
