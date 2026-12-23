import Canon.Lemmas.FurtherTheory.SetCentres.IntervalTimesPoint
import Canon.Lemmas.FurtherTheory.SetCentres.PointExtension
import Canon.Models.FurtherTheory.SetCentres.SmashSlices

/-!
# Transformations of families of sets over the unions of points

A map of two variables to the families of sets, the second of which runs through the families of
unions of points, is determined by its values at one point and their base points.

## Main results

* `FurtherTheory.SetCentres.exists_cylinder_of_point`: maps at one point extend to a homotopy.
* `FurtherTheory.SetCentres.cylinder_ext_of_point`: the homotopy is unique.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

/-- The family without members. -/
abbrev noPoint : RectFam.{1} 0 := RectFam.cubes fun i : Fin 0 => i.elim0

/-- The morphism from the family without members. -/
def fromNoPoint (K : RectFam.{1} 0) : noPoint ⟶ K :=
  ⟨⟨fun i : Fin 0 => i.elim0, fun i : Fin 0 => i.elim0⟩, fun i : Fin 0 => i.elim0⟩

variable {T : SSet.{1}} {τ : T ⟶ NFin.{1}} {Φ Ψ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}

/-- The total set over the family without members has one element. -/
theorem nonempty_total_noPoint (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (t : T _⦋0⦌) : Nonempty (total.obj ((slice Φ t).obj noPoint)) := by
  obtain ⟨P, -⟩ := exists_pairIndex hΦ
  exact ⟨fun i => (P t noPoint i).2.elim0⟩

/-- The members of the values are not empty. -/
theorem nonempty_mem (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (t : T _⦋0⦌) (K : RectFam.{1} 0) (i) : Nonempty (((slice Φ t).obj K).mem i) :=
  (nonempty_total_noPoint hΦ t).map fun x => total.map ((slice Φ t).map (fromNoPoint K)) x i

/-- Maps of the values at one point, natural along the edges of `T`, that preserve the elements
that come from the family without members extend to a homotopy over pointed finite sets. -/
theorem exists_cylinder_of_point
    (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (hΨ : Ψ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (cΦ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id t) f).edge))
    (cΨ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Ψ.app _ (pairEdge (Edge.id t) f).edge))
    (hd : ∀ t j i, Detects Ψ t j i)
    (u : ∀ t, total.obj ((slice Φ t).obj onePoint) ⟶ total.obj ((slice Ψ t).obj onePoint))
    (hu : ∀ {t t' : T _⦋0⦌} (e : Edge t t'), total.map ((sliceMap Φ e).app onePoint) ≫ u t' =
      u t ≫ total.map ((sliceMap Ψ e).app onePoint))
    (hb : ∀ t (f : noPoint ⟶ onePoint) (x x'),
      u t (total.map ((slice Φ t).map f) x) = total.map ((slice Ψ t).map f) x') :
    ∃ H : (T ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd,
      ∃ (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ),
        H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj ∧
          ∃ θ : ∀ t, slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total, (∀ t, (θ t).app onePoint = u t) ∧
            ∀ t K, total.map (nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm K))) =
              (θ t).app K := by
  have sΦ := fun t => isSegal_slice hΦ (rectCoCartesian 0) t (cΦ t)
  have sΨ := fun t => isSegal_slice hΨ (rectCoCartesian 0) t (cΨ t)
  choose θ hθ using fun t => exists_hom_of_point (sΦ t) (sΨ t) (u t) (hb t)
  obtain ⟨H, h₀, h₁, hH, hc⟩ := exists_cylinder_of_total (hΦ.trans hΨ.symm) hd (nonempty_mem hΦ) θ
    fun {t t'} e => hom_ext_of_point (sΦ t) (sΨ t')
      ((congrArg (_ ≫ ·) (hθ t')).trans ((hu e).trans (congrArg (· ≫ _) (hθ t)).symm))
  exact ⟨H, h₀, h₁, hH, θ, hθ, hc⟩

/-- Homotopies over pointed finite sets that agree at one point are equal. -/
theorem cylinder_ext_of_point
    (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (hΨ : Ψ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (cΦ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id t) f).edge))
    (cΨ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Ψ.app _ (pairEdge (Edge.id t) f).edge))
    {H H' : (T ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd} (h₀ : ι₀ ≫ H = Φ)
    (h₁ : ι₁ ≫ H = Ψ) (h₀' : ι₀ ≫ H' = Φ) (h₁' : ι₁ ≫ H' = Ψ)
    (hH : H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
    (hH' : H' ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
    (h : ∀ t, total.map (nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm onePoint))) =
      total.map (nerve.homEquiv (componentEdge H' h₀' h₁' (t, nerveEquiv.symm onePoint)))) :
    H = H' := by
  refine cylinder_hom_ext (h₀.trans h₀'.symm) (h₁.trans h₁'.symm) fun x => ?_
  obtain ⟨t, k⟩ := x
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
  let θ : ∀ {H : (T ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd} (_ : ι₀ ≫ H = Φ)
      (_ : ι₁ ≫ H = Ψ), slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total := fun {H} h₀ h₁ =>
    { app := fun K => total.map (nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm K)))
      naturality := fun K K' g => (total.map_comp _ _).symm.trans
        ((congrArg total.map (homEquiv_map_comp_componentEdge H h₀ h₁
          (pairEdge (Edge.id t) g))).trans (total.map_comp _ _)) }
  have hθ : θ h₀ h₁ = θ h₀' h₁' := hom_ext_of_point
    (isSegal_slice hΦ (rectCoCartesian 0) t (cΦ t)) (isSegal_slice hΨ (rectCoCartesian 0) t (cΨ t))
    (h t)
  obtain ⟨i, hi⟩ := index_componentEdge h₀ h₁ hH (t, nerveEquiv.symm K)
  obtain ⟨i', hi'⟩ := index_componentEdge h₀' h₁' hH' (t, nerveEquiv.symm K)
  have key : componentEdge H h₀ h₁ (t, nerveEquiv.symm K) =
      componentEdge H' h₀' h₁' (t, nerveEquiv.symm K) :=
    nerve.homEquiv.injective (hom_ext_total (nonempty_mem hΦ t K) (hi.trans hi'.symm)
      (congrArg (fun τ => τ.app K) hθ))
  exact congrArg Edge.edge key

end FurtherTheory.SetCentres

end
