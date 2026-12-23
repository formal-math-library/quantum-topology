import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineMaps

/-!
# Points of affine charts of a product with a scheme

Let a chart of the product of a prestack with a scheme be given by maps from algebras of charts of
the two factors.  A map from its algebra to a field that agrees with a point of the product on these
algebras gives a point of the chart over the point of the product.

## Main results

* `SatakeTheory.Transforms.exists_chartPoint`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open AlgebraicGeometry (Spec algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {T : Over (Spec (.of k))} {E W Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory}

/-- **Points of a chart** over a point of a product. -/
theorem exists_chartPoint (h : IsProduct s t) {R C : CommAlgCat.{u} k}
    {r : (algSpec (.of k)).obj (op R) ⟶ T} {z : Z.obj} {φR : R ⟶ C} {φZ : Z.p.obj z ⟶ C}
    {F : (affinePoints C).toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hF : F.comp s = (affineMap φZ).comp (pointPrestack z))
    (hF' : F.comp t = schemeMap ((algSpec (.of k)).map φR.op ≫ r))
    {e : E.obj} (m : z ⟶ s.obj e) (n : schemePoint r ⟶ t.obj e)
    (p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory) {v : W.obj} (α : s.obj e ⟶ p.obj v)
    {κ : C ⟶ W.p.obj v} (hZ : φZ ≫ κ = imageMap p (m ≫ α))
    (hT : φR ≫ κ = imageMap t n ≫ eqToHom (s.w_obj e).symm ≫ imageMap p α) :
    ∃ (lZ : z ⟶ (F.comp s).obj (universalPoint C))
      (lT : schemePoint r ⟶ (F.comp t).obj (universalPoint C))
      (θ : p.obj v ⟶ (F.comp s).obj ((affineMap κ).obj (universalPoint (W.p.obj v))))
      (h₀ : e ⟶ F.obj ((affineMap κ).obj (universalPoint (W.p.obj v)))),
      imageMap (F.comp s) lZ = φZ ∧ imageMap (F.comp t) lT = φR ∧
        m ≫ α ≫ θ = lZ ≫ (F.comp s).map (universalHom _) ∧
          imageMap (F.comp s) θ = eqToHom (p.w_obj v) ∧ s.map h₀ = α ≫ θ ∧
            imageMap F h₀ = eqToHom (s.w_obj e).symm ≫ imageMap p α := by
  let y := (affineMap κ).obj (universalPoint (W.p.obj v))
  have hy : (affinePoints C).p.map (universalHom y) = κ := universalHom_affineMap κ
  obtain ⟨lZ, hlZ⟩ : ∃ lZ : z ⟶ (F.comp s).obj (universalPoint C), imageMap (F.comp s) lZ = φZ := by
    rw [hF]
    exact exists_hom_affineMap z φZ
  obtain ⟨lT, hlT⟩ : ∃ lT : schemePoint r ⟶ (F.comp t).obj (universalPoint C),
      imageMap (F.comp t) lT = φR := by
    rw [hF']
    exact exists_hom_schemeMap r φR
  obtain ⟨θ, hθ, hθ'⟩ := exists_hom_of_imageMap_eq p (F.comp s) (d := y) (m ≫ α)
    (lZ ≫ (F.comp s).map (universalHom y)) (ω := 𝟙 (W.p.obj v))
      ((imageMap_map _ _ _).trans ((congrArg₂ (· ≫ ·) hlZ hy).trans
        (hZ.trans (Category.comp_id _).symm)))
  obtain ⟨θT, hθT, hθT'⟩ := exists_hom_of_imageMap_eq t (F.comp t) (w := e) (d := y)
    n (lT ≫ (F.comp t).map (universalHom y)) (ω := eqToHom (s.w_obj e).symm ≫ imageMap p α)
      ((imageMap_map _ _ _).trans ((congrArg₂ (· ≫ ·) hlT hy).trans hT))
  obtain ⟨h₀, hs, -, hι⟩ := h.exists_hom_obj (BasedFunctor.id _) F (w := e) (d := y)
    (ω := eqToHom (s.w_obj e).symm ≫ imageMap p α) (α ≫ θ) θT (by
      have h₅ : imageMap (F.comp s) (w := y) (α ≫ θ) = Z.p.map α ≫ imageMap (F.comp s) θ :=
        (congrArg (· ≫ eqToHom _) (Z.p.map_comp α θ)).trans (Category.assoc _ _ _)
      refine h₅.trans ((congrArg (Z.p.map α ≫ ·) (hθ'.trans (Category.comp_id _))).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ imageMap p α)
        (eqToHom_trans _ _)).trans (Category.id_comp _))).symm) hθT'
  exact ⟨lZ, lT, θ, h₀, hlZ, hlT, (Category.assoc _ _ _).symm.trans hθ,
    hθ'.trans (Category.comp_id _), hs, hι.trans (Category.id_comp _)⟩

end SatakeTheory.Transforms

end
