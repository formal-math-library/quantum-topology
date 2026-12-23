import Canon.Models.FurtherTheory.SetCentres.PointEquivalences

/-!
# Maps to the families of sets that agree at one point

Two maps of two variables that are equal at one point have the same base points there, as both are
the images of the one element of the value at a family without members.  So they are naturally
equivalent.

## Main results

* `FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_eq_at_point`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable {T : SSet.{1}} {τ : T ⟶ NFin.{1}} {Φ Ψ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}

/-- The vertices of `T` with one point. -/
abbrev atPoint (T : SSet.{1}) : T ⟶ T ⊗ nerve (RectFam.{1} 0) :=
  lift (𝟙 T) (SSet.const (nerveEquiv.symm onePoint))

/-- The morphism at one point along an edge of `T`. -/
theorem sliceMap_app_onePoint (Φ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd) {t t' : T _⦋0⦌}
    (e : Edge t t') : (sliceMap Φ e).app onePoint = nerve.homEquiv (e.map (atPoint T ≫ Φ)) := by
  have h : (nerve.edgeMk (𝟙 onePoint.{1})).edge =
      (nerve (RectFam.{1} 0)).σ 0 (nerveEquiv.symm onePoint) :=
    congrArg Edge.edge (nerve.edgeMk_id onePoint)
  have h' : (SSet.const (nerveEquiv.symm onePoint) : T ⟶ nerve (RectFam.{1} 0)).app (op ⦋1⦌)
      e.edge = (nerve (RectFam.{1} 0)).σ 0 (nerveEquiv.symm onePoint) := const_app_one _ _
  exact congrArg nerve.homEquiv (Edge.ext (congrArg (Φ.app (op ⦋1⦌))
    (Prod.ext rfl (h.trans h'.symm))))

/-- Maps that are equal at one point have isomorphic values there, naturally along the edges. -/
theorem exists_iso_of_eq_at_point (h : atPoint T ≫ Φ = atPoint T ≫ Ψ) :
    ∃ u : ∀ t, total.obj ((slice Φ t).obj onePoint) ≅ total.obj ((slice Ψ t).obj onePoint),
      ∀ {t t' : T _⦋0⦌} (e : Edge t t'), total.map ((sliceMap Φ e).app onePoint) ≫ (u t').hom =
        (u t).hom ≫ total.map ((sliceMap Ψ e).app onePoint) := by
  have key : ∀ {p p' : T ⟶ nerve TypeProd} (_ : p = p'),
      ∃ u : ∀ t : T _⦋0⦌, total.obj (nerveEquiv (p.app _ t)) ≅ total.obj (nerveEquiv (p'.app _ t)),
        ∀ {t t' : T _⦋0⦌} (e : Edge t t'), total.map (nerve.homEquiv (e.map p)) ≫ (u t').hom =
          (u t).hom ≫ total.map (nerve.homEquiv (e.map p')) := by
    rintro p _ rfl
    exact ⟨fun t => Iso.refl _, fun e => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  obtain ⟨u, hu⟩ := key h
  refine ⟨u, fun {t t'} e => ?_⟩
  rw [sliceMap_app_onePoint, sliceMap_app_onePoint]
  exact hu e

/-- Maps of two variables that are equal at one point are naturally equivalent, when every vertex
of `T` has an edge to it from one over the pointed set without other points. -/
theorem areNaturallyEquivalentOver_of_eq_at_point
    (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (hΨ : Ψ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
    (cΦ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id t) f).edge))
    (cΨ : ∀ t {i j : RectFam.{1} 0} (f : i ⟶ j), rectCoCartesian 0 f →
      IsCoCartesianEdge TypeProd.proj (Ψ.app _ (pairEdge (Edge.id t) f).edge))
    (dΦ : ∀ t j i, Detects Φ t j i) (dΨ : ∀ t j i, Detects Ψ t j i)
    (h : atPoint T ≫ Φ = atPoint T ≫ Ψ)
    (h₀ : ∀ t, ∃ (t₀ : T _⦋0⦌) (_ : Edge t₀ t),
      (nerveEquiv (C := FinPtd.{1}) (τ.app _ t₀)).card = 0) :
    AreNaturallyEquivalentOver TypeProd.proj Φ Ψ := by
  obtain ⟨u, hu⟩ := exists_iso_of_eq_at_point h
  refine areNaturallyEquivalentOver_of_point hΦ hΨ cΦ cΨ dΦ dΨ u hu fun t f x x' => ?_
  obtain ⟨t₀, e, ht₀⟩ := h₀ t
  have hs : ∀ {Φ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}
      (_ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0))),
      Subsingleton (total.obj ((slice Φ t).obj noPoint)) ∧
        Subsingleton (total.obj ((slice Φ t₀).obj onePoint)) := fun {Φ} hΦ => by
    obtain ⟨P, -⟩ := exists_pairIndex hΦ
    refine ⟨⟨fun x y => funext fun i => (P t noPoint i).2.elim0⟩, ⟨fun x y => funext fun i => ?_⟩⟩
    exact Fin.elim0 (ht₀ ▸ (P t₀ onePoint i).1)
  obtain ⟨y⟩ := nonempty_total_noPoint hΦ t₀
  obtain ⟨y'⟩ := nonempty_total_noPoint hΨ t₀
  have hx : ∀ {Φ : T ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd}
      (_ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap (RectFam.index 0)))
      (x : total.obj ((slice Φ t).obj noPoint)) (y : total.obj ((slice Φ t₀).obj noPoint)),
      total.map ((slice Φ t).map f) x =
        total.map ((sliceMap Φ e).app onePoint) (total.map ((slice Φ t₀).map f) y) :=
    fun {Φ} hΦ x y => by
      obtain rfl := (hs hΦ).1.elim (total.map ((sliceMap Φ e).app noPoint) y) x
      exact (ConcreteCategory.congr_hom
        (congrArg (total.map ·) ((sliceMap Φ e).naturality f)) y).symm
  exact (congrArg (u t).hom (hx hΦ x y)).trans ((ConcreteCategory.congr_hom (hu e) _).trans
    ((congrArg (total.map ((sliceMap Ψ e).app onePoint)) ((hs hΨ).2.elim _ _)).trans
      (hx hΨ x' y').symm))

end FurtherTheory.SetCentres

end
