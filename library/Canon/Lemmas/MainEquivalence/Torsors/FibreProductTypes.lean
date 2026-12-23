import Canon.Lemmas.MainEquivalence.Torsors.FibreProductBundles

/-!
# Bundles of a given type for a fibre product of groups

Let `B` be the fibre product of `P` and `B'` over `M`, and `W` a bundle for `B'`.  Bundles for `B`
over `W` are the same as bundles for `P` over the bundle for `M` induced from `W`.

## Main results

* `MainEquivalence.isEquivalence_fibreProductTypes`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open Opposite ClassicalLanglands LanglandsTheory.BunPicard

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X B B' P M : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] [GrpObj P] [GrpObj M] {a : B ⟶ P} {ρ : B ⟶ B'} {π : P ⟶ M} {i : B' ⟶ M} [IsMonHom a]
  [IsMonHom ρ] [IsMonHom π] [IsMonHom i] [IsAffineHom B'.hom] [Flat B'.hom]
  [LocallyOfFinitePresentation B'.hom] [IsAffineHom P.hom] [Flat P.hom]
  [LocallyOfFinitePresentation P.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] (hP : IsPullback a ρ π i) [Flat π.left] [Surjective π.left]
  [LocallyOfFinitePresentation π.left]
  {β : inducedFunctor X ρ ⋙ inducedFunctor X i ≅ inducedFunctor X a ⋙ inducedFunctor X π}
  {b : ∀ E : BunPoint X B,
    inducedAlong π (inducedAlong a E.torsor) ⟶ inducedAlong i (inducedAlong ρ E.torsor)}
  (hβ : ∀ E : BunPoint X B, (β.hom.app E).map = 𝟙 _ ∧ (β.hom.app E).torsor.hom = (b E).hom ∧
    toInducedAlong a E.torsor ≫ toInducedAlong π (inducedAlong a E.torsor) ≫ (b E).hom =
      toInducedAlong ρ E.torsor ≫ toInducedAlong i (inducedAlong ρ E.torsor)) (W : BunPoint X B')

/-- A bundle for `B` over `W` as a bundle for `P` over the induced bundle. -/
abbrev fibreProductTypes (β : inducedFunctor X ρ ⋙ inducedFunctor X i ≅
      inducedFunctor X a ⋙ inducedFunctor X π) (W : BunPoint X B') :
    BundlesOfType X ρ W ⥤ BundlesOfType X π ((inducedFunctor X i).obj W) :=
  StructuredArrow.map₂ (𝟙 _) β.hom

include hP hβ

theorem faithful_fibreProductTypes : (fibreProductTypes β W).Faithful where
  map_injective {E E'} m m' h := by
    have h₁ : (inducedFunctor X a).map m.right = (inducedFunctor X a).map m'.right :=
      congrArg CommaMorphism.right h
    have h₀ : ((inducedFunctor X a).map m.right).map = ((inducedFunctor X a).map m'.right).map :=
      congrArg BunPoint.Hom.map h₁
    have h₂ : (inducedFunctor X ρ).map m.right = (inducedFunctor X ρ).map m'.right :=
      (bunStack X B').hom_ext_of_factor E.hom h₀
        ((StructuredArrow.w m).trans (StructuredArrow.w m').symm)
    exact StructuredArrow.ext _ _ ((existsUnique_map_of_induced hP hβ _ _ rfl
      (β.hom.naturality m'.right).symm).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩)

theorem full_fibreProductTypes : (fibreProductTypes β W).Full where
  map_surjective {E E'} n := by
    let x : (inducedFunctor X a).obj E.right ⟶ (inducedFunctor X a).obj E'.right := n.right
    have w : (inducedFunctor X i).map E.hom ≫ β.hom.app E.right ≫ (inducedFunctor X π).map x =
        (inducedFunctor X i).map E'.hom ≫ β.hom.app E'.right := by
      have w : (𝟙 _ ≫ (inducedFunctor X i).map E.hom ≫ β.hom.app E.right) ≫
          (inducedFunctor X π).map x = 𝟙 _ ≫ (inducedFunctor X i).map E'.hom ≫
            β.hom.app E'.right := StructuredArrow.w n
      rwa [Category.id_comp, Category.id_comp, Category.assoc] at w
    have hm : E'.hom.map = E.hom.map ≫ x.map := by
      have h : E.hom.map ≫ (β.hom.app E.right).map ≫ x.map =
        E'.hom.map ≫ (β.hom.app E'.right).map := congrArg BunPoint.Hom.map w
      rw [(hβ _).1, (hβ _).1] at h
      exact ((congrArg (E.hom.map ≫ ·) (Category.id_comp _)).symm.trans
        (h.trans (Category.comp_id _))).symm
    obtain ⟨y, hy, hy'⟩ := (bunStack X B').exists_factor E.hom E'.hom x.map hm
    have h₁ : (inducedFunctor X i).map E.hom ≫ β.hom.app E.right ≫ (inducedFunctor X π).map x =
        (inducedFunctor X i).map E.hom ≫ (inducedFunctor X i).map y ≫ β.hom.app E'.right := by
      have h₂ : (inducedFunctor X i).map E.hom ≫ (inducedFunctor X i).map y =
          (inducedFunctor X i).map E'.hom :=
        ((inducedFunctor X i).map_comp _ _).symm.trans (congrArg (inducedFunctor X i).map hy')
      rw [w, ← h₂, Category.assoc]
    have h : β.hom.app E.right ≫ (inducedFunctor X π).map x =
        (inducedFunctor X i).map y ≫ β.hom.app E'.right := by
      refine (bunStack X M).hom_ext_of_factor ((inducedFunctor X i).map E.hom) ?_ h₁
      change (β.hom.app E.right).map ≫ x.map = y.map ≫ (β.hom.app E'.right).map
      rw [(hβ _).1, (hβ _).1]
      exact (Category.id_comp _).trans (hy.symm.trans (Category.comp_id _).symm)
    obtain ⟨m, ⟨hm₁, hm₂⟩, -⟩ := existsUnique_map_of_induced hP hβ x y hy.symm h
    exact ⟨StructuredArrow.homMk m ((congrArg (E.hom ≫ ·) hm₂).trans hy'),
      StructuredArrow.ext _ _ hm₁⟩

theorem essSurj_fibreProductTypes : (fibreProductTypes β W).EssSurj where
  mem_essImage e := by
    let W' : BunPoint X B' :=
      ⟨e.right.algebra, W.torsor.pullback (X ◁ (algSpec (.of k)).map e.hom.map.op)⟩
    let w : W ⟶ W' := ⟨e.hom.map, .ofPullback _ _⟩
    obtain ⟨v, hv, hwv⟩ : ∃ v : (inducedFunctor X i).obj W' ⟶ (inducedFunctor X π).obj e.right,
        v.map = 𝟙 _ ∧ (inducedFunctor X i).map w ≫ v = e.hom :=
      (bunStack X M).exists_factor ((inducedFunctor X i).map w) e.hom (𝟙 _)
        (Category.comp_id _).symm
    have h₁ (A : CommAlgCat k) : X ◁ (algSpec (.of k)).map (𝟙 A).op = 𝟙 _ := by simp
    have hg : X ◁ (algSpec (.of k)).map v.map.op = 𝟙 _ :=
      (congrArg (fun m : e.right.algebra ⟶ e.right.algebra => X ◁ (algSpec (.of k)).map m.op)
        hv).trans (h₁ _)
    obtain ⟨Z, x, y, h⟩ := exists_torsor_of_square hP hg v.torsor
    let z : BunPoint X B := ⟨e.right.algebra, Z⟩
    let x' : e.right ⟶ (inducedFunctor X a).obj z := ⟨v.map, x⟩
    let y' : W' ⟶ (inducedFunctor X ρ).obj z := ⟨v.map, y⟩
    have hxy : v ≫ (inducedFunctor X π).map x' = (inducedFunctor X i).map y' ≫ β.hom.app z := by
      refine BunPoint.Hom.ext ?_ ?_
      · exact congrArg (v.map ≫ ·) (hv.trans (hβ z).1.symm)
      · exact (h (b z) (hβ z).2.2).trans
          (congrArg (· ≫ (inducedMapOver i y).hom) (hβ z).2.1.symm)
    have hx : IsIso x' := isIso_of_map x' (hv ▸ inferInstanceAs (IsIso (𝟙 e.right.algebra)))
    refine ⟨StructuredArrow.mk (w ≫ y'), ⟨(StructuredArrow.isoMk (asIso x') ?_).symm⟩⟩
    change e.hom ≫ (inducedFunctor X π).map x' =
      𝟙 _ ≫ (inducedFunctor X i).map (w ≫ y') ≫ β.hom.app z
    rw [Category.id_comp, Functor.map_comp, Category.assoc, ← hwv, ← hxy, Category.assoc]

/-- **Bundles for `B` over a bundle for `B'`** are bundles for `P` over the induced bundle. -/
theorem isEquivalence_fibreProductTypes : (fibreProductTypes β W).IsEquivalence where
  faithful := faithful_fibreProductTypes hP hβ W
  full := full_fibreProductTypes hP hβ W
  essSurj := essSurj_fibreProductTypes hP hβ W

end MainEquivalence

end
