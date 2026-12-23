import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.MainEquivalence.TorsorTwist

/-!
# Twists by a central subgroup and induced bundles

Let `F ⟶ G` be a central subgroup that a homomorphism `π : G ⟶ G'` forgets.  Then a bundle of `G`
and its twist by a torsor of `F` on the curve induce the same bundle of `G'`.

## Main results

* `SatakeTheory.MainEquivalence.exists_inducedAlong_twist`: torsors.
* `SatakeTheory.MainEquivalence.exists_twistTransformation`: the transformation of maps of stacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard
  SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

section Torsor

variable {B : Scheme.{u}} {F G G' : Over B} [GrpObj F] [GrpObj G] [GrpObj G'] {Y Y' : Over B}

/-- Maps of torsors are equal if they agree on a torsor that maps to the first one, equivariantly
along a homomorphism. -/
theorem mapOver_ext_of_equivariant (π : G ⟶ G') {E : SchemeTorsor G Y} {T : SchemeTorsor G' Y}
    {t : E.tot ⟶ T.tot} (hp : t ≫ T.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ T.act) {Q : SchemeTorsor G' Y'}
    {f : Y ⟶ Y'} {m n : MapOver f T Q} (h : t ≫ m.hom = t ≫ n.hom) : m = n :=
  MapOver.ext ((existsUnique_induced_desc π t hp ht (t ≫ n.hom)
    (by rw [Category.assoc, n.isPullback.w, reassoc_of% hp])
    (by rw [reassoc_of% ht, n.act_hom, comp_lift_assoc]; simp)).unique
      ⟨h, m.isPullback.w, m.act_hom⟩ ⟨rfl, n.isPullback.w, n.act_hom⟩)

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] [IsAffineHom G'.hom]
  [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] (ρ : G ⊗ F ⟶ G) [IsMonHom ρ] {π : G ⟶ G'}
  [IsMonHom π]

/-- **The twist of a torsor** by a torsor of a group that `π` forgets induces the same torsor along
`π`. -/
theorem exists_inducedAlong_twist (hπ : ρ ≫ π = fst G F ≫ π) (P : SchemeTorsor G Y)
    (E : SchemeTorsor F Y) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    ∃ θ : MapOver f (inducedAlong π (twist ρ P E)) (inducedAlong π P),
      toInducedAlong ρ (P.prod E) ≫ toInducedAlong π (twist ρ P E) ≫ θ.hom =
        P.prodFst E ≫ toInducedAlong π P := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (ρ ≫ π)
    (toInducedAlong ρ (P.prod E) ≫ toInducedAlong π (twist ρ P E)) (by simp)
    (act_toInducedAlong_toInducedAlong ρ π (P.prod E)) (q := f) (F := inducedAlong π P)
    (P.prodFst E ≫ toInducedAlong π P) (by simp [hf, prod_proj]) (by
      rw [act_prodFst_assoc, act_toInducedAlong, comp_lift_assoc, hπ]
      simp)
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, by simpa using h₁⟩

end Torsor

variable {k : CommRingCat.{u}} {X F G G' : Over (Spec k)} [GrpObj F] [GrpObj G] [GrpObj G']
  {j : F ⟶ G} [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j) {π : G ⟶ G'} [IsMonHom π]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] [IsAffineHom G'.hom]
  [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- **Bundles and their twists** by a torsor on the curve of a central subgroup that `π` forgets
induce the same bundles along `π`. -/
theorem exists_twistTransformation (hπ : centralMul j ≫ π = fst G F ≫ π) (ξ : SchemeTorsor F X) :
    haveI := isMonHom_centralMul hj
    ∃ θ : bunStackMap X π ⟶ (bunTwist (centralMul j) ξ).comp (bunStackMap X π),
      ∀ A : BunPoint X G,
        toInducedAlong (centralMul j) (A.torsor.prod (ξ.pullback (fst X _))) ≫
            toInducedAlong π (twist (centralMul j) A.torsor (ξ.pullback (fst X _))) ≫
              (BunPoint.Hom.torsor (θ.toNatTrans.app A)).hom =
          A.torsor.prodFst (ξ.pullback (fst X _)) ≫ toInducedAlong π A.torsor := by
  have := isMonHom_centralMul hj
  have hid : ∀ A : BunPoint X G, X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := fun A => by simp
  choose θ hθ using fun A : BunPoint X G => exists_inducedAlong_twist (centralMul j) hπ A.torsor
    (ξ.pullback (fst X _)) (hid A)
  let app (A : BunPoint X G) : (inducedFunctor X π).obj A ⟶
    (inducedFunctor X π).obj ((twistFunctor (centralMul j) ξ).obj A) := ⟨𝟙 A.algebra, θ A⟩
  have hnat {A C : BunPoint X G} (m : A ⟶ C) : (inducedFunctor X π).map m ≫ app C =
      app A ≫ (inducedFunctor X π).map ((twistFunctor (centralMul j) ξ).map m) := by
    let n := inducedMapOver (centralMul j) (prodMapOver m.torsor (pullbackFstMap ξ _))
    have h : (θ C).compOver (inducedMapOver π m.torsor) (f' := X ◁ (algSpec k).map m.map.op)
          (by rw [hid, Category.id_comp]) =
        (inducedMapOver π n).compOver (θ A) (by rw [hid, Category.comp_id]) := by
      refine mapOver_ext_of_equivariant (centralMul j ≫ π) (by simp)
        (act_toInducedAlong_toInducedAlong (centralMul j) π _) ?_
      change (_ ≫ _) ≫ (θ C).hom ≫ _ = (_ ≫ _) ≫ (inducedMapOver π n).hom ≫ (θ A).hom
      rw [Category.assoc, Category.assoc, reassoc_of% hθ C, toInducedAlong_inducedMapOver,
        toInducedAlong_inducedMapOver_assoc, toInducedAlong_inducedMapOver_assoc, hθ A]
      exact (prodMapOver_hom_fst_assoc _ _ _).symm
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨⟨{ app := app
            naturality := fun A C m => hnat m },
    fun A => isHomLift_id_of_map_eq (bunStack X G') (app A) rfl rfl rfl⟩, hθ⟩

end SatakeTheory.MainEquivalence

end
