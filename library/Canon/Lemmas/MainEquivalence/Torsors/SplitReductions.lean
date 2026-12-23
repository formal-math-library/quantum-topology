import Canon.Lemmas.MainEquivalence.DeepBundles.InducedZeroSection
import Canon.Lemmas.MainEquivalence.Torsors.FibreProductBundles
import Canon.Lemmas.MainEquivalence.Torsors.SplitHomomorphisms

/-!
# Bundles for a fibre product of groups and a section

Let `B` be the fibre product of `P` and `B'` over `M`, and let `P ⟶ M` have a section. Then `B'` is
a subgroup of `B`, and a bundle for `B` comes from its bundle for `B'` as soon as its bundle for `P`
comes from a bundle for `M`.

## Main result

* `MainEquivalence.nonempty_iso_of_section`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsTheory.BunPicard

/-- Maps between the images of objects that come from a section of a functor lift. -/
theorem CategoryTheory.Functor.exists_map_eq_of_iso {C D : Type*} [Category* C] [Category* D]
    {F : D ⥤ C} {G : C ⥤ D} [(F ⋙ G).Full] {A A' : C} {S S' : D} (g : F.obj S ≅ A)
    (g' : F.obj S' ≅ A') (z : G.obj A ⟶ G.obj A') : ∃ x : A ⟶ A', G.map x = z := by
  obtain ⟨v, hv⟩ := (F ⋙ G).map_surjective (G.map g.hom ≫ z ≫ G.map g'.inv)
  exact ⟨g.inv ≫ F.map v ≫ g'.hom, by
    rw [Functor.map_comp, Functor.map_comp, ← Functor.comp_map, hv]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]⟩

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Induction along a homomorphism and back along a retraction is the identity. -/
theorem nonempty_inducedFunctor_comp_iso (X : Over (Spec (CommRingCat.of k)))
    {M P : Over (Spec (CommRingCat.of k))} [GrpObj M] [GrpObj P] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] [IsAffineHom P.hom] [Flat P.hom]
    [LocallyOfFinitePresentation P.hom] {σ : M ⟶ P} {π : P ⟶ M} [IsMonHom σ] [IsMonHom π]
    (h : σ ≫ π = 𝟙 M) : Nonempty (inducedFunctor X σ ⋙ inducedFunctor X π ≅ 𝟭 _) := by
  obtain ⟨a⟩ := SatakeTheory.Tori.nonempty_hom_bunStackMap_id X M
  let a' : 𝟭 (BunPoint X M) ⟶ inducedFunctor X (𝟙 M) := a.toNatTrans
  have (E : BunPoint X M) : IsIso (a'.app E) := isIso_of_map _ (by
    rw [show (a'.app E).map = 𝟙 E.algebra from map_app_eq_eqToHom a E]
    exact inferInstanceAs (IsIso (𝟙 E.algebra)))
  have (E : BunPoint X M) : IsIso ((inducedSteps X h).app E) := isIso_of_map _ (by
    rw [map_inducedSteps]
    exact inferInstanceAs (IsIso (𝟙 E.algebra)))
  have := NatIso.isIso_of_isIso_app a'
  have := NatIso.isIso_of_isIso_app (inducedSteps X h)
  exact ⟨asIso (inducedSteps X h) ≪≫ (asIso a').symm⟩

variable {X B B' P M : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [GrpObj P] [GrpObj M]
  [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom] [IsAffineHom B'.hom]
  [Flat B'.hom] [LocallyOfFinitePresentation B'.hom] [IsAffineHom P.hom] [Flat P.hom]
  [LocallyOfFinitePresentation P.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {a : B ⟶ P} {ρ : B ⟶ B'} {π : P ⟶ M} {i : B' ⟶ M}
  {σ : M ⟶ P} {s : B' ⟶ B} [IsMonHom a] [IsMonHom ρ] [IsMonHom π] [IsMonHom i] [IsMonHom σ]
  [IsMonHom s]

/-- **Bundles for a fibre product of groups** come from the subgroup `B'` if their bundles for `P`
come from `M`. -/
theorem nonempty_iso_of_section (hP : IsPullback a ρ π i) (hσ : σ ≫ π = 𝟙 M) (hs : s ≫ ρ = 𝟙 B')
    (h : s ≫ a = i ≫ σ) {E : BunPoint X B} {W : BunPoint X M}
    (m : (inducedFunctor X σ).obj W ⟶ (inducedFunctor X a).obj E) :
    Nonempty ((inducedFunctor X s).obj ((inducedFunctor X ρ).obj E) ≅ E) := by
  have := flat_of_section hσ
  have := locallyOfFinitePresentation_left π
  have : Surjective (σ.left ≫ π.left) := by
    rw [← Over.comp_left, hσ]
    exact inferInstanceAs (Surjective (𝟙 M.left))
  have : Surjective π.left := .of_comp σ.left π.left
  obtain ⟨β, b, hβ⟩ := exists_inducedSquare X hP.w
  obtain ⟨γ, -⟩ := exists_inducedSquare X h
  obtain ⟨e⟩ := nonempty_inducedFunctor_comp_iso X hσ
  obtain ⟨e'⟩ := nonempty_inducedFunctor_comp_iso X hs
  -- the bundle for `P` comes from a bundle for `M` over the same algebra
  let W' : BunPoint X M := ⟨E.algebra, W.torsor.pullback (X ◁ (algSpec (.of k)).map m.map.op)⟩
  let w : W ⟶ W' := ⟨m.map, .ofPullback _ _⟩
  obtain ⟨g, hg⟩ : ∃ g : (inducedFunctor X σ).obj W' ⟶ (inducedFunctor X a).obj E,
      g.map = 𝟙 E.algebra := by
    obtain ⟨g, hg, -⟩ := (bunStack X P).exists_factor ((inducedFunctor X σ).map w) m (𝟙 _)
      (Category.comp_id _).symm
    exact ⟨g, hg⟩
  have : IsIso g := isIso_of_map g (hg ▸ inferInstanceAs (IsIso (𝟙 E.algebra)))
  have : (inducedFunctor X σ ⋙ inducedFunctor X π).Full := .of_iso e.symm
  -- maps of bundles for `B` are pairs of maps of bundles for `P` and for `B'`
  let E' := (inducedFunctor X s).obj ((inducedFunctor X ρ).obj E)
  let y : (inducedFunctor X ρ).obj E' ⟶ (inducedFunctor X ρ).obj E := e'.hom.app _
  obtain ⟨x, hx⟩ := Functor.exists_map_eq_of_iso (F := inducedFunctor X σ)
    (G := inducedFunctor X π) (γ.app ((inducedFunctor X ρ).obj E)) (asIso g)
    (β.inv.app E' ≫ (inducedFunctor X i).map y ≫ β.hom.app E)
  have hxy : β.hom.app E' ≫ (inducedFunctor X π).map x =
      (inducedFunctor X i).map y ≫ β.hom.app E := by
    rw [hx]
    exact β.hom_inv_id_app_assoc _ _
  have hmap : x.map = y.map := by
    have h₁ : (β.hom.app E').map ≫ x.map = y.map ≫ (β.hom.app E).map :=
      congrArg BunPoint.Hom.map hxy
    rw [(hβ _).1, (hβ _).1] at h₁
    exact (Category.id_comp _).symm.trans (h₁.trans (Category.comp_id _))
  obtain ⟨n, ⟨-, hn⟩, -⟩ := existsUnique_map_of_induced hP hβ x y hmap hxy
  have : IsIso n := isIso_of_map n (by
    rw [show n.map = y.map from congrArg BunPoint.Hom.map hn]
    exact inferInstanceAs (IsIso ((BunPoint.toAlgebra X B').map y)))
  exact ⟨asIso n⟩

end MainEquivalence

end
