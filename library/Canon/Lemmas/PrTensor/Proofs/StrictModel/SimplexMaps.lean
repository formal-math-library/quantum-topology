import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram

/-!
# Maps out of simplices in two universes

A natural family of functions between simplicial sets of two universes acts on the simplicial sets
of maps out of a simplex and keeps equivalences.  It factors through every injective map whose image
contains its values.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.UHom.maps`: the family on maps out of a simplex.
* `BraidedDualizability.BrTensModel.Small.UHom.isEquivalenceEdge_app`: equivalences are kept.
* `BraidedDualizability.BrTensModel.Small.UTrans.exists_lift`: natural families with values in a
  part of a diagram factor through this part.
-/

universe a b v u

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed

namespace BraidedDualizability.BrTensModel.Small

namespace UHom

variable {X X' : SSet.{a}} {Y Y' : SSet.{b}}

/-- The family on the simplicial sets of maps out of a simplex.  On path spaces, the maps out of the
`1`-simplex, it is `UHom.paths`. -/
noncomputable def maps (S : UHom X Y) (n : SimplexCategory) :
    UHom ((ihom (SSet.stdSimplex.obj n)).obj X) ((ihom (SSet.stdSimplex.obj n)).obj Y) where
  app m x := SSet.yonedaEquiv (curry (((simplex n).tensor (simplex m.unop)).conj S
    (uncurry (SSet.yonedaEquiv.symm x))))
  naturality {m m'} g x := by
    obtain ⟨m⟩ := m
    obtain ⟨m'⟩ := m'
    obtain ⟨g, rfl⟩ : ∃ g' : m' ⟶ m, g'.op = g := ⟨g.unop, rfl⟩
    rw [← SSet.yonedaEquiv_symm_naturality_left, uncurry_natural_left,
      SSet.yonedaEquiv_naturality, ← curry_natural_left]
    refine congrArg (fun φ => SSet.yonedaEquiv (curry φ)) ?_
    exact (comp_conj (fun _ _ => rfl) _ _).symm

/-- On families of maps over a simplex the induced family is transport. -/
theorem maps_app_yonedaEquiv (S : UHom X Y) (n m : SimplexCategory)
    (R : SSet.stdSimplex.obj m ⟶ (ihom (SSet.stdSimplex.obj n)).obj X) :
    (S.maps n).app (op m) (SSet.yonedaEquiv R) =
      SSet.yonedaEquiv (curry (((simplex n).tensor (simplex m)).conj S (uncurry R))) := by
  change SSet.yonedaEquiv (curry (((simplex n).tensor (simplex m)).conj S
    (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv R))))) = _
  rw [Equiv.symm_apply_apply]

/-- On single maps the induced family is transport. -/
theorem maps_app_ihomVertex (S : UHom X Y) (n : SimplexCategory)
    (φ : SSet.stdSimplex.obj n ⟶ X) :
    (S.maps n).app (op ⦋0⦌) (Canon.ihomVertex φ) = Canon.ihomVertex ((simplex n).conj S φ) := by
  rw [Canon.ihomVertex, maps_app_yonedaEquiv, uncurry_curry]
  exact congrArg (fun ψ => SSet.yonedaEquiv (curry ψ)) (comp_conj (fun _ _ => rfl) _ _).symm

/-- Commuting squares induce commuting squares of maps out of a simplex. -/
theorem Commutes.maps {S : UHom X Y} {T : UHom X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) (n : SimplexCategory) :
    (S.maps n).Commutes (T.maps n) ((ihom _).map f) ((ihom _).map g) := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [maps_app_yonedaEquiv, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    maps_app_yonedaEquiv, uncurry_natural_right, ← curry_natural_right, conj_comp _ h]

/-- The families on maps out of simplices commute with restriction along a map of simplices. -/
theorem commutes_pre (S : UHom X Y) {n n' : SimplexCategory} (g : n' ⟶ n) :
    (S.maps n).Commutes (S.maps n') ((MonoidalClosed.pre (SSet.stdSimplex.map g)).app X)
      ((MonoidalClosed.pre (SSet.stdSimplex.map g)).app Y) := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [maps_app_yonedaEquiv, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    maps_app_yonedaEquiv, uncurry_pre_app, curry_pre_app]
  exact congrArg (fun φ => SSet.yonedaEquiv (curry φ)) (comp_conj (fun _ _ => rfl) _ _).symm

/-- Families carry equivalences to equivalences. -/
theorem isEquivalenceEdge_app (S : UHom X Y) {e : X _⦋1⦌}
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (S.app _ e)) := by
  obtain ⟨I⟩ := he
  have δ {m : ℕ} (i : Fin (m + 2)) (x : X _⦋m + 1⦌) : Y.δ i (S.app _ x) = S.app _ (X.δ i x) :=
    (S.naturality _ x).symm
  have σ (x : X _⦋0⦌) : Y.σ 0 (S.app _ x) = S.app _ (X.σ 0 x) := (S.naturality _ x).symm
  refine ⟨{ inv := .mk (S.app _ I.inv.edge) ?_ ?_
            homInvId := .mk (S.app _ I.homInvId.simplex) ?_ ?_ ?_
            invHomId := .mk (S.app _ I.invHomId.simplex) ?_ ?_ ?_ }⟩
  · rw [δ, δ, I.inv.src_eq]
  · rw [δ, δ, I.inv.tgt_eq]
  · rw [δ, I.homInvId.d₂]
    rfl
  · rw [δ, I.homInvId.d₀]
    rfl
  · rw [δ, I.homInvId.d₁, SSet.Edge.id_edge, SSet.Edge.id_edge, δ, σ]
  · rw [δ, I.invHomId.d₂]
    rfl
  · rw [δ, I.invHomId.d₀]
    rfl
  · rw [δ, I.invHomId.d₁, SSet.Edge.id_edge, SSet.Edge.id_edge, δ, σ]

/-- A family with values in the image of an injective map factors through it. -/
theorem exists_lift {Z : SSet.{b}} (S : UHom X Y) (j : Z ⟶ Y) [Mono j]
    (h : ∀ m x, S.app m x ∈ (SSet.Subcomplex.range j).obj m) :
    ∃ T : UHom X Z, ∀ m x, j.app m (T.app m x) = S.app m x := by
  choose f hf using h
  refine ⟨⟨fun m x => f m x, fun {m m'} g x => ?_⟩, hf⟩
  have : Mono (j.app m') := inferInstance
  refine (mono_iff_injective (j.app m')).1 this ?_
  rw [hf, S.naturality, ← hf, NatTrans.naturality_apply]

end UHom

/-- A natural family with values in the image of an injective map of diagrams factors through it. -/
theorem UTrans.exists_lift {J : Type u} [Category.{v} J] {F : J ⥤ SSet.{a}} {G H : J ⥤ SSet.{b}}
    (S : UTrans F G) (j : H ⟶ G) (hj : ∀ p, Mono (j.app p))
    (h : ∀ p m x, (S.app p).app m x ∈ (SSet.Subcomplex.range (j.app p)).obj m) :
    ∃ T : UTrans F H, ∀ p m x, (j.app p).app m ((T.app p).app m x) = (S.app p).app m x := by
  choose T hT using fun p => (S.app p).exists_lift (j.app p) (h p)
  refine ⟨⟨T, fun {p q} φ m x => ?_⟩, hT⟩
  have : Mono ((j.app q).app m) := inferInstance
  refine (mono_iff_injective _).1 this ?_
  rw [hT, S.natural φ, ← hT]
  exact (congrArg (fun ψ => ψ.app m ((T p).app m x)) (j.naturality φ)).symm

end BraidedDualizability.BrTensModel.Small
