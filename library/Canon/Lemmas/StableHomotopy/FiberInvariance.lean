import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.Fractions
import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor

/-!
# The homotopy fibre is well defined on the homotopy category

The homotopy fibre of a map of spectra depends, up to isomorphism in the homotopy category
`ho S`, only on the isomorphism class of the morphism of `ho S` that the map gives: if two maps
of spectra `f : X → Y` and `f' : X' → Y'` fit into a square of `ho S` whose other two sides are
isomorphisms, then their homotopy fibres are isomorphic in `ho S`.  The isomorphism of the
fibres is not canonical.

The proof writes the morphisms of `ho S` as roofs (`Canon.Lemmas.StableHomotopy.Fractions`):
the isomorphism class of the homotopy fibre of the second map of a roof is not changed by the
two moves between roofs, so it depends only on the morphism of the roof.

## Main results

* `SequentialSpectrum.Roof.nonempty_iso_fiber_of_toHom_eq`: roofs with the same morphism in
  `ho S` have second maps with isomorphic homotopy fibres.
* `SequentialSpectrum.nonempty_iso_fiber_of_iso`: maps of spectra that are isomorphic as arrows
  of `ho S` have isomorphic homotopy fibres.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

variable {X Y X' Y' : SequentialSpectrum.{u}}

/-- A commutative square of maps of spectra whose two sides are weak equivalences gives an
isomorphism of the homotopy fibres in the homotopy category. -/
theorem nonempty_iso_fiber_of_square {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (ha : weakEquivalences a) (hb : weakEquivalences b) :
    Nonempty (toHomotopyCategory.obj (fiber f) ≅ toHomotopyCategory.obj (fiber f')) :=
  have : IsIso (toHomotopyCategory.map (fiberMap a b h)) :=
    weakEquivalences.Q_inverts _ (weakEquivalences_fiberMap a b h ha hb)
  ⟨asIso (toHomotopyCategory.map (fiberMap a b h))⟩

/-- Composing a map of spectra with a weak equivalence into its source does not change the
homotopy fibre, up to isomorphism in the homotopy category. -/
theorem nonempty_iso_fiber_precomp (t : X' ⟶ X) (ht : weakEquivalences t) (f : X ⟶ Y) :
    Nonempty (toHomotopyCategory.obj (fiber (t ≫ f)) ≅ toHomotopyCategory.obj (fiber f)) :=
  nonempty_iso_fiber_of_square t (𝟙 Y) (Category.comp_id _) ht (weakEquivalences.id_mem Y)

/-- Composing a map of spectra with a weak equivalence out of its target does not change the
homotopy fibre, up to isomorphism in the homotopy category. -/
theorem nonempty_iso_fiber_postcomp (f : X ⟶ Y) (v : Y ⟶ Y') (hv : weakEquivalences v) :
    Nonempty (toHomotopyCategory.obj (fiber f) ≅ toHomotopyCategory.obj (fiber (f ≫ v))) :=
  nonempty_iso_fiber_of_square (𝟙 X) v (Category.id_comp _).symm (weakEquivalences.id_mem X) hv

/-- The two ends of a homotopy of maps of spectra have isomorphic homotopy fibres in the
homotopy category. -/
theorem nonempty_iso_fiber_pathEval (H : X ⟶ Y.pathSpectrum) (s t : I) :
    Nonempty (toHomotopyCategory.obj (fiber (H ≫ Y.pathEval s)) ≅
      toHomotopyCategory.obj (fiber (H ≫ Y.pathEval t))) := by
  obtain ⟨e₀⟩ := nonempty_iso_fiber_postcomp H (Y.pathEval s) (weakEquivalences_pathEval Y s)
  obtain ⟨e₁⟩ := nonempty_iso_fiber_postcomp H (Y.pathEval t) (weakEquivalences_pathEval Y t)
  exact ⟨e₀.symm ≪≫ e₁⟩

namespace Roof

variable {R : SequentialSpectrum.{u}}

/-- Roofs that differ by a move have second maps with isomorphic homotopy fibres. -/
theorem nonempty_iso_fiber_of_step {ρ ξ : Roof R Y} (h : Step ρ ξ) :
    Nonempty (toHomotopyCategory.obj (fiber ρ.fwd) ≅ toHomotopyCategory.obj (fiber ξ.fwd)) := by
  cases h with
  | refine w hw p t ht =>
    obtain ⟨e⟩ := nonempty_iso_fiber_precomp t ht p
    exact ⟨e.symm⟩
  | homotopy w hw H => exact nonempty_iso_fiber_pathEval H 0 1

/-- Roofs with the same morphism in the homotopy category have second maps with isomorphic
homotopy fibres. -/
theorem nonempty_iso_fiber_of_toHom_eq {ρ ξ : Roof R Y} (h : ρ.toHom = ξ.toHom) :
    Nonempty (toHomotopyCategory.obj (fiber ρ.fwd) ≅ toHomotopyCategory.obj (fiber ξ.fwd)) :=
  (iff_of_toHom_eq (P := fun ρ' : Roof R Y =>
      Nonempty (toHomotopyCategory.obj (fiber ρ'.fwd) ≅ toHomotopyCategory.obj (fiber ξ.fwd)))
    (fun ρ₁ ρ₂ hs => by
      obtain ⟨e⟩ := nonempty_iso_fiber_of_step hs
      exact ⟨fun ⟨i⟩ => ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ => ⟨e ≪≫ i⟩⟩) h).2 ⟨Iso.refl _⟩

/-- The morphism of a roof followed by a map of the target is the morphism of the roof followed
by the image of the map. -/
theorem toHom_comp (ρ : Roof R Y) (φ : Y ⟶ Y') :
    (ρ.comp φ).toHom = ρ.toHom ≫ toHomotopyCategory.map φ :=
  ((Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm)).symm

/-- The second map of a roof whose morphism is invertible is a weak equivalence. -/
theorem weakEquivalences_fwd (ρ : Roof R Y) [IsIso ρ.toHom] : weakEquivalences ρ.fwd := by
  have : IsIso (toHomotopyCategory.map ρ.back) := weakEquivalences.Q_inverts _ ρ.back_mem
  refine (weakEquivalences_iff_isIso _).2 ?_
  rw [← map_back_comp_toHom]
  infer_instance

end Roof

/-- The homotopy fibre is well defined on the homotopy category: if maps of spectra
`f : X → Y` and `f' : X' → Y'` fit into a commutative square of the homotopy category whose
other two sides `a : X ≅ X'` and `b : Y ≅ Y'` are isomorphisms, then their homotopy fibres are
isomorphic in the homotopy category. -/
theorem nonempty_iso_fiber_of_iso (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : toHomotopyCategory.obj X ≅ toHomotopyCategory.obj X')
    (b : toHomotopyCategory.obj Y ≅ toHomotopyCategory.obj Y')
    (h : toHomotopyCategory.map f ≫ b.hom = a.hom ≫ toHomotopyCategory.map f') :
    Nonempty (toHomotopyCategory.obj (fiber f) ≅ toHomotopyCategory.obj (fiber f')) := by
  obtain ⟨β, hβ⟩ := Roof.exists_toHom_eq b.hom
  obtain ⟨α, hα⟩ := Roof.exists_toHom_eq a.hom
  have : IsIso β.toHom := hβ ▸ inferInstance
  have : IsIso α.toHom := hα ▸ inferInstance
  have hβw := β.weakEquivalences_fwd
  have hαw := α.weakEquivalences_fwd
  -- the roof of `f` followed by `b`, through the homotopy pullback of `f` along the roof of `b`
  have hs : weakEquivalences (homotopyPullbackSnd β.back f) :=
    weakEquivalences_homotopyPullbackSnd f β.back_mem
  let ρ₁ : Roof X Y' := ⟨homotopyPullback β.back f, homotopyPullbackSnd β.back f, hs,
    homotopyPullbackFst β.back f ≫ β.fwd⟩
  have hρ₁ : ρ₁.toHom = toHomotopyCategory.map f ≫ b.hom := by
    refine (Roof.toHom_eq_iff ρ₁ _).2 ?_
    have h0 := congrArg toHomotopyCategory.map (homotopyPullbackPath_pathEval_zero β.back f)
    have h1 := congrArg toHomotopyCategory.map (homotopyPullbackPath_pathEval_one β.back f)
    rw [Functor.map_comp] at h0 h1
    rw [Y.map_pathEval_eq _ weakEquivalences.Q_inverts 0 1, h1] at h0
    show toHomotopyCategory.map (homotopyPullbackFst β.back f ≫ β.fwd) =
      toHomotopyCategory.map (homotopyPullbackSnd β.back f) ≫ toHomotopyCategory.map f ≫ b.hom
    rw [← Category.assoc, ← Functor.map_comp, h0, Functor.map_comp, Functor.map_comp,
      Category.assoc, ← hβ, Roof.map_back_comp_toHom]
  -- the homotopy fibre of the second map of this roof is that of `f`
  obtain ⟨e₁⟩ : Nonempty (toHomotopyCategory.obj (fiber ρ₁.fwd) ≅
      toHomotopyCategory.obj (fiber f)) := by
    obtain ⟨i₁⟩ := nonempty_iso_fiber_postcomp (homotopyPullbackFst β.back f) β.fwd hβw
    obtain ⟨i₂⟩ := nonempty_iso_fiber_postcomp (homotopyPullbackFst β.back f) β.back β.back_mem
    obtain ⟨i₃⟩ := nonempty_iso_fiber_pathEval (homotopyPullbackPath β.back f) 0 1
    obtain ⟨i₄⟩ := nonempty_iso_fiber_precomp (homotopyPullbackSnd β.back f) hs f
    rw [homotopyPullbackPath_pathEval_zero, homotopyPullbackPath_pathEval_one] at i₃
    exact ⟨i₁.symm ≪≫ i₂ ≪≫ i₃ ≪≫ i₄⟩
  -- the roof of `a` followed by `f'`
  have hρ₂ : (α.comp f').toHom = a.hom ≫ toHomotopyCategory.map f' := by
    rw [Roof.toHom_comp, hα]
  obtain ⟨e₂⟩ : Nonempty (toHomotopyCategory.obj (fiber (α.comp f').fwd) ≅
      toHomotopyCategory.obj (fiber f')) := nonempty_iso_fiber_precomp α.fwd hαw f'
  obtain ⟨e⟩ := Roof.nonempty_iso_fiber_of_toHom_eq (hρ₁.trans (h.trans hρ₂.symm))
  exact ⟨e₁.symm ≪≫ e ≪≫ e₂⟩

end SequentialSpectrum
