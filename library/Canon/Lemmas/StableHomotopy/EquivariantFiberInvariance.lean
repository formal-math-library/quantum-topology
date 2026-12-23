import Canon.Lemmas.StableHomotopy.EquivariantFiberExact
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Canon.Lemmas.StableHomotopy.SignLoopAdditive

/-!
# The equivariant homotopy fibre is well defined on the homotopy category

Two equivariant maps of naive `G`-spectra that are isomorphic as arrows of the Borel homotopy
category have isomorphic homotopy fibres there. The isomorphism of the fibres is not canonical.
This is the equivariant form of `SequentialSpectrum.nonempty_iso_fiber_of_iso`.

## Main results

* `GSpectrum.nonempty_iso_fiber_of_iso`: the homotopy fibre depends on the arrow of the homotopy
  category only.
* `GSpectrum.nonempty_iso_suspension`: isomorphic spectra have isomorphic suspensions.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] {X Y X' Y' : GSpectrum.{u} G}

/-- The equivariant map of homotopy fibres given by a commutative square. -/
def fiberMap {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    fiber f ⟶ fiber f' :=
  ⟨SequentialSpectrum.fiberMap a.hom b.hom (congrArg Hom.hom h), fun n g q =>
    ContinuousMap.MappingFiber.ext (a.hom_act n g q.1.1) fun r => b.hom_act n g (q.1.2 r)⟩

/-- A commutative square whose two sides are Borel weak equivalences gives an isomorphism of the
homotopy fibres. -/
theorem nonempty_iso_fiber_of_square {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (ha : borelWeakEquivalences G a) (hb : borelWeakEquivalences G b) :
    Nonempty ((toBorelHomotopyCategory G).obj (fiber f) ≅
      (toBorelHomotopyCategory G).obj (fiber f')) :=
  ⟨Localization.isoOfHom (toBorelHomotopyCategory G) (borelWeakEquivalences G) (fiberMap a b h)
    (SequentialSpectrum.weakEquivalences_fiberMap a.hom b.hom (congrArg Hom.hom h) ha hb)⟩

/-- The homotopy fibre does not change when a Borel weak equivalence is put before the map. -/
theorem nonempty_iso_fiber_precomp (t : X' ⟶ X) (ht : borelWeakEquivalences G t) (f : X ⟶ Y) :
    Nonempty ((toBorelHomotopyCategory G).obj (fiber (t ≫ f)) ≅
      (toBorelHomotopyCategory G).obj (fiber f)) :=
  nonempty_iso_fiber_of_square t (𝟙 Y) (Category.comp_id _) ht
    ((borelWeakEquivalences G).id_mem Y)

/-- The homotopy fibre does not change when a Borel weak equivalence is put after the map. -/
theorem nonempty_iso_fiber_postcomp (f : X ⟶ Y) (v : Y ⟶ Y') (hv : borelWeakEquivalences G v) :
    Nonempty ((toBorelHomotopyCategory G).obj (fiber f) ≅
      (toBorelHomotopyCategory G).obj (fiber (f ≫ v))) :=
  nonempty_iso_fiber_of_square (𝟙 X) v (Category.id_comp _).symm
    ((borelWeakEquivalences G).id_mem X) hv

/-- The two ends of an equivariant homotopy have isomorphic homotopy fibres. -/
theorem nonempty_iso_fiber_pathEval (H : X ⟶ Y.pathSpectrum) (s t : I) :
    Nonempty ((toBorelHomotopyCategory G).obj (fiber (H ≫ Y.pathEval s)) ≅
      (toBorelHomotopyCategory G).obj (fiber (H ≫ Y.pathEval t))) := by
  obtain ⟨e₀⟩ := nonempty_iso_fiber_postcomp H (Y.pathEval s) (borelWeakEquivalences_pathEval Y s)
  obtain ⟨e₁⟩ := nonempty_iso_fiber_postcomp H (Y.pathEval t) (borelWeakEquivalences_pathEval Y t)
  exact ⟨e₀.symm ≪≫ e₁⟩

namespace Roof

variable {R : GSpectrum.{u} G}

/-- Roofs with the same morphism in the homotopy category have second maps with isomorphic
homotopy fibres. -/
theorem nonempty_iso_fiber_of_toHom_eq {ρ ξ : Roof R Y} (h : ρ.toHom = ξ.toHom) :
    Nonempty ((toBorelHomotopyCategory G).obj (fiber ρ.fwd) ≅
      (toBorelHomotopyCategory G).obj (fiber ξ.fwd)) := by
  refine (iff_of_toHom_eq (P := fun ρ' : Roof R Y =>
    Nonempty ((toBorelHomotopyCategory G).obj (fiber ρ'.fwd) ≅
      (toBorelHomotopyCategory G).obj (fiber ξ.fwd))) (fun ρ₁ ρ₂ hs => ?_) h).2 ⟨Iso.refl _⟩
  obtain ⟨e⟩ : Nonempty ((toBorelHomotopyCategory G).obj (fiber ρ₁.fwd) ≅
      (toBorelHomotopyCategory G).obj (fiber ρ₂.fwd)) := by
    cases hs with
    | refine w hw p t ht => exact (nonempty_iso_fiber_precomp t ht p).map Iso.symm
    | homotopy w hw H => exact nonempty_iso_fiber_pathEval H 0 1
  exact ⟨fun ⟨i⟩ => ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ => ⟨e ≪≫ i⟩⟩

/-- The second map of a roof whose morphism is invertible is a Borel weak equivalence. -/
theorem borelWeakEquivalences_fwd (ρ : Roof R Y) [IsIso ρ.toHom] :
    borelWeakEquivalences G ρ.fwd := by
  have : IsIso ((toBorelHomotopyCategory G).map ρ.back) :=
    (borelWeakEquivalences G).Q_inverts _ ρ.back_mem
  have : IsIso ((toBorelHomotopyCategory G).map ρ.fwd) := by
    rw [← map_back_comp_toHom]
    infer_instance
  exact (SequentialSpectrum.weakEquivalences_iff_isIso _).2
    (inferInstanceAs (IsIso (hoForget.map ((toBorelHomotopyCategory G).map ρ.fwd))))

end Roof

/-- Isomorphic naive `G`-spectra of the homotopy category have isomorphic suspensions. -/
theorem nonempty_iso_suspension [LocallyCompactSpace G]
    (a : (toBorelHomotopyCategory G).obj X ≅ (toBorelHomotopyCategory G).obj Y) :
    Nonempty ((toBorelHomotopyCategory G).obj X.suspension ≅
      (toBorelHomotopyCategory G).obj Y.suspension) := by
  obtain ⟨α, hα⟩ := Roof.exists_toHom_eq a.hom
  have : IsIso α.toHom := hα ▸ inferInstance
  exact ⟨(Localization.isoOfHom (toBorelHomotopyCategory G) (borelWeakEquivalences G)
      (suspensionMap α.back)
      (SequentialSpectrum.weakEquivalences_suspensionMap _ α.back_mem)).symm ≪≫
    Localization.isoOfHom (toBorelHomotopyCategory G) (borelWeakEquivalences G)
      (suspensionMap α.fwd)
      (SequentialSpectrum.weakEquivalences_suspensionMap _ α.borelWeakEquivalences_fwd)⟩

/-- The homotopy fibre is well defined on the homotopy category: equivariant maps that are
isomorphic as arrows of it have isomorphic homotopy fibres. -/
theorem nonempty_iso_fiber_of_iso (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : (toBorelHomotopyCategory G).obj X ≅ (toBorelHomotopyCategory G).obj X')
    (b : (toBorelHomotopyCategory G).obj Y ≅ (toBorelHomotopyCategory G).obj Y')
    (h : (toBorelHomotopyCategory G).map f ≫ b.hom =
      a.hom ≫ (toBorelHomotopyCategory G).map f') :
    Nonempty ((toBorelHomotopyCategory G).obj (fiber f) ≅
      (toBorelHomotopyCategory G).obj (fiber f')) := by
  obtain ⟨β, hβ⟩ := Roof.exists_toHom_eq b.hom
  obtain ⟨α, hα⟩ := Roof.exists_toHom_eq a.hom
  have : IsIso β.toHom := hβ ▸ inferInstance
  have : IsIso α.toHom := hα ▸ inferInstance
  -- the roof of `f` followed by `b`, through the homotopy pullback of `f` along the roof of `b`
  have hs := borelWeakEquivalences_homotopyPullbackSnd β.back f β.back_mem
  let ρ₁ : Roof X Y' := ⟨homotopyPullback β.back f, homotopyPullbackSnd β.back f, hs,
    homotopyPullbackFst β.back f ≫ β.fwd⟩
  have hρ₁ : ρ₁.toHom = (toBorelHomotopyCategory G).map f ≫ b.hom := by
    refine (Roof.toHom_eq_iff ρ₁ _).2 ?_
    have h0 := congrArg (toBorelHomotopyCategory G).map
      (homotopyPullbackPath_pathEval_zero β.back f)
    have h1 := congrArg (toBorelHomotopyCategory G).map
      (homotopyPullbackPath_pathEval_one β.back f)
    rw [Functor.map_comp] at h0 h1
    rw [Y.map_pathEval_eq _ (borelWeakEquivalences G).Q_inverts 0 1, h1] at h0
    show (toBorelHomotopyCategory G).map (homotopyPullbackFst β.back f ≫ β.fwd) =
      (toBorelHomotopyCategory G).map (homotopyPullbackSnd β.back f) ≫
        (toBorelHomotopyCategory G).map f ≫ b.hom
    rw [← Category.assoc, ← Functor.map_comp, h0, Functor.map_comp, Functor.map_comp,
      Category.assoc, ← hβ, Roof.map_back_comp_toHom]
  -- the homotopy fibre of the second map of this roof is that of `f`
  obtain ⟨i₁⟩ := nonempty_iso_fiber_postcomp (homotopyPullbackFst β.back f) β.fwd
    β.borelWeakEquivalences_fwd
  obtain ⟨i₂⟩ := nonempty_iso_fiber_postcomp (homotopyPullbackFst β.back f) β.back β.back_mem
  obtain ⟨i₃⟩ := nonempty_iso_fiber_pathEval (homotopyPullbackPath β.back f) 0 1
  obtain ⟨i₄⟩ := nonempty_iso_fiber_precomp (homotopyPullbackSnd β.back f) hs f
  rw [homotopyPullbackPath_pathEval_zero, homotopyPullbackPath_pathEval_one] at i₃
  -- the roof of `a` followed by `f'`
  have hρ₂ : (α.comp f').toHom = a.hom ≫ (toBorelHomotopyCategory G).map f' := by
    rw [← Roof.toHom_comp_map, hα]
  obtain ⟨e₂⟩ := nonempty_iso_fiber_precomp α.fwd α.borelWeakEquivalences_fwd f'
  obtain ⟨e⟩ := Roof.nonempty_iso_fiber_of_toHom_eq (hρ₁.trans (h.trans hρ₂.symm))
  exact ⟨i₄.symm ≪≫ i₃.symm ≪≫ i₂.symm ≪≫ i₁ ≪≫ e ≪≫ e₂⟩

end GSpectrum
