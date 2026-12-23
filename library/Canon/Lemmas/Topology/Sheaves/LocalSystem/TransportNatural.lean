import Canon.Lemmas.FundamentalGroup.LocalNaturality
import Canon.Lemmas.Topology.Sheaves.LocalSystem.Transport

/-!
# Maps of sheaves respect the parallel transport

Maps from a locally constant sheaf commute with parallel transports, so the parallel transport of
a locally constant sheaf is unique.

## Main results

* `TopCat.Sheaf.Transport.map_stalkMap`: naturality.
* `TopCat.Sheaf.IsLocallyConstant.subsingleton_transport`: uniqueness.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Topology

noncomputable section

namespace TopCat.Sheaf

variable {K : Type u} [CommRing K] {X : TopCat.{u}} {F G : X.Sheaf (ModuleCat.{u} K)}

/-- A parallel transport as a functor on the fundamental groupoid. -/
def Transport.functor (T : F.Transport) : FundamentalGroupoid X ⥤ ModuleCat.{u} K where
  obj x := F.presheaf.stalk x.as
  map f := ModuleCat.ofHom (T.map f)
  map_id x := ModuleCat.hom_ext (T.map_refl x.as)
  map_comp f g := ModuleCat.hom_ext (T.map_trans f g)

/-- **Maps from a locally constant sheaf respect the parallel transports.** -/
theorem Transport.map_stalkMap (T : F.Transport) (T' : G.Transport) (hF : F.IsLocallyConstant)
    (f : F ⟶ G) {x y : X} (p : Path.Homotopic.Quotient x y) (a : F.presheaf.stalk x) :
    T'.map p (((Presheaf.stalkFunctor _ x).map f.hom).hom a) =
      ((Presheaf.stalkFunctor _ y).map f.hom).hom (T.map p a) := by
  have h := FundamentalGroupoid.naturality_of_local T.functor T'.functor
    (fun x ↦ (Presheaf.stalkFunctor (ModuleCat.{u} K) x).map f.hom) (fun x ↦ ?_)
    (p := ⟨x⟩) (q := ⟨y⟩) p
  · exact congrArg (fun g ↦ ModuleCat.Hom.hom g a) h.symm
  · obtain ⟨U, hx, hU⟩ := hF x
    obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
    refine ⟨U, U.isOpen.mem_nhds hx, fun {y z} γ hγ ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)⟩
    have hy : y ∈ U := by simpa using hγ 0
    have hz : z ∈ U := by simpa using hγ 1
    obtain ⟨a, rfl⟩ := (φ.equiv y hy).surjective s
    have e₁ := T.map_germ U (φ.sec a) hy hz γ hγ
    have e₂ := T'.map_germ U (f.hom.app (op U) (φ.sec a)) hy hz γ hγ
    have e₃ := Presheaf.stalkFunctor_map_germ_apply U y hy f.hom (φ.sec a)
    have e₄ := Presheaf.stalkFunctor_map_germ_apply U z hz f.hom (φ.sec a)
    exact ((congrArg _ e₁).trans e₄).trans (e₂.symm.trans (congrArg _ e₃.symm))

/-- **The parallel transport of a locally constant sheaf is unique.** -/
theorem IsLocallyConstant.subsingleton_transport (hF : F.IsLocallyConstant) :
    Subsingleton F.Transport := by
  refine ⟨fun T T' ↦ ?_⟩
  have h : ∀ {x y : X} (q : Path.Homotopic.Quotient x y), T.map q = T'.map q := fun {x y} q ↦
    LinearMap.ext fun s ↦ by
      have h := (T.map_stalkMap T' hF (𝟙 F) q s).symm
      have e : (𝟙 F : F ⟶ F).hom = 𝟙 F.presheaf := rfl
      rw [e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
      exact h
  cases T
  cases T'
  simp only [Transport.mk.injEq]
  funext x y q
  exact h q

end TopCat.Sheaf
