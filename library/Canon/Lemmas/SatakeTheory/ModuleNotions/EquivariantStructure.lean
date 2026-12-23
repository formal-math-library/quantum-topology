import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Canon.Lemmas.SatakeTheory.ModuleNotions.Cocycle
import Canon.Lemmas.SatakeTheory.ModuleNotions.ProductProjection
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Equivariant D-modules for a connected group

An equivariant structure on a D-module `M` on `X`, for an action of `G`, identifies the inverse
images of `M` along the action and the projection `G × X → X`, with a unit and a cocycle law. For a
connected linear algebraic group acting on a smooth scheme this is a property of `M`: there is an
equivariant structure if and only if the two inverse images are isomorphic.

## Main definitions

* `SatakeTheory.EquivariantStructure`: the identification with its laws.

## Main results

* `SatakeTheory.isInvariantAlong_iff_nonempty_equivariantStructure`: invariant D-modules are those
  with an equivariant structure.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory

section Definition

variable {k : Type u} [CommRing k] (G : Over (Spec (CommRingCat.of k))) [MonObj G]
  {X : Over (Spec (CommRingCat.of k))} [ModObj G X]

/-- An equivariant structure on a D-module `M` on `X` for an action of `G`: universal maps from `M`
into one D-module on `G × X`, over the action and over the projection, which identify the two
inverse images of `M`. At the unit of `G` the identification is the identity of `M`, and on
`G × G × X` the inverse images of `M` at `ghx`, `hx` and `x` are identified consistently. -/
structure EquivariantStructure (M : SheafOfModules.{u} (differentialOperatorSheaf X)) where
  /-- The inverse image of `M` on `G × X`. -/
  module : SheafOfModules.{u} (differentialOperatorSheaf (G ⊗ X))
  /-- The module as inverse image along the action. -/
  action : DModuleMap γ[G, X] M module
  /-- The module as inverse image along the projection. -/
  projection : DModuleMap (snd G X) M module
  isUniversal_action : action.IsUniversal
  isUniversal_projection : projection.IsUniversal
  /-- The identification is the identity at the unit. -/
  unit : ∃ e : DModuleMap ((λ_ X).inv ≫ η[G] ▷ X) module M,
    SchemeModule.homMk action ≫ SchemeModule.homMk e = 𝟙 _ ∧
      SchemeModule.homMk projection ≫ SchemeModule.homMk e = 𝟙 _
  /-- The identifications over `(h, x)`, `(gh, x)` and `(g, hx)` agree. -/
  cocycle : ∃ (L : SheafOfModules.{u} (differentialOperatorSheaf (G ⊗ G ⊗ X)))
    (r : DModuleMap (snd G (G ⊗ X)) module L)
    (m : DModuleMap ((α_ G G X).inv ≫ μ[G] ▷ X) module L)
    (q : DModuleMap (G ◁ γ[G, X]) module L),
    (r.IsUniversal ∧ m.IsUniversal ∧ q.IsUniversal) ∧
      SchemeModule.homMk projection ≫ SchemeModule.homMk m =
        SchemeModule.homMk projection ≫ SchemeModule.homMk r ∧
      SchemeModule.homMk projection ≫ SchemeModule.homMk q =
        SchemeModule.homMk action ≫ SchemeModule.homMk r ∧
      SchemeModule.homMk action ≫ SchemeModule.homMk m =
        SchemeModule.homMk action ≫ SchemeModule.homMk q

end Definition

variable {k : Type u} [Field k] {G X : Over (Spec (CommRingCat.of k))}

/-- A product of smooth schemes is smooth. -/
theorem smooth_tensor_hom [Smooth G.hom] [Smooth X.hom] : Smooth (G ⊗ X).hom :=
  inferInstanceAs (Smooth (Limits.pullback.fst G.hom X.hom ≫ G.hom))

variable [IsAffine G.left]

/-- A section of the projection from a product with an affine scheme is a closed immersion. -/
theorem isClosedImmersion_of_comp_snd {s : X ⟶ G ⊗ X} (h : s ≫ snd G X = 𝟙 X) :
    IsClosedImmersion s.left := by
  have : IsSeparated (snd G X).left :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd G.hom X.hom))
  have : IsClosedImmersion (s.left ≫ (snd G X).left) := by
    rw [← Over.comp_left, h]
    exact inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  exact .of_comp _ (snd G X).left

variable [CharZero k] [Smooth G.hom] [ConnectedSpace G.left] [Smooth X.hom] [MonObj G]

variable (G X) in
/-- Submodules of inverse images along the projection of a product with a connected linear
algebraic group come from the base. -/
theorem generatesSubmodulesFromBase_snd : GeneratesSubmodulesFromBase (snd G X) :=
  haveI : Smooth (G ⊗ X).hom := smooth_tensor_hom
  haveI := LocallyOfFiniteType.isLocallyNoetherian G.hom
  haveI := Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth G.hom)
  generatesSubmodulesFromBase_of_isPullback (q := fst G X) (IsPullback.of_hasPullback _ _) η[G]

variable [ModObj G X] {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **For a connected linear algebraic group being equivariant is a property**: a D-module has an
equivariant structure if its inverse images along the action and the projection agree. -/
theorem isInvariantAlong_iff_nonempty_equivariantStructure (hM : isQuasicoherentDModule X M) :
    IsInvariantAlong γ[G, X] (snd G X) M ↔ Nonempty (EquivariantStructure G M) := by
  refine ⟨fun ⟨N, φ, ψ, hφ, hψ⟩ => ?_, fun ⟨E⟩ =>
    ⟨E.module, E.action, E.projection, E.isUniversal_action, E.isUniversal_projection⟩⟩
  have : Smooth (G ⊗ X).hom := smooth_tensor_hom
  have : Smooth (G ⊗ G ⊗ X).hom := smooth_tensor_hom
  let s : X ⟶ G ⊗ X := (λ_ X).inv ≫ η[G] ▷ X
  have hs : s ≫ snd G X = 𝟙 X := by simp [s]
  have hsa : s ≫ γ[G, X] = 𝟙 X := by simp [s]
  let t : G ⊗ X ⟶ G ⊗ G ⊗ X := (λ_ (G ⊗ X)).inv ≫ η[G] ▷ (G ⊗ X)
  have ht : t ≫ snd G (G ⊗ X) = 𝟙 (G ⊗ X) := by
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  have htm : t ≫ (α_ G G X).inv ≫ μ[G] ▷ X = 𝟙 (G ⊗ X) := by simp [t, ← comp_whiskerRight]
  have htq : t ≫ G ◁ γ[G, X] = γ[G, X] ≫ s := by
    rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
    rfl
  have := isClosedImmersion_of_comp_snd hs
  have := isClosedImmersion_of_comp_snd ht
  obtain ⟨⟨_, φ'⟩, ⟨_, e⟩, hφ', rfl, rfl, h₁, h₂⟩ := SchemeModule.exists_normalised hM
    (f := SchemeModule.homMk φ) (p := SchemeModule.homMk ψ) hφ hψ hsa hs
  obtain ⟨L, ⟨_, r⟩, ⟨_, m⟩, ⟨_, q⟩, ⟨rfl, hr⟩, ⟨rfl, hm⟩, ⟨rfl, hq⟩, h⟩ :=
    SchemeModule.exists_cocycle hM hφ' hψ h₁ h₂ (generatesSubmodulesFromBase_snd G X)
      (generatesSubmodulesFromBase_snd G (G ⊗ X)) (t := t) (m := (α_ G G X).inv ≫ μ[G] ▷ X)
      (q := G ◁ γ[G, X]) ht ((congrArg (s ≫ ·) htm).trans (Category.comp_id s))
      ((congrArg (s ≫ ·) htq).trans ((reassoc_of% hsa) s)) (by simp) (by simp) (by simp)
  exact ⟨⟨N, φ', ψ, hφ', hψ, ⟨e, h₁, h₂⟩, L, r, m, q, ⟨hr, hm, hq⟩, h⟩⟩

/-- **Every map of D-modules is equivariant**: it commutes with the identifications of the inverse
images. In particular an equivariant structure is unique up to a unique isomorphism. -/
theorem EquivariantStructure.existsUnique_map (hM : isQuasicoherentDModule X M)
    (hM' : isQuasicoherentDModule X M') (E : EquivariantStructure G M)
    (E' : EquivariantStructure G M') (h : M ⟶ M') :
    ∃! g : E.module ⟶ E'.module,
      DModuleMap.postHom E.action g = DModuleMap.preHom h E'.action ∧
        DModuleMap.postHom E.projection g = DModuleMap.preHom h E'.projection := by
  have : Smooth (G ⊗ X).hom := smooth_tensor_hom
  obtain ⟨e, he₁, he₂⟩ := E.unit
  obtain ⟨e', he₁', he₂'⟩ := E'.unit
  obtain ⟨g, hg, hgu⟩ := E.isUniversal_projection _ (DModuleMap.preHom h E'.projection)
  have := isClosedImmersion_of_comp_snd (s := (λ_ X).inv ≫ η[G] ▷ X) (by simp)
  have hg' : DModuleMap.postHom E.projection g = DModuleMap.preHom h E'.projection :=
    DModuleMap.ext (funext fun U => AddMonoidHom.ext (hg U))
  have key := SchemeModule.comp_eq_of_normalised hM hM' E.isUniversal_action
    E.isUniversal_projection E'.isUniversal_projection (generatesSubmodulesFromBase_snd G X) he₁ he₂
    he₁' he₂' (h := SchemeModule.homMk (DModuleMap.ofHom h)) rfl
    (g := SchemeModule.homMk (DModuleMap.ofHom g)) rfl (congrArg SchemeModule.homMk hg')
  refine ⟨g, ⟨eq_of_heq (SchemeModule.Hom.mk.inj key).2, hg'⟩, fun g' hg'' => hgu g' fun U m => ?_⟩
  exact DFunLike.congr_fun (congrFun (congrArg DModuleMap.app hg''.2) U) m

end SatakeTheory

end
