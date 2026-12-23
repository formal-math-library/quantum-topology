import Canon.Lemmas.StatementNotions.AmpleGenerator.Sections
import Canon.Lemmas.StatementNotions.InducedBundle.BunIso
import Canon.StatementNotions.InducedBundle

/-!
# Extension of the structure group along a homomorphism and its inverse

Extension of the structure group along a homomorphism and then along a left inverse of it is
isomorphic to the identity, and line bundles pull back along this composite to isomorphic ones.

## Main results

* `StatementNotions.exists_iso_inducedBundle_comp`
* `StatementNotions.nonempty_pullbackAlong_comp_iso`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open SchemeTorsor LanglandsTheory.BunPicard

namespace StatementNotions

section Sections

open StackModule Scheme.Modules

/-- A map over an identity that is an isomorphism gives an isomorphism of modules. -/
theorem exists_iso_of_pullback_id {X : Scheme.{u}} {g : X ⟶ X} (hg : 𝟙 X = g) {M M' : X.Modules}
    (φ : (Scheme.Modules.pullback g).obj M' ⟶ M) (hφ : IsIso φ) : ∃ e : M' ≅ M,
      ∀ (U : X.Opens) (hU : U ≤ g ⁻¹ᵁ U) (x : Γ(M', U)),
        e.hom.app U x = φ.app U (pullbackSectionHom g M' hU x) := by
  subst hg
  obtain ⟨i, hi⟩ : ∃ i : M' ≅ (Scheme.Modules.pullback (𝟙 X)).obj M', ∀ (U : X.Opens)
      (hU : U ≤ 𝟙 X ⁻¹ᵁ U) (x : Γ(M', U)), i.inv.app U (pullbackSectionHom (𝟙 X) M' hU x) = x :=
    ⟨((pullbackId X).app M').symm,
      fun U hU x => (pullbackId_hom_pullbackSection M' hU x).trans (res_self x)⟩
  refine ⟨i ≪≫ asIso φ, fun U hU x => ?_⟩
  have h := congr(($(i.inv_hom_id)).app U (pullbackSectionHom (𝟙 X) M' hU x))
  rw [Hom.comp_app, ConcreteCategory.comp_apply, hi U hU] at h
  rw [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, h, asIso_hom]
  rfl

end Sections

variable {B : Scheme.{u}} {C G G' : Over B} [GrpObj G] [GrpObj G'] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] {φ : G ⟶ G'} {ψ : G' ⟶ G} [IsMonHom φ] [IsMonHom ψ]

/-- A torsor maps to the one induced from it along a homomorphism and a left inverse. -/
theorem exists_mapOver_inducedAlong (h : φ ≫ ψ = 𝟙 G) {Y : Over B} (P : SchemeTorsor G Y)
    {f : Y ⟶ Y} (hf : f = 𝟙 Y) : ∃ m : MapOver f P (inducedAlong ψ (inducedAlong φ P)),
      m.hom = toInducedAlong φ P ≫ toInducedAlong ψ (inducedAlong φ P) := by
  have hs : (snd P.tot G ≫ φ) ≫ ψ = snd P.tot G := by rw [Category.assoc, h, Category.comp_id]
  have ha : P.act ≫ toInducedAlong φ P ≫ toInducedAlong ψ (inducedAlong φ P) =
      lift (fst P.tot G ≫ toInducedAlong φ P ≫ toInducedAlong ψ (inducedAlong φ P))
        (snd P.tot G) ≫ (inducedAlong ψ (inducedAlong φ P)).act := by
    rw [reassoc_of% act_toInducedAlong φ P, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, hs, Category.assoc]
  exact ⟨⟨_, isPullback_of_equivariant _ (by simp [hf]) ha, ha⟩, rfl⟩

/-- Extension along a homomorphism and then along a left inverse of it is isomorphic to the identity
over the test schemes. -/
theorem exists_iso_inducedBundle_comp (h : φ ≫ ψ = 𝟙 G) :
    ∃ e : 𝟭 (Bun C G) ≅ inducedBundle C φ ⋙ inducedBundle C ψ,
      ∀ a, Bun.Hom.base (e.hom.app a) = 𝟙 a.base := by
  choose m hm using fun a : Bun C G =>
    exists_mapOver_inducedAlong h a.torsor (whiskerLeft_id C a.base)
  let t (a : Bun C G) : a ⟶ (inducedBundle C φ ⋙ inducedBundle C ψ).obj a := ⟨𝟙 a.base, m a⟩
  have (a : Bun C G) : IsIso (t a) := isIso_of_isIso_base _ (inferInstanceAs (IsIso (𝟙 a.base)))
  let e (a : Bun C G) : a ≅ (inducedBundle C φ ⋙ inducedBundle C ψ).obj a := asIso (t a)
  refine ⟨NatIso.ofComponents e fun {a b} f => Bun.Hom.ext'
    ((Category.comp_id f.base).trans (Category.id_comp f.base).symm) ?_, fun a => rfl⟩
  change f.map.hom ≫ (m b).hom = (m a).hom ≫ (inducedMapOver ψ (inducedMapOver φ f.map)).hom
  rw [hm, hm, Category.assoc, toInducedAlong_inducedMapOver, toInducedAlong_inducedMapOver_assoc]

open StackModule Scheme.Modules in
/-- Line bundles pull back along this composite to isomorphic ones. -/
theorem nonempty_pullbackAlong_comp_iso (h : φ ≫ ψ = 𝟙 G)
    {L : StackModule (Bun.toBase (C := C) (G := G))} (hL : L.IsLineBundle) :
    Nonempty ((L.pullbackAlong (inducedBundle C ψ) (π' := Bun.toBase) rfl).pullbackAlong
      (inducedBundle C φ) (π' := Bun.toBase) rfl ≅ L) := by
  obtain ⟨t, ht⟩ := exists_iso_inducedBundle_comp (C := C) h
  let M : StackModule (Bun.toBase (C := C) (G := G)) :=
    L.pullbackAlong (inducedBundle C φ ⋙ inducedBundle C ψ) rfl
  have h (a : Bun C G) : 𝟙 a.base.left = (Bun.toBase.map (t.hom.app a)).left :=
    congrArg CommaMorphism.left (ht a).symm
  have hU (a : Bun C G) (U : a.base.left.Opens) : U ≤ (Bun.toBase.map (t.hom.app a)).left ⁻¹ᵁ U :=
    (h a) ▸ le_rfl
  choose e he using fun a : Bun C G =>
    exists_iso_of_pullback_id (M' := M.obj a) (h a) (L.map (t.hom.app a)) (L.isIso_map _)
  have hp (F : Bun C G' ⥤ Bun C G) (F' : Bun C G ⥤ Bun C G') :
      (L.pullback F).pullback F' = L.pullback (F' ⋙ F) := rfl
  have hM : (L.pullbackAlong (inducedBundle C ψ) (π' := Bun.toBase) rfl).pullbackAlong
      (inducedBundle C φ) (π' := Bun.toBase) rfl = M := hp _ _
  rw [hM]
  refine ⟨isoMk e fun {a b} f => pullback_sec_hom_ext fun U x => ?_⟩
  have hn : f ≫ t.hom.app b = t.hom.app a ≫ (inducedBundle C φ ⋙ inducedBundle C ψ).map f :=
    t.hom.naturality f
  have hsec : ∀ {W W' : Scheme.{u}} (q : W ⟶ W') (N : W'.Modules) (U : W'.Opens) (y : Γ(N, U)),
      pullbackSec q N U y = pullbackSectionHom q N (le_refl (q ⁻¹ᵁ U)) y :=
    fun q N U y => (res_self _).symm
  let W := (Bun.toBase.map f).left ⁻¹ᵁ U
  have hW : W ≤ (Bun.toBase.map (f ≫ t.hom.app b)).left ⁻¹ᵁ U := by
    rw [Bun.toBase.map_comp]
    exact (Bun.toBase.map f).left.preimage_mono (hU b U)
  refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
  refine (congrArg ((L.map f).app W) ((hsec _ _ _ _).trans
    (congrArg (pullbackSectionHom _ _ (le_refl W)) (he b U (hU b U) x)))).trans ?_
  refine (map_comp_app hL f (t.hom.app b) rfl (hU b U) (le_refl W) hW x).symm.trans ?_
  refine (map_comp_app hL (t.hom.app a) _ hn (le_refl W) (hU a W) hW x).trans ?_
  refine (he a W (hU a W) _).symm.trans ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact congrArg ((e a).hom.app W)
    (congrArg ((L.map ((inducedBundle C φ ⋙ inducedBundle C ψ).map f)).app W) (hsec _ _ _ _).symm)

end StatementNotions
