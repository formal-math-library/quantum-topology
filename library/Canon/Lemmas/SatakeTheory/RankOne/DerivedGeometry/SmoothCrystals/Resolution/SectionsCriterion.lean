import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseDModule
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.CechReplacement

/-!
# Complexes of quasi-coherent modules supported in an affine open

On a separated scheme a quasi-coherent module whose sections do not change by intersection with
an affine open `W` is the module of its sections over `W`. So for complexes of such modules
quasi-isomorphisms and K-flatness are tested on the sections over `W`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.isIso_toModuleOn`;
* `AlgebraicGeometry.IsAffineOpen.quasiIso_of_sections`;
* `AlgebraicGeometry.IsAffineOpen.isKFlatQuasicoherent_of_sections`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.IsAffineOpen

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [X.IsSeparated] {W : X.Opens} (hW : IsAffineOpen W)

/-- The sections of a module do not change by intersection with `W`. -/
def IsSupported (W : X.Opens) (N : X.Modules) : Prop :=
  ∀ V : X.Opens, IsAffineOpen V → Function.Bijective (N.res (inf_le_right : W ⊓ V ≤ V))

/-- A supported quasi-coherent module is the module of its sections over `W`. -/
theorem isIso_toModuleOn (N : X.Modules) [N.IsQuasicoherent] (hN : IsSupported W N) :
    IsIso (hW.toModuleOn N) := by
  refine isIso_of_bijective_app_affine _ IsAffineOpen
    (fun x U hx ↦ exists_isAffineOpen_mem_and_subset hx |>.imp fun V ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩)
    fun V hV ↦ ?_
  let f := hW.toModuleOn N
  have hin := (hW.bijective_toModuleOn_app N (hW.inf hV) inf_le_left).comp (hN V hV)
  have hout := hW.bijective_res_moduleOn (P := (openModuleSections W).obj N)
    (inf_le_right : W ⊓ V ≤ V) le_rfl
  refine (Function.Bijective.of_comp_iff' hout _).1 ?_
  have e : (f.app (W ⊓ V)) ∘ N.res (inf_le_right : W ⊓ V ≤ V) =
      (hW.moduleOn.obj ((openModuleSections W).obj N)).res (inf_le_right : W ⊓ V ≤ V) ∘ (f.app V) :=
    funext fun x ↦ (res_app f (inf_le_right : W ⊓ V ≤ V) x).symm
  exact e ▸ hin

/-- A complex of supported quasi-coherent modules is that of the modules of its sections. -/
def supportedComplexIso (K : CochainComplex X.Modules ℤ) [∀ n, (K.X n).IsQuasicoherent]
    (hK : ∀ n, IsSupported W (K.X n)) :
    K ≅ (hW.moduleOn.mapHomologicalComplex _).obj (Scheme.sectionsComplex K W) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ have := hW.isIso_toModuleOn (K.X n) (hK n); asIso (hW.toModuleOn (K.X n)))
    fun i j _ ↦ (hW.toModuleOn_naturality (K.d i j)).symm

include hW in
/-- A map of complexes of supported quasi-coherent modules is a quasi-isomorphism if it is one on
sections over `W`. -/
theorem quasiIso_of_sections {K L : CochainComplex X.Modules ℤ} [∀ n, (K.X n).IsQuasicoherent]
    [∀ n, (L.X n).IsQuasicoherent] (hK : ∀ n, IsSupported W (K.X n))
    (hL : ∀ n, IsSupported W (L.X n)) (φ : K ⟶ L) [QuasiIso (sectionsMap φ W)] : QuasiIso φ := by
  have := hW.quasiIso_moduleOn (sectionsMap φ W)
  exact (quasiIso_iff_of_arrow_mk_iso _ φ
    (Arrow.isoMk (hW.supportedComplexIso K hK).symm (hW.supportedComplexIso L hL).symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact HomologicalComplex.hom_ext _ _ fun n ↦ hW.toModuleOn_naturality (φ.f n)))).1 this

include hW in
/-- A complex of supported quasi-coherent modules with K-flat sections over `W` is a K-flat
complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_of_sections (K : CochainComplex X.Modules ℤ)
    [∀ n, (K.X n).IsQuasicoherent] (hK : ∀ n, IsSupported W (K.X n))
    (h : (Scheme.sectionsComplex K W).IsKFlat) : Scheme.isKFlatQuasicoherent X K :=
  Scheme.isKFlatQuasicoherent_of_iso (hW.supportedComplexIso K hK).symm
    (hW.isKFlatQuasicoherent_moduleOn h)

end SatakeTheory.RankOne.AlgebraicGeometry.IsAffineOpen

end
