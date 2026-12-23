/-
Pullbacks commute with turning the torus round.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationSquare
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Reindex
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProductMap
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Basic

/-!
# Pullbacks and turning the torus round

A morphism is also one for the opposite actions of the torus, and the two derived pullbacks
correspond.

## Main results

* `StatementNotions.EquivariantSheaf.Inversion.nonempty_derivedPullback_transport`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits ComplexShape HomologicalComplex₂
  TensorProduct AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace StatementNotions.EquivariantSheaf

section Totalisation

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B'] [Abelian A]
  [Abelian A'] [Abelian B] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory A']
  [HasDerivedCategory B] [HasDerivedCategory B']
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B' (up ℤ) (up ℤ), K.HasTotal (up ℤ)] {r : A' ⥤ A} [r.Additive]
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] {r' : B' ⥤ B} [r'.Additive]
  [PreservesFiniteLimits r'] [PreservesFiniteColimits r']
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) r'] {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive]
  {Φ' : A' ⥤ CochainComplex B' ℤ} [Φ'.Additive]

/-- Derived totalisations in a commutative square, as variables with equations. -/
theorem nonempty_derivedTotalisation_iso_of_square
    (θ : r ⋙ Φ ⟶ Φ' ⋙ r'.mapHomologicalComplex (up ℤ)) [IsIso θ]
    {h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q)}
    {h' : (HomologicalComplex.quasiIso A' (up ℤ)).IsInvertedBy
      (totalisation Φ' ⋙ DerivedCategory.Q)} {T : DerivedCategory A ⥤ DerivedCategory B}
    (hT : T = derivedTotalisation Φ h) {T' : DerivedCategory A' ⥤ DerivedCategory B'}
    (hT' : T' = derivedTotalisation Φ' h') (K : DerivedCategory A') :
    Nonempty (T.obj (r.mapDerivedCategory.obj K) ≅ r'.mapDerivedCategory.obj (T'.obj K)) := by
  subst hT hT'
  exact ⟨(derivedTotalisationSquareIso θ h h').app K⟩

end Totalisation

namespace Inversion

variable {P Q : Type} [Preorder P] [Preorder Q] {X X' : GradedRingDiagram P}
  {Y Y' : GradedRingDiagram Q} (e : Inversion X' X) (f : Inversion Y' Y) (ψ : Map X Y)

/-- The morphism for the opposite actions. -/
def conj : Map X' Y' where
  base := ψ.base
  base_monotone := ψ.base_monotone
  app U := (e.app U).symm.toAlgHom.comp ((ψ.app U).comp (f.app (ψ.base U)).toAlgHom)
  natural h g := (e.symm.app_res h _).symm.trans (congrArg (e.app _).symm
    ((ψ.natural h _).trans (congrArg (ψ.app _) (f.app_res _ g).symm)))
  equivariant U g := equivariant_of_piece (X := X') (Y := Y') _ (fun d g hg => by
    have h := e.symm_mem_piece (ψ.app_mem_piece (f.app_mem_piece hg))
    rwa [neg_neg] at h) g

theorem app_conj (U : P) (g : Y'.ring (ψ.base U)) :
    e.app U ((e.conj f ψ).app U g) = ψ.app U (f.app (ψ.base U) g) :=
  (e.app U).apply_symm_apply _

section Maps

variable {R : Type} [Preorder R] {Z Z' : GradedRingDiagram R} (g : Inversion Z' Z)

theorem conj_id : e.conj e (Map.id X) = Map.id X' :=
  Map.ext_of_app rfl fun U => heq_of_eq <| AlgHom.ext fun a => (e.app U).symm_apply_apply a

theorem conj_comp (φ : Map X Y) (ψ : Map Y Z) :
    e.conj g (φ.comp ψ) = (e.conj f φ).comp (f.conj g ψ) :=
  Map.ext_of_app rfl fun U => heq_of_eq <| AlgHom.ext fun _ =>
    congrArg (fun b => (e.app U).symm (φ.app U b)) ((f.app _).apply_symm_apply _).symm

theorem conj_fst : (e.prod f).conj e (Map.fst X Y) = Map.fst X' Y' :=
  Map.ext_of_app rfl fun U => heq_of_eq <| AlgHom.ext fun a =>
    ((e.prod f).app U).symm_apply_eq.2 (congrArg (e.app U.1 a ⊗ₜ[ℂ] ·) (map_one (f.app U.2)).symm)

theorem conj_snd : (e.prod f).conj f (Map.snd X Y) = Map.snd X' Y' :=
  Map.ext_of_app rfl fun U => heq_of_eq <| AlgHom.ext fun a =>
    ((e.prod f).app U).symm_apply_eq.2 (congrArg (· ⊗ₜ[ℂ] f.app U.2 a) (map_one (e.app U.1)).symm)

theorem conj_lift (φ : Map X Y) (ψ : Map X Z) :
    e.conj (f.prod g) (Map.lift φ ψ) = Map.lift (e.conj f φ) (e.conj g ψ) :=
  Map.ext_of_app rfl fun U => heq_of_eq <| Algebra.TensorProduct.ext' fun _ _ =>
    map_mul (e.app U).symm _ _

theorem conj_diagonal : e.conj (e.prod e) (Map.diagonal X) = Map.diagonal X' :=
  (e.conj_lift e e _ _).trans (congrArg₂ Map.lift e.conj_id e.conj_id)

end Maps

/-- The isomorphism on the functions in the bimodules. -/
def bimoduleValue (A : Y'.Site) (B : X'.Site) :
    (e.conj f ψ).homTo A B →ₗ[ℂ] ψ.homTo (f.site.obj A) (e.site.obj B) :=
  (e.app B.pos).toLinearMap.restrict fun g hg => ⟨by
    rw [show (e.site.obj B).wt - (f.site.obj A).wt = -(B.wt - A.wt) from by
      show -B.wt - -A.wt = _; ring]
    exact e.app_mem_piece hg.1, fun hn => by
    rw [hg.2 hn]
    exact map_zero _⟩

theorem app_resMul {B B' : X'.Site} (g : B ⟶ B') (a : X'.ring B.pos) :
    e.app B'.pos (Map.resMul g a) =
      Map.resMul (X := X) (B := ⟨B.pos, -B.wt⟩) (B' := ⟨B'.pos, -B'.wt⟩) (e.site.map g)
        (e.app B.pos a) := by
  by_cases h : B.pos ≤ B'.pos
  · rw [Map.resMul_apply g h]
    refine Eq.trans ?_ (Map.resMul_apply (X := X) (B := ⟨B.pos, -B.wt⟩) (B' := ⟨B'.pos, -B'.wt⟩)
      (e.site.map g) h _).symm
    exact (map_mul _ _ _).trans (congrArg (· * _) (e.app_res h a))
  · have h0 : Map.resMul (X := X) (B := ⟨B.pos, -B.wt⟩) (B' := ⟨B'.pos, -B'.wt⟩)
        (e.site.map g) = 0 := dif_neg h
    exact ((congrArg (e.app B'.pos) (LinearMap.congr_fun (show Map.resMul g = 0 from dif_neg h)
      a)).trans (map_zero _)).trans (LinearMap.congr_fun h0 _).symm

theorem app_pullFun {A' A : Y'.Site} (h : A' ⟶ A) (U : P) :
    e.app U ((e.conj f ψ).pullFun h U) = ψ.pullFun (f.site.map h) U := by
  by_cases hA : A.pos ≤ ψ.base U
  · rw [(e.conj f ψ).pullFun_of_le h hA]
    refine (e.app_conj f ψ U _).trans (Eq.trans ?_ (ψ.pullFun_of_le (f.site.map h) hA).symm)
    exact congrArg (ψ.app U) (f.app_res hA h.1)
  · have h0 : (e.conj f ψ).pullFun h U = 0 := dif_neg hA
    rw [h0, map_zero]
    exact (dif_neg hA : ψ.pullFun (f.site.map h) U = 0).symm

theorem bijective_bimoduleValue (A : Y'.Site) (B : X'.Site) :
    Function.Bijective (e.bimoduleValue f ψ A B) := by
  refine ⟨fun a b h => Subtype.ext ((e.app B.pos).injective (congrArg Subtype.val h)),
    fun v => ⟨⟨(e.app B.pos).symm v.1, ?_, fun hn => ?_⟩,
      Subtype.ext ((e.app B.pos).apply_symm_apply v.1)⟩⟩
  · have h := e.symm_mem_piece v.2.1
    rwa [show -((e.site.obj B).wt - (f.site.obj A).wt) = B.wt - A.wt from
      (neg_sub _ _).trans (neg_sub_neg _ _)] at h
  · exact (congrArg (e.app B.pos).symm (v.2.2 hn)).trans (map_zero _)

/-- The isomorphism of bimodules. -/
def bimoduleMap : (e.conj f ψ).bimodule ⟶ f.site.op ⋙ ψ.bimodule ⋙ e.restriction where
  app A := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (e.bimoduleValue f ψ A.unop B)
      naturality := fun _ _ g => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
        e.app_resMul g v.1 }
  naturality _ _ h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
      (map_mul (e.app B.pos) _ v.1).trans (congrArg (· * _) (e.app_pullFun f ψ h.unop B.pos))

instance isIso_bimoduleMap : IsIso (e.bimoduleMap f ψ) := by
  have (A : Y'.Siteᵒᵖ) : IsIso ((e.bimoduleMap f ψ).app A) := by
    rw [← isIso_iff_of_reflects_iso _ (IsLinearCopresheaf ℂ X'.Site).ι,
      NatTrans.isIso_iff_isIso_app]
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    exact e.bijective_bimoduleValue f ψ A.unop B
  exact NatIso.isIso_of_isIso_app _

/-- **Derived pullbacks commute with turning the torus round.** -/
theorem nonempty_derivedPullback_transport (K : DerivedCategory Y.Modules) :
    Nonempty ((derivedPullback (e.conj f ψ)).obj (f.transport.obj K) ≅
      e.transport.obj ((derivedPullback ψ).obj K)) := by
  let θ := RightModule.barReindex f.site e.site (e.bimoduleMap f ψ)
  have : IsIso θ := RightModule.isIso_barReindex f.site e.site (e.bimoduleMap f ψ)
    f.bijective_site_obj
  exact nonempty_derivedTotalisation_iso_of_square θ (T := derivedPullback (e.conj f ψ)) rfl
    (T' := derivedPullback ψ) rfl K

end Inversion

end StatementNotions.EquivariantSheaf

end
