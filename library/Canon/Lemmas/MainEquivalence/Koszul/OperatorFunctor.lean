import Canon.Lemmas.MainEquivalence.Coefficients.ScalarKoszul
import Canon.Lemmas.MainEquivalence.Constants.KoszulFunctor
import Canon.Lemmas.MainEquivalence.Koszul.ConeFunctors
import Canon.Lemmas.MainEquivalence.Koszul.ConeLength
import Canon.Lemmas.MainEquivalence.Koszul.Permutation

/-!
# Koszul complexes of operators on complexes of modules

Commuting elements of an algebra act on every complex of modules over it, linearly over the
constants. The Koszul complexes of this action are functors of the complex. They respect
restrictions of scalars and quasi-isomorphisms, and on a single module they are the Koszul complex
of the elements on this module.

## Main definitions

* `ModuleCat.overConstants`: modules over an algebra as modules over the constants.
* `ModuleCat.operatorConeFunctor`: the Koszul complexes.

## Main results

* `DerivedGeometry.nonempty_restrictScalars_comp_scalarKoszul_iso`,
  `DerivedGeometry.nonempty_scalarKoszul_comp_restrictScalars_iso`: restrictions of scalars.
* `ModuleCat.nonempty_single_comp_operatorConeFunctor_iso`: single modules.
* `ModuleCat.nonempty_operatorConeFunctor_comp_equiv`: the order of the elements.
* `ModuleCat.isZero_homology_operatorConeFunctor`: degrees without homology.
-/

noncomputable section

universe v u u'

open CategoryTheory CochainComplex Limits

/-- Natural maps between complexes in one degree. -/
theorem HomologicalComplex.mapHomologicalComplex_app_single {W₁ W₂ ι : Type*} [Category* W₁]
    [Category* W₂] [Preadditive W₁] [Preadditive W₂] [HasZeroObject W₁] [HasZeroObject W₂]
    {F G : W₁ ⥤ W₂} [F.Additive] [G.Additive] (α : F ⟶ G) (c : ComplexShape ι) [DecidableEq ι]
    (j : ι) (X : W₁) :
    (NatTrans.mapHomologicalComplex α c).app ((single W₁ c j).obj X) ≫
        (singleMapHomologicalComplex G c j).hom.app X =
      (singleMapHomologicalComplex F c j).hom.app X ≫ (single W₂ c j).map (α.app X) :=
  to_single_hom_ext <| by
    rw [comp_f, comp_f, singleMapHomologicalComplex_hom_app_self,
      singleMapHomologicalComplex_hom_app_self, single_map_f_self]
    refine (α.naturality_assoc _ _).symm.trans ?_
    exact (congrArg (F.map _ ≫ ·) (Iso.inv_hom_id_assoc _ _).symm).trans (Category.assoc _ _ _).symm

/-- The homology of a Koszul complex of `n` endomorphisms comes from `n + 1` degrees. -/
theorem CochainComplex.isZero_homology_iteratedCone {C : Type*} [Category* C] [Abelian C] (n : ℕ)
    {L : CochainComplex C ℤ} (f : Fin n → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) {i : ℤ}
    (hL : ∀ j, i ≤ j → j ≤ i + n → IsZero (L.homology j)) :
    IsZero ((iteratedCone n L f h).homology i) := by
  induction n generalizing L with
  | zero => exact hL i le_rfl (by simp)
  | succ n ih =>
    refine ih _ _ fun j hj hj' => ?_
    obtain ⟨d, -, ⟨w, h⟩, -⟩ := exists_exact_homology_mappingCone (f 0) j
    exact h.isZero_of_both_zeros ((hL j hj (by push_cast; lia)).eq_of_src _ _)
      ((hL (j + 1) (by lia) (by push_cast; lia)).eq_of_tgt _ _)

namespace DerivedGeometry

variable {R₀ R R₁ : Type*} [Ring R₀] [Ring R] [Ring R₁] {n : ℕ} {τ : R₀ →+* R} {ρ : R →+* R₁}
  {σ : R₀ →+* R₁} (hσ : σ = ρ.comp τ)
include hσ

/-- Koszul complexes of scalars on modules with restricted scalars. -/
theorem nonempty_restrictScalars_comp_scalarKoszul_iso {q : Fin n → R}
    (hq : ∀ i r, Commute (τ r) (q i)) (h : ∀ i j, Commute (q i) (q j)) {p : Fin n → R₁}
    (hp : ∀ i r, Commute (σ r) (p i)) (h' : ∀ i j, Commute (p i) (p j))
    (hpq : ∀ i, ρ (q i) = p i) :
    Nonempty ((ModuleCat.restrictScalars.{v} ρ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      scalarKoszul τ q hq h ≅ scalarKoszul σ p hp h') := by
  let G := (ModuleCat.restrictScalars.{v} ρ).mapHomologicalComplex (ComplexShape.up ℤ)
  have hc := mapHomologicalComplex_comm fun i j =>
    scalarTransformation_comm.{v} (hq i) (hq j) (h i j)
  exact ⟨iteratedConeFunctorIso (u := fun i => Functor.whiskerLeft G
      (NatTrans.mapHomologicalComplex (scalarTransformation τ (q i) (hq i)) (.up ℤ)))
    (fun i j => by simp only [← Functor.whiskerLeft_comp, hc]) _
    (Functor.mapHomologicalComplexCompIso (ModuleCat.restrictScalarsComp' _ _ _ hσ).symm _)
    fun i => NatTrans.ext (funext fun K => HomologicalComplex.hom_ext _ _ fun l =>
      ModuleCat.hom_ext (LinearMap.ext fun (x : K.X l) => congrArg (· • x) (hpq i)))⟩

/-- Koszul complexes of scalars as complexes over another ring. -/
theorem nonempty_scalarKoszul_comp_restrictScalars_iso {q : Fin n → R₁}
    (hq : ∀ i r, Commute (ρ r) (q i)) (h : ∀ i j, Commute (q i) (q j))
    (hq' : ∀ i r, Commute (σ r) (q i)) :
    Nonempty (scalarKoszul ρ q hq h ⋙ (ModuleCat.restrictScalars.{v} τ).mapHomologicalComplex _ ≅
      scalarKoszul σ q hq' h) := by
  obtain ⟨i⟩ := nonempty_iteratedConeFunctor_comp_iso (ModuleCat.restrictScalars.{v} τ)
    (mapHomologicalComplex_comm fun i j => scalarTransformation_comm (hq i) (hq j) (h i j))
  exact ⟨i ≪≫ iteratedConeFunctorIso _ _
    (Functor.mapHomologicalComplexCompIso (ModuleCat.restrictScalarsComp' _ _ _ hσ).symm _)
    fun i => NatTrans.ext (funext fun K => HomologicalComplex.hom_ext _ _ fun l =>
      ModuleCat.hom_ext (LinearMap.ext fun (x : K.X l) => rfl))⟩

end DerivedGeometry

namespace ModuleCat

open DerivedGeometry

variable (R : Type u) {D : Type u'} [CommRing R] [Ring D] [Algebra R D]

variable (D) in
/-- Modules over an algebra, over the constants. -/
abbrev overConstants : ModuleCat.{v} D ⥤ ModuleCat.{v} R :=
  restrictScalars (algebraMap R D)

instance : (overConstants.{v} R D).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT

variable {n : ℕ} {u : Fin n → D} (hu : ∀ i j, Commute (u i) (u j))

/-- The Koszul complexes of commuting elements of an algebra, as a functor of complexes. -/
abbrev operatorConeFunctor :
    CochainComplex (ModuleCat.{v} D) ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  scalarKoszul (algebraMap R D) u (fun i r => Algebra.commutes r (u i)) hu

include hu in
/-- Commuting elements act on complexes by commuting maps. -/
theorem mapHomologicalComplex_operatorHom_comm (i j : Fin n) :
    NatTrans.mapHomologicalComplex (operatorHom.{v} R (u i)) (.up ℤ) ≫
        NatTrans.mapHomologicalComplex (operatorHom R (u j)) _ =
      NatTrans.mapHomologicalComplex (operatorHom R (u j)) _ ≫
        NatTrans.mapHomologicalComplex (operatorHom R (u i)) _ :=
  mapHomologicalComplex_comm (fun i j => operatorHom_comm (hu i j)) i j

/-- Quasi-isomorphisms of complexes induce quasi-isomorphisms of Koszul complexes. -/
theorem quasiIso_operatorConeFunctor_map {K L : CochainComplex (ModuleCat.{v} D) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] : QuasiIso ((operatorConeFunctor R hu).map φ) :=
  quasiIso_iteratedConeMap _ _ _ _ _ _ _
    (inferInstanceAs (QuasiIso (((overConstants R D).mapHomologicalComplex _).map φ)))

/-- **The Koszul complexes of modules in degree zero**, naturally. -/
theorem nonempty_single_comp_operatorConeFunctor_iso :
    Nonempty (HomologicalComplex.single (ModuleCat.{v} D) (.up ℤ) 0 ⋙ operatorConeFunctor R hu ≅
      koszul R u hu) := by
  let F := HomologicalComplex.single (ModuleCat.{v} D) (.up ℤ) 0
  have hc := mapHomologicalComplex_operatorHom_comm.{v} R hu
  let e := iteratedConeFunctorIso
    (u := fun i => Functor.whiskerLeft F (NatTrans.mapHomologicalComplex (operatorHom R (u i)) _))
    (fun i j => NatTrans.ext (funext fun M => NatTrans.congr_app (hc i j) (F.obj M)))
    (u' := fun i => Functor.whiskerRight (operatorHom R (u i)) (HomologicalComplex.single _ _ 0))
    (fun i j => by simp only [← Functor.whiskerRight_comp, operatorHom_comm (hu i j)])
    (HomologicalComplex.singleMapHomologicalComplex (overConstants R D) _ 0)
    fun i => NatTrans.ext (funext fun M =>
      HomologicalComplex.mapHomologicalComplex_app_single (operatorHom R (u i)) _ 0 M)
  exact ⟨NatIso.ofComponents (fun M => e.app M) fun f => e.hom.naturality f⟩

/-- The Koszul complex has no homology far from that of the complex. -/
theorem isZero_homology_operatorConeFunctor {K : CochainComplex (ModuleCat.{v} D) ℤ} {i : ℤ}
    (hK : ∀ j, i ≤ j → j ≤ i + n → IsZero (K.homology j)) :
    IsZero (((operatorConeFunctor R hu).obj K).homology i) :=
  isZero_homology_iteratedCone n _ _ fun j hj hj' =>
    ((overConstants R D).map_isZero (hK j hj hj')).of_iso
      ((K.sc j).mapHomologyIso (overConstants R D))

/-- The Koszul complex does not depend on the order of the elements. -/
theorem nonempty_operatorConeFunctor_comp_equiv {m : ℕ} (σ : Fin m ≃ Fin n)
    (K : CochainComplex (ModuleCat.{v} D) ℤ) : Nonempty ((operatorConeFunctor R hu).obj K ≅
      (operatorConeFunctor R fun i j => hu (σ i) (σ j)).obj K) := by
  obtain rfl : m = n := by simpa using Fintype.card_congr σ
  exact nonempty_iteratedCone_comp_perm
    (fun i => (NatTrans.mapHomologicalComplex (operatorHom R (u i)) _).app K)
    (fun i j => NatTrans.congr_app (mapHomologicalComplex_operatorHom_comm R hu i j) K) σ

end ModuleCat

end
