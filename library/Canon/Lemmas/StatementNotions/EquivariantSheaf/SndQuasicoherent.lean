/-
Quasi-coherence of restrictions to opens times the second factor.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemSections
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Quasicoherent

/-!
# Quasi-coherence of restrictions to opens times the second factor

The restriction of a module on a product to an open times the second factor localises as the module
does in the second factor.  So it is quasi-coherent if the module is.

## Main results

* `StatementNotions.EquivariantSheaf.isLocalizedModule_sndObj`
* `StatementNotions.EquivariantSheaf.isQuasicoherent_sndObj`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram
open scoped TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} (pos : Finset ι → P) {S : Finset ι} (hS : S.Nonempty)
  (M : (X.prod Y).Modules)

include hS in
theorem bijective_sndToCechLin (V : Q) :
    Function.Bijective fun y : Tot (sndObj pos M S) V => sndToCechLin pos V M S y ⟨hS⟩ := by
  have h := sndToCech_bijective pos V M S
  refine ⟨fun y z hyz => h.1 (funext fun _ => hyz), fun x => ?_⟩
  obtain ⟨y, hy⟩ := h.2 (fun _ => x)
  exact ⟨y, congrFun hy ⟨hS⟩⟩

/-- The sections over an open of the second factor. -/
def sndTotEquiv (V : Q) : Tot M (pos S, V) ≃+ Tot (sndObj pos M S) V :=
  (AddEquiv.ofBijective
    (((LinearMap.proj (R := ℂ) (φ := fun _ : PLift S.Nonempty => Tot M (pos S, V)) ⟨hS⟩ ∘ₗ
      sndToCechLin pos V M S).toAddMonoidHom)) (bijective_sndToCechLin pos hS M V)).symm

theorem sndToCechLin_sndTotEquiv (V : Q) (x : Tot M (pos S, V)) :
    sndToCechLin pos V M S (sndTotEquiv pos hS M V x) ⟨hS⟩ = x :=
  (sndTotEquiv pos hS M V).symm_apply_apply x

/-- A function of the second factor acts on the sections. -/
theorem sndTotEquiv_smul (V : Q) (f : Y.ring V) (x : Tot M (pos S, V)) :
    sndTotEquiv pos hS M V ((show (X.prod Y).ring (pos S, V) from (1 : X.ring (pos S)) ⊗ₜ[ℂ] f) •
      x) = f • sndTotEquiv pos hS M V x := by
  refine (bijective_sndToCechLin pos hS M V).1 ?_
  refine (sndToCechLin_sndTotEquiv pos hS M V _).trans ?_
  refine Eq.trans ?_ (congrFun ((sndToCech pos V M S).hom.map_smul f _) ⟨hS⟩).symm
  exact congrArg (_ • ·) (sndToCechLin_sndTotEquiv pos hS M V x).symm

variable {T T' : Q} (h : T ≤ T')

theorem totRes_sndTotEquiv (x : Tot M (pos S, T)) :
    totRes (sndObj pos M S) h (sndTotEquiv pos hS M T x) =
      sndTotEquiv pos hS M T' (totRes M (show ((pos S, T) : P × Q) ≤ (pos S, T') from
        ⟨le_rfl, h⟩) x) := by
  refine (bijective_sndToCechLin pos hS M T').1 ?_
  refine (sndToCech_totRes pos T h M S _ hS).trans ?_
  refine (congrArg (totRes M _) (sndToCechLin_sndTotEquiv pos hS M T x)).trans ?_
  exact (sndToCechLin_sndTotEquiv pos hS M T' _).symm

include hS in
/-- **The restriction localises in the second factor as the module does.** -/
theorem isLocalizedModule_sndObj (g : Y.ring T)
    (hM : IsLocalizedModule (Submonoid.powers
      (show (X.prod Y).ring (pos S, T) from (1 : X.ring (pos S)) ⊗ₜ[ℂ] g))
        (totResHom M (show ((pos S, T) : P × Q) ≤ (pos S, T') from ⟨le_rfl, h⟩)).hom) :
    IsLocalizedModule (Submonoid.powers g) (totResHom (sndObj pos M S) h).hom := by
  refine ModuleCat.isLocalizedModule_of_addEquiv (m := totResHom (sndObj pos M S) h) g _
    (sndTotEquiv pos hS M T) (sndTotEquiv pos hS M T') (sndTotEquiv_smul pos hS M T g)
    (fun x => ?_) (totRes_sndTotEquiv pos hS M h) hM
  refine Eq.trans (congrArg (sndTotEquiv pos hS M T') (congrArg (fun f => f • x) ?_))
    (sndTotEquiv_smul pos hS M T' (Y.res h g) x)
  exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[ℂ] _) (map_one _))

omit hS in
/-- Inverting a function of the second factor. -/
theorem isLocalizationAway_snd (U : P) (g : Y.ring T)
    (hg : letI := (Y.res h).toRingHom.toAlgebra; IsLocalization.Away g (Y.ring T')) :
    letI := ((X.prod Y).res (show ((U, T) : P × Q) ≤ (U, T') from
      ⟨le_rfl, h⟩)).toRingHom.toAlgebra
    IsLocalization.Away (show (X.prod Y).ring (U, T) from (1 : X.ring U) ⊗ₜ[ℂ] g)
      ((X.prod Y).ring (U, T')) := by
  refine Algebra.TensorProduct.isLocalizationAway_map (X.res (le_refl U)) (Y.res h) 1 g ?_ hg
  let := (X.res (le_refl U)).toRingHom.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
    (show Function.Bijective (X.res (le_refl U)) from
      (funext (X.res_self U) : ⇑(X.res (le_refl U)) = id) ▸ Function.bijective_id)

include hS in
/-- **The restriction of a quasi-coherent module is quasi-coherent.** -/
theorem isQuasicoherent_sndObj [hY : IsLocalizing Y] (hM : isQuasicoherent (X.prod Y) M) :
    isQuasicoherent Y (sndObj pos M S) :=
  isQuasicoherent_of_isLocalizedModule fun h => by
    obtain ⟨g, hg⟩ := hY.exists_away h
    exact ⟨g, hg, isLocalizedModule_sndObj pos hS M h g
      (isLocalizedModule_of_isQuasicoherent _ _ (isLocalizationAway_snd h (pos S) g hg) hM)⟩

end StatementNotions.EquivariantSheaf

end
