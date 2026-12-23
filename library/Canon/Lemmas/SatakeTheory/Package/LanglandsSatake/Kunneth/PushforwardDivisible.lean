import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheafExt
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveKernels
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.QuasicoherentExt

/-!
# Divisibility in direct images of injective quasi-coherent modules from an affine chart

Let `a` be commuting operators over an open `U`, regular on the right near every point, and `j` an
open immersion of a scheme whose preimage of `U` is everything. For an injective quasi-coherent
D-module `J` on the source, each `a_i` is surjective on the common kernel of those before it in
the sections over `U` of the direct image of `J`.

## Main results

* `LanglandsSatake.surjectiveBelow_pushforward`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {V X : Over (Spec (CommRingCat.of k))} (j : V ⟶ X)
  [IsOpenImmersion j.left] [Smooth V.hom] {U : X.left.Opens} (hU : j.left ⁻¹ᵁ U = ⊤) {d : ℕ}
  {a : Fin d → (differentialOperatorSheaf X).obj.obj (op U)}
  (hc : ∀ i i', Commute (a i) (a i'))
  (hreg : IsLocallyRightRegular (differentialOperatorSheaf X) a)

omit [CharZero k] [Smooth V.hom] in
/-- Maps out of the restriction of a free module on an open are the sections over its preimage,
naturally. -/
theorem exists_restrict_freeOn_equiv (U : X.left.Opens) :
    ∃ e : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf V),
      ((restrictDModules j).obj (SheafOfModules.freeOn (differentialOperatorSheaf X) U) ⟶ M) ≃
        M.val.obj (op (j.left ⁻¹ᵁ U)),
      ∀ (M N : SheafOfModules.{u} (differentialOperatorSheaf V)) f (g : M ⟶ N),
        e N (f ≫ g) = g.val.app (op (j.left ⁻¹ᵁ U)) (e M f) := by
  refine ⟨fun M => ((restrictDModulesAdjunction j).homEquiv _ M).trans
    (SheafOfModules.freeOnEquiv U ((pushforwardDModules j).obj M)).toEquiv, fun M N f g => ?_⟩
  refine (congrArg (SheafOfModules.freeOnEquiv U ((pushforwardDModules j).obj N))
    ((restrictDModulesAdjunction j).homEquiv_naturality_right f g)).trans ?_
  exact SheafOfModules.freeOnEquiv_comp _ ((pushforwardDModules j).map g)

omit [CharZero k] [Smooth V.hom] in
/-- The restriction of the free module on an open is the free module on its preimage. -/
theorem nonempty_restrict_freeOn_iso (U : X.left.Opens) :
    Nonempty ((restrictDModules j).obj (SheafOfModules.freeOn (differentialOperatorSheaf X) U) ≅
      SheafOfModules.freeOn (differentialOperatorSheaf V) (j.left ⁻¹ᵁ U)) := by
  obtain ⟨e₁, he₁⟩ := exists_restrict_freeOn_equiv j U
  let e M := (e₁ M).trans (SheafOfModules.freeOnEquiv (j.left ⁻¹ᵁ U) M).toEquiv.symm
  let e' M := (e M).symm
  have he {M N : SheafOfModules.{u} (differentialOperatorSheaf V)} f (g : M ⟶ N) :
      e N (f ≫ g) = e M f ≫ g := by
    refine (SheafOfModules.freeOnEquiv (j.left ⁻¹ᵁ U) N).toEquiv.injective ?_
    refine (Equiv.apply_symm_apply _ _).trans ((he₁ M N f g).trans ?_)
    refine Eq.trans ?_ (SheafOfModules.freeOnEquiv_comp _ _).symm
    exact congrArg (g.val.app (op (j.left ⁻¹ᵁ U))) (Equiv.apply_symm_apply _ _).symm
  exact ⟨Coyoneda.ext _ _ (fun {M} => e M) (fun {M} => e' M) (fun _ => (e _).symm_apply_apply _)
    (fun _ => (e _).apply_symm_apply _) fun {M N} f g => (e N).injective <| by
      rw [he, (e N).apply_symm_apply, (e M).apply_symm_apply]⟩

include hU in
/-- The restrictions of the quotients of the tower are quasi-coherent. -/
theorem isQuasicoherentDModule_restrict_tower :
    ∀ i : ℕ, i ≤ d → isQuasicoherentDModule V
      ((restrictDModules j).obj ((tower (differentialOperatorSheaf X) hc hreg).obj i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨e⟩ := nonempty_restrict_freeOn_iso j U
    refine (isQuasicoherentDModule V).prop_of_iso
      (((restrictDModules j).mapIso (freeOnIso (differentialOperatorSheaf X) a)).symm ≪≫ e).symm ?_
    rw [hU]
    exact (isQuasicoherentDModule V).prop_of_iso freeOnTopIso.symm isQuasicoherentDModule_unit
  | succ i ih =>
    intro hi
    have hS := ((tower (differentialOperatorSheaf X) hc hreg).shortExact ⟨i, hi⟩).map_of_exact
      (restrictDModules j)
    have h := ih (Nat.le_of_succ_le hi)
    have := isQuasicoherentDModule_cokernel (X := V)
      ((restrictDModules j).map ((tower (differentialOperatorSheaf X) hc hreg).endo ⟨i, hi⟩ i)) h h
    exact (isQuasicoherentDModule V).prop_of_iso
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) hS.gIsCokernel) this

include hU hc hreg in
/-- **Divisibility.** On the sections over `U` of the direct image of an injective quasi-coherent
module each operator is surjective on the common kernel of those before it. -/
theorem surjectiveBelow_pushforward (J : DModule V) [Injective J] :
    SurjectiveBelow a (((pushforwardDModules j).obj J.obj).val.obj (op U)) := by
  intro i s hs
  let T := tower (differentialOperatorSheaf X) hc hreg
  let ev := towerSections (differentialOperatorSheaf X) hc hreg
    (M := (pushforwardDModules j).obj J.obj)
  obtain ⟨f, rfl⟩ := ev.surjective s
  have key : ∀ l, T.endo l 0 ≫ f = 0 ↔ a l • ev f = 0 := fun l => by
    rw [← towerSections_endo (differentialOperatorSheaf X) hc hreg, AddEquiv.map_eq_zero_iff]
  obtain ⟨g, hg⟩ := (T.exists_fromZero_comp_iff f i i.2.le).2 fun l hl => (key l).2 (hs l hl)
  have hi := isQuasicoherentDModule_restrict_tower j hU hc hreg i i.2.le
  let m : (⟨_, hi⟩ : DModule V) ⟶ ⟨_, hi⟩ :=
    ObjectProperty.homMk ((restrictDModules j).map (T.endo i i))
  have : Mono m := (isQuasicoherentDModule V).ι.mono_of_mono_map
    (((T.shortExact i).map_of_exact (restrictDModules j)).mono_f)
  let g' : (⟨_, hi⟩ : DModule V) ⟶ J :=
    ObjectProperty.homMk (((restrictDModulesAdjunction j).homEquiv _ _).symm g)
  let h := (restrictDModulesAdjunction j).homEquiv _ _ (Injective.factorThru g' m).hom
  have hh : T.endo i i ≫ h = g := by
    refine ((restrictDModulesAdjunction j).homEquiv_naturality_left (T.endo i i) _).symm.trans ?_
    refine (congrArg _ (congrArg (fun q => (isQuasicoherentDModule V).ι.map q)
      (Injective.comp_factorThru g' m))).trans ?_
    exact Equiv.apply_symm_apply _ g
  refine ⟨ev (T.fromZero i ≫ h), ?_, fun l hl => ?_⟩
  · refine (towerSections_endo (differentialOperatorSheaf X) hc hreg (M := _) i _).symm.trans
      (congrArg ev ?_)
    rw [← Category.assoc, T.endo_fromZero, Category.assoc, hh, hg]
  · refine (towerSections_endo (differentialOperatorSheaf X) hc hreg (M := _) l _).symm.trans ?_
    rw [(T.exists_fromZero_comp_iff _ i i.2.le).1 ⟨_, rfl⟩ l hl, map_zero]

end SatakePackage.LanglandsSatake

end
