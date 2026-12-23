import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.MainEquivalence.Crystals.NoetherianHomology
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Modules that an exact functor kills

Let an exact functor between derived categories of modules preserve coproducts and be bounded above
on modules. If it kills the members of a directed family of submodules, it kills their union. So it
kills every module that is built from killed ones by extensions and unions.

## Main results

* `DerivedCategory.isZero_obj_of_directed`: directed unions.
* `DerivedCategory.isZero_obj_of_forall_quotient`: modules whose quotients have a submodule, not
  zero, which the functor kills.
-/

universe u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace DerivedCategory

variable {D E : Type u} [Ring D] [Ring E] [HasDerivedCategory.{u} (ModuleCat.{u} D)]
  [HasDerivedCategory.{u} (ModuleCat.{u} E)]
  (F : DerivedCategory (ModuleCat.{u} D) ⥤ DerivedCategory (ModuleCat.{u} E))

/-- A direct sum of modules which the functor kills. -/
theorem isZero_obj_directSum {J : Type u} [PreservesColimitsOfShape (Discrete J) F] [DecidableEq J]
    (M : J → ModuleCat.{u} D) (h : ∀ j, IsZero (F.obj ((singleFunctor _ 0).obj (M j)))) :
    IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D (DirectSum J fun j => M j)))) := by
  have : PreservesColimitsOfShape (Discrete J) (singleFunctor (ModuleCat.{u} D) 0) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.single (ModuleCat.{u} D) (ComplexShape.up ℤ) 0 ⋙ DerivedCategory.Q))
  exact (IsZero.iff_id_eq_zero _).2
    ((isColimitOfPreserves (singleFunctor _ 0 ⋙ F) (ModuleCat.coproductCoconeIsColimit M)).hom_ext
      fun ⟨j⟩ => (h j).eq_of_src _ _)

/-- The kernel of a surjective map between modules which the functor kills. -/
theorem isZero_obj_ker [F.CommShift ℤ] [F.IsTriangulated] {M M' : Type u} [AddCommGroup M]
    [Module D M] [AddCommGroup M'] [Module D M'] {f : M →ₗ[D] M'} (hf : Function.Surjective f)
    (h : IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D M))))
    (h' : IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D M')))) :
    IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D (LinearMap.ker f)))) :=
  Triangle.isZero₁_of_isZero₂₃ _ (F.map_distinguished _
    (LinearMap.shortExact_shortComplexKer hf).singleTriangle_distinguished) h h'

variable [F.CommShift ℤ] [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]

/-- **Directed unions.** An exact functor that preserves coproducts and is bounded above
on modules kills the union of a directed family of submodules which it kills. -/
theorem isZero_obj_of_directed {N : ℤ}
    (hN : ∀ (P : ModuleCat.{u} D) (n : ℤ), N < n →
      IsZero ((homologyFunctor _ n).obj (F.obj ((singleFunctor _ 0).obj P))))
    {Q : ModuleCat.{u} D} {J : Type u} [PartialOrder J] [IsDirectedOrder J] [Nonempty J]
    (U : J →o Submodule D Q) (hU : ⨆ j, U j = ⊤)
    (h : ∀ j, IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D (U j))))) :
    IsZero (F.obj ((singleFunctor _ 0).obj Q)) := by
  classical
  suffices H : ∀ (m : ℕ) (n : ℤ), N < n + m → ∀ {Q : ModuleCat.{u} D} (U : J →o Submodule D Q),
      ⨆ j, U j = ⊤ → (∀ j, IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D (U j))))) →
      IsZero ((homologyFunctor _ n).obj (F.obj ((singleFunctor _ 0).obj Q))) from
    isZero_of_homology fun n => H (N - n + 1).toNat n (by omega) U hU h
  intro m
  induction m with
  | zero => exact fun n hn Q _ _ _ => hN Q n (by simpa using hn)
  | succ m ih =>
    intro n hn Q U hU h
    let A := DirectSum J fun j => U j
    let f : A →ₗ[D] Q := DirectSum.toModule D J Q fun j => (U j).subtype
    have hfo (j : J) (u : U j) : f (DirectSum.of (fun j => U j) j u) = u :=
      DirectSum.toModule_lof D (φ := fun j => (U j).subtype) j u
    have hf : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hU, iSup_le_iff]
      exact fun j x hx => ⟨_, hfo j ⟨x, hx⟩⟩
    have hA : IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D A))) :=
      isZero_obj_directSum F (fun j => ModuleCat.of D (U j)) h
    let e (g : J) : A →ₗ[D] A := DFinsupp.filterLinearMap D (fun j => U j) (· ≤ g)
    have he (g : J) (x : A) (hx : ∀ j, x j ≠ 0 → j ≤ g) : e g x = x := DFinsupp.ext fun j => by
      rw [DFinsupp.filterLinearMap_apply, DFinsupp.filter_apply]
      exact ite_eq_left_iff.2 fun hj => (not_not.1 fun h₀ => hj (hx j (Ne.symm h₀)))
    have he' (g : J) (x : A) (j : J) (hj : e g x j ≠ 0) : j ≤ g :=
      of_not_not fun h₀ => hj (DFinsupp.filter_apply_neg x h₀)
    have hfe (g : J) (x : A) : f (e g x) ∈ U g := by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of j u =>
        by_cases hj : j ≤ g
        · rw [show e g (DirectSum.of _ j u) = DirectSum.of _ j u from
            DFinsupp.filter_single_pos _ _ hj, hfo]
          exact U.monotone hj u.2
        · rw [show e g (DirectSum.of _ j u) = 0 from DFinsupp.filter_single_neg _ _ hj, map_zero]
          exact zero_mem _
      | add x y hx hy => simpa using add_mem hx hy
    let K (g : J) : Submodule D (LinearMap.ker f) :=
      (LinearMap.range (e g)).comap (LinearMap.ker f).subtype
    have hK : IsZero ((homologyFunctor _ (n + 1)).obj
        (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D (LinearMap.ker f))))) := by
      refine ih (n + 1) (by push_cast at hn; omega) ⟨K, fun g g' hg => ?_⟩ ?_ fun g => ?_
      · rintro x ⟨y, hy⟩
        exact ⟨x, he g' _ fun j hj => (he' g y j (hy ▸ hj)).trans hg⟩
      · refine eq_top_iff.2 fun x _ => ?_
        obtain ⟨g, hg⟩ := (DFinsupp.support x.1).exists_le
        exact Submodule.mem_iSup_of_mem g
          ⟨x, he g _ fun j hj => hg j (DFinsupp.mem_support_toFun x.1 j |>.2 hj)⟩
      · let B := LinearMap.range (e g)
        have hB : IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D B))) := by
          let r : Retract (ModuleCat.of D B) (ModuleCat.of D A) :=
            { i := ModuleCat.ofHom B.subtype
              r := ModuleCat.ofHom (e g).rangeRestrict
              retract := ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, y, hy⟩ =>
                Subtype.ext (he g x (hy ▸ he' g y)) }
          let r' := (r.map (singleFunctor _ 0)).map F
          exact (IsZero.iff_id_eq_zero _).2 (r'.retract.symm.trans
            (by rw [hA.eq_of_tgt r'.i 0, zero_comp]))
        let p : B →ₗ[D] U g := (f ∘ₗ B.subtype).codRestrict (U g) (by
          rintro ⟨_, y, rfl⟩
          exact hfe g y)
        have hp : Function.Surjective p := fun u =>
          ⟨⟨_, DirectSum.of _ g u, DFinsupp.filter_single_pos _ _ le_rfl⟩, Subtype.ext (hfo g u)⟩
        let i : LinearMap.ker p ≃ₗ[D] K g :=
          { toFun x := ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, x.1.2⟩
            invFun x := ⟨⟨x.1.1, x.2⟩, Subtype.ext x.1.2⟩
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            left_inv _ := rfl
            right_inv _ := rfl }
        exact (isZero_obj_ker F hp hB (h g)).of_iso
          (F.mapIso ((singleFunctor _ 0).mapIso i.toModuleIso.symm))
    exact (HomologySequence.exact₃ _ (F.map_distinguished _
      (LinearMap.shortExact_shortComplexKer hf).singleTriangle_distinguished) n (n + 1)
      rfl).isZero_of_both_zeros (((homologyFunctor _ n).map_isZero hA).eq_of_src _ _)
      (hK.eq_of_tgt _ _)

/-- **Modules that are built from killed ones.** Let a class of submodules contain the unions of its
chains. If for every member that is not the whole module the quotient has a submodule, not zero,
which the functor kills and whose inverse image is a member, the functor kills the module. -/
theorem isZero_obj_of_forall_quotient {N : ℤ}
    (hN : ∀ (P : ModuleCat.{u} D) (n : ℤ), N < n →
      IsZero ((homologyFunctor _ n).obj (F.obj ((singleFunctor _ 0).obj P))))
    {Q : ModuleCat.{u} D} {C : Set (Submodule D Q)}
    (hC : ∀ c ⊆ C, IsChain (· ≤ ·) c → sSup c ∈ C)
    (h : ∀ U ∈ C, U ≠ ⊤ → ∃ V : Submodule D (Q ⧸ U), V ≠ ⊥ ∧ V.comap U.mkQ ∈ C ∧
      IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D V)))) :
    IsZero (F.obj ((singleFunctor _ 0).obj Q)) := by
  let S : Set (Submodule D Q) :=
    {U | U ∈ C ∧ IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D U)))}
  have hS {M M' : Type u} [AddCommGroup M] [Module D M] [AddCommGroup M'] [Module D M']
      (i : M ≃ₗ[D] M') (hM' : IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D M')))) :
      IsZero (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D M))) :=
    hM'.of_iso (F.mapIso ((singleFunctor _ 0).mapIso i.toModuleIso))
  obtain ⟨M, hM, hmax⟩ := zorn_le₀ S fun c hc hc' => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, ⟨sSup_empty (α := Submodule D Q) ▸ hC ∅ (Set.empty_subset _) hc',
        F.map_isZero ((singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_subsingleton _))⟩,
        by simp⟩
    · have : Nonempty c := hne.to_subtype
      have : IsDirectedOrder c := ⟨fun a b => (hc'.total a.2 b.2).elim
        (fun h => ⟨b, h, le_rfl⟩) fun h => ⟨a, le_rfl, h⟩⟩
      refine ⟨sSup c, ⟨hC c (fun _ h => (hc h).1) hc', isZero_obj_of_directed F hN
        (Q := ModuleCat.of D ↥(sSup c))
        ⟨fun j : c => j.1.comap (sSup c).subtype, fun _ _ h => Submodule.comap_mono h⟩
        (eq_top_iff.2 fun x _ => ?_)
        fun j => hS (Submodule.comapSubtypeEquivOfLe (le_sSup j.2)) (hc j.2).2⟩, fun _ => le_sSup⟩
      obtain ⟨y, hy, hxy⟩ := (Submodule.mem_sSup_of_directed hne hc'.directedOn).1 x.2
      exact Submodule.mem_iSup_of_mem ⟨y, hy⟩ hxy
  by_cases hM' : M = ⊤
  · exact hS (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hM'.symm)) hM.2
  obtain ⟨V, hV, hVC, hV'⟩ := h M hM.1 hM'
  let p : V.comap M.mkQ →ₗ[D] V := M.mkQ.restrict fun _ h => h
  have hp : Function.Surjective p := fun v => by
    obtain ⟨x, hx⟩ := M.mkQ_surjective v.1
    exact ⟨⟨x, by rw [Submodule.mem_comap, hx]; exact v.2⟩, Subtype.ext hx⟩
  have hle : M ≤ V.comap M.mkQ := fun x hx => by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).2 hx]
    exact zero_mem V
  let i : LinearMap.ker p ≃ₗ[D] M :=
    { toFun x := ⟨x.1.1, (Submodule.Quotient.mk_eq_zero M).1 (congrArg Subtype.val x.2)⟩
      invFun x := ⟨⟨x, hle x.2⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero M).2 x.2)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  have hM₁ : V.comap M.mkQ ∈ S := ⟨hVC, Triangle.isZero₂_of_isZero₁₃ _ (F.map_distinguished _
    (LinearMap.shortExact_shortComplexKer hp).singleTriangle_distinguished) (hS i hM.2) hV'⟩
  refine (hV (eq_bot_iff.2 fun v hv => ?_)).elim
  obtain ⟨x, rfl⟩ := M.mkQ_surjective v
  exact (Submodule.Quotient.mk_eq_zero M).2 (hmax hM₁ hle hv)

end DerivedCategory

end
