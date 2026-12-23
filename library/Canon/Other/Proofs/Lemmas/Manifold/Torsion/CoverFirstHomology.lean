import Canon.Other.Proofs.KnotPolynomial.AlexanderModule
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderModule
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex

/-!
# The first homology of the maximal abelian covering

The group of the covering is the commutator subgroup of the group `G` of the space, so its first
homology is `G'/G''`: the Alexander module at any element `u`, whose variable then acts as the
deck transformation of the inverse class of `u`.

## Main results

* `Canon.MaximalAbelianCover.exists_alexanderModuleEquiv`
-/

noncomputable section

open scoped LaurentPolynomial
open Topology

namespace Canon.MaximalAbelianCover

variable {X : Type} [TopologicalSpace X] {x : X} (P : MaximalAbelianCover X x)

/-- The projection of the covering, as a continuous map. -/
abbrev projMap : C(P.Total, X) := ⟨P.proj, P.isQuotientCoveringMap.isCoveringMap.continuous⟩

/-- A deck transformation has no fixed point unless it is trivial. -/
theorem eq_one_of_smul_eq {g : Abelianization (FundamentalGroup X x)} {e : P.Total}
    (h : g • e = e) : g = 1 :=
  have := P.isQuotientCoveringMap.isCancelSMul
  IsCancelSMul.right_cancel g 1 e (h.trans (one_smul _ e).symm)

variable {e₀ : P.Total} (he : P.proj e₀ = x)

/-- The covering is injective on fundamental groups. -/
theorem injective_mapOfEq :
    Function.Injective (FundamentalGroup.mapOfEq P.projMap (x := e₀) he) := fun γ γ' h => by
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at h
  have hcast : ∀ {y : X} (h : P.proj e₀ = y)
      (a b : Path.Homotopic.Quotient (P.proj e₀) (P.proj e₀)),
      a.cast h.symm h.symm = b.cast h.symm h.symm → a = b := by
    rintro y rfl a b hab
    simpa using hab
  exact P.isQuotientCoveringMap.isCoveringMap.injective_path_homotopic_map e₀ e₀
    (hcast he _ _ h)

/-- The image of the group of the covering is the commutator subgroup. -/
theorem range_mapOfEq :
    (FundamentalGroup.mapOfEq P.projMap (x := e₀) he).range =
      commutator (FundamentalGroup X x) := by
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  let e : P.proj ⁻¹' {x} := ⟨e₀, he⟩
  rw [← Abelianization.ker_of]
  ext c
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨γ, rfl⟩
    refine P.eq_one_of_smul_eq (e := e₀) ((P.monodromy_eq _ e).symm.trans ?_)
    refine congrArg Subtype.val (hcov.monodromy_eq_of_map_eq (ex := e) (ey := e) γ ?_)
    rw [FundamentalGroup.mapOfEq_apply]
    exact ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  · intro hc
    have h : hcov.monodromy c e = e :=
      Subtype.ext ((P.monodromy_eq c e).trans (by rw [hc, one_smul]))
    refine ⟨FundamentalGroup.fromPath
      ((hcov.liftPathQuotient c e).cast rfl (congrArg Subtype.val h).symm), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    show Path.Homotopic.Quotient.cast (((hcov.liftPathQuotient c e).cast _ _).map P.projMap) _ _ = _
    rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
    refine (congrArg (fun q => Path.Homotopic.Quotient.cast q _ _)
      (hcov.map_liftPathQuotient c e)).trans ?_
    exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- The group of the covering is the commutator subgroup of the group of the space. -/
def groupEquivCommutator :
    FundamentalGroup P.Total e₀ ≃* commutator (FundamentalGroup X x) :=
  (MonoidHom.ofInjective (P.injective_mapOfEq he)).trans
    (MulEquiv.subgroupCongr (P.range_mapOfEq he))

/-- The equivalence with the commutator subgroup is the map induced by the projection. -/
theorem coe_groupEquivCommutator (γ : FundamentalGroup P.Total e₀) :
    (P.groupEquivCommutator he γ : FundamentalGroup X x) =
      FundamentalGroup.mapOfEq P.projMap he γ :=
  rfl

/-- A loop of the covering translated by the class of `u⁻¹` and joined back to the base point lies
over the conjugate by `u`, and has the translated class in homology. -/
theorem exists_translatedLoop (u : FundamentalGroup X x) (γ : FundamentalGroup P.Total e₀) :
    haveI := P.pathConnected
    ∃ γ' : FundamentalGroup P.Total e₀,
      FundamentalGroup.mapOfEq P.projMap he γ' =
          u * FundamentalGroup.mapOfEq P.projMap he γ * u⁻¹ ∧
        (Hurewicz.toHomology e₀).hom (abelianizedClass γ') =
          singularHomologyMap 1
            ⟨fun e => (Abelianization.of u)⁻¹ • e,
              P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul _⟩
            ((Hurewicz.toHomology e₀).hom (abelianizedClass γ)) := by
  have := P.pathConnected
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  let e : P.proj ⁻¹' {x} := ⟨e₀, he⟩
  let g : C(P.Total, P.Total) := ⟨fun e => (Abelianization.of u)⁻¹ • e,
    P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul _⟩
  have hge : P.proj (g e₀) = x := (P.isQuotientCoveringMap.map_smul _).trans he
  have hend : g e₀ = (hcov.monodromy (u⁻¹ :) e : P.Total) :=
    ((P.monodromy_eq u⁻¹ e).trans (by rw [map_inv]; rfl)).symm
  obtain ⟨δ, hδ⟩ : ∃ δ : Path.Homotopic.Quotient e₀ (g e₀),
      (δ.map P.projMap).cast he.symm hge.symm = (u⁻¹ :) := by
    refine ⟨(hcov.liftPathQuotient (u⁻¹ :) e).cast rfl hend, ?_⟩
    rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
    refine (congrArg (fun q => Path.Homotopic.Quotient.cast q _ _)
      (hcov.map_liftPathQuotient (u⁻¹ :) e)).trans ?_
    exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)
  refine ⟨FundamentalGroup.fromPath
    (δ.trans ((Path.Homotopic.Quotient.map γ g).trans δ.symm)), ?_, ?_⟩
  · rw [show u = (u⁻¹)⁻¹ from (inv_inv u).symm, inv_inv (u⁻¹), ← hδ,
      FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    induction δ using Quotient.inductionOn with | _ d
    induction γ using Quotient.inductionOn with | _ q
    show Path.Homotopic.Quotient.mk (((d.trans ((q.map g.continuous).trans d.symm)).map
        P.projMap.continuous).cast he.symm he.symm) =
      Path.Homotopic.Quotient.mk (((d.map P.projMap.continuous).cast he.symm hge.symm).trans
        (((q.map P.projMap.continuous).cast he.symm he.symm).trans
          ((d.map P.projMap.continuous).cast he.symm hge.symm).symm))
    refine congrArg _ (Path.ext (funext fun s => ?_))
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.cast_coe, Path.symm_apply]
    split_ifs <;> first | rfl | exact P.isQuotientCoveringMap.map_smul _
  · rw [Hurewicz.toHomology_naturality]
    apply (ModuleCat.mono_iff_injective ((singularChainComplex P.Total).homologyι 1)).1
      inferInstance
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Hurewicz.toHomology_ι e₀))
      (abelianizedClass _)).trans (Eq.trans ?_
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Hurewicz.toHomology_ι (g e₀)))
          (AbelianizedFundamentalGroup.map g e₀ (abelianizedClass γ))).symm)
    show Hurewicz.quotientClass (Path.Homotopic.Quotient.trans _ _) =
      Hurewicz.quotientClass (Path.Homotopic.Quotient.map γ g)
    rw [Hurewicz.quotientClass_trans, Hurewicz.quotientClass_trans, Hurewicz.quotientClass_symm]
    abel

/-- The Alexander module at `u` is the first homology of the maximal abelian covering, and a
power of its variable acts as the deck transformation of the opposite power of the class of `u`. -/
theorem exists_alexanderModuleEquiv (u : FundamentalGroup X x) :
    ∃ f : AlexanderModule u ≃+ singularHomology 1 P.Total,
      ∀ (n : ℤ) (m : AlexanderModule u), f ((LaurentPolynomial.T n : ℤ[T;T⁻¹]) • m) =
        singularHomologyMap 1 ⟨fun e => Abelianization.of u ^ (-n) • e,
          P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul _⟩ (f m) := by
  have := P.pathConnected
  obtain ⟨e₀, he⟩ := P.isQuotientCoveringMap.surjective x
  let α := (P.groupEquivCommutator he).symm.abelianizationCongr.toAdditive
  let f : AlexanderModule u ≃+ singularHomology 1 P.Total :=
    α.trans (Hurewicz.hurewiczIso e₀).toLinearEquiv.toAddEquiv
  have hf : ∀ c, f (AlexanderModule.mk u c) =
      (Hurewicz.toHomology e₀).hom (abelianizedClass ((P.groupEquivCommutator he).symm c)) :=
    fun c => rfl
  refine ⟨f, fun n m => ?_⟩
  obtain ⟨c, rfl⟩ := AlexanderModule.mk_surjective _ m
  obtain ⟨γ, rfl⟩ := (P.groupEquivCommutator he).surjective c
  obtain ⟨γ', h', hh⟩ := P.exists_translatedLoop he (u ^ n) γ
  rw [AlexanderModule.T_smul_mk_val u n _ (P.groupEquivCommutator he γ')
    (by rw [coe_groupEquivCommutator, coe_groupEquivCommutator, h']), hf, hf,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hh]
  simp only [map_zpow, zpow_neg]

end Canon.MaximalAbelianCover

end
