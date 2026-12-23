/-
Every closed oriented surface has a Lagrangian subgroup of its first integral cohomology.
-/
import Canon.Bordism.IntegralLagrangian
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Lagrangian subgroups exist

The first integral cohomology of a closed surface is finitely generated, so in the summand of
each connected component there is a subgroup which is maximal among the isotropic ones.  The
summands are independent, so the sum of these subgroups is a Lagrangian subgroup.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one`: cup pairings exist.
* `FarTopology.ConformalBlocks.CurveGlueing.eq_zero_of_componentClasses`: the summands of the
  components are independent.
* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCupLagrangian`: Lagrangian subgroups exist.
-/

open AlgebraicTopology BordismB Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- A closed oriented surface has a cup product pairing with coefficients in every commutative
ring. -/
theorem exists_isCupPairing_one (R : Type*) [CommRing R] (S : ClosedOrientedManifold (1 + 1)) :
    ∃ β : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1),
      S.IsCupPairing R β := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  have hz0 := Manifold.IsFundamentalCycle.boundary_eq_zero hz
  have hzero : ∀ θ ∈ singularCoboundariesB R S.carrier R (1 + 1),
      Finsupp.linearCombination ℤ θ z = 0 := by
    intro θ hθ
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
    rw [linearCombination_singularCoboundary_eq, hz0, map_zero]
  let P : singularCocyclesB R S.carrier R 1 →ₗ[R] singularCocyclesB R S.carrier R 1 →ₗ[R] R :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of S.carrier)) (LinearMap.mul R R) 1 1).compr₂
      (cochainEval R R z)).domRestrict₁₂ _ _
  exact ⟨P.liftQ₂ _ _ (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_left (LinearMap.mul R R) hφ ψ.2)))
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_right (LinearMap.mul R R) ψ.2 hφ))),
    z, hz, fun φ ψ => rfl⟩

/-- A class in the summand of a component which vanishes on the component is zero. -/
theorem eq_zero_of_componentClasses {S : ClosedOrientedManifold 2} {p : S.carrier}
    {x : singularCohomologyB ℤ S.carrier ℤ 1} (hx : x ∈ S.componentClasses p)
    (h : singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p), S.carrier)) x = 0) :
    x = 0 := by
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun y γ => ?_
  have key : ∀ (U : Set S.carrier), (∀ t, γ t ∈ U) → singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, S.carrier)) x = 0 →
      singularCohomologyB.evalLoop ℤ ℤ γ x = 0 := by
    intro U hU h0
    have hy : y ∈ U := γ.source ▸ hU 0
    let δ : Path (⟨y, hy⟩ : U) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨γ t, hU t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have e := singularCohomologyB.evalLoop_map (R := ℤ) (A := ℤ)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, S.carrier)) δ x
    rw [h0, map_zero] at e
    exact e.symm
  have hsub := (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩
  by_cases hy : y ∈ connectedComponent p
  · exact key _ (fun t => connectedComponent_eq hy ▸ hsub (mem_range_self t)) h
  · refine key (connectedComponent p)ᶜ (fun t ht => hy ?_) (LinearMap.mem_ker.1 hx)
    rw [connectedComponent_eq ht, ← connectedComponent_eq (hsub (mem_range_self t))]
    exact mem_connectedComponent

/-- A class in the summand of a component restricts to zero on every other component. -/
theorem map_val_eq_zero_of_componentClasses {S : ClosedOrientedManifold 2} {p p' : S.carrier}
    (hpp : connectedComponent p ≠ connectedComponent p')
    {x : singularCohomologyB ℤ S.carrier ℤ 1} (hx : x ∈ S.componentClasses p) :
    singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p'), S.carrier)) x = 0 := by
  have hsub : connectedComponent p' ⊆ (connectedComponent p)ᶜ := fun z hz hz' =>
    hpp ((connectedComponent_eq hz').trans (connectedComponent_eq hz).symm)
  let i : C(↥(connectedComponent p'), ↥(connectedComponent p)ᶜ) :=
    ⟨inclusion hsub, continuous_inclusion hsub⟩
  have e := LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 1
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, S.carrier)) i) x
  refine Eq.trans (show _ = singularCohomologyB.map ℤ ℤ 1
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, S.carrier)).comp i) x
    from rfl) (e.trans ?_)
  rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]

/-- **Every closed oriented surface has a Lagrangian subgroup.** -/
theorem exists_isCupLagrangian (S : ClosedOrientedManifold 2) :
    ∃ L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1), S.IsCupLagrangian L := by
  classical
  obtain ⟨β, hβ⟩ := exists_isCupPairing_one ℤ S
  have hfin : Module.Finite ℤ (singularCohomologyB ℤ S.carrier ℤ 1) :=
    finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.carrier
  have hmax : ∀ c : ConnectedComponents S.carrier, ∃ M,
      M ∈ {N : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1) |
        N ≤ S.componentClasses (Quotient.out c) ∧ ∀ a ∈ N, ∀ b ∈ N, β a b = 0} ∧
      ∀ N ∈ {N : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1) |
        N ≤ S.componentClasses (Quotient.out c) ∧ ∀ a ∈ N, ∀ b ∈ N, β a b = 0}, ¬ M < N :=
    fun c => set_has_maximal_iff_noetherian.2 inferInstance _
      ⟨⊥, bot_le, fun a ha b _ => by
        rw [(Submodule.mem_bot ℤ).1 ha, map_zero, LinearMap.zero_apply]⟩
  choose M hM hMmax using hmax
  have := S.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  have hcomp : ∀ {z z' : S.carrier}, connectedComponent z = connectedComponent z' →
      S.componentClasses z = S.componentClasses z' := by
    intro z z' h
    have e : ∀ U V : Set S.carrier, U = V →
        LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, S.carrier))) =
        LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Vᶜ, S.carrier))) := by
      rintro U V rfl
      rfl
    exact e _ _ h
  have hout : ∀ z : S.carrier,
      connectedComponent (Quotient.out (z : ConnectedComponents S.carrier)) =
        connectedComponent z :=
    fun z => ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hpart : ∀ c : ConnectedComponents S.carrier,
      (⨆ c', M c') ⊓ S.componentClasses (Quotient.out c) = M c := by
    refine fun c => le_antisymm ?_ (le_inf (le_iSup M c) (hM c).1)
    rintro x ⟨hx, hxc⟩
    obtain ⟨f, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) M x).1
      (by simpa using hx)
    suffices (∑ i, (f i : singularCohomologyB ℤ S.carrier ℤ 1)) = f c by rw [this]; exact (f c).2
    refine sub_eq_zero.1 (eq_zero_of_componentClasses
      (sub_mem hxc ((hM c).1 (f c).2)) ?_)
    rw [map_sub, map_sum, Finset.sum_eq_single c, sub_self]
    · intro c' _ hc'
      refine map_val_eq_zero_of_componentClasses (fun h => hc' ?_) ((hM c').1 (f c').2)
      rw [← Quotient.out_eq c', ← Quotient.out_eq c]
      exact ConnectedComponents.coe_eq_coe.2 h
    · simp
  refine ⟨⨆ c, M c, β, hβ, ?_, fun z => ?_⟩
  · refine le_antisymm (iSup_le fun c => ?_) (iSup_le fun _ => inf_le_left)
    exact le_iSup_of_le (Quotient.out c) (hpart c).ge
  · set c : ConnectedComponents S.carrier := (z : ConnectedComponents S.carrier) with hc
    have hH : S.componentClasses z = S.componentClasses (Quotient.out c) := hcomp (hout z).symm
    refine (LinearMap.BilinForm.isLagrangianB_restrict_comap_congr β hH _).2 ⟨?_, ?_⟩
    · intro a ha b hb
      exact (hM c).2 _ ((hpart c).le ⟨ha, a.2⟩) _ ((hpart c).le ⟨hb, b.2⟩)
    · intro N hN hiso a ha
      have hmem : N.map (S.componentClasses (Quotient.out c)).subtype ∈
          {N : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1) |
            N ≤ S.componentClasses (Quotient.out c) ∧ ∀ a ∈ N, ∀ b ∈ N, β a b = 0} :=
        ⟨Submodule.map_subtype_le _ _, by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact hiso a ha b hb⟩
      have hle : M c ≤ N.map (S.componentClasses (Quotient.out c)).subtype := fun v hv =>
        ⟨⟨v, (hM c).1 hv⟩, hN (le_iSup M c hv), rfl⟩
      have heq := eq_of_le_of_not_lt hle (hMmax c _ hmem)
      refine le_iSup M c ?_
      rw [heq]
      exact ⟨a, ha, rfl⟩

end FarTopology.ConformalBlocks.CurveGlueing

end
