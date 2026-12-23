/-
The duality between a class and a loop, carried into a larger space and group.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.InducedGeneration
import Canon.Lemmas.TopologicalTheories.Rank.Survival.LoopBoundary

/-!
# Duality of a class and a loop after induction

An identity of conjugate linear functionals which see only finitely many values of a cochain
passes from cochains over `ℂ[H]` to cochains over `ℂ[Γ]`, as finitely many values meet finitely
many cosets.  So a class dual to a loop in a space with system in `H` is dual to the image of the
loop in a space that contains it, up to the change of trivialisation at the base point.

## Main results

* `FarTopology.Rank.dual_induced`: the transfer.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing SingularSimplex MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] {Γ H : Type} [Group Γ] [CommGroup H]
  {f : H →* Γ} {aH : singularCochain M H 1}

/-- The values of a chain see a cochain only on the support of the chain. -/
theorem chainValue_congr {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ →₀ MonoidAlgebra ℂ Γ}
    {φ φ' : singularCochain M (MonoidAlgebra ℂ Γ) n} (h : ∀ σ ∈ c.support, φ σ = φ' σ) :
    chainValue n c φ = chainValue n c φ' := by
  rw [← c.sum_single, map_finsuppSum, Finsupp.sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [chainValue_single, chainValue_single, h σ hσ]

/-- The value of a chain is additive in the cochain. -/
theorem chainValue_cochain_add {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ →₀ MonoidAlgebra ℂ Γ)
    (φ φ' : singularCochain M (MonoidAlgebra ℂ Γ) n) :
    chainValue n c (φ + φ') = chainValue n c φ + chainValue n c φ' := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, Pi.add_apply, h, h']; abel
  | single σ b => simp only [chainValue_single, Pi.add_apply, adjointElement_add, add_mul]

/-- The value of a chain on a translate of a cochain from the subgroup. -/
theorem chainValue_smul_mapCochain {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ →₀ MonoidAlgebra ℂ H) (r : MonoidAlgebra ℂ Γ)
    (φ : singularCochain M (MonoidAlgebra ℂ H) n) :
    chainValue n (Finsupp.mapRange.addMonoidHom
        (MonoidAlgebra.mapDomainRingHom ℂ f).toAddMonoidHom c) (op r • mapCochain f φ) =
      adjointElement r * MonoidAlgebra.mapDomainRingHom ℂ f (chainValue n c φ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, Pi.add_apply, h, h', mul_add]
  | single σ b =>
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, chainValue_single,
      chainValue_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op, adjointElement_mul,
      mapCochain, map_mul, adjointElement_mapDomainRingHom, mul_assoc]
    rfl

/-- **Induction of a duality.** If a class is dual to a loop over `ℂ[H]` then it is over `ℂ[Γ]`,
in every space containing the first with system changed by `u` at the points. -/
theorem dual_induced (hf : Function.Injective f) (g : C(M, Y)) {a : singularCochain Y Γ 1}
    (u : M → Γ) (hu : Twisted.gauge u (pullCochain g a) = fun σ => f (aH σ))
    {zM : singularChain M 3} {εH : singularCochain M (MonoidAlgebra ℂ H) 2}
    {εY : singularCochain Y (MonoidAlgebra ℂ Γ) 2}
    (hεY : Rho.gaugeCochain u (pullCochain g εY) = mapCochain f εH) {x : M} (γ : Path x x)
    {rH : MonoidAlgebra ℂ H} (hdual : (fun ψ => cupValue aH 1 2 3 zM ψ εH) -
      (fun ψ => loopValue γ ψ * rH) ∈ boundaryFunctionals aH 1) :
    (fun ψ => cupValue a 1 2 3 (Finsupp.mapDomain
        ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋3⦌)) zM) ψ εY) -
      (fun ψ => loopValue (γ.map g.continuous) ψ *
        (MonoidAlgebra.single (u x) 1 * MonoidAlgebra.mapDomainRingHom ℂ f rH)) ∈
        boundaryFunctionals a 1 := by
  classical
  obtain ⟨c, hc⟩ := mem_boundaryFunctionals.1 hdual
  set a' : singularCochain M Γ 1 := fun σ => f (aH σ) with ha'
  set cΓ := Finsupp.mapRange.addMonoidHom
    (MonoidAlgebra.mapDomainRingHom ℂ f).toAddMonoidHom c with hcΓ
  have hterm : ∀ (r : MonoidAlgebra ℂ Γ) (ψ : singularCochain M (MonoidAlgebra ℂ H) 1),
      cupValue a' 1 2 3 zM (op r • mapCochain f ψ) (mapCochain f εH) -
          adjointElement ((op r • mapCochain f ψ) (ofPath γ)) *
            MonoidAlgebra.mapDomainRingHom ℂ f rH =
        chainValue 2 cΓ (equivariantCoboundary a' (op r • mapCochain f ψ)) := fun r ψ => by
    have hsmul : equivariantCoboundary a' (op r • mapCochain f ψ) =
        op r • mapCochain f (equivariantCoboundary aH ψ) :=
      ((twistedCoboundary a' 1).map_smul _ _).trans
        (congrArg (op r • ·) (equivariantCoboundary_mapCochain f ψ))
    have hv := hc ψ
    simp only [Pi.sub_apply, loopValue] at hv
    rw [hsmul, hcΓ, chainValue_smul_mapCochain, ← hv, map_sub, mul_sub, cupValue_smul_left,
      unop_op, cupValue_mapCochain, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op,
      adjointElement_mul, mapCochain, adjointElement_mapDomainRingHom, map_mul, mul_assoc]
  -- the identity for all cochains over the larger group on `M`
  have key : ∀ φ : singularCochain M (MonoidAlgebra ℂ Γ) 1,
      cupValue a' 1 2 3 zM φ (mapCochain f εH) -
          adjointElement (φ (ofPath γ)) * MonoidAlgebra.mapDomainRingHom ℂ f rH =
        chainValue 2 cΓ (equivariantCoboundary a' φ) := by
    intro φ
    let S : Finset ((TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌) :=
      insert (ofPath γ) (zM.support.image (fun σ =>
        (TopCat.toSSet.obj (TopCat.of M)).map (frontFace 1 3).op σ) ∪
        c.support.biUnion fun σ => Finset.univ.image fun i : Fin 3 =>
          (TopCat.toSSet.obj (TopCat.of M)).δ i σ)
    obtain ⟨T, hT, hval⟩ := exists_cosetSupported (f := f) (fun σ : S => φ σ.1)
    let φT : singularCochain M (MonoidAlgebra ℂ Γ) 1 := ∑ h ∈ T,
      op (MonoidAlgebra.single h (1 : ℂ)) • mapCochain f (cosetCoordinate hf h φ)
    have hφT : ∀ σ ∈ S, φT σ = φ σ := fun σ hσ => by
      simp only [φT, Finset.sum_apply]
      exact (eq_sum_coordinates hf hT (hval ⟨σ, hσ⟩)).symm
    have hfront : cupValue a' 1 2 3 zM φ (mapCochain f εH) =
        cupValue a' 1 2 3 zM φT (mapCochain f εH) := by
      rw [cupValue_apply, cupValue_apply, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun σ hσ => ?_
      simp only [twistedCup]
      rw [hφT _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨σ, hσ, rfl⟩)))]
    have hbdry : chainValue 2 cΓ (equivariantCoboundary a' φ) =
        chainValue 2 cΓ (equivariantCoboundary a' φT) := by
      refine chainValue_congr fun σ hσ => ?_
      have hσc : σ ∈ c.support := Finsupp.support_mapRange (hf := map_zero _) hσ
      have hmem : ∀ i : Fin 3, φT ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) =
          φ ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) := fun i =>
        hφT _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨σ, hσc, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)))
      simp only [equivariantCoboundary, hmem]
    rw [hfront, hbdry, ← hφT _ (Finset.mem_insert_self _ _)]
    simp only [φT]
    clear hfront hbdry hφT hval hT φT
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Pi.zero_apply, adjointElement_zero, zero_mul, sub_zero]
      rw [show cupValue a' 1 2 3 zM (0 : singularCochain M (MonoidAlgebra ℂ Γ) 1)
          (mapCochain f εH) = 0 by
        rw [← sub_self (0 : singularCochain M (MonoidAlgebra ℂ Γ) 1), cupValue_sub_left, sub_self]]
      have h0 := chainValue_cochain_add cΓ (0 : singularCochain M (MonoidAlgebra ℂ Γ) 2) 0
      rw [add_zero] at h0
      rw [show equivariantCoboundary a' (0 : singularCochain M (MonoidAlgebra ℂ Γ) 1) = 0 from
        map_zero (twistedCoboundary a' 1)]
      exact (left_eq_add.1 h0).symm
    | insert h T hh ih =>
      rw [Finset.sum_insert hh, cupValue_add_left, Pi.add_apply, adjointElement_add,
        add_mul, add_sub_add_comm, ih, show ∀ x y, equivariantCoboundary a' (x + y) =
          equivariantCoboundary a' x + equivariantCoboundary a' y from
            (twistedCoboundary a' 1).map_add, chainValue_cochain_add]
      rw [hterm]
  -- push the chain to `Y` and undo the change of trivialisation
  let d : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ → MonoidAlgebra ℂ Γ →+
      ((TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌ →₀ MonoidAlgebra ℂ Γ) := fun σ =>
    (Finsupp.singleAddHom ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋2⦌) σ)).comp
      (AddMonoidHom.mulLeft (MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0))) 1))
  refine mem_boundaryFunctionals.2 ⟨Finsupp.liftAddHom d cΓ, fun φ => ?_⟩
  have hpush : ∀ (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ →₀ MonoidAlgebra ℂ Γ)
      (ψ : singularCochain Y (MonoidAlgebra ℂ Γ) 2),
      chainValue 2 (Finsupp.liftAddHom d e) ψ =
        chainValue 2 e (Rho.gaugeCochain u (pullCochain g ψ)) := fun e ψ => by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add e e' h h' => simp only [map_add, Pi.add_apply, h, h']
    | single σ b =>
      rw [Finsupp.liftAddHom_apply_single, chainValue_single]
      simp only [d, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, AddMonoidHom.coe_mulLeft,
        chainValue_single, Rho.gaugeCochain, adjointElement_mul, adjointElement_single, inv_inv,
        map_one, mul_assoc]
  rw [hpush, ← equivariantCoboundary_pullCochain, ← Rho.equivariantCoboundary_gaugeCochain, hu,
    ← key,
    ← hεY, ← hu, Rho.cupValue_gaugeCochain u 1 2 zM rfl, Pi.sub_apply, cupValue_map]
  congr 1
  have hγ : (TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋1⦌) (ofPath γ) =
      ofPath (γ.map g.continuous) := ext_toMap fun s => by
    rw [toMap_ofPath]
    show g (toMap (ofPath γ) s) = _
    rw [toMap_ofPath]
    rfl
  have hx : toMap (ofPath γ) (stdSimplex.vertex 0) = x := by
    rw [toMap_ofPath]
    simp
  simp only [loopValue, Rho.gaugeCochain, pullCochain, hγ, hx, adjointElement_mul,
    adjointElement_single, inv_inv, map_one, mul_assoc]

end FarTopology.Rank

end
