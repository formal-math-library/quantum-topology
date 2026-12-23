/-
The pairing of a boundary component of a piece on the group of the boundary.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.GlobalPairing

/-!
# The pairing on the group of a boundary component

At a label of the sides the pairing of the component is a pairing of homomorphisms to the
integers of the fundamental group of the boundary, along labels in that group.  It is
nondegenerate, transports of the piece give the restrictions from the group of the piece, and a
homeomorphism pulls the homomorphisms back by its map of the boundaries.

## Main definitions

* `LowDimensionalTopology.IsPiece.boundaryPoint`, `LowDimensionalTopology.IsPiece.boundaryHom`.

## Main results

* `LowDimensionalTopology.IsPiece.exists_boundaryLabelling`.
* `LowDimensionalTopology.IsPiece.boundaryHom_comap_sideMap`, `boundaryHom_comap_sideInclusion`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

namespace BoundarySign

/-- The loop homomorphisms of a transport at two points correspond along a path. -/
theorem loopValueHom_equivOfPath {X : Type} [TopologicalSpace X] {A : Type} [CommGroup A]
    (σ : PathTransport X A) {p q : X} (δ : Path p q) (l : FundamentalGroup X p) :
    loopValueHom σ q (fundamentalGroupMulEquivOfPath δ l) = loopValueHom σ p l := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  rw [show fundamentalGroupMulEquivOfPath δ (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans (γ.trans δ))) from
    rfl]
  refine (loopValueHom_mk σ _).trans (Eq.trans ?_ (loopValueHom_mk σ γ).symm)
  rw [σ.map_trans, σ.map_trans, PathTransport.toFun_symm]
  simp [mul_comm]

/-- Every homomorphism to a commutative group is that of a transport. -/
theorem exists_loopValueHom_eq {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {A : Type}
    [CommGroup A] {p : X} (c : FundamentalGroup X p →* A) :
    ∃ ρ : PathTransport X A, loopValueHom ρ p = c :=
  ⟨(closedUpTransport fun y => PathConnectedSpace.somePath p y).map c,
    loopValueHom_map_closedUpTransport _ c⟩

/-- The pairing is additive in the second homomorphism. -/
theorem cupPairing_mul_right {G : Type*} [Group G] {T U : List (List ℕ)} {s : List Bool}
    {l : ℕ → ℕ → G} (c e e' : G →* Multiplicative ℤ) :
    cupPairing T s U l c (e * e') = cupPairing T s U l c e + cupPairing T s U l c e' := by
  rw [cupPairing, cupPairing, cupPairing, chainValue, chainValue, chainValue, ← chainEval_add]
  refine congrArg _ (funext fun u => ?_)
  cases U.any fun v => decide (v = u) <;> simp [cup, mul_add]

end BoundarySign

namespace IsPiece

variable {x y : PieceInput} (hx : IsPiece x) (hy : IsPiece y)

/-- The point of a label on the boundary. -/
abbrev boundaryPoint {v : ℕ} (hv : SameMember x.sides v v) : manifoldBoundary 3 x.space :=
  hx.boundaryEquiv.symm (labelVertex hv)

/-- The homomorphism of a transport of the sides on the loops of the boundary. -/
def boundaryHom (σ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ))
    (p : manifoldBoundary 3 x.space) :
    FundamentalGroup (manifoldBoundary 3 x.space) p →* Multiplicative ℤ :=
  loopValueHom (σ.comap ⟨hx.boundaryEquiv, hx.boundaryEquiv.continuous⟩) p

include hx in
/-- A boundary point lies in the component of a label. -/
theorem exists_label_mem_connectedComponent (p : manifoldBoundary 3 x.space) :
    ∃ (v : ℕ) (hv : SameMember x.sides v v), hx.boundaryPoint hv ∈ connectedComponent p := by
  obtain ⟨k, rep, hmem, -, hjoin⟩ := exists_classReps x.1 (sideList x.1)
  obtain ⟨j, ⟨γ⟩, -⟩ := hjoin (hx.boundaryEquiv p)
  refine ⟨rep j, hmem j, ?_⟩
  have hγ := γ.map hx.boundaryEquiv.symm.continuous
  rw [connectedComponent_eq ((isPreconnected_range hγ.continuous).subset_connectedComponent
    ⟨1, hγ.target.trans (hx.boundaryEquiv.symm_apply_apply p)⟩ ⟨0, rfl⟩ : hγ 0 ∈ _)]
  simpa [boundaryPoint] using mem_connectedComponent (x := hγ 0)

include hx in
/-- **The pairing of a component on the group of the boundary**: along some labels it is the cup
pairing, every homomorphism is that of a transport and each non-trivial one has a partner. -/
theorem exists_boundaryLabelling {v : ℕ} (hv : SameMember x.sides v v) :
    ∃ l : ℕ → ℕ → FundamentalGroup (manifoldBoundary 3 x.space) (hx.boundaryPoint hv),
      IsLabelling (sideList x.1) l ∧
      (∀ σ τ, x.classPairing v σ τ = cupPairing (tetraList x.1) x.2.1 (sideList x.1) l
        (hx.boundaryHom σ _) (hx.boundaryHom τ _)) ∧
      (∀ c, ∃ σ, hx.boundaryHom σ (hx.boundaryPoint hv) = c) ∧
      (∀ c, c ≠ 1 → ∃ e, cupPairing (tetraList x.1) x.2.1 (sideList x.1) l c e ≠ 0) ∧
      ∃ c : FundamentalGroup (manifoldBoundary 3 x.space) (hx.boundaryPoint hv) →*
        Multiplicative ℤ, c ≠ 1 := by
  obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hx.isSignedSurface hv
  let x₀ : classSpace x.1.1 (sideList x.1) v :=
    labelVertex (sameMember_classList hv ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩)
  let q : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  let j : C(classSpace x.1.1 (sideList x.1) v, manifoldBoundary 3 x.space) :=
    ⟨fun p => hx.boundaryEquiv.symm (classInclusion x.1.1 (sideList x.1) v p),
      hx.boundaryEquiv.symm.continuous.comp (classInclusion _ _ _).continuous⟩
  let κ : FundamentalGroup (classSpace x.1.1 (sideList x.1) v) x₀ →*
      FundamentalGroup (manifoldBoundary 3 x.space) (hx.boundaryPoint hv) :=
    FundamentalGroup.map j x₀
  have hκσ : ∀ σ, loopValueHom (σ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀ =
      (hx.boundaryHom σ (hx.boundaryPoint hv)).comp κ := fun σ => MonoidHom.ext fun p => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    refine (loopValueHom_mk _ γ).trans (Eq.trans ?_ (loopValueHom_mk
      (σ.comap ⟨hx.boundaryEquiv, hx.boundaryEquiv.continuous⟩) (γ.map j.continuous)).symm)
    exact congrArg (·⁻¹) (toFun_congr σ _ _ fun t => (hx.boundaryEquiv.apply_symm_apply _).symm)
  have hκs : Function.Surjective κ := fun w => by
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
    have hmem : ∀ t, (hx.boundaryEquiv (δ t) : Fin (x.1.1 + 1) → ℝ) ∈
        classSpace x.1.1 (sideList x.1) v := fun t => by
      refine (mem_classSpace_iff hx.isSignedSurface hv _).2 ?_
      have h : Joined (hx.boundaryEquiv (hx.boundaryPoint hv)) (hx.boundaryEquiv (δ t)) :=
        ⟨((δ.subpath 0 t).cast δ.source.symm rfl).map hx.boundaryEquiv.continuous⟩
      rwa [Homeomorph.apply_symm_apply] at h
    let δ' : Path x₀ x₀ :=
      { toFun := fun t => ⟨_, hmem t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext ((congrArg (fun p => (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ))
          δ.source).trans rfl)
        target' := Subtype.ext ((congrArg (fun p => (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ))
          δ.target).trans rfl) }
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ'),
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        hx.boundaryEquiv.symm_apply_apply (δ t)))⟩
  have hex : ∀ c, ∃ σ, hx.boundaryHom σ (hx.boundaryPoint hv) = c := fun c => by
    obtain ⟨σ, hσ⟩ := exists_transport_loopValueHom hx hv x₀ (c.comp κ)
    exact ⟨σ, (MonoidHom.cancel_right hκs).1 ((hκσ σ).symm.trans hσ)⟩
  have hpair : ∀ σ τ, x.classPairing v σ τ = cupPairing (tetraList x.1) x.2.1 (sideList x.1)
      (fun a b => κ (classLabel q a b)) (hx.boundaryHom σ _) (hx.boundaryHom τ _) := fun σ τ => by
    rw [classPairing_eq_cupPairing hx hv q, hκσ, hκσ, cupPairing_comp]
  refine ⟨fun a b => κ (classLabel q a b), fun u hu => by
    rw [← map_mul]
    exact congrArg κ (isLabelling_classLabel q hx.isSignedSurface u hu), hpair, hex,
    fun c hc => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := hex c
    obtain ⟨τ, hτ⟩ := exists_classPairing_ne_zero hx hv (x₀ := x₀) (σ := σ) (by
      rw [hκσ, hσ]
      exact fun h => hc ((MonoidHom.cancel_right hκs).1 (h.trans (MonoidHom.one_comp κ).symm)))
    exact ⟨hx.boundaryHom τ _, hσ ▸ hpair σ τ ▸ hτ⟩
  · obtain ⟨c, hc⟩ := hx.exists_hom_int_classSpace hv x₀
    obtain ⟨σ, hσ⟩ := exists_transport_loopValueHom hx hv x₀ c
    refine ⟨hx.boundaryHom σ _, fun h => hc ?_⟩
    rw [← hσ, hκσ, h, MonoidHom.one_comp]

include hx in
/-- Transports of the piece give the restrictions of the homomorphisms of its group. -/
theorem boundaryHom_comap_sideInclusion (ρ : PathTransport x.space (Multiplicative ℤ))
    (p : manifoldBoundary 3 x.space) :
    hx.boundaryHom (ρ.comap x.sideInclusion) p = (loopValueHom ρ (p : x.space)).comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ p) := MonoidHom.ext fun l => by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  refine (loopValueHom_mk _ γ).trans (Eq.trans ?_
    (loopValueHom_mk ρ (γ.map continuous_subtype_val)).symm)
  exact congrArg (·⁻¹) (toFun_congr ρ _ _ fun _ => rfl)

include hx hy in
/-- **A homeomorphism pulls back by its map of the boundaries.** -/
theorem boundaryHom_comap_sideMap (h : x.space ≃ₜ y.space)
    (e : manifoldBoundary 3 x.space ≃ₜ manifoldBoundary 3 y.space)
    (he : ∀ z : manifoldBoundary 3 x.space, h z = e z)
    (σ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ))
    {p : manifoldBoundary 3 x.space} {q : manifoldBoundary 3 y.space} (δ : Path (e p) q) :
    hx.boundaryHom (σ.comap (hx.sideMap hy h : C(_, _))) p = (hy.boundaryHom σ q).comp
      ((fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp
        (FundamentalGroup.map (e : C(manifoldBoundary 3 x.space, manifoldBoundary 3 y.space)) p)) :=
  MonoidHom.ext fun l => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
    refine (loopValueHom_mk _ γ).trans (Eq.trans ?_
      (loopValueHom_equivOfPath (σ.comap ⟨hy.boundaryEquiv, hy.boundaryEquiv.continuous⟩) δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map e.continuous)))).symm)
    refine Eq.trans ?_ (loopValueHom_mk _ (γ.map e.continuous)).symm
    refine congrArg (·⁻¹) (toFun_congr σ _ _ fun t => Subtype.ext ?_)
    show ((hx.sideMap hy h (hx.boundaryEquiv (γ t))) : Fin (y.1.1 + 1) → ℝ) = _
    rw [← hx.coe_sideMap hy h (hx.boundaryEquiv (γ t)) (γ t).1 rfl, he]
    rfl

end IsPiece

end LowDimensionalTopology

end
