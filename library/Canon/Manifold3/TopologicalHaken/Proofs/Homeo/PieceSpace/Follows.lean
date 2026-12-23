/-
A realised isomorphism of mirror groups, read on the walks of the sides.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.BoundaryModel

/-!
# A homeomorphism that follows a map of mirror groups

A homeomorphism of pieces follows a map of their presented mirror groups when, at each label of
the sides, the mirror goes to a conjugate of the mirror at a label joined to the image, and the
closed boundary walks there go, mirrors forgotten, to conjugate walks with the same values of
corresponding transports.  A homeomorphism realising an isomorphism of mirror groups follows it.

## Main definitions and results

* `LowDimensionalTopology.FollowsMap`.
* `LowDimensionalTopology.followsMap_of_isRealisedBy`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology

variable {x y : PieceInput} {hx : IsPiece x} {hy : IsPiece y} {a b : ℕ}
  {P Q : List (List ℕ)}

/-- A homeomorphism follows a map of mirror groups at the labels of the sides. -/
def FollowsMap (hx : IsPiece x) (hy : IsPiece y) (hP : treeTest x.1 a P = true)
    (hQ : treeTest y.1 b Q = true)
    (Ψ : listedGroup (mirrorPresentation x.1 P (sideList x.1)) →*
      listedGroup (mirrorPresentation y.1 Q (sideList y.1))) (h : x.space ≃ₜ y.space) : Prop :=
  ∀ (v : ℕ) (hv : SameMember x.sides v v), ∃ (w : ℕ) (hw : SameMember y.sides w w)
    (z : listedGroup (mirrorPresentation y.1 Q (sideList y.1))),
    Joined (hx.sideMap hy h (labelVertex hv)) (labelVertex hw) ∧
    Ψ (mirrorVal x.1 P (sideList x.1) v) = z * mirrorVal y.1 Q (sideList y.1) w * z⁻¹ ∧
    ∀ l, isWalk x.sides v v l → ∃ L, isWalk y.sides w w L ∧
      foldHom hQ (sideList y.1) (Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P l))) =
        foldHom hQ (sideList y.1) z * walkElt y.1 Q L * (foldHom hQ (sideList y.1) z)⁻¹ ∧
      ∀ σ' : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ),
        walkSum (x.edgeValue (σ'.comap (hx.sideMap hy h : C(_, _)))) l =
          walkSum (y.edgeValue σ') L

/-- The value of a transport on a reversed path. -/
theorem toFun_symm_eq_inv {X G : Type*} [TopologicalSpace X] [Group G] (σ : PathTransport X G)
    {p q : X} (γ : Path p q) : σ.toFun γ.symm = (σ.toFun γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← σ.map_trans,
    σ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩, σ.map_refl]

variable {hP : treeTest x.1 a P = true} {hQ : treeTest y.1 b Q = true}

/-- A loop of the boundary at a chosen label in the model, by a walk of its value. -/
theorem BoundaryModel.equivOfPath_eq (B : BoundaryModel hx hP) (j : Fin B.num)
    (η : Path (labelVertex (B.rep_mem j)) (labelVertex (B.rep_mem j))) {l : List ℕ}
    (hη : (labelTransport x.sides).toFun η = walkVal (stepVal x.sides) l) :
    fundamentalGroupMulEquivOfPath (B.path j)
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (B.point j)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (η.map hx.boundaryEquiv.symm.continuous)))) =
      (loopEquiv hP (treeTest_iff.1 hP).2.1).symm (walkElt x.1 P l)⁻¹ := by
  have hL : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  rw [MulEquiv.eq_symm_apply]
  refine (loopEquiv_conjPath hP _ (B.path j) (B.path_value j)
    ((η.map hx.boundaryEquiv.symm.continuous).map continuous_subtype_val)).trans ?_
  refine congrArg (·⁻¹) ?_
  refine (congrArg (toListed x.1 P) (labelTransport_inclusion hL η)).trans ?_
  rw [show (labelTransport (x.1.1, sideList x.1)).toFun η = walkVal (stepVal x.sides) l from hη,
    subHom_walkVal]
  rfl

/-- The map on the sides through the map of the boundaries. -/
theorem coe_sideMap_boundary (h : x.space ≃ₜ y.space)
    (e : Canon.manifoldBoundary 3 x.space ≃ₜ Canon.manifoldBoundary 3 y.space)
    (he : ∀ z : Canon.manifoldBoundary 3 x.space, h z = e z) (z : tetrahedraSpace x.sides) :
    hx.sideMap hy h z = hy.boundaryEquiv (e (hx.boundaryEquiv.symm z)) := by
  refine Subtype.ext ?_
  show ((h _ : y.space) : Fin (y.1.1 + 1) → ℝ) = _
  rw [hy.coe_boundaryEquiv, ← he]
  rfl

/-- The image of a closed walk at a chosen label, brought to a chosen label. -/
theorem exists_imageWalk (B : BoundaryModel hx hP) (B' : BoundaryModel hy hQ)
    (h : x.space ≃ₜ y.space)
    (e : Canon.manifoldBoundary 3 x.space ≃ₜ Canon.manifoldBoundary 3 y.space)
    (he : ∀ z : Canon.manifoldBoundary 3 x.space, h z = e z) (j : Fin B.num) (k : Fin B'.num)
    (δ : Path (e (B.point j)) (B'.point k)) {l : List ℕ}
    (hl : isWalk x.sides (B.rep j) (B.rep j) l) :
    ∃ (L : List ℕ) (ω : FundamentalGroup (Canon.manifoldBoundary 3 x.space) (B.point j)),
      isWalk y.sides (B'.rep k) (B'.rep k) L ∧
      fundamentalGroupMulEquivOfPath (B.path j)
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (B.point j) ω) =
        (loopEquiv hP (treeTest_iff.1 hP).2.1).symm (walkElt x.1 P l)⁻¹ ∧
      fundamentalGroupMulEquivOfPath (B'.path k)
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (B'.point k)
            (fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map
              (e : C(Canon.manifoldBoundary 3 x.space, Canon.manifoldBoundary 3 y.space))
                (B.point j) ω))) =
        (loopEquiv hQ (treeTest_iff.1 hQ).2.1).symm (walkElt y.1 Q L)⁻¹ ∧
      ∀ τ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ),
        walkSum (x.edgeValue (τ.comap (hx.sideMap hy h : C(_, _)))) l =
          walkSum (y.edgeValue τ) L := by
  obtain ⟨η, hη⟩ := exists_path_of_walk hl (B.rep_mem j) (B.rep_mem j)
  let ηB := η.map hx.boundaryEquiv.symm.continuous
  let η'B : Path (B'.point k) (B'.point k) := δ.symm.trans ((ηB.map e.continuous).trans δ)
  let η' : Path (labelVertex (B'.rep_mem k)) (labelVertex (B'.rep_mem k)) :=
    (η'B.map hy.boundaryEquiv.continuous).cast (Homeomorph.apply_symm_apply _ _).symm
      (Homeomorph.apply_symm_apply _ _).symm
  obtain ⟨L, hL', hLv⟩ := exists_walk_of_path η'
  refine ⟨L, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ηB), hL',
    B.equivOfPath_eq j η hη, ?_, fun τ => ?_⟩
  · have h2 := B'.equivOfPath_eq k η' hLv
    have heq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (η'.map hy.boundaryEquiv.symm.continuous)) = fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.map (e : C(Canon.manifoldBoundary 3 x.space,
            Canon.manifoldBoundary 3 y.space)) (B.point j)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ηB))) :=
      Eq.trans (b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η'B))
        (congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
          (Path.ext (funext fun t => hy.boundaryEquiv.symm_apply_apply (η'B t))))
        rfl
    rwa [heq] at h2
  · apply Multiplicative.ofAdd.injective
    rw [← x.toFun_eq_walkSum _ hl η hη, ← y.toFun_eq_walkSum τ hL' η' hLv]
    let δg := δ.map hy.boundaryEquiv.continuous
    have hη'e : τ.toFun η' = τ.toFun ((δg.symm).trans
        (((ηB.map e.continuous).map hy.boundaryEquiv.continuous).trans δg)) :=
      VanKampen.congr_of_forall_eq (fun _ _ q => τ.toFun q) _ _ fun t => by
        show (η'B.map hy.boundaryEquiv.continuous) t = _
        simp only [η'B, δg, Path.map_trans, ← Path.map_symm]
    rw [hη'e, τ.map_trans, τ.map_trans, toFun_symm_eq_inv, mul_comm (τ.toFun _) (τ.toFun δg),
      inv_mul_cancel_left]
    exact VanKampen.congr_of_forall_eq (fun _ _ q => τ.toFun q) _ _ fun t =>
      coe_sideMap_boundary h e he (η t)

/-- **A homeomorphism follows what it realises.** -/
theorem followsMap_of_isRealisedBy (B : BoundaryModel hx hP) (B' : BoundaryModel hy hQ)
    (Ψ : listedGroup (mirrorPresentation x.1 P (sideList x.1)) ≃*
      listedGroup (mirrorPresentation y.1 Q (sideList y.1)))
    {σ : Fin B.num ≃ Fin B'.num} {h : x.space ≃ₜ y.space}
    {e : Canon.manifoldBoundary 3 x.space ≃ₜ Canon.manifoldBoundary 3 y.space}
    {p : Path (h (labelVertex (treeTest_iff.1 hP).2.1)) (labelVertex (treeTest_iff.1 hQ).2.1)}
    (hr : IsRealisedBy (B.equiv.symm.trans (Ψ.trans B'.equiv)) σ h e p) :
    FollowsMap hx hy hP hQ Ψ.toMonoidHom h := by
  intro v hv
  obtain ⟨j, ⟨m, hm⟩, -⟩ := B.exists_walk v hv
  obtain ⟨d, δ, hd, hδ⟩ := hr.exists_boundary j
  set M := mirrorIncl hP (sideList x.1) (walkElt x.1 P m) with hMdef
  set d₀ := B'.equiv.symm d with hd₀
  set w := B'.rep (σ j)
  have hL : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have hj : Ψ (mirrorVal x.1 P (sideList x.1) (B.rep j)) =
      d₀ * mirrorVal y.1 Q (sideList y.1) w * d₀⁻¹ := by
    apply B'.equiv.injective
    rw [map_mul, map_mul, map_inv, hd₀, B'.equiv.apply_symm_apply, B'.equiv_mirror, ← hd,
      MulEquiv.trans_apply, MulEquiv.trans_apply, ← B.equiv_mirror j, B.equiv.symm_apply_apply]
  refine ⟨w, B'.rep_mem (σ j), (Ψ M)⁻¹ * d₀, ?_, ?_, ?_⟩
  · have hjv : Joined (labelVertex (B.rep_mem j)) (labelVertex hv) :=
      (joined_iff_exists_walk _ hv).2 ⟨m, hm⟩
    refine (hjv.symm.map (hx.sideMap hy h).continuous).trans ?_
    rw [coe_sideMap_boundary h e hr.restrict]
    exact ⟨(δ.map hy.boundaryEquiv.continuous).cast rfl (Homeomorph.apply_symm_apply _ _).symm⟩
  · rw [MulEquiv.coe_toMonoidHom, mirrorVal_eq_conj_of_walk hP hm, map_mul, map_mul, map_inv, hj,
      ← hMdef, mul_inv_rev, inv_inv]
    simp only [mul_assoc]
  intro l hl
  obtain ⟨hmr, hmrv⟩ := isWalk_reverse hm
  obtain ⟨h₁, -⟩ := isWalk_append hm hl
  obtain ⟨h₂, -⟩ := isWalk_append h₁ hmr
  set l' := m ++ l.tail ++ m.reverse.tail
  have hval : walkElt x.1 P l' = walkElt x.1 P m * walkElt x.1 P l * (walkElt x.1 P m)⁻¹ := by
    rw [walkElt_append (isWalk_of_sublist hL h₁) (isWalk_of_sublist hL hmr),
      walkElt_append (isWalk_of_sublist hL hm) (isWalk_of_sublist hL hl),
      walkElt_reverse (isWalk_of_sublist hL hm)]
  obtain ⟨L, ω, hL', hω, hω', hτ⟩ := exists_imageWalk B B' h e hr.restrict j (σ j) δ h₂
  refine ⟨L, hL', ?_, fun τ => ?_⟩
  · -- the equation in the group of the space
    have h1 := hδ ω
    erw [hω, hω'] at h1
    have htb := hr.toBase_eq (B.equiv (mirrorIncl hP (sideList x.1) (walkElt x.1 P l')))
    rw [B.toBase_equiv, foldHom_mirrorIncl, MulEquiv.trans_apply, MulEquiv.trans_apply,
      B.equiv.symm_apply_apply, B'.toBase_equiv] at htb
    set φ := loopEquiv hQ (treeTest_iff.1 hQ).2.1
    rw [map_inv, map_inv, map_inv, ← htb] at h1
    have htd : MirrorGroup.toBase _ d = φ.symm (foldHom hQ (sideList y.1) d₀) := by
      rw [← B'.toBase_equiv, hd₀, B'.equiv.apply_symm_apply]
    rw [htd, map_inv, ← map_inv φ.symm, ← map_inv φ.symm, ← map_inv φ.symm, ← map_mul,
      ← map_mul] at h1
    have h3 := inv_inj.1 ((φ.symm.injective h1).trans
      (show _ = (foldHom hQ (sideList y.1) d₀ * walkElt y.1 Q L *
        (foldHom hQ (sideList y.1) d₀)⁻¹)⁻¹ by group))
    rw [hval, map_mul, map_mul, map_inv, ← hMdef, map_mul, map_mul, map_inv, map_mul, map_mul,
      map_inv] at h3
    rw [MulEquiv.coe_toMonoidHom, map_mul (foldHom hQ _) (Ψ M)⁻¹, map_inv (foldHom hQ _)]
    calc _ = (foldHom hQ (sideList y.1) (Ψ M))⁻¹ * (foldHom hQ (sideList y.1) (Ψ M) *
          foldHom hQ (sideList y.1) (Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P l))) *
          (foldHom hQ (sideList y.1) (Ψ M))⁻¹) * foldHom hQ (sideList y.1) (Ψ M) := by group
      _ = _ := by rw [h3]; group
  · rw [← hτ τ, walkSum_append (x.isMemberCocycle_edgeValue _) h₁ hmr,
      walkSum_append (x.isMemberCocycle_edgeValue _) hm hl,
      walkSum_reverse (x.isMemberCocycle_edgeValue _) hm]
    ring

end LowDimensionalTopology

end
