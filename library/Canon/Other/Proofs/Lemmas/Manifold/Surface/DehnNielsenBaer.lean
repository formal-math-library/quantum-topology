import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BandIso
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.DualBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.NonseparatingBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable

/-!
# The theorem of Dehn, Nielsen and Baer: isomorphisms come from homeomorphisms

An isomorphism of the fundamental groups of two closed connected orientable surfaces that are not
simply connected is, up to a change of base point, induced by a homeomorphism.

## Main results

* `Canon.exists_homeomorph_inducing`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Path.Homotopic (Quotient)

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem mapOfEq_equivOfPath {x x' : X} {y : Y} (q : Path x x') (f : C(X, Y))
    (h : f x' = y) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fundamentalGroupMulEquivOfPath q a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((q.map f.continuous).cast rfl h.symm)
        (FundamentalGroup.map f x a) := by
  subst h
  induction a using Path.Homotopic.Quotient.ind with | mk α => ?_
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => by
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl))

private theorem equivOfPath_trans_symm {x y z : X} (p : Path x y) (c : Path z y)
    (a : FundamentalGroup X x) (b : FundamentalGroup X z)
    (h : FundamentalGroup.fundamentalGroupMulEquivOfPath p a =
      FundamentalGroup.fundamentalGroupMulEquivOfPath c b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans c.symm) a = b := by
  replace h : (Path.Homotopic.Quotient.mk p).symm.trans (a.toPath.trans (.mk p)) =
    (Path.Homotopic.Quotient.mk c).symm.trans (b.toPath.trans (.mk c)) := h
  have h' := congrArg (fun q => ((Path.Homotopic.Quotient.mk c).trans q).trans
    (Path.Homotopic.Quotient.mk c).symm) h
  show (Path.Homotopic.Quotient.mk (p.trans c.symm)).symm.trans
    (a.toPath.trans (.mk (p.trans c.symm))) = b
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, quotient_trans_symm,
    Path.Homotopic.Quotient.trans_assoc] at h' ⊢
  simpa [← Path.Homotopic.Quotient.trans_assoc, quotient_symm_symm] using h'
end

/-- An isomorphism of the fundamental groups of closed connected orientable surfaces of positive
genus is induced by a homeomorphism, up to the path that carries the base point. -/
theorem exists_homeomorph_inducing {F S : Type} [TopologicalSpace F] [TopologicalSpace S]
    [ConnectedSpace F] [ConnectedSpace S]
    (hF : IsClosedTopologicalManifold 2 F) (hS : IsClosedTopologicalManifold 2 S)
    (hFo : IsOrientableManifold 2 F) (hSo : IsOrientableManifold 2 S)
    {x : F} {y : S} [Nontrivial (FundamentalGroup F x)]
    (ψ : FundamentalGroup F x ≃* FundamentalGroup S y) :
    ∃ (g : F ≃ₜ S) (q : Path (g x) y), ∀ a,
      FundamentalGroup.fundamentalGroupMulEquivOfPath q (FundamentalGroup.map (g : C(F, S)) x a) =
        ψ a := by
  have := hF.compactSpace
  have := hF.t2Space
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨cF, _⟩ := exists_chartedSpace_isManifold_of_surface hF.interior_eq_univ
  obtain ⟨cS, _⟩ := exists_chartedSpace_isManifold_of_surface hS.interior_eq_univ
  obtain ⟨oF⟩ := hFo.isSmoothlyOrientable (n := 2) (M := F)
  obtain ⟨oS⟩ := hSo.isSmoothlyOrientable (n := 2) (M := S)
  let F₀ : ClosedOrientedManifold 2 := { carrier := F, orientation := oF }
  let S₀ : ClosedOrientedManifold 2 := { carrier := S, orientation := oS }
  have : ConnectedSpace F₀.carrier := ‹ConnectedSpace F›
  have : ConnectedSpace S₀.carrier := ‹ConnectedSpace S›
  have : Nontrivial (FundamentalGroup S y) := ψ.toEquiv.symm.nontrivial
  have hS1 : ¬ SimplyConnectedSpace S₀.carrier := fun h => by
    have : SimplyConnectedSpace S := h
    exact not_subsingleton (FundamentalGroup S y) inferInstance
  obtain ⟨e', he', hsep⟩ := S₀.exists_nonseparating_band hS1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c⟩ := (PathConnectedSpace.joined y (e' (0, 0)) : Joined y (e' (0, 0)))
  obtain ⟨e, he, q, hcore, Lc, hfibre, hclass⟩ := exists_dualBand F₀ S₀ he' hsep (x₀ := x)
    (ψ.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath c))
  obtain ⟨g, hg, hgψ⟩ := exists_homeomorph_of_dualBand F₀ S₀ he he' hsep _ hcore
    (fun ℓ' hℓ' => by
      rw [show ℓ' = he'.coreLoop from Path.ext (funext hℓ')]
      exact he'.not_isOfFinOrder_coreLoop hS1 hsep) Lc hfibre hclass
  refine ⟨g, ((q.map g.continuous).cast rfl hg.symm).trans c.symm, fun a =>
    equivOfPath_trans_symm _ c _ _ ?_⟩
  refine ((mapOfEq_equivOfPath q (g : C(F, S)) hg a).symm.trans (hgψ _)).trans ?_
  show FundamentalGroup.fundamentalGroupMulEquivOfPath c
    (ψ ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm _)) = _
  rw [MulEquiv.symm_apply_apply]

end Canon
