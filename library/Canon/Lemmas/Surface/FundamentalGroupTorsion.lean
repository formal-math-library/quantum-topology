/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.LowGenus
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.SubgroupCover
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.Goldman.Symplectic.SurfaceDuality
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Lemmas.TwistedAlexander.TopDegree

/-!
# The fundamental group of an oriented surface has no torsion

Suppose that the fundamental group of a connected surface which is not compact has an element of
prime order `p`.  The covering of the subgroup which it generates is again a surface which is not
compact, so its homology with coefficients `ℤ/p` vanishes in degree two, and so does its cohomology.
Hence a homomorphism from the fundamental group of the covering to `ℤ/p` lifts to `ℤ/p²`.  But the
isomorphism of a group of order `p` with `ℤ/p` does not.

The groups of closed oriented surfaces are known from their presentations.

## Main results

* `AlgebraicTopology.nontrivial_singularCohomology_two_zmod_of_pow_eq_one`: elements of finite order
  and cohomology of degree two.
* `FundamentalGroup.eq_one_of_pow_eq_one_of_noncompactSpace`: surfaces which are not compact.
* `Surface.eq_one_of_pow_eq_one`: oriented surfaces without boundary.
-/

open CategoryTheory AlgebraicTopology Topology
open scoped Manifold ContDiff

universe u

/-- **Elements of finite order and cohomology of degree two.**  Let a homomorphism from the
fundamental group to `ℤ/m` not vanish on an element `g` with `g ^ m = 1`.  Then it does not lift to
`ℤ/m²`, and the obstruction is a class of degree two with coefficients `ℤ/m`. -/
theorem AlgebraicTopology.nontrivial_singularCohomology_two_zmod_of_pow_eq_one {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] (x : X) (m : ℕ) [NeZero m]
    (χ : Additive (FundamentalGroup X x) →+ ZMod m) (g : FundamentalGroup X x) (hg : g ^ m = 1)
    (hχ : χ (Additive.ofMul g) ≠ 0) : Nontrivial (singularCohomologyB (ZMod m) X (ZMod m) 2) := by
  by_contra hS
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne m)
  have hcomp : ∀ (k n : ℕ) (φ : singularCochain X ℤ n) σ,
      singularCoboundary ℤ X (ZMod k) n (fun σ => (φ σ : ZMod k)) σ =
        (singularCoboundary ℤ X ℤ n φ σ : ZMod k) := fun k n φ σ =>
    congrFun (singularCoboundary_comp_addMonoidHom ℤ (Int.castAddHom (ZMod k)) n φ) σ
  have hring : ∀ (n : ℕ) (φ : singularCochain X (ZMod m) n),
      singularCoboundary (ZMod m) X (ZMod m) n φ = singularCoboundary ℤ X (ZMod m) n φ :=
    fun n φ => funext fun σ => by simp only [singularCoboundary_apply_eq_sum]
  -- a cocycle with the homomorphism, a loop with the class, and the quotient of the coboundary
  obtain ⟨ψ, hψ⟩ := singularCohomologyB.exists_mk_eq
    ((singularCohomologyOneEquivHom ℤ X (ZMod m) x).symm χ)
  obtain ⟨γ, rfl⟩ := exists_fromPath_eq x g
  let ψt : singularCochain X ℤ 1 := fun σ => ((ψ : singularCochain X (ZMod m) 1) σ).val
  have hred : (fun σ => ((ψt σ : ℤ) : ZMod m)) = (ψ : singularCochain X (ZMod m) 1) :=
    funext fun σ => by simp [ψt]
  have hdvd : ∀ σ, (m : ℤ) ∣ singularCoboundary ℤ X ℤ 1 ψt σ := fun σ => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hcomp, hred, mem_singularCocycles_iff.1 ψ.2]
    rfl
  choose θ hθ using hdvd
  have hθc : singularCoboundary ℤ X ℤ 2 θ = 0 := by
    have h2 : (m : ℤ) • singularCoboundary ℤ X ℤ 2 θ = 0 := by
      rw [← map_smul, show (m : ℤ) • θ = singularCoboundary ℤ X ℤ 1 ψt from
        (funext hθ).symm, singularCoboundary_sq_apply]
    exact funext fun σ => (smul_eq_zero.1 (congrFun h2 σ)).resolve_left hm
  -- modulo `m` the quotient is a coboundary, so the cocycle lifts modulo `m ^ 2`
  have hθm : (fun σ => (θ σ : ZMod m)) ∈ singularCocyclesB (ZMod m) X (ZMod m) 2 := by
    rw [mem_singularCocycles_iff, hring]
    funext σ
    rw [hcomp, hθc]
    simp
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (not_nontrivial_iff_subsingleton.1 hS |>.elim (Submodule.Quotient.mk ⟨_, hθm⟩) 0))
  let ηt : singularCochain X ℤ 1 := fun σ => (η σ).val
  have hηt : (fun σ => ((ηt σ : ℤ) : ZMod m)) = η := funext fun σ => by simp [ηt]
  have hc : (fun σ => (((ψt - (m : ℤ) • ηt) σ : ℤ) : ZMod (m ^ 2))) ∈
      singularCocyclesB ℤ X (ZMod (m ^ 2)) 1 := by
    rw [mem_singularCocycles_iff]
    funext σ
    rw [hcomp, map_sub, map_smul]
    have h1 : (m : ℤ) ∣ θ σ - singularCoboundary ℤ X ℤ 1 ηt σ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← hcomp, hηt, ← hring, hη, sub_self]
    obtain ⟨κ, hκ⟩ := h1
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨κ, ?_⟩
    change singularCoboundary ℤ X ℤ 1 ψt σ - (m : ℤ) * singularCoboundary ℤ X ℤ 1 ηt σ = _
    rw [hθ, ← mul_sub, hκ]
    push_cast
    ring
  -- the lift takes a value divisible by `m` on the loop
  have h0 := map_nsmul (singularCohomologyOneEquivHom ℤ X (ZMod (m ^ 2)) x
    (Submodule.Quotient.mk ⟨_, hc⟩)) m
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  rw [← ofMul_pow, hg, ofMul_one, map_zero, singularCohomologyOneEquivHom_mk] at h0
  have h1 : ((m ^ 2 : ℕ) : ℤ) ∣ m * (ψt - (m : ℤ) • ηt) (SingularSimplex.ofPath γ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]
    exact h0.symm
  rw [Nat.cast_pow, pow_two, mul_dvd_mul_iff_left hm] at h1
  have h2 : (m : ℤ) ∣ ψt (SingularSimplex.ofPath γ) :=
    (dvd_sub_left (dvd_mul_right _ _)).1 h1
  refine hχ ?_
  rw [← LinearEquiv.apply_symm_apply (singularCohomologyOneEquivHom ℤ X (ZMod m) x) χ, ← hψ,
    singularCohomologyOneEquivHom_mk, ← hred]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2

namespace FundamentalGroup

/-- A connected surface which is not compact has no fundamental group of prime order. -/
theorem card_ne_prime_of_noncompactSpace {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] [ConnectedSpace Y] [NoncompactSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (y : Y) {p : ℕ} (hp : p.Prime) : Nat.card (FundamentalGroup Y y) ≠ p := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have : PathConnectedSpace Y := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 2) Y
  obtain ⟨χ, g, hg, hχ⟩ := exists_addMonoidHom_zmod_of_mulEquiv hp.two_le
    (mulEquivOfPrimeCardEq h (by simp) : FundamentalGroup Y y ≃* Multiplicative (ZMod p))
  have := nontrivial_singularCohomology_two_zmod_of_pow_eq_one y p χ g hg hχ
  have := subsingleton_singularHomology_of_noncompactSpace (ZMod p) (Y := Y) (n := 2)
    (fun y => ⟨(chartAt (EuclideanHalfSpace 2) y).source, _,
      (chartAt (EuclideanHalfSpace 2) y).open_source, mem_chart_source _ y,
      (chartAt (EuclideanHalfSpace 2) y).isOpenEmbedding_restrict⟩)
    (ModuleCat.of (ZMod p) (ULift.{u} (ZMod p))) ULift.moduleEquiv
  exact not_subsingleton (singularCohomologyB (ZMod p) Y (ZMod p) 2)
    (singularCohomologyB.kronecker_injective_of_field (ZMod p) Y (ZMod p) 2).subsingleton

/-- **The fundamental group of a connected surface which is not compact has no torsion.** -/
theorem eq_one_of_pow_eq_one_of_noncompactSpace {X : Type u} [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [NoncompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {x : X} {γ : FundamentalGroup X x} {k : ℕ} (hk : k ≠ 0) (h : γ ^ k = 1) : γ = 1 := by
  by_contra hγ
  have hfin : IsOfFinOrder γ := isOfFinOrder_iff_pow_eq_one.2 ⟨k, by omega, h⟩
  -- some power has prime order
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (fun h1 => hγ (orderOf_eq_one_iff.1 h1))
  obtain ⟨δ, hδ⟩ : ∃ δ : FundamentalGroup X x, orderOf δ = p :=
    ⟨γ ^ (orderOf γ / p), orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hpd⟩
  -- the covering of the subgroup of this power
  have : PathConnectedSpace X := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 2) X
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) X
  obtain ⟨Y, _, π, hπ, ⟨e, rfl⟩, he⟩ :=
    FloerTheory.BorderedUniqueness.exists_isCoveringMap_monodromy_eq_iff
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) X) x (.zpowers δ)
  have : T2Space Y := hπ.t2Space
  let _ : ChartedSpace (EuclideanHalfSpace 2) Y :=
    ChartedSpace.ofForallExistsChart (EuclideanHalfSpace 2) Y
      (hπ.exists_openPartialHomeomorph_mem_source (EuclideanHalfSpace 2))
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  let C : TopologicalSpace.Opens Y := ⟨connectedComponent e, isOpen_connectedComponent⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : NoncompactSpace C := by
    refine ⟨fun hC => noncompact_univ X ?_⟩
    have hK : IsCompact (π '' (C : Set Y)) :=
      (isCompact_iff_isCompact_univ.2 hC).image hπ.continuous
    rwa [IsClopen.eq_univ ⟨hK.isClosed, hπ.isOpenMap _ C.2⟩
      ⟨_, e, mem_connectedComponent, rfl⟩] at hK
  have hb := Goldman.bijective_map_connectedComponent e ⟨Subtype.val, continuous_subtype_val⟩
    fun _ => rfl
  have hr : (map ⟨π, hπ.continuous⟩ e).range = .zpowers δ := by
    rw [← show mapOfEq ⟨π, hπ.continuous⟩ rfl = map ⟨π, hπ.continuous⟩ e from
      MonoidHom.ext fun β => (mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)]
    exact Subgroup.ext fun β => (IsCoveringMap.mem_range_mapOfEq_iff hπ ⟨e, rfl⟩ β).trans (he β)
  refine card_ne_prime_of_noncompactSpace (Y := C) ⟨e, mem_connectedComponent⟩ hp ?_
  rw [← hδ, ← Nat.card_zpowers, ← hr, Nat.card_congr (Equiv.ofBijective _ hb)]
  exact Nat.card_congr (MonoidHom.ofInjective
    (injective_fundamentalGroup_map_of_isCoveringMap hπ e)).toEquiv

end FundamentalGroup

/-- The fundamental group of a closed oriented surface has no torsion. -/
theorem Surface.IsOfType.eq_one_of_pow_eq_one {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {x : S} {γ : FundamentalGroup S x} {k : ℕ} (hk : k ≠ 0)
    (h : γ ^ k = 1) : γ = 1 := by
  obtain ⟨e⟩ :=
    GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  rw [← map_eq_one_iff e e.injective]
  have h1 : e γ ^ k = 1 := by rw [← map_pow, h, map_one]
  generalize e γ = w at h1
  match g, w, h1 with
  | 0, w, _ =>
    have : Subsingleton (FreeGroup (Fin 0 ⊕ Fin 0)) := inferInstance
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ w
    rw [Subsingleton.elim v 1, map_one]
  | 1, w, h1 =>
    rw [← CharacterVariety.prodToSurfaceGroupOne_surfaceGroupOneToProd w]
    have h2 := congrArg CharacterVariety.surfaceGroupOneToProd h1
    rw [map_pow, map_one] at h2
    have h3 : k • Multiplicative.toAdd (CharacterVariety.surfaceGroupOneToProd w) = 0 := h2
    have h4 : CharacterVariety.surfaceGroupOneToProd w = 1 := (smul_eq_zero.1 h3).resolve_left hk
    rw [h4, map_one]
  | g + 2, w, h1 => exact eq_one_of_pow_eq_one_surfaceRelator (by omega) hk h1

/-- **The fundamental group of an oriented surface without boundary has no torsion.** -/
theorem Surface.eq_one_of_pow_eq_one {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {x : S} {γ : FundamentalGroup S x} {k : ℕ} (hk : k ≠ 0)
    (h : γ ^ k = 1) : γ = 1 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let V : TopologicalSpace.Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace V := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hb := Goldman.bijective_map_connectedComponent x ⟨Subtype.val, continuous_subtype_val⟩
    fun _ => rfl
  obtain ⟨β, rfl⟩ := hb.2 γ
  rw [← map_pow, map_eq_one_iff _ hb.1] at h
  rw [map_eq_one_iff _ hb.1]
  by_cases hV : CompactSpace V
  · have : BoundarylessManifold (𝓡∂ 2) V := ⟨fun _ =>
      (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 BoundarylessManifold.isInteriorPoint⟩
    obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty (o.restrictOpens V)
      ModelWithCorners.Boundaryless.boundary_eq_empty ⟨x, mem_connectedComponent⟩
    refine (hg.of_homeomorph ?_).eq_one_of_pow_eq_one hk h
    exact (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ _)).trans
      (Homeomorph.Set.univ _)
  · have := not_compactSpace_iff.1 hV
    exact FundamentalGroup.eq_one_of_pow_eq_one_of_noncompactSpace (X := V) hk h
