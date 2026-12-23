/-
Isomorphisms of mirror groups and homeomorphisms.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Irreducible
import Canon.Lemmas.FundamentalGroup.PeripheralIso
import Canon.Lemmas.LowDimensionalTopology.Mirror.Rigidity
import Canon.Lemmas.LowDimensionalTopology.Mirror.Transport
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.BoundaryExtension
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Involution

/-!
# Mirror groups and homeomorphisms

Two compact connected orientable irreducible 3-manifolds with π₁-injective boundary without
spheres are homeomorphic exactly when their mirror groups are isomorphic; the homeomorphism carries
the boundary components as the isomorphism carries the mirrors, and on each component it induces
the isomorphism read in the centraliser of the mirror.

## Main definitions

* `LowDimensionalTopology.boundaryGroups`: the groups of chosen boundary points along chosen paths.
* `LowDimensionalTopology.IsRealisedBy`: a homeomorphism realises an isomorphism of mirror groups.

## Main results

* `LowDimensionalTopology.exists_homeomorph_of_mulEquiv_mirrorGroup`
* `LowDimensionalTopology.exists_mulEquiv_mirrorGroup_of_homeomorph`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath peripheralSubgroupB)
open Canon (IsIrreducible IsOrientableManifold IsPi1Injective manifoldBoundary)

namespace LowDimensionalTopology

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- The inclusion of the boundary. -/
private abbrev bdry (M : Type) [TopologicalSpace M] : C(manifoldBoundary 3 M, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A homeomorphism of the boundaries as a map. -/
private abbrev bmap (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N) :
    C(manifoldBoundary 3 M, manifoldBoundary 3 N) :=
  e

/-- The groups carried by chosen boundary points along chosen paths. -/
abbrev boundaryGroups {x : M} {ι : Type} (a : ι → manifoldBoundary 3 M)
    (γ : ∀ j, Path (a j : M) x) : ι → Subgroup (FundamentalGroup M x) :=
  fun j => peripheralSubgroupB _ (a j) (γ j)

variable {x : M} {y : N} {ι ι' : Type} {a : ι → manifoldBoundary 3 M}
  {γ : ∀ j, Path (a j : M) x} {a' : ι' → manifoldBoundary 3 N} {γ' : ∀ j, Path (a' j : N) y}

/-- A homeomorphism `h` with restriction `e` to the boundaries realises an isomorphism of mirror
groups along the path `p` and the bijection `σ` of the chosen points when it induces the map of
the base groups, and each mirror goes to a conjugate of its partner by an element over which the
restriction to the component, transported into the partner, induces the isomorphism. -/
structure IsRealisedBy
    (Ψ : MirrorGroup (boundaryGroups a γ) ≃* MirrorGroup (boundaryGroups a' γ')) (σ : ι ≃ ι')
    (h : M ≃ₜ N) (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N) (p : Path (h x) y) : Prop where
  restrict : ∀ z : manifoldBoundary 3 M, h z = e z
  toBase_eq : ∀ g, MirrorGroup.toBase _ (Ψ g) = fundamentalGroupMulEquivOfPath p
    (FundamentalGroup.map (h : C(M, N)) x (MirrorGroup.toBase _ g))
  exists_boundary : ∀ j, ∃ (d : MirrorGroup (boundaryGroups a' γ')) (δ : Path (e (a j)) (a' (σ j))),
    Ψ (MirrorGroup.mirror _ j) = d * MirrorGroup.mirror _ (σ j) * d⁻¹ ∧
      ∀ l : FundamentalGroup (manifoldBoundary 3 M) (a j),
        fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (h : C(M, N)) x
            (fundamentalGroupMulEquivOfPath (γ j) (FundamentalGroup.map (bdry M) _ l))) =
          MirrorGroup.toBase _ d * fundamentalGroupMulEquivOfPath (γ' (σ j))
            (FundamentalGroup.map (bdry N) _ (fundamentalGroupMulEquivOfPath δ
              (FundamentalGroup.map (bmap e) _ l))) * (MirrorGroup.toBase _ d)⁻¹

/-- The restriction of a homeomorphism to a boundary component, read along the paths. -/
theorem map_equivOfPath_boundary (h : M ≃ₜ N)
    (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N)
    (he : ∀ z : manifoldBoundary 3 M, h z = e z) (p : Path (h x) y)
    {z : manifoldBoundary 3 M} {w : manifoldBoundary 3 N} (q : Path (z : M) x)
    (q' : Path (w : N) y) (s : Path y y) (δ : Path (e z) w)
    (hh : Path.Homotopic ((q.map h.continuous).trans p)
      (((δ.map continuous_subtype_val).trans (q'.trans s)).cast (he z) rfl))
    (l : FundamentalGroup (manifoldBoundary 3 M) z) :
    fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (h : C(M, N)) x
        (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map (bdry M) z l))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk s) *
          fundamentalGroupMulEquivOfPath q' (FundamentalGroup.map (bdry N) w
            (fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map (bmap e) z l))) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk s))⁻¹ := by
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  have hcongr := FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hh
  refine (DFunLike.congr_fun hcongr _).trans ?_
  have hmap := equivOfPath_cast_map
    (show (h : C(M, N)).comp (bdry M) = (bdry N).comp (bmap e) from ContinuousMap.ext he)
    ((δ.map continuous_subtype_val).trans (q'.trans s)) l
  have hcomp : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (f : C(B, C)) (g : C(A, B)) (c : A) (k : FundamentalGroup A c),
      FundamentalGroup.map f (g c) (FundamentalGroup.map g c k) =
        FundamentalGroup.map (f.comp g) c k := by
    intro A B C _ _ _ f g c k
    induction k using Path.Homotopic.Quotient.ind with | mk k => rfl
  refine Eq.trans (congrArg _ (hcomp (h : C(M, N)) (bdry M) z l)) (hmap.trans ?_)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  rw [← hcomp (bdry N) (bmap e) z l]
  rfl

variable (hMo : IsOrientableManifold 3 M) (hNo : IsOrientableManifold 3 N)

include hMo in
/-- A compact connected orientable irreducible 3-manifold with boundary and no boundary sphere has
a group without elements of finite order. -/
theorem eq_one_of_isOfFinOrder_of_boundary [CompactSpace M] [ConnectedSpace M]
    (hM : IsIrreducible M) (hb : (manifoldBoundary 3 M).Nonempty)
    (hns : ∀ a : manifoldBoundary 3 M,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (g : FundamentalGroup M x) (hg : IsOfFinOrder g) : g = 1 := by
  have := hMo.1.t2Space
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hMo.1)
  let := cs
  have := hMo.1.1
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := IsManifold.of_le (I := (𝓡∂ 3)) (M := M) (m := 1) (n := ∞) (by simp)
  have := NormalSurfaces.Haken.infinite_fundamentalGroup_of_boundary hMo hb (fun z hz =>
    ⟨fun f => (hns ⟨z, hz⟩).false ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr (connectedComponentIn_eq_image hz).symm).trans f))⟩) x
  exact Manifold3.eq_one_of_isOfFinOrder_of_irreducible
    (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hMo) hM.toManifold3 hg

include hMo hNo in
/-- An isomorphism of mirror groups is realised by a homeomorphism. -/
theorem exists_homeomorph_of_mulEquiv_mirrorGroup [CompactSpace M] [ConnectedSpace M]
    [CompactSpace N] [ConnectedSpace N] [Nonempty ι] [Nonempty ι']
    (hM : IsIrreducible M) (hN : IsIrreducible N)
    (hMi : IsPi1Injective (manifoldBoundary 3 M)) (hNi : IsPi1Injective (manifoldBoundary 3 N))
    (hns : ∀ a : manifoldBoundary 3 M,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hns' : ∀ a : manifoldBoundary 3 N,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (ha : Bijective fun j => ConnectedComponents.mk (a j))
    (ha' : Bijective fun j => ConnectedComponents.mk (a' j))
    (Ψ : MirrorGroup (boundaryGroups a γ) ≃* MirrorGroup (boundaryGroups a' γ')) :
    ∃ (σ : ι ≃ ι') (h : M ≃ₜ N) (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N)
      (p : Path (h x) y), IsRealisedBy Ψ σ h e p := by
  have j₀ : ι := Classical.arbitrary ι
  have k₀ : ι' := Classical.arbitrary ι'
  obtain ⟨φ, σ, d, hφ, hd, hH⟩ := MirrorGroup.exists_mulEquiv_base
    (eq_one_of_isOfFinOrder_of_boundary hMo hM ⟨a j₀, (a j₀).2⟩ hns)
    (eq_one_of_isOfFinOrder_of_boundary hNo hN ⟨a' k₀, (a' k₀).2⟩ hns')
    Ψ
  choose s hs using fun j => Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (MirrorGroup.toBase (boundaryGroups a' γ') (d j)))
  have hper : ∀ j, (peripheralSubgroupB _ (a j) (γ j)).map φ.toMonoidHom =
      peripheralSubgroupB _ (a' (σ j)) ((γ' (σ j)).trans (s j)) := by
    intro j
    rw [FundamentalGroup.peripheralSubgroup_trans_loop]
    ext g
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have h1 := hH j (φ.symm g)
    rw [φ.apply_symm_apply] at h1
    rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (s j)) =
      MirrorGroup.toBase (boundaryGroups a' γ') (d j) from hs j]
    exact h1
  obtain ⟨h, e, he, p, hp, hδ⟩ := exists_homeomorph_of_boundary_pairing hM hN hMo hNo hMi hNi hns
    φ a γ (a' ∘ σ) (fun j => (γ' (σ j)).trans (s j)) ha (ha'.comp σ.bijective) hper
  refine ⟨σ, h, e, p, he, fun g => (hφ g).trans (hp _), fun j => ?_⟩
  obtain ⟨δ, hδ⟩ := hδ j
  refine ⟨d j, δ, hd j, fun l => ?_⟩
  rw [map_equivOfPath_boundary h e he p (γ j) (γ' (σ j)) (s j) δ hδ l]
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (s j)) =
    MirrorGroup.toBase (boundaryGroups a' γ') (d j) from hs j]

omit hMo hNo in
/-- A homeomorphism gives an isomorphism of mirror groups, of the same parity, that it
realises. -/
theorem exists_mulEquiv_mirrorGroup_of_homeomorph (h : M ≃ₜ N)
    (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N)
    (he : ∀ z : manifoldBoundary 3 M, h z = e z) (σ : ι ≃ ι')
    (hσ : ∀ j, Joined (e (a j)) (a' (σ j))) (p : Path (h x) y) :
    ∃ Ψ : MirrorGroup (boundaryGroups a γ) ≃* MirrorGroup (boundaryGroups a' γ'),
      IsRealisedBy Ψ σ h e p ∧
        ∀ g, MirrorGroup.parity _ (Ψ g) = MirrorGroup.parity _ g := by
  let φ : FundamentalGroup M x ≃* FundamentalGroup N y :=
    (MulEquiv.ofBijective (FundamentalGroup.map (h : C(M, N)) x)
      (FundamentalGroup.map_homeomorph_bijective h x)).trans (fundamentalGroupMulEquivOfPath p)
  let δ := fun j => (hσ j).somePath
  let s : ι → Path y y := fun j => ((γ' (σ j)).symm.trans
    (((δ j).map continuous_subtype_val).symm.trans
      (((γ j).map h.continuous).trans p |>.cast (he (a j)).symm rfl)))
  have hhom : ∀ j, Path.Homotopic (((γ j).map h.continuous).trans p)
      ((((δ j).map continuous_subtype_val).trans ((γ' (σ j)).trans (s j))).cast (he (a j))
        rfl) := by
    intro j
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_cast]
    simp only [s, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  let c : ι → FundamentalGroup N y := fun j =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (s j))
  have hkey : ∀ j l, φ (fundamentalGroupMulEquivOfPath (γ j) (FundamentalGroup.map (bdry M) _ l)) =
      c j * fundamentalGroupMulEquivOfPath (γ' (σ j)) (FundamentalGroup.map (bdry N) _
        (fundamentalGroupMulEquivOfPath (δ j) (FundamentalGroup.map (bmap e) (a j) l))) *
        (c j)⁻¹ := fun j l =>
    map_equivOfPath_boundary h e he p (γ j) (γ' (σ j)) (s j) (δ j) (hhom j) l
  have hH : ∀ j g, g ∈ boundaryGroups a γ j ↔
      (c j)⁻¹ * φ g * c j ∈ boundaryGroups a' γ' (σ j) := by
    intro j g
    constructor
    · intro hg
      obtain ⟨l, rfl⟩ := mem_peripheralSubgroupB_iff.1 hg
      exact mem_peripheralSubgroupB_iff.2
        ⟨fundamentalGroupMulEquivOfPath (δ j) (FundamentalGroup.map
          (bmap e) (a j) l), by rw [hkey]; group⟩
    · intro hg
      obtain ⟨m, hm⟩ := mem_peripheralSubgroupB_iff.1 hg
      obtain ⟨m', rfl⟩ := (fundamentalGroupMulEquivOfPath (δ j)).surjective m
      obtain ⟨l, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e (a j)).2 m'
      refine mem_peripheralSubgroupB_iff.2 ⟨l, φ.injective ?_⟩
      rw [hkey, hm]
      group
  obtain ⟨Ψ, hincl, hr, hb⟩ := MirrorGroup.exists_mulEquiv φ σ c hH
  refine ⟨Ψ, ⟨he, hb, fun j => ⟨MirrorGroup.incl _ (c j), δ j, hr j, fun l => ?_⟩⟩,
    DFunLike.congr_fun (MirrorGroup.hom_ext
      (f := (MirrorGroup.parity _).comp Ψ.toMonoidHom) (g := MirrorGroup.parity _)
      (MonoidHom.ext fun g => by simp [hincl]) fun j => by simp [hr])⟩
  rw [MirrorGroup.toBase_incl]
  exact hkey j l

end LowDimensionalTopology
