/-
A homeomorphism from an isomorphism of groups and a pairing of the boundary components.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TopologicalRigidity

/-!
# Waldhausen's theorem with a prescribed pairing of the boundary components

An isomorphism of fundamental groups that carries the group of each boundary component, read along
a given path, onto that of its given partner is induced by a homeomorphism which carries each
component to its partner and restricts there as the isomorphism prescribes.  No separation of the
boundary groups is needed, since the pairing is part of the data.

## Main results

* `LowDimensionalTopology.exists_homeomorph_of_boundary_pairing`
-/

noncomputable section

open Set Function Topology Metric
open Path.Homotopic (Quotient)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Canon (IsIrreducible IsOrientableManifold IsPi1Injective manifoldBoundary)

namespace LowDimensionalTopology

section

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- The inclusion of a subset. -/
private abbrev incl (s : Set A) : C(s, A) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Transport of loops along a path as conjugation of classes. -/
theorem equivOfPath_eq_trans {x y : A} (p : Path x y) (l : Quotient x x) :
    fundamentalGroupMulEquivOfPath p (FundamentalGroup.fromPath l) =
      (Path.Homotopic.Quotient.mk p).symm.trans (l.trans (.mk p)) :=
  rfl

/-- Equal maps induce the same transported homomorphism. -/
theorem equivOfPath_cast_map {f g : C(A, B)} (h : f = g) {a : A} {b : B} (r : Path (g a) b)
    (l : FundamentalGroup A a) :
    fundamentalGroupMulEquivOfPath (r.cast (congrArg (fun k : C(A, B) => k a) h) rfl)
        (FundamentalGroup.map f a l) =
      fundamentalGroupMulEquivOfPath r (FundamentalGroup.map g a l) := by
  subst h
  rfl

/-- A homeomorphism as a map. -/
private abbrev gmap (g : A ≃ₜ B) : C(A, B) :=
  g

/-- The peripheral subgroup of a point as a set of transported loops. -/
theorem mem_peripheralSubgroupB_iff {s : Set A} {x : A} {a : s} {γ : Path (a : A) x}
    {g : FundamentalGroup A x} :
    g ∈ FundamentalGroup.peripheralSubgroupB s a γ ↔ ∃ l : FundamentalGroup s a,
      fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map (incl s) a l) = g := by
  simp [FundamentalGroup.peripheralSubgroupB, Subgroup.mem_map, MonoidHom.mem_range]

/-- A class cancels against its reverse on the left. -/
private theorem trans_symm_trans_cancel {x y z : A} (γ : Quotient x y) (δ : Quotient x z) :
    γ.trans (γ.symm.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp

/-- The image of a conjugated loop under a homeomorphism, conjugated back along the images. -/
private theorem conj_quotientHomeomorphEquiv (H : A ≃ₜ B) {x z z' : A} (U : Quotient x z)
    (U' : Quotient x z') {y w w' : B} (hz : H z = w) (hz' : H z' = w') (V : Quotient y w)
    (V' : Quotient y w') (γ₀ : Quotient x x) :
    V.trans ((Canon.quotientHomeomorphEquiv H hz hz' (U.symm.trans (γ₀.trans U'))).trans V'.symm) =
      (((U.map (H : C(A, B))).cast rfl hz.symm).trans V.symm).symm.trans
        ((γ₀.map (H : C(A, B))).trans
          (((U'.map (H : C(A, B))).cast rfl hz'.symm).trans V'.symm)) := by
  subst hz hz'
  simp only [Canon.quotientHomeomorphEquiv, Equiv.coe_fn_mk, Path.Homotopic.Quotient.cast_rfl_rfl,
    Canon.quotient_map_trans, Canon.quotient_map_symm, Canon.quotient_trans_symm,
    Canon.quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]

/-- A path into a subspace, pushed forward along two ways that agree. -/
private theorem map_symm_trans_map {C : Type} [TopologicalSpace C] (f : C(A, B)) (i : C(C, A))
    (k : C(C, B)) (h : f.comp i = k) {c c' : C} {x : A} (γ : Path (i c) x) (s : Quotient c c') :
    (((Path.Homotopic.Quotient.mk γ).symm.trans (s.map i)).map f).cast rfl
        (congrArg (fun g : C(C, B) => g c') h).symm =
      (Path.Homotopic.Quotient.mk (γ.map f.continuous)).symm.trans
        ((s.map k).cast (congrArg (fun g : C(C, B) => g c) h) rfl) := by
  subst h
  induction s using Path.Homotopic.Quotient.ind with | mk s => ?_
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Canon.quotient_map_trans,
    Canon.quotient_map_symm]
  rfl

/-- A recast class cancels against its reverse. -/
private theorem cast_trans_symm_trans {x x' z y : B} (S : Quotient x z) (R : Quotient x y)
    (h : x' = x) : (S.cast h rfl).trans (S.symm.trans R) = R.cast h rfl := by
  subst h
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, trans_symm_trans_cancel]

end

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- On one component the isomorphism is induced by a homeomorphism of surfaces. -/
theorem exists_component_homeomorph [CompactSpace M] [CompactSpace N]
    (hMo : IsOrientableManifold 3 M) (hNo : IsOrientableManifold 3 N)
    (hMi : IsPi1Injective (manifoldBoundary 3 M)) (hNi : IsPi1Injective (manifoldBoundary 3 N))
    {a : manifoldBoundary 3 M} {a' : manifoldBoundary 3 N}
    (hns : IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : M} {y : N} (γ : Path (a : M) x) (γ' : Path (a' : N) y)
    (φ : FundamentalGroup M x ≃* FundamentalGroup N y)
    (h : (FundamentalGroup.peripheralSubgroupB _ a γ).map φ.toMonoidHom =
      FundamentalGroup.peripheralSubgroupB _ a' γ') :
    ∃ (g : connectedComponent a ≃ₜ connectedComponent a')
      (q : Path ((g ⟨a, mem_connectedComponent⟩ : connectedComponent a') : manifoldBoundary 3 N)
        a'),
      ∀ l : FundamentalGroup (connectedComponent a) ⟨a, mem_connectedComponent⟩,
        φ (fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map (incl _) a
            (FundamentalGroup.map (incl _) _ l))) =
          fundamentalGroupMulEquivOfPath ((q.map continuous_subtype_val).trans γ')
            (FundamentalGroup.map (incl (manifoldBoundary 3 N)) _
              (FundamentalGroup.map ((incl (connectedComponent a')).comp
                (g : C(connectedComponent a, connectedComponent a'))) _ l)) := by
  have : ConnectedSpace (connectedComponent a) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have : ConnectedSpace (connectedComponent a') :=
    Subtype.connectedSpace isConnected_connectedComponent
  have hC := hMo.isClosedTopologicalManifold_boundaryComponent a
  have hD := hNo.isClosedTopologicalManifold_boundaryComponent a'
  let z : connectedComponent a := ⟨a, mem_connectedComponent⟩
  let z' : connectedComponent a' := ⟨a', mem_connectedComponent⟩
  have := Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hC hns z
  have hb := Canon.bijective_map_val_of_connectedComponent_subset
    (L := connectedComponent a) (x := a) mem_connectedComponent Subset.rfl
  have hb' := Canon.bijective_map_val_of_connectedComponent_subset
    (L := connectedComponent a') (x := a') mem_connectedComponent Subset.rfl
  let f : FundamentalGroup (connectedComponent a) z →* FundamentalGroup N y :=
    φ.toMonoidHom.comp ((fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
      ((FundamentalGroup.map (incl _) a).comp (FundamentalGroup.map (incl _) z)))
  let f' : FundamentalGroup (connectedComponent a') z' →* FundamentalGroup N y :=
    (fundamentalGroupMulEquivOfPath γ').toMonoidHom.comp
      ((FundamentalGroup.map (incl _) a').comp (FundamentalGroup.map (incl _) z'))
  have hf : Injective f :=
    φ.injective.comp ((fundamentalGroupMulEquivOfPath γ).injective.comp ((hMi a).comp hb.1))
  have hf' : Injective f' :=
    (fundamentalGroupMulEquivOfPath γ').injective.comp ((hNi a').comp hb'.1)
  have hr : f.range = f'.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨l, rfl⟩
      have hm : f l ∈ FundamentalGroup.peripheralSubgroupB _ a' γ' :=
        h.le (Subgroup.mem_map_of_mem _ (mem_peripheralSubgroupB_iff.2 ⟨_, rfl⟩))
      obtain ⟨m, hm⟩ := mem_peripheralSubgroupB_iff.1 hm
      obtain ⟨m', rfl⟩ := hb'.2 m
      exact ⟨m', hm⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨η, hη, he⟩ : f' m ∈ (FundamentalGroup.peripheralSubgroupB _ a γ).map φ.toMonoidHom :=
        h.ge (mem_peripheralSubgroupB_iff.2 ⟨_, rfl⟩)
      obtain ⟨l, rfl⟩ := mem_peripheralSubgroupB_iff.1 hη
      obtain ⟨l', rfl⟩ := hb.2 l
      exact ⟨l', he⟩
  let ψ : FundamentalGroup (connectedComponent a) z ≃*
      FundamentalGroup (connectedComponent a') z' :=
    (MonoidHom.ofInjective hf).trans
      ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hf').symm)
  have hψ : ∀ l, f' (ψ l) = f l := fun l => MonoidHom.apply_ofInjective_symm hf' _
  obtain ⟨g, q, hq⟩ := Canon.exists_homeomorph_inducing hC hD
    (hMo.isOrientableManifold_boundaryComponent a) (hNo.isOrientableManifold_boundaryComponent a')
    ψ
  refine ⟨g, q.map continuous_subtype_val, fun l => (hψ l).symm.trans ?_⟩
  rw [← hq l, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  change fundamentalGroupMulEquivOfPath γ' _ = fundamentalGroupMulEquivOfPath γ' _
  congr 1
  change FundamentalGroup.map (incl _) a' (FundamentalGroup.map (incl _) z' _) = _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  congr 1
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  rfl

/-- An isomorphism of fundamental groups of compact connected orientable irreducible 3-manifolds
with π₁-injective boundary without spheres that carries the group of each boundary component onto
the group of its partner is induced by a homeomorphism carrying each component to its partner,
along the prescribed paths up to paths in the boundary. -/
theorem exists_homeomorph_of_boundary_pairing [CompactSpace M] [ConnectedSpace M]
    [CompactSpace N] [ConnectedSpace N] (hM : IsIrreducible M) (hN : IsIrreducible N)
    (hMo : IsOrientableManifold 3 M) (hNo : IsOrientableManifold 3 N)
    (hMi : IsPi1Injective (manifoldBoundary 3 M)) (hNi : IsPi1Injective (manifoldBoundary 3 N))
    (hns : ∀ a : manifoldBoundary 3 M,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : M} {y : N} (φ : FundamentalGroup M x ≃* FundamentalGroup N y) {ι : Type} [Nonempty ι]
    (a : ι → manifoldBoundary 3 M) (γ : ∀ j, Path (a j : M) x)
    (a' : ι → manifoldBoundary 3 N) (γ' : ∀ j, Path (a' j : N) y)
    (ha : Bijective fun j => ConnectedComponents.mk (a j))
    (ha' : Bijective fun j => ConnectedComponents.mk (a' j))
    (h : ∀ j, (FundamentalGroup.peripheralSubgroupB _ (a j) (γ j)).map φ.toMonoidHom =
      FundamentalGroup.peripheralSubgroupB _ (a' j) (γ' j)) :
    ∃ (H : M ≃ₜ N) (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N)
      (he : ∀ z : manifoldBoundary 3 M, H z = e z) (P : Path (H x) y),
      (∀ g, φ g = fundamentalGroupMulEquivOfPath P (FundamentalGroup.map (H : C(M, N)) x g)) ∧
      ∀ j, ∃ δ : Path (e (a j)) (a' j),
        Path.Homotopic (((γ j).map H.continuous).trans P)
          (((δ.map continuous_subtype_val).trans (γ' j)).cast (he (a j)) rfl) := by
  classical
  have := hMo.1.t2Space
  have := hNo.1.t2Space
  have hTc := hMo.1.isClosedTopologicalManifold_boundary (m := 1)
  have := hTc.compactSpace
  have := hTc.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have := (hNo.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  choose g q hq using fun j => exists_component_homeomorph hMo hNo hMi hNi (hns (a j)) (γ j)
    (γ' j) φ (h j)
  -- the homeomorphism of the boundaries
  choose idx hidx using ha.2
  have hmem : ∀ z : manifoldBoundary 3 M, z ∈ connectedComponent (a (idx (.mk z))) := fun z =>
    ConnectedComponents.coe_eq_coe'.1 (hidx (.mk z)).symm
  let e₀ : manifoldBoundary 3 M → manifoldBoundary 3 N := fun z => g _ ⟨z, hmem z⟩
  have he₀ : ∀ j (w : connectedComponent (a j)), e₀ w = g j w := by
    rintro j ⟨z, hz⟩
    obtain rfl : idx (.mk z) = j :=
      ha.1 ((hidx _).trans (ConnectedComponents.coe_eq_coe'.2 hz))
    rfl
  have he₀c : Continuous e₀ := continuous_iff_continuousAt.2 fun z => by
    refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      (isOpen_connectedComponent.mem_nhds (hmem z)))
    exact (continuous_subtype_val.comp (g _).continuous).congr fun w => (he₀ _ w).symm
  have he₀b : Bijective e₀ := by
    refine ⟨fun z z' hzz => ?_, fun w => ?_⟩
    · have hj : idx (.mk z) = idx (.mk z') := ha'.1 (by
        have e1 := ConnectedComponents.coe_eq_coe'.2 (g _ ⟨z, hmem z⟩).2
        have e2 := ConnectedComponents.coe_eq_coe'.2 (g _ ⟨z', hmem z'⟩).2
        exact e1.symm.trans ((congrArg ConnectedComponents.mk hzz).trans e2))
      have hz : z ∈ connectedComponent (a (idx (.mk z'))) := hj ▸ hmem z
      have h' := (he₀ _ ⟨z, hz⟩).symm.trans (hzz.trans (he₀ _ ⟨z', hmem z'⟩))
      exact congrArg Subtype.val ((g _).injective (Subtype.ext h'))
    · obtain ⟨j, hj⟩ := ha'.2 (.mk w)
      exact ⟨(g j).symm ⟨w, ConnectedComponents.coe_eq_coe'.1 hj.symm⟩,
        by rw [he₀, Homeomorph.apply_symm_apply]⟩
  let e := he₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ he₀b)
  let ec : C(manifoldBoundary 3 M, manifoldBoundary 3 N) := e
  let i := incl (manifoldBoundary 3 M)
  let i' := incl (manifoldBoundary 3 N)
  -- the paths to the images of the chosen points
  have hcomp : ∀ j, ec.comp (incl (connectedComponent (a j))) =
      (incl (connectedComponent (a' j))).comp (gmap (g j)) := fun j =>
    ContinuousMap.ext (he₀ j)
  let r : ∀ j, Path (i' (ec (a j))) y := fun j =>
    (((q j).map continuous_subtype_val).trans (γ' j)).cast
      (congrArg Subtype.val (he₀ j ⟨a j, mem_connectedComponent⟩)) rfl
  have hloop : ∀ j (l : FundamentalGroup (manifoldBoundary 3 M) (a j)),
      φ (fundamentalGroupMulEquivOfPath (γ j) (FundamentalGroup.map i (a j) l)) =
        fundamentalGroupMulEquivOfPath (r j) (FundamentalGroup.map i' (ec (a j))
          (FundamentalGroup.map ec (a j) l)) := by
    intro j l
    obtain ⟨l, rfl⟩ := (Canon.bijective_map_val_of_connectedComponent_subset
      (L := connectedComponent (a j)) (x := a j) mem_connectedComponent Subset.rfl).2 l
    refine (hq j l).trans ?_
    have hmaps : i'.comp (ec.comp (incl (connectedComponent (a j)))) =
        i'.comp ((incl (connectedComponent (a' j))).comp (gmap (g j))) := by
      rw [hcomp j]
    have := equivOfPath_cast_map hmaps
      (a := (⟨a j, mem_connectedComponent⟩ : connectedComponent (a j)))
      (((q j).map continuous_subtype_val).trans (γ' j)) l
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    exact this.symm
  -- the paths to all points
  have hjoin : ∀ z : manifoldBoundary 3 M, Joined (a (idx (.mk z))) z := fun z => by
    have hz := hmem z
    rw [← pathComponent_eq_connectedComponent] at hz
    exact hz
  let d := fun z => Path.Homotopic.Quotient.mk (hjoin z).somePath
  let u : ∀ z, Quotient x (i z) := fun z =>
    (Path.Homotopic.Quotient.mk (γ (idx (.mk z)))).symm.trans ((d z).map i)
  let v : ∀ z, Quotient y (i' (ec z)) := fun z =>
    (Path.Homotopic.Quotient.mk (r (idx (.mk z)))).symm.trans (((d z).map ec).map i')
  obtain ⟨Θ, hΘ⟩ := Canon.exists_boundaryPathIso_of_paths (i' := i') (b := ec) φ u v
    fun p p' α => by
      have hpp : idx (.mk p) = idx (.mk p') := by
        refine congrArg idx (ConnectedComponents.coe_eq_coe'.2 ?_)
        induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
        exact (isPreconnected_range l.continuous).subset_connectedComponent ⟨1, l.target⟩
          ⟨0, l.source⟩
      have key : ∀ j k (s : Quotient (a j) p) (s' : Quotient (a k) p'), j = k →
          φ (((Path.Homotopic.Quotient.mk (γ j)).symm.trans (s.map i)).trans ((α.map i).trans
              ((Path.Homotopic.Quotient.mk (γ k)).symm.trans (s'.map i)).symm)) =
            ((Path.Homotopic.Quotient.mk (r j)).symm.trans ((s.map ec).map i')).trans
              (((α.map ec).map i').trans
                ((Path.Homotopic.Quotient.mk (r k)).symm.trans ((s'.map ec).map i')).symm) := by
        rintro j _ s s' rfl
        have hl := hloop j (FundamentalGroup.fromPath (s.trans (α.trans s'.symm)))
        simp only [FundamentalGroup.map_apply, equivOfPath_eq_trans, Canon.quotient_map_trans,
          Canon.quotient_map_symm, Canon.quotient_trans_symm, Canon.quotient_symm_symm,
          Path.Homotopic.Quotient.trans_assoc] at hl ⊢
        exact hl
      exact key _ _ (d p) (d p') hpp
  have : Nonempty (manifoldBoundary 3 M) := ⟨a (Classical.arbitrary ι)⟩
  obtain ⟨H, hH, hHΘ⟩ := hM.exists_homeomorph_of_boundaryPathIso hN hMo hNo
    IsEmbedding.subtypeVal Subtype.range_coe IsEmbedding.subtypeVal Subtype.range_coe Θ
  -- the path from the image of the base point
  let T : ∀ z, Quotient (H x) y := fun z =>
    (((u z).map (H : C(M, N))).cast rfl (hH z).symm).trans (v z).symm
  have hT : ∀ (p p' : manifoldBoundary 3 M) (γ₀ : Quotient x x),
      φ γ₀ = (T p).symm.trans ((γ₀.map (H : C(M, N))).trans (T p')) := by
    intro p p' γ₀
    have h1 := (hΘ p p' ((u p).symm.trans (γ₀.trans (u p')))).symm.trans (hHΘ p p' _)
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, trans_symm_trans_cancel] at h1
    have h2 := congrArg (fun w => (v p).trans (w.trans (v p').symm)) h1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, trans_symm_trans_cancel] at h2
    exact h2.trans (conj_quotientHomeomorphEquiv H (u p) (u p') (hH p) (hH p') (v p) (v p') γ₀)
  obtain ⟨z₀⟩ := ‹Nonempty (manifoldBoundary 3 M)›
  obtain ⟨P, hPeq⟩ := Path.Homotopic.Quotient.mk_surjective (T z₀)
  have hconst : ∀ z, T z = T z₀ := fun z => by
    have h1 : (T z).symm.trans (T z₀) = Path.Homotopic.Quotient.refl y := by
      have h2 := hT z z₀ (Path.Homotopic.Quotient.refl x)
      rw [show ((Path.Homotopic.Quotient.refl x).map (H : C(M, N))) =
        Path.Homotopic.Quotient.refl (H x) from rfl] at h2
      erw [Path.Homotopic.Quotient.refl_trans] at h2
      exact h2.symm.trans (map_one φ)
    have h3 := congrArg (fun w => (T z).trans w) h1
    simpa [trans_symm_trans_cancel] using h3.symm
  refine ⟨H, e, hH, P, fun g₀ => ?_, fun j => ?_⟩
  · rw [hT z₀ z₀ g₀, ← hPeq]
    rfl
  · have hk : idx (.mk (a j)) = j := ha.1 (hidx _)
    have key : ∀ k (s : Quotient (a k) (a j)),
        (((Path.Homotopic.Quotient.mk (γ k)).symm.trans (s.map i)).map (H : C(M, N))).cast rfl
            (hH (a j)).symm =
          ((Path.Homotopic.Quotient.mk ((γ k).map H.continuous)).symm.trans
            (((s.map ec).map i').cast (hH (a k)) rfl)) := fun k s => by
      refine (map_symm_trans_map (H : C(M, N)) i (i'.comp ec) (ContinuousMap.ext hH) (γ k) s).trans
        ?_
      induction s using Path.Homotopic.Quotient.ind with | mk s => ?_
      rfl
    have h4 : (Path.Homotopic.Quotient.mk ((γ j).map H.continuous)).trans (T (a j)) =
        (Path.Homotopic.Quotient.mk (r j)).cast (hH (a j)) rfl := by
      simp only [T, u, v, key]
      generalize d (a j) = s
      revert s
      rw [hk]
      intro s
      simp only [Canon.quotient_trans_symm, Canon.quotient_symm_symm,
        Path.Homotopic.Quotient.trans_assoc, trans_symm_trans_cancel]
      exact cast_trans_symm_trans _ _ _
    refine ⟨(q j).cast (he₀ j ⟨a j, mem_connectedComponent⟩) rfl, ?_⟩
    rw [hconst, ← hPeq, ← Path.Homotopic.Quotient.mk_trans] at h4
    refine (Path.Homotopic.Quotient.eq.1 (h4.trans ?_))
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp only [r, Path.cast_coe, Path.trans_apply, Path.map_coe, Function.comp_apply]
    rfl

end LowDimensionalTopology
