/-
The group of a Seifert fibred piece.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.GluingRetraction
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ComplementGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceFilling
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TubeTori

/-!
# The group of a Seifert fibred piece

A Seifert fibred piece has a bordered Seifert group: the fibre corresponds to the fibre up to
direction and each boundary torus, along a suitable path, to a boundary subgroup.

## Main results

* `LowDimensionalTopology.Chambers.exists_borderedGroup_of_tori`, `exists_borderedGroup`: the presentation.

This file contains auxiliary lemmas only.
-/

open Set Topology FundamentalGroup Manifold3 NormalSurfaces.SeifertClass
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open NormalSurfaces.TorusFamily (IsOrbitClass)
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Chambers

variable {X : Type} [TopologicalSpace X]

/-- The fibres on the boundary of a regular filling. -/
theorem fibres_boundary {Y : Type} [TopologicalSpace Y] {S : SeifertFibration X}
    {SY : SeifertFibration Y} {n : ℕ} {j : X → Y} {φ : Fin n → Circle × Circle → X}
    {V : Fin n → SY.FibredTube} (hfib : ∀ a b, SY.fibres (j a) (j b) ↔ S.fibres a b)
    (hpα : ∀ i, (V i).p = 0 ∧ (V i).α = 1) (hbp : ∀ i a, (V i).boundaryPoint a = j (φ i a))
    (i : Fin n) (a b : Circle × Circle) : S.fibres (φ i a) (φ i b) ↔ a.1 = b.1 := by
  rw [← hfib, ← hbp, ← hbp]
  refine ((Setoid.ext_iff.1 (V i).comap_fibres) _ _).trans ?_
  rw [(hpα i).1, (hpα i).2]
  exact ⟨fun ⟨θ, h1, _⟩ => Circle.ext (by simpa using h1.symm), fun h => ⟨b.2 / a.2,
    by simp [h], by simp⟩⟩

/-- **The group of a Seifert fibred space bounded by tori.** -/
theorem exists_borderedGroup_of_tori [CompactSpace X] [ConnectedSpace X]
    (hne : (Canon.manifoldBoundary 3 X).Nonempty)
    (htor : ∀ x ∈ Canon.manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle))
    (S : SeifertFibration X) (x₀ : X) :
    ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (φ : Fin n → C(Circle × Circle, X))
      (e : FundamentalGroup X x₀ ≃* BorderedGroup ε g n α β),
      0 < n ∧ (ε = false → g ≠ 0) ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = TopManifold.boundary 3 X ∧
      (∀ i a b, S.fibres (φ i a) (φ i b) ↔ a.1 = b.1) ∧
      (∀ t, IsOrbitClass S t → e t = fibre ∨ e t = fibre⁻¹) ∧
      ∀ i, ∃ p : Path (φ i (1, 1)) x₀,
        (FundamentalGroup.map (φ i) (1, 1)).range.map
          (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
            peripheralSubgroup i := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have : LocallyPathConnectedSpace X := by
    obtain ⟨-, -, csX, -, -⟩ := S.isOrientableManifold
    let := csX
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  obtain ⟨Y, _, _, _, _, _, _, o, SY, n, j, φ, V, hn, hgl, hcov, hφ, hbp, hpα, hfib⟩ :=
    exists_regularFilling hne htor S
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- the complement of the cores
  set A : Set Y := (⋃ i, (V i).core)ᶜ with hA
  have hVA : ∀ i (p : Metric.closedBall (0 : ℂ) 1 × Circle), (p.1 : ℂ) ≠ 0 →
      (V i).toFun p ∈ A := fun i p hp => by
    rw [hA, mem_compl_iff, mem_iUnion]
    rintro ⟨k, q, hq, he⟩
    obtain rfl : k = i := by_contra fun hki =>
      disjoint_left.1 (hgl.2.2.1 k i hki) (mem_range_self q) ⟨p, he.symm⟩
    exact hp ((V k).isClosedEmbedding.injective he ▸ hq)
  have hVc : Function.Injective fun i => SY.fibreMk (V i).centre := fun i k h => by
    by_contra hik
    exact disjoint_left.1 (hgl.2.2.1 i k hik) (mem_range_self _)
      ((V k).mem_range_of_rel _ _ (SY.fibreMk_eq_iff.1 h.symm) (mem_range_self _))
  obtain ⟨hpc, ε, g, r, α, β, a₀, e, hg, hα, hco, hT⟩ :=
    exists_bordered_complement o SY V (fun i => (hpα i).2) hVc hA
  obtain ⟨ι₀, ret, hι, hret, hretV, ⟨H⟩⟩ := exists_retraction hgl (fun i => (hφ i).continuous)
    (fun i a => hbp i a) hA
  let q : Path (ι₀ x₀) a₀ := PathConnectedSpace.somePath _ _
  have hinj : Function.Injective (FundamentalGroup.map ι₀ x₀) :=
    map_injective_of_comp_eq_id ι₀ ret (ContinuousMap.ext hret) x₀
  have hleft : ∀ Z : FundamentalGroup A (ι₀ x₀),
      FundamentalGroup.map ι₀ x₀ (mapOfEq ret (hret x₀) Z) = Z := fun Z => by
    have hs : Function.Surjective (FundamentalGroup.map ι₀ x₀) := fun Z => by
      obtain ⟨v, hv⟩ := map_surjective_of_homotopy_id H (ι₀ x₀)
        (mapOfEq (ContinuousMap.id A)
          (show ContinuousMap.id A (ι₀ x₀) = ι₀ (ret (ι₀ x₀)) by rw [hret]; rfl) Z)
      refine ⟨mapOfEq ret (hret x₀) v, ?_⟩
      rw [← mapOfEq_rfl ι₀, mapOfEq_mapOfEq ι₀ ret (hret x₀) rfl]
      have h2 := congrArg (mapOfEq (ContinuousMap.id A)
        (show ContinuousMap.id A (ι₀ (ret (ι₀ x₀))) = ι₀ x₀ by rw [hret]; rfl)) hv
      rw [← mapOfEq_rfl (ι₀.comp ret) v, mapOfEq_mapOfEq, mapOfEq_mapOfEq] at h2
      exact h2.trans ((mapOfEq_rfl _ _).trans (map_id_apply _ _))
    obtain ⟨v, rfl⟩ := hs Z
    congr 1
    rw [← mapOfEq_rfl ι₀, mapOfEq_mapOfEq ret ι₀ rfl (hret x₀)]
    exact (mapOfEq_congr (ContinuousMap.ext hret) _ rfl _).trans
      ((mapOfEq_rfl _ _).trans (map_id_apply _ _))
  let F : FundamentalGroup X x₀ →* BorderedGroup ε g (m + 1) α β :=
    e.toMonoidHom.comp ((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
      (FundamentalGroup.map ι₀ x₀))
  have hF : Function.Bijective F := e.bijective.comp
    ((fundamentalGroupMulEquivOfPath q).bijective.comp ⟨hinj, fun Z => ⟨_, hleft Z⟩⟩)
  let φc : Fin (m + 1) → C(Circle × Circle, X) := fun i => ⟨φ i, (hφ i).continuous⟩
  have hbd : ∀ i, ret.comp (boundaryMap (V i) (boundaryPoint_mem (V i) (hVA i))) = φc i := fun i =>
    ContinuousMap.ext fun a => by
      rw [ContinuousMap.comp_apply]
      refine Eq.trans (congrArg ret (Subtype.ext ?_)) (hret (φ i a))
      exact (hbp i a).trans (hι _).symm
  -- the boundary tori
  have hper : ∀ i, ∃ p : Path (φ i (1, 1)) x₀,
      (FundamentalGroup.map (φc i) (1, 1)).range.map
          (F.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup i ∧
      (F (fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (φc i) (1, 1) (torusClass (1, 1) 0 1))) = fibre ∨
        F (fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (φc i) (1, 1) (torusClass (1, 1) 0 1))) = fibre⁻¹) := fun i => by
    obtain ⟨T, hTA, hcore, t, C, hrange, hTf⟩ := hT i
    obtain ⟨γ, hγ, hγf⟩ := exists_path_tubeTori T (V i) (hpα i).1 (hpα i).2 hcore hTA (hVA i)
    obtain ⟨lC, hlC⟩ := Path.Homotopic.Quotient.mk_surjective (toPath (e.symm C)⁻¹)
    let δ := γ.trans (t.trans (Path.trans lC q.symm))
    have hbase : ret (boundaryMap (V i) (boundaryPoint_mem (V i) (hVA i)) (1, 1)) = φ i (1, 1) :=
      DFunLike.congr_fun (hbd i) (1, 1)
    let p : Path (φ i (1, 1)) x₀ := (δ.map ret.continuous).cast hbase.symm (hret x₀).symm
    -- a class of the torus in the complement
    have key : ∀ z, F (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φc i) (1, 1) z)) =
        C⁻¹ * e (fundamentalGroupMulEquivOfPath t (fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (boundaryMap (V i) (boundaryPoint_mem (V i) (hVA i))) (1, 1) z))) *
            C := fun z => by
      set Z := FundamentalGroup.map (boundaryMap (V i) (boundaryPoint_mem (V i) (hVA i))) (1, 1) z
      have h1 : FundamentalGroup.map (φc i) (1, 1) z = mapOfEq ret hbase Z := by
        refine ((mapOfEq_rfl _ _).symm.trans (mapOfEq_congr (hbd i).symm rfl hbase z)).trans ?_
        exact (mapOfEq_mapOfEq ret _ rfl hbase z).symm.trans
          (congrArg (mapOfEq ret hbase) (mapOfEq_rfl _ z))
      have h2 : fundamentalGroupMulEquivOfPath p (mapOfEq ret hbase Z) =
          mapOfEq ret (hret x₀) (fundamentalGroupMulEquivOfPath δ Z) :=
        mulEquivOfPath_mapOfEq ret hbase (hret x₀) δ p (fun _ => rfl) Z
      show e (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map ι₀ x₀ _)) = _
      rw [h1, h2, hleft]
      simp only [δ, fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_loop]
      have hq : ∀ W, fundamentalGroupMulEquivOfPath q (fundamentalGroupMulEquivOfPath q.symm W) =
          W := fun W => by
        simpa using fundamentalGroupMulEquivOfPath_symm_apply q.symm W
      rw [hq, hlC]
      show e ((e.symm C)⁻¹ * _ * ((e.symm C)⁻¹)⁻¹) = _
      simp only [map_mul, map_inv, e.apply_symm_apply, inv_inv]
    refine ⟨p, ?_, ?_⟩
    · rw [MonoidHom.map_range]
      have hconj : (F.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom).comp
          (FundamentalGroup.map (φc i) (1, 1)) =
          (MulAut.conj C⁻¹).toMonoidHom.comp ((e.toMonoidHom.comp
            (fundamentalGroupMulEquivOfPath t).toMonoidHom).comp
            ((fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
              (FundamentalGroup.map (boundaryMap (V i) (boundaryPoint_mem (V i) (hVA i)))
                (1, 1)))) :=
        MonoidHom.ext fun z => (key z).trans (by simp)
      rw [hconj, ← MonoidHom.map_range, ← MonoidHom.map_range]
      rw [← MonoidHom.map_range (fundamentalGroupMulEquivOfPath γ).toMonoidHom, hγ, hrange,
        Subgroup.map_map]
      convert Subgroup.map_id (peripheralSubgroup i)
      exact MonoidHom.ext fun x => by simp [mul_assoc]
    · rw [key]
      rcases hγf with hγf | hγf <;> rw [hγf] <;> rcases hTf with hTf | hTf <;>
        simp only [map_inv, hTf] <;>
        first | (left; group; done) | (right; group)
  choose p hp hpf using hper
  -- the orbit classes
  have horbit : ∀ t, IsOrbitClass S t → F t = fibre ∨ F t = fibre⁻¹ := fun t ht => by
    let line : C(Circle, Circle × Circle) :=
      ⟨fun θ => (θ ^ (0 : ℤ), θ ^ (1 : ℤ)), Torus.continuous_slopeMap 0 1⟩
    have h01 : line 1 = (1, 1) := Prod.ext (one_zpow _) (one_zpow _)
    let c : C(Circle, X) := (φc 0).comp line
    have hc1 : c 1 = φ 0 (1, 1) := congrArg (φ 0) h01
    have hu : IsOrbitClass S (fundamentalGroupMulEquivOfPath (p 0)
        (FundamentalGroup.map (φc 0) (1, 1) (torusClass (1, 1) 0 1))) := by
      refine IsOrbitClass.mulEquivOfPath ?_ (p 0)
      rw [← mapOfEq_torusLine 0 1 line (fun θ => rfl) h01, ← mapOfEq_rfl (φc 0),
        mapOfEq_mapOfEq (φc 0) line h01 rfl]
      refine NormalSurfaces.SeifertBase.isOrbitClass_of_notMem_exceptional (g := c) ?_ hc1 ?_ ?_
      · intro θ θ' h
        have h2 := congrArg Prod.snd ((hφ 0).injective h)
        simpa [line] using h2
      · rintro _ ⟨θ, rfl⟩
        exact (fibres_boundary hfib hpα hbp 0 (1, 1) (line θ)).2 (zpow_zero θ).symm
      · intro hex
        exact NormalSurfaces.SeifertBase.exceptional_subset_baseInterior S hex
          ⟨φ 0 (1, 1), hcov ▸ mem_iUnion.2 ⟨0, mem_range_self _⟩, rfl⟩
    obtain ⟨K, hK, hKu⟩ := hu
    have h3 := ht.eq_or_inv K hK
    rcases hpf 0 with hf | hf <;> rcases hKu with hKu | hKu <;> rw [hKu] at hf <;>
      rcases h3 with h3 | h3 <;> rw [h3] <;>
      simp only [map_inv, inv_eq_iff_eq_inv, inv_inv] at hf ⊢ <;> simp [hf]
  refine ⟨ε, g, r, m + 1, α, β, φc, MulEquiv.ofBijective F hF, hn, hg, hα, hco, hφ,
    fun i k hik => hgl.disjoint_torus hik, hcov, fun i a b => fibres_boundary hfib hpα hbp i a b,
    horbit, fun i => ⟨p i, hp i⟩⟩

/-- **The group of a Seifert fibred piece.** -/
theorem exists_borderedGroup (hX : IsToralPiece X) (S : SeifertFibration X) (x₀ : X) :
    ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (φ : Fin n → C(Circle × Circle, X))
      (e : FundamentalGroup X x₀ ≃* BorderedGroup ε g n α β),
      0 < n ∧ (ε = false → g ≠ 0) ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = TopManifold.boundary 3 X ∧
      (∀ i a b, S.fibres (φ i a) (φ i b) ↔ a.1 = b.1) ∧
      (∀ t, IsOrbitClass S t → e t = fibre ∨ e t = fibre⁻¹) ∧
      ∀ i, ∃ p : Path (φ i (1, 1)) x₀,
        (FundamentalGroup.map (φ i) (1, 1)).range.map
          (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
            peripheralSubgroup i :=
  have := hX.compactSpace
  have := hX.connectedSpace
  exists_borderedGroup_of_tori hX.boundary_nonempty hX.nonempty_torus S x₀

end LowDimensionalTopology.Chambers
