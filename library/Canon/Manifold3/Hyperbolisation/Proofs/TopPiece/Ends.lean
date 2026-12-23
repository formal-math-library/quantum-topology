/-
No product piece: an end with a group of finite index makes both ends carry the group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.Hyperbolisation.Proofs.TopPiece.BoundingCircles
import Canon.Manifold3.Hyperbolisation.Proofs.TopPiece.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SurfaceSubgroup

/-!
# Ends with a group of finite index

Let a compact connected orientable 3-manifold be cut off by two homeomorphic injective ends of
negative Euler characteristic, the rest of its boundary having no component of positive Euler
characteristic.  If the group of one end has finite index, both ends carry the whole group: the
first by half lives in a cover, the second as its rims run across to the first, or, without rims,
as surface groups in surface groups have finite index.  At the top cut of a hierarchy this says
that a piece whose edge group has finite index in it is a product.

## Main results

* `Canon.bijective_map_ends_of_finiteIndex`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- Being onto on fundamental groups passes to the other base points. -/
theorem surjective_map_of_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (p : Path x y) (h : Surjective (FundamentalGroup.map f x)) :
    Surjective (FundamentalGroup.map f y) := fun η => by
  obtain ⟨η', rfl⟩ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)).surjective η
  obtain ⟨γ, rfl⟩ := h η'
  exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath p γ,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath f p γ⟩

/-- A space with a non-zero real class has non-trivial fundamental group. -/
theorem nontrivial_fundamentalGroup_of_finrank_pos {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (h : 0 < Module.finrank ℝ (RealFirstCohomology X)) :
    Nontrivial (FundamentalGroup X x) := by
  by_contra hn
  have : Subsingleton (FundamentalGroup X x) := not_nontrivial_iff_subsingleton.1 hn
  have : Subsingleton (RealFirstCohomology X) := ⟨fun u v => AddMonoidHom.ext fun a => by
    obtain ⟨b, rfl⟩ := (Hurewicz.hurewiczIso x).toLinearEquiv.surjective a
    obtain rfl : b = 0 := by
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective b.toMul
      rw [Subsingleton.elim γ 1] at hγ
      exact congrArg Additive.ofMul hγ.symm
    rw [map_zero]
    exact (map_zero u).trans (map_zero v).symm⟩
  exact h.ne' Module.finrank_zero_of_subsingleton

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **An end with a group of finite index makes both ends carry the group.**  The ends are
homeomorphic, `π₁`-injective and of negative Euler characteristic, and the rest of the boundary
has no component of positive Euler characteristic. -/
theorem bijective_map_ends_of_finiteIndex (hor : IsOrientableManifold 3 X) {S₀ S₁ R : Set X}
    (hbd : manifoldBoundary 3 X = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hS₀ : IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : IsTopologicalManifoldWithBoundary 2 S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁) (e : S₀ ≃ₜ S₁) {χ : ℤ} (hχ : χ < 0)
    (hχ₀ : HasEulerChar S₀ χ)
    (hχR : ∀ y ∈ R, ∀ w : ℤ, HasEulerChar (connectedComponentIn R y) w → w ≤ 0)
    (hinj₀ : ∀ x : S₀, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x))
    (hinj₁ : ∀ x : S₁, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x))
    (x₀ : S₀)
    [(FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x₀).range.FiniteIndex] :
    (∀ x : S₀, Bijective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x)) ∧
      ∀ x : S₁, Bijective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x) := by
  have := hor.1.secondCountable
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace S₀ := isConnected_iff_connectedSpace.1 hc₀
  have : ConnectedSpace S₁ := isConnected_iff_connectedSpace.1 hc₁
  have : CompactSpace S₀ := isCompact_iff_compactSpace.1 h₀.isCompact
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 h₁.isCompact
  have := hS₀.locallyPathConnectedSpace
  have := hS₁.locallyPathConnectedSpace
  have : PathConnectedSpace S₀ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace S₁ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hBor, -⟩ := hor.manifoldBoundary_two
  set j₀ : C(S₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
  set j₁ : C(S₁, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hπ₀ : ∀ x : S₀, Bijective (FundamentalGroup.map j₀ x) := fun x =>
    ⟨hinj₀ x, surjective_map_of_joined j₀ (PathConnectedSpace.somePath x₀ x)
      (surjective_map_of_finiteIndex_end hor hbd h₀ h₁ hR h01 hS₀ hS₁ hRm hbS₀ hbS₁ hbR hc₀ hc₁
        hχ hχ₀ (hχ₀.of_homeomorph e) hχR x₀ (hinj₀ x₀))⟩
  refine ⟨hπ₀, ?_⟩
  suffices h : ∃ x₁ : S₁, Surjective (FundamentalGroup.map j₁ x₁) by
    obtain ⟨x₁, h⟩ := h
    exact fun x => ⟨hinj₁ x, surjective_map_of_joined j₁ (PathConnectedSpace.somePath x₁ x) h⟩
  by_cases hrim : (S₀ ∩ R).Nonempty
  · -- the rims of the second end run across to the first
    obtain ⟨side, hinj, hid, hone⟩ := exists_side_of_bijective_end hor hbd h₀ h₁ hR h01 hS₀ hS₁ hRm
      hbS₀ hbS₁ hbR hc₀ hc₁ e hrim hχR hπ₀
    have : CompactSpace ↥(S₀ ∩ R) := isCompact_iff_compactSpace.1 (h₀.inter hR).isCompact
    let top : ↥(S₀ ∩ R) → ↥(S₁ ∩ R) := fun x => ⟨side (x, 1), hone.le (mem_range_self x)⟩
    have htop : Bijective top := ⟨fun x y h => congrArg Prod.fst
        (hinj (a₁ := (x, 1)) (a₂ := (y, 1)) (congrArg Subtype.val h)),
      fun z => by
        obtain ⟨x, hx⟩ := hone.ge z.2
        exact ⟨x, Subtype.ext hx⟩⟩
    have htopc : Continuous top := by fun_prop
    let T := htopc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective top htop)
    let down : C(manifoldBoundary 2 S₁, ↥(S₀ ∩ R)) :=
      ⟨fun z => T.symm ⟨(z : S₁), (z : S₁).2, hbS₁.le z.2⟩, by fun_prop⟩
    let g : C(manifoldBoundary 2 S₁, manifoldBoundary 2 S₀) :=
      ⟨fun z => ⟨⟨down z, (down z).2.1⟩, hbS₀.ge (down z).2.2⟩, by fun_prop⟩
    let H : C(unitInterval × manifoldBoundary 2 S₁, X) :=
      ⟨fun w => side (down w.2, unitInterval.symm w.1), by fun_prop⟩
    have hg : Injective g := fun z w h => by
      have h' : down z = down w :=
        Subtype.ext (congrArg (fun v : manifoldBoundary 2 S₀ => ((v : S₀) : X)) h)
      have h'' := congrArg (fun v : ↥(S₁ ∩ R) => (v : X)) (T.symm.injective h')
      exact Subtype.ext (Subtype.ext h'')
    obtain ⟨z, hz, hzR⟩ := hrim
    let y₀ : manifoldBoundary 2 S₁ :=
      ⟨⟨top ⟨z, hz, hzR⟩, (top ⟨z, hz, hzR⟩).2.1⟩, hbS₁.ge (top ⟨z, hz, hzR⟩).2.2⟩
    refine ⟨y₀, surjective_map_of_rims hor.1 hS₀ hc₀ hπ₀ hS₁ j₁ g hg H (fun w => ?_)
      (fun w => ?_) y₀ y₀⟩
    · show side (down w, unitInterval.symm 0) = _
      rw [unitInterval.symm_zero]
      exact congrArg Subtype.val (T.apply_symm_apply ⟨(w : S₁), (w : S₁).2, hbS₁.le w.2⟩)
    · show side (down w, unitInterval.symm 1) = _
      rw [unitInterval.symm_one]
      exact hid _
  · -- closed ends
    have hb₀ : manifoldBoundary 2 S₀ = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hrim ⟨z, z.2, hbS₀.le hz⟩
    have hb₁ : manifoldBoundary 2 S₁ = ∅ := eq_empty_of_forall_notMem fun z hz =>
      hb₀.le ((mem_manifoldBoundary_iff_of_isOpenEmbedding e.symm.isOpenEmbedding z).2 hz)
    have hB10 : manifoldBoundary 3 X = S₁ ∪ R ∪ S₀ :=
      hbd.trans (by ext; simp only [mem_union]; tauto)
    obtain ⟨x₁, hx₁⟩ := hc₁.nonempty
    have hor₁ := isOrientableManifold_end hB10 h₀ hR h01.symm hBor hS₁ hbS₁
    obtain ⟨g, b, -, hχ₁, hr, hb⟩ := hor₁.exists_type_eulerChar
    obtain rfl : b = 0 := hb.2 hb₁
    have hg := (hχ₀.of_homeomorph e).unique hχ₁
    simp only [surfaceEulerChar] at hg
    have := nontrivial_fundamentalGroup_of_finrank_pos (⟨x₁, hx₁⟩ : S₁)
      (by rw [hr]; omega)
    -- carry the second group into the first
    let p := PathConnectedSpace.somePath (j₁ ⟨x₁, hx₁⟩) (j₀ x₀)
    let E := FundamentalGroup.fundamentalGroupMulEquivOfPath p
    let E₀ := MulEquiv.ofBijective _ (hπ₀ x₀)
    let ψ := E₀.symm.toMonoidHom.comp (E.toMonoidHom.comp (FundamentalGroup.map j₁ ⟨x₁, hx₁⟩))
    have hfin : ψ.range.FiniteIndex := finiteIndex_range_of_isClosedTopologicalManifold_two
      ⟨inferInstance, inferInstance, hS₁.secondCountable, manifoldBoundary_eq_empty_iff.1 hb₁⟩
      ⟨inferInstance, inferInstance, hS₀.secondCountable, manifoldBoundary_eq_empty_iff.1 hb₀⟩ ψ
      (E₀.symm.injective.comp (E.injective.comp (hinj₁ _)))
    have : (FundamentalGroup.map j₁ ⟨x₁, hx₁⟩).range.FiniteIndex := ⟨by
      have h := hfin.index_ne_zero
      rw [show ψ.range = (FundamentalGroup.map j₁ ⟨x₁, hx₁⟩).range.map
        (E.trans E₀.symm).toMonoidHom by rw [MonoidHom.map_range]; rfl,
        Subgroup.index_map_of_bijective (E.trans E₀.symm).bijective] at h
      exact h⟩
    exact ⟨⟨x₁, hx₁⟩, surjective_map_of_finiteIndex_end hor hB10 h₁ h₀ hR h01.symm hS₁ hS₀ hRm hbS₁
      hbS₀ (by rw [hbR, union_comm]) hc₁ hc₀ hχ (hχ₀.of_homeomorph e) hχ₀ hχR ⟨x₁, hx₁⟩
      (hinj₁ _)⟩

end Canon

end
