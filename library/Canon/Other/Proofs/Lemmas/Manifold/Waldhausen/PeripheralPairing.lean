import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Canon.Other.Proofs.Lemmas.Topology.PieceGenerators
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# The peripheral pairing of an isomorphism of fundamental groups

Let an isomorphism of the fundamental groups of two compact orientable 3-manifolds with
π₁-injective boundary without spheres preserve the peripheral structures, and let different
components of the boundary of the second have different classes of groups. Then so they have in the
first, the isomorphism pairs the components, and by the theorem of Dehn, Nielsen and Baer it gives
a homeomorphism of the boundaries and a correspondence of the path classes between boundary points
along it, such that a homeomorphism of the manifolds that realises both induces the isomorphism.

## Main results

* `Canon.PreservesPeripheralStructure.boundary_groups_separate`
* `Canon.PreservesPeripheralStructure.exists_boundary_pairing`
-/

noncomputable section

open Set Function Metric Topology
open scoped Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

/-- The inclusion of the boundary. -/
private abbrev bincl (M : Type) [TopologicalSpace M] : C(manifoldBoundary 3 M, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

section

variable {A M A' M' : Type} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace A']
  [TopologicalSpace M']

/-- A loop moved along a class. -/
private abbrev conj {x z : M} (w : Quotient x z) (γ : Quotient z z) : Quotient x x :=
  w.trans (γ.trans w.symm)

private theorem trans_cancel_left {x y z : M} (γ : Quotient x y) (δ : Quotient x z) :
    γ.trans (γ.symm.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp

private theorem symm_trans_cancel_left {x y z : M} (γ : Quotient x y) (δ : Quotient y z) :
    γ.symm.trans (γ.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp

private theorem conj_trans {x y z : M} (w : Quotient x y) (d : Quotient y z) (γ : Quotient z z) :
    conj (w.trans d) γ = conj w (conj d γ) := by
  simp only [conj, quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc]

private theorem conj_symm_conj {x y : M} (w : Quotient x y) (γ : Quotient y y) :
    conj w.symm (conj w γ) = γ := by
  simp only [conj, quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel_left,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

private theorem conj_injective {x y : M} (w : Quotient x y) : Injective (conj w) :=
  LeftInverse.injective (g := conj w.symm) (conj_symm_conj w)

/-- Conjugation along a class is an isomorphism of the groups. -/
private theorem exists_equivOfPath_eq_conj {x z : M} (w : Quotient x z) :
    ∃ e : FundamentalGroup M z ≃* FundamentalGroup M x, ∀ γ, e γ = conj w γ := by
  obtain ⟨P, hP⟩ := Path.Homotopic.Quotient.mk_surjective w.symm
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath P, fun γ => ?_⟩
  show (Path.Homotopic.Quotient.mk P).symm.trans (γ.toPath.trans (.mk P)) = _
  rw [hP, quotient_symm_symm]

variable {i : C(A, M)} {i' : C(A', M')} {x₀ : M} {x₀' : M'}

/-- The isomorphism carries the group of the first boundary point, moved along the first class,
onto that of the second, moved along the second. -/
private def Match (i : C(A, M)) (i' : C(A', M'))
    (φ : FundamentalGroup M x₀ ≃* FundamentalGroup M' x₀') {a : A} {a' : A'}
    (w : Quotient x₀ (i a)) (w' : Quotient x₀' (i' a')) : Prop :=
  (∀ β : Quotient a a, ∃ α : Quotient a' a', φ (conj w (β.map i)) = conj w' (α.map i')) ∧
    ∀ α : Quotient a' a', ∃ β : Quotient a a, φ (conj w (β.map i)) = conj w' (α.map i')

private theorem exists_map_eq {a : A} (h : Surjective (FundamentalGroup.map i a))
    (η : Quotient (i a) (i a)) : ∃ α : Quotient a a, α.map i = η :=
  h η

variable {φ : FundamentalGroup M x₀ ≃* FundamentalGroup M' x₀'}

private theorem Match.symm {a : A} {a' : A'} {w : Quotient x₀ (i a)} {w' : Quotient x₀' (i' a')}
    (h : Match i i' φ w w') : Match i' i φ.symm w' w :=
  ⟨fun α => (h.2 α).imp fun _ hβ => φ.symm_apply_eq.2 hβ.symm,
    fun β => (h.1 β).imp fun _ hα => φ.symm_apply_eq.2 hα.symm⟩

private theorem Match.trans_right {a : A} {a' a'' : A'} {w : Quotient x₀ (i a)}
    {w' : Quotient x₀' (i' a')} (h : Match i i' φ w w') (δ : Quotient a' a'') :
    Match i i' φ w (w'.trans (δ.map i')) := by
  refine ⟨fun β => ?_, fun α => ?_⟩
  · obtain ⟨α, hα⟩ := h.1 β
    refine ⟨conj δ.symm α, hα.trans ?_⟩
    rw [conj_trans]
    simp only [conj, quotient_map_trans, quotient_map_symm, quotient_symm_symm,
      Path.Homotopic.Quotient.trans_assoc, trans_cancel_left,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  · obtain ⟨β, hβ⟩ := h.2 (conj δ α)
    refine ⟨β, hβ.trans ?_⟩
    rw [conj_trans]
    simp only [conj, quotient_map_trans, quotient_map_symm]

private theorem Match.exists_left {a : A} {a' : A'} {w : Quotient x₀ (i a)}
    {w' : Quotient x₀' (i' a')} (h : Match i i' φ w w') (w'' : Quotient x₀' (i' a')) :
    ∃ w₂ : Quotient x₀ (i a), Match i i' φ w₂ w'' := by
  let g : Quotient x₀' x₀' := w''.trans w'.symm
  let k : Quotient x₀ x₀ := φ.symm g
  have hmul : ∀ p q : Quotient x₀ x₀,
      φ (p.trans q) = Path.Homotopic.Quotient.trans (φ p) (φ q) := fun p q =>
    map_mul φ (FundamentalGroup.fromPath q) (FundamentalGroup.fromPath p)
  have hinv : φ k.symm = g.symm :=
    (map_inv φ (FundamentalGroup.fromPath k)).trans
      (congrArg (fun q => q.symm) (φ.apply_symm_apply g))
  have key : ∀ (β : Quotient a a) (α : Quotient a' a'), φ (conj w (β.map i)) = conj w' (α.map i') →
      φ (conj (k.trans w) (β.map i)) = conj w'' (α.map i') := fun β α he => by
    rw [conj_trans, show conj k (conj w (β.map i)) = k.trans ((conj w (β.map i)).trans k.symm) from
      rfl, hmul, hmul, he, hinv, show φ k = g from φ.apply_symm_apply g]
    simp only [g, conj, quotient_trans_symm, quotient_symm_symm,
      Path.Homotopic.Quotient.trans_assoc,
      symm_trans_cancel_left]
  exact ⟨k.trans w, fun β => (h.1 β).imp fun α he => key β α he,
    fun α => (h.2 α).imp fun β he => key β α he⟩

private theorem Match.nested {a b : A} {a' : A'} {w : Quotient x₀ (i a)} {w₂ : Quotient x₀ (i b)}
    {w' : Quotient x₀' (i' a')} (h : Match i i' φ w w') (h₂ : Match i i' φ w₂ w') :
    (∀ β : Quotient b b, ∃ α : Quotient a a,
      (α.map i).trans (w.symm.trans w₂) = (w.symm.trans w₂).trans (β.map i)) ∧
    ∀ α : Quotient a a, ∃ β : Quotient b b,
      (α.map i).trans (w.symm.trans w₂) = (w.symm.trans w₂).trans (β.map i) := by
  have key : ∀ (α : Quotient a a) (β : Quotient b b), conj w (α.map i) = conj w₂ (β.map i) →
      (α.map i).trans (w.symm.trans w₂) = (w.symm.trans w₂).trans (β.map i) := fun α β he => by
    have he' := congrArg (fun q => w.symm.trans (q.trans w₂)) he
    simpa [conj, Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel_left] using he'
  refine ⟨fun β => ?_, fun α => ?_⟩
  · obtain ⟨α', hα'⟩ := h₂.1 β
    obtain ⟨α, hα⟩ := h.2 α'
    exact ⟨α, key _ _ (φ.injective (hα.trans hα'.symm))⟩
  · obtain ⟨α', hα'⟩ := h.1 α
    obtain ⟨β, hβ⟩ := h₂.2 α'
    exact ⟨β, key _ _ (φ.injective (hα'.trans hβ.symm))⟩

/-- Points matched with one component lie in one component, if components with nested groups
are one. -/
private theorem Match.same_component [LocallyPathConnectedSpace A']
    (hsep : ∀ (a c : A) (γ : Quotient (i a) (i c)),
      (∀ β : Quotient c c, ∃ α : Quotient a a, (α.map i).trans γ = γ.trans (β.map i)) →
      (∀ α : Quotient a a, ∃ β : Quotient c c, (α.map i).trans γ = γ.trans (β.map i)) →
        c ∈ connectedComponent a)
    {a b : A} {a' b' : A'} {w : Quotient x₀ (i a)} {w₂ : Quotient x₀ (i b)}
    {w' : Quotient x₀' (i' a')} {w'' : Quotient x₀' (i' b')} (h : Match i i' φ w w')
    (h₂ : Match i i' φ w₂ w'') (hab : b' ∈ connectedComponent a') : b ∈ connectedComponent a := by
  rw [← pathComponent_eq_connectedComponent] at hab
  obtain ⟨δ⟩ := hab
  obtain ⟨w₃, h₃⟩ := (h.trans_right (.mk δ)).exists_left w''
  exact hsep _ _ _ (h₃.nested h₂).1 (h₃.nested h₂).2

end

section

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {y : N} {x : M}
  {φ : FundamentalGroup N y ≃* FundamentalGroup M x}

/-- The image of a class of loops under a homeomorphism, moved along a path. -/
private theorem equivOfPath_map_eq (H : N ≃ₜ M) {z : N} (U : Path y z) {m : M} (hm : H z = m)
    (V : Path x m) (γ : Quotient y y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((U.map H.continuous).trans (V.symm.cast hm rfl)) (FundamentalGroup.map (H : C(N, M)) y γ) =
      (Path.Homotopic.Quotient.mk V).trans ((quotientHomeomorphEquiv H hm hm
        ((Path.Homotopic.Quotient.mk U).symm.trans (γ.trans (.mk U)))).trans
          (Path.Homotopic.Quotient.mk V).symm) := by
  subst hm
  have hU : Path.Homotopic.Quotient.mk (U.map H.continuous) =
      (Path.Homotopic.Quotient.mk U).map (H : C(N, M)) := rfl
  show (Path.Homotopic.Quotient.mk ((U.map H.continuous).trans V.symm)).symm.trans
    ((γ.map (H : C(N, M))).trans (.mk ((U.map H.continuous).trans V.symm))) = _
  rw [Path.Homotopic.Quotient.mk_trans, hU, Path.Homotopic.Quotient.mk_symm]
  simp only [quotientHomeomorphEquiv, Equiv.coe_fn_mk, Path.Homotopic.Quotient.cast_rfl_rfl,
    quotient_map_trans, quotient_map_symm, quotient_trans_symm, quotient_symm_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- The members of the class of a boundary point. -/
private theorem mem_class_iff {b : manifoldBoundary 3 N} (p : Path (b : N) y)
    (η : FundamentalGroup N y) :
    η ∈ ((FundamentalGroup.map (bincl N) b).range).map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom ↔
      ∃ β : Quotient b b, η = conj (Path.Homotopic.Quotient.mk p).symm (β.map (bincl N)) := by
  have h : ∀ β : Quotient b b, FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map (bincl N) b β) =
        conj (Path.Homotopic.Quotient.mk p).symm (β.map (bincl N)) := fun β => by
    show (Path.Homotopic.Quotient.mk p).symm.trans ((β.map (bincl N)).trans (.mk p)) = _
    simp only [conj, quotient_symm_symm]
  constructor
  · rintro ⟨_, ⟨β, rfl⟩, rfl⟩
    exact ⟨β, h β⟩
  · rintro ⟨β, rfl⟩
    exact ⟨_, ⟨β, rfl⟩, h β⟩

private theorem match_of_map_class_eq {b : manifoldBoundary 3 N} {a : manifoldBoundary 3 M}
    {p : Path (b : N) y} {q : Path (a : M) x}
    (h : Subgroup.map φ.toMonoidHom (((FundamentalGroup.map (bincl N) b).range).map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) =
      ((FundamentalGroup.map (bincl M) a).range).map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom) :
    Match (bincl N) (bincl M) φ (Path.Homotopic.Quotient.mk p).symm
      (Path.Homotopic.Quotient.mk q).symm := by
  refine ⟨fun β => ?_, fun α => ?_⟩
  · exact (mem_class_iff q _).1 (h.le ⟨_, (mem_class_iff p _).2 ⟨β, rfl⟩, rfl⟩)
  · obtain ⟨η, hη, he⟩ := h.ge ((mem_class_iff q _).2 ⟨α, rfl⟩)
    obtain ⟨β, rfl⟩ := (mem_class_iff p η).1 hη
    exact ⟨β, he⟩

variable [PathConnectedSpace M] [PathConnectedSpace N] (hφ : PreservesPeripheralStructure φ)

include hφ

omit [PathConnectedSpace M] in
private theorem exists_match_left (b : manifoldBoundary 3 N) :
    ∃ (a : manifoldBoundary 3 M) (w : Quotient y (bincl N b)) (w' : Quotient x (bincl M a)),
      Match (bincl N) (bincl M) φ w w' := by
  obtain ⟨a, -, ha⟩ := hφ.le ⟨_, ⟨b, PathConnectedSpace.joined _ _, rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := ha.le ⟨_, ⟨PathConnectedSpace.somePath (b : N) y, rfl⟩, rfl⟩
  exact ⟨a, _, _, match_of_map_class_eq hq.symm⟩

omit [PathConnectedSpace N] in
private theorem exists_match_right (a : manifoldBoundary 3 M) :
    ∃ (b : manifoldBoundary 3 N) (w : Quotient y (bincl N b)) (w' : Quotient x (bincl M a)),
      Match (bincl N) (bincl M) φ w w' := by
  obtain ⟨_, ⟨b, -, rfl⟩, hb⟩ := hφ.ge ⟨a, PathConnectedSpace.joined _ _, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hb.ge ⟨PathConnectedSpace.somePath (a : M) x, rfl⟩
  exact ⟨b, _, _, match_of_map_class_eq hp⟩

variable [CompactSpace M] [CompactSpace N]

/-- If components of the boundary of the second manifold with the same groups are one, so are
those of the first. -/
theorem PreservesPeripheralStructure.boundary_groups_separate
    (hMo : IsOrientableManifold 3 M) (hNm : IsTopologicalManifoldWithBoundary 3 N)
    (hπ : ∀ z : N, Subsingleton (π_ 2 N z)) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    (hN₀ : IsPi1Injective (manifoldBoundary 3 N))
    (hns : ∀ a : manifoldBoundary 3 M,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hsep : ∀ (a c : manifoldBoundary 3 M) (γ : Quotient (a : M) c),
      (∀ β : Quotient c c, ∃ α : Quotient a a,
        (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
          γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
      (∀ α : Quotient a a, ∃ β : Quotient c c,
        (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
          γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
        c ∈ connectedComponent a)
    (b d : manifoldBoundary 3 N) (γ : Quotient (b : N) d)
    (hle : ∀ β : Quotient d d, ∃ α : Quotient b b,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩))
    (hge : ∀ α : Quotient b b, ∃ β : Quotient d d,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) :
    d ∈ connectedComponent b := by
  by_contra hbd
  have := hMo.1.t2Space
  have := hNm.t2Space
  obtain ⟨hb, hd, hall⟩ := hNm.bijective_map_of_eq_boundary_groups (ι := bincl N) hπ
    IsEmbedding.subtypeVal Subtype.range_coe hbd (hN₀ b) (hN₀ d) γ hle hge
  have := (hNm.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have := (hMo.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  -- every component of the second boundary carries the group
  have hsurj : ∀ a : manifoldBoundary 3 M, Surjective (FundamentalGroup.map (bincl M) a) := by
    intro a
    obtain ⟨e, w, w', h⟩ := exists_match_right hφ a
    have he : ∀ η : Quotient (bincl N e) (bincl N e), ∃ β : Quotient e e, β.map (bincl N) = η := by
      have aux : ∀ c, Surjective (FundamentalGroup.map (bincl N) c) → e ∈ connectedComponent c →
          ∀ η : Quotient (bincl N e) (bincl N e), ∃ β : Quotient e e, β.map (bincl N) = η :=
        fun c hc hec η => by
        rw [← pathComponent_eq_connectedComponent] at hec
        obtain ⟨δ⟩ := hec
        obtain ⟨β, hβ⟩ :=
          exists_map_eq hc (conj ((Path.Homotopic.Quotient.mk δ).map (bincl N)) η)
        refine ⟨conj (Path.Homotopic.Quotient.mk δ).symm β, ?_⟩
        rw [show (conj (Path.Homotopic.Quotient.mk δ).symm β).map (bincl N) =
          conj ((Path.Homotopic.Quotient.mk δ).map (bincl N)).symm (β.map (bincl N)) by
            simp only [conj, quotient_map_trans, quotient_map_symm], hβ, conj_symm_conj]
      exact (hall e).elim (aux b hb.2) (aux d hd.2)
    intro η
    obtain ⟨β, hβ⟩ := he (conj w.symm (φ.symm (conj w' η)))
    obtain ⟨α, hα⟩ := h.1 β
    refine ⟨α, conj_injective w' (hα.symm.trans ?_)⟩
    rw [hβ, show conj w (conj w.symm (φ.symm (conj w' η))) = φ.symm (conj w' η) by
      simpa [quotient_symm_symm] using conj_symm_conj w.symm (φ.symm (conj w' η))]
    exact φ.apply_symm_apply _
  obtain ⟨a₀, -⟩ := exists_match_left hφ b
  have hone : ∀ a, a ∈ connectedComponent a₀ := fun a => by
    obtain ⟨γ⟩ : Nonempty (Quotient (bincl M a₀) (bincl M a)) :=
      ⟨.mk (PathConnectedSpace.somePath _ _)⟩
    refine hsep a₀ a γ (fun β => ?_) fun α => ?_
    · obtain ⟨α, hα⟩ := exists_map_eq (hsurj a₀) (conj γ (β.map (bincl M)))
      exact ⟨α, by rw [hα]; simp [conj, Path.Homotopic.Quotient.trans_assoc]⟩
    · obtain ⟨β, hβ⟩ := exists_map_eq (hsurj a) (conj γ.symm (α.map (bincl M)))
      exact ⟨β, by rw [hβ]; simp [conj, quotient_symm_symm, trans_cancel_left]⟩
  have : PreconnectedSpace (manifoldBoundary 3 M) :=
    ⟨by rw [← eq_univ_of_forall hone]; exact isPreconnected_connectedComponent⟩
  have : ConnectedSpace (manifoldBoundary 3 M) := { toNonempty := ⟨a₀⟩ }
  have : PathConnectedSpace (manifoldBoundary 3 M) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact hMo.1.not_bijective_map_of_connected_boundary (ι := bincl M) IsEmbedding.subtypeVal
    Subtype.range_coe ⟨fun θ => (hns a₀).false (((Homeomorph.setCongr
      (eq_univ_of_forall hone)).trans (Homeomorph.Set.univ _)).trans θ)⟩ a₀ ⟨hM₀ a₀, hsurj a₀⟩

/-- An isomorphism that preserves the peripheral structures pairs the boundaries: a homeomorphism
of them and a correspondence of path classes along it such that a homeomorphism of the manifolds
realising both induces the isomorphism. -/
theorem PreservesPeripheralStructure.exists_boundary_pairing [Nonempty (manifoldBoundary 3 N)]
    (hMo : IsOrientableManifold 3 M) (hNo : IsOrientableManifold 3 N)
    (hM₀ : IsPi1Injective (manifoldBoundary 3 M)) (hN₀ : IsPi1Injective (manifoldBoundary 3 N))
    (hns : ∀ b : manifoldBoundary 3 N,
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hsepM : ∀ (a c : manifoldBoundary 3 M) (γ : Quotient (a : M) c),
      (∀ β : Quotient c c, ∃ α : Quotient a a,
        (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
          γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
      (∀ α : Quotient a a, ∃ β : Quotient c c,
        (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
          γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
        c ∈ connectedComponent a)
    (hsepN : ∀ (b d : manifoldBoundary 3 N) (γ : Quotient (b : N) d),
      (∀ β : Quotient d d, ∃ α : Quotient b b,
        (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N))).trans γ =
          γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
      (∀ α : Quotient b b, ∃ β : Quotient d d,
        (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N))).trans γ =
          γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
        d ∈ connectedComponent b) :
    ∃ (e : manifoldBoundary 3 N ≃ₜ manifoldBoundary 3 M)
      (Θ : BoundaryPathIso (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))
        (e : C(manifoldBoundary 3 N, manifoldBoundary 3 M))),
      ∀ (H : N ≃ₜ M) (hH : ∀ p : manifoldBoundary 3 N, H p = e p),
        (∀ (p q : manifoldBoundary 3 N) (η : Quotient (p : N) q),
            Θ.toEquiv p q η = quotientHomeomorphEquiv H (hH p) (hH q) η) →
          InducesOnFundamentalGroup (H : C(N, M)) φ.toMonoidHom := by
  have := hMo.1.t2Space
  have := hNo.1.t2Space
  have hTc := hNo.1.isClosedTopologicalManifold_boundary (m := 1)
  have hSc := hMo.1.isClosedTopologicalManifold_boundary (m := 1)
  have := hTc.compactSpace
  have := hTc.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have := hSc.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  let rep : ConnectedComponents (manifoldBoundary 3 N) → manifoldBoundary 3 N := Quotient.out
  have hrep : ∀ K, (rep K : ConnectedComponents (manifoldBoundary 3 N)) = K := Quotient.out_eq
  choose a w w' hm using fun K => exists_match_left hφ (rep K)
  let σ : ConnectedComponents (manifoldBoundary 3 N) → ConnectedComponents (manifoldBoundary 3 M) :=
    fun K => (a K : ConnectedComponents (manifoldBoundary 3 M))
  have hσi : Injective σ := fun K K' h => by
    have h' := (hm K).same_component hsepN (hm K') (ConnectedComponents.coe_eq_coe'.1 h.symm)
    rw [← hrep K, ← hrep K', ConnectedComponents.coe_eq_coe]
    exact connectedComponent_eq h'
  have hσs : Surjective σ := fun L => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe L
    obtain ⟨b, v, v', h⟩ := exists_match_right hφ z
    refine ⟨(b : ConnectedComponents (manifoldBoundary 3 N)),
      ConnectedComponents.coe_eq_coe'.2 ?_⟩
    exact h.symm.same_component hsepM (hm _).symm (ConnectedComponents.coe_eq_coe'.1 (hrep _))
  -- the components
  let C : ConnectedComponents (manifoldBoundary 3 N) → Set (manifoldBoundary 3 N) :=
    fun K => ConnectedComponents.mk ⁻¹' {K}
  let D : ConnectedComponents (manifoldBoundary 3 N) → Set (manifoldBoundary 3 M) :=
    fun K => ConnectedComponents.mk ⁻¹' {σ K}
  have hC : ∀ K, C K = connectedComponent (rep K) := fun K => by
    rw [← connectedComponents_preimage_singleton]
    exact congrArg (fun L => ConnectedComponents.mk ⁻¹' {L}) (hrep K).symm
  have hD : ∀ K, D K = connectedComponent (a K) := fun K => connectedComponents_preimage_singleton
  have hex : ∀ K, ∃ (g : C K ≃ₜ D K) (d : Quotient (g ⟨rep K, hrep K⟩ : manifoldBoundary 3 M)
    (a K)),
      ∀ β : Quotient (⟨rep K, hrep K⟩ : C K) ⟨rep K, hrep K⟩,
        φ (conj (w K) ((β.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C K, _))).map (bincl N))) =
          conj ((w' K).trans (d.map (bincl M)).symm)
            (((β.map (g : C(C K, D K))).map (⟨Subtype.val, continuous_subtype_val⟩ :
              C(D K, manifoldBoundary 3 M))).map (bincl M)) := by
    intro K
    have hCK : IsClosedTopologicalManifold 2 (C K) :=
      (hC K) ▸ hNo.isClosedTopologicalManifold_boundaryComponent (rep K)
    have hDK : IsClosedTopologicalManifold 2 (D K) :=
      (hD K) ▸ hMo.isClosedTopologicalManifold_boundaryComponent (a K)
    have hCo : IsOrientableManifold 2 (C K) :=
      (hC K) ▸ hNo.isOrientableManifold_boundaryComponent (rep K)
    have hDo : IsOrientableManifold 2 (D K) :=
      (hD K) ▸ hMo.isOrientableManifold_boundaryComponent (a K)
    have : ConnectedSpace (C K) :=
      (hC K) ▸ Subtype.connectedSpace isConnected_connectedComponent
    have : ConnectedSpace (D K) :=
      (hD K) ▸ Subtype.connectedSpace isConnected_connectedComponent
    have hsphere : IsEmpty (C K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (hC K) ▸ hns (rep K)
    let c : C(C K, manifoldBoundary 3 N) := ⟨Subtype.val, continuous_subtype_val⟩
    let c' : C(D K, manifoldBoundary 3 M) := ⟨Subtype.val, continuous_subtype_val⟩
    let z : C K := ⟨rep K, hrep K⟩
    let z' : D K := ⟨a K, rfl⟩
    have := nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hCK hsphere z
    have hb := bijective_map_val_of_connectedComponent_subset (L := C K) (x := rep K) (hrep K)
      (hC K).ge
    have hb' := bijective_map_val_of_connectedComponent_subset (L := D K) (x := a K) rfl (hD K).ge
    obtain ⟨E, hE⟩ := exists_equivOfPath_eq_conj (w K)
    obtain ⟨E', hE'⟩ := exists_equivOfPath_eq_conj (w' K)
    let f : FundamentalGroup (C K) z →* FundamentalGroup M x := φ.toMonoidHom.comp
      (E.toMonoidHom.comp ((FundamentalGroup.map (bincl N) (rep K)).comp
        (FundamentalGroup.map c z)))
    let f' : FundamentalGroup (D K) z' →* FundamentalGroup M x :=
      E'.toMonoidHom.comp ((FundamentalGroup.map (bincl M) (a K)).comp (FundamentalGroup.map c' z'))
    have hf : Injective f := φ.injective.comp (E.injective.comp ((hN₀ (rep K)).comp hb.1))
    have hf' : Injective f' := E'.injective.comp ((hM₀ (a K)).comp hb'.1)
    have hfe : ∀ β : Quotient z z, f β = φ (conj (w K) ((β.map c).map (bincl N))) :=
      fun β => congrArg φ (hE _)
    have hfe' : ∀ α : Quotient z' z', f' α = conj (w' K) ((α.map c').map (bincl M)) :=
      fun α => hE' _
    have hr : f.range = f'.range := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨β, rfl⟩
        obtain ⟨α, hα⟩ := (hm K).1 (Path.Homotopic.Quotient.map β c)
        obtain ⟨α', hα'⟩ := hb'.2 α
        refine ⟨α', (hfe' α').trans (Eq.trans ?_ ((hfe β).trans hα).symm)⟩
        exact congrArg (fun q : Quotient (a K) (a K) => conj (w' K) (q.map (bincl M))) hα'
      · rintro _ ⟨α, rfl⟩
        obtain ⟨β, hβ⟩ := (hm K).2 (Path.Homotopic.Quotient.map α c')
        obtain ⟨β', hβ'⟩ := hb.2 β
        refine ⟨β', (hfe β').trans (Eq.trans ?_ (hβ.trans (hfe' α).symm))⟩
        exact congrArg (fun q : Quotient (rep K) (rep K) => φ (conj (w K) (q.map (bincl N)))) hβ'
    let ψ : FundamentalGroup (C K) z ≃* FundamentalGroup (D K) z' :=
      (MonoidHom.ofInjective hf).trans
        ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hf').symm)
    have hψ : ∀ β, f' (ψ β) = f β := fun β => MonoidHom.apply_ofInjective_symm hf' _
    obtain ⟨g, q, hq⟩ := exists_homeomorph_inducing hCK hDK hCo hDo ψ
    refine ⟨g, (Path.Homotopic.Quotient.mk q).map c', fun β => ?_⟩
    have hq' : ψ β = (Path.Homotopic.Quotient.mk q).symm.trans
        ((β.map (g : C(C K, D K))).trans (.mk q)) := (hq β).symm
    rw [← hfe, ← hψ, hfe', hq', conj_trans]
    simp only [conj, quotient_map_trans, quotient_map_symm, quotient_symm_symm]
    rfl
  choose g d hg using hex
  -- the homeomorphism of the boundaries
  let e₀ : manifoldBoundary 3 N → manifoldBoundary 3 M := fun b => g _ ⟨b, rfl⟩
  have he₀ : ∀ K (z : C K), e₀ z = g K z := by
    rintro K ⟨b, hb⟩
    obtain rfl : (b : ConnectedComponents (manifoldBoundary 3 N)) = K := hb
    rfl
  have hCo : ∀ K, IsOpen (C K) := fun K => hC K ▸ isOpen_connectedComponent
  have he₀c : Continuous e₀ := continuous_iff_continuousAt.2 fun b => by
    refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      ((hCo _).mem_nhds (show b ∈ C b from rfl)))
    exact (continuous_subtype_val.comp (g _).continuous).congr fun z => (he₀ _ z).symm
  have he₀b : Bijective e₀ := by
    refine ⟨fun b b' h => ?_, fun z => ?_⟩
    · have hb : (b : ConnectedComponents (manifoldBoundary 3 N)) = b' := hσi (by
        rw [← (g _ ⟨b, rfl⟩).2, ← (g _ ⟨b', rfl⟩).2]
        exact congrArg _ h)
      have h' := (he₀ _ ⟨b, hb⟩).symm.trans (h.trans (he₀ _ ⟨b', rfl⟩))
      exact congrArg Subtype.val ((g _).injective (Subtype.ext h'))
    · obtain ⟨K, hK⟩ := hσs (z : ConnectedComponents (manifoldBoundary 3 M))
      exact ⟨(g K).symm ⟨z, hK.symm⟩, by rw [he₀, Homeomorph.apply_symm_apply]⟩
  let e := he₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ he₀b)
  let ec : C(manifoldBoundary 3 N, manifoldBoundary 3 M) := e
  -- at the chosen points
  have hbase : ∀ K, ∃ v : Quotient x (bincl M (ec (rep K))), ∀ β : Quotient (rep K) (rep K),
      φ (conj (w K) (β.map (bincl N))) = conj v ((β.map ec).map (bincl M)) := fun K => by
    have hz : ec (rep K) = g K ⟨rep K, hrep K⟩ := he₀ K ⟨rep K, hrep K⟩
    refine ⟨(((w' K).trans ((d K).map (bincl M)).symm)).cast rfl (congrArg (bincl M) hz),
      fun β => ?_⟩
    obtain ⟨β', hβ'⟩ := (bijective_map_val_of_connectedComponent_subset (L := C K) (x := rep K)
      (hrep K) (hC K).ge).2 β
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β'
    obtain rfl : Path.Homotopic.Quotient.mk (l.map continuous_subtype_val) = β := hβ'
    refine (hg K (.mk l)).trans ?_
    generalize (w' K).trans ((d K).map (bincl M)).symm = u
    induction u using Path.Homotopic.Quotient.ind with | mk u => ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    have hl : ∀ s, ((g K (l s) : manifoldBoundary 3 M) : M) = (ec (l s) : M) :=
      fun s => congrArg Subtype.val (he₀ K (l s)).symm
    simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;> first | rfl | exact hl _
  choose v hv using hbase
  -- the paths to the points
  have hjoin : ∀ b : manifoldBoundary 3 N,
      Joined (rep (b : ConnectedComponents (manifoldBoundary 3 N))) b := fun b => by
    have h : b ∈ connectedComponent (rep b) := hC b ▸ (rfl : b ∈ C b)
    rw [← pathComponent_eq_connectedComponent] at h
    exact h
  let δ := fun b => Path.Homotopic.Quotient.mk (hjoin b).somePath
  let u : ∀ b, Quotient y (bincl N b) := fun b => (w b).trans ((δ b).map (bincl N))
  let u' : ∀ b, Quotient x (bincl M (ec b)) := fun b => (v b).trans (((δ b).map ec).map (bincl M))
  obtain ⟨Θ, hΘ⟩ := exists_boundaryPathIso_of_paths (i' := bincl M) (b := ec) φ u u'
    fun p q α => by
      have hpq : (p : ConnectedComponents (manifoldBoundary 3 N)) = q := by
        induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
        rw [eq_comm, ConnectedComponents.coe_eq_coe']
        exact (isPreconnected_range l.continuous).subset_connectedComponent ⟨0, l.source⟩
          ⟨1, l.target⟩
      have key : ∀ K K' (s : Quotient (rep K) p) (s' : Quotient (rep K') q), K = K' →
          φ (((w K).trans (s.map (bincl N))).trans ((α.map (bincl N)).trans
              ((w K').trans (s'.map (bincl N))).symm)) =
            ((v K).trans ((s.map ec).map (bincl M))).trans (((α.map ec).map (bincl M)).trans
              ((v K').trans ((s'.map ec).map (bincl M))).symm) := by
        rintro K _ s s' rfl
        have h := hv K (s.trans (α.trans s'.symm))
        simp only [conj, quotient_map_trans, quotient_map_symm, quotient_trans_symm,
          Path.Homotopic.Quotient.trans_assoc] at h ⊢
        exact h
      exact key _ _ (δ p) (δ q) hpq
  refine ⟨e, Θ, fun H hH hHΘ => ?_⟩
  obtain ⟨b⟩ := ‹Nonempty (manifoldBoundary 3 N)›
  obtain ⟨U, hU⟩ := Path.Homotopic.Quotient.mk_surjective (u b)
  obtain ⟨V, hV⟩ := Path.Homotopic.Quotient.mk_surjective (u' b)
  refine ⟨(U.map H.continuous).trans (V.symm.cast (hH b) rfl), fun γ => ?_⟩
  have h := (hHΘ b b ((u b).symm.trans (Path.Homotopic.Quotient.trans γ (u b)))).symm.trans
    (hΘ b b _)
  simp only [trans_cancel_left, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h
  have h' := congrArg (fun q => (u' b).trans (q.trans (u' b).symm)) h
  simp only [trans_cancel_left, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h'
  refine h'.symm.trans ?_
  rw [← hU, ← hV]
  exact (equivOfPath_map_eq H U (hH b) V γ).symm

end

end Canon

end
