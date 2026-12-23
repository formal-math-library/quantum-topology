import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts and sheets in a covering

A lift over a part of a set into which the set can be pushed extends to the set. A point over a
set is joined over the set to a point over each point joined to its image.

## Main results

* `IsCoveringMap.exists_lift_of_push`
* `IsCoveringMap.exists_joinedIn_preimage`
* `IsCoveringMap.exists_path_homotopic_preimage`
* `Canon.exists_path_homotopic_of_surjective`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace IsCoveringMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {π : X → M}

/-- A lift over a part of a set extends to the set when the set can be pushed into the part,
which is kept in itself. -/
theorem exists_lift_of_push (hπ : IsCoveringMap π) {P K : Set M} (hPK : P ⊆ K) {F : M → X}
    (hF : ContinuousOn F P) (hπF : ∀ y ∈ P, π (F y) = y) {Φ : I × M → M}
    (hΦ : ContinuousOn Φ (univ ×ˢ K)) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦP : ∀ s, ∀ x ∈ P, Φ (s, x) ∈ P) (hΦ1 : ∀ x ∈ K, Φ (1, x) ∈ P) :
    ∃ G : M → X, ContinuousOn G K ∧ (∀ z ∈ K, π (G z) = z) ∧ EqOn G F P := by
  classical
  let H : C(I × K, M) := ⟨fun w => Φ (unitInterval.symm w.1, w.2),
    hΦ.comp_continuous (by fun_prop) fun w => ⟨trivial, w.2.2⟩⟩
  let f : C(K, X) := ⟨fun z => F (Φ (1, z)), hF.comp_continuous
    (hΦ.comp_continuous (by fun_prop) fun z => ⟨trivial, z.2⟩) fun z => hΦ1 z z.2⟩
  have h0 : ∀ z, H (0, z) = π (f z) := fun z => by
    show Φ (unitInterval.symm 0, (z : M)) = π (F (Φ (1, (z : M))))
    rw [unitInterval.symm_zero, hπF _ (hΦ1 z z.2)]
  set L := hπ.liftHomotopy H f h0
  let G : M → X := fun z => if h : z ∈ K then L (1, ⟨z, h⟩) else F z
  refine ⟨G, ?_, fun z hz => ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (L.continuous.comp (by fun_prop : Continuous fun z : K => ((1 : I), z))).congr fun z => ?_
    simp only [Function.comp_apply, Set.domRestrict_apply, G, dif_pos z.2, Subtype.coe_eta]
  · simp only [G, dif_pos hz]
    have h := congrFun (hπ.liftHomotopy_lifts H f h0) (1, ⟨z, hz⟩)
    simp only [Function.comp_apply] at h
    rw [h]
    show Φ (unitInterval.symm 1, z) = z
    rw [unitInterval.symm_one, hΦ0]
  · simp only [G, dif_pos (hPK hy)]
    let Γ : C(I, X) := ⟨fun s => F (Φ (unitInterval.symm s, y)), hF.comp_continuous
      (hΦ.comp_continuous (by fun_prop) fun s => ⟨trivial, hPK hy⟩) fun s => hΦP _ y hy⟩
    have hL : (⟨fun s => L (s, ⟨y, hPK hy⟩), by fun_prop⟩ : C(I, X)) = Γ := by
      refine DFunLike.coe_injective (hπ.eq_of_comp_eq (ContinuousMap.continuous _)
        (ContinuousMap.continuous _) (funext fun s => ?_) 0 ?_)
      · show π (L (s, ⟨y, hPK hy⟩)) = π (Γ s)
        exact (congrFun (hπ.liftHomotopy_lifts H f h0) (s, ⟨y, hPK hy⟩)).trans
          (hπF _ (hΦP _ y hy)).symm
      · show L (0, ⟨y, hPK hy⟩) = F (Φ (unitInterval.symm 0, y))
        rw [hπ.liftHomotopy_zero, unitInterval.symm_zero]
        rfl
    have h := DFunLike.congr_fun hL 1
    show L (1, ⟨y, hPK hy⟩) = F y
    refine h.trans ?_
    show F (Φ (unitInterval.symm 1, y)) = F y
    rw [unitInterval.symm_one, hΦ0]

/-- A point over a set is joined over it to a point over each point that its image is joined
to in the set. -/
theorem exists_joinedIn_preimage (hπ : IsCoveringMap π) {L : Set M} {x : X} {b : M}
    (h : JoinedIn L (π x) b) : ∃ y, π y = b ∧ JoinedIn (π ⁻¹' L) x y := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨Γ, hΓ, hΓ0⟩ := hπ.exists_path_lifts γ x (γ.source.trans rfl)
  refine ⟨Γ 1, (congrFun hΓ 1).trans γ.target, ⟨⟨Γ, hΓ0, rfl⟩, fun t => ?_⟩⟩
  show π (Γ t) ∈ L
  rw [← Function.comp_apply (f := π), hΓ]
  exact hγ t

/-- A path whose image is homotopic into a set is homotopic into the preimage of the set. -/
theorem exists_path_homotopic_preimage (hπ : IsCoveringMap π) {L : Set M} {x y : X}
    (Γ : Path x y) (η : Path (π x) (π y)) (hη : ∀ t, η t ∈ L)
    (h : (Γ.map hπ.continuous).Homotopic η) :
    ∃ Γ' : Path x y, (∀ t, π (Γ' t) ∈ L) ∧ Γ.Homotopic Γ' := by
  obtain ⟨Λ, hΛ, hΛ0⟩ := hπ.exists_path_lifts η x η.source
  have hend : Λ 1 = y := by
    have h1 := hπ.liftPath_apply_one_eq_of_homotopicRel h x (Γ.map hπ.continuous).source
      η.source
    have hl : (⟨Γ, Γ.continuous⟩ : C(I, X)) =
        hπ.liftPath (Γ.map hπ.continuous) x (Γ.map hπ.continuous).source :=
      (hπ.eq_liftPath_iff' _).2 ⟨rfl, Γ.source⟩
    have hr : Λ = hπ.liftPath η x η.source := (hπ.eq_liftPath_iff' _).2 ⟨hΛ, hΛ0⟩
    have h2 : Γ 1 = Λ 1 :=
      (congrArg (fun F : C(I, X) => F 1) hl).trans (h1.trans (congrArg (fun F : C(I, X) => F 1) hr).symm)
    exact h2.symm.trans Γ.target
  refine ⟨⟨Λ, hΛ0, hend⟩, fun t => ?_, Path.Homotopic.Quotient.eq.1
    (hπ.injective_path_homotopic_map x y ?_)⟩
  · show π (Λ t) ∈ L
    rw [← Function.comp_apply (f := π), hΛ]
    exact hη t
  · show Path.Homotopic.Quotient.map (.mk Γ) _ = Path.Homotopic.Quotient.map (.mk _) _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.eq]
    exact (congrArg (Γ.map hπ.continuous).Homotopic
      (Path.ext (funext fun t => congrFun hΛ t) :
        (⟨Λ, hΛ0, hend⟩ : Path x y).map hπ.continuous = η)).mpr h

end IsCoveringMap

namespace Canon

open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

/-- When the group of a path-connected subspace surjects, every path between its points is
homotopic into it. -/
theorem exists_path_homotopic_of_surjective {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPathConnected A) {a : A}
    (hsurj : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    {q q' : X} (hq : q ∈ A) (hq' : q' ∈ A) (Γ : Path q q') :
    ∃ η : Path q q', (∀ t, η t ∈ A) ∧ Γ.Homotopic η := by
  have := isPathConnected_iff_pathConnectedSpace.1 hA
  let α : Path a ⟨q, hq⟩ := PathConnectedSpace.somePath _ _
  let β : Path a ⟨q', hq'⟩ := PathConnectedSpace.somePath _ _
  let α' : Path (a : X) q := α.map continuous_subtype_val
  let β' : Path (a : X) q' := β.map continuous_subtype_val
  obtain ⟨g, hg⟩ := hsurj (FundamentalGroup.fromPath (qmk ((α'.trans Γ).trans β'.symm)))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let l' : Path (a : X) a := l.map continuous_subtype_val
  have hl : qmk l' = qmk ((α'.trans Γ).trans β'.symm) := hg
  refine ⟨(α'.symm.trans l').trans β', fun t => ?_, Path.Homotopic.Quotient.eq.1 ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [(α _).2, (l _).2, (β _).2]
  · simp only [Path.Homotopic.Quotient.mk_trans, hl, Path.Homotopic.Quotient.mk_symm]
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

end Canon

end
