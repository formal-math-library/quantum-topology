/-
The group of the boundary surface of a handlebody maps onto the group of the handlebody.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardRank
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The Heegaard surface generates the groups of the two sides and of the space

Pushing the standard handlebody down to height `0` carries a loop at a point of height `0` to a
loop in the boundary surface, and moves the base point not at all.  So the group of a Heegaard
surface maps onto the groups of the two pieces, and, as every loop of the space is homotopic to
one in the first piece, onto the group of the space.

## Main results

* `FarTopology.SkeinFloer.Splitting.surjective_map_of_path`: change of base point.
* `FarTopology.SkeinFloer.Splitting.surjective_map_surface_fst`,
  `FarTopology.SkeinFloer.Splitting.surjective_map_surface_snd`: onto the pieces.
* `FarTopology.SkeinFloer.Splitting.surjective_map_fst`,
  `FarTopology.SkeinFloer.Splitting.surjective_map_surface`: onto the space.
-/

open Set Topology Manifold3
open scoped unitInterval

noncomputable section

namespace FarTopology.SkeinFloer.Splitting

section BasePoint

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- A loop at a point is homotopic to a loop from the source as soon as this holds at a point
joined to it in the source. -/
theorem surjective_map_of_path {x₀ x₁ : X} (δ : Path x₀ x₁)
    (h : Function.Surjective (FundamentalGroup.map f x₀)) :
    Function.Surjective (FundamentalGroup.map f x₁) := by
  intro c
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨b, hb⟩ := h (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((δ.map f.continuous).trans γ).trans (δ.map f.continuous).symm)))
  obtain ⟨ω, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  refine ⟨FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((δ.symm.trans ω).trans δ)), ?_⟩
  change Path.Homotopic.Quotient.mk (((δ.symm.trans ω).trans δ).map f.continuous) =
    Path.Homotopic.Quotient.mk γ
  change Path.Homotopic.Quotient.mk (ω.map f.continuous) = Path.Homotopic.Quotient.mk
    (((δ.map f.continuous).trans γ).trans (δ.map f.continuous).symm) at hb
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, hb, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end BasePoint

/-- In the standard handlebody every loop at a point of height `0` is homotopic to a loop in the
boundary surface. -/
theorem exists_frontier_loop {g : ℕ} {p₀ : ↥(handlebody g)} (h0 : p₀.1.2 = 0)
    (γ : Path p₀ p₀) : ∃ q : Path p₀ p₀,
      (∀ t, (q t : ℂ × ℝ) ∈ frontier (handlebody g)) ∧ q.Homotopic γ := by
  let fl : C(↥(handlebody g), ↥(handlebody g)) :=
    ⟨fun p => ⟨(p.1.1, 0), p.2.1, left_mem_Icc.2 zero_le_one⟩, by fun_prop⟩
  have hfl : fl p₀ = p₀ := Subtype.ext (Prod.ext rfl h0.symm)
  let q : Path p₀ p₀ := (γ.map fl.continuous).cast hfl.symm hfl.symm
  refine ⟨q, fun t => ?_, Path.Homotopic.symm ⟨
    { toFun := fun z => ⟨((γ z.2).1.1, (1 - (z.1 : ℝ)) * (γ z.2).1.2), (γ z.2).2.1,
        mul_nonneg (sub_nonneg.2 z.1.2.2) (γ z.2).2.2.1,
        mul_le_one₀ (sub_le_self _ z.1.2.1) (γ z.2).2.2.1 (γ z.2).2.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp [q, fl])
      prop' := ?_ }⟩⟩
  · refine ⟨subset_closure (q t).2, fun hi => ?_⟩
    have h : ((γ t).1.1, (0 : ℝ)) ∈ interior (discWithHoles g ×ˢ Icc (0 : ℝ) 1) := hi
    rw [interior_prod_eq, interior_Icc] at h
    exact lt_irrefl (0 : ℝ) h.2.1
  · rintro u t (rfl | rfl)
    · exact Subtype.ext (Prod.ext (by simp) (by simp [h0]))
    · exact Subtype.ext (Prod.ext (by simp) (by simp [h0]))

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The Heegaard surface is path connected. -/
theorem isPathConnected_surface (h : IsHeegaardSplitting g H₁ H₂) :
    IsPathConnected (H₁ ∩ H₂) := by
  obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  exact isPathConnected_iff_pathConnectedSpace.2
    (eS.symm.surjective.pathConnectedSpace eS.symm.continuous)

/-- The group of the Heegaard surface maps onto the group of the first piece. -/
theorem surjective_map_surface_fst (h : IsHeegaardSplitting g H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_left : C(↥(H₁ ∩ H₂), ↥H₁)) x) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨p, hp⟩ := frontier_handlebody_nonempty g
  have hp' : p ∈ handlebody g := by
    have hc : IsClosed (handlebody g) := (isClosed_discWithHoles g).prod isClosed_Icc
    exact hc.frontier_subset hp
  let p₀ : ↥(handlebody g) := ⟨(p.1, 0), hp'.1, left_mem_Icc.2 zero_le_one⟩
  have hp₀ : (p₀ : ℂ × ℝ) ∈ frontier (handlebody g) := by
    refine ⟨subset_closure p₀.2, fun hi => ?_⟩
    have h : (p.1, (0 : ℝ)) ∈ interior (discWithHoles g ×ˢ Icc (0 : ℝ) 1) := hi
    rw [interior_prod_eq, interior_Icc] at h
    exact lt_irrefl (0 : ℝ) h.2.1
  let x₀ : ↥(H₁ ∩ H₂) := ⟨e.symm p₀, (e.symm p₀).2, (he _).2
    (by rw [e.apply_symm_apply]; exact hp₀)⟩
  have : PathConnectedSpace ↥(H₁ ∩ H₂) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_surface h)
  refine surjective_map_of_path _ (PathConnectedSpace.somePath x₀ x) fun c => ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  let γ' : Path p₀ p₀ := (γ.map e.continuous).cast (e.apply_symm_apply p₀).symm
    (e.apply_symm_apply p₀).symm
  obtain ⟨q, hq, hh⟩ := exists_frontier_loop rfl γ'
  let q' : Path (e.symm p₀ : M) (e.symm p₀) :=
    (q.map (continuous_subtype_val.comp e.symm.continuous))
  have hq' : ∀ t, q' t ∈ H₁ ∩ H₂ := fun t => ⟨(e.symm (q t)).2, (he _).2 (by
    rw [e.apply_symm_apply]; exact hq t)⟩
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((q'.subtypeMk hq').cast rfl rfl : Path x₀ x₀)), ?_⟩
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk γ
  refine Path.Homotopic.Quotient.eq.2 ?_
  refine Path.Homotopic.of_forall_eq (p' := q.map e.symm.continuous)
    (q' := γ'.map e.symm.continuous) (fun _ => Subtype.ext rfl) (fun t => ?_)
    (hh.map ⟨e.symm, e.symm.continuous⟩)
  exact (e.symm_apply_apply (γ t)).symm

/-- The group of the Heegaard surface maps onto the group of the second piece. -/
theorem surjective_map_surface_snd (h : IsHeegaardSplitting g H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right : C(↥(H₁ ∩ H₂), ↥H₂))
        x) := by
  let s : C(↥(H₂ ∩ H₁), ↥(H₁ ∩ H₂)) := ContinuousMap.inclusion (inter_comm H₂ H₁).subset
  intro c
  obtain ⟨b, hb⟩ := surjective_map_surface_fst h.symm ⟨x.1, x.2.2, x.2.1⟩ c
  refine ⟨FundamentalGroup.map s _ b, ?_⟩
  rw [← hb]
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  rfl

/-- The group of the first piece maps onto the group of the space. -/
theorem surjective_map_fst (h : IsHeegaardSplitting g H₁ H₂) (x : ↥H₁) :
    Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥H₁, M)) x) := by
  intro c
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨q, hq, hh⟩ := h.exists_path_fst_homotopic γ x.2 x.2
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((q.subtypeMk hq).cast rfl rfl : Path x x)), ?_⟩
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk γ
  exact Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.of_forall_eq (p' := q) (q' := γ) (fun _ => rfl) (fun _ => rfl) hh)

/-- The group of the Heegaard surface maps onto the group of the space. -/
theorem surjective_map_surface (h : IsHeegaardSplitting g H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(H₁ ∩ H₂), M)) x) := by
  intro c
  obtain ⟨b, rfl⟩ := surjective_map_fst h ⟨x.1, x.2.1⟩ c
  obtain ⟨a, rfl⟩ := surjective_map_surface_fst h x b
  refine ⟨a, ?_⟩
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  rfl

end FarTopology.SkeinFloer.Splitting
