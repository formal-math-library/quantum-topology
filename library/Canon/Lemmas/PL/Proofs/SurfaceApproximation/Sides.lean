/-
Discs in a surface between arcs that replace the edges of a triangulation.
-/
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Gluing

/-!
# Discs between arcs for the edges of a triangulated surface

The edges of a triangulated surface are replaced by arcs between the same points, which meet in ends
only.  The three arcs of a triangle form a Jordan curve.  When it bounds a disc without further
vertices, this disc meets no other arc, and the discs of two triangles do not overlap.

## Main results

* `PL.isJordanCurve_sides`
* `PL.notMem_arc_of_disc`
* `PL.eq_of_disc_inter`
-/

open Set Metric Topology Geometry Canon
open Jordan (IsArc IsJordanCurve)
open NormalSurfaces.Conjugacy

namespace PL

/-- An arc without one end is connected. -/
theorem isPreconnected_arc_diff {X : Type*} [TopologicalSpace X] {A : Set X} {p q : X}
    (h : IsArc A p q) : IsPreconnected (A \ {p}) := by
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := h
  rw [← image_singleton, ← hi.image_sdiff_subset
    (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one)), Icc_sdiff_left]
  exact isPreconnected_Ioc.image γ (hγ.mono Ioc_subset_Icc_self)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- A connected set that meets an open disc of a surface but not its rim lies in the open disc. -/
theorem subset_openDisc (hN : TopManifold.IsTopologicalManifold 2 L.space)
    {D : C((closedBall (0 : ℂ) 1), L.space)} (hD : Function.Injective D) {S : Set F}
    (hS : IsPreconnected S) (hSL : S ⊆ L.space)
    (hr : Disjoint S ((fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ = 1}))
    (h : (S ∩ (fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ < 1}).Nonempty) :
    S ⊆ (fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ < 1} := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_eq_image hN hD
  have hc : IsClosed (range fun z => (D z : F)) := (isCompact_range (by fun_prop)).isClosed
  refine fun x hx => hUe.subset ⟨hSL hx, ((isPreconnected_iff_subset_of_disjoint.1 hS U _ hU
    hc.isOpen_compl (fun y hy => ?_) ?_).resolve_right fun h' => ?_) hx⟩
  · by_cases hy' : y ∈ range fun z => (D z : F)
    · obtain ⟨z, rfl⟩ := hy'
      exact .inl (hUe.superset ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 =>
        disjoint_left.1 hr hy ⟨z, h1, rfl⟩, rfl⟩).2
    · exact .inr hy'
  · refine eq_empty_of_forall_notMem fun y hy => hy.2.2 ?_
    obtain ⟨z, -, hz⟩ := hUe.subset ⟨hSL hy.1, hy.2.1⟩
    exact ⟨z, hz⟩
  · obtain ⟨y, hy, z, -, hz⟩ := h
    exact h' hy ⟨z, hz⟩

variable [DecidableEq E] {hK : K.faces.Finite} {p : E → F} {A : Finset E → Set F}
  (hA : ∀ a b, a ≠ b → {a, b} ∈ K.faces → IsArc (A {a, b}) (p a) (p b))
  (hAA : ∀ e ∈ topFaces hK 1, ∀ e' ∈ topFaces hK 1, e ≠ e' → A e ∩ A e' ⊆ p '' (e ∩ e'))
  {t : Finset E} (ht : t ∈ topFaces hK 2)

include hA hAA ht

omit [NormedSpace ℝ F] in
/-- The arcs of a triangle form a Jordan curve. -/
theorem isJordanCurve_sides : IsJordanCurve {x | ∃ e ∈ topFaces hK 1, e ⊆ t ∧ x ∈ A e} := by
  obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have hf : ∀ u v, {u, v} ⊆ ({a, b, c} : Finset E) → u ≠ v → {u, v} ∈ topFaces hK 1 :=
    fun u v h huv => (mem_topFaces hK).2 ⟨K.down_closed htK h (by simp), Finset.card_pair huv⟩
  have h₁ := hf a b (by simp) hab
  have h₂ := hf b c (by simp) hbc
  have h₃ := hf c a (by simp [Finset.insert_subset_iff]) hac.symm
  have hi : ∀ x y z, x ≠ y → y ≠ z → z ≠ x → {x, y} ∈ topFaces hK 1 → {y, z} ∈ topFaces hK 1 →
      A {x, y} ∩ A {y, z} = {p y} := fun x y z hxy hyz hzx h h' => by
    refine subset_antisymm (fun w hw => ?_) (singleton_subset_iff.2
      ⟨(hA x y hxy ((mem_topFaces hK).1 h).1).right_mem,
        (hA y z hyz ((mem_topFaces hK).1 h').1).left_mem⟩)
    obtain ⟨v, ⟨hv, hv'⟩, rfl⟩ := hAA _ h _ h' (fun he => by
      have : x ∈ ({y, z} : Finset E) := he ▸ Finset.mem_insert_self x _
      simp [hxy, hzx.symm] at this) hw
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hv hv'
    rcases hv with rfl | rfl
    · exact (hv'.elim hxy hzx.symm).elim
    · rfl
  have key := (hA a b hab ((mem_topFaces hK).1 h₁).1).isJordanCurve_union
    ((hA b c hbc ((mem_topFaces hK).1 h₂).1).union (hA c a hac.symm ((mem_topFaces hK).1 h₃).1)
      (hi b c a hbc hac.symm hab h₂ h₃)) (by
        rw [inter_union_distrib_left, hi a b c hab hbc hac.symm h₁ h₂, inter_comm,
          hi c a b hac.symm hab hbc h₃ h₁, union_comm, singleton_union])
  convert key using 1
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, het, hx⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 ((mem_topFaces hK).1 he).2
    have hu := het (Finset.mem_insert_self u {v})
    have hv := het (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    exacts [(huv rfl).elim, .inl hx, .inr (.inr (Finset.pair_comm u v ▸ hx)),
      .inl (Finset.pair_comm u v ▸ hx), (huv rfl).elim, .inr (.inl hx), .inr (.inr hx),
      .inr (.inl (Finset.pair_comm u v ▸ hx)), (huv rfl).elim]
  · rintro (hx | hx | hx)
    exacts [⟨_, h₁, by simp, hx⟩,
      ⟨_, h₂, by simp, hx⟩,
      ⟨_, h₃, by simp [Finset.insert_subset_iff], hx⟩]

omit [NormedSpace ℝ F] hAA in
/-- The vertices of a triangle go to the Jordan curve. -/
theorem mem_sides {v : E} (hv : v ∈ t) : p v ∈ {x | ∃ e ∈ topFaces hK 1, e ⊆ t ∧ x ∈ A e} := by
  obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) v
  have h : {v, u} ⊆ t := Finset.insert_subset hv (Finset.singleton_subset_iff.2 hu)
  have hK' := K.down_closed htK h (by simp)
  exact ⟨{v, u}, (mem_topFaces hK).2 ⟨hK', Finset.card_pair huv.symm⟩, h,
    (hA v u huv.symm hK').left_mem⟩

variable (hN : TopManifold.IsTopologicalManifold 2 L.space)
  (hAL : ∀ e ∈ topFaces hK 1, A e ⊆ L.space)
  {D : C((closedBall (0 : ℂ) 1), L.space)} (hD : Function.Injective D)
  (hr : (fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ = 1} = {x | ∃ e ∈ topFaces hK 1, e ⊆ t ∧ x ∈ A e})
  (hv : ∀ v, {v} ∈ K.faces → p v ∈ (range fun z => (D z : F)) → v ∈ t)

include hN hAL hD hr hv

/-- An open disc with the arcs of a triangle as rim that has no further vertex meets no arc. -/
theorem notMem_arc_of_disc {e : Finset E} (he : e ∈ topFaces hK 1) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : (D z : F) ∉ A e := by
  intro hze
  have hzr : (D z : F) ∉ {x | ∃ e ∈ topFaces hK 1, e ⊆ t ∧ x ∈ A e} := fun h => by
    obtain ⟨w, hw, hwz⟩ := hr.superset h
    exact hz.ne (hD (Subtype.ext hwz) ▸ hw)
  by_cases het : e ⊆ t
  · exact hzr ⟨e, he, het, hze⟩
  obtain ⟨w, hwe, hwt⟩ := Finset.not_subset.1 het
  obtain ⟨heK, he2⟩ := (mem_topFaces hK).1 he
  obtain ⟨w', hw', rfl⟩ : ∃ w', w ≠ w' ∧ e = {w, w'} := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
    rcases Finset.mem_insert.1 hwe with rfl | h
    · exact ⟨b, hab, rfl⟩
    · rw [Finset.mem_singleton.1 h]
      exact ⟨a, hab.symm, Finset.pair_comm a b⟩
  have harc := hA w w' hw' heK
  have hK' : ∀ v ∈ ({w, w'} : Finset E), {v} ∈ K.faces := fun v hv =>
    K.down_closed heK (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨y, -, hy⟩ := subset_openDisc hN hD (isPreconnected_arc_diff harc.symm)
    (sdiff_subset.trans (hAL _ he)) (disjoint_left.2 fun y hy hyr => by
      rw [hr] at hyr
      obtain ⟨e', he', he't, hye'⟩ := hyr
      obtain ⟨v, ⟨hve, hve'⟩, rfl⟩ := hAA _ he e' he' (fun h => het (h ▸ he't)) ⟨hy.1, hye'⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hve) with rfl | h
      · exact hwt (he't hve')
      · exact hy.2 (by rw [Finset.mem_singleton.1 h]; rfl))
    ⟨D z, ⟨hze, fun h => hzr (mem_singleton_iff.1 h ▸ mem_sides hA ht
      (hv w' (hK' w' (by simp)) ⟨z, h⟩))⟩, z, hz, rfl⟩ ⟨harc.left_mem, harc.ne⟩
  exact hwt (hv w (hK' w hwe) ⟨y, hy⟩)

/-- Two discs with the arcs of triangles as rims that have no further vertices do not overlap. -/
theorem eq_of_disc_inter {s : Finset E} (hs : s ∈ topFaces hK 2)
    {D' : C((closedBall (0 : ℂ) 1), L.space)} (hD' : Function.Injective D')
    (hr' : (fun z => (D' z : F)) '' {z | ‖(z : ℂ)‖ = 1} =
      {x | ∃ e ∈ topFaces hK 1, e ⊆ s ∧ x ∈ A e})
    (hv' : ∀ v, {v} ∈ K.faces → p v ∈ (range fun z => (D' z : F)) → v ∈ s)
    {z w : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) (hw : ‖(w : ℂ)‖ < 1) (h : D z = D' w) :
    t = s := by
  have hS : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      show {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = Subtype.val ⁻¹' ball 0 1 by ext; simp,
      Subtype.image_preimage_coe, inter_eq_right.2 ball_subset_closedBall]
    exact (convex_ball 0 1).isPreconnected
  have hc : Continuous fun z => (D' z : F) := by fun_prop
  have hsub := subset_openDisc hN hD (hS.image _ hc.continuousOn)
    (image_subset_iff.2 fun z _ => (D' z).2) (disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ hr''
      rw [hr] at hr''
      obtain ⟨e, he, -, hz'⟩ := hr''
      exact notMem_arc_of_disc hA hAA hs hN hAL hD' hr' hv' he hz hz'))
    ⟨D z, ⟨w, hw, by rw [h]⟩, z, hz, rfl⟩
  have hcl : range (fun z => (D' z : F)) ⊆ range fun z => (D z : F) := by
    rw [← image_univ, ← closure_openDisc]
    exact (image_closure_subset_closure_image hc).trans (closure_minimal
      (hsub.trans (image_subset_range _ _)) (isCompact_range (by fun_prop)).isClosed)
  obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
  obtain ⟨hsK, h3'⟩ := (mem_topFaces hK).1 hs
  refine (Finset.eq_of_subset_of_card_le (fun v hvs => hv v (K.down_closed hsK
    (Finset.singleton_subset_iff.2 hvs) (Finset.singleton_nonempty v)) (hcl ?_)) (by omega)).symm
  exact image_subset_range _ _ (hr'.superset (mem_sides hA hs hvs))

end PL
