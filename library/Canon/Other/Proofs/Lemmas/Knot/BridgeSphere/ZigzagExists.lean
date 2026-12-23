import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafExists
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Zigzag
import Canon.Other.Proofs.Lemmas.Topology.SphereZigzag

/-!
# Zigzags exist

If every leaf of a position with at most two punctures is punctured, there are two leaves, one to
each puncture, and the saddles between them form a zigzag.

## Main statements

* `Canon.BridgeSphere.exists_leaf_or_isZigzag`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A join in space is a saddle on the sphere with sides above. -/
lemma isJoin_coe_iff {g : E → ℝ} {C : Set Sphere2}
    (hC : C = {x : Sphere2 | (x : E) ∈ sphereCritical g})
    (hh : Sphere2.IsSimpleHeight (fun x : Sphere2 => g x) C) {σ : Sphere2} :
    IsJoin g σ ↔ ∃ W, Sphere2.IsBranch (fun x : Sphere2 => g x) σ W := by
  set h := fun x : Sphere2 => g x
  have himg : ∀ {z : Sphere2}, h σ < h z → Subtype.val '' Sphere2.upper h (h σ) z =
      connectedComponentIn {x : E | ‖x‖ = 1 ∧ g σ < g x} z := fun {z} hz =>
    image_component_setOf g (fun r => g σ < r) hz
  constructor
  · rintro ⟨-, a, b, hne, ha, hb⟩
    obtain ⟨ha1, ha2⟩ := connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨_, ha⟩)
    obtain ⟨hb1, hb2⟩ := connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨_, hb⟩)
    lift a to Sphere2 using mem_sphere_zero_iff_norm.2 ha1
    lift b to Sphere2 using mem_sphere_zero_iff_norm.2 hb1
    rw [← himg ha2] at ha hne
    rw [← himg hb2] at hb
    exact ⟨_, ⟨a, ha2, rfl⟩, closure_subtype.2 ha, b, fun h' => hne ⟨b, h', rfl⟩, hb2,
      closure_subtype.2 hb⟩
  · rintro ⟨W, hW⟩
    have hσ := hh.mem_of_isBranch hW
    obtain ⟨a, ha, rfl⟩ := hW.component
    obtain ⟨b, hb, hb2, hbc⟩ := hW.twin
    refine ⟨by rw [hC] at hσ; exact hσ, a, b, ?_, ?_, ?_⟩
    · rw [← himg ha]
      rintro ⟨z, hz, e⟩
      exact hb (Subtype.ext e ▸ hz)
    · rw [← himg ha]
      exact closure_subtype.1 hW.mem_closure
    · rw [← himg hb2]
      exact closure_subtype.1 hbc

/-- A position with more than two critical points on the sphere and at most two punctures has a
leaf without puncture or is a zigzag. -/
theorem exists_leaf_or_isZigzag {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ)
    (hp : (range M.curve ∩ sphere (0 : E) 1).encard ≤ 2)
    (hc : 2 < (sphereCritical (radialHeight φ)).ncard) :
    (∃ down σ m D, IsLeaf (directedHeight down φ) σ m D ∧ ∀ t, M.curve t ∉ closure D) ∨
      IsZigzag M φ := by
  refine or_iff_not_imp_left.2 fun hfree => ?_
  set g := radialHeight φ
  set u : Sphere2 → ℝ := fun x => g x
  set C : Set Sphere2 := {x : Sphere2 | (x : E) ∈ sphereCritical g}
  have hh : Sphere2.IsSimpleHeight u C :=
    isSimpleHeight (contDiff_radialHeight φ) h.morse h.injOn
  set P : Set Sphere2 := {x : Sphere2 | (x : E) ∈ range M.curve}
  have hP : P.encard ≤ 2 := by
    rw [← Subtype.val_injective.injOn.encard_image]
    refine (encard_le_encard ?_).trans hp
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, x.2⟩
  have hreg : ∀ p ∈ P, ∀ x ∈ C, u p ≠ u x := fun p ⟨t, ht⟩ x hx e =>
    h.regular t (ht ▸ mem_sphere_zero_iff_norm.1 p.2) x hx (ht ▸ e.symm)
  obtain ⟨A₁, A₂, T, hPA⟩ := hh.exists_hasTwoEnds (hc.trans_eq (ncard_critical_preimage φ).symm)
    hP hreg fun A ⟨v, σ, hv, hb, m, hm⟩ hd => by
    obtain ⟨down, hl, hsub⟩ := exists_isLeaf_of_isBranch h hv hb hm
    refine hfree ⟨down, σ, m, _, hl, fun t ht => ?_⟩
    obtain ⟨z, hz, e⟩ := (hsub ⟨mem_range_self t, ht⟩).2
    exact hd.notMem_of_mem_left ⟨t, e.symm⟩ (subset_closure hz)
  have hjoin : ∀ {s : Sphere2}, IsJoin g s ↔ ∃ W, Sphere2.IsBranch u s W :=
    isJoin_coe_iff rfl hh
  have hcneg : sphereCritical (fun x => -g x) = sphereCritical g := by
    rw [show (fun x => -g x) = directedHeight true φ by
      funext x; simp [directedHeight, sign, g]]
    exact sphereCritical_directedHeight true φ
  have hsplit : ∀ {s : Sphere2}, IsJoin (fun x => -g x) s ↔ ∃ W, Sphere2.IsBranch (-u) s W :=
    isJoin_coe_iff (g := fun x => -g x) (by rw [hcneg]) hh.neg
  have hsad : ∀ {s : Sphere2},
      IsJoin g s ∨ IsJoin (fun x => -g x) s ↔ Sphere2.IsSaddle u s := fun {s} => by
    rw [hjoin, hsplit]
    constructor
    · rintro (⟨W, hW⟩ | ⟨W, hW⟩)
      exacts [⟨u, W, .inl rfl, hW⟩, ⟨-u, W, .inr rfl, hW⟩]
    · rintro ⟨v, W, rfl | rfl, hW⟩
      exacts [.inl ⟨W, hW⟩, .inr ⟨W, hW⟩]
  have hedge : ∀ {s t : E} {A : Set E}, IsEdge g s t A → ∃ (a b : Sphere2) (B : Set Sphere2),
      (a : E) = s ∧ (b : E) = t ∧ Subtype.val '' B = A ∧ Sphere2.IsBand u C a b B := by
    intro s t A hA
    obtain ⟨y, hy, hAy⟩ := hA.component
    obtain ⟨hy1, hy2⟩ := connectedComponentIn_subset _ _ (hAy ▸ hy)
    lift y to Sphere2 using mem_sphere_zero_iff_norm.2 hy1
    lift s to Sphere2 using mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical
      (hA.lower.elim (fun h' => h'.1) fun h' => hcneg ▸ h'.1))
    lift t to Sphere2 using mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical
      (hA.upper.elim (fun h' => h'.1) fun h' => hcneg ▸ h'.1))
    have e := (image_component_setOf g (fun r => g s < r ∧ r < g t) hy2).trans hAy.symm
    refine ⟨s, t, _, rfl, rfl, e, hsad.1 hA.lower, hsad.1 hA.upper,
      ⟨y, mem_connectedComponentIn hy2, rfl⟩, disjoint_left.2 fun x hxC hx => ?_,
      closure_subtype.2 ?_, closure_subtype.2 ?_⟩
    · exact (eq_empty_iff_forall_notMem.1 hA.critical) x ⟨hxC, e ▸ mem_image_of_mem _ hx⟩
    · rw [e]; exact hA.mem_lower
    · rw [e]; exact hA.mem_upper
  have hclos : ∀ {B : Set Sphere2} {x : E}, x ∈ closure (Subtype.val '' B) →
      ∃ z : Sphere2, (z : E) = x ∧ z ∈ closure B := fun {B x} hx =>
    ⟨⟨x, closure_minimal (image_subset_iff.2 fun z _ => z.2) isClosed_sphere hx⟩, rfl,
      closure_subtype.2 hx⟩
  refine ⟨fun down σ m D hl => ?_, fun σ τ A hA => ?_, fun σ τ A hA => ?_,
    fun σ τ A hA t ht => ?_, fun σ τ A hA => ?_, fun σ τ hσ hτ => ?_⟩
  · by_contra! hno
    exact hfree ⟨down, σ, m, D, hl, hno⟩
  · obtain ⟨a, b, B, rfl, rfl, -, hB⟩ := hedge hA
    exact hjoin.2 (T.exists_branch_lower hB)
  · obtain ⟨a, b, B, rfl, rfl, -, hB⟩ := hedge hA
    exact hsplit.2 (T.neg.exists_branch_lower hB.neg)
  · obtain ⟨a, b, B, rfl, rfl, rfl, hB⟩ := hedge hA
    obtain ⟨z, hz, hzB⟩ := hclos ht
    have hzP : z ∈ P := ⟨t, hz.symm⟩
    exact T.notMem_closure_band hB (hPA hzP) (hreg z hzP a (hh.mem_of_isSaddle hB.lower))
      (hreg z hzP b (hh.mem_of_isSaddle hB.upper)) hzB
  · obtain ⟨a, b, B, rfl, rfl, -, hB⟩ := hedge hA
    obtain ⟨m, hm, hcl, hone, hd⟩ := T.exists_cap_upper hB
    have e : Subtype.val '' Sphere2.upper u (u b) m =
        connectedComponentIn {x : E | ‖x‖ = 1 ∧ g b < g x} m :=
      image_component_setOf g (fun r => g b < r) hm
    refine ⟨m, _, e, ?_, closure_subtype.1 hcl, fun t ht => ?_⟩
    · refine subset_antisymm ?_ ?_
      · rintro _ ⟨hx, z, hz, rfl⟩
        exact congrArg Subtype.val (hone.le ⟨hx, hz⟩ : z ∈ ({m} : Set Sphere2))
      · rintro _ rfl
        exact ⟨(hone.ge rfl).1, mem_image_of_mem _ (hone.ge rfl).2⟩
    · obtain ⟨z, hz, hzB⟩ := hclos ht
      exact hd.notMem_of_mem_left (hPA (show z ∈ P from ⟨t, hz.symm⟩)) hzB
  · lift σ to Sphere2 using mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical
      (hσ.elim (fun h' => h'.1) fun h' => hcneg ▸ h'.1))
    lift τ to Sphere2 using mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical
      (hτ.elim (fun h' => h'.1) fun h' => hcneg ▸ h'.1))
    have hl := T.linked (hsad.1 hσ) (hsad.1 hτ)
    clear hσ hτ
    induction hl with
    | rel a b hab =>
      obtain ⟨B, hB⟩ := hab
      obtain ⟨y, hy, hBy⟩ := hB.component
      have hy2 := connectedComponentIn_subset {x : Sphere2 | u a < u x ∧ u x < u b} y (hBy ▸ hy)
      refine .rel _ _ ⟨Subtype.val '' B, hsad.2 hB.lower, hsad.2 hB.upper,
        ⟨y, mem_image_of_mem _ hy, ?_⟩, ?_, closure_subtype.1 hB.mem_lower,
        closure_subtype.1 hB.mem_upper⟩
      · rw [hBy]
        exact image_component_setOf g (fun r => g a < r ∧ r < g b) hy2
      · refine eq_empty_iff_forall_notMem.2 ?_
        rintro _ ⟨hx, z, hz, rfl⟩
        exact hB.critical.notMem_of_mem_left (show z ∈ C from hx) hz
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

end Canon.BridgeSphere

end
