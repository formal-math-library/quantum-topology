/-
The vertices of a gluing after a 1–4 move.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Cells
import Canon.Lemmas.Topology.TetrahedralGluing.ConeLinks
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedRoots
import Canon.Lemmas.Topology.TetrahedralGluing.MoveCuts

/-!
# The vertices after a 1–4 move

The homeomorphism of the glued spaces along a 1–4 move sends the vertices onto the old vertices
and one more point, the centre of the old tetrahedron.  With all old vertices marked exactly one
vertex is unmarked after the move, and none before it.

## Main results

* `TetrahedralGluing.exists_cone_relabel`
* `TetrahedralGluing.natCard_unmarkedVertex_cone`
-/

open Equiv Set

noncomputable section

namespace TetrahedralGluing

variable {σ τ : Type}

/-- A point with no coordinate zero is no vertex. -/
theorem mk_ne_vertex (K : TetrahedralGluing σ) {t : σ} {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ c, x c ≠ 0) (d : σ × Fin 4) : Quot.mk K.Glued ⟨t, x⟩ ≠ K.vertex d.1 d.2 := by
  intro h
  have hlift : ∀ p q, K.Glued p q → (∀ c, p.2 c ≠ 0) = (∀ c, q.2 c ≠ 0) :=
    fun p q ⟨i, hi, _, hc⟩ => propext (iff_of_false (fun h => h i hi)
      fun h => h (K.vertexMap (p.1, i) i) ((hc i).trans hi))
  have h' := (congrArg (Quot.lift (fun p => ∀ c, p.2 c ≠ 0) hlift) h).mp hx
  obtain ⟨c, hc⟩ := exists_ne d.2
  exact h' c (Pi.single_eq_of_ne (M := fun _ => ℝ) hc 1)

open Patch in
/-- A relabelling puts any tetrahedron in the place of a 1–4 move, and after the move the
vertices go onto the old ones and one more point. -/
theorem exists_cone_relabel [Finite σ] (K : TetrahedralGluing σ) (t : σ) :
    ∃ (τ : Type) (_ : Finite τ) (C : Context τ (Fin 4)) (e : σ ≃ τ ⊕ Fin 1)
      (π : σ → Perm (Fin 4)), K.relabel e π = tetrahedron.assemble C ∧
      ∃ (φ : (coneTetrahedra.assemble C).space ≃ₜ K.space) (p : K.space),
        p ∉ range (fun x : σ × Fin 4 => K.vertex x.1 x.2) ∧
        φ '' range (fun x : (τ ⊕ Fin 4) × Fin 4 => (coneTetrahedra.assemble C).vertex x.1 x.2) =
          insert p (range fun x : σ × Fin 4 => K.vertex x.1 x.2) := by
  obtain ⟨τ, e, π, C, hC, -, -, -⟩ := K.exists_relabel_eq_tetrahedron t 1
  have : Finite (τ ⊕ Fin 1) := Finite.of_equiv _ e
  have hτ : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
  obtain ⟨ψ, -, hψ⟩ := exists_homeomorph_of_relabel (K := K) (L := tetrahedron.assemble C) (e := e)
    (π := π) fun f => by rw [← hC]; simp [relabel]
  obtain ⟨φ, hφ⟩ := exists_homeomorph_toOne C
  -- the centre
  let m : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩
  set V := range fun x : (τ ⊕ Fin 1) × Fin 4 => (tetrahedron.assemble C).vertex x.1 x.2
  set z : (tetrahedron.assemble C).space := Quot.mk _ ⟨.inr 0, m⟩
  have hz : z ∉ V := by
    rintro ⟨d, hd⟩
    exact mk_ne_vertex _ (x := m) (fun _ => (show (1 : ℝ) / 4 ≠ 0 by norm_num)) d hd.symm
  have himage : φ '' range (fun x : (τ ⊕ Fin 4) × Fin 4 =>
      (coneTetrahedra.assemble C).vertex x.1 x.2) = insert z V := by
    have hinl : ∀ s c, φ ((coneTetrahedra.assemble C).vertex (.inl s) c) =
        (tetrahedron.assemble C).vertex (.inl s) c := fun s c => hφ _
    have hinr : ∀ a c : Fin 4, φ ((coneTetrahedra.assemble C).vertex (.inr a) c) =
        if c = a then z else (tetrahedron.assemble C).vertex (.inr 0) c := fun a c => by
      refine (hφ _).trans ?_
      split_ifs with h
      · subst h
        refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
        ext d
        simp only [centreConePoint_apply, m]
        show (if d = c then (Pi.single c 1 : Fin 4 → ℝ) c / 4 else
          (Pi.single c 1 : Fin 4 → ℝ) d + (Pi.single c 1 : Fin 4 → ℝ) c / 4) = 1 / 4
        split_ifs with hd <;> simp [*]
      · refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
        ext d
        simp only [centreConePoint_apply]
        show (if d = a then (Pi.single c 1 : Fin 4 → ℝ) a / 4 else
          (Pi.single c 1 : Fin 4 → ℝ) d + (Pi.single c 1 : Fin 4 → ℝ) a / 4) =
            (Pi.single c 1 : Fin 4 → ℝ) d
        split_ifs with hd <;> simp [*, Ne.symm h]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨s | a, c⟩, rfl⟩, rfl⟩
      · exact .inr ⟨(.inl s, c), (hinl s c).symm⟩
      · dsimp only
        rw [hinr a c]
        split_ifs
        · exact mem_insert _ _
        · exact .inr ⟨(.inr 0, c), rfl⟩
    · rintro _ (rfl | ⟨⟨s | s, c⟩, rfl⟩)
      · exact ⟨_, ⟨(.inr 0, 0), rfl⟩, (hinr 0 0).trans (if_pos rfl)⟩
      · exact ⟨_, ⟨(.inl s, c), rfl⟩, hinl s c⟩
      · obtain ⟨a, ha⟩ := exists_ne c
        refine ⟨_, ⟨(.inr a, c), rfl⟩, (hinr a c).trans ?_⟩
        rw [if_neg ha.symm, Subsingleton.elim s 0]
  refine ⟨τ, hτ, C, e, π, hC, φ.trans ψ.symm, ψ.symm z, ?_, ?_⟩
  · rw [← ψ.injective.mem_set_image, ψ.apply_symm_apply, hψ]
    exact hz
  · rw [show ⇑(φ.trans ψ.symm) = ψ.symm ∘ φ from rfl, image_comp, himage, image_insert_eq, ← hψ,
      ← image_comp, ψ.symm_comp_self, image_id]

/-- A 1–4 move keeps the gluing without reversed edges. -/
theorem HasNoReversedEdge.cone {K : TetrahedralGluing σ} (hK : K.HasNoReversedEdge)
    {C : Context τ (Fin 4)} {e : σ ≃ τ ⊕ Fin 1} {π : σ → Perm (Fin 4)}
    (h : K.relabel e π = Patch.tetrahedron.assemble C) :
    (Patch.coneTetrahedra.assemble C).HasNoReversedEdge :=
  (Patch.coneReplacement.hasNoReversedEdge_iff C).2
    (h ▸ (K.isIso_relabel e π).hasNoReversedEdge hK)

/-- With all corners marked no vertex is unmarked. -/
theorem natCard_unmarkedVertex_true (K : TetrahedralGluing σ) :
    Nat.card (K.UnmarkedVertex fun _ => True) = 0 := by
  have : IsEmpty (K.UnmarkedVertex fun _ => True) := ⟨fun ⟨v, hv, h⟩ => by
    obtain ⟨⟨t, z⟩, rfl⟩ := Quot.exists_rep v
    obtain ⟨i, rfl⟩ : ∃ i, z = s(i, i) := by
      induction z using Sym2.ind with
      | _ a b =>
        obtain rfl : a = b := Sym2.mk_isDiag_iff.1 hv
        exact ⟨a, rfl⟩
    exact h (t, i) trivial rfl⟩
  exact Nat.card_of_isEmpty

open Patch in
/-- With the old vertices marked, the centre is the one unmarked vertex after a 1–4 move. -/
theorem natCard_unmarkedVertex_cone (C : Context τ (Fin 4)) :
    Nat.card ((coneTetrahedra.assemble C).UnmarkedVertex
      (coneTetrahedra.withMarks C (fun _ => True) ((· ≠ 4) ∘ fourVertex)).mark) = 1 := by
  set L := coneTetrahedra.assemble C
  set m := (coneTetrahedra.withMarks C (fun _ => True) ((· ≠ 4) ∘ fourVertex)).mark
  have hμ : ∀ a c : Fin 4, fourVertex (a, c) ≠ 4 ↔ c ≠ a := by decide +kernel
  have hm : L.RespectsGluing m := by
    refine respectsGluing_exchange (P := tetrahedron) (Q := coneTetrahedra)
      (μ := fun _ => True) C _ ?_ ?_ ?_
    · intro x y hy
      have key : ∀ x : Fin 4 × Fin 4 × Fin 4, ∀ y ∈ coneTetrahedra.innerNext x,
          (fourVertex (y.1, y.2.1) ≠ 4 ↔ fourVertex (x.1, x.2.1) ≠ 4) := by decide +kernel
      exact key x y hy
    · intro b c hc
      have key : ∀ b c : Fin 4, c ≠ 3 →
          fourVertex ((coneTetrahedra.portFace b).1, coneTetrahedra.map (.inr b) c) ≠ 4 := by
        decide +kernel
      exact iff_of_true (key b c hc) trivial
    · rintro (t | s) a c - <;>
        rcases ((tetrahedron.assemble C).partner (_, a)).1 with u | u <;> exact Iff.rfl
  have hF : ∀ x y, L.CellGlued x y →
      (∀ i ∈ x.2, m (x.1, i)) = ∀ i ∈ y.2, m (y.1, i) := by
    rintro ⟨t, w⟩ _ ⟨a, ha, rfl⟩
    refine propext ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Sym2.mem_map.1 hi
      exact (hm t a j fun e => ha (e ▸ hj)).2 (h j hj)
    · exact (hm t a i fun e => ha (e ▸ hi)).1 (h _ (Sym2.mem_map.2 ⟨i, hi, rfl⟩))
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨L.cell (.inr 0, s(0, 0)), by simp, ?_⟩, ?_⟩
  · rintro ⟨t, i⟩ hti h
    have := (congrArg (Quot.lift (fun x => ∀ i ∈ x.2, m (x.1, i)) hF) h).mp
      fun j hj => by rwa [(by simpa using hj : j = i)]
    exact (hμ 0 0).1 (this 0 (by simp)) rfl
  · rintro ⟨v, hv, h⟩
    refine Subtype.ext ?_
    obtain ⟨⟨t, w⟩, rfl⟩ := Quot.exists_rep v
    obtain ⟨i, rfl⟩ : ∃ i, w = s(i, i) := by
      induction w using Sym2.ind with
      | _ a b =>
        obtain rfl : a = b := Sym2.mk_isDiag_iff.1 hv
        exact ⟨a, rfl⟩
    rcases t with t | a
    · exact absurd rfl (h (.inl t, i) trivial)
    obtain rfl : i = a := by
      by_contra hia
      exact h (.inr a, i) ((hμ a i).2 hia) rfl
    rcases eq_or_ne i 0 with rfl | hi
    · rfl
    have key : ∀ a : Fin 4, a ≠ 0 → coneTetrahedra.partner (.inl (a, 0)) = .inl (0, a) ∧
        coneTetrahedra.map (.inl (a, 0)) = swap a 0 := by decide +kernel
    obtain ⟨h1, h2⟩ := coneTetrahedra.assemble_inner C (key i hi).1
    refine Quot.sound ⟨0, by simp [hi.symm], ?_⟩
    show ((L.partner (.inr i, 0)).1, Sym2.map (L.vertexMap (.inr i, 0)) s(i, i)) = _
    rw [h1, h2, (key i hi).2]
    simp

end TetrahedralGluing
