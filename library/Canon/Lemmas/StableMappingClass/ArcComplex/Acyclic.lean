/-
The complex of loop systems at one marked point is acyclic.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Flow
import Canon.Lemmas.StableMappingClass.ArcComplex.Loops

/-!
# Acyclicity of loop complexes

A nonempty family of loops at one marked point of a chord surface has an acyclic complex of
systems: surgery towards one end of a fixed loop is a flow on it, and the systems that do not cross
the fixed loop form a cone with apex that loop.

## Main results

* `IsLoopFamily.acyclic`: the complex of a nonempty loop family is acyclic in all degrees.
* `IsSurface.isLoopFamily`: loop families on a chord surface have finite crossings.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {o : P} {Ok : Set (Sym2 P)}

/-- The complex of loop systems at one marked point is acyclic in all degrees as soon as there
is a loop. -/
theorem IsLoopFamily.acyclic [DecidableEq (Set (Sym2 P))] (hO : IsLoopFamily H Q o Ok)
    (hne : Ok.Nonempty) (m : ℕ) : StableMappingClass.Acyclic (loopFaces H Ok) m := by
  obtain ⟨c, hc⟩ := hne
  induction c using Sym2.ind with
  | h a b =>
  have hab : s(a, b) ∈ Ok := hc
  refine Acyclic.of_flow (isLowerSet_loopFaces H Ok) (weight H a b) (IsSurgery H o a b)
    (fun σ hσ A hA h => hO.exists_isSurgery hab hσ hA h) (fun _ _ _ _ _ _ h h' => h.unique h')
    (fun σ hσ v u h => ⟨h.mem hσ, h.weight_lt hO hab hσ, h.insert_mem hO hab hσ⟩)
    (fun σ hσ v u h => h.insert_surgered hO hab hσ)
    (fun _ _ _ _ _ h hsub hv => h.subset hsub hv) (a := chordOrbit H s(a, b)) (fun σ hσ hz => ?_) m
  have old : ∀ A ∈ σ, ∀ d ∈ A, ∀ e ∈ chordOrbit H s(a, b), ¬Crosses e d := by
    rintro A hA d hd _ ⟨g, hg, rfl⟩ hcr
    obtain ⟨e, he, rfl⟩ := hσ.1 A hA
    obtain ⟨k, hk, rfl⟩ := hd
    induction e using Sym2.ind with
    | h p q =>
      have h0 := hz _ hA
      rw [IsLoopFamily.weight_chordOrbit, crossers,
        Set.ncard_eq_zero (hO.finite_linked a b p q hab he)] at h0
      refine Set.eq_empty_iff_forall_notMem.mp h0 (g⁻¹ * k)
        ⟨H.mul_mem (H.inv_mem hg) hk, ?_⟩
      have := (hO.toIsActing.linked_smul_iff (H.inv_mem hg)
        (hO.smul_mem g hg a (hO.left_mem hab)) (hO.smul_mem g hg b (hO.right_mem hab))
        (hO.smul_mem k hk p (hO.left_mem he)) (hO.smul_mem k hk q (hO.right_mem he))).mpr
        (crosses_mk.mp hcr)
      simpa [mul_smul] using this
  refine ⟨fun A hA => ?_, fun A hA B hB c hc d hd => ?_⟩
  · rcases Finset.mem_insert.mp hA with rfl | hA
    exacts [⟨_, hab, rfl⟩, hσ.1 A hA]
  rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
  · obtain ⟨g, hg, rfl⟩ := hc
    obtain ⟨k, hk, rfl⟩ := hd
    rw [← mul_inv_cancel_left g k, translate_mul]
    have hgk := H.mul_mem (H.inv_mem hg) hk
    rw [translate_mk (g⁻¹ * k), hO.toIsActing.crosses_translate_iff hg (hO.left_mem hab)
      (hO.right_mem hab) (hO.smul_mem _ hgk a (hO.left_mem hab))
      (hO.smul_mem _ hgk b (hO.right_mem hab))]
    exact hO.isSimple _ hab _ hgk
  · exact old B hB d hd c hc
  · rw [crosses_comm]
    exact old A hA c hc d hd
  · exact hσ.2 A hA B hB c hc d hd

/-- On a chord surface a family of loops at a marked point needs only the conditions on its
chords: crossings are finite. -/
theorem IsSurface.isLoopFamily (hQ : IsSurface H Q) (ho : o ∈ Q)
    (hend : ∀ p q, s(p, q) ∈ Ok → ∃ g ∈ H, g • o = p) (hne : ∀ p q, s(p, q) ∈ Ok → p ≠ q)
    (hsimple : ∀ c ∈ Ok, IsSimple H c)
    (hmem : ∀ g ∈ H, ∀ k ∈ H, g • o ≠ k • o → IsSimple H s(g • o, k • o) →
      (∃ l ∈ H, Between (g • o) (l • o) (k • o)) → (∃ l ∈ H, Between (k • o) (l • o) (g • o)) →
      s(g • o, k • o) ∈ Ok) : IsLoopFamily H Q o Ok where
  toIsActing := hQ.toIsActing
  base_mem := ho
  exists_eq := hend
  ne := hne
  isSimple := hsimple
  mem_of_isSimple := hmem
  finite_linked p q r s hpq hrs := by
    obtain ⟨E, hE⟩ := hQ.exists_polygonal
    have mem : ∀ u v, s(u, v) ∈ Ok → u ∈ Q := fun u v h => by
      obtain ⟨g, hg, rfl⟩ := hend u v h
      exact hQ.smul_mem g hg o ho
    exact (finite_setOf_linked_smul hQ.toIsActing hE (mem p q hpq) (mem q p (Sym2.eq_swap ▸ hpq))
      (mem r s hrs) (mem s r (Sym2.eq_swap ▸ hrs))).subset
      fun g ⟨hg, hl⟩ => ⟨hg, linked_comm.mp hl⟩

end StableMappingClass.Chord
