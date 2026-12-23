/-
The complex of arcs between two marked points in the pure case is acyclic.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.Family

/-!
# Arcs between two marked points

Let `o₀` and `o₁` be lifts of two marked points with different orbits, and let a family consist of
all simple chords from a lift of the first to a lift of the second, as is the case when no
boundary side joins the two points.  Surgery towards the first end of a fixed chord replaces the
nearest crossing by the single chord from its second end, so the complex of systems is acyclic.

## Main results

* `acyclic_bipartiteFaces`: the complex is acyclic in all degrees.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {Ok : Set (Sym2 P)} {o₀ o₁ : P}

/-- A nonempty family of simple chords from the orbit of `o₀` to another orbit, containing all of
them, has an acyclic complex of systems. -/
theorem acyclic_bipartiteFaces [DecidableEq (Set (Sym2 P))] (hA : IsActing H Q) (h₀ : o₀ ∈ Q)
    (h₁ : o₁ ∈ Q) (horb : ∀ g ∈ H, g • o₀ ≠ o₁)
    (hend : ∀ c ∈ Ok, ∃ g ∈ H, ∃ k ∈ H, c = s(g • o₀, k • o₁))
    (hsimple : ∀ c ∈ Ok, IsSimple H c)
    (hmem : ∀ g ∈ H, ∀ k ∈ H, IsSimple H s(g • o₀, k • o₁) → s(g • o₀, k • o₁) ∈ Ok)
    (hfin : ∀ p q r s, s(p, q) ∈ Ok → s(r, s) ∈ Ok →
      {g : π | g ∈ H ∧ Linked p q (g • r) (g • s)}.Finite)
    (hne : Ok.Nonempty) (m : ℕ) : StableMappingClass.Acyclic (loopFaces H Ok) m := by
  have horb' : ∀ g ∈ H, ∀ k ∈ H, g • o₀ ≠ k • o₁ := fun g hg k hk h =>
    horb (k⁻¹ * g) (H.mul_mem (H.inv_mem hk) hg) (by rw [mul_smul, h, inv_smul_smul])
  have hF : IsChordFamily H Q Ok :=
    { toIsActing := hA
      mem_left := fun p q h => by
        obtain ⟨g, hg, k, hk, e⟩ := hend _ h
        rcases Sym2.eq_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hA.smul_mem g hg o₀ h₀, hA.smul_mem k hk o₁ h₁]
      ne := fun p q h e => by
        obtain ⟨g, hg, k, hk, e'⟩ := hend _ h
        rcases Sym2.eq_iff.mp e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [horb' g hg k hk e, horb' g hg k hk e.symm]
      isSimple := hsimple
      finite_linked := hfin }
  obtain ⟨c, hc⟩ := hne
  obtain ⟨ga, hga, kb, hkb, rfl⟩ := hend c hc
  refine hF.acyclic hc (fun x _ => ∃ k ∈ H, k • o₁ = x) (fun σ hσ x y hn => ?_)
    (fun σ hσ x y hn ⟨k, hk, hkx⟩ => ?_) m
  · obtain ⟨A, hAσ, hA'⟩ := hn.1
    obtain ⟨c, hcOk, rfl⟩ := hσ.1 A hAσ
    obtain ⟨g, hg, hgc⟩ := hA'
    obtain ⟨i, hi, j, hj, rfl⟩ := hend c hcOk
    simp only [translate_mk, smul_smul] at hgc
    rcases Sym2.eq_iff.mp hgc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_false (fun ⟨k, hk, e⟩ => horb' _ (H.mul_mem hg hi) k hk e.symm)
        (not_not.mpr ⟨_, H.mul_mem hg hj, rfl⟩)
    · exact iff_of_true ⟨_, H.mul_mem hg hj, rfl⟩
        fun ⟨k, hk, e⟩ => horb' _ (H.mul_mem hg hi) k hk e.symm
  · subst hkx
    rw [Sym2.eq_swap]
    refine hmem ga hga k hk fun g hg hcr => ?_
    rw [Sym2.eq_swap, translate_mk, crosses_mk] at hcr
    exact hn.not_linked_translate hA (hF.isSystem_chordUnion hσ) (hA.smul_mem ga hga o₀ h₀)
      (hA.smul_mem kb hkb o₁ h₁) (hF.not_linked_smul hc) hg hcr

end StableMappingClass.Chord
