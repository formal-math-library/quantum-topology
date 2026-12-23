import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CellFamily
import Canon.Published2.OrderComplex

/-!
# Labels that name nested faces

The triangulation of a union of polytopes by its chains of faces uses sets of labels that name
nested faces.  The faces named by such a set are a simplex of the order complex of the set of all
faces.

## Main result

* `Published3.Links.NestedFaces.isNestedFaces_iff`
-/

open NormalSurfaces.Retriangulate

namespace Published3.Links.NestedFaces

open Published2.OrderComplex (orderComplex)

/-- **Nested faces.**  Labels name faces of the polytopes, one inside the other, exactly if the
faces they name form a simplex of the order complex of the set of all faces, or there are no
labels. -/
theorem isNestedFaces_iff {P V E A : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] {I J : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] [DecidableEq E]
    {T : ∀ p, J p → Finset (I p)} {v : ∀ p, J p → V} {e : P → V →ₗ[ℝ] E} (f : A → Finset E)
    (s : Finset A) :
    IsNestedFaces (T := T) (v := v) (e := e) f s ↔ s = ∅ ∨
      ∃ t ∈ (orderComplex {C : Finset E // ∃ p, IsFaceOf T v e p C}).faces,
        t.image Subtype.val = s.image f := by
  classical
  constructor
  · rintro ⟨hf, hc⟩
    refine s.eq_empty_or_nonempty.imp_right fun hs =>
      ⟨(s.image f).subtype _, ⟨?_, fun a ha b hb _ => ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hs
      exact ⟨⟨f a, hf a ha⟩, by simpa using ⟨a, ha, rfl⟩⟩
    · obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 (Finset.mem_subtype.1 ha)
      obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 (Finset.mem_subtype.1 hb)
      simpa only [← Subtype.coe_le_coe, ← hxa, ← hyb] using hc x hx y hy
    · refine Finset.ext fun C => ?_
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun ⟨a, ha, h⟩ => ⟨h ▸ hf a ha, a, ha, h⟩⟩
  · rintro (rfl | ⟨t, ⟨-, ht⟩, h⟩)
    · exact ⟨by simp, by simp⟩
    · have hm : ∀ a ∈ s, ∃ C ∈ t, C.1 = f a := fun a ha =>
        Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem f ha)
      refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨C, -, hC⟩ := hm a ha
        exact hC ▸ C.2
      · obtain ⟨C, hC, hCa⟩ := hm a ha
        obtain ⟨D, hD, hDb⟩ := hm b hb
        rw [← hCa, ← hDb]
        exact ht.total hC hD

end Published3.Links.NestedFaces
