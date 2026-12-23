/-
Collapses of realised abstract complexes.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Toggle
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# Toggles of labels

## Main results

* `SpineModels.reflTransGen_collapse_realise`: a rule that pairs the faces of an abstract complex
  outside a subcomplex gives a collapse of the realisations.

This file contains lemmas and auxiliary definitions.
-/

open Geometry Geometry.SimplicialComplex

namespace SpineModels

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : PreAbstractSimplicialComplex ι}

/-- **Collapse along toggles of labels**, in the realisations of abstract complexes. -/
theorem reflTransGen_collapse_realise (hQP : Q.faces ⊆ P.faces) (e : Finset ι → ι)
    (ℓ : Finset ι → ℕ)
    (hins : ∀ s ∈ P.faces, s ∉ Q.faces → insert (e s) s ∈ P.faces ∧ e (insert (e s) s) = e s ∧
      ℓ (insert (e s) s) = ℓ s)
    (hdel : ∀ s ∈ P.faces, s ∉ Q.faces → e s ∈ s → s.erase (e s) ∈ P.faces ∧
      s.erase (e s) ∉ Q.faces ∧ e (s.erase (e s)) = e s ∧ ℓ (s.erase (e s)) = ℓ s)
    (hmono : ∀ s ∈ P.faces, ∀ t ∈ P.faces, s ∉ Q.faces → t ∉ Q.faces → s ⊆ t →
      ℓ s ≤ ℓ t ∧ (ℓ s = ℓ t → e s = e t)) :
    Relation.ReflTransGen IsElementaryCollapse (realise P) (realise Q) := by
  classical
  let r (t : Finset (ι → ℝ)) : Finset ι := t.preimage corner corner_injective.injOn
  have hr (s : Finset ι) : r (s.image corner) = s := by ext; simp [r, corner_injective.eq_iff]
  have hP {t} : t ∈ (realise P).faces → ∃ s ∈ P.faces, s.image corner = t := mem_faces_realise_iff.1
  refine HandleCalculus.reflTransGen_collapse_of_toggle _ _ (finite_faces_realise P) ?_
    (fun t => corner (e (r t))) (fun t => ℓ (r t)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_faces_realise_iff.1 ht
    exact image_corner_mem_faces_iff.2 (hQP hs)
  · intro t ht ht'
    obtain ⟨s, hs, rfl⟩ := hP ht
    rw [image_corner_mem_faces_iff] at ht'
    rw [hr, ← Finset.image_insert, hr, image_corner_mem_faces_iff]
    obtain ⟨h₁, h₂, h₃⟩ := hins s hs ht'
    exact ⟨h₁, congrArg corner h₂, h₃⟩
  · intro t ht ht' het
    obtain ⟨s, hs, rfl⟩ := hP ht
    rw [image_corner_mem_faces_iff] at ht'
    rw [hr, corner_injective.mem_finset_image] at het
    rw [hr, ← Finset.image_erase corner_injective, hr, image_corner_mem_faces_iff,
      image_corner_mem_faces_iff]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hdel s hs ht' het
    exact ⟨h₁, h₂, congrArg corner h₃, h₄⟩
  · intro t ht u hu ht' hu' htu
    obtain ⟨s, hs, rfl⟩ := hP ht
    obtain ⟨v, hv, rfl⟩ := hP hu
    rw [image_corner_mem_faces_iff] at ht' hu'
    rw [hr, hr]
    obtain ⟨h₁, h₂⟩ := hmono s hs v hv ht' hu'
      ((Finset.image_subset_image_iff corner_injective).1 htu)
    exact ⟨h₁, fun h => congrArg corner (h₂ h)⟩

end SpineModels
