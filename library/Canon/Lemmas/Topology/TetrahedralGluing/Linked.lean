/-
Vertices linked through tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MaterialVertex

/-!
# Linked vertices

Vertices are linked when a sequence of tetrahedra joins them, consecutive ones sharing a vertex.
A replacement of a patch whose old corners are all linked keeps linkage in both directions.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- The two vertices are at corners of one tetrahedron. -/
def SharesTetrahedron (K : TetrahedralGluing σ) (u v : K.EndPair) : Prop :=
  ∃ t i j, K.cornerClass (t, i) = u ∧ K.cornerClass (t, j) = v

/-- The two vertices are joined through tetrahedra. -/
def Linked (K : TetrahedralGluing σ) : K.EndPair → K.EndPair → Prop :=
  Relation.EqvGen K.SharesTetrahedron

/-- Corners of one tetrahedron are linked. -/
theorem linked_cornerClass (K : TetrahedralGluing σ) (t : σ) (i j : Fin 4) :
    K.Linked (K.cornerClass (t, i)) (K.cornerClass (t, j)) :=
  .rel _ _ ⟨t, i, j, rfl, rfl⟩

/-- Linked vertices stay linked under relabelling. -/
theorem Linked.relabel {K : TetrahedralGluing σ} {u v : K.EndPair} (h : K.Linked u v)
    (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    (K.relabel e π).Linked (K.relabelEndPair e π u) (K.relabelEndPair e π v) := by
  induction h with
  | rel u v h =>
    obtain ⟨t, i, j, rfl, rfl⟩ := h
    exact .rel _ _ ⟨e t, π t i, π t j, cornerClass_relabel K e π (t, i),
      cornerClass_relabel K e π (t, j)⟩
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Vertices linked after relabelling were linked. -/
theorem linked_relabel_iff (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4))
    (u v : K.EndPair) :
    (K.relabel e π).Linked (K.relabelEndPair e π u) (K.relabelEndPair e π v) ↔ K.Linked u v := by
  refine ⟨fun h => ?_, fun h => h.relabel e π⟩
  suffices key : ∀ x y, (K.relabel e π).Linked x y →
      K.Linked ((K.relabelEndPair e π).symm x) ((K.relabelEndPair e π).symm y) by
    simpa using key _ _ h
  intro x y h
  induction h with
  | rel x y h =>
    obtain ⟨t, i, j, rfl, rfl⟩ := h
    obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨i, rfl⟩ := (π t).surjective i
    obtain ⟨j, rfl⟩ := (π t).surjective j
    rw [cornerClass_relabel K e π (t, i), cornerClass_relabel K e π (t, j),
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact K.linked_cornerClass t i j
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

section Replace

variable {α α' B ι : Type} [DecidableEq α] {P : Patch α B} {Q : Patch α' B}
  {Rep : Patch.Replacement P Q ι} (C : Context τ B)

/-- Every old corner of the patch is carried into a new tetrahedron of it. -/
theorem exists_oldClass_patchCorner (c : α × Fin 4) :
    ∃ d : α' × Fin 4, (Q.assemble C).cornerClass (.inr d.1, d.2) =
      Rep.oldClass C ((P.assemble C).cornerClass (.inr c.1, c.2)) := by
  refine ⟨((Rep.fwd (c.1, c.2, c.2)).1, (Rep.fwd (c.1, c.2, c.2)).2.1), ?_⟩
  exact ((Rep.fwd_tail (c.1, c.2, c.2)).innerPair_eq C).symm

/-- Linked old vertices stay linked when the new corners of the patch are linked. -/
theorem Linked.oldClass (hQ : ∀ d d' : α' × Fin 4,
      (Q.assemble C).Linked ((Q.assemble C).cornerClass (.inr d.1, d.2))
        ((Q.assemble C).cornerClass (.inr d'.1, d'.2)))
    {u v : (P.assemble C).EndPair} (h : (P.assemble C).Linked u v) :
    (Q.assemble C).Linked (Rep.oldClass C u) (Rep.oldClass C v) := by
  induction h with
  | rel u v h =>
    obtain ⟨t | t, i, j, rfl, rfl⟩ := h
    · exact (Q.assemble C).linked_cornerClass (.inl t) i j
    · obtain ⟨d, hd⟩ := exists_oldClass_patchCorner (Rep := Rep) C (t, i)
      obtain ⟨d', hd'⟩ := exists_oldClass_patchCorner (Rep := Rep) C (t, j)
      rw [← hd, ← hd']
      exact hQ d d'
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Vertices linked after a replacement were linked, when the old corners of the patch are. -/
theorem Linked.of_oldClass (hm : Rep.merged = []) (T : Patch.Replacement.Tally Rep)
    (hP : ∀ c c' : α × Fin 4,
      (P.assemble C).Linked ((P.assemble C).cornerClass (.inr c.1, c.2))
        ((P.assemble C).cornerClass (.inr c'.1, c'.2)))
    (c₀ : α × Fin 4) {u v : (P.assemble C).EndPair}
    (h : (Q.assemble C).Linked (Rep.oldClass C u) (Rep.oldClass C v)) :
    (P.assemble C).Linked u v := by
  classical
  let β : (Q.assemble C).EndPair → (P.assemble C).EndPair := fun w =>
    if hw : ∃ u, Rep.oldClass C u = w then hw.choose
    else (P.assemble C).cornerClass (.inr c₀.1, c₀.2)
  have hβ : ∀ u, β (Rep.oldClass C u) = u := fun u => by
    have hex : ∃ u', Rep.oldClass C u' = Rep.oldClass C u := ⟨u, rfl⟩
    simp only [β, dif_pos hex]
    exact Rep.oldClass_injective C hm hex.choose_spec
  suffices key : ∀ x y, (Q.assemble C).Linked x y → (P.assemble C).Linked (β x) (β y) by
    simpa only [hβ] using key _ _ h
  intro x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨t | t, i, j, rfl, rfl⟩ := h
    · rw [show (Q.assemble C).cornerClass (.inl t, i) =
          Rep.oldClass C ((P.assemble C).cornerClass (.inl t, i)) from rfl,
        show (Q.assemble C).cornerClass (.inl t, j) =
          Rep.oldClass C ((P.assemble C).cornerClass (.inl t, j)) from rfl, hβ, hβ]
      exact (P.assemble C).linked_cornerClass (.inl t) i j
    · have hnear : ∀ k, ∃ c : α × Fin 4, β ((Q.assemble C).cornerClass (.inr t, k)) =
          (P.assemble C).cornerClass (.inr c.1, c.2) := by
        intro k
        rcases hl : T.label (t, k) with _ | r
        · refine ⟨c₀, dif_neg ?_⟩
          rintro ⟨u, hu⟩
          obtain ⟨l, hl'⟩ := T.label_none (t, k) hl
          exact Rep.transfer_inr_ne_inl C l u ((hl'.innerPair_eq C).trans hu.symm)
        · refine ⟨r, ?_⟩
          rw [show (Q.assemble C).cornerClass (.inr t, k) =
            Rep.oldClass C ((P.assemble C).cornerClass (.inr r.1, r.2)) from
              ((T.label_near (t, k) r hl).innerPair_eq C).symm, hβ]
      obtain ⟨c, hc⟩ := hnear i
      obtain ⟨c', hc'⟩ := hnear j
      rw [hc, hc']
      exact hP c c'
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

end Replace

end TetrahedralGluing
