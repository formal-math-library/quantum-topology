import Canon.StatementNotions.PLBlobComplex

/-!
# Boundaries of blob diagrams

The boundary of a blob diagram is the alternating sum of the diagrams without one of the blobs.

## Main results

* `PLBlob.LocalRelations.isForget_res`: the maps of the functor of labelled diagrams forget blobs.
* `PLBlob.LocalRelations.boundary_gen_diagram`: the boundary of a blob diagram.
-/

open CategoryTheory Function Opposite

universe w

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

theorem isForget_res {P Q : Finset (Blob X)} {a : Blob X} (ha : a ∉ P)
    (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) (hPQ : P ⊆ Q) :
    IsForget a (C := C) (U := U) (res (U.labels C) hPQ) := by
  have h : res (U.labels C) hPQ = U.forget C ha hQ :=
    congr(ModuleCat.Hom.hom $(FinsetFunctor.functor_map
      (V := fun Q => ModuleCat.of K (U.Labels C Q))
      (δ := fun _ _ _ ha h => ModuleCat.ofHom (U.forget C ha h)) _ ha hQ (homOfLE hPQ).op))
  exact h ▸ U.isForget_forget C ha hQ

/-- The blobs of a tuple, and the blobs without one of them. -/
theorem mem_entries_forget {β : Type*} {m : ℕ} (B : Fin (m + 1) ↪ β) (i : Fin (m + 1)) :
    B i ∉ entries (SignedTuples.forget B i) ∧
      ∀ b, b ∈ entries B ↔ b = B i ∨ b ∈ entries (SignedTuples.forget B i) := by
  refine ⟨fun h => ?_, fun b => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
    exact i.succAbove_ne j (B.injective hj)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
    exacts [.inl rfl, .inr (Finset.mem_map_of_mem _ (Finset.mem_univ j))]
  · rintro (rfl | h)
    exacts [Finset.mem_map_of_mem _ (Finset.mem_univ i), entries_subset _ B h]

/-- The boundary of a blob diagram. -/
theorem boundary_gen_diagram {m : ℕ} {B : Fin (m + 1) ↪ Blob X} {x v}
    (hx : U.IsDiagram C (entries B) x v) :
    boundary (U.labels C) m (gen (U.labels C) B subset_rfl (U.diagram C (entries B) x v)) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) • gen (U.labels C) (SignedTuples.forget B i) subset_rfl
        (U.forgetDiagram C (entries (SignedTuples.forget B i)) (entries B) (B i) x v) := by
  refine (boundary_gen (U.labels C) B subset_rfl _).trans
    (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  have hi := mem_entries_forget B i
  exact (gen_res (U.labels C) (SignedTuples.forget B i) subset_rfl (entries_subset _ B)
    _).symm.trans (congrArg _ ((isForget_res hi.1 hi.2 (entries_subset _ B)).2.2 x v hx))

end PLBlob.LocalRelations
