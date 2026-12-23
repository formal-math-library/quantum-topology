import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalGluing

/-!
# Gluing read on a coarser set of labels

If a map of labels identifies only labels that pieces without degree and dots glue together, a
glued surface can be computed after renaming along the map. For a filled arc diagram this leaves
only the cobordisms in the holes and one point for each new label.
-/

namespace Canon.BarNatan

open ComponentData

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]

variable (N) in
/-- One piece without degree and dots at each label. -/
def pointPieces : Multiset (ComponentData N) :=
  (Finset.univ : Finset N).val.map fun n => ⟨{n}, 0, 0⟩

/-- Point pieces may be left out beside pieces that reach every label. -/
theorem amalgamate_pointPieces_add {G : Multiset (ComponentData N)}
    (hG : ∀ n, ∃ p ∈ G, n ∈ p.boundary) : amalgamate (pointPieces N + G) = amalgamate G :=
  amalgamate_add_of_forall_subset fun q hq => by
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨p, hp, hn⟩ := hG n
    obtain ⟨Q, hQ, hsub⟩ := exists_subset_of_mem hp ⟨n, hn⟩
    exact ⟨rfl, rfl, Finset.singleton_nonempty n, Q, hQ, Finset.singleton_subset_iff.2 (hsub hn)⟩

variable [Fintype A]

/-- A glued surface is read off its image under a map of labels that is constant on some pieces
without degree and dots and identifies only glued labels. -/
theorem amalgamate_eq_map_comap (ν : A → N) {Z F : Multiset (ComponentData A)}
    (hZ : ∀ z ∈ Z, z.degree = 0 ∧ z.dots = 0 ∧ z.boundary.Nonempty ∧
      ∀ a ∈ z.boundary, ∀ b ∈ z.boundary, ν a = ν b)
    (hcov : ∀ a, ∃ p ∈ Z + F, a ∈ p.boundary) (hν : Function.Surjective ν)
    (hglue : ∀ a b, ν a = ν b → GluedTogether (Z + F) a b) :
    amalgamate (Z + F) =
      (amalgamate (pointPieces N + F.map (ComponentData.map ν))).map (comap ν) := by
  have hmap := amalgamate_map_of_forall (X := Z + F) ν fun Q hQ Q' _ a ha b _ e =>
    (hglue a b e Q hQ).1 ha
  have hback : ∀ Q ∈ amalgamate (Z + F), (Q.map ν).comap ν = Q := fun Q hQ => by
    refine ComponentData.ext (Finset.ext fun b => ?_) rfl rfl
    simp only [mem_comap_boundary, map_boundary, Finset.mem_image]
    exact ⟨fun ⟨a, ha, e⟩ => (hglue a b e Q hQ).1 ha, fun hb => ⟨b, hb, rfl⟩⟩
  have hN : amalgamate (pointPieces N + F.map (ComponentData.map ν)) =
      (amalgamate (Z + F)).map (ComponentData.map ν) := by
    have hG : ∀ n, ∃ p ∈ Z.map (ComponentData.map ν) + F.map (ComponentData.map ν),
        n ∈ p.boundary := fun n => by
      obtain ⟨a, rfl⟩ := hν n
      obtain ⟨p, hp, ha⟩ := hcov a
      rw [← Multiset.map_add]
      exact ⟨_, Multiset.mem_map_of_mem _ hp, Finset.mem_image_of_mem ν ha⟩
    rw [← hmap, Multiset.map_add, ← amalgamate_pointPieces_add hG, add_left_comm]
    refine (amalgamate_add_of_forall_subset fun q hq => ?_).symm
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨hd, hd', ⟨a, ha⟩, hconst⟩ := hZ z hz
    have hpt : (⟨{ν a}, 0, 0⟩ : ComponentData N) ∈
        pointPieces N + F.map (ComponentData.map ν) :=
      Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ _)))
    obtain ⟨Q, hQ, hsub⟩ := exists_subset_of_mem hpt (Finset.singleton_nonempty _)
    refine ⟨hd, hd', ⟨_, Finset.mem_image_of_mem ν ha⟩, Q, hQ, fun n hn => hsub ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_singleton.2 (hconst b hb a ha)
  rw [hN, Multiset.map_map]
  exact ((Multiset.map_congr rfl hback).trans (Multiset.map_id' _)).symm

end Canon.BarNatan

namespace Canon.ArcCode

open BarNatan BarNatan.ComponentData Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T : ∀ i, Smoothing (k i)}

/-- A filled cobordism read on a coarser set of labels. -/
theorem fillComponents_eq_map_comap {N : Type*} [DecidableEq N] [Fintype N]
    (f : ∀ i, Cobordism (S i) (T i)) (ν : D.FillLabel S T → N) (hν : Function.Surjective ν)
    (hjoin : ∀ z ∈ D.joiningPieces S T, ∀ a ∈ z.boundary, ∀ b ∈ z.boundary, ν a = ν b)
    (hglue : ∀ a b, ν a = ν b → GluedTogether (D.gluingPieces f) a b) :
    D.fillComponents S T (fun i => (f i).components) =
      (amalgamate (pointPieces N +
        (D.holePieces S T fun i => (f i).components).map (ComponentData.map ν))).map
        (comap (ν ∘ inl)) := by
  rw [fillComponents, add_comm, amalgamate_eq_map_comap ν (fun z hz => ?_) (fun a => ?_) hν
    (fun a b h => add_comm (D.holePieces S T _) _ ▸ hglue a b h), Multiset.map_map]
  · exact Multiset.map_congr rfl fun p _ => comap_comap _ _ _
  · refine ⟨?_, ?_, ?_, hjoin z hz⟩ <;>
      rcases D.mem_joiningPieces.1 hz with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    all_goals first
      | rfl
      | exact Finset.insert_nonempty _ _
      | exact Finset.Nonempty.image ⟨x, Finset.mem_insert_self _ _⟩ _
  · rw [add_comm]
    rcases a with a | x
    · have h := D.countP_fillComponents f a
      obtain ⟨P, hP, haP⟩ := Multiset.countP_pos.1 (h.symm ▸ Nat.one_pos)
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hP
      exact exists_mem_amalgamate_iff.1 ⟨Q, hQ, (mem_comap_boundary _).1 haP⟩
    · obtain ⟨p, hp, h, -⟩ := D.exists_piece_of_point f (inl x)
      exact ⟨p, hp, h⟩

end Canon.ArcCode
