/-
The Euler count of a triangulated surface with discs and of its parts.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure

/-!
# The Euler count of the parts of a surface closed by discs

The vertices, edges and 2-cells of a closure by discs count at most two for each connected piece.
So when a surface that reaches this bound is split, both parts reach it, and a connected part is a
sphere.

## Main results

* `ShortProofs.TuraevViro.euler_le_two_mul`: at most two for each piece.
* `ShortProofs.TuraevViro.IsDisjointUnion.euler_add`: the count of a disjoint union.
* `ShortProofs.TuraevViro.hasGenus_of_euler`: a connected surface that reaches the bound.
-/

noncomputable section

namespace ShortProofs.TuraevViro

open PreAbstractSimplicialComplex Function Relation CombinatorialMapB
open _root_.TuraevViro

variable {n m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v)

/-- Darts at vertices joined by edges lie in one orbit of the rotation and the exchange of
ends. -/
theorem exists_mem_closure_of_path {d d' : K.Dart}
    (h : ReflTransGen (fun a b => {a, b} ∈ K.faces) d.1.1 d'.1.1) :
    ∃ s ∈ Subgroup.closure ({S.toMap.rot, S.toMap.flip} : Set (Equiv.Perm K.Dart)), s d = d' := by
  set G := Subgroup.closure ({S.toMap.rot, S.toMap.flip} : Set (Equiv.Perm K.Dart))
  have hrot : ∀ x y : K.Dart, x.1.1 = y.1.1 → ∃ s ∈ G, s x = y := fun x y e => by
    obtain ⟨j, hj⟩ := (S.vert_eq_iff x y).1 e
    exact ⟨S.rot ^ j, zpow_mem (Subgroup.subset_closure (Set.mem_insert S.toMap.rot _)) j, hj⟩
  suffices hR : ∀ w, ReflTransGen (fun a b => {a, b} ∈ K.faces) d.1.1 w →
      ∀ x : K.Dart, x.1.1 = w → ∃ s ∈ G, s d = x from hR _ h d' rfl
  intro w hw
  induction hw with
  | refl => exact fun x hx => hrot d x hx.symm
  | @tail b c _ hbc ih =>
    intro x hx
    by_cases hne : b = c
    · exact ih x (hx.trans hne.symm)
    let z : K.Dart := ⟨(b, c), hne, hbc⟩
    obtain ⟨s, hs, hsd⟩ := ih z rfl
    obtain ⟨s', hs', hsx⟩ := hrot (S.toMap.flip z) x hx.symm
    exact ⟨s' * (S.toMap.flip * s), mul_mem hs' (mul_mem (Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_singleton S.toMap.flip))) hs),
      by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsd, hsx]⟩

include S in
/-- **At most two for each connected piece.** -/
theorem euler_le_two_mul [Finite ι] (c : Fin n → Fin m)
    (hc : ∀ a b, {a, b} ∈ K.faces → c a = c b)
    (hconn : ∀ a b, c a = c b → ReflTransGen (fun x y => {x, y} ∈ K.faces) a b) :
    (n : ℤ) - Nat.card K.OrdEdge + Nat.card (K.OrdTriangle ⊕ ι) ≤ 2 * m := by
  classical
  have : Finite K.Dart := Subtype.finite
  have := Fintype.ofFinite K.Dart
  let M := S.toMap
  have hV : numOrbits ({M.rot⁻¹} : Set (Equiv.Perm K.Dart)) = n := by
    rw [numOrbits_singleton_eq_card_of_classifier _ M.vert
      (fun d => ((M.vert_eq_iff _ _).2 ⟨1, by simp⟩)) M.vert_surjective
      fun d d' e => Equiv.Perm.sameCycle_inv.2 ((M.vert_eq_iff d d').1 e), Nat.card_fin]
  have hE : numOrbits ({M.flip} : Set (Equiv.Perm K.Dart)) = Nat.card K.OrdEdge :=
    numOrbits_singleton_eq_card_of_classifier _ M.edge (fun d => M.edge_flip_eq d)
      M.edge_surjective fun d d' e => by
        rcases (M.edge_eq_iff d d').1 e with rfl | rfl
        exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by simp⟩]
  have hF : numOrbits ({M.rot⁻¹ * M.flip} : Set (Equiv.Perm K.Dart)) =
      Nat.card (K.OrdTriangle ⊕ ι) :=
    numOrbits_singleton_eq_card_of_classifier _ M.face
      (fun d => ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm)
      M.face_surjective fun d d' e => (M.face_eq_iff d d').1 e
  have hle : Subgroup.closure {M.rot, M.flip} ≤
      Subgroup.closure ({M.rot⁻¹, M.flip} : Set (Equiv.Perm K.Dart)) :=
    (Subgroup.closure_le _).2 (by
      rintro g (rfl | rfl)
      · exact inv_inv M.rot ▸ inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  have hrotc : ∀ d : K.Dart, (M.rot⁻¹ d).1.1 = d.1.1 := fun d =>
    (M.vert_eq_iff (M.rot⁻¹ d) d).2 ⟨1, by simp⟩
  have hC : numOrbits ({M.rot⁻¹, M.flip} : Set (Equiv.Perm K.Dart)) ≤ m := by
    rw [numOrbits_eq_card_of_classifier (K := Set.range fun d : K.Dart => c d.1.1)
      (fun d => ⟨c d.1.1, d, rfl⟩) ?_ (by rintro ⟨_, d, rfl⟩; exact ⟨d, rfl⟩) ?_]
    · exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin m)
    · rintro g (rfl | rfl) d
      · exact Subtype.ext (congrArg c (hrotc d))
      · exact Subtype.ext (hc _ _ d.swap.2.2)
    · intro d d' e
      obtain ⟨s, hs, rfl⟩ := exists_mem_closure_of_path S
        (hconn d'.1.1 d.1.1 (Subtype.mk.inj e).symm)
      exact (MulAction.orbitRel_apply).2 ⟨⟨s, hle hs⟩, rfl⟩
  have h := CombinatorialMapB.euler_le M.rot⁻¹ M.flip M.flip_flip M.flip_ne
  rw [hV, hE, hF] at h
  omega

/-- A connected surface that reaches the bound is a sphere. -/
theorem hasGenus_of_euler [Finite ι] (hne : Nonempty K.Dart)
    (hconn : ∀ a b, ReflTransGen (fun x y => {x, y} ∈ K.faces) a b)
    (hχ : (2 : ℤ) ≤ (n : ℤ) - Nat.card K.OrdEdge + Nat.card (K.OrdTriangle ⊕ ι)) :
    S.toMap.HasGenus 0 := by
  refine ⟨hne, fun d d' => exists_mem_closure_of_path S (hconn _ _), ?_⟩
  have h := euler_le_two_mul S (fun _ => (0 : Fin 1)) (fun _ _ _ => rfl) fun a b _ => hconn a b
  rw [Nat.card_fin]
  omega

variable {n₁ n₂ : ℕ} {ι₁ ι₂ : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} {S}

/-- **The count of a disjoint union is the sum of those of the parts.** -/
theorem IsDisjointUnion.euler_add [Finite ι₁] [Finite ι₂]
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) :
    (n : ℤ) - Nat.card K.OrdEdge + Nat.card (K.OrdTriangle ⊕ ι) =
      ((n₁ : ℤ) - Nat.card K₁.OrdEdge + Nat.card (K₁.OrdTriangle ⊕ ι₁)) +
        ((n₂ : ℤ) - Nat.card K₂.OrdEdge + Nat.card (K₂.OrdTriangle ⊕ ι₂)) := by
  have : Finite K₁.OrdEdge := Subtype.finite
  have : Finite K₂.OrdEdge := Subtype.finite
  have : Finite K₁.OrdTriangle := Subtype.finite
  have : Finite K₂.OrdTriangle := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite ι := Finite.of_surjective _ h.discs.2
  have hv := Nat.card_congr (Equiv.ofBijective _ h.bijective_vert)
  rw [← Nat.card_congr (Equiv.ofBijective _ h.bijective_edge), Nat.card_sum,
    Nat.card_sum, ← Nat.card_congr (Equiv.ofBijective _ h.bijective_triangle),
    ← Nat.card_congr (Equiv.ofBijective _ h.discs), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_sum]
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hv
  omega

end ShortProofs.TuraevViro

end
