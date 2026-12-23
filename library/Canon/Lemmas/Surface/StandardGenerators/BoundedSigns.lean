import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Canon.Lemmas.Surface.ClosedTypes.Split
import Canon.Lemmas.Surface.StandardGenerators.Basic

/-!
# Standard systems of bounded surfaces of positive genus

On a compact oriented surface of genus at least one with one boundary circle the boundary loop is
the inverse of the product of the commutators, is not trivial, and can be neither inverted nor
paired with the generators exchanged.  Such systems exist.

## Main results

* `Surface.exists_isStandardGeneratorSystem_bounded`: systems of every genus and positive number
  of circles.
* `Surface.isStandardGeneratorSystem_bounded_sign`: the way the boundary loop enters.
-/

open scoped Manifold ContDiff commutatorElement
open Goldman

noncomputable section

namespace Surface

/-- **A compact oriented surface of any genus with any positive number of boundary circles has a
standard system.** -/
theorem exists_isStandardGeneratorSystem_bounded (g r : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
      (a b : Fin g → FundamentalGroup.Concat S x)
      (c : Fin (r + 1) → FundamentalGroup.Concat S x),
      IsOfType S g (r + 1) 0 ∧ IsStandardGeneratorSystem o x a b c := by
  obtain ⟨E, -, -, -, h⟩ := exists_isOfType g (r + 1)
  obtain ⟨N, W, ⟨e⟩⟩ := h.exists_bordism
  have hW : IsOfType W.carrier g (r + 1) 0 := h.of_homeomorph e.symm
  have := hW.connectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty W.carrier)
  obtain ⟨a, b, c, h⟩ :=
    (⟨W.orientation, hW⟩ : CompactOriented W.carrier g (r + 1)).exists_isStandardGeneratorSystem x
  exact ⟨W.carrier, inferInstance, inferInstance, inferInstance, W.orientation, x, a, b, c, hW, h⟩

/-- The product of the commutators of a group with one relation of positive genus and one further
generator is neither an involution nor its own mirror image: some homomorphism sends it to a
three-cycle. -/
theorem IsPresentedBySurfaceRelation.exists_hom_threeCycle {π : Type*} [Group π] {g : ℕ}
    (hg : 0 < g) {a b : Fin g → π} {c : Fin 1 → π} (h : IsPresentedBySurfaceRelation a b c) :
    ∃ f : π →* Equiv.Perm (Fin 3), f (c 0) * f (c 0) ≠ 1 ∧
      commutatorPrefix (f ∘ b) (f ∘ a) g * f (c 0) ≠ 1 := by
  let i₀ : Fin g := ⟨0, hg⟩
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let q : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let A : Fin g → Equiv.Perm (Fin 3) := fun i => if i = i₀ then p else 1
  let B : Fin g → Equiv.Perm (Fin 3) := fun i => if i = i₀ then q else 1
  have hpre : ∀ u v : Equiv.Perm (Fin 3),
      (List.ofFn fun i : Fin g =>
        ⁅if i = i₀ then u else 1, if i = i₀ then v else 1⁆).prod = ⁅u, v⁆ := fun u v => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    rw [List.ofFn_succ, List.prod_cons]
    have h0 : (List.ofFn fun i : Fin k => ⁅if i.succ = i₀ then u else 1,
        if i.succ = i₀ then v else 1⁆).prod = 1 := List.prod_eq_one fun z hz => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      simp [i₀, Fin.succ_ne_zero]
    rw [h0, mul_one]
    simp [i₀]
  obtain ⟨f, hf⟩ := h.exists_hom (A := A) (B := B) (C := fun _ => (⁅p, q⁆)⁻¹)
    (by simp [A, B, hpre, List.ofFn_succ, -commutatorElement_inv])
  have hc : f (c 0) = (⁅p, q⁆)⁻¹ := by simpa using hf (Sum.inr 0)
  refine ⟨f, by rw [hc]; decide, ?_⟩
  rw [hc, commutatorPrefix_self,
    show (f ∘ b) = B from funext fun i => hf (Sum.inl (Sum.inr i)),
    show (f ∘ a) = A from funext fun i => hf (Sum.inl (Sum.inl i)), hpre]
  decide

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The way the boundary loop enters**: in a system of positive genus with one boundary loop
this loop is the inverse of the product of the commutators and is non-trivial, it cannot be
inverted, and the two generators of the handles cannot be exchanged. -/
theorem isStandardGeneratorSystem_bounded_sign (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g : ℕ}
    (hg : 0 < g) {a b : Fin g → FundamentalGroup.Concat S x}
    {c : Fin 1 → FundamentalGroup.Concat S x} (h : IsStandardGeneratorSystem o x a b c) :
    c 0 = (commutatorPrefix a b g)⁻¹ ∧ c 0 ≠ 1 ∧
      ¬ IsStandardGeneratorSystem o x a b (fun j => (c j)⁻¹) ∧
      ¬ IsStandardGeneratorSystem o x b a c := by
  obtain ⟨f, hf, hf'⟩ := h.isPresentedBySurfaceRelation.exists_hom_threeCycle hg
  have hrel := h.isPresentedBySurfaceRelation.relation
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hrel
  have hc : c 0 = (commutatorPrefix a b g)⁻¹ := eq_inv_of_mul_eq_one_right hrel
  refine ⟨hc, fun h1 => hf (by rw [h1, map_one, mul_one]), fun h' => ?_, fun h' => ?_⟩
  · have hrel' := h'.isPresentedBySurfaceRelation.relation
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      mul_inv_eq_one] at hrel'
    refine hf ?_
    rw [← map_mul]
    nth_rw 1 [← hrel']
    rw [hrel, map_one]
  · have hrel' := h'.isPresentedBySurfaceRelation.relation
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hrel'
    refine hf' ?_
    have := congrArg f hrel'
    rwa [map_mul, map_one, commutatorPrefix_self, map_list_prod, List.map_ofFn,
      show (⇑f ∘ fun i => ⁅b i, a i⁆) = fun i => ⁅(f ∘ b) i, (f ∘ a) i⁆ from
        funext fun i => map_commutatorElement f _ _, ← commutatorPrefix_self] at this

end Surface

end
