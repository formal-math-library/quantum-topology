/-
Vertices of the second barycentric subdivision as chains of cells.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialGluing
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialNames

/-!
# Vertices of the second subdivision

A vertex of the second barycentric subdivision of a gluing is a chain of cells.  It is known by
the dimensions of the cells and by the flags through them, which are joined by the exchanges at
the other dimensions.

## Main definitions and results

* `TetrahedralGluing.SameChain`: two flags have the cells of the given dimensions in common.
* `TetrahedralGluing.cornerClass_secondSubdivision_iff`: when two corners are one vertex.
* `TetrahedralGluing.sameChain_iff_of_three`: chains ending in a tetrahedron.
-/

open Equiv Finset

namespace TetrahedralGluing

variable {σ : Type} (g : TetrahedralGluing σ)

/-- Flags joined by exchanges at dimensions outside `J`. -/
def SameChain (J : Finset (Fin 4)) : σ × Perm (Fin 4) → σ × Perm (Fin 4) → Prop :=
  Relation.EqvGen fun x y => ∃ a ∉ J, g.flagStep a x = y

variable {g}

/-- One exchange outside `J` keeps the chain. -/
theorem SameChain.step {J : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ J) (x : σ × Perm (Fin 4)) :
    g.SameChain J x (g.flagStep a x) :=
  .rel _ _ ⟨a, ha, rfl⟩

/-- A flag has its own chain. -/
theorem SameChain.refl {J : Finset (Fin 4)} (x : σ × Perm (Fin 4)) : g.SameChain J x x :=
  Relation.EqvGen.refl x

/-- Having one chain is symmetric. -/
theorem SameChain.symm {J : Finset (Fin 4)} {x y : σ × Perm (Fin 4)} (h : g.SameChain J x y) :
    g.SameChain J y x :=
  Relation.EqvGen.symm x y h

/-- Having one chain is transitive. -/
theorem SameChain.trans {J : Finset (Fin 4)} {x y z : σ × Perm (Fin 4)} (h : g.SameChain J x y)
    (h' : g.SameChain J y z) : g.SameChain J x z :=
  Relation.EqvGen.trans x y z h h'

/-- A common chain gives the common shorter chains. -/
theorem SameChain.mono {J J' : Finset (Fin 4)} (hJ : J' ⊆ J) {x y : σ × Perm (Fin 4)}
    (h : g.SameChain J x y) : g.SameChain J' x y :=
  Relation.EqvGen.mono (fun _ _ ⟨a, ha, e⟩ => ⟨a, fun h' => ha (hJ h'), e⟩) _ _ h

/-- What is unchanged by the exchanges outside `J` depends only on the chain. -/
theorem SameChain.invariant {J : Finset (Fin 4)} {x y : σ × Perm (Fin 4)} (h : g.SameChain J x y)
    {Z : Type*} (f : σ × Perm (Fin 4) → Z) (hf : ∀ a ∉ J, ∀ z, f (g.flagStep a z) = f z) :
    f x = f y := by
  induction h with
  | rel u v h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact (hf a ha u).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Short words in exchanges of consecutive labels, reaching every permutation. -/
def flagWords : List (List (Fin 4)) :=
  swapWords.flatMap fun w => [[], [2], [2, 1], [2, 1, 0]].map (w ++ ·)

/-- Words avoiding `J` keep the chain. -/
theorem SameChain.of_word {J : Finset (Fin 4)} (t : σ) (π : Perm (Fin 4)) (w : List (Fin 4))
    (hw : ∀ a ∈ w, a ∉ J ∧ a ≠ 3) : g.SameChain J (t, π) (t, π * swapProduct w) := by
  induction w generalizing π with
  | nil => simpa [swapProduct] using SameChain.refl (g := g) (J := J) (t, π)
  | cons a w ih =>
    obtain ⟨ha, ha3⟩ := hw a (List.mem_cons_self ..)
    have h1 : g.SameChain J (t, π) (t, π * swap a (a + 1)) := by
      simpa [flagStep, ha3] using SameChain.step (g := g) ha (t, π)
    have := h1.trans (ih (π * swap a (a + 1)) fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simpa [swapProduct, mul_assoc] using this

/-- A chain with a tetrahedron is known by the tetrahedron and the cells of its dimensions. -/
theorem sameChain_iff_of_three {J : Finset (Fin 4)} (h3 : 3 ∈ J) {x y : σ × Perm (Fin 4)} :
    g.SameChain J x y ↔ x.1 = y.1 ∧ ∀ k ∈ J, cellLabels x.2 k = cellLabels y.2 k := by
  constructor
  · intro h
    have key : ∀ a, a ∉ J → ∀ z : σ × Perm (Fin 4), (g.flagStep a z).1 = z.1 ∧
        ∀ k ∈ J, cellLabels (g.flagStep a z).2 k = cellLabels z.2 k := fun a ha z => by
      have ha3 : a ≠ 3 := fun e => ha (e ▸ h3)
      simp only [flagStep, ha3, if_false, true_and]
      exact fun k hk => cellLabels_swap z.2 a k ha3 fun e => ha (e ▸ hk)
    have := h.invariant (fun z => (z.1, fun k : J => cellLabels z.2 k)) fun a ha z =>
      Prod.ext (key a ha z).1 (funext fun k => (key a ha z).2 k.1 k.2)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact ⟨h1, fun k hk => congrFun h2 ⟨k, hk⟩⟩
  · rintro ⟨ht, hc⟩
    obtain ⟨t, π⟩ := x
    obtain ⟨t', π'⟩ := y
    subst ht
    have key : ∀ (J : Finset (Fin 4)) (d : Perm (Fin 4)),
        (3 ∈ J ∧ ∀ k ∈ J, cellLabels d k = cellLabels 1 k) →
        (flagWords.any fun w => w.all (fun a => decide (a ∉ J) && a != 3) &&
          decide (swapProduct w = d)) = true := by
      decide +kernel
    have hd := key J (π⁻¹ * π') ⟨h3, fun k hk => cellLabels_inv_mul (hc k hk)⟩
    obtain ⟨w, -, hw, he⟩ : ∃ w ∈ flagWords,
        (∀ a ∈ w, a ∉ J ∧ a ≠ 3) ∧ swapProduct w = π⁻¹ * π' := by
      simpa [List.any_eq_true, and_assoc] using hd
    simpa [he] using SameChain.of_word (g := g) t π w hw

variable (g)

/-- The step of the second subdivision across the face opposite the centre of a flag. -/
theorem flagStep_subdivision_three (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) :
    (subdivision g).flagStep 3 (x, ρ) = (g.flagStep (ρ 3) x, ρ) :=
  (subdivision g).flagStep_three (fun _ => rfl) (x, ρ)

/-- Corners at one vertex of the second subdivision have one label and one chain. -/
theorem sameChain_of_cornerClass {x y : σ × Perm (Fin 4)} {ρ ρ' : Perm (Fin 4)} {j j' : Fin 4}
    (h : (secondSubdivision g).cornerClass ((x, ρ), j) =
      (secondSubdivision g).cornerClass ((y, ρ'), j')) :
    j = j' ∧ cellLabels ρ j = cellLabels ρ' j ∧ g.SameChain (cellLabels ρ j) x y := by
  obtain ⟨rfl, hc⟩ := (subdivision g).cellLabels_eq (fun _ => rfl) h
  refine ⟨rfl, hc, ?_⟩
  let F : ((σ × Perm (Fin 4)) × Perm (Fin 4)) × Fin 4 × Fin 4 → Set (σ × Perm (Fin 4)) :=
    fun u => {z | g.SameChain (cellLabels u.1.2 u.2.1) u.1.1 z}
  have hF : F ((x, ρ), j, j) = F ((y, ρ'), j, j) := by
    refine (subdivision g).flag_invariant F (fun z a i k hai _ => ?_) h
    obtain ⟨z, τ⟩ := z
    by_cases ha : a = 3
    · subst ha
      have hn : τ 3 ∉ cellLabels τ i := (by decide +kernel :
        ∀ (τ : Perm (Fin 4)) (i : Fin 4), 3 ≠ i → τ 3 ∉ cellLabels τ i) τ i hai
      ext w
      simp only [F, flagStep_subdivision_three, Set.mem_ofPred_eq]
      exact ⟨fun h => (SameChain.step hn z).trans h, fun h => (SameChain.step hn z).symm.trans h⟩
    · simp only [F, flagStep, ha, if_false]
      rw [cellLabels_swap τ a i ha hai]
  have hx : x ∈ F ((y, ρ'), j, j) := hF ▸ SameChain.refl x
  exact (show g.SameChain (cellLabels ρ' j) y x from hx).symm.mono hc.subset

/-- An order of the dimensions may be changed after the chain. -/
theorem cornerClass_eq_of_cellLabels (x : σ × Perm (Fin 4)) {ρ ρ' : Perm (Fin 4)} {j : Fin 4}
    (hj : j ≠ 3) (h : cellLabels ρ j = cellLabels ρ' j) :
    (secondSubdivision g).cornerClass ((x, ρ), j) =
      (secondSubdivision g).cornerClass ((x, ρ'), j) := by
  have key : ∀ (j : Fin 4) (d : Perm (Fin 4)),
      (j ≠ 3 ∧ cellLabels d j = cellLabels 1 j) →
      (swapWords.any fun w => w.all (fun a => a != j && a != 3) &&
        decide (swapProduct w = d)) = true := by
    decide +kernel
  obtain ⟨w, -, hw, he⟩ : ∃ w ∈ swapWords, (∀ a ∈ w, a ≠ j ∧ a ≠ 3) ∧
      swapProduct w = ρ⁻¹ * ρ' := by
    simpa [List.any_eq_true, and_assoc] using key j (ρ⁻¹ * ρ') ⟨hj, cellLabels_inv_mul h⟩
  suffices main : ∀ (w : List (Fin 4)) (τ : Perm (Fin 4)), (∀ a ∈ w, a ≠ j ∧ a ≠ 3) →
      (secondSubdivision g).cornerClass ((x, τ * swapProduct w), j) =
        (secondSubdivision g).cornerClass ((x, τ), j) by
    simpa [he] using (main w ρ hw).symm
  intro w
  induction w with
  | nil => simp [swapProduct]
  | cons a w ih =>
    intro τ hw
    obtain ⟨haj, ha3⟩ := hw a (List.mem_cons_self ..)
    have h1 : (secondSubdivision g).cornerClass ((x, τ * swap a (a + 1)), j) =
        (secondSubdivision g).cornerClass ((x, τ), j) := by
      have := (secondSubdivision g).endPair_map (t := (x, τ)) (a := a) haj haj
      simpa [cornerClass, subdivision, flagStep, ha3] using this
    rw [← h1, ← ih (τ * swap a (a + 1)) fun b hb => hw b (List.mem_cons_of_mem _ hb)]
    simp [swapProduct, mul_assoc]

/-- When two corners are one vertex of the second subdivision. -/
theorem cornerClass_secondSubdivision_iff {x y : σ × Perm (Fin 4)} {ρ ρ' : Perm (Fin 4)}
    {j j' : Fin 4} (hj : j ≠ 3) :
    (secondSubdivision g).cornerClass ((x, ρ), j) =
        (secondSubdivision g).cornerClass ((y, ρ'), j') ↔
      j = j' ∧ cellLabels ρ j = cellLabels ρ' j ∧ g.SameChain (cellLabels ρ j) x y := by
  refine ⟨g.sameChain_of_cornerClass, ?_⟩
  rintro ⟨rfl, hc, h⟩
  rw [← g.cornerClass_eq_of_cellLabels y hj hc]
  clear hc
  induction h with
  | rel u v h =>
    obtain ⟨a, ha, rfl⟩ := h
    have htau : cellLabels (ρ * swap (ρ⁻¹ a) 3) j = cellLabels ρ j := (by decide +kernel :
      ∀ (ρ : Perm (Fin 4)) (a j : Fin 4), j ≠ 3 → a ∉ cellLabels ρ j →
        cellLabels (ρ * swap (ρ⁻¹ a) 3) j = cellLabels ρ j) ρ a j hj ha
    rw [← g.cornerClass_eq_of_cellLabels u hj htau,
      ← g.cornerClass_eq_of_cellLabels (g.flagStep a u) hj htau]
    have := (secondSubdivision g).endPair_map (t := (u, ρ * swap (ρ⁻¹ a) 3)) (a := 3)
      hj.symm hj.symm
    have e : ((secondSubdivision g).partner ((u, ρ * swap (ρ⁻¹ a) 3), 3)).1 =
        (g.flagStep a u, ρ * swap (ρ⁻¹ a) 3) :=
      (g.flagStep_subdivision_three u _).trans (by simp)
    rw [e] at this
    exact this.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end TetrahedralGluing
