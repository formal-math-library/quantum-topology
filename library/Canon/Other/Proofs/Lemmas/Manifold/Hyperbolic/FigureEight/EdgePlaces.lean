import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.TileWeights

/-!
# The six tiles round an edge

At a place of a cycle of edges two cusps are the ends of the edge, the back cusp is opposite to
the face to the next place and the front cusp to the face to the previous one.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.mem_place_next`
* `Canon.UpperHalfSpace3.FigureEight.mem_place_of_edge`
-/

noncomputable section

open Matrix Set
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The cusp opposite to the face that is crossed, at a place of a cycle. -/
def oppositeCusp (n : Fin 6) (f : Fin 4) : Fin 4 := if cycleTile n = 0 then f else f + 1

/-- The cusp of a place that the next place does not share. -/
def backCusp (c : Fin 2) (n : Fin 6) : Fin 4 := oppositeCusp n (crossing c n)

/-- The cusp of a place that the previous place does not share. -/
def frontCusp (c : Fin 2) (n : Fin 6) : Fin 4 := oppositeCusp n (crossing c (n - 1))

/-- The cusps `k` of a place and `k'` of the next one are glued. -/
def Corresponds (c : Fin 2) (n : Fin 6) (k k' : Fin 4) : Prop :=
  if cycleTile n = 0 then k ≠ crossing c n ∧ k' = pairingPerm (crossing c n) k
  else k' ≠ crossing c n ∧ k = pairingPerm (crossing c n) k'

instance (c : Fin 2) (n : Fin 6) (k k' : Fin 4) : Decidable (Corresponds c n k k') := by
  unfold Corresponds
  infer_instance

/-- Consecutive places share the edge, and the front cusp of one is the back cusp of the next. -/
theorem corresponds_spec : ∀ c n,
    Corresponds c n (cycleEdge c n).1 (cycleEdge c (n + 1)).1 ∧
      Corresponds c n (cycleEdge c n).2 (cycleEdge c (n + 1)).2 ∧
        Corresponds c n (frontCusp c n) (backCusp c (n + 1)) := by
  decide +kernel

/-- The ends of the edge, the back cusp and the front cusp are the four cusps of a place. -/
theorem cusp_cases : ∀ c n k,
    k = (cycleEdge c n).1 ∨ k = (cycleEdge c n).2 ∨ k = backCusp c n ∨ k = frontCusp c n := by
  decide +kernel

/-- Those four cusps are distinct. -/
theorem cusp_distinct : ∀ c n, (cycleEdge c n).1 ≠ backCusp c n ∧
    (cycleEdge c n).1 ≠ frontCusp c n ∧ (cycleEdge c n).2 ≠ backCusp c n ∧
      (cycleEdge c n).2 ≠ frontCusp c n ∧ backCusp c n ≠ frontCusp c n := by
  decide +kernel

/-- The first edge of each cycle runs from `∞`. -/
theorem cycleEdge_zero : ∀ c, (cycleEdge c 0).1 = 0 ∧ (cycleEdge c 0).2 ≠ 0 := by
  decide +kernel

/-- The place `n` of a cycle starting at the first tile. -/
def place (c : Fin 2) (n : Fin 6) : Tile := (cycleElt groupPairing c n, cycleTile n)

/-- The weights of a point of a place. -/
def placeWeights (c : Fin 2) (n : Fin 6) (x : UpperHalfSpace3) : Fin 4 → ℝ :=
  weightsAt (cycleTile n) ((cycleElt groupPairing c n)⁻¹ • x)

/-- Where the back cusp has weight zero the point lies in the next place, with the glued
weights. -/
theorem mem_place_next {c : Fin 2} {n : Fin 6} {x : UpperHalfSpace3} (hx : x ∈ tile (place c n))
    (h0 : placeWeights c n x (backCusp c n) = 0) :
    x ∈ tile (place c (n + 1)) ∧ placeWeights c (n + 1) x (frontCusp c (n + 1)) = 0 ∧
      ∀ k k', Corresponds c n k k' →
        placeWeights c (n + 1) x k' = placeWeights c n x k := by
  have hflip : ∀ m, cycleTile m = 0 ∧ cycleTile (m + 1) = 1 ∨
      cycleTile m = 1 ∧ cycleTile (m + 1) = 0 := by decide
  obtain ⟨hu, hxu⟩ := weightsAt_of_mem hx
  simp only [place] at hu hxu
  set f := crossing c n
  set u := weightsAt (cycleTile n) ((cycleElt groupPairing c n)⁻¹ • x) with hudef
  change u (backCusp c n) = 0 at h0
  have hrel := cycleRelator_groupPairing c
  rcases hflip n with ⟨hn, hn'⟩ | ⟨hn, hn'⟩
  · have hf : u f = 0 := by simpa [backCusp, oppositeCusp, hn] using h0
    obtain ⟨hw, hmove⟩ := smul_develop_of_support (g := pairingMatrix f) (i := 0) (j := 1)
      (pairingEquiv f) hu fun a ha => (pairing_spec f).2.2 a fun h => ha (h ▸ hf)
    have hx' : cycleElt groupPairing c (n + 1) • develop 1 (u ∘ (pairingEquiv f).symm) = x := by
      rw [cycleElt_step hrel hn (Or.inl ⟨rfl, rfl⟩), ← hmove,
        show toSL (pairingMatrix f) • develop 0 u = groupPairing f • develop 0 u from rfl,
        mul_smul, inv_smul_smul, ← hn]
      exact hxu
    have hu' : placeWeights c (n + 1) x = u ∘ (pairingEquiv f).symm := by
      rw [placeWeights, hn', ← hx', inv_smul_smul, weightsAt_develop 1 hw]
    refine ⟨⟨_, hw, by simpa [place, hn'] using hx'⟩, ?_, fun k k' h => ?_⟩
    · have hfr : frontCusp c (n + 1) = pairingEquiv f f := by
        simp [frontCusp, oppositeCusp, hn', pairingEquiv_apply, (pairing_spec f).2.1, f]
      rw [hu', hfr, Function.comp_apply, Equiv.symm_apply_apply, hf]
    · simp only [Corresponds, if_pos hn] at h
      rw [hu', h.2, ← pairingEquiv_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
  · have hn1 : cycleTile n ≠ 0 := by rw [hn]; decide
    have hf : u (f + 1) = 0 := by simpa [backCusp, oppositeCusp, hn] using h0
    set σ := pairingEquiv f with hσ
    have hw : IsWeight (u ∘ σ) :=
      ⟨fun k => hu.nonneg _, (Equiv.sum_comp σ u).trans hu.sum_eq_one, fun k => hu.ne_one _⟩
    have hwf : (u ∘ σ) f = 0 := by
      rw [Function.comp_apply, hσ, pairingEquiv_apply, (pairing_spec f).2.1, hf]
    obtain ⟨-, hmove⟩ := smul_develop_of_support (g := pairingMatrix f) (i := 0) (j := 1) σ hw
      fun a ha => (pairing_spec f).2.2 a fun h => ha (h ▸ hwf)
    rw [show (u ∘ σ) ∘ σ.symm = u by ext; simp] at hmove
    have hx' : cycleElt groupPairing c (n + 1) • develop 0 (u ∘ σ) = x := by
      rw [hn, ← hmove,
        show toSL (pairingMatrix f) • develop 0 (u ∘ σ) = groupPairing f • develop 0 (u ∘ σ)
          from rfl, cycleElt_step hrel hn' (Or.inr ⟨rfl, rfl⟩), mul_smul, inv_smul_smul] at hxu
      exact hxu
    have hu' : placeWeights c (n + 1) x = u ∘ σ := by
      rw [placeWeights, hn', ← hx', inv_smul_smul, weightsAt_develop 0 hw]
    refine ⟨⟨_, hw, by simpa [place, hn'] using hx'⟩, ?_, fun k k' h => ?_⟩
    · have hfr : frontCusp c (n + 1) = f := by simp [frontCusp, oppositeCusp, hn', f]
      rw [hu', hfr, hwf]
    · simp only [Corresponds, if_neg hn1] at h
      rw [hu', h.2, Function.comp_apply, hσ, pairingEquiv_apply]
      rfl

/-- A point of the edge of a place lies in all places. -/
theorem mem_place_of_edge {c : Fin 2} {n : Fin 6} {x : UpperHalfSpace3}
    (hx : x ∈ tile (place c n)) (hb : placeWeights c n x (backCusp c n) = 0)
    (hf : placeWeights c n x (frontCusp c n) = 0) (m : Fin 6) : x ∈ tile (place c m) := by
  have hiter : ∀ n m : Fin 6, ∃ j : Fin 6, (fun a => a + 1)^[j.val] n = m := by decide +kernel
  obtain ⟨j, rfl⟩ := hiter n m
  suffices h : ∀ (i : ℕ) (k : Fin 6), k = (fun a => a + 1)^[i] n → x ∈ tile (place c k) ∧
      placeWeights c k x (backCusp c k) = 0 ∧ placeWeights c k x (frontCusp c k) = 0 from
    (h j.val _ rfl).1
  intro i
  induction i with
  | zero => rintro k rfl; exact ⟨hx, hb, hf⟩
  | succ i ih =>
    rintro k rfl
    obtain ⟨h1, h2, h3⟩ := ih _ rfl
    obtain ⟨g1, g2, g3⟩ := mem_place_next h1 h2
    rw [Function.iterate_succ_apply']
    exact ⟨g1, by rw [g3 _ _ (corresponds_spec c _).2.2, h3], g2⟩

end Canon.UpperHalfSpace3.FigureEight

end
