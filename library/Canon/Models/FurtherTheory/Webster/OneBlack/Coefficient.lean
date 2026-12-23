/-
Coordinates on the bimodules of crossed red strands with one black strand.
-/
import Canon.KLR.BraidingBimodule.Sanity
import Canon.Lemmas.FloerLinks.Webster.BraidingCompose
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.KLR.OneBlackStrand

/-!
# Coordinates on `B_w` for one black strand

Give a diagram with one black strand one unit for each dot and `λ^i` units for each crossing of
the black strand from the left of a red strand `λ` to its right. A diagram that is violated at
some height has at least as many units as the weights of the red strands on the left of the black
strand at its top. So for fewer units `n` than that the coefficient of `n` is a linear function on
Webster's bimodule `B_w`, and diagrams with different numbers of units below that bound are
linearly independent.

## Main results

* `FurtherTheory.Webster.exists_coefficient`: the coefficient functions.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open KLR.BraidingBimoduleSanity (exponent exponent_append exponent_congr exponent_slide
  exists_functional braid_perm)
open KLR.TensorProductAlgebra (lamSum lamSum_pos)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {i : I}

/-- The weights `μ` of the red strands on the left of the black strand, where the strand in the
place `m` is the one of the place `σ m`. -/
def leftWeight (μ : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    (s : StendhalTriple lam ({i} : Multiset I)) : ℕ :=
  ∑ m : Fin l, if (s.kappa m : ℕ) = 0 then μ (σ m) else 0

/-- In a step across the red strand `m` the weight of that strand is lost. -/
theorem leftWeight_step (μ : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {s t : StendhalTriple lam ({i} : Multiset I)} {m : Fin l} (h : s.Step m t) :
    leftWeight μ σ s = leftWeight μ σ t + μ (σ m) := by
  have hs : (s.kappa m : ℕ) = 0 := by
    have := h.kappa_eq
    have := t.kappa_le_one m
    omega
  have ht : (t.kappa m : ℕ) ≠ 0 := by
    have := h.kappa_eq
    omega
  have e : ∀ m' : Fin l, (if (s.kappa m' : ℕ) = 0 then μ (σ m') else 0) =
      (if (t.kappa m' : ℕ) = 0 then μ (σ m') else 0) + if m' = m then μ (σ m) else 0 := by
    intro m'
    by_cases hm : m' = m
    · subst hm
      rw [if_pos hs, if_neg ht, if_pos rfl, zero_add]
    · rw [if_neg hm, add_zero, h.kappa_eq_of_ne hm]
  rw [leftWeight, Finset.sum_congr rfl fun m' _ => e m', Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ m)]
  rfl

/-- A crossing of two neighbouring red strands keeps the weights on the left. -/
theorem leftWeight_redCross (μ : Fin l → ℕ) (σ : Equiv.Perm (Fin l))
    {s : StendhalTriple lam ({i} : Multiset I)} {m : Fin (l - 1)}
    (h : s.kappa (lo m) = s.kappa (hi m)) :
    leftWeight μ (σ * Equiv.swap (lo m) (hi m)) s = leftWeight μ σ s := by
  refine (Equiv.sum_comp (Equiv.swap (lo m) (hi m)) _).symm.trans
    (Finset.sum_congr rfl fun x _ => ?_)
  have e : s.kappa (Equiv.swap (lo m) (hi m) x) = s.kappa x := by
    rcases eq_or_ne x (lo m) with rfl | h1
    · rw [Equiv.swap_apply_left, h]
    · rcases eq_or_ne x (hi m) with rfl | h2
      · rw [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [e, Equiv.Perm.mul_apply, Equiv.swap_apply_self]

/-- Going up along a stack, weights that are at most those at `i` grow on the left at most by the
units. -/
theorem leftWeight_le {μ : Fin l → ℕ} (hμ : ∀ m, μ m ≤ lam m i) (σ : Equiv.Perm (Fin l))
    {D : List (Piece lam ({i} : Multiset I))} {a b : StendhalTriple lam ({i} : Multiset I)}
    (h : IsStack D a b) :
    leftWeight μ σ b ≤ leftWeight μ (σ * redPerm D) a + exponent i σ D := by
  induction D generalizing σ b with
  | nil =>
    obtain rfl : a = b := h
    exact Nat.le_add_right _ _
  | cons p D ih =>
    obtain ⟨hp, rfl, hD⟩ := h
    have ih := ih (σ * p.redPerm) hD
    rw [mul_assoc] at ih
    rcases p with (⟨x, r⟩ | ⟨x, r⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
    · exact ih.trans (Nat.add_le_add_left (Nat.le_add_left _ 1) _)
    · exact absurd x.isLt (by simp)
    · have h1 := leftWeight_step μ σ (show r.Step m r' from hp)
      exact le_trans (le_trans (Nat.le_add_right _ _) h1.ge)
        (ih.trans (Nat.add_le_add_left (Nat.le_add_left _ 0) _))
    · have h1 := leftWeight_step μ σ (show r.Step m r' from hp)
      refine h1.le.trans ((Nat.add_le_add ih (hμ _)).trans ?_)
      rw [add_assoc, add_comm (exponent i _ D)]
      exact le_rfl
    · have h1 := leftWeight_redCross μ σ (show r.kappa (lo m) = r.kappa (hi m) from hp)
      exact h1.ge.trans (ih.trans (Nat.add_le_add_left (Nat.le_add_left _ 0) _))

/-- A stack that is violated at some height has at least as many units as the weights on the left
of the black strand at its top. -/
theorem lamSum_le_exponent {D : List (Piece lam ({i} : Multiset I))}
    {a b : StendhalTriple lam ({i} : Multiset I)} (h : IsStack D a b) (hv : IsViolatedStack a D) :
    lamSum lam i b.pos ≤ exponent i 1 D := by
  have h0 : ∀ (σ : Equiv.Perm (Fin l)) {c : StendhalTriple lam ({i} : Multiset I)},
      c.IsViolated → leftWeight (fun m => lam m i) σ c = 0 := fun σ c ⟨x, hx⟩ =>
    Finset.sum_eq_zero fun m _ => if_neg (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hx m)))
  have hb : lamSum lam i b.pos = leftWeight (fun m => lam m i) 1 b := lamSum_pos lam i b
  rw [hb]
  rcases hv with hv | ⟨p, hp, hv⟩
  · simpa [h0 _ hv] using leftWeight_le (fun _ => le_rfl) 1 h
  · obtain ⟨U, V, rfl⟩ := List.append_of_mem hp
    obtain ⟨c, hU, -, rfl, -⟩ := IsStack.split h
    have h1 := leftWeight_le (fun _ => le_rfl) 1 hU
    rw [h0 _ hv, zero_add] at h1
    exact h1.trans (by rw [exponent_append]; exact Nat.le_add_right _ _)

variable (lam i w) in
/-- The weights at `i` of the red strands that a black strand from the place `q` at the bottom to
the place `p` at the top must cross from their left to their right. -/
def crossedWeight (p q : ℕ) : ℕ :=
  ∑ m : Fin l, if (m : ℕ) < p ∧ q ≤ w m then lam m i else 0

/-- A diagram of `w` has at least the units of the red strands that must be crossed. -/
theorem crossedWeight_le_exponent {D : List (Piece lam ({i} : Multiset I))}
    {a b : StendhalTriple lam ({i} : Multiset I)} (h : IsStack D a b) (hr : IsReducedFor w D) :
    crossedWeight lam w i b.pos a.pos ≤ exponent i 1 D := by
  have h1 := leftWeight_le (μ := fun m => if a.pos ≤ w m then lam m i else 0)
    (fun m => by split_ifs <;> omega) 1 h
  have h2 : leftWeight (fun m => if a.pos ≤ w m then lam m i else 0) (1 * redPerm D) a = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [one_mul, hr.1]
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    split_ifs with h3 h4
    · exact absurd ((a.kappa_eq_zero_iff m).1 h3) (by omega)
    · rfl
    · rfl
  rw [h2, zero_add] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) h1
  rw [Equiv.Perm.one_apply]
  by_cases h3 : (m : ℕ) < b.pos
  · rw [if_pos ((b.kappa_eq_zero_iff m).2 h3)]
    exact if_congr (by simp [h3]) rfl rfl
  · rw [if_neg fun h => h3 h.1, if_neg fun h => h3 ((b.kappa_eq_zero_iff m).1 h)]

/-- A function of the number of units is a functional that kills the local relations. -/
theorem exists_exponent_functional (Q : I → I → MvPolynomial (Fin 2) k) (g : ℕ → k) :
    ∃ χ : WStendhalModule k lam w ({i} : Multiset I) →ₗ[k] k,
      localRelationSpan Q lam w {i} ≤ LinearMap.ker χ ∧
      ∀ a D b, IsStack D a b → IsReducedFor w D →
        χ (toSpan w (Finsupp.single (a, D, b) 1)) = g (exponent i 1 D) := by
  have hdot : ∀ n a r (σ : Equiv.Perm (Fin l)), exponent i σ (List.replicate n
        (Sum.inl (StendhalDiagram.dot a r) : Piece lam ({i} : Multiset I))) = n ∧
      redPerm (List.replicate n
        (Sum.inl (StendhalDiagram.dot a r) : Piece lam ({i} : Multiset I))) = 1 := by
    intro n a r σ
    refine ⟨?_, by simp [redPerm, Piece.redPerm]⟩
    induction n generalizing σ with
    | zero => rfl
    | succ n ih => exact (congrArg (1 + ·) (ih (σ * 1))).trans (add_comm 1 n)
  refine exists_functional (fun D => g (exponent i 1 D))
    (fun _ h => congrArg g (exponent_slide h)) ?_ ?_
  · intro u D m s t a hst
    refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
    all_goals
      simp only [exponent_append, redPerm_append]
      simp [exponent, redPerm, Piece.redPerm, StendhalDiagram.dot, StendhalDiagram.left,
        StendhalDiagram.right]
      try first
        | exact (hdot _ _ _ _).1.symm
        | omega
  · intro u D p q h
    refine congrArg g (exponent_congr (fun σ => ?_) ?_)
    · rcases h with ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, r, r', r'', -, -, rfl, rfl⟩ |
        ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, m', r, -, -, -, rfl, rfl⟩
      all_goals simp [exponent, Piece.redPerm, redCross, StendhalDiagram.left,
        StendhalDiagram.right, add_comm]
    · exact KLR.BraidingBimoduleSanity.crossingMove_redPerm h

/-- **Coefficients on `B_w`.** For places `p` and `q` of the black strand and fewer units `n` than
the weights on the left of `p`, the coefficient of the diagrams from `q` at the bottom to `p` at
the top with `n` units is a linear function on `B_w`. -/
theorem exists_coefficient (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (w : Equiv.Perm (Fin l)) {p q n : ℕ} (hp : p ≤ l) (hq : q ≤ l) (hn : n < lamSum lam i p) :
    ∃ χ : BraidingBimodule Q lam w ({i} : Multiset I) →ₗ[k] k,
      ∀ a D b, IsStack D a b → IsReducedFor w D → χ (stackClass w Q (a, D, b)) =
        if b.pos = p ∧ a.pos = q ∧ exponent i 1 D = n then 1 else 0 := by
  classical
  obtain ⟨χ, hker, hval⟩ := exists_exponent_functional (lam := lam) (w := w) (i := i) Q
    fun m => if m = n then 1 else 0
  have ht : ∀ {m : ℕ}, m ≤ l → ∀ b : StendhalTriple lam ({i} : Multiset I),
      b = StendhalTriple.onePos lam i m ↔ b.pos = m := fun hm b =>
    ⟨fun h => h ▸ StendhalTriple.pos_onePos hm, fun h => b.eq_onePos.trans (congrArg _ h)⟩
  let t : StendhalTriple lam ({i} : Multiset I) := StendhalTriple.onePos lam i p
  let s : StendhalTriple lam ({i} : Multiset I) := StendhalTriple.onePos lam i q
  let f := χ ∘ₗ (WStendhalModule.topValue k lam w ({i} : Multiset I)).gen
      (Sum.inl t : StendhalAlgebra.Gen lam ({i} : Multiset I)) ∘ₗ
    ((WStendhalModule.bottomValue k lam w ({i} : Multiset I)).gen
      (Sum.inl s : StendhalAlgebra.Gen lam ({i} : Multiset I))).unop
  have htop : ∀ a D b, rawGen (Sum.inl t : StendhalAlgebra.Gen lam ({i} : Multiset I))
      (Finsupp.single (a, D, b) (1 : k)) = if b = t then Finsupp.single (a, D, t) 1 else 0 := by
    intro a D b
    rw [rawGen, Finsupp.linearCombination_single, one_smul]
    rfl
  have hbot : ∀ a D b, rawGenBottom (Sum.inl s : StendhalAlgebra.Gen lam ({i} : Multiset I))
      (Finsupp.single (a, D, b) (1 : k)) = if a = s then Finsupp.single (s, D, b) 1 else 0 := by
    intro a D b
    rw [rawGenBottom, Finsupp.linearCombination_single, one_smul]
    refine if_congr Iff.rfl ?_ rfl
    exact congrArg (fun E => Finsupp.single (s, E, b) (1 : k)) (List.append_nil D)
  have hf : ∀ a D b, f (toSpan w (Finsupp.single (a, D, b) 1)) =
      if b = t ∧ a = s then χ (toSpan w (Finsupp.single (a, D, b) 1)) else 0 := by
    intro a D b
    refine (congrArg (χ ∘ₗ (WStendhalModule.topValue k lam w ({i} : Multiset I)).gen
      (Sum.inl t : StendhalAlgebra.Gen lam ({i} : Multiset I)))
      (FloerLinks.Webster.bottomGen_toSpan _ _)).trans ?_
    refine (congrArg χ (FloerLinks.Webster.topGen_toSpan _ _)).trans ?_
    rw [hbot]
    by_cases ha : a = s
    · rw [if_pos ha, htop]
      by_cases hb : b = t
      · rw [if_pos hb, if_pos ⟨hb, ha⟩, hb, ha]
      · rw [if_neg hb, if_neg fun h => hb h.1, map_zero, map_zero]
    · rw [if_neg ha, if_neg fun h => ha h.2, map_zero, map_zero, map_zero]
  refine ⟨FloerLinks.Webster.braidingLift Q f
    (le_trans (FloerLinks.Webster.ker_braidingClass_le Q) (sup_le (fun x hx =>
      hker (localRelationSpan_le_comap_top _ (localRelationSpan_le_comap_bottom _ hx)))
      (Submodule.span_le.2 ?_))), fun a D b h1 h2 => ?_⟩
  · rintro _ ⟨a, b, D, hv, rfl⟩
    refine LinearMap.mem_ker.2 ((hf a D b).trans ?_)
    split_ifs with h
    · by_cases hD : IsStack D a b ∧ IsReducedFor w D
      · rw [hval a D b hD.1 hD.2, if_neg]
        have h1 := lamSum_le_exponent hD.1 hv
        rw [(ht hp b).1 h.1] at h1
        omega
      · rw [toSpan_of_not hD, map_zero]
    · rfl
  · refine (FloerLinks.Webster.braidingLift_class Q f _ _).trans ((hf a D b).trans ?_)
    rw [hval a D b h1 h2, ht hp, ht hq]
    by_cases h : b.pos = p ∧ a.pos = q
    · rw [if_pos h]
      exact if_congr (by simp [h]) rfl rfl
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

end FurtherTheory.Webster

end
