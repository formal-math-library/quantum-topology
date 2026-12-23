/-
Tensoring with two neighbouring crossings of three red strands without black strands.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.KLR.WStendhalExamples
import Mathlib.Tactic.FinCases

/-!
# The braid of three red strands without black strands

Without black strands each of the bimodules of a crossing of three red strands, and of the
product of the two crossings, is the line of its one diagram. Putting the diagram of one crossing
over that of the other is therefore bijective, so tensoring with one crossing and then with the
other is tensoring with the bimodule of the product.

## Main results

* `ShortProofs.Webster.bijective_composeBraidingTensor_three`: the product of the two lines.
* `ShortProofs.Webster.nonempty_tensorWith_crossing_comp_iso_three`: the composite functor.
-/

universe u v

open CategoryTheory MulOpposite

noncomputable section

namespace ShortProofs.Webster

open KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram KLR.WStendhalExamples FoamCat.Webster
open FloerLinks.Webster
open KLRAlgebra (lo hi)

section Lines

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)}

/-- A stack without black strands is a list of red crossings of the bare arrangement. -/
theorem exists_map_redCross : ∀ {E : List (Piece lam (0 : Multiset I))}
    {s t : StendhalTriple lam (0 : Multiset I)}, IsStack E s t →
    ∃ ms : List (Fin (l - 1)), E = ms.map fun m => redCross m (bare lam)
  | [], _, _, _ => ⟨[], rfl⟩
  | p :: E, _, _, h => by
    obtain ⟨ms, rfl⟩ := exists_map_redCross h.2.2
    have hp := h.1
    rcases p with (⟨a, _⟩ | ⟨a, _⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
    · exact (KLRAlgebra.not_fin_zero a).elim
    · exact (KLRAlgebra.not_fin_zero_pred a).elim
    · exact (StendhalTriple.not_step_zero hp).elim
    · exact (StendhalTriple.not_step_zero hp).elim
    · have := StendhalTriple.subsingleton_zero (lam := lam)
      exact ⟨m :: ms, congrArg (· :: _)
        (congrArg Sum.inr (Prod.ext rfl (Subsingleton.elim r (bare lam))))⟩

/-- Without black strands there is at most one diagram of a permutation with one reduced word. -/
theorem subsingleton_index_of_word (word : List (Fin (l - 1)))
    (h : ∀ ms : List (Fin (l - 1)), ms.length = inversions w →
      (ms.map fun m => Equiv.swap (lo m) (hi m)).prod = w⁻¹ → ms = word) :
    Subsingleton (WStendhalModule.Index lam w (0 : Multiset I)) := by
  have hlist : ∀ {s t : StendhalTriple lam (0 : Multiset I)} (D : List (Piece lam 0)),
      IsStack D s t → IsReducedFor w D → D = word.map fun m => redCross m (bare lam) := by
    intro s t D hD hr
    obtain ⟨ms, rfl⟩ := exists_map_redCross hD
    rw [h ms]
    · simpa [Function.comp_def, Piece.redCount, redCross] using hr.2
    · simpa [redPerm, Function.comp_def, Piece.redPerm, redCross] using hr.1
  have h₁ := StendhalTriple.subsingleton_zero (lam := lam)
  have h₂ := StendhalTriple.subsingleton_zero (lam := lam ∘ ⇑w⁻¹)
  refine ⟨fun x y => ?_⟩
  obtain ⟨s, t, d⟩ := x
  obtain ⟨s', t', d'⟩ := y
  obtain rfl := Subsingleton.elim s s'
  obtain rfl := Subsingleton.elim t t'
  induction d using Quot.ind with
  | mk E =>
    induction d' using Quot.ind with
    | mk E' =>
      have : E = E' := Subtype.ext ((hlist _ E.2.1 E.2.2).trans (hlist _ E'.2.1 E'.2.2).symm)
      rw [this]

/-- Without black strands there are no local relations while there are fewer than three red
crossings. -/
theorem localRelationSpan_zero_eq_bot (hw : inversions w < 3) :
    localRelationSpan Q lam w (0 : Multiset I) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · have : Subsingleton (StendhalTriple lam (0 : Multiset I)) := StendhalTriple.subsingleton_zero
    have hword : (rawWord : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑(redPerm u))
          (0 : Multiset I)) →ₐ[k] Module.End k (Raw lam (0 : Multiset I) →₀ k)) =
        (Algebra.ofId k _).comp ((StendhalAlgebra.toBase Q _).comp (StendhalAlgebra.mk Q _)) := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      rcases g with s | ⟨a, _⟩ | ⟨⟨a, _⟩, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · show rawWord (FreeAlgebra.ι k _) = algebraMap k _
          (StendhalAlgebra.toBase Q _ (StendhalAlgebra.idem Q _ s))
        rw [StendhalAlgebra.idem_eq_one_zero, map_one, map_one]
        refine raw_ext fun y => ?_
        simp only [rawWord, FreeAlgebra.lift_ι_apply, rawGen,
          Finsupp.linearCombination_single, one_smul, Module.End.one_apply]
        rw [if_pos (Subsingleton.elim _ _)]
        exact congrArg (fun z => Finsupp.single z (1 : k))
          (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
      · exact (KLRAlgebra.not_fin_zero a).elim
      · exact (KLRAlgebra.not_fin_zero_pred a).elim
      · exact (StendhalTriple.not_step_zero h).elim
      · exact (StendhalTriple.not_step_zero h).elim
    have e : (rawWord p : Module.End k (Raw lam (0 : Multiset I) →₀ k)) = rawWord q := by
      rw [hword]
      exact congrArg (fun a => algebraMap k _ (StendhalAlgebra.toBase Q _ a))
        (RingQuot.mkAlgHom_rel k h)
    rw [show (rawWord p - rawWord q : Module.End k (Raw lam (0 : Multiset I) →₀ k)) = 0 from
      sub_eq_zero.2 e, LinearMap.zero_apply, map_zero, map_zero]
  · rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨m, m', r, _, _, _, hp, hq⟩
    iterate 3 exact (StendhalTriple.not_step_zero h).elim
    rw [map_sub, toSpan_of_not, toSpan_of_not, sub_zero] <;>
    · rintro ⟨-, -, hc⟩
      subst hp hq
      simp [Piece.redCount, redCross] at hc
      omega

/-- Without black strands the diagrams with fewer than three red crossings do not vanish in
`B_w`. -/
theorem braidingClass_of_ne_zero (hw : inversions w < 3)
    (x : WStendhalModule.Index lam w (0 : Multiset I)) :
    braidingClass Q lam w 0 (WStendhalModule.of x) ≠ 0 := fun h => by
  have hv : violatedSubmodule k lam w (0 : Multiset I) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨s, t, D, hD, rfl⟩
    rcases hD with hD | ⟨p, _, hp⟩
    · exact absurd hD (StendhalTriple.not_isViolated_zero s)
    · exact absurd hp (StendhalTriple.not_isViolated_zero _)
  have hmem := ker_braidingClass_le Q (LinearMap.mem_ker.2 h)
  rw [localRelationSpan_zero_eq_bot Q hw, hv, sup_bot_eq, Submodule.mem_bot] at hmem
  exact Finsupp.single_ne_zero.2 one_ne_zero hmem

/-- With one diagram, the bimodule is the multiples of its class. -/
theorem exists_smul_eq {x : WStendhalModule.Index lam w (0 : Multiset I)}
    [Subsingleton (WStendhalModule.Index lam w (0 : Multiset I))]
    (z : BraidingBimodule Q lam w (0 : Multiset I)) :
    ∃ r : k, r • braidingClass Q lam w 0 (WStendhalModule.of x) = z := by
  obtain ⟨v, rfl⟩ := braidingClass_surjective Q z
  refine ⟨(show WStendhalModule.Index lam w (0 : Multiset I) →₀ k from v) x,
    (map_smul _ _ _).symm.trans (congrArg _ ?_)⟩
  refine Finsupp.ext fun y => ?_
  rw [Subsingleton.elim y x]
  exact ((congrArg (fun t : WStendhalModule.Index lam w (0 : Multiset I) →₀ k => t x)
    (Finsupp.smul_single_one x _))).trans Finsupp.single_eq_same

/-- If two bimodules are lines and the product of their vectors spans the third without
vanishing, the product is bijective. -/
theorem bijective_composeBraidingTensor_of_lines {ν : Multiset I} {σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    (cx : BraidingBimodule Q lam σ ν) (cy : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν)
    (hx : ∀ a, ∃ r : k, r • cx = a) (hy : ∀ b, ∃ r : k, r • cy = b)
    (hxy : ∀ c, ∃ r : k, r • composeBraiding hlen Q cx cy = c)
    (hne : composeBraiding hlen Q cx cy ≠ 0) :
    Function.Bijective (composeBraidingTensor Q hlen : BalancedTensorProduct _
      (BraidingBimodule Q lam σ ν) (BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) →+ _) := by
  let pair : BraidingBimodule Q lam σ ν →+ BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν →+
      BalancedTensorProduct (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
        (BraidingBimodule Q lam σ ν) (BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) :=
    RightGradedModuleCat.GradedBimodule.tmulHom
  have hspan : ∀ z, ∃ r : k, pair cx (r • cy) = z := by
    intro z
    induction z using tmulHom_induction with
    | zero => exact ⟨0, by rw [zero_smul, map_zero]⟩
    | tmul a b =>
      obtain ⟨r, rfl⟩ := hx a
      obtain ⟨r', rfl⟩ := hy b
      refine ⟨r * r', ?_⟩
      rw [← op_algebraMap_smul_braiding Q r cx]
      refine Eq.trans ?_ (RightGradedModuleCat.GradedBimodule.tmulHom_smul cx
        (algebraMap k _ r) (r' • cy)).symm
      rw [algebraMap_smul_braiding, mul_smul]
    | add a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨r', rfl⟩ := hb
      exact ⟨r + r', (congrArg (fun v => pair cx v) (add_smul r r' cy)).trans
        (AddMonoidHom.map_add (pair cx) (r • cy) (r' • cy))⟩
  have hT : ∀ r : k, composeBraidingTensor Q hlen (pair cx (r • cy)) =
      r • composeBraiding hlen Q cx cy := fun r => map_smul (composeBraiding hlen Q cx) r cy
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun c => ?_⟩
  · obtain ⟨r, rfl⟩ := hspan t
    rw [hT, smul_eq_zero_iff_left hne] at ht
    rw [ht, zero_smul, map_zero]
  · obtain ⟨r, rfl⟩ := hxy c
    exact ⟨pair cx (r • cy), hT r⟩

end Lines

section Three

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 3 → I → ℕ) {i j : Fin (3 - 1)}

/-- The inversions of two crossings of three strands add up. -/
theorem inversions_three (h : i ≠ j) :
    inversions (crossingPerm j * crossingPerm i) =
      inversions (crossingPerm i) + inversions (crossingPerm j) := by
  revert h
  revert i j
  decide

/-- The crossing of three red strands as a diagram without black strands. -/
def bareCrossing (m : Fin (3 - 1)) (lam : Fin 3 → I → ℕ) :
    WStendhalModule.Index lam (crossingPerm m) (0 : Multiset I) :=
  ⟨(bare lam).relabel _, bare lam, WStendhalDiagram.mk [redCross m (bare lam)]
    ⟨rfl, rfl, rfl⟩ (by
      constructor
      · exact (mul_one _).trans (Equiv.swap_inv _ _).symm
      · show 1 = inversions _
        revert m
        decide)⟩

/-- Without black strands the product `B_σ ⊗ B_τ → B_(τσ)` of the two crossings of three red
strands is bijective. -/
theorem bijective_composeBraidingTensor_three (h : i ≠ j) :
    Function.Bijective (composeBraidingTensor Q (lam := lam) (ν := (0 : Multiset I))
      (inversions_three h) : BalancedTensorProduct _ _ _ →+ _) := by
  have hi1 : ∀ m : Fin (3 - 1), inversions (crossingPerm m) = 1 := by decide
  have hi2 : ∀ i j : Fin (3 - 1), i ≠ j →
      inversions (crossingPerm j * crossingPerm i) = 2 := by decide
  have h1 : ∀ m : Fin (3 - 1), ∀ (μ : Fin 3 → I → ℕ),
      Subsingleton (WStendhalModule.Index μ (crossingPerm m) (0 : Multiset I)) := fun m μ => by
    refine subsingleton_index_of_word [m] fun ms hl hp => ?_
    have key : ∀ m a : Fin 2, Equiv.swap (lo (n := 3) a) (hi a) =
        (Equiv.swap (lo m) (hi m))⁻¹ → a = m := by decide
    rw [hi1, List.length_eq_one_iff] at hl
    obtain ⟨a, rfl⟩ := hl
    rw [key m a (by simpa using hp)]
  have h2 : Subsingleton
      (WStendhalModule.Index lam (crossingPerm j * crossingPerm i) (0 : Multiset I)) := by
    refine subsingleton_index_of_word [i, j] fun ms hl hp => ?_
    have key : ∀ i j a b : Fin 2, i ≠ j → Equiv.swap (lo (n := 3) a) (hi a) *
        Equiv.swap (lo b) (hi b) = (Equiv.swap (lo j) (hi j) * Equiv.swap (lo i) (hi i))⁻¹ →
        a = i ∧ b = j := by decide
    rw [hi2 i j h, List.length_eq_two] at hl
    obtain ⟨a, b, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := key i j a b h (by simpa using hp)
    rfl
  have := h1 i lam
  have := h1 j (lam ∘ ⇑(crossingPerm i)⁻¹)
  let x := bareCrossing i lam
  let y := bareCrossing j (lam ∘ ⇑(crossingPerm i)⁻¹)
  obtain ⟨z, hz⟩ : ∃ z, composeBraiding (inversions_three h) Q
        (braidingClass Q lam _ 0 (WStendhalModule.of x))
        (braidingClass Q _ _ 0 (WStendhalModule.of y)) =
      braidingClass Q lam (crossingPerm j * crossingPerm i) 0 (WStendhalModule.of z) :=
    ⟨_, (composeBraiding_class _ Q _ _).trans (congrArg _ ((composeSpan_of _ x y).trans
      (dif_pos (StendhalTriple.subsingleton_zero.elim _ _))))⟩
  have hinv : inversions (crossingPerm j * crossingPerm i) < 3 := by
    rw [hi2 i j h]
    decide
  exact bijective_composeBraidingTensor_of_lines Q (inversions_three h) _ _
    (fun a => exists_smul_eq (x := x) Q a) (fun b => exists_smul_eq (x := y) Q b)
    (fun c => hz ▸ exists_smul_eq (x := z) Q c) (hz ▸ braidingClass_of_ne_zero Q hinv z)

end Three

section Functors

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] (lam : Fin 3 → I → ℕ) {i j : Fin (3 - 1)}

/-- For three red strands and no black ones, tensoring with one crossing and then with the other
is tensoring with the bimodule of the product of the two transpositions. -/
theorem nonempty_tensorWith_crossing_comp_iso_three (h : i ≠ j) :
    ∃ (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
          (crossingBimodule C D Q lam i 0).carrier))
      (_ : Module.Finite k (RestrictScalars k
          (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Multiset I))
          (crossingBimodule C D Q (lam ∘ ⇑(crossingPerm i)⁻¹) j 0).carrier))
      (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
          (braidingGradedBimodule C D Q lam (crossingPerm j * crossingPerm i) 0).carrier)),
      Nonempty (tensorWith (crossingBimodule C D Q lam i 0) ⋙
          tensorWith (crossingBimodule C D Q (lam ∘ ⇑(crossingPerm i)⁻¹) j 0) ≅
        tensorWith
          (braidingGradedBimodule C D Q lam (crossingPerm j * crossingPerm i) 0)) := by
  have h₁ := finite_carrier_crossingBimodule Q C D lam i (0 : Multiset I)
  have h₂ := finite_carrier_crossingBimodule Q C D (lam ∘ ⇑(crossingPerm i)⁻¹) j (0 : Multiset I)
  let G := braidingGradedBimodule C D Q lam (crossingPerm i) (0 : Multiset I)
  let H := braidingGradedBimodule C D Q (lam ∘ ⇑(crossingPerm i)⁻¹) (crossingPerm j)
    (0 : Multiset I)
  let e : prodBimodule G H ≅
      braidingGradedBimodule C D Q lam (crossingPerm j * crossingPerm i) (0 : Multiset I) :=
    bimoduleIsoOfBijective (braidingProductHom C D Q (inversions_three h))
      (bijective_composeBraidingTensor_three Q lam h)
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
      (prodBimodule G H).carrier) := finite_tensorOver (hG := h₁) (hH := h₂) G H
  have h₃ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
      (braidingGradedBimodule C D Q lam (crossingPerm j * crossingPerm i) 0).carrier) :=
    Module.Finite.of_surjective
      ({ toFun := fun x => e.hom.1 x
         map_add' := map_add e.hom.1
         map_smul' := fun r x => e.hom.2.1 (algebraMap k _ r) x } :
        RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
            (prodBimodule G H).carrier →ₗ[k]
          RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
            (braidingGradedBimodule C D Q lam (crossingPerm j * crossingPerm i) 0).carrier)
      fun y => ⟨e.inv.1 y, DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) y⟩
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
      G.carrier) := h₁
  have : Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Multiset I)) H.carrier) := h₂
  exact ⟨h₁, h₂, h₃, ⟨tensorWithCompIso G H ≪≫ tensorWithIso e⟩⟩

end Functors

end ShortProofs.Webster

end
