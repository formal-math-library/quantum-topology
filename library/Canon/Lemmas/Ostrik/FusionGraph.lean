/-
The graph of the generator in a module category with the fusion rules of SU(2) at level K.
-/
import Canon.Lemmas.Ostrik.EdgeData
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.TensorCat.ModuleCategory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The fusion graph of a module category at level `K`

Let `W : Fin (K + 1) → C` be a Hom-orthogonal family of objects with scalar endomorphisms of
which every object is a finite direct sum, with `W 0` the unit object and with the rule of
`SU(2)` at level `K` for an object `X`: `X ⊗ W d` contains the `W c` with `c = d ± 1`, once each.
Let `C` act on `M`, let `L : I → M` be such a family there, and let `G i j` be the dimension of
`X ⊙ₗ L i ⟶ L j`.

* `TensorCat.Ostrik.finrank_action_tensor`: the multiplicities in `(X ⊗ W d) ⊙ₗ L a`.
* `TensorCat.Ostrik.reflTransGen_of_generates`: the graph is connected when every object is a
  retract of an object `Z ⊙ₗ L a`.
* `TensorCat.Ostrik.exists_pos_eigenvector`: then the graph has a positive vector with eigenvalue
  `2 cos (π / (K + 2))`, the sum over `c` of the multiplicities in `W c ⊙ₗ L a` weighted by
  `sin ((c + 1) π / (K + 2))`.
* `TensorCat.Ostrik.unit_comp_counit`: the loop of the adjunction given by a pairing.
-/

universe w v u v₂ u₂ t

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

/-- The recursion of `sin ((c + 1) θ)`, truncated where the sine vanishes. -/
theorem sum_adjacent_sin (K : ℕ) (c : Fin (K + 1)) :
    ∑ d : Fin (K + 1), (if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then
        Real.sin (((d : ℕ) + 1) * (Real.pi / (K + 2))) else 0) =
      2 * Real.cos (Real.pi / (K + 2)) * Real.sin (((c : ℕ) + 1) * (Real.pi / (K + 2))) := by
  have hend : Real.sin (((K + 1 : ℕ) + 1 : ℝ) * (Real.pi / (K + 2))) = 0 := by
    rw [show ((K + 1 : ℕ) + 1 : ℝ) * (Real.pi / (K + 2)) = Real.pi by push_cast; field_simp; ring,
      Real.sin_pi]
  have h1 : ∀ d : Fin (K + 1), (if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then
      Real.sin (((d : ℕ) + 1) * (Real.pi / (K + 2))) else 0) =
      (if (c : ℕ) = d + 1 then Real.sin ((c : ℕ) * (Real.pi / (K + 2))) else 0) +
        (if (c : ℕ) + 1 = d then
          Real.sin ((((c : ℕ) + 1 : ℕ) + 1) * (Real.pi / (K + 2))) else 0) := by
    intro d
    by_cases ha : (c : ℕ) = d + 1
    · rw [if_pos (Or.inl ha), if_pos ha, if_neg (by omega), add_zero, ha]
      push_cast
      rfl
    · by_cases hb : (c : ℕ) + 1 = d
      · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb, zero_add, hb]
      · rw [if_neg (by omega), if_neg ha, if_neg hb, add_zero]
  have hlow : ∑ d : Fin (K + 1),
      (if (c : ℕ) = d + 1 then Real.sin ((c : ℕ) * (Real.pi / (K + 2))) else 0) =
        Real.sin ((c : ℕ) * (Real.pi / (K + 2))) := by
    rcases Nat.eq_zero_or_pos (c : ℕ) with h | h
    · simp [h]
    · rw [Finset.sum_eq_single ⟨(c : ℕ) - 1, by omega⟩, if_pos (by simp only; omega)]
      · exact fun d _ hd => if_neg fun e => hd (Fin.ext (by simp only; omega))
      · exact fun h => (h (Finset.mem_univ _)).elim
  have hhigh : ∑ d : Fin (K + 1), (if (c : ℕ) + 1 = d then
      Real.sin ((((c : ℕ) + 1 : ℕ) + 1) * (Real.pi / (K + 2))) else 0) =
        Real.sin ((((c : ℕ) + 1 : ℕ) + 1) * (Real.pi / (K + 2))) := by
    rcases Nat.lt_or_ge ((c : ℕ) + 1) (K + 1) with h | h
    · rw [Finset.sum_eq_single ⟨(c : ℕ) + 1, h⟩, if_pos rfl]
      · exact fun d _ hd => if_neg fun e => hd (Fin.ext e.symm)
      · exact fun h => (h (Finset.mem_univ _)).elim
    · rw [show (c : ℕ) + 1 = K + 1 by omega, hend]
      simp
  rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_add_distrib, hlow, hhigh]
  rw [Real.sin_add_sin]
  push_cast
  rw [show (((c : ℕ) : ℝ) * (Real.pi / (K + 2)) + ((c : ℕ) + 1 + 1) * (Real.pi / (K + 2))) / 2 =
      ((c : ℕ) + 1) * (Real.pi / (K + 2)) by ring,
    show (((c : ℕ) : ℝ) * (Real.pi / (K + 2)) - ((c : ℕ) + 1 + 1) * (Real.pi / (K + 2))) / 2 =
      -(Real.pi / (K + 2)) by ring, Real.cos_neg]
  ring

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The loop of the adjunction given by a pairing of `X` with itself. -/
theorem unit_comp_counit (X : C) [ExactPairing X X] {δ : k}
    (hδ : η_ X X ≫ ε_ X X = δ • 𝟙 (𝟙_ C)) (m : M) :
    (TensorCat.actionLeftAdjunction M X X).unit.app m ≫ (TensorCat.actionLeftAdjunction M X X).counit.app m =
      δ • 𝟙 m := by
  change ((λₗ m).inv ≫ η_ X X ⊵ₗ m ≫ (αₗ X X m).hom) ≫
    (αₗ X X m).inv ≫ ε_ X X ⊵ₗ m ≫ (λₗ m).hom = δ • 𝟙 m
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, hδ,
    ActionLinear.smul_actionHomLeft, id_actionHomLeft, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.inv_hom_id]

variable {K : ℕ} {W : Fin (K + 1) → C} {I : Type t} [Fintype I] {L : I → M}

/-- The multiplicity of `L b` in `W c ⊙ₗ L a`. -/
noncomputable def fusionMult (k : Type w) [Field k] [Linear k M] (W : Fin (K + 1) → C) (L : I → M)
    (a b : I) (c : Fin (K + 1)) : ℕ :=
  Module.finrank k (L b ⟶ W c ⊙ₗ L a)

variable (oW : HomOrthogonal W) (sW : ∀ c (f : W c ⟶ W c), ∃ r : k, f = r • 𝟙 (W c))
  (nW : ∀ c, 𝟙 (W c) ≠ 0) (dW : ∀ Z : C, Nonempty (Decomposition W Z))
  (oL : HomOrthogonal L) (sL : ∀ i (f : L i ⟶ L i), ∃ r : k, f = r • 𝟙 (L i))
  (nL : ∀ i, 𝟙 (L i) ≠ 0) (dL : ∀ Z : M, Nonempty (Decomposition L Z))

variable {X : C} [ExactPairing X X]
  (hX : ∀ c d : Fin (K + 1), Module.finrank k (W c ⟶ X ⊗ W d) =
    if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then 1 else 0)

include oW sW nW dW oL sL nL dL hX in
/-- **The recursion of the fusion graph**: the graph applied to the multiplicities in
`W d ⊙ₗ L a` is the sum of the multiplicities in `W c ⊙ₗ L a` over the neighbours `c` of `d`. -/
theorem finrank_action_tensor (a b : I) (d : Fin (K + 1)) :
    ∑ i, Module.finrank k (X ⊙ₗ L b ⟶ L i) * fusionMult k W L a i d =
      ∑ c : Fin (K + 1), (if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then fusionMult k W L a b c else 0) := by
  have hadd : (actionLeft M X).Additive := ⟨fun {_ _ f g} => by
    change X ⊴ₗ (f + g) = X ⊴ₗ f + X ⊴ₗ g
    exact ActionLinear.actionHomRight_add (k := k) X f g⟩
  have hlin : (actionLeft M X).Linear k := ⟨fun {_ _} f r => by
    change X ⊴ₗ (r • f) = r • X ⊴ₗ f
    exact ActionLinear.actionHomRight_smul r X f⟩
  have hadd' : (actionRight C (L a)).Additive := ⟨fun {_ _ f g} => by
    change (f + g) ⊵ₗ L a = f ⊵ₗ L a + g ⊵ₗ L a
    exact ActionLinear.add_actionHomLeft (k := k) f g (L a)⟩
  have hM : ∀ Z : M, Module.Finite k (L b ⟶ Z) := fun Z =>
    (dL Z).some.finite_hom oL sL nL b
  have hsym : ∀ i, Module.finrank k (L b ⟶ X ⊙ₗ L i) = Module.finrank k (X ⊙ₗ L b ⟶ L i) :=
    fun i => ((dL (X ⊙ₗ L i)).some.finrank_hom_comm oL sL nL b).symm.trans
      (finrank_map_comm (F := actionLeft M X) (TensorCat.actionLeftAdjunction M X X) oL sL nL dL i b)
  have h1 : Module.finrank k (L b ⟶ X ⊙ₗ W d ⊙ₗ L a) =
      ∑ i, Module.finrank k (X ⊙ₗ L b ⟶ L i) * fusionMult k W L a i d := by
    have := (dL (W d ⊙ₗ L a)).some.finrank_hom_map (k := k) (actionLeft M X) oL sL nL (L b)
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [fusionMult, ← hsym i, mul_comm]
    rfl
  have h2 : Module.finrank k (L b ⟶ (X ⊗ W d) ⊙ₗ L a) =
      ∑ c : Fin (K + 1), (if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then fusionMult k W L a b c else 0) := by
    have := (dW (X ⊗ W d)).some.finrank_hom_map (k := k) (actionRight C (L a)) oW sW nW (L b)
    refine this.trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [hX, ite_mul, one_mul, zero_mul]
    rfl
  rw [← h1, ← h2]
  exact (Linear.homCongr k (Iso.refl (L b)) (αₗ X (W d) (L a))).finrank_eq.symm

variable (h₀ : Nonempty (W 0 ≅ 𝟙_ C))
  (hgen : ∀ a b : I, ∃ Z : C, Nonempty (Retract (L b) (Z ⊙ₗ L a)))

omit [Fintype I] in
include oW sW nW dW oL sL nL dL hgen in
/-- Every `L b` occurs in some `W c ⊙ₗ L a`. -/
theorem exists_fusionMult_ne_zero (a b : I) : ∃ c, fusionMult k W L a b c ≠ 0 := by
  obtain ⟨Z, ⟨r⟩⟩ := hgen a b
  have hadd' : (actionRight C (L a)).Additive := ⟨fun {_ _ f g} => by
    change (f + g) ⊵ₗ L a = f ⊵ₗ L a + g ⊵ₗ L a
    exact ActionLinear.add_actionHomLeft (k := k) f g (L a)⟩
  have hM : ∀ Z : M, Module.Finite k (L b ⟶ Z) := fun Z =>
    (dL Z).some.finite_hom oL sL nL b
  have hne : Module.finrank k (L b ⟶ Z ⊙ₗ L a) ≠ 0 := by
    refine (Module.finrank_pos_iff_exists_ne_zero.2 ⟨r.i, fun h => nL b ?_⟩).ne'
    rw [← r.retract, h, Limits.zero_comp]
  have h := (dW Z).some.finrank_hom_map (k := k) (actionRight C (L a)) oW sW nW (L b)
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  refine hne (h.trans (Finset.sum_eq_zero fun c _ => ?_))
  exact mul_eq_zero.2 (Or.inr (hcon c))

include oW sW nW dW oL sL nL dL hX h₀ hgen in
/-- **The fusion graph is connected.** -/
theorem reflTransGen_of_generates (a b : I) :
    Relation.ReflTransGen (fun i j => Module.finrank k (X ⊙ₗ L i ⟶ L j) ≠ 0) b a := by
  have key : ∀ (n : ℕ) (c : Fin (K + 1)), (c : ℕ) = n → ∀ b, fusionMult k W L a b c ≠ 0 →
      Relation.ReflTransGen (fun i j => Module.finrank k (X ⊙ₗ L i ⟶ L j) ≠ 0) b a := by
    intro n
    induction n with
    | zero =>
      intro c hc b hb
      obtain rfl : c = 0 := Fin.ext hc
      by_cases hab : b = a
      · rw [hab]
      · obtain ⟨e⟩ := h₀
        have := oL hab
        refine (hb ?_).elim
        let e' : W 0 ⊙ₗ L a ≅ L a := (actionRight C (L a)).mapIso e ≪≫ λₗ (L a)
        rw [fusionMult, (Linear.homCongr k (Iso.refl (L b)) e').finrank_eq,
          Module.finrank_zero_of_subsingleton]
    | succ n ih =>
      intro c hc b hb
      have h := finrank_action_tensor oW sW nW dW oL sL nL dL hX a b ⟨n, by omega⟩
      have hle : fusionMult k W L a b c ≤
          ∑ i, Module.finrank k (X ⊙ₗ L b ⟶ L i) * fusionMult k W L a i ⟨n, by omega⟩ := by
        rw [h]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ c))
        exact (if_pos (Or.inl (by simpa using hc))).symm
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hb) hle))
      exact Relation.ReflTransGen.head (left_ne_zero_of_mul hi)
        (ih _ rfl i (right_ne_zero_of_mul hi))
  obtain ⟨c, hc⟩ := exists_fusionMult_ne_zero oW sW nW dW oL sL nL dL hgen a b
  exact key c c rfl b hc

include oW sW nW dW oL sL nL dL hX hgen in
/-- **The positive eigenvector of the fusion graph.** -/
theorem exists_pos_eigenvector (a : I) :
    ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ ∀ i,
      ∑ j, (Module.finrank k (X ⊙ₗ L i ⟶ L j) : ℝ) * v j =
        2 * Real.cos (Real.pi / (K + 2)) * v i := by
  let s : Fin (K + 1) → ℝ := fun c => Real.sin (((c : ℕ) + 1) * (Real.pi / (K + 2)))
  have hs : ∀ c, 0 < s c := fun c => by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : ((c : ℕ) : ℝ) + 1 < (K : ℝ) + 2 := by
      exact_mod_cast (show (c : ℕ) + 1 < K + 2 by omega)
    nlinarith [Real.pi_pos]
  refine ⟨fun i => ∑ c, s c * (fusionMult k W L a i c : ℝ), fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, hc⟩ := exists_fusionMult_ne_zero oW sW nW dW oL sL nL dL hgen a i
    refine Finset.sum_pos' (fun d _ => mul_nonneg (hs d).le (Nat.cast_nonneg _))
      ⟨c, Finset.mem_univ c, mul_pos (hs c) (by exact_mod_cast Nat.pos_of_ne_zero hc)⟩
  · calc ∑ j, (Module.finrank k (X ⊙ₗ L i ⟶ L j) : ℝ) * ∑ d, s d * (fusionMult k W L a j d : ℝ)
        = ∑ d, s d * ((∑ j, Module.finrank k (X ⊙ₗ L i ⟶ L j) *
            fusionMult k W L a j d : ℕ) : ℝ) := by
          simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ c : Fin (K + 1), (∑ d : Fin (K + 1), if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then s d else 0) *
            (fusionMult k W L a i c : ℝ) := by
          simp only [finrank_action_tensor oW sW nW dW oL sL nL dL hX, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_zero, Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero,
            ite_mul, zero_mul]
          exact Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [sum_adjacent_sin, mul_assoc]

end TensorCat.Ostrik
