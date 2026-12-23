/-
The multiplicities in the orbit of a simple object form a walk on the fusion graph.
-/
import Canon.Lemmas.Ostrik.FusionGraph
import Canon.Lemmas.Ostrik.LeafWalk

/-!
# The orbit of a simple object is a walk on the fusion graph

Let `W : Fin (K + 1) → C` satisfy the rule of `SU(2)` at level `K` for `X` and let `L : I → M` be
a family of simple objects of a category on which `C` acts.

* `TensorCat.Ostrik.isWalk_fusionMult`: the multiplicities of the `L j` in `W c ⊙ₗ L v` form a
  walk from `v` on the graph of `X` in the sense of `SmallNormGraph.IsWalk`.
-/

universe w v u v₂ u₂ t

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  {K : ℕ} {W : Fin (K + 1) → C} {I : Type t} [Fintype I] {L : I → M}
  (oW : HomOrthogonal W) (sW : ∀ c (f : W c ⟶ W c), ∃ r : k, f = r • 𝟙 (W c))
  (nW : ∀ c, 𝟙 (W c) ≠ 0) (dW : ∀ Z : C, Nonempty (Decomposition W Z))
  (oL : HomOrthogonal L) (sL : ∀ i (f : L i ⟶ L i), ∃ r : k, f = r • 𝟙 (L i))
  (nL : ∀ i, 𝟙 (L i) ≠ 0) (dL : ∀ Z : M, Nonempty (Decomposition L Z))
  {X : C} [ExactPairing X X]
  (hX : ∀ c d : Fin (K + 1), Module.finrank k (W c ⟶ X ⊗ W d) =
    if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then 1 else 0)
  (h₀ : Nonempty (W 0 ≅ 𝟙_ C))

/-- The multiplicity of `L j` in `W n ⊙ₗ L v` for `n ≤ K`, and zero beyond. -/
noncomputable def orbitMult (k : Type w) [Field k] [Linear k M] (W : Fin (K + 1) → C) (L : I → M)
    (v : I) (n : ℕ) (j : I) : ℕ :=
  if h : n < K + 1 then fusionMult k W L v j ⟨n, h⟩ else 0

omit [Fintype I] [Preadditive C] [Linear k C] [ActionLinear k C M] in
include oL sL nL h₀ in
/-- The multiplicities in `W 0 ⊙ₗ L v` are those in `L v`. -/
theorem fusionMult_zero [DecidableEq I] (v j : I) :
    fusionMult k W L v j 0 = if j = v then 1 else 0 := by
  obtain ⟨e⟩ := h₀
  let e' : W 0 ⊙ₗ L v ≅ L v := (actionRight C (L v)).mapIso e ≪≫ λₗ (L v)
  rw [fusionMult, (Linear.homCongr k (Iso.refl (L j)) e').finrank_eq]
  split_ifs with h
  · subst h
    exact finrank_eq_one (𝟙 (L j)) (nL j) fun f => by
      obtain ⟨r, hr⟩ := sL j f
      exact ⟨r, hr.symm⟩
  · have := oL h
    exact Module.finrank_zero_of_subsingleton

include oW sW nW dW oL sL nL dL hX h₀ in
/-- **The orbit of a simple object is a walk on the fusion graph.** -/
theorem isWalk_fusionMult [DecidableEq I] (hK : 1 ≤ K)
    (hsymm : ∀ i j, Module.finrank k (X ⊙ₗ L i ⟶ L j) = Module.finrank k (X ⊙ₗ L j ⟶ L i))
    (v : I) :
    SmallNormGraph.IsWalk (fun i j => Module.finrank k (X ⊙ₗ L i ⟶ L j)) v K
      (orbitMult k W L v) where
  zero_self := by
    rw [orbitMult, dif_pos (by omega)]
    exact (fusionMult_zero oL sL nL h₀ v v).trans (if_pos rfl)
  zero_ne j hj := by
    rw [orbitMult, dif_pos (by omega)]
    exact (fusionMult_zero oL sL nL h₀ v j).trans (if_neg hj)
  one j := by
    have h := finrank_action_tensor oW sW nW dW oL sL nL dL hX v j 0
    rw [Finset.sum_eq_single v (fun i _ hi => by
        rw [fusionMult_zero oL sL nL h₀ v i, if_neg hi, mul_zero])
      (fun e => absurd (Finset.mem_univ _) e), fusionMult_zero oL sL nL h₀ v v, if_pos rfl,
      mul_one, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (K + 1)) (fun c _ hc => by
        rw [if_neg]
        rintro (e | e)
        · exact hc (Fin.ext (by simpa using e))
        · simp at e)
      (fun e => absurd (Finset.mem_univ _) e), if_pos (Or.inl (by simp))] at h
    rw [orbitMult, dif_pos (show 1 < K + 1 by omega), ← h, hsymm]
  step n j hn := by
    have h := finrank_action_tensor oW sW nW dW oL sL nL dL hX v j ⟨n + 1, by omega⟩
    rw [Finset.sum_eq_add (⟨n + 2, by omega⟩ : Fin (K + 1)) (⟨n, by omega⟩ : Fin (K + 1))
      (fun e => by simp [Fin.ext_iff] at e) (fun c _ hc => by
        rw [if_neg]
        rintro (e | e)
        · exact hc.1 (Fin.ext e)
        · exact hc.2 (Fin.ext (by simpa using e)))
      (fun e => absurd (Finset.mem_univ _) e) (fun e => absurd (Finset.mem_univ _) e),
      if_pos (Or.inl rfl), if_pos (Or.inr rfl)] at h
    simp only [orbitMult, dif_pos (show n + 2 < K + 1 by omega), dif_pos (show n < K + 1 by omega),
      dif_pos (show n + 1 < K + 1 by omega)]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [hsymm j i, mul_comm]

end TensorCat.Ostrik
