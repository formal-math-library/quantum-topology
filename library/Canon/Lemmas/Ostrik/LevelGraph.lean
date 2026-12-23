/-
The fusion graph of a module category over the Verlinde category of quantum sl₂.
-/
import Canon.Lemmas.Ostrik.FusionGraph
import Canon.Lemmas.QuantumSl2.VerlindeFusion
import Canon.Lemmas.TemperleyLieb.VerlindeCorrespondence
import Canon.Lemmas.TensorCat.IndecomposableGenerator
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.QuantumSl2.Verlinde

/-!
# The fusion graph at level `K`

Let `K` be a natural number, `s` a complex number with `s ^ 2 = exp (π i / (K + 2))`, and `M` an
indecomposable semisimple module category over the Verlinde category `QuantumSl2.VerlindeCat s`,
with a Hom-orthogonal family `L` of objects with scalar endomorphisms into which every object
decomposes.

* `TensorCat.Ostrik.exists_levelGraph`: the graph of the fundamental object is symmetric and
  connected and has a positive vector with eigenvalue `2 cos (π / (K + 2))`.
* `TensorCat.Ostrik.exists_levelRatio`: without multiple edges it carries numbers that multiply
  to `1` with those of the opposite edges, are `1` on loops and add up to `-2 cos (π / (K + 2))`
  at every vertex.
-/

universe v₂ u₂ t

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonoidalLeftAction QuantumSl2

namespace TensorCat.Ostrik

/-- The loop value of the fundamental object at level `K` is `-2 cos (π / (K + 2))`. -/
theorem loopValue_eq (K : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2))) :
    -((s : ℂ) ^ 2) - (s : ℂ)⁻¹ ^ 2 = ((-(2 * Real.cos (Real.pi / (K + 2))) : ℝ) : ℂ) := by
  rw [inv_pow, hs, ← Complex.exp_neg,
    show (Real.pi : ℂ) * Complex.I / ((K : ℂ) + 2) =
      ((Real.pi / (K + 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  push_cast
  rw [Complex.two_cos, neg_mul]
  ring

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction (VerlindeCat s) M] [ActionLinear ℂ (VerlindeCat s) M]
  {I : Type t} [Fintype I] {L : I → M} (oL : HomOrthogonal L)
  (sL : ∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i)) (nL : ∀ i, 𝟙 (L i) ≠ 0)
  (dL : ∀ Z : M, Nonempty (Decomposition L Z))

include hs oL sL nL dL in
/-- **The fusion graph at level `K`** of an indecomposable semisimple module category is
symmetric and connected and has a positive vector with eigenvalue `2 cos (π / (K + 2))`. -/
theorem exists_levelGraph [IsLocallyFinite ℂ M] [IsSemisimple M]
    (hind : IsIndecomposableModuleCategory (VerlindeCat s) M) :
    (∀ i j, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) =
        Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L j ⟶ L i)) ∧
      (∀ i j, Relation.ReflTransGen (fun a b =>
        Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L a ⟶ L b) ≠ 0) i j) ∧
      Nonempty I ∧ ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ ∀ i,
        ∑ j, (Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) : ℝ) * v j =
          2 * Real.cos (Real.pi / (K + 2)) * v i := by
  have hℓ : 2 ≤ K + 2 := by omega
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / ((K + 2 : ℕ) : ℂ)) := by
    rw [show (s : ℂ) ^ 4 = ((s : ℂ) ^ 2) ^ 2 by ring, hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hp : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2) := by
    rw [h4]; exact Complex.isPrimitiveRoot_exp (K + 2) (by omega)
  let _ := VerlindeCat.exactPairing s
  have hfus : IsFusion ℂ (VerlindeCat s) := VerlindeCat.isFusion hℓ hp
  have hgen : ∀ a b : I, ∃ Z : VerlindeCat s, Nonempty (Retract (L b) (Z ⊙ₗ L a)) := fun a b => by
    have := simple_of_forall_decomposition oL sL dL a (nL a)
    exact isGeneratedBy_of_isIndecomposableModuleCategory ℂ hind (L a) (L b)
  have hadd : (actionLeft M (VerlindeCat.fundamental s)).Additive := ⟨fun {_ _ f g} => by
    change VerlindeCat.fundamental s ⊴ₗ (f + g) =
      VerlindeCat.fundamental s ⊴ₗ f + VerlindeCat.fundamental s ⊴ₗ g
    exact ActionLinear.actionHomRight_add (k := ℂ) (VerlindeCat.fundamental s) f g⟩
  have hlin : (actionLeft M (VerlindeCat.fundamental s)).Linear ℂ := ⟨fun {_ _} f r => by
    change VerlindeCat.fundamental s ⊴ₗ (r • f) = r • VerlindeCat.fundamental s ⊴ₗ f
    exact ActionLinear.actionHomRight_smul r (VerlindeCat.fundamental s) f⟩
  let W : Fin (K + 1) → VerlindeCat s := fun c => VerlindeCat.weylSeq hℓ hp c
  have oW := VerlindeCat.homOrthogonal_weylSeq hℓ hp K rfl
  have sW := fun (c : Fin (K + 1)) (f : W c ⟶ W c) => VerlindeCat.end_weylSeq hℓ hp c f
  have nW := VerlindeCat.id_weylSeq_ne_zero hℓ hp K rfl
  have dW := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl
  have hX : ∀ c d : Fin (K + 1),
      Module.finrank ℂ (W c ⟶ VerlindeCat.fundamental s ⊗ W d) =
        if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then 1 else 0 := fun c d =>
    VerlindeCat.finrank_hom_weylSeq_fundamental_tensor hℓ hp K rfl c d (by omega) (by omega)
  obtain ⟨m, hm⟩ := exists_simple_of_isIndecomposableModuleCategory ℂ hind
  have hne : Nonempty I := by
    obtain ⟨D⟩ := dL m
    by_contra hI
    refine id_nonzero m ?_
    rw [← D.total]
    exact Finset.sum_eq_zero fun j _ => (hI ⟨D.idx j⟩).elim
  obtain ⟨a⟩ := hne
  refine ⟨finrank_map_comm (actionLeftAdjunction M _ _) oL sL nL dL, fun i j => ?_, ⟨a⟩,
    exists_pos_eigenvector oW sW nW dW oL sL nL dL hX hgen a⟩
  exact reflTransGen_of_generates oW sW nW dW oL sL nL dL hX
    (VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp) hgen j i

include hs oL sL nL dL in
/-- **The edge numbers at level `K`**: without multiple edges the graph carries numbers that
multiply to `1` with those of the opposite edges, are `1` on loops and add up to the loop
value at every vertex. -/
theorem exists_levelRatio
    (hG : ∀ i j, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) ≤ 1) :
    ∃ r : I → I → ℂ,
      (∀ i j, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) = 1 →
        r i j * r j i = 1) ∧
      (∀ i, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L i) = 1 → r i i = 1) ∧
      ∀ i, ∑ j, (Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) : ℂ) * r i j =
        ((-(2 * Real.cos (Real.pi / (K + 2))) : ℝ) : ℂ) := by
  let _ := VerlindeCat.exactPairing s
  have hadd : (actionLeft M (VerlindeCat.fundamental s)).Additive := ⟨fun {_ _ f g} => by
    change VerlindeCat.fundamental s ⊴ₗ (f + g) =
      VerlindeCat.fundamental s ⊴ₗ f + VerlindeCat.fundamental s ⊴ₗ g
    exact ActionLinear.actionHomRight_add (k := ℂ) (VerlindeCat.fundamental s) f g⟩
  have hlin : (actionLeft M (VerlindeCat.fundamental s)).Linear ℂ := ⟨fun {_ _} f r => by
    change VerlindeCat.fundamental s ⊴ₗ (r • f) = r • VerlindeCat.fundamental s ⊴ₗ f
    exact ActionLinear.actionHomRight_smul r (VerlindeCat.fundamental s) f⟩
  refine exists_edgeRatio (actionLeftAdjunction M _ _) oL sL nL dL hG fun i => ?_
  exact unit_comp_counit (VerlindeCat.fundamental s)
    ((VerlindeCat.cup_comp_cap s).trans (by rw [loopValue_eq K s hs])) (L i)

end TensorCat.Ostrik
