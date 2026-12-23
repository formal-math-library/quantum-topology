/-
Module categories over the Verlinde category with the same graph are equivalent.
-/
import Canon.Lemmas.Ostrik.LevelDiagram
import Canon.Lemmas.Ostrik.RatioUnique
import Canon.Lemmas.Ostrik.Uniqueness.Intertwiner
import Canon.Lemmas.Ostrik.Uniqueness.PowerFamily
import Canon.Lemmas.QuantumSl2.TiltingModular
import Canon.Lemmas.Semisimple.DecompositionFunctor

/-!
# The fusion graph determines the module category at level `K`

* `TensorCat.Ostrik.EdgeBasis.ratio_mul_ratio`, `TensorCat.Ostrik.EdgeBasis.sum_ratio`: the
  products of the coefficients are numbers on the edges as in `TensorCat.Ostrik.ratio_unique`.
* `TensorCat.Ostrik.exists_equivalence_of_levelGraph`: two semisimple module categories over
  `QuantumSl2.VerlindeCat s` at level `K ≥ 1`, one of them indecomposable, with the same graph of
  the fundamental object are equivalent as module categories.

Route: a linear equivalence matching the simple objects is chosen; the products of the
coefficients agree by uniqueness of the edge numbers, so the actions of the fundamental object
correspond compatibly with its pairing; the Temperley–Lieb generators generate the morphisms
between its powers, and every object is a retract of a sum of powers.
-/

universe w v u v₂ u₂ u₃ t

open CategoryTheory CategoryTheory.Semisimple CategoryTheory.Limits MonoidalCategory
  MonoidalLeftAction QuantumSl2 BraidRep

namespace TensorCat.Ostrik

namespace EdgeBasis

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {F : M ⥤ M} [F.Additive] [F.Linear k] {I : Type t} [Fintype I] {L : I → M} {G : I → I → ℕ}
  (B : EdgeBasis k F L G) (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (adj : F ⊣ F)
  (o : HomOrthogonal L) (h0 : ∀ i, 𝟙 (L i) ≠ 0)

include o h0

omit [F.Additive] in
/-- On an edge the products of the coefficients in the two directions are inverse. -/
theorem ratio_mul_ratio (i j : I) (hij : G i j = 1) (hji : G j i = 1) :
    B.cupCoeff hs adj i j * B.capCoeff hs adj i j *
      (B.cupCoeff hs adj j i * B.capCoeff hs adj j i) = 1 := by
  have h1 := B.cupCoeff_mul_capCoeff hs adj o h0 i j
  have h2 := B.cupCoeff_mul_capCoeff hs adj o h0 j i
  rw [hij] at h1
  rw [hji] at h2
  rw [mul_mul_mul_comm, mul_comm (B.capCoeff hs adj i j), ← mul_mul_mul_comm, h1, h2]
  simp

/-- The products of the coefficients add up to the loop at every vertex. -/
theorem sum_ratio {δ : k} (i : I)
    (hδ : adj.unit.app (L i) ≫ adj.counit.app (L i) = δ • 𝟙 (L i)) :
    ∑ j, (G i j : k) * (B.cupCoeff hs adj i j * B.capCoeff hs adj i j) = δ := by
  rw [← B.sum_cupCoeff_mul_capCoeff hs adj o h0 i hδ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (G i j : k) * B.cupCoeff hs adj i j = B.cupCoeff hs adj i j := by
    refine (scalar_eq hs (h0 i) ?_).symm.trans
      (scalar_eq hs (h0 i) (f := adj.unit.app (L i) ≫ F.map (B.proj i j) ≫ B.proj j i)
        (scalar_smul_id hs i _).symm)
    conv_lhs => rw [← B.natCast_smul_proj o i j]
    rw [F.map_smul, Linear.smul_comp, Linear.comp_smul, mul_smul,
      cupCoeff, scalar_smul_id hs i]
  rw [← mul_assoc, h]

end EdgeBasis

section Level

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction (VerlindeCat s) M] [ActionLinear ℂ (VerlindeCat s) M]
  [IsLocallyFinite ℂ M] [IsSemisimple M]
  {N : Type u₃} [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
  [MonoidalLeftAction (VerlindeCat s) N] [ActionLinear ℂ (VerlindeCat s) N]
  [IsLocallyFinite ℂ N]
  {I : Type t} [Fintype I] {L : I → M} (oL : HomOrthogonal L)
  (sL : ∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i)) (nL : ∀ i, 𝟙 (L i) ≠ 0)
  (dL : ∀ Z : M, Nonempty (Decomposition L Z))
  (hind : IsIndecomposableModuleCategory (VerlindeCat s) M)
  {L' : I → N} (oL' : HomOrthogonal L')
  (sL' : ∀ i (f : L' i ⟶ L' i), ∃ r : ℂ, f = r • 𝟙 (L' i)) (nL' : ∀ i, 𝟙 (L' i) ≠ 0)
  (dL' : ∀ Z : N, Nonempty (Decomposition L' Z))

include hs oL sL nL dL hind oL' sL' nL' dL' in
/-- **The graph determines the module category**: at level `K ≥ 1`, a semisimple module category
with the graph of an indecomposable one is equivalent to it as a module category, by a functor
matching the simple objects. -/
theorem exists_equivalence_of_levelGraph (hK : 1 ≤ K)
    (heq : ∀ i j, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L' i ⟶ L' j) =
      Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j)) :
    ∃ (Φ : M ⥤ N) (_ : Φ.LeftLinear (VerlindeCat s)) (_ : Φ.Additive),
      Φ.Linear ℂ ∧ Φ.IsEquivalence ∧ ∀ i, Nonempty (Φ.obj (L i) ≅ L' i) := by
  have : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts ℂ M
  have : HasFiniteBiproducts N := IsLocallyFinite.hasFiniteBiproducts ℂ N
  obtain ⟨Φ, hΦa, hΦl, hΦfull, hΦfaith, hΦL⟩ := exists_fullyFaithful_of_families L'
    oL (fun i => bijective_algebraMap_end_of_scalar (nL i) (sL i))
    oL' (fun i => bijective_algebraMap_end_of_scalar (nL' i) (sL' i)) dL
  have hess : Φ.EssSurj := ⟨fun Z => by
    obtain ⟨D⟩ := dL' Z
    have e : Z ≅ ⨁ fun j => L' (D.idx j) :=
      { hom := biproduct.lift D.π
        inv := biproduct.desc D.ι
        hom_inv_id := by rw [biproduct.lift_desc, D.total]
        inv_hom_id := biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun l => by
          rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
            biproduct.ι_π]
          split_ifs with h
          · subst h
            simp [D.ι_π]
          · exact D.ι_π_ne j l h }
    exact ⟨⨁ fun j => L (D.idx j), ⟨Φ.mapBiproduct _ ≪≫
      biproduct.mapIso (fun j => (hΦL (D.idx j)).some) ≪≫ e.symm⟩⟩⟩
  -- the edge data of the two actions of the fundamental object
  let _ := VerlindeCat.exactPairing s
  let X := VerlindeCat.fundamental s
  have hadd : (actionLeft M X).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := ℂ) X f g⟩
  have hlin : (actionLeft M X).Linear ℂ :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩
  have hadd' : (actionLeft N X).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := ℂ) X f g⟩
  have hlin' : (actionLeft N X).Linear ℂ :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩
  obtain ⟨hle, hloop, htree, -⟩ := exists_levelEigenvector hs oL sL nL dL hind
  obtain ⟨symm, -, -, v, hv, hGv⟩ := exists_levelGraph hs oL sL nL dL hind
  obtain ⟨B⟩ := exists_edgeBasis (k := ℂ) (F := actionLeft M X) oL sL nL dL hle
  obtain ⟨B₀⟩ := exists_edgeBasis (k := ℂ) (F := actionLeft N X) oL' sL' nL' dL'
    fun i j => (heq i j).trans_le (hle i j)
  let B' : EdgeBasis ℂ (actionLeft N X) L' fun i j => Module.finrank ℂ (X ⊙ₗ L i ⟶ L j) :=
    ⟨B₀.proj, B₀.incl, fun i j => (B₀.incl_proj i j).trans
      (congrArg (fun n : ℕ => (n : ℂ) • 𝟙 (L' j)) (heq i j)), B₀.sum_proj_incl⟩
  have hloopM : ∀ m : M, (actionLeftAdjunction M X X).unit.app m ≫
      (actionLeftAdjunction M X X).counit.app m =
        ((-(2 * Real.cos (Real.pi / (K + 2))) : ℝ) : ℂ) • 𝟙 m :=
    unit_comp_counit X ((VerlindeCat.cup_comp_cap s).trans (by rw [loopValue_eq K s hs]))
  have hloopN : ∀ m : N, (actionLeftAdjunction N X X).unit.app m ≫
      (actionLeftAdjunction N X X).counit.app m =
        ((-(2 * Real.cos (Real.pi / (K + 2))) : ℝ) : ℂ) • 𝟙 m :=
    unit_comp_counit X ((VerlindeCat.cup_comp_cap s).trans (by rw [loopValue_eq K s hs]))
  let a := actionLeftAdjunction M X X
  let a' := actionLeftAdjunction N X X
  obtain ⟨τ, hτη, hτε⟩ := exists_natIso_unit_counit (k := ℂ) Φ (fun i => (hΦL i).some) a a'
    oL sL nL dL oL' sL' nL' B B' hle symm hloop fun i j h =>
      ratio_unique (G := fun i j => Module.finrank ℂ (X ⊙ₗ L i ⟶ L j)) symm htree.connected hv
        hGv (two_mul_cos_level_lt_two K) hloop
        (fun i j h => B.ratio_mul_ratio sL a oL nL i j h ((symm j i).trans h))
        (fun i => (B.sum_ratio sL a oL nL i (hloopM (L i))).trans (Complex.ofReal_neg _))
        (fun i j h => B'.ratio_mul_ratio sL' a' oL' nL' i j h ((symm j i).trans h))
        (fun i => (B'.sum_ratio sL' a' oL' nL' i (hloopN (L' i))).trans (Complex.ofReal_neg _)) h
  let θ : Intertwiner X Φ :=
    { app := fun p => τ.app p
      naturality := fun f => τ.hom.naturality f }
  have hθ : RespectsPairing θ := ⟨hτη, hτε⟩
  -- the hypotheses on the fundamental object
  have hℓ : 2 ≤ K + 2 := by omega
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / ((K + 2 : ℕ) : ℂ)) := by
    rw [show (s : ℂ) ^ 4 = ((s : ℂ) ^ 2) ^ 2 by ring, hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hp : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2) := by
    rw [h4]; exact Complex.isPrimitiveRoot_exp (K + 2) (by omega)
  have oW := VerlindeCat.homOrthogonal_weylSeq hℓ hp K rfl
  have sW := fun (c : Fin (K + 1)) f => VerlindeCat.end_weylSeq hℓ hp c f
  have nW := VerlindeCat.id_weylSeq_ne_zero hℓ hp K rfl
  have dW := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl
  have h₀ : Nonempty (VerlindeCat.weylSeq hℓ hp ((0 : Fin (K + 1)) : ℕ) ≅ 𝟙_ (VerlindeCat s)) :=
    VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp
  have hX : ∀ c d : Fin (K + 1),
      Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ X ⊗ VerlindeCat.weylSeq hℓ hp d) =
        if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then 1 else 0 := fun c d =>
    VerlindeCat.finrank_hom_weylSeq_fundamental_tensor hℓ hp K rfl c d (by omega) (by omega)
  have hδ : ((-(2 * Real.cos (Real.pi / (K + 2))) : ℝ) : ℂ) ≠ 0 := by
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hcos : 0 < Real.cos (Real.pi / (K + 2)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < Real.pi / (K + 2) := by positivity
        linarith [Real.pi_pos]
      · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    rw [Complex.ofReal_ne_zero]
    linarith
  have S : ∀ Z, PowerSplitting X Z := fun Z =>
    (nonempty_powerSplitting oW sW nW dW h₀ hX Z).some
  exact ⟨Φ, leftLinearOfPowers (k := ℂ) θ S fun f => hθ.compatible_of_generated hδ
      ((VerlindeCat.cup_comp_cap s).trans (by rw [loopValue_eq K s hs]))
      (VerlindeCat.adjoin_range_tlEnd_eq_top hℓ hp)
      (hom_tensorPow_eq_zero oW sW nW dW h₀ hX) f,
    hΦa, hΦl, { }, hΦL⟩

end Level

end TensorCat.Ostrik
