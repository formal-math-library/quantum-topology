/-
Blanchet's category of SU(N) at level K at the parameters of the skein modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Homfly.SUNTQFT.Proofs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.LabelDiagram

/-!
# The category of the skein modular functor

At `x = exp(-πi/(N(N+K)))` and `s = exp(πi/(N+K))` the category of
`FarTopology.ConformalBlocks.IsSkeinModularFunctor` is modular, the objects of the labels list
its simple objects, the object of `λ†` is dual to that of `λ`, and its dimension is positive.

## Main results

* `FarTopology.ConformalBlocks.Skein.isModular_level`: the category is modular.
* `FarTopology.ConformalBlocks.Skein.exists_simpleClassEquiv_level`: its simple objects.
* `FarTopology.ConformalBlocks.Skein.nonempty_colour_iso_dual`: the duals of the objects.
* `FarTopology.ConformalBlocks.Skein.sq_positiveRoot_dim`: the square root of the dimension.
-/

open CategoryTheory MonoidalCategory Homfly

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {N K : ℕ}

/-- The parameters of level `K` are a primitive root of order `2N(N+K)` and the inverse of its
`N`th power. -/
theorem isPrimitiveRoot_level (hN : 2 ≤ N) (hK : 1 ≤ K) :
    IsPrimitiveRoot (levelFraming N K : ℂ) (2 * N * (N + K)) ∧
      levelParameter N K = (levelFraming N K ^ N)⁻¹ :=
  SkeinStructure.SUNTQFT.isPrimitiveRoot_of_exp N K hN hK _ _ rfl rfl

/-- **The category of the skein modular functor is modular.** -/
theorem isModular_level (hN : 2 ≤ N) (hK : 1 ≤ K) :
    TensorCat.IsModular ℂ (TensorCat.additiveTwist
      (SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K))) :=
  (SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein hN hK _ _
    (isPrimitiveRoot_level hN hK).1 (isPrimitiveRoot_level hN hK).2).1

/-- **The objects of the labels list the simple objects.** -/
theorem exists_simpleClassEquiv_level (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ e : LevelLabel hN K ≃ TensorCat.SimpleClass
        (TensorCat.additiveCompletion
          (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))),
      ∀ a, Nonempty ((e a).out ≅
        (TensorCat.additiveCompletion.embedding
          (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
            (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram)) := by
  obtain ⟨-, e, he⟩ := SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein
    (k := ℂ) hN hK _ _ (isPrimitiveRoot_level hN hK).1 (isPrimitiveRoot_level hN hK).2
  exact ⟨(Equiv.ofBijective _ LevelLabel.bijective_toAdmissible).trans e, fun a =>
    he ⟨a.diagram, a.diagram_admissible⟩⟩

/-- The clauses of Blanchet's theorem at the parameters of level `K`: the object of the empty
diagram is the unit, and the dual of the object of `μ` is that of `μ†`. -/
theorem young_bot_and_dual_level (hN : 2 ≤ N) (hK : 1 ≤ K) :
    Nonempty (SUNSkeinCategory.young (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K) ⊥ ≅
        𝟙_ (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))) ∧
      ∀ μ ∈ YoungDiagram.admissible N K,
        Nonempty (((SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) μ)ᘁ :
            SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)) ≅
          SUNSkeinCategory.young (levelFraming N K) (levelParameter N K)
            (YoungDiagram.sunDual N μ)) := by
  obtain ⟨hx, hs⟩ := isPrimitiveRoot_level hN hK
  have hn : 2 * N * (N + K) ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
  have hx' : IsPrimitiveRoot (levelFraming N K) (2 * N * (N + K)) :=
    IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom ℂ) (by rwa [Units.coeHom_apply])
      Units.val_injective
  have hs' : IsPrimitiveRoot (levelParameter N K) (2 * (N + K)) := by
    rw [hs]
    exact (hx'.pow (Nat.pos_of_ne_zero hn) (by ring)).inv
  obtain ⟨-, -, -, -, -, h, hdual, -⟩ := sunSkeinCategory_modular_proved N K hN hK _ _ hs'
    (by rw [hs, inv_inv]) hx'
  exact ⟨h, fun μ hμ => (hdual μ hμ).2⟩

/-- **The object of a label is isomorphic to the dual of the object of its dual label.** -/
theorem nonempty_colour_iso_dual (hN : 2 ≤ N) (hK : 1 ≤ K) (a : LevelLabel hN K) :
    Nonempty ((TensorCat.additiveCompletion.embedding
        (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
          (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram) ≅
      ((TensorCat.additiveCompletion.embedding
        (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
          (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K)
            (ModularFunctor.LabelSet.dual a).diagram))ᘁ) := by
  obtain ⟨i⟩ := (young_bot_and_dual_level hN hK).2 _ (ModularFunctor.LabelSet.dual a).diagram_admissible
  rw [← LevelLabel.diagram_dual_eq_sunDual (ModularFunctor.LabelSet.dual a), ModularFunctor.LabelSet.dual_dual] at i
  exact ⟨(TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).mapIso i.symm⟩

/-- The object of the trivial label is the unit. -/
theorem nonempty_colour_one_iso_unit (hN : 2 ≤ N) (hK : 1 ≤ K) :
    Nonempty ((TensorCat.additiveCompletion.embedding
        (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
          (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K)
            (ModularFunctor.LabelSet.one : LevelLabel hN K).diagram) ≅
      𝟙_ (TensorCat.additiveCompletion
        (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)))) := by
  obtain ⟨i⟩ := (young_bot_and_dual_level hN hK).1
  rw [← LevelLabel.diagram_one_eq_bot (hN := hN) (K := K)] at i
  exact ⟨(TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).mapIso i⟩

/-- **The dimension of the category is a positive real number**, a sum of squares of positive
dimensions. -/
theorem exists_dim_eq_ofReal (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ TensorCat.premodularDim ℂ (TensorCat.additiveTwist
      (SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K))) = r := by
  obtain ⟨hmod, e, -⟩ := SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein
    (k := ℂ) hN hK _ _ (isPrimitiveRoot_level hN hK).1 (isPrimitiveRoot_level hN hK).2
  obtain ⟨-, U, _, _, _, _, _, _, _, _, _, _, E, _, -, -, -, -, -, hpos⟩ :=
    exists_unitaryModel_sunSkein N K hN hK (levelFraming N K) (levelParameter N K) rfl rfl
      (QuantumGroup.CartanDatum.typeA (N - 1)) rfl (fun _ => rfl) hmod (Nat.card_congr e).symm
  obtain ⟨_, -⟩ := hmod.2
  have := Fintype.ofFinite (TensorCat.SimpleClass (TensorCat.additiveCompletion
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))))
  have : Nonempty (TensorCat.SimpleClass (TensorCat.additiveCompletion
      (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)))) :=
    ⟨(exists_simpleClassEquiv_level hN hK).choose ModularFunctor.LabelSet.one⟩
  choose r hr hd using fun a : TensorCat.SimpleClass (TensorCat.additiveCompletion
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))) => hpos a.out inferInstance
  refine ⟨∑ a, r a ^ 2, Finset.sum_pos (fun a _ => pow_pos (hr a) 2) Finset.univ_nonempty, ?_⟩
  rw [TensorCat.premodularDim, if_pos hmod.1, TensorCat.premodularDimAux,
    finsum_eq_sum_of_fintype]
  simp [hd]

/-- **The square of the root which the skein functor takes is the dimension.** -/
theorem sq_positiveRoot_dim (hN : 2 ≤ N) (hK : 1 ≤ K) :
    let d := TensorCat.premodularDim ℂ (TensorCat.additiveTwist
      (SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K)))
    0 < positiveRoot d ∧ (positiveRoot d : ℂ) ^ 2 = d := by
  obtain ⟨r, hr, hd⟩ := exists_dim_eq_ofReal hN hK
  intro d
  rw [show d = (r : ℂ) from hd, positiveRoot, Complex.ofReal_re, ← Complex.ofReal_pow,
    Real.sq_sqrt hr.le]
  exact ⟨Real.sqrt_pos.2 hr, rfl⟩

end FarTopology.ConformalBlocks.Skein

end
