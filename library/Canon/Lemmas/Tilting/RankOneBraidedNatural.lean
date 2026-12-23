/-
The braiding of the R-matrix of the natural module of quantum `sl₂` is not an involution modulo
negligible morphisms.
-/
import Canon.Lemmas.Tilting.RankOneBraided
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.Tilting.QuantumGroupNegligible
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.Hopf.Representation

/-!
# The braiding of the natural module of quantum `sl₂` is not a symmetry

In the category of the quantum group of type `A₁` at `q = s ^ 2`, the class `c` of the braiding
of the R-matrix of the natural module `V` with itself satisfies the Hecke relation
`c ∘ c = (s - s⁻³) c + s⁻² 1`.  When the quantum dimension `[2]` of `V` is not zero, the class of
the identity of `V ⊗ V` is not zero, and `c ∘ c` is not the identity as soon as
`(s - s⁻³)² ≠ (1 - s⁻²)²`: the braiding of the R-matrix differs from its inverse.

* `Tilting.quantumGroupCategory.trace_id_tensor`: the quantum dimension is multiplicative.
* `Tilting.quantumGroupCategory.trace_id_rankOneWeyl`: the quantum dimension of the Weyl module
  of highest weight `n` of quantum `sl₂` is the quantum integer `[n + 1]`.
* `Tilting.quantumGroupCategory.map_rankOneBraiding_natural_comp_self_ne`: the square of the
  braiding of the natural module is not the identity modulo negligible morphisms.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

/-- The quantum dimension is multiplicative: the quantum trace of the identity of a tensor
product of two objects is the product of the quantum traces of their identities. -/
theorem quantumGroupCategory.trace_id_tensor {I : Type v} [Fintype I] (C : CartanDatum I)
    {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)
    (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) :
    quantumGroupCategory.trace C ζ (X ⊗ Y) (𝟙 (X ⊗ Y)) =
      quantumGroupCategory.trace C ζ X (𝟙 X) * quantumGroupCategory.trace C ζ Y (𝟙 Y) := by
  have h := Hopf.quantumTrace_tensorRep X.obj.ρ Y.obj.ρ
    (RestrictedUq.isGroupLikeElem_K (RootDatum.rootLattice C) k ζ C.twoRho) LinearMap.id
    LinearMap.id
  rw [TensorProduct.map_id] at h
  exact h

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- For quantum `sl₂` the quantum dimension of the Weyl module of highest weight `n`, the
quantum trace of its identity, is the quantum integer `[n + 1]` at `ζ`. -/
theorem quantumGroupCategory.trace_id_rankOneWeyl (ζ : kˣ) (n : ℕ)
    (h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n)) :
    quantumGroupCategory.trace (CartanDatum.typeA 1) ζ
      ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩ (𝟙 _) = qInt ζ ((n : ℤ) + 1) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have e := trace_K_root_comp_eq (CartanDatum.typeA 1) ζ 0
    (rankOneWeyl (CartanDatum.typeA 1) ζ n) (𝟙 _)
  change LinearMap.trace k _ (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ))
    (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (CartanDatum.typeA 1).twoRho) ∘ₗ LinearMap.id) = _
  rw [CartanDatum.twoRho_typeA_one]
  refine e.trans ?_
  change LinearMap.trace k _ (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ))
    (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ∘ₗ LinearMap.id) = _
  rw [LinearMap.comp_id,
    trace_K_neg_root_weylModule (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ)) n rfl 0, hd, pow_one]

/-- For quantum `sl₂` at `q = s ^ 2`, the square of the braiding of the R-matrix of the natural
module with itself is not the identity modulo negligible morphisms, when the quantum dimension
`[2]` of the natural module is not zero and `(s - s⁻³)² ≠ (1 - s⁻²)²`: the class `c` of the
braiding satisfies `c ∘ c = (s - s⁻³) c + s⁻² 1`, and the class of the identity of the tensor
square is not zero. -/
theorem quantumGroupCategory.map_rankOneBraiding_natural_comp_self_ne (s : kˣ)
    (h : ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2 ≠ (1 - ((s⁻¹ : kˣ) : k) ^ 2) ^ 2)
    (hd : qInt (s ^ (CartanDatum.typeA 1).index) ((1 : ℕ) + 1 : ℤ) ≠ 0)
    (hV : quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)
      (rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1)) :
    (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).map
        ((quantumGroupCategory.rankOneBraiding s
            ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩
            ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩).hom ≫
          (quantumGroupCategory.rankOneBraiding s
            ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩
            ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩).hom) ≠
      𝟙 _ := by
  intro e
  have hH : (quantumGroupCategory.rankOneBraiding s
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩).hom ≫
      (quantumGroupCategory.rankOneBraiding s
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩).hom =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (quantumGroupCategory.rankOneBraiding s
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩).hom +
        ((s⁻¹ : kˣ) : k) ^ 2 • 𝟙 _ := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    exact RestrictedUq.braiding_typeA_one_natural_hecke k s _ Nat.cast_one
  generalize (quantumGroupCategory.rankOneBraiding s
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, hV⟩).hom = c
    at e hH
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Linear k := TensorIdeal.quotientFunctor_linear _
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Additive := TensorIdeal.quotientFunctor_additive _
  have e1 := e
  rw [hH, Functor.map_add, Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id]
    at e1
  rw [Functor.map_comp] at e
  generalize (quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map c = c' at e e1
  have e2 : ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • c' = (1 - ((s⁻¹ : kˣ) : k) ^ 2) • 𝟙 _ := by
    refine (eq_sub_of_add_eq e1).trans ?_
    rw [sub_smul, one_smul]
  have e3 : ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • 𝟙 _ = (1 - ((s⁻¹ : kˣ) : k) ^ 2) • c' := by
    have := congrArg (fun f => f ≫ c') e2
    simp only [Linear.smul_comp, Category.id_comp, e] at this
    exact this
  have e4 := congrArg (fun f => ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • f) e3
  rw [smul_comm _ _ c', e2, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul, ← pow_two,
    ← pow_two] at e4
  have e5 := (smul_eq_zero.1 e4).resolve_left (sub_ne_zero.2 h)
  have h1 := quantumGroupCategory.trace_comp_eq_zero_of_mem_negligible (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)
    ((TensorIdeal.quotientFunctor_map_eq_zero_iff _ (𝟙 _)).1
      ((CategoryTheory.Functor.map_id _ _).trans e5)) (𝟙 _)
  rw [Category.comp_id, quantumGroupCategory.trace_id_tensor,
    quantumGroupCategory.trace_id_rankOneWeyl] at h1
  exact hd (mul_self_eq_zero.1 h1)

end Tilting
