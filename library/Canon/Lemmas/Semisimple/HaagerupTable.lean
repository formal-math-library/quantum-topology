import Canon.Lemmas.Semisimple.HaagerupIrreducible
import Canon.Lemmas.Subfactor.HaagerupGram

/-!
# The six simple objects of the Haagerup fusion rules

Let `K` be a Frobenius class with generator `G` in a linear monoidal category, and let `G`, `S`,
`Y` satisfy the Haagerup fusion rules (`CategoryTheory.HaagerupCount.Rules`), with `S` not
isomorphic to the unit object. The six objects `B = six S Y`, namely `S^g` and `S^g ⊗ Y` for
`g` in `ℤ/3`, then have one-dimensional endomorphisms and no non-zero morphisms between two of
them.

## Main results

* `CategoryTheory.HaagerupCount.Rules.hasMultiplicity_tensor_gen`: `B v ⊗ G` is the direct sum
  of the six objects with the multiplicities of column `v` of
  `Subfactor.HaagerupGram.evenMatrix (Fin 3)`.
* `CategoryTheory.HaagerupCount.Rules.hasMultiplicity_gen_tensor`: `G ⊗ B v` is the direct sum
  of the six objects with the multiplicities of column `v` of `leftMatrix`.
* `CategoryTheory.HaagerupCount.Rules.finrank_six_hom_six`: the space of morphisms from `B u` to
  `B v` has dimension `1` if `u = v` and `0` otherwise.

The matrix `Γ u v` of the dimensions of the spaces of morphisms from `B u` to `B v` is
symmetric and commutes with `Q = evenMatrix (Fin 3)`: by Frobenius reciprocity the spaces of
morphisms from `B v ⊗ G` to `B u` and from `B u ⊗ G` to `B v` have the same dimension, and these
dimensions are the entries of `Γ * Q` and of `Q * Γ`. The diagonal entries of `Γ` at the powers
of `S` are `1`, and its column at the unit object is that of the identity matrix since there is
no non-zero morphism from the unit object to `Y`. So `Γ = 1` by
`Subfactor.HaagerupGram.gram_eq_one`.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.HaagerupCount

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]
  {K : ObjectProperty C} {G S Y : C}

namespace Rules

variable (hK : K.IsFrobeniusClass k G) (h : Rules G S Y)

include hK h

omit [MonoidalLinear k C] in
/-- `B v ⊗ G` is the direct sum of the six objects with the multiplicities of column `v` of
`evenMatrix`. -/
theorem hasMultiplicity_tensor_gen (v : Fin 3 ⊕ Fin 3) :
    K.HasMultiplicity k (six S Y) (fun u => Subfactor.HaagerupGram.evenMatrix (Fin 3) u v)
      (six S Y v ⊗ G) := by
  have hT := h.prop_six hK
  have hS := hK.toIsSchurClass
  have single := fun u : Fin 3 ⊕ Fin 3 => ObjectProperty.HasMultiplicity.single (k := k) hT u
  rcases v with g | g
  · have hn : (fun u => Subfactor.HaagerupGram.evenMatrix (Fin 3) u (Sum.inl g)) =
        Pi.single (Sum.inl g) 1 + Pi.single (Sum.inr g) 1 := by
      funext u
      revert g u
      decide
    rw [hn]
    obtain ⟨e⟩ := h.pow3_tensor_gen g
    exact ((single (Sum.inl g)).biprod hS (single (Sum.inr g))).of_iso hS e.symm
  · have hn : (fun u => Subfactor.HaagerupGram.evenMatrix (Fin 3) u (Sum.inr g)) =
        Pi.single (Sum.inr g) 1 + ((Pi.single (Sum.inl g) 1 + Pi.single (Sum.inr g) 1) +
          (Pi.single (Sum.inr (g + 1)) 1 + Pi.single (Sum.inr (g + 2)) 1)) := by
      funext u
      revert g u
      decide
    rw [hn]
    obtain ⟨e⟩ := h.pow3_tensor_tensor_gen g
    exact ((single (Sum.inr g)).biprod hS
      (((single (Sum.inl g)).biprod hS (single (Sum.inr g))).biprod hS
        ((single (Sum.inr (g + 1))).biprod hS (single (Sum.inr (g + 2)))))).of_iso hS e.symm

omit [MonoidalLinear k C] in
/-- `G ⊗ B v` is the direct sum of the six objects with the multiplicities of column `v` of
`leftMatrix`. -/
theorem hasMultiplicity_gen_tensor (v : Fin 3 ⊕ Fin 3) :
    K.HasMultiplicity k (six S Y) (fun u => leftMatrix u v) (G ⊗ six S Y v) := by
  have hT := h.prop_six hK
  have hS := hK.toIsSchurClass
  have single := fun u : Fin 3 ⊕ Fin 3 => ObjectProperty.HasMultiplicity.single (k := k) hT u
  rcases v with g | g
  · have hn : (fun u => leftMatrix u (Sum.inl g)) =
        Pi.single (Sum.inl g) 1 + Pi.single (Sum.inr (-g)) 1 := by
      funext u
      revert g u
      decide
    rw [hn]
    obtain ⟨e⟩ := h.gen_tensor_pow3 g
    exact ((single (Sum.inl g)).biprod hS (single (Sum.inr (-g)))).of_iso hS e.symm
  · have hn : (fun u => leftMatrix u (Sum.inr g)) =
        Pi.single (Sum.inr g) 1 + ((Pi.single (Sum.inl (-g)) 1 + Pi.single (Sum.inr (-g)) 1) +
          (Pi.single (Sum.inr (1 - g)) 1 + Pi.single (Sum.inr (2 - g)) 1)) := by
      funext u
      revert g u
      decide
    rw [hn]
    obtain ⟨e⟩ := h.gen_tensor_pow3_tensor g
    exact ((single (Sum.inr g)).biprod hS
      (((single (Sum.inl (-g))).biprod hS (single (Sum.inr (-g)))).biprod hS
        ((single (Sum.inr (1 - g))).biprod hS (single (Sum.inr (2 - g)))))).of_iso hS e.symm

/-- **The six objects are simple and pairwise non-isomorphic**, in terms of dimensions. -/
theorem finrank_six_hom_six (h5 : IsEmpty (S ≅ 𝟙_ C)) (u v : Fin 3 ⊕ Fin 3) :
    finrank k (six S Y u ⟶ six S Y v) = if u = v then 1 else 0 := by
  have hT := h.prop_six hK
  have hS := hK.toIsSchurClass
  let Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℕ :=
    Matrix.of fun u v => finrank k (six S Y u ⟶ six S Y v)
  have hΓ : ∀ u v, Γ u v = Γ v u := fun u v => hS.finrank_comm (hT u) (hT v)
  have hQ : ∀ u v : Fin 3 ⊕ Fin 3, Subfactor.HaagerupGram.evenMatrix (Fin 3) u v =
      Subfactor.HaagerupGram.evenMatrix (Fin 3) v u := by
    rintro (i | i) (j | j) <;>
      simp [Subfactor.HaagerupGram.evenMatrix_inl_inl, Subfactor.HaagerupGram.evenMatrix_inl_inr,
        Subfactor.HaagerupGram.evenMatrix_inr_inl, Subfactor.HaagerupGram.evenMatrix_inr_inr,
        eq_comm]
  -- the entries of `Γ * Q` count the morphisms from `B v ⊗ G` to `B u`
  have key : ∀ u v, finrank k (six S Y v ⊗ G ⟶ six S Y u) =
      ∑ w, Γ u w * Subfactor.HaagerupGram.evenMatrix (Fin 3) w v := by
    intro u v
    rw [(h.hasMultiplicity_tensor_gen hK v).2 _ (hT u)]
    exact Finset.sum_congr rfl fun w _ => by rw [hΓ u w, mul_comm]; rfl
  have hcomm : Γ * Subfactor.HaagerupGram.evenMatrix (Fin 3) =
      Subfactor.HaagerupGram.evenMatrix (Fin 3) * Γ := by
    ext u v
    rw [Matrix.mul_apply, Matrix.mul_apply, ← key u v, hK.finrank_tensorRight (hT v) (hT u),
      hS.finrank_comm (hT v) (hK.prop_tensor (hT u) hK.prop_gen), key v u]
    exact Finset.sum_congr rfl fun w _ => by rw [hΓ v w, hQ w u, mul_comm]
  have h1 : Γ = 1 := by
    refine Subfactor.HaagerupGram.gram_eq_one Γ (fun i => ?_) hcomm 0 fun w => ?_
    · exact (h.finrank_pow3_hom_pow3 hK h5 i i).trans (if_pos rfl) |>.ge
    · rcases w with a | a
      · refine (h.finrank_pow3_hom_pow3 hK h5 a 0).trans ?_
        simp
      · refine (hS.finrank_comm (hT (Sum.inr a)) (hT (Sum.inl 0))).trans ?_
        refine (h.finrank_pow3_hom_pow3_tensor 0 a).trans ?_
        rw [h.finrank_unit_hom_eq_zero hK h5]
        simp
  have h2 := congrFun (congrFun h1 u) v
  rwa [Matrix.one_apply] at h2

end Rules

end CategoryTheory.HaagerupCount
