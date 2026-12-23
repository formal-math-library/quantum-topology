import Canon.Analysis.CStarAlgebra.MinTensorMap
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorIsometry
import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Restricting a comultiplication to a C*-subalgebra

A `*`-homomorphism `Δ : A → A ⊗ A` that maps generators of a C*-subalgebra `S` to `S ⊗ S` restricts
to `S → S ⊗ S`, because the minimal tensor square of `S` embeds in that of `A`. Invertibility of a
matrix over `S` may be tested over `A`.

## Main results

* `SharedLemmas.isUnit_of_map_subtype`: invertible matrices over a C*-subalgebra.
* `SharedLemmas.mapSquare_injective`: the embedding of the tensor squares.
* `SharedLemmas.exists_comul_restrict`: the restriction.
-/

noncomputable section

open CStarMinTensor
open scoped ComplexOrder

universe u

namespace SharedLemmas

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- A matrix over a C*-subalgebra is invertible when it is invertible over the whole algebra. -/
theorem isUnit_of_map_subtype (S : StarSubalgebra ℂ A) [hS : IsClosed (S : Set A)] {n : Type*}
    [Fintype n] [DecidableEq n] {x : Matrix n n S} (hx : IsUnit (x.map S.subtype)) : IsUnit x := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let T : StarSubalgebra ℂ (CStarMatrix n n A) :=
    { carrier := {y | ∀ i j, y i j ∈ S}
      mul_mem' := fun {a b} ha hb i j => sum_mem (t := Finset.univ) (f := fun k => a i k * b k j)
        fun k _ => mul_mem (ha i k) (hb k j)
      add_mem' := fun ha hb i j => add_mem (ha i j) (hb i j)
      algebraMap_mem' := fun r i j => by
        change (algebraMap ℂ (Matrix n n A) r) i j ∈ S
        rw [Matrix.algebraMap_matrix_apply]
        split_ifs
        exacts [algebraMap_mem S r, zero_mem S]
      star_mem' := fun ha i j => star_mem (ha j i) }
  have hT : IsClosed (T : Set (CStarMatrix n n A)) := by
    have : (T : Set (CStarMatrix n n A)) = ⋂ i, ⋂ j, {y | y i j ∈ (S : Set A)} := by
      ext y; simp [T]; rfl
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      hS.preimage (f := fun y : Matrix n n A => y i j) (by fun_prop)
  obtain ⟨⟨y, hy⟩, h₁, h₂⟩ := isUnit_iff_exists.1
    ((T.coe_isUnit (a := ⟨x.map S.subtype, fun i j => (x i j).2⟩)).1 hx)
  have key : ∀ i j, ((1 : Matrix n n S) i j : A) = (1 : Matrix n n A) i j := fun i j => by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  refine isUnit_iff_exists.2 ⟨Matrix.of fun i j => ⟨y i j, hy i j⟩, ?_, ?_⟩ <;> ext i j
  · exact (AddSubmonoidClass.coe_finsetSum _ _).trans
      ((congrFun (congrFun (congrArg Subtype.val h₁) i) j).trans (key i j).symm)
  · exact (AddSubmonoidClass.coe_finsetSum _ _).trans
      ((congrFun (congrFun (congrArg Subtype.val h₂) i) j).trans (key i j).symm)

/-- The flip of a minimal tensor product is isometric. -/
theorem norm_swap (x : CStarMinTensor A B) : ‖swap A B x‖ = ‖x‖ := by
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le (swap A B) x) ?_
  have h : (swapCLM (A := B) (B := A)).comp (swapCLM (A := A) (B := B)) =
      ContinuousLinearMap.id ℂ _ := clm_ext fun a b => by
    simp [swapCLM_apply, swap_tmul]
  conv_lhs => rw [← ContinuousLinearMap.id_apply (R₁ := ℂ) (x := x), ← h]
  exact NonUnitalStarAlgHom.norm_apply_le (swap B A) _

/-- An isometric `ι` gives an isometric `id ⊗ ι`. -/
theorem norm_le_norm_mapRight (C : Type u) [CStarAlgebra C] {ι : B →⋆ₐ[ℂ] A}
    (hι : ∀ b, ‖ι b‖ = ‖b‖) (x : CStarMinTensor C B) : ‖x‖ ≤ ‖mapRight C ι x‖ := by
  refine denseRange_ofAlgTensor.induction_on (p := fun x => ‖x‖ ≤ ‖mapRight C ι x‖) x
    (isClosed_le continuous_norm (continuous_mapRight C ι).norm) fun y => ?_
  have h := norm_ofAlgTensor_le_map (C := C) ι hι (Algebra.TensorProduct.comm ℂ C B y)
  rw [← norm_swap, ← norm_swap (mapRight C ι _)]
  refine Eq.trans_le ?_ (h.trans_eq ?_)
  · exact congrArg norm ((CStarSeminorm.spatial C B).extend_toCompletion _ _ y)
  · rw [show mapRight C ι (ofAlgTensor C B y) = algMapRight C ι y from
      (CStarSeminorm.spatial C B).extend_toCompletion _ _ y]
    refine congrArg norm (Eq.trans ?_ ((CStarSeminorm.spatial C A).extend_toCompletion _ _
      (Algebra.TensorProduct.map (AlgHom.id ℂ C) ι.toAlgHom y)).symm)
    exact congrArg (ofAlgTensor A C)
      (Algebra.TensorProduct.comm_comp_map_apply (AlgHom.id ℂ C) ι.toAlgHom y).symm

/-- The `*`-homomorphism `ι ⊗ ι` of minimal tensor squares. -/
def mapSquare (ι : B →⋆ₐ[ℂ] A) : CStarMinTensor B B →⋆ₐ[ℂ] CStarMinTensor A A :=
  (mapRight A ι).comp ((swap B A).comp ((mapRight B ι).comp (swap B B)))

/-- The value of `ι ⊗ ι` at an elementary tensor. -/
theorem mapSquare_tmul (ι : B →⋆ₐ[ℂ] A) (a b : B) :
    mapSquare ι (tmul a b) = tmul (ι a) (ι b) := by
  simp [mapSquare, swap_tmul, mapRight_tmul]

/-- An isometric `ι` gives an injective `ι ⊗ ι`. -/
theorem mapSquare_injective {ι : B →⋆ₐ[ℂ] A} (hι : ∀ b, ‖ι b‖ = ‖b‖) :
    Function.Injective (mapSquare ι) := by
  refine (injective_iff_map_eq_zero (mapSquare ι)).2 fun x hx => norm_le_zero_iff.1 ?_
  rw [← norm_swap]
  refine (norm_le_norm_mapRight B hι _).trans ?_
  rw [← norm_swap]
  exact (norm_le_norm_mapRight A hι _).trans_eq ((congrArg norm hx).trans norm_zero)

/-- A comultiplication restricts to a C*-subalgebra `S` when it maps generators of `S` to
`S ⊗ S`. -/
theorem exists_comul_restrict (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (S : StarSubalgebra ℂ A)
    [hS : IsClosed (S : Set A)] {s : Set A} (hs : S ≤ (StarAlgebra.adjoin ℂ s).topologicalClosure)
    (h : ∀ a ∈ s, Δ a ∈ (mapSquare S.subtype).range) :
    ∃ Δ' : S →⋆ₐ[ℂ] CStarMinTensor S S, ∀ a, mapSquare S.subtype (Δ' a) = Δ a := by
  have hi := mapSquare_injective (ι := S.subtype) fun _ => rfl
  have hR : IsClosed ((mapSquare S.subtype).range : Set (CStarMinTensor A A)) :=
    (NonUnitalStarAlgHom.isometry _ hi).isClosedEmbedding.isClosed_range
  have hΔ : Continuous Δ := AddMonoidHomClass.continuous_of_bound Δ 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le Δ x
  have hle : S ≤ (mapSquare S.subtype).range.comap Δ := hs.trans
    (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le h) (hR.preimage hΔ))
  exact ⟨(StarAlgEquiv.ofInjective _ hi).symm.toStarAlgHom.comp
    ((Δ.comp S.subtype).codRestrict _ fun a => hle a.2), fun a =>
      congrArg Subtype.val ((StarAlgEquiv.ofInjective _ hi).apply_symm_apply _)⟩

end SharedLemmas
