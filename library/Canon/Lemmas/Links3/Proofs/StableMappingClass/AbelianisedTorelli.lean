import Canon.Lemmas.Links3.Surface.BoundaryAut
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Additivity
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# The abelianised Torelli group of a surface with one boundary circle

The proofs on the abelianisation of the Torelli group of a surface of genus `g` with one boundary
circle work with automorphisms of the free group on `a i`, `b i` that fix the product of the
commutators `⁅a i, b i⁆` and all sums of exponents. These automorphisms form the official group
`Published3.BoundaryAut.torelli g`, in which the generators are the pairs `(i, 0)` and `(i, 1)`.

## Main results

* `exists_abEquiv`: the isomorphism of the abelianised groups.
-/

open StableMappingClass
open Surface (surfaceRelator)
open Surface.Johnson (expo wordStabilizer)
open StableMappingClass.Johnson (wordTorelli mem_wordTorelli_iff)
open scoped commutatorElement

noncomputable section

namespace Published3.Links.AbelianisedTorelli

/-- Two elements of a free group have the same class in the abelianisation exactly when they have
the same sums of exponents. -/
theorem of_eq_of_iff {X : Type*} (x y : FreeGroup X) :
    Abelianization.of x = Abelianization.of y ↔
      FreeGroup.exponentVector X x = FreeGroup.exponentVector X y := by
  let e : Additive (Abelianization (FreeGroup X)) →+ (X →₀ ℤ) :=
    (FreeAbelianGroup.equivFinsupp X).toAddMonoidHom
  have he : Function.Injective e := (FreeAbelianGroup.equivFinsupp X).injective
  have h : FreeGroup.exponentVector X =
      (AddMonoidHom.toMultiplicativeRight e).comp Abelianization.of := by
    refine FreeGroup.ext_hom _ _ fun z => ?_
    rw [FreeGroup.exponentVector, FreeGroup.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (FreeAbelianGroup.toFinsupp_of z).symm
  rw [h]
  exact ⟨fun h => congrArg (AddMonoidHom.toMultiplicativeRight e) h, fun h => he h⟩

variable (g : ℕ)

/-- The generators `a i` and `b i` as the official generators `(i, 0)` and `(i, 1)`. -/
def generators : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (·, 0) (·, 1)
  invFun x := if x.2 = 0 then .inl x.1 else .inr x.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, s⟩
    fin_cases s <;> simp

/-- The two descriptions of the fundamental group. -/
def rename : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g × Fin 2) :=
  FreeGroup.freeGroupCongr (generators g)

theorem rename_surfaceRelator :
    rename g (surfaceRelator g) = FreeGroup.mk (FlatConnection.surfaceWord g) := by
  rw [mk_surfaceWord, surfaceRelator, map_list_prod, List.map_ofFn]
  rfl

variable {g} in
/-- An automorphism fixes the boundary word and all sums of exponents exactly when it is in the
official Torelli group. -/
theorem congr_mem_torelli_iff (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) :
    MulAut.congr (rename g) α ∈ BoundaryAut.torelli g ↔ α ∈ wordTorelli g := by
  have hα (x : FreeGroup (Fin g ⊕ Fin g)) :
      MulAut.congr (rename g) α (rename g x) = rename g (α x) := by simp
  have hr : rename g (surfaceRelator g) = _ := rename_surfaceRelator g
  rw [mem_wordTorelli_iff]
  refine and_congr ?_ ?_
  · rw [BoundaryAut, MulAction.mem_stabilizer_iff, MulAut.smul_def, ← hr, hα,
      EmbeddingLike.apply_eq_iff_eq]
  · rw [(rename g).surjective.forall]
    refine forall_congr' fun x => ?_
    rw [hα, ← abelianizationCongr_of (rename g), ← abelianizationCongr_of (rename g),
      EmbeddingLike.apply_eq_iff_eq, of_eq_of_iff]
    exact Multiplicative.toAdd.injective.eq_iff.symm

/-- The Torelli group of the proofs is isomorphic to the official one, by renaming the
generators. -/
def kernelEquiv : Torelli.kernel g ≃* BoundaryAut.torelli g where
  toFun α := ⟨MulAut.congr (rename g) α.1.1,
    (congr_mem_torelli_iff _).2 (Torelli.mem_kernel_iff.1 α.2)⟩
  invFun β := Torelli.toKernel (α := (MulAut.congr (rename g)).symm β.1) <|
    (congr_mem_torelli_iff _).1 <| by rw [MulEquiv.apply_symm_apply]; exact β.2
  left_inv α := Subtype.ext (Subtype.ext ((MulAut.congr (rename g)).symm_apply_apply _))
  right_inv β := Subtype.ext ((MulAut.congr (rename g)).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul (MulAut.congr (rename g)) _ _)

/-- **The abelianised Torelli group** of the proofs is isomorphic to the abelianisation of the
official Torelli group, by renaming the generators. -/
theorem exists_abEquiv : ∃ e : Torelli.Ab g ≃* Abelianization (BoundaryAut.torelli g),
    ∀ (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) (h : α ∈ wordTorelli g),
      e (Torelli.cls h) = Abelianization.of ⟨MulAut.congr (rename g) α,
        (congr_mem_torelli_iff α).2 h⟩ :=
  ⟨(kernelEquiv g).abelianizationCongr, fun _ _ => abelianizationCongr_of _ _⟩

end Published3.Links.AbelianisedTorelli
