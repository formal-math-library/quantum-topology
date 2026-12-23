import Canon.Other.Proofs.Category.CompositionFactors
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Biproduct
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Data.Fintype.Card

/-!
# Objects of semisimple abelian categories have finite length

A finite direct sum of simple objects has a composition series, and the length of such a series
grows strictly along proper subobjects. Hence every object of a semisimple abelian category is
artinian and noetherian.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- A finite direct sum of simple objects has a composition series. -/
theorem exists_hasCompositionFactors_biproduct {J : Type} [Fintype J] (f : J → C)
    [∀ j, Simple (f j)] : ∃ l, HasCompositionFactors l (⨁ f) := by
  classical
  induction hn : Fintype.card J generalizing J with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    exact ⟨[], (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j => isEmptyElim j)⟩
  | succ n ih =>
    obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨l, hl⟩ := @ih {i // i ≠ j} _ (Subtype.restrict (fun i => i ≠ j) f)
      (fun i => inferInstanceAs (Simple (f i.1))) (by simp [Fintype.card_subtype_compl, hn])
    exact ⟨_, HasCompositionFactors.cons_of_epi (biproduct.π f j)
      (hl.of_iso (kernelBiproductπIso f j).symm)⟩

variable [IsSemisimpleCategory C]

/-- Every object of a semisimple abelian category has a composition series. -/
theorem exists_hasCompositionFactors_of_semisimple (X : C) :
    ∃ l, HasCompositionFactors l X := by
  obtain ⟨n, f, hf, ⟨e⟩⟩ :=
    isSemisimpleObject_iff.mp (IsSemisimpleCategory.isSemisimpleObject X)
  obtain ⟨l, hl⟩ := exists_hasCompositionFactors_biproduct f
  exact ⟨l, hl.of_iso e.symm⟩

/-- The length of a composition series of a subobject grows strictly with the subobject. -/
theorem strictMono_length_compositionSeries (X : C) :
    StrictMono fun S : Subobject X =>
      (exists_hasCompositionFactors_of_semisimple (S : C)).choose.length := fun S T h => by
  have hspec := fun Z : C => (exists_hasCompositionFactors_of_semisimple Z).choose_spec
  let i := S.ofLE T h.le
  let p := cokernel.π i
  have hS : HasCompositionFactors (exists_hasCompositionFactors_of_semisimple (S : C)).choose
      (kernel p) :=
    (hspec _).of_iso ((Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)
      ).conePointUniqueUpToIso (limit.isLimit (parallelPair p 0)))
  have hl := (hspec (T : C)).perm (HasCompositionFactors.append p hS (hspec (cokernel i)))
  have hne : (exists_hasCompositionFactors_of_semisimple (cokernel i)).choose ≠ [] := fun h0 => by
    have hz : HasCompositionFactors [] (cokernel i) := h0 ▸ hspec _
    have : Epi i := Abelian.epi_of_cokernel_π_eq_zero _ (hz.eq_of_tgt _ _)
    have : IsIso i := isIso_of_mono_of_epi i
    exact h.ne (Subobject.eq_of_comm (asIso i) (Subobject.ofLE_arrow h.le))
  have := hl.length_eq
  rw [List.length_append] at this
  have := List.length_pos_iff.mpr hne
  dsimp only
  omega

/-- Objects of a semisimple abelian category are artinian. -/
instance isArtinianObject_of_semisimple (X : C) : IsArtinianObject X :=
  ⟨(strictMono_length_compositionSeries X).wellFoundedLT⟩

/-- Objects of a semisimple abelian category are noetherian. -/
instance isNoetherianObject_of_semisimple (X : C) : IsNoetherianObject X := by
  have hm := strictMono_length_compositionSeries X
  refine ⟨StrictAnti.wellFoundedGT (f := fun S : Subobject X =>
    (exists_hasCompositionFactors_of_semisimple ((⊤ : Subobject X) : C)).choose.length -
      (exists_hasCompositionFactors_of_semisimple (S : C)).choose.length) ?_⟩
  intro S T h
  exact Nat.sub_lt_sub_left ((hm h).trans_le (hm.monotone le_top)) (hm h)

end Canon
