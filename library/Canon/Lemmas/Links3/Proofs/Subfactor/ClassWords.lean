import Canon.CategoryTheory.Abelian.CompositionMultiplicity
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.CategoryWords
import Canon.Lemmas.Semisimple.PieriRecursion
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Canon.Lemmas.TensorCat.FiniteLength

/-!
# Dual classes and multiplicities in a semisimple tensor category

The proof of the relation between the two factors of a composite subfactor works with the
isomorphism classes of simple objects of a semisimple tensor category over `ℂ`, which may have
infinitely many of them. It uses its own dual class of a class, `FarTopology.Subfactor.dualClass`,
and its own list of the multiplicities of the classes in an object,
`FarTopology.Subfactor.classVec`.

* `dualClass_eq_iff`, `dualClass_eq_dual`: the dual class of `a` is the one class whose
  representative is a right dual of that of `a`, and in a fusion category, where the official dual
  class `TensorCat.SimpleClass.dual` is defined, the two are equal.
* `classVec_eq_compositionMultiplicity`: the multiplicity of a class `a` in an object `X` is the
  official multiplicity `[X : a]`, the number of quotients in a Jordan–Hölder series of `X` that are
  isomorphic to the representative of `a`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

namespace Published3.Links.ClassWords

section Dual

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- In a tensor category the dual class of `a` is the only class `b` whose representative is a
right dual of the representative of `a`. -/
theorem dualClass_eq_iff [IsTensor ℂ C] (a b : SimpleClass C) :
    FarTopology.Subfactor.dualClass a = b ↔ Nonempty (ExactPairing a.out b.out) := by
  refine ⟨fun h => h ▸ FarTopology.Subfactor.dualClass_spec a, fun ⟨p⟩ => ?_⟩
  obtain ⟨q⟩ := FarTopology.Subfactor.dualClass_spec a
  exact SimpleClass.eq_of_nonempty_out_iso ⟨rightDualIso q p⟩

/-- **Dual classes.** In a fusion category over `ℂ` the dual class of the proof is the official
dual class. -/
theorem dualClass_eq_dual [IsFusion ℂ C] (a : SimpleClass C) :
    FarTopology.Subfactor.dualClass a = SimpleClass.dual ℂ a := by
  have h := FarTopology.Subfactor.exists_dualClass a
  rw [dualClass_eq_iff, SimpleClass.dual, dif_pos h]
  exact h.choose_spec

end Dual

section Multiplicity

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [IsLocallyFinite ℂ C]
  [IsSemisimple C]

/-- **Multiplicities.** In a semisimple locally finite abelian category over `ℂ` the multiplicity
of a class `a` of simple objects in an object `X` that the proof uses is the official multiplicity
in `X` of the representative of `a`. -/
theorem classVec_eq_compositionMultiplicity (X : C) (a : SimpleClass C) :
    FarTopology.Subfactor.classVec X a = Abelian.compositionMultiplicity X a.out := by
  classical
  have hfin : ∀ Y Z : C, Module.Finite ℂ (Y ⟶ Z) := IsLocallyFinite.finite_hom
  let m : C → ℕ := fun Y => FarTopology.Subfactor.classVec Y a
  have hm : ∀ Y, m Y = Module.finrank ℂ (a.out ⟶ Y) :=
    fun Y => FarTopology.Subfactor.classVec_apply Y a
  have hzero : ∀ Y : C, IsZero Y → m Y = 0 := fun Y hY => by
    have : Subsingleton (a.out ⟶ Y) := ⟨fun f g => hY.eq_of_tgt f g⟩
    rw [hm, Module.finrank_zero_of_subsingleton]
  have hadd : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃ :=
    Semisimple.map_shortExact_of_map_biprod IsSemisimple.isSemisimpleObject m
      (fun Y Z ⟨e⟩ => by simp only [m, FarTopology.Subfactor.classVec_congr e]) fun Y Z => by
        rw [hm, hm, hm, Semisimple.finrank_hom_of_binary biprod.inl biprod.fst biprod.inr biprod.snd
          (by simp) (by simp) (by simp) (by simp) (by simp)]
  have hsimple : ∀ S : C, Simple S → m S = Abelian.isoIndicator a.out S := fun S hS => by
    simp only [m, FarTopology.Subfactor.classVec_simple, Finsupp.single_apply,
      Abelian.isoIndicator, ← SimpleClass.mk_eq_mk_iff, SimpleClass.mk_out]
  exact Abelian.eq_of_additive_of_compositionValue a.out m hzero hadd hsimple
    (Abelian.compositionValue_compositionMultiplicity (Abelian.exists_isJordanHolderSeries_iff.2
      ((hasFiniteLength_iff_exists_compositionValue _ X).1
        (IsLocallyFinite.hasFiniteLength (k := ℂ) X))) a.out)

end Multiplicity

end Published3.Links.ClassWords
