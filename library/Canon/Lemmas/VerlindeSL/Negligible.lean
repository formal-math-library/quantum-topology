import Canon.Lemmas.VerlindeSL.JucysMurphy
import Canon.Lemmas.VerlindeSL.Braiding

/-!
# Negligible endomorphisms of comodules and tensoring words with the vector comodule

Endomorphisms of finite-dimensional comodules of `O_q(SL_n)` whose composites with all
endomorphisms have quantum trace zero, and the operation `f ↦ f ⊗ 1` on the endomorphisms of
the comodules of words.

* `VerlindeSL.IsNegligible`: the predicate; it defines a two-sided ideal of each endomorphism
  algebra, stable under conjugation by isomorphisms and under tensoring with the vector
  comodule on the right; for tilting comodules it is membership in
  `VerlindeSL.negligibleIdeal`.
* `VerlindeSL.wordWhisker`: the algebra homomorphism `f ↦ f ⊗ 1` from the endomorphisms of the
  words of length `m` to those of the words of length `m + 1`. The action of the Hecke algebra
  is compatible with it, it commutes with the action of the Jucys–Murphy element of the last
  strand, and it preserves negligible endomorphisms.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- An endomorphism `f` of a comodule is negligible when the quantum trace of `f ≫ g` vanishes
for every endomorphism `g`. -/
def IsNegligible {X : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ X) : Prop :=
  ∀ g : X ⟶ X, quantumTraceB X (f ≫ g) = 0

namespace IsNegligible

variable {X : FDComod ℂ (OqSL ℂ q n).1} {f g : X ⟶ X}

theorem comp_right (hf : IsNegligible f) (g : X ⟶ X) : IsNegligible (f ≫ g) := fun h => by
  rw [Category.assoc]
  exact hf (g ≫ h)

theorem comp_left (hf : IsNegligible f) (g : X ⟶ X) : IsNegligible (g ≫ f) := fun h => by
  rw [Category.assoc, quantumTrace_comp_comm, Category.assoc]
  exact hf (h ≫ g)

theorem add (hf : IsNegligible f) (hg : IsNegligible g) : IsNegligible (f + g) := fun h => by
  rw [Preadditive.add_comp, map_add, hf h, hg h, add_zero]

theorem smul (hf : IsNegligible f) (c : ℂ) : IsNegligible (c • f) := fun h => by
  rw [Linear.smul_comp, map_smul, hf h, smul_zero]

theorem neg (hf : IsNegligible f) : IsNegligible (-f) := fun h => by
  rw [Preadditive.neg_comp, map_neg, hf h, neg_zero]

theorem sub (hf : IsNegligible f) (hg : IsNegligible g) : IsNegligible (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end IsNegligible

/-- The zero endomorphism is negligible. -/
theorem isNegligible_zero (X : FDComod ℂ (OqSL ℂ q n).1) : IsNegligible (0 : X ⟶ X) := fun h => by
  rw [Limits.zero_comp, map_zero]

/-- Conjugation by an isomorphism of comodules preserves and reflects negligible
endomorphisms. -/
theorem isNegligible_conj_iff {X Y : FDComod ℂ (OqSL ℂ q n).1} (e : X ≅ Y) (f : X ⟶ X) :
    IsNegligible (e.inv ≫ f ≫ e.hom) ↔ IsNegligible f := by
  constructor
  · intro hf g
    have h := hf (e.inv ≫ g ≫ e.hom)
    have e1 : (e.inv ≫ f ≫ e.hom) ≫ e.inv ≫ g ≫ e.hom = e.inv ≫ ((f ≫ g) ≫ e.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [e1, quantumTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h
  · intro hf g
    have h := hf (e.hom ≫ g ≫ e.inv)
    have e1 : (e.inv ≫ f ≫ e.hom) ≫ g = e.inv ≫ (f ≫ e.hom ≫ g) := by
      simp only [Category.assoc]
    rw [e1, quantumTrace_comp_comm]
    simpa only [Category.assoc] using h

/-- Tensoring with the vector comodule on the right preserves negligible endomorphisms. -/
theorem IsNegligible.whiskerRight {X : FDComod ℂ (OqSL ℂ q n).1} {f : X ⟶ X}
    (hf : IsNegligible f) : IsNegligible (f ▷ OqSL.vectorComodule q n) :=
  fun g => (hasRightPartialTrace (OqSL.vectorComodule q n)).trace_eq_zero hf g

/-! ### Tensoring words with the vector comodule -/

variable (q n)

/-- The endomorphism `f ⊗ 1` of the comodule of words of length `m + 1`, for an endomorphism `f`
of the comodule of words of length `m`: the action of `f` on the first `m` letters. -/
noncomputable def wordWhisker (m : ℕ) :
    End (OqSL.wordComodule q n m) →ₐ[ℂ] End (OqSL.wordComodule q n (m + 1)) :=
  (KazhdanWenzl.endConjAlgEquiv ℂ (OqSL.wordSuccIso q n m).symm).toAlgHom.comp
    (KazhdanWenzl.whiskerRightAlgHom ℂ (OqSL.wordComodule q n m) (OqSL.vectorComodule q n))

variable {q n}

theorem wordWhisker_apply (m : ℕ) (f : End (OqSL.wordComodule q n m)) :
    wordWhisker q n m f = (OqSL.wordSuccIso q n m).hom ≫ f ▷ OqSL.vectorComodule q n ≫
      (OqSL.wordSuccIso q n m).inv :=
  KazhdanWenzl.endConjAlgEquiv_apply ℂ _ _

/-- The action of the Hecke algebra on `m` strands, included in the Hecke algebra on `m + 1`
strands, is its action on the first `m` letters. -/
theorem heckeEnd_incl_eq_wordWhisker (m : ℕ)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    OqSL.heckeEnd q n (m + 1) (HeckeAlgebraB.incl _ _ (Nat.le_succ m) x) =
      wordWhisker q n m (OqSL.heckeEnd q n m x) := by
  rw [wordWhisker_apply, OqSL.heckeEnd_incl]

/-- Tensoring an endomorphism of words with the vector comodule preserves negligible
endomorphisms. -/
theorem IsNegligible.wordWhisker {m : ℕ} {f : End (OqSL.wordComodule q n m)}
    (hf : IsNegligible f) : IsNegligible (wordWhisker q n m f) := by
  rw [wordWhisker_apply]
  exact (isNegligible_conj_iff (OqSL.wordSuccIso q n m).symm _).2 hf.whiskerRight

/-- The endomorphism `f ⊗ 1` of the words of length `m + 1` is the conjugate, by the
isomorphisms of the words with the tensor powers of the vector comodule, of the endomorphism
`f' ⊗ V` of the tensor power, `f'` the conjugate of `f`. -/
theorem wordWhisker_eq_conj (m : ℕ) (f : End (OqSL.wordComodule q n m)) :
    wordWhisker q n m f = (OqSL.wordLpowIso q n (m + 1)).hom ≫
      ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m).hom) ▷
        OqSL.vectorComodule q n ≫ (OqSL.wordLpowIso q n (m + 1)).inv := by
  rw [wordWhisker_apply, OqSL.wordLpowIso_succ]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc]

/-- **Jucys–Murphy elements commute with all endomorphisms of words.** For every endomorphism
`f` of the comodule of words of length `m`, the endomorphism `f ⊗ 1` of the words of length
`m + 1` commutes with the action of every element of the subalgebra of the Hecke algebra
generated by the Jucys–Murphy element of the last strand. -/
theorem wordWhisker_comp_heckeEnd_of_mem_adjoin (hn : n ≠ 0) (m : ℕ)
    (f : End (OqSL.wordComodule q n m))
    {x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)}
    (hx : x ∈ Algebra.adjoin ℂ {HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}) :
    wordWhisker q n m f ≫ OqSL.heckeEnd q n (m + 1) x =
      OqSL.heckeEnd q n (m + 1) x ≫ wordWhisker q n m f := by
  have h := whiskerRight_comp_lpowHecke_of_mem_adjoin hn
    ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m).hom) hx
  rw [OqSL.lpowHecke_apply] at h
  rw [wordWhisker_eq_conj]
  have h1 := congrArg (fun z => (OqSL.wordLpowIso q n (m + 1)).hom ≫ z ≫
    (OqSL.wordLpowIso q n (m + 1)).inv) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h1
  simp only [Category.assoc]
  exact h1

end VerlindeSL
