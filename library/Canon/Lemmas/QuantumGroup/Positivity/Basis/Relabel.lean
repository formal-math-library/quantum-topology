/-
Relabelling the index set of decomposition data.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Data
import Canon.Lemmas.QuantumGroup.GabberKac.Defs
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# Relabelling the index set

The operators of the positivity theorem are built for an index set `Fin n`.  Along a bijection
`e : J ≃ I` a Cartan datum on `I` pulls back to one on `J`
(`QuantumGroup.PositivityRoute.comapDatum`), with the same values of Lusztig's form on the
relabelled words (`QuantumGroup.PositivityRoute.form_word_relabel`), so decomposition data for the
pulled back datum give decomposition data for the original one
(`QuantumGroup.PositivityRoute.DecompositionData.relabel`).
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

universe v u w

variable {I : Type u} {J : Type w}

/-- The Cartan datum pulled back along a bijection of the index sets. -/
def comapDatum (C : CartanDatum I) (e : J ≃ I) : CartanDatum J where
  cartan a b := C.cartan (e a) (e b)
  d a := C.d (e a)
  cartan_diag a := C.cartan_diag (e a)
  cartan_nonpos a b h := C.cartan_nonpos (e a) (e b) fun he => h (e.injective he)
  d_pos a := C.d_pos (e a)
  symm a b := C.symm (e a) (e b)

variable (C : CartanDatum I) (e : J ≃ I)

/-- The values of the pairing of the pulled back datum. -/
theorem comapDatum_pairing (a b : J) :
    (comapDatum C e).pairing a b = C.pairing (e a) (e b) := rfl

/-- The relabelling of the free algebra. -/
noncomputable def relabelFree (ι : J → I) :
    FreeAlgebra (RatFunc ℚ) J →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  FreeAlgebra.lift (RatFunc ℚ) fun a => FreeAlgebra.ι (RatFunc ℚ) (ι a)

/-- The relabelling of a monomial. -/
@[simp] theorem relabelFree_word (ι : J → I) (l : List J) :
    relabelFree ι (LusztigFree.word l) = LusztigFree.word (l.map ι) := by
  induction l with
  | nil => simp [LusztigFree.word_nil]
  | cons a l ih =>
    rw [LusztigFree.word_cons, map_mul, ih, List.map_cons, LusztigFree.word_cons]
    simp [relabelFree]

/-- Relabelling along an injective map commutes with the skew derivations. -/
theorem relabelFree_der {ι : J → I} (hι : Function.Injective ι) (a : J)
    (x : FreeAlgebra (RatFunc ℚ) J) :
    relabelFree ι (LusztigFree.der (C.comap ι hι) a x) =
      LusztigFree.der C (ι a) (relabelFree ι x) := by
  classical
  induction x using LusztigFree.induction_word with
  | hw l =>
    induction l with
    | nil => simp [LusztigFree.word_nil]
    | cons b l ih =>
      have hb : relabelFree ι (FreeAlgebra.ι (RatFunc ℚ) b) = FreeAlgebra.ι (RatFunc ℚ) (ι b) := by
        simp [relabelFree]
      rw [LusztigFree.word_cons, LusztigFree.der_ι_mul, map_add, map_smul, map_mul, map_mul, ih, hb,
        LusztigFree.der_ι_mul]
      congr 1
      by_cases h : b = a
      · rw [if_pos h, if_pos (congrArg ι h)]
      · rw [if_neg h, if_neg fun he => h (hι he), map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]

/-- Lusztig's form does not depend on the names of the letters. -/
theorem form_word_relabel (l l' : List J) :
    LusztigFree.form C (LusztigFree.word (l.map e)) (LusztigFree.word (l'.map e)) =
      LusztigFree.form (comapDatum C e) (LusztigFree.word l) (LusztigFree.word l') := by
  rw [← relabelFree_word e l']
  generalize LusztigFree.word l' = x
  induction l generalizing x with
  | nil =>
    rw [List.map_nil, LusztigFree.word_nil, LusztigFree.word_nil, LusztigFree.form_one,
      LusztigFree.form_one, ← AlgHom.comp_apply]
    congr 1
    ext a
    simp [relabelFree, FreeAlgebra.algebraMapInv]
  | cons a l ih =>
    rw [List.map_cons, LusztigFree.word_cons, LusztigFree.word_cons, LusztigFree.form_ι_mul,
      LusztigFree.form_ι_mul, ← relabelFree_der C e.injective, ih]
    rfl

/-- The splittings of a relabelled word. -/
theorem splits_relabel (l : List J) :
    splits C (l.map e) = (splits (comapDatum C e) l).map
      fun s => ((s.1.1.map e, s.1.2.map e), s.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [splits_cons, List.map_cons, ih, List.map_append, List.map_map, Function.comp_def]
    rfl

variable {C e} in
/-- Decomposition data for the pulled back datum give decomposition data for the datum. -/
noncomputable def DecompositionData.relabel {P : Type v}
    (D : DecompositionData (comapDatum C e) P) : DecompositionData C P where
  mult l := D.mult (l.map e.symm)
  pairing := D.pairing
  product := D.product
  restriction := D.restriction
  mult_mem l := D.mult_mem _
  bar_mult l := D.bar_mult _
  exists_mult_ne_zero a := by
    obtain ⟨l, hl⟩ := D.exists_mult_ne_zero a
    refine ⟨l.map e, ?_⟩
    rwa [List.map_map, Equiv.symm_comp_self, List.map_id]
  one_le_constantCoeff := D.one_le_constantCoeff
  constantCoeff_eq_zero := D.constantCoeff_eq_zero
  pairing_mult l l' := by
    rw [D.pairing_mult, ← form_word_relabel, List.map_map, List.map_map, Equiv.self_comp_symm,
      List.map_id, List.map_id]
  product_mem := D.product_mem
  mult_append l l' := by rw [List.map_append, D.mult_append]
  restriction_mem := D.restriction_mem
  restriction_mult l := by
    have h := splits_relabel C e (l.map e.symm)
    rw [List.map_map, Equiv.self_comp_symm, List.map_id] at h
    rw [D.restriction_mult, h, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp [List.map_map]
  exists_mult_replicate i n := by
    obtain ⟨x, hx, hxn⟩ := D.exists_mult_replicate (e.symm i) n
    refine ⟨x, hx, ?_⟩
    rw [List.map_replicate, hxn]
    simp [comapDatum]

end PositivityRoute

end QuantumGroup
