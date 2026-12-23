import Canon.Lemmas.KazhdanWenzl.PathRetract
import Canon.Lemmas.KazhdanWenzl.AlcoveRegular
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux
import Canon.Lemmas.KazhdanWenzl.WordPathSwap
import Canon.Lemmas.VerlindeSL.AlcoveIdem

/-!
# Paths to one alcove diagram cut out isomorphic summands of the words

Let `q ^ 2` have order `l > n ≥ 2`. The idempotents on the comodule of words of `O_q(SL_n)` of
two paths of alcove diagrams with the same end have isomorphic images: each is a retract of the
other inside the comodule (`VerlindeSL.exists_pathIdem_pathStd_comp_eq`). Two paths that differ
in their last but one diagram are related by the swap of the last two entries of their
tableaux, for which the generator of the Hecke algebra carries one idempotent to the other and
back with a non-zero factor; paths with a common last step are handled by
`KazhdanWenzl.PieriPath.exists_mul_eq_self`, because the idempotent of a path followed by a step
is the idempotent of the path times a polynomial in the last Jucys–Murphy element, which
commutes with all endomorphisms of the shorter words.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial CategoryTheory QuantumGroup
  KazhdanWenzl

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- The idempotent of a path of alcove diagrams followed by one more step is the idempotent of
the path, tensored with the vector comodule, composed with the action of a polynomial in the
last Jucys–Murphy element that depends only on the last step. -/
theorem pathIdem_pathStd_succ {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)}
    (h : Alc.edge n l m μ ν) (s : PieriPath (Alc.edge n l) m μ) :
    OqSL.pathIdem q n (m + 1) (Alc.pathStd n l (μ := ν) ⟨⟨μ, h⟩, s⟩) =
      OqSL.heckeEnd q n (m + 1) (aeval (OqSL.pathJm q (m + 1) m)
          (lagPoly (q ^ 2) n μ.1.1
            (((newCell (Alc.covBy_of_edge h)).2 : ℤ) - (newCell (Alc.covBy_of_edge h)).1))) ≫
        wordWhisker q n m (OqSL.pathIdem q n m (Alc.pathStd n l s)) := by
  have e1 : (Alc.pathStd n l (μ := ν) ⟨⟨μ, h⟩, s⟩).content (Fin.last m) =
      ((newCell (Alc.covBy_of_edge h)).2 : ℤ) - (newCell (Alc.covBy_of_edge h)).1 := by
    rw [Std.content, Alc.pathStd_box_last]
  rw [OqSL.pathIdem, OqSL.pathElt_succ, map_mul, heckeEnd_incl_eq_wordWhisker,
    Alc.trunc_pathStd, Alc.shape_pathStd, e1, End.mul_def]
  rfl

/-- **Paths to one alcove diagram cut out isomorphic summands.** Let `q ^ 2` have order
`l > n ≥ 2`. For two paths `s`, `s'` of alcove diagrams with the same end, the image of the
idempotent of `s` on the comodule of words is a retract of the image of the idempotent of `s'`:
`p_s ≫ u ≫ p_s' ≫ u' ≫ p_s = p_s` for suitable endomorphisms `u`, `u'` of the comodule. -/
theorem exists_pathIdem_pathStd_comp_eq (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (m : ℕ) (μ : Alc n l m) (s s' : PieriPath (Alc.edge n l) m μ) :
    ∃ u u' : End (OqSL.wordComodule q n m),
      OqSL.pathIdem q n m (Alc.pathStd n l s) ≫ u ≫ OqSL.pathIdem q n m (Alc.pathStd n l s') ≫
          u' ≫ OqSL.pathIdem q n m (Alc.pathStd n l s) =
        OqSL.pathIdem q n m (Alc.pathStd n l s) := by
  have hn0 : n ≠ 0 := by omega
  have hq : (q : ℂ) ^ 2 ≠ 1 := by
    intro h1
    have h2 : q ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one])
    rw [h2, orderOf_one] at hl
    omega
  have hreg : ∀ {m : ℕ} {μ : Alc n l m} (s : PieriPath (Alc.edge n l) m μ),
      IsRegular (q ^ 2) n (Alc.pathStd n l s) := fun s => Alc.isRegular_pathStd hl hnl.le s
  have : Subsingleton (Alc n l 0) := ⟨fun μ μ' => Alc.ext
    ((eq_bot_of_card_eq_zero μ.1.2.1).trans (eq_bot_of_card_eq_zero μ'.1.2.1).symm)⟩
  obtain ⟨u, u', hu⟩ := PieriPath.exists_mul_eq_self
    (A := fun m => End (OqSL.wordComodule q n m))
    (fun m => MonoidHomClass.toMonoidHom (wordWhisker q n m))
    (fun m (μ : Alc n l m) s => OqSL.pathIdem q n m (Alc.pathStd n l s))
    (Alc.nonempty_pieriPath n l hn hnl)
    (fun m μ₁ μ₂ ν h₁ h₂ hne => Alc.exists_edge_edge_of_ne h₁ h₂ hne)
    (fun m μ s => OqSL.pathIdem_comp_self q n (hreg s))
    (fun m μ ν h => ⟨_, fun a => (wordWhisker_comp_heckeEnd_aeval_pathJm hn0 hq m a _).symm,
      fun s => pathIdem_pathStd_succ h s⟩)
    (fun m κ μ₁ μ₂ ν h₁ h₂ h₁' h₂' hne r => by
      obtain ⟨hd, e, hle⟩ := Alc.pathStd_swap hn hnl.le h₂ h₂' hne ⟨⟨κ, h₁⟩, r⟩ ⟨⟨κ, h₁'⟩, r⟩
        (by rw [Alc.trunc_pathStd, Alc.trunc_pathStd])
      have hS := hreg (μ := ν) ⟨⟨μ₁, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩
      have hS' := hreg (μ := ν) ⟨⟨μ₂, h₂'⟩, ⟨⟨κ, h₁'⟩, r⟩⟩
      rw [e] at hS'
      have hsw := OqSL.pathIdem_swap q n hS ⟨m, by omega⟩ (by simp) hd hS'
      rw [← e] at hsw
      set d : ℤ := (Alc.pathStd n l (μ := ν) ⟨⟨μ₁, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩).content ⟨m + 1, by omega⟩ -
        (Alc.pathStd n l (μ := ν) ⟨⟨μ₁, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩).content ⟨m, by omega⟩ with hd_def
      have hd2 : 2 ≤ |d| := hd
      have hdl : |d| ≤ (l : ℤ) - 2 := hle
      have h0 : qnum (q ^ 2) d ≠ 0 := qnum_ne_zero_of_abs_lt hl
        (by intro h0; rw [h0, abs_zero] at hd2; omega) (by omega)
      have h1 : qnum (q ^ 2) (d - 1) ≠ 0 := qnum_ne_zero_of_abs_lt hl
        (by intro h0; have : d = 1 := by omega
            rw [this] at hd2; norm_num at hd2)
        (by have := abs_sub d 1; simp only [abs_one] at this; omega)
      have h2 : qnum (q ^ 2) (d + 1) ≠ 0 := qnum_ne_zero_of_abs_lt hl
        (by intro h0; have : d = -1 := by omega
            rw [this] at hd2; norm_num at hd2)
        (by have := abs_add_le d 1; simp only [abs_one] at this; omega)
      have hγ : (q : ℂ) ^ 2 * qnum (q ^ 2) (d - 1) * qnum (q ^ 2) (d + 1) /
          qnum (q ^ 2) d ^ 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero q)) h1) h2)
          (pow_ne_zero _ h0)
      have hsw' : OqSL.pathIdem q n (m + 2) (Alc.pathStd n l (μ := ν) ⟨⟨μ₁, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩) ≫
          OqSL.heckeEnd q n (m + 2) (T _ _ ⟨m, by omega⟩) ≫
          OqSL.pathIdem q n (m + 2) (Alc.pathStd n l (μ := ν) ⟨⟨μ₂, h₂'⟩, ⟨⟨κ, h₁'⟩, r⟩⟩) ≫
          OqSL.heckeEnd q n (m + 2) (T _ _ ⟨m, by omega⟩) ≫
          OqSL.pathIdem q n (m + 2) (Alc.pathStd n l (μ := ν) ⟨⟨μ₁, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩) =
          ((q : ℂ) ^ 2 * qnum (q ^ 2) (d - 1) * qnum (q ^ 2) (d + 1) / qnum (q ^ 2) d ^ 2) •
            OqSL.pathIdem q n (m + 2) (Alc.pathStd n l (μ := ν) ⟨⟨μ₁, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩) :=
        hsw
      refine ⟨OqSL.heckeEnd q n (m + 2) (T _ _ ⟨m, by omega⟩),
        (((q : ℂ) ^ 2 * qnum (q ^ 2) (d - 1) * qnum (q ^ 2) (d + 1) / qnum (q ^ 2) d ^ 2)⁻¹ •
          𝟙 (OqSL.wordComodule q n (m + 2))) ≫
          OqSL.heckeEnd q n (m + 2) (T _ _ ⟨m, by omega⟩), ?_⟩
      simp only [End.mul_def, Linear.comp_smul, Linear.smul_comp, Category.id_comp]
      rw [hsw', smul_smul, inv_mul_cancel₀ hγ, one_smul])
    m μ s s'
  refine ⟨u', u, ?_⟩
  simpa only [End.mul_def, Category.assoc] using hu

/-- **Paths to one alcove diagram cut out isomorphic summands**, for the idempotents of the
paths: `p_s ≫ u ≫ p_s' ≫ u' ≫ p_s = p_s` for suitable endomorphisms `u`, `u'` of the comodule
of words. -/
theorem exists_alcoveIdem_iso (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s s' : PieriPath (Alc.edge n l) m μ) :
    ∃ u u' : End (OqSL.wordComodule q n m),
      alcoveIdem q n l m μ s ≫ u ≫ alcoveIdem q n l m μ s' ≫ u' ≫ alcoveIdem q n l m μ s =
        alcoveIdem q n l m μ s :=
  exists_pathIdem_pathStd_comp_eq hn hl hnl m μ s s'

end VerlindeSL
