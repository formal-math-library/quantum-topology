import Canon.Lemmas.StableHomotopy.AppendedCoordinate
import Canon.Lemmas.StableHomotopy.ReflectionSheet
import Canon.Lemmas.StableHomotopy.SuspensionToShift
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence
import Canon.Lemmas.SymmetryType.SplittingSpectra

/-!
# The positive leg of the span of a splitting is a weak equivalence

The sheet of sign `1` includes `Σ^{n+k-1} MTH_{n+k-1}` into the middle spectrum of the span, by
appending a coordinate vector, enlarging the universal bundle from `E H_{n+k-1}` to
`E (H_{n+k-1} × {±1})` and adding the sign. Each of these is a weak equivalence, and followed by
the right leg they give the unit of the loop spectrum, which is one too. So the right leg is a
weak equivalence: the middle spectrum is a model of the twist by `γ`, as (8.1) of Freed–Hopkins
needs.

## Main definitions

* `SymmetryType.Stabilization.ReflectionLift.sheet`: the inclusion of the sheet.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.weakEquivalences_sheet`
* `SymmetryType.Stabilization.ReflectionLift.borelWeakEquivalences_splitToLoopShift`
-/

open Matrix CategoryTheory StiefelThom
open scoped unitInterval

noncomputable section

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The sheet `s = 1` of the middle spectrum, with the last coordinate vector appended. -/
def sheet (k : ℕ) : T.lowerSpectrum k ⟶ (L.splitSpectrum k).toSequentialSpectrum :=
  spectrumExtend (ρ := (T.lowerRep k).toMonoidHom) (ρ' := rotation (L.splittingRep k)) true
    (by omega : m + k ≤ m + 1 + k) (φ := MonoidHom.inl (T.lowerGroup k) ℤˣ)
    (fun γ => by
      ext a b
      rw [L.rotation_splittingRep_apply]
      show ((T.extendedHom k γ.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) a b *
        (if (b : ℕ) + 1 = m + 1 + k then (((1 : ℤˣ) : ℤ) : ℝ) else 1) = _
      rw [Units.val_one, Int.cast_one, ite_self, mul_one]
      simp only [extendMatrix, of_apply]
      by_cases ha : (a : ℕ) < m + k
      · by_cases hb : (b : ℕ) < m + k
        · simp only [ha, hb, dite_true]
          exact (T.coe_lowerRep_apply k γ ⟨a, ha⟩ ⟨b, hb⟩).symm
        · rw [dif_pos ha, dif_neg hb, γ.2.2 a b (Or.inr (by omega)),
            if_neg (by simp [Fin.ext_iff]; omega)]
      · rw [dif_neg ha, γ.2.2 a b (Or.inl (by omega))])
    (f := fun p => ((MilnorJoin.mapFun (MonoidHom.inl (T.lowerGroup k) ℤˣ) p, 1) :
      ReflectionJoin (sign (L.splittingRep k))
        (ContinuousMonoidHom.id (T.lowerGroup k × ℤˣ)).toMonoidHom))
    (fun γ p => Prod.ext (MilnorJoin.mapFun_smul _ γ p)
      ((mul_one (sign (L.splittingRep k) (MonoidHom.inl _ _ γ))).trans
        (L.extendedHom_splitting k (γ, 1)).1).symm)
    ((MilnorJoin.continuous_mapFun
      (continuous_id.prodMk continuous_const)).prodMk continuous_const)

/-- On the sheet `s = 1` the right leg is the unit `X → Ω(X ∧ S¹)` followed by the map that makes
the circle a new coordinate: the span is a model of the twist by `γ`. -/
theorem sheet_proj (k : ℕ) :
    L.sheet k ≫ (L.splitToLoopShift k).hom =
      (T.lowerSpectrum k).loopUnit ≫ SequentialSpectrum.loopMap
        (suspensionToShift (MilnorJoin (T.lowerGroup k)) true (T.lowerRep k).toMonoidHom) := by
  have h : m + k ≤ m + 1 + k := by omega
  have h' : m + 1 + k = m + k + 1 := by omega
  refine SequentialSpectrum.hom_ext fun q z => Path.ext (funext fun t => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact (MilnorJoin.mapFun_comp _ _ _).symm.trans
          ((congrArg (fun φ => MilnorJoin.mapFun φ x.1.1) MonoidHom.fst_comp_inl).trans
            (MilnorJoin.mapFun_id _))
      · show splitFrame h' (extendFrame h x.1.2.1) = consLeftFrame x.1.2.1
        ext i j
        rcases i with i | b
        · induction i using Fin.cases with
          | zero => simp [splitFrame, splitLast, consLeftFrame, extendFrame, extendZero]
          | succ i => simp [splitFrame, splitLast, consLeftFrame, extendFrame]
        · simp [splitFrame, splitLast, consLeftFrame, extendFrame, extendZero]
      · show splitLast h' (extendZero h x.1.2.2 + ((((1 : ℤˣ) : ℤ) : ℝ) *
            lineHeight t (extendZero h x.1.2.2)) • (extendFrame h x.1.2.1)ᵀ ⟨m + k, by omega⟩) =
          consLeft x.1.2.2 (lineHeight t x.1.2.2)
        rw [show lineHeight t (extendZero h x.1.2.2) = lineHeight t x.1.2.2 by
          rw [lineHeight, lineHeight, extendZero_dotProduct],
          transpose_extendFrame_of_le h _ _ le_rfl]
        funext i
        rcases i with i | b
        · induction i using Fin.cases with
          | zero => simp [splitLast, extendZero]
          | succ i => simp [splitLast]
        · have hb : (Sum.inr (Fin.castLE (by omega) b) : Fin q ⊕ Fin (m + 1 + k)) ≠
              Sum.inr ⟨m + k, by omega⟩ := fun e =>
            absurd (Fin.ext_iff.1 (Sum.inr.inj e)) (by simp; omega)
          simp [splitLast, extendZero, Pi.single_eq_of_ne hb]
    · rfl

/-- The inclusion of the sheet is a weak equivalence. -/
theorem weakEquivalences_sheet (k : ℕ) : SequentialSpectrum.weakEquivalences (L.sheet k) := by
  let G := T.lowerGroup k
  let inl : G →* G × ℤˣ := MonoidHom.inl G ℤˣ
  let : MulAction G (MilnorJoin (G × ℤˣ)) := MulAction.compHom _ inl
  have hsign : ∀ γ : G × ℤˣ, sign (L.splittingRep k) γ = γ.2 := fun γ =>
    (L.extendedHom_splitting k γ).1
  let ρ₁ : G →* orthogonalGroup (Fin (m + 1 + k)) ℝ :=
    (rotation (L.splittingRep k)).comp inl
  have h : m + k ≤ m + 1 + k := by omega
  have hρ₁ : ∀ γ, (ρ₁ γ).1 = extendMatrix h (T.lowerRep k γ).1 := fun γ => by
    ext a b
    show (rotation (L.splittingRep k) (γ, 1)).1 a b = _
    rw [L.rotation_splittingRep_apply, Units.val_one, Int.cast_one, ite_self, mul_one]
    simp only [extendMatrix, of_apply]
    by_cases ha : (a : ℕ) < m + k
    · by_cases hb : (b : ℕ) < m + k
      · simp only [ha, hb, dite_true]
        exact (T.coe_lowerRep_apply k γ ⟨a, ha⟩ ⟨b, hb⟩).symm
      · rw [dif_pos ha, dif_neg hb, γ.2.2 a b (Or.inr (by omega)),
          if_neg (by simp [Fin.ext_iff]; omega)]
    · rw [dif_neg ha, γ.2.2 a b (Or.inl (by omega))]
  have hc : Continuous (MilnorJoin.mapFun inl) :=
    MilnorJoin.continuous_mapFun (continuous_id.prodMk continuous_const)
  let A := spectrumExtend (P := MilnorJoin G) (φ := MonoidHom.id G) true h hρ₁
    (f := id) (fun _ _ => rfl) continuous_id
  let B := spectrumMap (n := m + 1 + k) (P := MilnorJoin G) (P' := MilnorJoin (G × ℤˣ))
    (φ := MonoidHom.id G) (ρ := ρ₁) (ρ' := ρ₁) (fun _ => rfl) (f := MilnorJoin.mapFun inl)
    (fun γ p => MilnorJoin.mapFun_smul inl γ p) hc true
  let C := spectrumMap (n := m + 1 + k) (c := true) (ρ := ρ₁)
    (ρ' := rotation (L.splittingRep k)) (φ := inl) (fun _ => rfl)
    (f := sheetPoint (sign (L.splittingRep k))
      (ContinuousMonoidHom.id (G × ℤˣ)).toMonoidHom)
    (sheetPoint_smul (fun γ => hsign (inl γ)) (fun _ _ => rfl)) (continuous_sheetPoint _ _)
  have hA : SequentialSpectrum.weakEquivalences A :=
    weakEquivalences_spectrumExtend_id (by omega) h hρ₁
  have hB : SequentialSpectrum.weakEquivalences B :=
    weakEquivalences_spectrumMap_of_join (MonoidHom.id G) (fun _ _ => rfl) inl (fun _ _ => rfl)
      (φ := MonoidHom.id G) (ψ := MonoidHom.id G) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun γ p => MilnorJoin.mapFun_smul inl γ p) hc
      (g := MilnorJoin.mapFun (MonoidHom.fst G ℤˣ))
      (fun γ p => MilnorJoin.mapFun_smul _ (inl γ) p)
      (MilnorJoin.continuous_mapFun continuous_fst) true
  have hC : SequentialSpectrum.weakEquivalences C :=
    weakEquivalences_spectrumMap_sheet (fun s => ⟨(1, s), hsign (1, s)⟩)
      (fun γ => hsign (inl γ))
      (fun γ hγ => ⟨γ.1, Prod.ext rfl (((hsign γ).symm.trans hγ).symm)⟩)
      (fun _ _ => rfl) (fun _ => rfl)
  have e : L.sheet k = A ≫ B ≫ C := SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [e]
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _ hA
    (SequentialSpectrum.weakEquivalences.comp_mem _ _ hB hC)

/-- The right leg of the span is a Borel weak equivalence: the middle spectrum is the twist by `γ`
of `Σ^{n+k-1} MTH_{n+k-1}`. -/
theorem borelWeakEquivalences_splitToLoopShift (k : ℕ) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.splitToLoopShift k) :=
  SequentialSpectrum.weakEquivalences.of_precomp (L.sheet k) _ (L.weakEquivalences_sheet k) (by
    show SequentialSpectrum.weakEquivalences (L.sheet k ≫ (L.splitToLoopShift k).hom)
    rw [L.sheet_proj k]
    exact SequentialSpectrum.weakEquivalences.comp_mem _ _
      (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff (f := _)).2
        (weakEquivalences_suspensionToShift _)))

end SymmetryType.Stabilization.ReflectionLift
