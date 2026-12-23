/-
The quantum determinant in the tensor powers of the vector comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.DetLine
import Canon.Lemmas.KazhdanWenzl.HeckeDatumBraid
import Canon.Lemmas.Published5.VectorCrossing
import Canon.Lemmas.Published5.VectorPowers
import Canon.Lemmas.TensorCat.DominatesSimple

/-!
# The determinant in the tensor powers of the vector comodule

Let `V` be the vector comodule of `O_q(SL_n)` over a field, with `q ^ 2` generic. The Hecke algebras
with the parameter `q ^ 2` act on the tensor powers of `V` through Jimbo's R-matrix, and the quantum
determinant, the sign vector in the words with `n` letters, is invariant.

* `Published5.OqSL.wordPowIso`: the comodule of words is a tensor power of `V`.
* `Published5.OqSL.heckeAction_eq_conj`: the Hecke algebra acts on the tensor powers as on words.
* `Published5.OqSL.detIn_comp_heckeEnd_T`, `Published5.OqSL.heckeEnd_T_comp_detOut`: its generators
  act as `-1` on the determinant vector and functional.
* `Published5.OqSL.detIn_crossing`: the determinant vector passes `V` with the factor `q ^ (n + 1)`.
* `Published5.OqSL.hom_tensorPow_eq_zero`: there are no nonzero maps between the tensor powers with
  exponents that differ modulo `n`.
* `Published5.OqSL.dominates_tensorPow`: the tensor powers generate all comodules.
-/

universe u

open scoped TensorProduct

namespace Published5

namespace OqSL

open CategoryTheory MonoidalCategory BraidRep _root_.KazhdanWenzl QuantumGroup QuantumGroup.OqSL
  FrobeniusSchur HeckeAlgebraB HeckeAlgebraB.Seminormal

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The comodule of words of length `m` is the tensor power of the vector comodule. -/
noncomputable def wordPowIso (m : ℕ) : wordComodule q n m ≅ tensorPow (vectorComodule q n) m :=
  wordLpowIso q n m ≪≫ lpowTensorPowIso (vectorComodule q n) m

/-- The last letter of a word is the last factor. -/
theorem wordPowIso_succ (m : ℕ) : (wordPowIso q n (m + 1)).hom = (wordSuccIso q n m).hom ≫
    (wordPowIso q n m).hom ▷ vectorComodule q n ≫ (tensorPowShift (vectorComodule q n) m).hom := by
  rw [wordPowIso, wordLpowIso_succ, lpowTensorPowIso_succ, wordPowIso]
  simp

/-- The vector of a word in the tensor power. -/
noncomputable def wordVec {m : ℕ} (w : Fin m → Fin n) :
    (tensorPow (vectorComodule q n) m).carrier :=
  FDComod.Hom.toLinearMap (wordPowIso q n m).hom (Finsupp.single w 1)

/-- The vector of a word, in terms of its last letter. -/
theorem wordVec_snoc {m : ℕ} (w : Fin m → Fin n) (a : Fin n) :
    wordVec q n (Fin.snoc w a : Fin (m + 1) → Fin n) =
      FDComod.Hom.toLinearMap (tensorPowShift (vectorComodule q n) m).hom
        (wordVec q n w ⊗ₜ[k] (Pi.single a 1 : Fin n → k)) := by
  rw [wordVec, wordPowIso_succ]
  change FDComod.Hom.toLinearMap (tensorPowShift (vectorComodule q n) m).hom
    (TensorProduct.map (FDComod.Hom.toLinearMap (wordPowIso q n m).hom) LinearMap.id
      (wordSuccEquiv n m (Finsupp.single (Fin.snoc w a) 1))) = _
  rw [wordSuccEquiv_single_snoc, TensorProduct.map_tmul]
  rfl

/-- The vector of a word, in terms of its first letter. -/
theorem wordVec_cons (a : Fin n) : ∀ {m : ℕ} (w : Fin m → Fin n),
    wordVec q n (Fin.cons a w : Fin (m + 1) → Fin n) =
      (Pi.single a 1 : Fin n → k) ⊗ₜ[k] wordVec q n w
  | 0, w => by
    have h : (Fin.cons a w : Fin 1 → Fin n) = Fin.snoc w a := by
      funext i
      obtain rfl : i = 0 := Fin.ext (by omega)
      rfl
    have h0 : wordVec q n w = (1 : k) := by
      have hw : w = default := Subsingleton.elim _ _
      subst hw
      exact Finsupp.single_eq_same
    rw [h, wordVec_snoc, h0]
    change (TensorProduct.rid k (Fin n → k)).symm (TensorProduct.lid k (Fin n → k) (1 ⊗ₜ[k] _)) = _
    rw [TensorProduct.lid_tmul, one_smul]
    rfl
  | m + 1, w => by
    obtain ⟨⟨b, w⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective w
    change wordVec q n (Fin.cons a (Fin.snoc w b : Fin (m + 1) → Fin n) : Fin (m + 2) → Fin n) =
      (Pi.single a 1 : Fin n → k) ⊗ₜ[k] wordVec q n (Fin.snoc w b : Fin (m + 1) → Fin n)
    rw [Fin.cons_snoc_eq_snoc_cons, wordVec_snoc, wordVec_cons a w, wordVec_snoc]
    rfl

/-- The Hecke algebra acts on the tensor powers as it acts on words. -/
theorem heckeAction_eq_conj (m : ℕ) (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    heckeAction q n m x = (wordPowIso q n m).inv ≫ heckeEnd q n m x ≫ (wordPowIso q n m).hom := by
  rw [heckeAction_eq, toTensorPow, lpowHecke_apply, wordPowIso]
  simp

/-- The action of the Hecke algebra on the vector of a word. -/
theorem heckeAction_wordVec {m : ℕ} (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m)
    (w : Fin m → Fin n) : FDComod.Hom.toLinearMap (heckeAction q n m x) (wordVec q n w) =
      FDComod.Hom.toLinearMap (wordPowIso q n m).hom (wordRep q n m x (Finsupp.single w 1)) := by
  have h : (wordPowIso q n m).hom ≫ heckeAction q n m x =
      heckeEnd q n m x ≫ (wordPowIso q n m).hom := by
    rw [heckeAction_eq_conj, Iso.hom_inv_id_assoc]
  exact LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) (Finsupp.single w 1)

/-- Moving the smallest basis vector across a combination of words in which every letter occurs once
gives the factor `q ^ (n + 1)`. -/
theorem heckeAction_braidElt_tmul {a : Fin n} (ha : ∀ b, a ≤ b) {x : (Fin n → Fin n) →₀ k}
    (hx : ∀ w, ¬ Function.Injective w → x w = 0) :
    FDComod.Hom.toLinearMap (heckeAction q n (n + 1) (braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) n))
        ((Pi.single a 1 : Fin n → k) ⊗ₜ[k] FDComod.Hom.toLinearMap (wordPowIso q n n).hom x) =
      (q : k) ^ (n + 1) • FDComod.Hom.toLinearMap (tensorPowShift (vectorComodule q n) n).hom
        (FDComod.Hom.toLinearMap (wordPowIso q n n).hom x ⊗ₜ[k] (Pi.single a 1 : Fin n → k)) := by
  have hx' : x ∈ Submodule.span k
      ((fun w => Finsupp.single w (1 : k)) '' {w | Function.Injective w}) := by
    rw [← Finsupp.supported_eq_span_single, Finsupp.mem_supported']
    exact hx
  let L := FDComod.Hom.toLinearMap (heckeAction q n (n + 1)
    (braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) n)) ∘ₗ
      TensorProduct.mk k (Fin n → k) _ (Pi.single a 1) ∘ₗ
        FDComod.Hom.toLinearMap (wordPowIso q n n).hom
  let R := (q : k) ^ (n + 1) •
    FDComod.Hom.toLinearMap (tensorPowShift (vectorComodule q n) n).hom ∘ₗ
      (TensorProduct.mk k _ (Fin n → k)).flip (Pi.single a 1) ∘ₗ
        FDComod.Hom.toLinearMap (wordPowIso q n n).hom
  have h : Set.EqOn L R ((fun w => Finsupp.single w (1 : k)) '' {w | Function.Injective w}) := by
    rintro _ ⟨w, hw, rfl⟩
    change FDComod.Hom.toLinearMap (heckeAction q n (n + 1) _)
      ((Pi.single a 1 : Fin n → k) ⊗ₜ[k] wordVec q n w) = (q : k) ^ (n + 1) •
        FDComod.Hom.toLinearMap (tensorPowShift (vectorComodule q n) n).hom
          (wordVec q n w ⊗ₜ[k] (Pi.single a 1 : Fin n → k))
    rw [← wordVec_cons, ← wordVec_snoc, heckeAction_wordVec]
    refine (congrArg _ (wordRep_braidElt_cons_perm q ha hw)).trans ?_
    exact map_smul _ _ _
  exact LinearMap.eqOn_span h hx'

variable {q n}

/-- The generators of the Hecke algebra act on the determinant vector as `-1`. -/
theorem detIn_comp_heckeEnd_T (hq : IsGeneric ((q : k) ^ 2)) (i : Fin (n - 1)) :
    detIn q n ≫ heckeEnd q n n (T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) = -detIn q n := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hq
  have h : detIn q n = detIn q n ≫ heckeEnd q n n (ContentRep.signIdem ht n) := by
    rw [← detOut_detIn ht, ← Category.assoc, detIn_detOut ht, Category.id_comp]
  have h2 : heckeEnd q n n (ContentRep.signIdem ht n) ≫
      heckeEnd q n n (T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) =
        -heckeEnd q n n (ContentRep.signIdem ht n) := by
    rw [← End.mul_def, ← map_mul]
    exact (congrArg (heckeEnd q n n) (ContentRep.T_mul_signIdem ht i)).trans (map_neg _ _)
  conv_lhs => rw [h]
  rw [Category.assoc, h2, Preadditive.comp_neg, ← h]

/-- The generators of the Hecke algebra act on the determinant functional as `-1`. -/
theorem heckeEnd_T_comp_detOut (hq : IsGeneric ((q : k) ^ 2)) (i : Fin (n - 1)) :
    heckeEnd q n n (T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) ≫ detOut q n = -detOut q n := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hq
  have h : detOut q n = heckeEnd q n n (ContentRep.signIdem ht n) ≫ detOut q n := by
    rw [← detOut_detIn ht, Category.assoc, detIn_detOut ht, Category.comp_id]
  have h2 : heckeEnd q n n (T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) ≫
      heckeEnd q n n (ContentRep.signIdem ht n) = -heckeEnd q n n (ContentRep.signIdem ht n) := by
    rw [← End.mul_def, ← map_mul]
    exact (congrArg (heckeEnd q n n) (ContentRep.signIdem_mul_T ht i)).trans (map_neg _ _)
  conv_lhs => rw [h]
  rw [← Category.assoc, h2, Preadditive.neg_comp, ← h]

/-- The vector comodule is not zero. -/
theorem id_vectorComodule_ne_zero (hn : 0 < n) : 𝟙 (vectorComodule q n) ≠ 0 := by
  intro h
  have h1 : (Pi.single ⟨0, hn⟩ 1 : Fin n → k) = 0 :=
    LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) (Pi.single ⟨0, hn⟩ 1)
  exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun h1 ⟨0, hn⟩))

/-- The vector comodule crosses the determinant vector up to a scalar. -/
theorem exists_crossing (hn : 0 < n) (hq : IsGeneric ((q : k) ^ 2)) :
    ∃ θ : k, ((ρ_ (vectorComodule q n)).inv ≫
        vectorComodule q n ◁ (detIn q n ≫ (wordPowIso q n n).hom)) ≫
          heckeAction q n (n + 1) (braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) n) =
      θ • ((λ_ (vectorComodule q n)).inv ≫
        (detIn q n ≫ (wordPowIso q n n).hom) ▷ vectorComodule q n ≫
          (tensorPowShift (vectorComodule q n) n).hom) := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hq
  have hT := lpowHecke_T_eq q n ht.one_add_ne_zero
  have hz : ((wordLpowIso q n n).inv ≫ detOut q n) ≫ detIn q n ≫ (wordLpowIso q n n).hom =
      lpowHecke q n n (ContentRep.signIdem ht n) := by
    rw [lpowHecke_apply, ← detOut_detIn ht]
    simp only [Category.assoc]
  obtain ⟨θ, -, hθ⟩ := exists_theta
    (fun m => HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m))
    (fun m => HeckeAlgebraB.shiftOne ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) (lpowHecke q n)
    (hom_incl_of_ePlace _ hT) (hom_shiftOne_of_ePlace _ hT)
    (ν := detIn q n ≫ (wordLpowIso q n n).hom) (ν' := (wordLpowIso q n n).inv ≫ detOut q n)
    (by rw [Category.assoc, Iso.hom_inv_id_assoc, detIn_detOut ht]) hz
    (HeckeAlgebraB.isUnit_braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2)
      (isUnit_iff_ne_zero.mpr hq.ne_zero) n)
    (HeckeAlgebraB.braidElt_mul_shiftOne ((q : k) ^ 2 - 1) ((q : k) ^ 2) n _)
    (exists_eq_smul_id_of_surjective (lpowHecke q n 1) (lpowHecke_surjective q n ht 1))
    (fun h => id_vectorComodule_ne_zero hn (by
      rw [← cancel_epi (λ_ (vectorComodule q n)).hom, Limits.comp_zero,
        ← Category.id_comp (λ_ _).hom]
      exact (congrArg (· ≫ (λ_ _).hom ≫ 𝟙 _) h).trans Limits.zero_comp))
  have e : detIn q n ≫ (wordPowIso q n n).hom =
      (detIn q n ≫ (wordLpowIso q n n).hom) ≫ (lpowTensorPowIso (vectorComodule q n) n).hom := by
    rw [wordPowIso, Iso.trans_hom, Category.assoc]
  refine ⟨θ, ?_⟩
  rw [heckeAction_eq, e]
  exact (crossing_iff (detIn q n ≫ (wordLpowIso q n n).hom) _ θ).2 hθ

/-- **The vector comodule crosses the determinant vector with the factor `q ^ (n + 1)`.** -/
theorem detIn_crossing (hn : 0 < n) (hq : IsGeneric ((q : k) ^ 2)) :
    ((ρ_ (vectorComodule q n)).inv ≫
        vectorComodule q n ◁ (detIn q n ≫ (wordPowIso q n n).hom)) ≫
          heckeAction q n (n + 1) (braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) n) =
      (q : k) ^ (n + 1) • ((λ_ (vectorComodule q n)).inv ≫
        (detIn q n ≫ (wordPowIso q n n).hom) ▷ vectorComodule q n ≫
          (tensorPowShift (vectorComodule q n) n).hom) := by
  obtain ⟨θ, hθ⟩ := exists_crossing hn hq
  suffices h : θ = (q : k) ^ (n + 1) by rw [hθ, h]
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hq
  let g := (λ_ (vectorComodule q n)).inv ≫
    (detIn q n ≫ (wordPowIso q n n).hom) ▷ vectorComodule q n ≫
      (tensorPowShift (vectorComodule q n) n).hom
  obtain ⟨r, hr⟩ : ∃ r, g ≫ r = 𝟙 _ := by
    refine ⟨(tensorPowShift (vectorComodule q n) n).inv ≫
      ((wordPowIso q n n).inv ≫ detOut q n) ▷ vectorComodule q n ≫
        (λ_ (vectorComodule q n)).hom, ?_⟩
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, detIn_detOut ht]
    simp
  have h1 : (q : k) ^ (n + 1) • FDComod.Hom.toLinearMap g (Pi.single ⟨0, hn⟩ 1 : Fin n → k) =
      θ • FDComod.Hom.toLinearMap g (Pi.single ⟨0, hn⟩ 1 : Fin n → k) := by
    refine (heckeAction_braidElt_tmul q n (a := ⟨0, hn⟩) (fun b => Nat.zero_le b)
      (x := FDComod.Hom.toLinearMap (detIn q n) (1 : k)) fun w hw => ?_).symm.trans
        (LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hθ) (Pi.single ⟨0, hn⟩ 1))
    rw [toLinearMap_detIn]
    exact (congrArg _ ((FRT.signVec_apply q w).trans (FRT.signCoeff_of_not_injective q hw))).trans
      (mul_zero _)
  have h2 : FDComod.Hom.toLinearMap g (Pi.single ⟨0, hn⟩ 1 : Fin n → k) ≠ 0 := by
    intro h
    have h3 : (Pi.single ⟨0, hn⟩ 1 : Fin n → k) = 0 :=
      (LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hr) (Pi.single ⟨0, hn⟩ 1)).symm.trans
        ((congrArg (FDComod.Hom.toLinearMap r) h).trans (map_zero _))
    exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun h3 ⟨0, hn⟩))
  exact (smul_left_injective k h2 h1).symm

/-- There are no nonzero maps between the tensor powers of the vector comodule with exponents that
differ modulo `n`. -/
theorem hom_tensorPow_eq_zero {m m' : ℕ} (h : ¬ m ≡ m' [MOD n])
    (f : tensorPow (vectorComodule q n) m ⟶ tensorPow (vectorComodule q n) m') : f = 0 := by
  obtain ⟨g, rfl⟩ := toTensorPow_surjective f
  rw [hom_lpow_vectorComodule_eq_zero q n h g]
  exact (toTensorPow_eq_zero_iff _).2 rfl

/-- The tensor powers of the vector comodule generate the category of comodules. -/
theorem dominates_tensorPow (hq : IsGeneric ((q : k) ^ 2)) :
    TensorCat.Dominates k fun m => tensorPow (vectorComodule q n) m := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hq
  have := isSemisimple_fdComod q n ht
  refine TensorCat.dominates_of_retract fun S hS => ?_
  obtain ⟨m, ⟨r⟩⟩ := exists_retract_lpow_vectorComodule q n ht S hS
  exact ⟨m, ⟨r.trans (Retract.ofIso (lpowTensorPowIso _ m))⟩⟩

end OqSL

end Published5
