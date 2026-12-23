/-
The image of the reverse of a Young quasi-idempotent in the Verlinde category.
-/
import Canon.Lemmas.Hecke.Seminormal.RevPathElement
import Canon.Lemmas.KazhdanWenzl.YoungWordElement
import Canon.Lemmas.VerlindeSL.AlcovePieri

/-!
# The image of a reversed Young idempotent in the Verlinde category

The combination of braids behind Blanchet's Young idempotent is the reverse `rev e` of the
quasi-idempotent `e = A T_β B T_β⁻¹`.  As reversal fixes the element `p` of the row reading
tableau, `p e = e`, `p e p = c • p` and `e e = c • e` give the same laws for `rev e` with the
factors exchanged, so `c⁻¹ • rev e` splits off the simple object of the diagram as well.

## Main results

* `VerlindeSL.Ver.exists_retract_rev_youngElt`: the splitting.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat QuantumGroup KazhdanWenzl YoungDiagram
  HeckeAlgebraB.ContentRep

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Let an idempotent `p` split through `T` and let `p ≫ x = x`, `p ≫ x ≫ p = c • p` and
`x ≫ x = c • x` with `c ≠ 0`.  Then the idempotent `c⁻¹ • x` splits through `T` as well. -/
theorem exists_retract_of_left_compression {T X : C} {i : T ⟶ X} {r : X ⟶ T}
    (hir : i ≫ r = 𝟙 T) {x : X ⟶ X} {c : k} (hc : c ≠ 0) (hx : r ≫ i ≫ x = x)
    (hmid : (r ≫ i) ≫ x ≫ r ≫ i = c • (r ≫ i)) (hxx : x ≫ x = c • x) :
    ∃ (i' : T ⟶ X) (r' : X ⟶ T), i' ≫ r' = 𝟙 T ∧ r' ≫ i' = c⁻¹ • x := by
  have hcomp : i ≫ x ≫ r = c • 𝟙 T := by
    calc i ≫ x ≫ r = (i ≫ r) ≫ i ≫ x ≫ r ≫ (i ≫ r) := by
          rw [hir, Category.id_comp, Category.comp_id]
      _ = i ≫ ((r ≫ i) ≫ x ≫ r ≫ i) ≫ r := by simp only [Category.assoc]
      _ = c • 𝟙 T := by
          rw [hmid, Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc, hir,
            Category.id_comp]
  refine ⟨c⁻¹ • (i ≫ x), c⁻¹ • (x ≫ r), ?_, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, ← Category.assoc x,
      hxx, Linear.smul_comp, Linear.comp_smul, hcomp, smul_smul, smul_smul,
      show c⁻¹ * c⁻¹ * c * c = 1 by field_simp, one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, hx, hxx, smul_smul,
      show c⁻¹ * c⁻¹ * c = c⁻¹ by field_simp]

end CategoryTheory

namespace QuantumGroup.OqSL

/-- Reversal fixes the element of a standard tableau. -/
theorem rev_pathElt {k : Type*} [Field k] (q : kˣ) (n m : ℕ) (S : Std m) :
    HeckeAlgebraB.rev ((q : k) ^ 2 - 1) ((q : k) ^ 2) (pathElt q n m S) = pathElt q n m S := by
  have h := rev_stdElt (q ^ 2) n S
  exact h

end QuantumGroup.OqSL

namespace VerlindeSL

open HeckeAlgebraB

/-- The retraction from the three laws in the Hecke algebra, for the reversed element. -/
theorem Ver.exists_retract_of_rev_compression (q : ℂˣ) (n : ℕ) {l : ℕ}
    (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)) {m : ℕ} {μ : Alc n l m}
    (s : PieriPath (Alc.edge n l) m μ)
    (hproj : P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    {e : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m} {c : ℂ} (hc : c ≠ 0)
    (hrev : rev _ _ (alcoveElt q n l m μ s) = alcoveElt q n l m μ s)
    (hle : alcoveElt q n l m μ s * e = e)
    (hmid : alcoveElt q n l m μ s * e * alcoveElt q n l m μ s = c • alcoveElt q n l m μ s)
    (hee : e * e = c • e) :
    ∃ (i : P.T m μ ⟶ lpow (Ver.vectorObj q n) m) (r : lpow (Ver.vectorObj q n) m ⟶ P.T m μ),
      i ≫ r = 𝟙 _ ∧
        r ≫ i = c⁻¹ • Ver.wordEnd q n m (OqSL.heckeEnd q n m (rev _ _ e)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m →ₐ[ℂ]
      End (lpow (Ver.vectorObj q n) m),
      Φ = (Ver.wordEnd q n m).comp (OqSL.heckeEnd q n m) := ⟨_, rfl⟩
  have hp : P.proj m μ s ≫ P.incl m μ s = Φ (alcoveElt q n l m μ s) := by
    rw [hproj, hΦ]
    rfl
  have h1 := congrArg (fun y => Φ (rev _ _ y)) hle
  have h2 := congrArg (fun y => Φ (rev _ _ y)) hmid
  have h3 := congrArg (fun y => Φ (rev _ _ y)) hee
  simp only [rev_mul, map_mul, map_smul, hrev, End.mul_def] at h1 h2 h3
  rw [← hp] at h1 h2
  simp only [Category.assoc] at h1 h2
  obtain ⟨i, r, hir, hri⟩ := CategoryTheory.exists_retract_of_left_compression
    (P.incl_proj_self s) hc h1 (by simpa only [Category.assoc] using h2) h3
  exact ⟨i, r, hir, hri.trans (by rw [hΦ]; rfl)⟩

/-- **The image of a reversed Young idempotent is the simple object of its diagram.** -/
theorem Ver.exists_retract_rev_youngElt (q : ℂˣ) (n : ℕ) {l : ℕ} (hl : orderOf (q ^ 2) = l)
    (hnl : n < l) (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l))
    (hproj : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    {m : ℕ} (μ : Alc n l (m + 1)) (h₁ : μ.1.1.colLen 0 < n) (h₂ : μ.1.1.rowLen 0 ≤ l - n)
    {R Q : Std (m + 1)} (hRμ : R.shape = μ.1.1)
    (hR : ∀ i j : Fin (m + 1), i < j →
      (R.box i).1 < (R.box j).1 ∨ ((R.box i).1 = (R.box j).1 ∧ (R.box i).2 < (R.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hRQ : R.shape = Q.shape) {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, R.box (β a) = Q.box a)
    {Y : HeckeAlgebraB ℂ (((q ^ 2 : ℂˣ) : ℂ) - 1) ((q ^ 2 : ℂˣ) : ℂ) (m + 1)}
    (hY : permT (q ^ 2) β * Y = 1)
    {e : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)}
    (he : e = youngElt (q ^ 2) R Q β Y) :
    ∃ c : ℂ, c ≠ 0 ∧ e * e = c • e ∧
      ∃ (i : P.T (m + 1) μ ⟶ lpow (Ver.vectorObj q n) (m + 1))
        (r : lpow (Ver.vectorObj q n) (m + 1) ⟶ P.T (m + 1) μ),
        i ≫ r = 𝟙 _ ∧ r ≫ i = c⁻¹ • Ver.wordEnd q n (m + 1)
          (OqSL.heckeEnd q n (m + 1) (rev _ _ e)) := by
  subst he
  have hα : R.IsAlcovePath n (l - n) :=
    R.isAlcovePath_of_rowLen_le (by rw [hRμ]; exact h₁.le) (by rw [hRμ]; exact h₂)
  obtain ⟨s, hs⟩ := Alc.exists_pathStd_eq R hα μ hRμ.symm
  have hreg : IsRegular (q ^ 2) n R := hs ▸ Alc.isRegular_pathStd hl hnl.le s
  obtain ⟨c, hc, hle, hmid, hee⟩ := OqSL.exists_ne_zero_pathElt_mul_youngElt q hR hQ hRQ
    (by rw [hRμ]; exact h₁) hreg hβ hY
  have he : alcoveElt q n l (m + 1) μ s = OqSL.pathElt q n (m + 1) R := by rw [alcoveElt, hs]
  have hrev : rev ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (alcoveElt q n l (m + 1) μ s) =
      alcoveElt q n l (m + 1) μ s := OqSL.rev_pathElt q n (m + 1) (Alc.pathStd n l s)
  rw [← he] at hle hmid
  exact ⟨c, hc, hee,
    Ver.exists_retract_of_rev_compression q n P s (hproj _ μ s) hc hrev hle hmid hee⟩

end VerlindeSL
