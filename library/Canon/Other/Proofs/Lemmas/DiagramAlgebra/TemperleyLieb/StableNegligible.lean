import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableClosure
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TensorIdeal

/-!
# Negligible morphisms among stable tangles

A stable tangle through a negligible morphism has negligible morphisms from no points.

## Main results

* `Canon.TL.isNegligible_stableClose_mul_mul`
* `Canon.TL.exists_eq_diagram_comp_of_isNegligible`
-/

noncomputable section

namespace Canon.TL

open CategoryTheory PlanarMatching

variable {K : Type*} [Field K] {δ : K} {n m N : ℕ}

theorem IsNegligible.castHom {n' m' : ℕ} (hn : n = n') (hm : m = m')
    {f : TLCat.of δ n ⟶ TLCat.of δ m} (hf : IsNegligible f) :
    IsNegligible (TL.castHom hn hm f) := by
  subst hn hm
  rwa [castHom_rfl]

theorem IsNegligible.padRight {k n' m' : ℕ} (hn : n + k = n') (hm : m + k = m')
    {f : TLCat.of δ n ⟶ TLCat.of δ m} (hf : IsNegligible f) :
    IsNegligible (TL.padRight k hn hm f) := by
  rw [padRight_apply]
  exact (hf.tensorHom_id k).castHom _ _

theorem IsNegligible.closeLast {f : TLCat.of δ (n + 1) ⟶ TLCat.of δ (m + 1)}
    (hf : IsNegligible f) : IsNegligible (TL.closeLast n m f) := by
  show IsNegligible (eqToHom _ ≫ _ ≫ TL.castHom _ _ _ ≫ _ ≫ eqToHom _)
  exact IsNegligible.comp_left _ (IsNegligible.comp_left _
    (((hf.tensorHom_id_one).castHom _ _).comp_right _))

theorem IsNegligible.closeRight :
    ∀ {n : ℕ} {f : TLCat.of δ n ⟶ TLCat.of δ (N + n)}, IsNegligible f →
      IsNegligible (TL.closeRight N n f)
  | 0, _, hf => hf
  | _ + 1, _, hf => (IsNegligible.closeRight hf.closeLast).smul _

theorem IsNegligible.closeAt {f : TLCat.of δ n ⟶ TLCat.of δ m} (hf : IsNegligible f) :
    IsNegligible (TL.closeAt δ N n m f) := by
  rw [TL.closeAt]
  split
  · exact (hf.castHom _ _).closeRight
  · exact IsNegligible.zero

/-- A stable tangle through a negligible morphism has negligible morphisms from no points. -/
theorem isNegligible_stableClose_mul_mul (hδ : δ ≠ 0) (N : ℕ) {p q : ℕ}
    {z : TLCat.of δ p ⟶ TLCat.of δ q} (hz : IsNegligible z) (x y : StableTangle δ) :
    IsNegligible (stableClose hδ N (x * stableOf z * y)) := by
  induction x using stable_induction with
  | of a b f =>
    induction y using stable_induction with
    | of n m f' =>
      obtain ⟨M, hM⟩ : ∃ M, m ≤ M ∧ p ≤ M ∧ a ≤ q + (M - p) := ⟨m + p + a, by omega⟩
      rw [mul_assoc, stableTangle_mul_def, stableTangle_mul_def,
        stableMul_stableOf (k := M - m) (l := M - p) (show m + (M - m) = M by omega)
          (show p + (M - p) = M by omega) (rfl : n + (M - m) = _) rfl z f',
        stableMul_stableOf (k := 0) (l := q + (M - p) - a) (add_zero _)
          (show a + (q + (M - p) - a) = q + (M - p) by omega) (add_zero _) rfl, padRight_zero,
        stableClose, stableLift_stableOf]
      exact (IsNegligible.comp_right (IsNegligible.comp_left _ (hz.padRight _ _)) _).closeAt
    | zero => simpa using IsNegligible.zero
    | add y y' hy hy' => simpa [mul_add] using hy.add hy'
  | zero => simpa using IsNegligible.zero
  | add x x' hx hx' => simpa [add_mul] using hx.add hx'

/-- A negligible morphism from no points is a diagram followed by a negligible endomorphism. -/
theorem exists_eq_diagram_comp_of_isNegligible (hδ : δ ≠ 0) (D : PlanarMatching 0 N)
    {f : TLCat.of δ 0 ⟶ TLCat.of δ N} (hf : IsNegligible f) :
    ∃ z : TLCat.of δ N ⟶ TLCat.of δ N, IsNegligible z ∧ diagram δ D ≫ z = f := by
  set c := loopCount D D.reflect
  refine ⟨(δ ^ c)⁻¹ • (diagram δ D.reflect ≫ f), (hf.comp_left _).smul _, ?_⟩
  have hid : D.comp D.reflect = PlanarMatching.id 0 :=
    PlanarMatching.ext (funext fun w => w.elim Fin.elim0 Fin.elim0)
  rw [Linear.comp_smul, ← Category.assoc, diagram_comp, hid, diagram_id, Linear.smul_comp,
    Category.id_comp, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hδ), one_smul]

end Canon.TL

end
