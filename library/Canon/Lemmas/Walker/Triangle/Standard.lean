/-
The corrected intersection numbers of three slopes on one handle, reduced to standard slopes.
-/
import Canon.Lemmas.Walker.Assembly.WithSlopes
import Canon.Lemmas.Walker.Assembly.WordValue
import Canon.Lemmas.Walker.Marking.Change
import Canon.Lemmas.Walker.Triangle.HandleAut

/-!
# Reduction to standard slopes

The corrected intersection numbers of a pair of families of words do not change when the words are
composed with an automorphism of the free group of the punctured surface that fixes the boundary
word.  So slopes on the handles of the second handlebody can be changed by matrices of determinant
one, and three slopes `a`, `b`, `a + b` on one handle become `(1, 0)`, `(0, 1)`, `(1, 1)`.

## Main results

* `ComparisonTheorems.Walker.WordPair.isValue_comp`: change of generators.
* `ComparisonTheorems.Walker.WordPair.exists_withSlopes_update`: reduction to standard slopes.
-/

open Function Matrix
open Casson Casson.IsCassonOrientation

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The homomorphism of a family of words on the free group of the punctured surface. -/
theorem wordHom_comp_mk (w : Fin (2 * g) → FreeGroup (Fin g))
    (hw : FreeGroup.lift w (boundaryWord g) = 1) :
    (wordHom w hw).comp (PresentedGroup.mk {boundaryWord g}) = FreeGroup.lift w :=
  MonoidHom.ext fun x => wordHom_mk w hw x

/-- The bases of the word model are positively related when the determinant is positive. -/
theorem isPositiveBasis_of_det_pos {W : WordPair g} (hW : 0 < W.det) :
    IsPositiveBasis (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
      (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroupBasis.ofFreeGroup (Fin g))
      ((wordHom W.u W.hu).comp (PresentedGroup.mk {boundaryWord g}))
      ((wordHom W.v W.hv).comp (PresentedGroup.mk {boundaryWord g})) := by
  rw [wordHom_comp_mk, wordHom_comp_mk]
  exact hW

/-- **Change of generators.**  Words composed with an automorphism that fixes the boundary word have
the same corrected intersection numbers. -/
theorem WordPair.isValue_comp (Θ : FreeGroup (Fin (2 * g)) ≃* FreeGroup (Fin (2 * g)))
    (hΘ : Θ (boundaryWord g) = boundaryWord g) {W W' : WordPair g}
    (hu : ∀ k, W'.u k = FreeGroup.lift W.u (Θ (FreeGroup.of k)))
    (hv : ∀ k, W'.v k = FreeGroup.lift W.v (Θ (FreeGroup.of k)))
    (hW : 0 < W.det) (hW' : 0 < W'.det) {w : ℝ} (h : W'.IsValue w) : W.IsValue w := by
  set c := (FreeGroupBasis.ofFreeGroup (Fin (2 * g))).map Θ with hcdef
  have hck : ∀ k, c k = Θ (FreeGroup.of k) := fun k =>
    (FreeGroupBasis.ofFreeGroup (Fin (2 * g))).map_apply _ k
  have hc : commutatorWord c = boundaryWord g := by
    rw [funext hck, ← hΘ]
    exact map_commutatorWord Θ.toMonoidHom _
  have hp : SU2Rep.IsStandardGenerators
      (fun i => PresentedGroup.mk {boundaryWord g} (evenTerms c i))
      fun i => PresentedGroup.mk {boundaryWord g} (oddTerms c i) :=
    isStandardGenerators_of_ker_eq _ _ (PresentedGroup.mk_surjective _)
      ((QuotientGroup.ker_mk' _).trans (by rw [hc]))
  have hk : ∀ (w : Fin (2 * g) → FreeGroup (Fin g)) (hw : FreeGroup.lift w (boundaryWord g) = 1) k,
      (FreeGroupBasis.ofFreeGroup (Fin g)).repr (wordHom w hw (PresentedGroup.mk _ (c k))) =
        FreeGroup.lift w (Θ (FreeGroup.of k)) := fun w hw k => by
    rw [wordHom_mk, hck]
    rfl
  obtain ⟨Φ, hΦ, h'⟩ := (WordPair.isValue_iff hp (fun k => (hk W.u W.hu k).trans (hu k).symm)
    fun k => (hk W.v W.hv k).trans (hv k).symm).1 h
  refine ⟨Φ, hΦ, h'.of_isConj (by rw [hc]; exact IsConj.refl _) ?_ (isPositiveBasis_of_det_pos hW)
    hΦ.2.2.2.1⟩
  rw [wordHom_comp_mk, wordHom_comp_mk]
  have e : homologyMatrix c (FreeGroupBasis.ofFreeGroup (Fin g))
      (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift W.u) (FreeGroup.lift W.v) =
      homologyMatrix FreeGroup.of (FreeGroupBasis.ofFreeGroup (Fin g))
        (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift W'.u) (FreeGroup.lift W'.v) := by
    ext q s
    simp only [homologyMatrix, FreeGroup.lift_apply_of, hu, hv, hck]
  unfold IsPositiveBasis
  rw [e]
  exact hW'

/-- The words of a splitting with given slopes, after a change of the slopes by matrices. -/
theorem WordPair.exists_withSlopes_vecMul (U : WordPair g)
    (M : Fin g → SpecialLinearGroup (Fin 2) ℤ) :
    ∃ U' : WordPair g, ∀ (s s' : Fin g → ℤ × ℤ) (hs : ∀ i, IsCoprime (s i).1 (s i).2)
      (hs' : ∀ i, IsCoprime (s' i).1 (s' i).2),
      (∀ i, ![(s i).1, -(s i).2] ᵥ* (M i : Matrix (Fin 2) (Fin 2) ℤ) = ![(s' i).1, -(s' i).2]) →
      (U'.withSlopes s' hs').det = (U.withSlopes s hs).det ∧
        (0 < (U.withSlopes s hs).det → ∀ w, (U'.withSlopes s' hs').IsValue w →
          (U.withSlopes s hs).IsValue w) := by
  obtain ⟨Θ, hΘ, h⟩ := exists_mulEquiv_slopeWord M
  obtain ⟨ε, hε⟩ := exists_det_homologyMatrix_slopeWord g
  have hlift : ∀ (w : Fin (2 * g) → FreeGroup (Fin g)) x,
      FreeGroup.lift (fun k => FreeGroup.lift w (Θ (FreeGroup.of k))) x = FreeGroup.lift w (Θ x) :=
    fun w => DFunLike.congr_fun (FreeGroup.ext_hom _ ((FreeGroup.lift w).comp Θ.toMonoidHom)
      fun k => by simp)
  have hbd : ∀ w : Fin (2 * g) → FreeGroup (Fin g), FreeGroup.lift w (boundaryWord g) = 1 →
      FreeGroup.lift (fun k => FreeGroup.lift w (Θ (FreeGroup.of k))) (boundaryWord g) = 1 :=
    fun w hw => by rw [hlift, hΘ, hw]
  have hsurj : ∀ w : Fin (2 * g) → FreeGroup (Fin g), Surjective (FreeGroup.lift w) →
      Surjective (FreeGroup.lift fun k => FreeGroup.lift w (Θ (FreeGroup.of k))) := fun w hw => by
    rw [funext (hlift w)]
    exact hw.comp Θ.surjective
  refine ⟨⟨_, _, hbd U.u U.hu, hbd U.v U.hv, hsurj U.u U.su, hsurj U.v U.sv⟩,
    fun s s' hs hs' hss => ?_⟩
  obtain ⟨h1, h2⟩ := h s s' hss
  have hdet : (WordPair.withSlopes ⟨_, _, hbd U.u U.hu, hbd U.v U.hv, hsurj U.u U.su,
      hsurj U.v U.sv⟩ s' hs').det = (U.withSlopes s hs).det :=
    (hε _ s' hs').trans ((congrArg (fun d : ℤ => (ε : ℤ) * d) (h2 U.u)).trans (hε U.u s hs).symm)
  exact ⟨hdet, fun hpos w => WordPair.isValue_comp Θ hΘ (fun k => rfl) (fun k => (h1 k).symm) hpos
    (hdet ▸ hpos)⟩

/-- **Reduction to standard slopes.**  Slopes that vary on one handle in a basis `a`, `b` can be
replaced by slopes with the same coordinates in the standard basis, and the slopes of the other
handles by `(1, 0)`. -/
theorem WordPair.exists_withSlopes_update (U : WordPair g) {s : Fin g → ℤ × ℤ} {j : Fin g}
    {a b : ℤ × ℤ} (hs : ∀ i ≠ j, IsCoprime (s i).1 (s i).2) (hab : a.1 * b.2 - a.2 * b.1 = 1) :
    ∃ U' : WordPair g, ∀ (m n : ℤ) (h : ∀ i, IsCoprime (update s j (m • a + n • b) i).1
        (update s j (m • a + n • b) i).2)
      (h' : ∀ i, IsCoprime (update (fun _ => ((1 : ℤ), (0 : ℤ))) j (m, n) i).1
        (update (fun _ => ((1 : ℤ), (0 : ℤ))) j (m, n) i).2),
      (U'.withSlopes _ h').det = (U.withSlopes _ h).det ∧
        (0 < (U.withSlopes _ h).det → ∀ w, (U'.withSlopes _ h').IsValue w →
          (U.withSlopes _ h).IsValue w) := by
  have key : ∀ i, ∃ t : ℤ × ℤ, (update s j a i).1 * t.2 - (update s j a i).2 * t.1 = 1 ∧
      (i = j → t = b) := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · exact ⟨b, by simpa using hab, fun _ => rfl⟩
    · obtain ⟨x, y, hxy⟩ := hs i hi
      exact ⟨(-y, x), by simp only [update_of_ne hi]; linear_combination hxy, fun h => (hi h).elim⟩
  choose t ht htj using key
  let M : Fin g → SpecialLinearGroup (Fin 2) ℤ := fun i =>
    ⟨!![(t i).2, (update s j a i).2; (t i).1, (update s j a i).1], by
      rw [det_fin_two_of]; linear_combination ht i⟩
  obtain ⟨U', hU'⟩ := U.exists_withSlopes_vecMul M
  refine ⟨U', fun m n h h' => hU' _ _ h h' fun i => ?_⟩
  have hi := ht i
  rcases eq_or_ne i j with rfl | hij
  · rw [htj i rfl, update_self] at hi
    ext k
    fin_cases k
    · simp [M, vecMul, dotProduct, htj i rfl]
      linear_combination m * hi
    · simp [M, vecMul, dotProduct, htj i rfl]
      linear_combination -n * hi
  · rw [update_of_ne hij] at hi
    ext k
    fin_cases k
    · simp [M, vecMul, dotProduct, hij]
      linear_combination hi
    · simp [M, vecMul, dotProduct, hij]
      ring

end ComparisonTheorems.Walker
