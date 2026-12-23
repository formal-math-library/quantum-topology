/-
The once-punctured torus: the presentation of its skein algebra by the cyclic commutator relations.
-/
import Canon.Lemmas.SharedLemmas.Switch.TorusCapping.Sorting
import Canon.Lemmas.Skein.Punctured.CrossOnce
import Canon.Lemmas.Skein.Punctured.FreePresentation
import Canon.Lemmas.Skein.Punctured.Presentation
import Canon.Lemmas.Skein.Punctured.Relator

/-!
# Three curves of the once-punctured torus

The classes of the curves of slopes `u`, `v`, `u + ε v` of the once-punctured torus, for a basis
`u`, `v` of the lattice and the sign `ε` of the product rule, present the skein algebra by the
cyclic commutator relations (`Skein.cyclicCommutatorRelators`).  The criterion of
`SharedLemmas.TorusCapping.exists_algEquiv_quotient_of_relators` applies to the filling of the
puncture.  Two simple closed curves which cross once are the first two of such a triple.

## Main results

* `SharedLemmas.TorusCapping.slopeClass_relators`: the cyclic commutator relations.
* `SharedLemmas.TorusCapping.exists_algEquiv_quotient_slopeClass`: the presentation.
* `SharedLemmas.TorusCapping.exists_links_crossOnce`: the curves which cross two given ones once.
-/

open Skein Skein.Punctured Skein.TorusProductToSum
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace SharedLemmas.TorusCapping

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Multiplication by `∂ + k` is injective on the skein algebra of the once-punctured torus,
where `∂` is the class of the loop round the puncture: the algebra is free over the polynomials
in `∂`. -/
theorem injective_punctureClass_add_mul (k : R) :
    Function.Injective fun q : SkeinAlgebra o' R A => (punctureClass o' R A + k • 1) * q := by
  have : T2Space Surface.puncturedTorus := inferInstance
  set b := Module.Basis.mk (linearIndependent_mono o' R A) (span_range_mono o' R A).ge with hb
  set e := b.equiv (Finsupp.basis fun _ : Option (ℕ × Slope) => Polynomial.basisMonomials R)
    ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm) with he
  have hbp : ∀ p, b p = mono o' R A p := fun p => by rw [hb, Module.Basis.mk_apply]
  have heb : ∀ p, e (b p) = Finsupp.single p.2 (Polynomial.X ^ p.1) := fun p => by
    rw [he, Module.Basis.equiv_apply, Finsupp.coe_basis]
    simp [Polynomial.X_pow_eq_monomial]
  have key : e.toLinearMap ∘ₗ LinearMap.mulLeft R (punctureClass o' R A + k • 1) =
      Algebra.lsmul R R _ (Polynomial.X + Polynomial.C k) ∘ₗ e.toLinearMap := by
    refine b.ext fun p => ?_
    have h1 : (punctureClass o' R A + k • 1) * b p = b (p.1 + 1, p.2) + k • b p := by
      rw [hbp, hbp, mono, mono, add_mul, ← mul_assoc, ← pow_succ', smul_one_mul]
    simp [h1, heb, pow_succ', Polynomial.smul_eq_C_mul]
  intro q q' h
  refine e.injective (Finsupp.ext fun j => (Polynomial.monic_X_add_C k).isRegular.left ?_)
  have h1 := (LinearMap.congr_fun key q).symm.trans
    ((congrArg e h).trans (LinearMap.congr_fun key q'))
  exact DFunLike.congr_fun h1 j

variable {o' R A}

/-- **The cyclic commutator relations** hold for the classes of the curves of slopes `u`, `v`,
`u + ε v` of the once-punctured torus, by the product rule for slopes of determinant one. -/
theorem slopeClass_relators {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hP : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      slopeClass o' R A a * slopeClass o' R A b =
        (A : R) • slopeClass o' R A (a + ε • b) +
          ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (a - ε • b))
    {u v : ℤ × ℤ} (huv : u.1 * v.2 - u.2 * v.1 = 1) :
    ∀ r ∈ cyclicCommutatorRelators A
      ![slopeClass o' R A u, slopeClass o' R A v, slopeClass o' R A (u + ε • v)], r = 0 := by
  set S := slopeClass o' R A with hS
  have hneg : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 ∨ a.1 * b.2 - a.2 * b.1 = -1 →
      S (-a) = S a := fun a b h => slopeClass_neg o' R A (isCoprime_left_of_det (w := b) h)
  have hC : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      (A : R) • (S a * S b) - ((A⁻¹ : Rˣ) : R) • (S b * S a) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • S (a + ε • b) := by
    intro a b h
    have h1 := hP b (-a) (by simp only [Prod.fst_neg, Prod.snd_neg]; linarith)
    have h2 : S (b + ε • -a) = S (a - ε • b) ∧ S (b - ε • -a) = S (a + ε • b) := by
      have h3 := hneg (a - b) b (Or.inl (by simp only [Prod.fst_sub, Prod.snd_sub]; linarith))
      rw [neg_sub] at h3
      rcases hε with rfl | rfl
      · simp [← sub_eq_add_neg, h3, add_comm]
      · simp [← sub_eq_add_neg, h3, add_comm]
    rw [hneg a b (Or.inl h), h2.1, h2.2] at h1
    rw [h1, hP a b h]
    simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul, one_smul, sub_smul, sq]
    abel
  have hu := hneg u v (Or.inl huv)
  have hv := hneg v (-u) (Or.inl (by simp only [Prod.fst_neg, Prod.snd_neg]; linarith))
  have hw : ∀ w : ℤ × ℤ, w.1 * v.2 - w.2 * v.1 = 1 → S (-w) = S w := fun w h => hneg w v (Or.inl h)
  rintro _ ⟨i, rfl⟩
  rw [sub_eq_zero]
  rcases hε with rfl | rfl
  · simp only [one_smul] at hC ⊢
    have h1 := hC v (-(u + v)) (by simp; linarith)
    have h2 := hC (u + v) (-u) (by simp; linarith)
    rw [hw (u + v) (by simp; linarith)] at h1
    rw [hu] at h2
    fin_cases i
    · exact hC u v huv
    · simpa [hu] using h1
    · simpa using h2
  · simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hC ⊢
    have h1 := hC v (-(u - v)) (by simp; linarith)
    have h2 := hC (u - v) u (by simp; linarith)
    rw [hw (u - v) (by simp; linarith)] at h1
    fin_cases i
    · exact hC u v huv
    · simpa using h1
    · simpa [hv] using h2

/-- A combination of normal monomials, as the image of an element of the free algebra. -/
theorem linearCombination_normalMonomial {B : Type*} [Ring B] [Algebra R B] (x y w : B)
    (l : NormalIndex →₀ R) :
    Finsupp.linearCombination R (normalMonomial x y w) l =
      FreeAlgebra.lift R ![x, y, w] (Finsupp.linearCombination R
        (normalMonomial (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 1) (FreeAlgebra.ι R 2)) l) := by
  simp [Finsupp.linearCombination_apply, map_finsuppSum, map_normalMonomial]

/-- The normal monomials in three elements which present the skein algebra of the torus are
linearly independent. -/
theorem linearIndependent_normalMonomial {B : Type*} [Ring B] [Algebra R B] {x y w : B}
    (hk : TwoSidedIdeal.ker (FreeAlgebra.lift R ![x, y, w]) =
      TwoSidedIdeal.span (presentationRelations A)) :
    LinearIndependent R (normalMonomial x y w) := by
  obtain ⟨b, hb⟩ := exists_basis_repFamily_torusThreaded
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  have hT := torusThreaded_isThreadedFamily R A
  have hpres := (hT.presentation_of_basis b hb (u := (1, 0)) (v := (0, 1)) (Or.inl (by simp [det]))
    (by simpa [det] using hT.2.2 (1, 0) (0, 1))).2
  refine linearIndependent_iff.2 fun l hl => linearIndependent_iff.1
    (hT.linearIndependent_normalMonomial (hT.hasCoordinates_of_basis b hb)) l ?_
  rw [linearCombination_normalMonomial, ← TwoSidedIdeal.mem_ker, hk] at hl
  rw [linearCombination_normalMonomial, ← TwoSidedIdeal.mem_ker]
  rw [← hpres] at hl
  simpa using hl

/-- **The presentation of the skein algebra of the once-punctured torus** by the classes of the
curves of slopes `u`, `v`, `u + ε v` and the cyclic commutator relations, from the product rule for
slopes of determinant one and the expression of `∂ + A² + A⁻²` in the three classes. -/
theorem exists_algEquiv_quotient_slopeClass
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hP1 : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      slopeClass o' R A a * slopeClass o' R A b =
        (A : R) • slopeClass o' R A (a + ε • b) +
          ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (a - ε • b))
    {u v : ℤ × ℤ} (huv : u.1 * v.2 - u.2 * v.1 = 1) {c : Rˣ} {x : Fin 3 → SkeinAlgebra o' R A}
    (hx : x = ![slopeClass o' R A u, slopeClass o' R A v, slopeClass o' R A (u + ε • v)])
    (hP2 : relator A x = -((c : R) • (punctureClass o' R A +
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • 1))) :
    ∃ e : (TwoSidedIdeal.span (cyclicCommutatorRelators A (FreeAlgebra.ι R))).ringCon.Quotient ≃ₐ[R]
        SkeinAlgebra o' R A, ∀ i, e (RingCon.mk' _ (FreeAlgebra.ι R i)) = x i := by
  have : T2Space Surface.puncturedTorus := inferInstance
  subst hx
  refine exists_algEquiv_quotient_of_relators (slopeClass_relators hε hP1 huv) ?_
    (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective ho) ?_ ?_
    (linearIndependent_normalMonomial
      (presentation_of_slopeClass_mul o' R A ho hε huv (hP1 u v huv) rfl rfl rfl).2)
  · have h1 := adjoin_slopeClass_eq_top o' R A hε hP1 huv hP2
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift, ← h1]
    exact congrArg _ (Set.ext fun _ => by simp [or_comm, or_left_comm])
  · intro q q' h
    have h1 := h
    simp only [hP2, neg_mul, neg_inj, smul_mul_assoc] at h1
    exact injective_punctureClass_add_mul o' R A _ (smul_left_cancel c h1)
  · have h1 : punctureClass o' R A + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • 1 ∈
        TwoSidedIdeal.ker (SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val
          Subtype.val_injective ho) := by
      rw [ker_mapAlgHom_val o' R A ho]
      exact TwoSidedIdeal.subset_span rfl
    rw [hP2, map_neg, map_smul, (TwoSidedIdeal.mem_ker _).1 h1, smul_zero, neg_zero]

variable (o' R A)

/-- **The curves which cross two given curves once.**  Let two simple closed curves of the
once-punctured torus cross once, and let `ε` be a sign.  Their classes are those of the curves of
slopes `u`, `v` of determinant one.  Up to isotopy exactly two simple closed curves cross both of
them once, and their classes are those of the curves of slopes `u + ε v` and `u - ε v`. -/
theorem exists_links_crossOnce {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (K₁ K₂ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
    (h : Surface.CrossOnce K₁.carrier K₂.carrier) :
    ∃ (u v : ℤ × ℤ) (K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1),
      u.1 * v.2 - u.2 * v.1 = 1 ∧
      curveClass o' R A K₁.carrier = slopeClass o' R A u ∧
      curveClass o' R A K₂.carrier = slopeClass o' R A v ∧
      curveClass o' R A K₃.carrier = slopeClass o' R A (u + ε • v) ∧
      curveClass o' R A K₄.carrier = slopeClass o' R A (u - ε • v) ∧
      Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier ∧
      Surface.CrossOnce K₄.carrier K₁.carrier ∧ Surface.CrossOnce K₄.carrier K₂.carrier ∧
      ¬ Surface.IsotopicB K₃.carrier K₄.carrier ∧
      ∀ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
        Surface.CrossOnce K.carrier K₁.carrier → Surface.CrossOnce K.carrier K₂.carrier →
          Surface.IsotopicB K.carrier K₃.carrier ∨ Surface.IsotopicB K.carrier K₄.carrier := by
  obtain ⟨c₁, u, hc₁, hK₁⟩ := exists_isPLoop_of_link K₁
  obtain ⟨c₂, v, hc₂, hK₂, huv⟩ : ∃ (c₂ : ℝ → ℝ × ℝ) (v : ℤ × ℤ), IsPLoop c₂ v ∧
      pSet ![c₂] = K₂.carrier ∧ u.1 * v.2 - u.2 * v.1 = 1 := by
    obtain ⟨c, v, hc, hK⟩ := exists_isPLoop_of_link K₂
    rcases det_eq_one_or_neg_one_of_crossOnce hc₁ hc (by rwa [hK₁, hK]) with hd | hd
    · exact ⟨c, v, hc, hK, hd⟩
    · exact ⟨_, -v, hc.reverse, (pSet_reverse c).trans hK, by simp; linarith⟩
  obtain ⟨c₃, c₄, hc₃, hc₄, h31, h32, h41, h42⟩ : ∃ c₃ c₄ : ℝ → ℝ × ℝ,
      IsPLoop c₃ (u + ε • v) ∧ IsPLoop c₄ (u - ε • v) ∧
      Surface.CrossOnce (pSet ![c₃]) (pSet ![c₁]) ∧ Surface.CrossOnce (pSet ![c₃]) (pSet ![c₂]) ∧
      Surface.CrossOnce (pSet ![c₄]) (pSet ![c₁]) ∧
      Surface.CrossOnce (pSet ![c₄]) (pSet ![c₂]) := by
    obtain ⟨c₃, c₄, hc₃, hc₄, h31, h32, h41, h42⟩ :=
      exists_isPLoop_crossOnce hc₁ hc₂ (by rwa [hK₁, hK₂])
    rcases hε with rfl | rfl
    · exact ⟨c₃, c₄, by rwa [one_smul], by rwa [one_smul], h31, h32, h41, h42⟩
    · exact ⟨c₄, c₃, by rwa [neg_one_smul, ← sub_eq_add_neg],
        by rwa [neg_one_smul, sub_neg_eq_add], h41, h42, h31, h32⟩
  obtain ⟨K₃, -, hK₃⟩ := hc₃.exists_link
  obtain ⟨K₄, -, hK₄⟩ := hc₄.exists_link
  have hclass : ∀ {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}, IsPLoop c w → w.1 * v.2 - w.2 * v.1 = 1 →
      curveClass o' R A (pSet ![c]) = slopeClass o' R A w := by
    intro c w hc hw
    refine hc.pClass_eq_slopeClass o' R A ?_
    rintro rfl
    simp at hw
  have hv : v ≠ 0 := by
    rintro rfl
    simp at huv
  refine ⟨u, v, K₃, K₄, huv, ?_⟩
  rw [← hK₁, ← hK₂, hK₃, hK₄]
  refine ⟨hclass hc₁ huv, hc₂.pClass_eq_slopeClass o' R A hv, hclass hc₃ (by simp; linarith),
    hclass hc₄ (by simp; linarith), h31, h32, h41, h42,
    hc₃.not_isotopic_of_det_ne_zero hc₄ ?_, fun K h1 h2 => ?_⟩
  · have e : (u + ε • v).1 * (u - ε • v).2 - (u + ε • v).2 * (u - ε • v).1 = -2 * ε := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      linear_combination -2 * ε * huv
    rw [e]
    rcases hε with rfl | rfl <;> norm_num
  · obtain ⟨c, w, hc, hK⟩ := exists_isPLoop_of_link K
    rw [← hK] at h1 h2 ⊢
    have hd1 := det_eq_one_or_neg_one_of_crossOnce hc hc₁ h1
    have hd2 := det_eq_one_or_neg_one_of_crossOnce hc hc₂ h2
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hd1
    have e : w = (w.1 * v.2 - w.2 * v.1) • u - (w.1 * u.2 - w.2 * u.1) • v := by
      ext
      · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        linear_combination -w.1 * huv
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        linear_combination -w.2 * huv
    have key : (u + ε • v = w ∨ u + ε • v = -w) ∨ (u - ε • v = w ∨ u - ε • v = -w) := by
      rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hε with rfl | rfl <;>
        rw [h1, h2] at e <;> simp [e, sub_eq_add_neg, add_comm]
    exact key.imp (hc.isotopic_of_eq_or_eq_neg hc₃ hw) (hc.isotopic_of_eq_or_eq_neg hc₄ hw)

end SharedLemmas.TorusCapping
