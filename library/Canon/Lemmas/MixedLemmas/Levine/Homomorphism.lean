/-
Levine's homomorphism from the knot concordance group.
-/
import Canon.Lemmas.AlgebraicConcordance.BlockForm
import Canon.Lemmas.AlgebraicConcordance.Metaboliser
import Canon.Lemmas.Knot.ConcordanceGroup.Basic
import Canon.Lemmas.Knot.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.Knot.SeifertSurfaceChain
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.Unknot
import Canon.Lemmas.MixedLemmas.Levine.SEquivalentForms
import Canon.Lemmas.MixedLemmas.Levine.SumMatrix

/-!
# Levine's homomorphism

The class of the Seifert forms of a knot in the algebraic concordance group does not depend on the
Seifert surface, is additive under connected sum and vanishes exactly for the algebraically slice
knots, among them the slice knots.  So it defines a homomorphism from the knot concordance group,
whose kernel consists of the classes of the algebraically slice knots.

## Main results

* `MixedLemmas.Levine.existsUnique_hom`: the homomorphism.
* `MixedLemmas.Levine.coe_ker_eq`: its kernel.
-/

open Knot Matrix Metric Module
open scoped Manifold

namespace MixedLemmas.Levine

variable {K K' K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The Seifert form of a knot is an abstract Seifert form. -/
theorem isSeifertForm_toBilin' {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix K S) : (Matrix.toBilin' S).IsSeifertForm := by
  refine ⟨r, Pi.basisFun ℤ (Fin r), ?_⟩
  have e : LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin r))
      (Matrix.toBilin' S - (Matrix.toBilin' S).flip) = S - S.transpose := by
    ext i j
    simp
  rw [e]
  exact hS.isUnit_det_sub_transpose

/-- **Two Seifert matrices of a knot are related** by every relation closed under congruences and
enlargements. -/
theorem rel_of_isSphereSeifertMatrix
    {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
    (hR : IsSEquivClosed R) {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} {W : Matrix (Fin m) (Fin m) ℤ}
    (hV : IsSphereSeifertMatrix K V) (hW : IsSphereSeifertMatrix K W) : R V W := by
  obtain ⟨k, F, ν, hk, ⟨hF, hν, hν1, ho⟩, a, S, P, hsm, hb, hS, hP, rfl⟩ := hV
  obtain ⟨k', F', ν', hk', ⟨hF', hν', hν1', ho'⟩, a', S', P', hsm', hb', hS', hP', rfl⟩ := hW
  obtain ⟨G, μ, hG, hGS⟩ := isSeifertMatrix_of_curves hF hν hν1 ho hsm hb hS
  obtain ⟨G', μ', ⟨hT, hint, hedge, hμ, hμ1, hor⟩, hGS'⟩ :=
    isSeifertMatrix_of_curves hF' hν' hν1' ho' hsm' hb' hS'
  obtain ⟨H, η, hH, hHS⟩ := exists_seifertSurface_of_isotopic
    (Link.isotopic_of_isotopic_toSphere_both hk' hk) hT hint hedge hμ hμ1 hor hGS'
  have hcongr : ∀ {l : ℕ} (A Q : Matrix (Fin l) (Fin l) ℤ), IsUnit Q.det →
      R A (Q.transpose * A * Q) := fun A Q hQ =>
    hR.congr A Q Q⁻¹ (mul_nonsing_inv Q hQ) (nonsing_inv_mul Q hQ)
  exact hR.trans (hR.symm (hcongr S P hP))
    (hR.trans (rel_of_isOrientedSurface hR hG hH hGS hHS) (hcongr S' P' hP'))

/-- **The class of the Seifert form does not depend on the Seifert surface.** -/
theorem mk_eq_mk {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} {W : Matrix (Fin m) (Fin m) ℤ}
    (hV : IsSphereSeifertMatrix K V) (hW : IsSphereSeifertMatrix K W) :
    AlgebraicConcordanceGroup.mk ⟨n, Matrix.toBilin' V, isSeifertForm_toBilin' hV⟩ =
      AlgebraicConcordanceGroup.mk ⟨m, Matrix.toBilin' W, isSeifertForm_toBilin' hW⟩ := by
  have key : ∀ {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ),
      LinearMap.BilinForm.ratForm (Matrix.toBilin' S) = rationalForm S := fun S => by
    rw [LinearMap.BilinForm.ratForm, LinearMap.BilinForm.toMatrix'_toBilin']
    rfl
  refine Quotient.sound ((LinearMap.BilinForm.isAlgebraicallyConcordant_iff_witt _ _).2 ?_)
  rw [key, key]
  refine (rel_of_isSphereSeifertMatrix isSEquivClosed_witt hV hW).2 ?_
  rw [← key]
  exact (isSeifertForm_toBilin' hV).isSkewUnimodular

/-- The classes of the Seifert forms of the knots, as a map. -/
theorem exists_map : ∃ l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
    AlgebraicConcordanceGroup, ∀ K (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ),
      IsSphereSeifertMatrix K S → ∃ h : (Matrix.toBilin' S).IsSeifertForm,
        l K = AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, h⟩ := by
  choose r S hS using exists_isSphereSeifertMatrix_of_knot
  exact ⟨fun K => AlgebraicConcordanceGroup.mk ⟨r K, Matrix.toBilin' (S K),
    isSeifertForm_toBilin' (hS K)⟩, fun K _ _ h => ⟨isSeifertForm_toBilin' h, mk_eq_mk (hS K) h⟩⟩

/-- A class vanishes exactly when the form is metabolic. -/
theorem mk_eq_zero_iff (U : AbstractSeifertForm) :
    AlgebraicConcordanceGroup.mk U = 0 ↔ U.form.IsMetabolic :=
  (AlgebraicConcordanceGroup.mk_eq_zero_iff_hasMetaboliser U).trans
    (LinearMap.BilinForm.isMetabolic_iff_hasMetaboliser U.form
      (LinearMap.BilinForm.ratIncl _) LinearMap.BilinForm.ratIncl_injective
      LinearMap.BilinForm.exists_ratIncl_eq _ (LinearMap.BilinForm.ratForm_ratIncl _)).symm

/-- **A knot is algebraically slice exactly when the class of its Seifert forms vanishes.** -/
theorem isAlgebraicallySlice_iff {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix K S) : IsAlgebraicallySlice K ↔
      AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, isSeifertForm_toBilin' hS⟩ = 0 := by
  constructor
  · rintro ⟨g, V, hV, M, N, hMN, hM, h0⟩
    rw [mk_eq_mk hS hV, mk_eq_zero_iff]
    have hN : finrank ℤ M = finrank ℤ N := by
      have h := (Submodule.prodEquivOfIsCompl M N hMN).finrank_eq
      rw [finrank_prod, hM, finrank_pi, Fintype.card_fin] at h
      omega
    exact ⟨M, N, hMN, ⟨LinearEquiv.ofFinrankEq _ _ hN⟩, fun x hx y hy =>
      (Matrix.toBilin'_apply' V x y).trans (h0 x hx y hy)⟩
  · intro h
    obtain ⟨M, N, hMN, ⟨e⟩, h0⟩ : (Matrix.toBilin' S).IsMetabolic := (mk_eq_zero_iff _).1 h
    obtain ⟨g, hM⟩ : ∃ g, finrank ℤ M = g := ⟨_, rfl⟩
    obtain rfl : r = 2 * g := by
      have h := (Submodule.prodEquivOfIsCompl M N hMN).finrank_eq
      rw [finrank_prod, ← e.finrank_eq, hM, finrank_pi, Fintype.card_fin] at h
      omega
    exact ⟨g, S, hS, M, N, hMN, hM, fun x hx y hy =>
      (Matrix.toBilin'_apply' S x y).symm.trans (h0 x hx y hy)⟩

/-- Slice knots are algebraically slice. -/
theorem isAlgebraicallySlice_of_concordant (h : Concordant K unknot.toSphere) :
    IsAlgebraicallySlice K :=
  IsSolvable.isAlgebraicallySlice (n := 0) ((isSolvable_unknot_toSphere 1).of_concordant h.symm)

variable {l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → AlgebraicConcordanceGroup}
  (hl : ∀ K (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K S →
    ∃ h : (Matrix.toBilin' S).IsSeifertForm,
      l K = AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, h⟩)

include hl

/-- The class of a knot vanishes exactly when the knot is algebraically slice. -/
theorem eq_zero_iff (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    l K = 0 ↔ IsAlgebraicallySlice K := by
  obtain ⟨r, S, hS⟩ := exists_isSphereSeifertMatrix_of_knot K
  obtain ⟨h, e⟩ := hl K r S hS
  rw [e, isAlgebraicallySlice_iff hS]

/-- **The class of a connected sum is the sum of the classes.** -/
theorem eq_add (h : IsSphereConnectedSum K₁ K₂ K) : l K = l K₁ + l K₂ := by
  obtain ⟨r₁, r₂, A₁, A₂, h₁, h₂, hA⟩ := exists_isSphereSeifertMatrix_fromBlocks h
  obtain ⟨i₁, e₁⟩ := hl _ _ _ h₁
  obtain ⟨i₂, e₂⟩ := hl _ _ _ h₂
  obtain ⟨i, e⟩ := hl _ _ _ hA
  rw [e, e₁, e₂]
  have h := congrArg Matrix.toBilin' (AbstractSeifertForm.toMatrix'_add
    ⟨r₁, Matrix.toBilin' A₁, i₁⟩ ⟨r₂, Matrix.toBilin' A₂, i₂⟩)
  rw [Matrix.toBilin'_toMatrix', LinearMap.BilinForm.toMatrix'_toBilin',
    LinearMap.BilinForm.toMatrix'_toBilin'] at h
  exact Quotient.sound (LinearMap.BilinForm.IsAlgebraicallyConcordant.of_isometry
    (LinearEquiv.refl ℤ _) fun x y => LinearMap.congr_fun₂ h x y)

/-- Concordant knots have the same class. -/
theorem eq_of_concordant (h : Concordant K K') : l K = l K' := by
  obtain ⟨G, _, c, hc⟩ := exists_isConcordanceGroup
  obtain ⟨J, hJ⟩ := hc.surjective (-c K)
  obtain ⟨L, hL, e⟩ := hc.exists_map_eq_add K J
  obtain ⟨L', hL', e'⟩ := hc.exists_map_eq_add K' J
  have h0 : ∀ L, c L = 0 → l L = 0 := fun L h =>
    (eq_zero_iff hl L).2 (isAlgebraicallySlice_of_concordant (hc.map_eq_zero_iff.1 h))
  have h1 := (eq_add hl hL).symm.trans (h0 L (by rw [e, hJ, add_neg_cancel]))
  have h2 := (eq_add hl hL').symm.trans (h0 L' (by
    rw [e', hJ, ← (hc.eq_iff_concordant K K').2 h, add_neg_cancel]))
  exact add_right_cancel (h1.trans h2.symm)

omit hl

variable {G : Type*} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}

/-- **Levine's homomorphism**: there is exactly one homomorphism from the knot concordance group to
the algebraic concordance group that sends the class of every knot to the class of each of its
Seifert forms. -/
theorem existsUnique_hom (hc : IsConcordanceGroup G c) :
    ∃! φ : G →+ AlgebraicConcordanceGroup, ∀ K (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ),
      IsSphereSeifertMatrix K S → ∃ h : (Matrix.toBilin' S).IsSeifertForm,
        φ (c K) = AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, h⟩ := by
  obtain ⟨l, hl⟩ := exists_map
  obtain ⟨φ, hφ, huniq⟩ := hc.existsUnique_addMonoidHom l (fun K K' => eq_of_concordant hl)
    fun K₁ K₂ K => eq_add hl
  refine ⟨φ, fun K r S hS => by rw [hφ]; exact hl K r S hS, fun ψ hψ => huniq ψ fun K => ?_⟩
  obtain ⟨r, S, hS⟩ := exists_isSphereSeifertMatrix_of_knot K
  obtain ⟨_, e⟩ := hψ K r S hS
  obtain ⟨_, e'⟩ := hl K r S hS
  exact e.trans e'.symm

/-- **The kernel of Levine's homomorphism** consists of the classes of the algebraically slice
knots. -/
theorem coe_ker_eq (hc : IsConcordanceGroup G c) {φ : G →+ AlgebraicConcordanceGroup}
    (hφ : ∀ K (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K S →
      ∃ h : (Matrix.toBilin' S).IsSeifertForm,
        φ (c K) = AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, h⟩) :
    (φ.ker : Set G) = c '' {K | IsAlgebraicallySlice K} := by
  ext g
  constructor
  · intro hg
    obtain ⟨K, rfl⟩ := hc.surjective g
    exact ⟨K, (eq_zero_iff (l := fun K => φ (c K)) hφ K).1 hg, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    exact (eq_zero_iff (l := fun K => φ (c K)) hφ K).2 hK

end MixedLemmas.Levine
