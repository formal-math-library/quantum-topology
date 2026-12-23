/-
The classes of a word inside the ring of its configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Lefschetz
import Canon.Lemmas.QuantumGroup.Positivity.Word.Degree

/-!
# The retraction onto the classes of a word

Every class of the configuration of a word pairs with the classes of the polynomials in the line
layer like one of these classes.  So these classes are a self-adjoint retract of the ring of the
configuration, linear over them, and one of their classes vanishes when it pairs to zero with
all of them.

## Main definitions and results

* `QuantumGroup.PositivityRoute.wordClass`
* `QuantumGroup.PositivityRoute.wordClass_eq_zero_iff`
* `QuantumGroup.PositivityRoute.exists_wordRetraction`
-/

open Finset HodgeRiemann MvPolynomial

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} (w : Word ν)
  (N : ℕ)

/-- The ring of the configuration of a word. -/
abbrev WordRing : Type := (Stage.tower ν N).config.CohomologyRing (wordArrows C w N)

/-- The class of a polynomial in the line layer. -/
noncomputable def wordClass :
    Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) →ₐ[ℝ] WordRing C w N :=
  (Ideal.Quotient.mkₐ ℝ _).comp (wordMap ν N)

/-- The configuration of a word as a Lefschetz algebra. -/
noncomputable abbrev wordLefschetz : LefschetzAlgebra (WordRing C w N) :=
  (isValidWith_word C w).lefschetz

theorem deg_mk (f : MvPolynomial (Stage.tower ν N).config.Gen ℝ) :
    (wordLefschetz C w N).deg (Ideal.Quotient.mk _ f) =
      (Stage.tower ν N).config.degree (wordArrows C w N) f :=
  rfl

variable {N}

/-- The degree of a class is the trace. -/
theorem deg_wordClass (hN : 0 < N) (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    (wordLefschetz C w N).deg (wordClass C w N f) = wordTrace C w N f :=
  degree_wordMap C N w hN f

/-- The value of a polynomial in the classes of the nodes alone. -/
theorem polyValue_rename_inl (g : MvPolynomial (Fin (Stage.tower ν N).numNodes) ℝ) {k : ℕ}
    (p : (Stage.tower ν N).config.FlagPoint) :
    (Stage.tower ν N).config.polyValue k p (rename Sum.inl g) =
      Polynomial.C (MvPolynomial.aeval
        ((Stage.tower ν N).nodeValue (scalarCoord ν N k) p.1.2) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [Configuration.polyValue, Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℝ ((Stage.tower ν N).config.Scalar k)
        (Polynomial ((Stage.tower ν N).config.Scalar k))]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f r hf =>
    simp only [map_mul, rename_X, MvPolynomial.aeval_X, hf]
    congr 1
    simp [Configuration.polyValue, Configuration.nodeValue, Configuration.chern, Stage.nodeValue,
      Configuration.upSet]

theorem layerSum_C_mul {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
    {c : Configuration X V} {k : ℕ} (arr : Fin k → c.Arrow) (p : c.FlagPoint) (a : c.Scalar k)
    (Q : Polynomial (c.Scalar k)) :
    Configuration.layerSum arr p (Polynomial.C a * Q) = a * Configuration.layerSum arr p Q := by
  simp only [Configuration.layerSum, Polynomial.eval_mul, Polynomial.eval_C, mul_sum, mul_div_assoc]

/-- A class of the nodes alone pairs with the classes of the word like one of them. -/
theorem exists_localSum_rename_mul_eq (g : MvPolynomial (Fin (Stage.tower ν N).numNodes) ℝ) :
    ∃ π : MvPolynomial (Var ν ⊕ Var ν) ℝ, ∀ f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ),
      (Stage.tower ν N).config.localSum (wordArrows C w N) (rename Sum.inl g * wordMap ν N f) =
        (Stage.tower ν N).config.localSum (wordArrows C w N)
          (wordMap ν N (Polynomial.C π * f)) := by
  obtain ⟨π, hπ⟩ := exists_kernel_total (scalarCoord ν N (Fintype.card (QuiverArrow C)))
    (scalarCoord_injective _) g
  refine ⟨π, fun f => ?_⟩
  rw [Configuration.localSum_eq_integral, Configuration.localSum_eq_integral,
    Configuration.integral, Configuration.integral]
  have h1 : ∀ p : (Stage.tower ν N).config.FlagPoint,
      Configuration.layerSum (wordArrows C w N) p
        ((Stage.tower ν N).config.polyValue _ p (rename Sum.inl g * wordMap ν N f)) =
      MvPolynomial.aeval ((Stage.tower ν N).nodeValue (scalarCoord ν N _) p.1.2) g *
        paramEval C N ((Stage.tower ν N).start p.1.2) ((Stage.tower ν N).pos p.1.2)
          (paramTrace C N w f) := fun p => by
    rw [map_mul, polyValue_rename_inl, layerSum_C_mul, layerSum_wordMap]
  have h2 : ∀ p : (Stage.tower ν N).config.FlagPoint,
      Configuration.layerSum (wordArrows C w N) p
        ((Stage.tower ν N).config.polyValue _ p (wordMap ν N (Polynomial.C π * f))) =
      evalPair (scalarCoord ν N _) ((Stage.tower ν N).start p.1.2)
          ((Stage.tower ν N).pos p.1.2) π *
        paramEval C N ((Stage.tower ν N).start p.1.2) ((Stage.tower ν N).pos p.1.2)
          (paramTrace C N w f) := fun p => by
    rw [polyValue_wordMap, Polynomial.map_mul, Polynomial.map_C, layerSum_C_mul,
      ← polyValue_wordMap, layerSum_wordMap]
    rfl
  simp only [h1, h2]
  rw [flagSum_word ν N _ fun q => MvPolynomial.aeval
      ((Stage.tower ν N).nodeValue (scalarCoord ν N _) q) g *
      paramEval C N ((Stage.tower ν N).start q) ((Stage.tower ν N).pos q) (paramTrace C N w f),
    flagSum_word ν N _ fun q => evalPair (scalarCoord ν N _) ((Stage.tower ν N).start q)
      ((Stage.tower ν N).pos q) π *
      paramEval C N ((Stage.tower ν N).start q) ((Stage.tower ν N).pos q) (paramTrace C N w f)]
  exact hπ fun x y => paramEval C N x y (paramTrace C N w f)

/-- Every class pairs with the classes of the word like one of them. -/
theorem exists_deg_mul_eq (x : WordRing C w N) :
    ∃ q : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ), ∀ f,
      (wordLefschetz C w N).deg (x * wordClass C w N f) =
        (wordLefschetz C w N).deg (wordClass C w N (q * f)) := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction G using MvPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨q, hq⟩ := ha
    obtain ⟨q', hq'⟩ := hb
    exact ⟨q + q', fun f => by rw [map_add, add_mul, map_add, hq, hq', add_mul, map_add, map_add]⟩
  | monomial d a =>
    let g : MvPolynomial (Fin (Stage.tower ν N).numNodes) ℝ :=
      monomial (Finsupp.equivFunOnFinite.symm fun r => d (Sum.inl r)) a
    obtain ⟨π, hπ⟩ := exists_localSum_rename_mul_eq C w g
    refine ⟨Polynomial.C π * Polynomial.X ^ d (Sum.inr (Sum.inr ())), fun f => ?_⟩
    have hG : monomial d a =
        rename Sum.inl g * X (Sum.inr (Sum.inr ())) ^ d (Sum.inr (Sum.inr ())) := by
      simp only [g, rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
      congr 2
      ext v
      rcases v with r | e | u
      · simp [Finsupp.mapDomain_apply Sum.inl_injective]
      · exact e.elim0
      · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
        simp
    rw [wordClass, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_mul, deg_mk,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, deg_mk]
    have hloc := hπ (Polynomial.X ^ d (Sum.inr (Sum.inr ())) * f)
    rw [map_mul (wordMap ν N) (Polynomial.X ^ _), map_pow, wordMap_X, ← mul_assoc (rename _ g),
      ← hG] at hloc
    have hcongr : ∀ {A B}, (Stage.tower ν N).config.localSum (wordArrows C w N) A =
        (Stage.tower ν N).config.localSum (wordArrows C w N) B →
        (Stage.tower ν N).config.degree (wordArrows C w N) A =
          (Stage.tower ν N).config.degree (wordArrows C w N) B := fun {A B} h => by
      obtain ⟨P, hP⟩ := (isValidWith_word C w).exists_localSum_eq A
      rw [Configuration.degree_eq hP, Configuration.degree_eq (h ▸ hP)]
    rw [mul_assoc (Polynomial.C π)]
    exact hcongr hloc

/-- A class of the word vanishes when its traces with all polynomials vanish. -/
theorem wordClass_eq_zero_iff (hN : 0 < N) (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    wordClass C w N f = 0 ↔ ∀ q, wordTrace C w N (f * q) = 0 := by
  constructor
  · intro h q
    rw [← deg_wordClass C w hN, map_mul, h, zero_mul, map_zero]
  · intro h
    refine (wordLefschetz C w N).perfect _ fun x => ?_
    obtain ⟨q, hq⟩ := exists_deg_mul_eq C w x
    rw [mul_comm, hq, deg_wordClass C w hN, mul_comm q]
    exact h q

/-- The classes of the coordinates are homogeneous of degree `1`. -/
theorem isHomogeneous_coordClass (v : Var ν ⊕ Var ν) :
    (coordClass ν N v).IsHomogeneous 1 := by
  have h : ∀ o, ((Stage.tower ν N).config.nodeClass o).IsHomogeneous 1 := fun o => by
    cases o with
    | none => exact isHomogeneous_zero _ _ _
    | some r => exact isHomogeneous_X _ _
  rcases v with v | v <;> exact (h _).sub (h _)

/-- The classes of the word are spanned by homogeneous ones. -/
theorem mem_iSup_range_inf_gr (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    wordClass C w N f ∈
      ⨆ n, LinearMap.range (wordClass C w N).toLinearMap ⊓ (wordLefschetz C w N).gr n := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | monomial k c =>
    induction c using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial d r =>
      refine Submodule.mem_iSup_of_mem (d.degree + k) ⟨⟨_, rfl⟩, ?_⟩
      rw [wordClass, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, wordMap_C, wordMap_X]
      refine Configuration.mk_mem_gradePiece (IsHomogeneous.mul ?_ (isHomogeneous_X_pow _ k))
      rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.degree_apply]
      have := (isHomogeneous_C (Stage.tower ν N).config.Gen r).mul (IsHomogeneous.prod d.support
        (fun v => coordClass ν N v ^ d v) (fun v => d v) fun v _ => by
          simpa using (isHomogeneous_coordClass (N := N) v).pow (d v))
      simpa [Finsupp.prod] using this

/-- The classes of a word are a self-adjoint graded retract, linear over them. -/
theorem exists_wordRetraction :
    ∃ p : Module.End ℝ (WordRing C w N), (∀ x, ∃ f, p x = wordClass C w N f) ∧
      (∀ f, p (wordClass C w N f) = wordClass C w N f) ∧
      (∀ f x, p (wordClass C w N f * x) = wordClass C w N f * p x) ∧
      (∀ x y, (wordLefschetz C w N).deg (p x * y) = (wordLefschetz C w N).deg (x * p y)) ∧
      ∀ n, ∀ x ∈ (wordLefschetz C w N).gr n, p x ∈ (wordLefschetz C w N).gr n := by
  classical
  set L := wordLefschetz C w N with hL
  set φ := wordClass C w N with hφ
  have hex : ∀ x, ∃ q, ∀ f, L.deg (x * φ f) = L.deg (φ q * φ f) := fun x =>
    (exists_deg_mul_eq C w x).imp fun q hq f => by rw [← map_mul]; exact hq f
  choose q hq using hex
  have huniq : ∀ {x : WordRing C w N} {a : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)},
      (∀ f, L.deg (x * φ f) = L.deg (φ a * φ f)) → φ (q x) = φ a := by
    intro x a ha
    refine sub_eq_zero.1 (L.perfect _ fun y => ?_)
    rw [mul_comm, ← map_sub, hq y (q x - a), map_sub, mul_sub, map_sub,
      mul_comm (φ (q y)) (φ (q x)),
      mul_comm (φ (q y)) (φ a), ← hq x, ← ha, sub_self]
  let p : Module.End ℝ (WordRing C w N) :=
    { toFun := fun x => φ (q x)
      map_add' := fun x y => by
        rw [← map_add]
        exact huniq fun f => by
          rw [add_mul, map_add, hq x, hq y, ← map_add, ← add_mul, map_add φ]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← map_smul φ r (q x)]
        exact huniq fun f => by
          rw [map_smul φ, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hq x] }
  have hfix : ∀ f, p (φ f) = φ f := fun f => huniq fun _ => rfl
  have hgr : ∀ n, ∀ x ∈ L.gr n, p x ∈ L.gr n := by
    intro n x hx
    have hmem : p x ∈ ⨆ m, LinearMap.range φ.toLinearMap ⊓ L.gr m :=
      mem_iSup_range_inf_gr C w _
    obtain ⟨y, hy⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ _).1 hmem
    rw [← hy]
    refine sum_mem fun m hm => ?_
    by_cases hmn : m = n
    · exact hmn ▸ (y m).2.2
    convert zero_mem (L.gr n) using 1
    obtain ⟨a, ha⟩ := (y m).2.1
    refine L.perfect _ fun z => ?_
    beta_reduce
    rw [← ha, mul_comm]
    change L.deg (z * φ a) = 0
    rw [hq z a, mul_comm]
    have hspan : φ (q z) ∈ ⨆ j, LinearMap.range φ.toLinearMap ⊓ L.gr j :=
      mem_iSup_range_inf_gr C w _
    generalize φ (q z) = b at hspan ⊢
    induction hspan using Submodule.iSup_induction' with
    | zero => simp
    | add b b' _ _ h h' => rw [mul_add, map_add, h, h', add_zero]
    | mem j b hb =>
      obtain ⟨⟨b', rfl⟩, hbj⟩ := hb
      let := L.graded
      by_cases hmj : m + j = L.dim
      · have hyb : ∀ i, i ≠ m → L.deg ((y i : WordRing C w N) * φ b') = 0 := fun i hi =>
          L.deg_eq_zero (i + j) (by omega) _ (SetLike.mul_mem_graded (y i).2.2 hbj)
        have hxb : L.deg (p x * φ b') = 0 := by
          rw [show p x = φ (q x) from rfl, ← hq x]
          exact L.deg_eq_zero (n + j) (by omega) _ (SetLike.mul_mem_graded hx hbj)
        rw [← hy, DFinsupp.sum, sum_mul, map_sum, sum_eq_single m (fun i _ hi => hyb i hi)
          (fun h => absurd hm h)] at hxb
        rw [← ha] at hxb
        exact hxb
      · exact L.deg_eq_zero (m + j) hmj _ (SetLike.mul_mem_graded (ha ▸ (y m).2.2) hbj)
  refine ⟨p, fun x => ⟨q x, rfl⟩, hfix, fun f x => ?_, fun x y => ?_, hgr⟩
  · show φ (q _) = φ f * φ (q x)
    rw [← map_mul]
    exact huniq fun g => by
      rw [mul_comm (φ f), mul_assoc, ← map_mul, hq x, ← map_mul, ← map_mul]
      congr 2
      ring
  · calc L.deg (p x * y) = L.deg (φ (q y) * φ (q x)) := by
          rw [mul_comm]; exact hq y (q x)
      _ = L.deg (x * p y) := by rw [mul_comm]; exact (hq x (q y)).symm

end QuantumGroup.PositivityRoute
