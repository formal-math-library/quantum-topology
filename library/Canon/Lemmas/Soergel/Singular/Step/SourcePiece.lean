import Canon.Lemmas.Soergel.Singular.GeneratedPieces
import Canon.Lemmas.Soergel.Singular.Split.Extend
import Canon.Lemmas.Soergel.Singular.Step.Source
import Canon.Lemmas.Soergel.Singular.Step.Values

/-!
# The degrees in the source of the step in `b`

A homogeneous element of a ring of two crossings goes to its bidegree in the complex, and the
elements `β ^ m ξ(Y)` of the terms, for monomials `ξ`, generate the complex over the two ends.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.sourceSingleZero_mem`, `Soergel.Singular.sourceSingleOne_mem`.
* `Soergel.Singular.sourceGenerator_mem`, `Soergel.Singular.mem_span_sourceGenerator`.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (a c i : ℕ)

/-- The part of degree `d` of a ring of two crossings. -/
def stepPiece (r : MvPolynomial (StepGen a c i) k) (d : ℤ) :
    Submodule k (StepRing k a c i r) :=
  (MvPolynomial.weightedHomogeneousSubmodule k (stepWeight a c i) d).map
    (Ideal.Quotient.mkₐ k (stepIdeal k a c i r)).toLinearMap

instance gradedMonoid_stepPiece (r : MvPolynomial (StepGen a c i) k) :
    SetLike.GradedMonoid (stepPiece k a c i r) where
  one_mem := ⟨1, MvPolynomial.isWeightedHomogeneous_one k _, map_one (Ideal.Quotient.mkₐ k _)⟩
  mul_mem := by
    rintro d d' _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, map_mul (Ideal.Quotient.mkₐ k _) _ _⟩

variable {k a c i}

theorem stepIncl_mem {r : MvPolynomial (StepGen a c i) k} {d : ℤ} {x : SquareRing k a c i}
    (hx : x ∈ squarePiece k a c i d) : stepIncl r x ∈ stepPiece k a c i r d := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨MvPolynomial.rename Sum.inl f, ?_, (stepIncl_mk r f).symm⟩
  exact isWeightedHomogeneous_rename_of_eq (fun _ => rfl) hf

theorem stepBeta_mem (r : MvPolynomial (StepGen a c i) k) :
    stepBeta r ∈ stepPiece k a c i r 2 := by
  refine ⟨MvPolynomial.X (.inr false), ?_, ?_⟩
  · exact MvPolynomial.isWeightedHomogeneous_X k (stepWeight a c i) (Sum.inr false)
  · rw [stepBeta]; rfl

theorem stepGamma_mem (r : MvPolynomial (StepGen a c i) k) :
    stepGamma r ∈ stepPiece k a c i r 2 := by
  refine ⟨MvPolynomial.X (.inr true), ?_, ?_⟩
  · exact MvPolynomial.isWeightedHomogeneous_X k (stepWeight a c i) (Sum.inr true)
  · rw [stepGamma]; rfl

theorem isHomogeneousPoly_stepPoly (r : MvPolynomial (StepGen a c i) k) {n : ℕ}
    {g : Fin n → SquareGen a c i} (hg : ∀ s, squareWeight a c i (g s) = 2 * ((n : ℤ) - s)) :
    IsHomogeneousPoly (stepPiece k a c i r) (2 * n) (stepPoly r g) := fun t => by
  rw [stepPoly, coeff_map]
  exact stepIncl_mem (isHomogeneousPoly_squarePoly k a c i hg t)

/-- The degrees of the coefficients of the common alphabet. -/
abbrev commonWeight (i : ℕ) : Fin i → ℤ := fun r => 2 * ((i : ℤ) - r)

/-- A homogeneous polynomial in the common alphabet times a power of `β` is homogeneous. -/
theorem beta_pow_mul_commonValue_mem (r : MvPolynomial (StepGen a c i) k) (m : ℕ) {d : ℤ}
    {ξ : MvPolynomial (Fin i) k} (hξ : MvPolynomial.IsWeightedHomogeneous (commonWeight i) ξ d) :
    stepBeta r ^ m * commonValue k (stepPoly r SquareGen.common) ξ ∈
      stepPiece k a c i r (2 * m + d) := by
  refine SetLike.GradedMul.mul_mem (mem_of_eq (SetLike.pow_mem_graded m (stepBeta_mem r))
    (by rw [nsmul_eq_mul, mul_comm])) (aeval_mem (fun s => ?_) hξ)
  exact mem_of_eq (isHomogeneousPoly_stepPoly r (g := SquareGen.common) (fun _ => rfl) (s : ℕ))
    (by simp [commonWeight]; ring)

/-! ### Pure tensors of homogeneous elements -/

variable (k a c i) (j : ℕ)

/-- The combinations of pure tensors of homogeneous elements of total degree `d` in a term. -/
def sourceTermPiece (d : ℤ) : Submodule k (SourceTerm k a c i j) :=
  Submodule.span k {z | ∃ (u v w : ℤ) (y : SquareRing k a c i) (p : MvPolynomial (Fin 1) k)
    (q : SquareRing k a 1 j), y ∈ squarePiece k a c i u ∧
      MvPolynomial.IsWeightedHomogeneous (strandWeight 1) p v ∧ q ∈ squarePiece k a 1 j w ∧
      u + v + w = d ∧ Balanced.left _ _ (y ⊗ₜ[k] p) * Balanced.right _ _ (q ⊗ₜ[k] 1) = z}

variable {k a c i j}

theorem right_one_tmul_one :
    Balanced.right (k := k) (middleFirst k a c i) (middleSecond k a c j)
      ((1 : SquareRing k a 1 j) ⊗ₜ[k] 1) = 1 :=
  (Balanced.right (k := k) (middleFirst k a c i) (middleSecond k a c j)).toRingHom.map_one

theorem left_one_tmul_one :
    Balanced.left (k := k) (middleFirst k a c i) (middleSecond k a c j)
      ((1 : SquareRing k a c i) ⊗ₜ[k] 1) = 1 :=
  (Balanced.left (k := k) (middleFirst k a c i) (middleSecond k a c j)).toRingHom.map_one

theorem tmul_mem_sourceTermPiece {u v w d : ℤ} {y : SquareRing k a c i}
    {p : MvPolynomial (Fin 1) k} {q : SquareRing k a 1 j} (hy : y ∈ squarePiece k a c i u)
    (hp : MvPolynomial.IsWeightedHomogeneous (strandWeight 1) p v)
    (hq : q ∈ squarePiece k a 1 j w) (h : u + v + w = d) :
    Balanced.left _ _ (y ⊗ₜ[k] p) * Balanced.right _ _ (q ⊗ₜ[k] 1) ∈
      sourceTermPiece k a c i j d :=
  Submodule.subset_span ⟨u, v, w, y, p, q, hy, hp, hq, h, rfl⟩

instance gradedMonoid_sourceTermPiece : SetLike.GradedMonoid (sourceTermPiece k a c i j) where
  one_mem := by
    have h := tmul_mem_sourceTermPiece (k := k) (a := a) (c := c) (i := i) (j := j)
      (SetLike.GradedOne.one_mem (A := squarePiece k a c i))
      (MvPolynomial.isWeightedHomogeneous_one k _)
      (SetLike.GradedOne.one_mem (A := squarePiece k a 1 j)) (d := 0) (by simp)
    rwa [left_one_tmul_one, right_one_tmul_one, mul_one] at h
  mul_mem := by
    intro d d' x x' hx hx'
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, w, y, p, q, hy, hp, hq, h, rfl⟩ := hx
      induction hx' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨u', v', w', y', p', q', hy', hp', hq', h', rfl⟩ := hx'
        rw [mul_mul_mul_comm, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        exact tmul_mem_sourceTermPiece (SetLike.GradedMul.mul_mem hy hy') (hp.mul hp')
          (SetLike.GradedMul.mul_mem hq hq') (by linarith)
      | zero => simp
      | add y y' _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul t y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ t h
    | zero => simp
    | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul t x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t h

/-- The ring of two crossings maps to a term by a homomorphism of graded rings. -/
theorem ofStep_mem {r : MvPolynomial (StepGen a c i) k}
    {hr : MvPolynomial.aeval (sourceGen (k := k) j) r = 0} {d : ℤ} (hj₁ : j ≤ 1)
    {t : StepRing k a c i r} (ht : t ∈ stepPiece k a c i r d) :
    ofStep r hr t ∈ sourceTermPiece k a c i j d := by
  obtain ⟨f, hf, rfl⟩ := ht
  show ofStep r hr (Ideal.Quotient.mk _ f) ∈ _
  rw [ofStep, stepHom_mk]
  refine aeval_mem (fun g => ?_) hf
  rcases g with g | g
  · have h := tmul_mem_sourceTermPiece (j := j) (gen_mem_squarePiece k a c i g)
      (MvPolynomial.isWeightedHomogeneous_one k _)
      (SetLike.GradedOne.one_mem (A := squarePiece k a 1 j))
      (d := squareWeight a c i g) (by simp)
    rwa [right_one_tmul_one, mul_one] at h
  · cases g
    · have h := tmul_mem_sourceTermPiece (j := j)
        (SetLike.GradedOne.one_mem (A := squarePiece k a c i))
        (MvPolynomial.isWeightedHomogeneous_X k (strandWeight 1) 0)
        (SetLike.GradedOne.one_mem (A := squarePiece k a 1 j))
        (d := 2) (by simp [strandWeight])
      rw [right_one_tmul_one, mul_one] at h
      exact neg_mem h
    · have h := tmul_mem_sourceTermPiece (k := k) (c := c) (i := i) (j := j)
        (SetLike.GradedOne.one_mem (A := squarePiece k a c i))
        (MvPolynomial.isWeightedHomogeneous_one k _)
        (rightValue_mem k a 1 hj₁ (.inl 0)) (d := 2) (by simp [pairWeight])
      rw [left_one_tmul_one, one_mul] at h
      exact neg_mem h

/-! ### The bidegrees in the complex -/

variable {e : Bool}

theorem sourceIncl_mem (i : Fin (min a c + 1)) (j : Fin (min a 1 + 1)) {d : ℤ}
    {z : SourceTerm k a c i j} (hz : z ∈ sourceTermPiece k a c i j d) :
    sourceIncl k e a c i j z ∈ (row k e a c).piece
      (d - termShift a c e i - termShift a 1 e j) (termDegree e i + termDegree e j) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, v, w, y, p, q, hy, hp, hq, h, rfl⟩ := hz
    rw [sourceIncl_mul]
    have h₁ : Base.extSingle (strandWeight 1) e i (y ⊗ₜ[k] p) ∈
        (rowFirst k e a c).piece (u - termShift a c e i + v) (termDegree e i) :=
      extTmul_mem_piece _ _ (single_mem_signedCrossing i hy) hp
    have h₂ : Base.extSingle (strandWeight c) e j (q ⊗ₜ[k] (1 : MvPolynomial (Fin c) k)) ∈
        (rowSecond k e a c).piece (w - termShift a 1 e j + 0) (termDegree e j) :=
      extTmul_mem_piece _ _ (single_mem_signedCrossing j hq)
        (MvPolynomial.isWeightedHomogeneous_one k _)
    have h₃ := tmul_mem_piece (rowFirst k e a c) (rowSecond k e a c) h₁ h₂
    rwa [show u - termShift a c e i + v + (w - termShift a 1 e j + 0) =
      d - termShift a c e i - termShift a 1 e j by linarith] at h₃
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

/-- A homogeneous element at `j = 0` goes to its bidegree. -/
theorem sourceSingleZero_mem (i : Fin (min a c + 1)) {d : ℤ} {t : StepZero k a c i}
    (ht : t ∈ stepPiece k a c i _ d) :
    sourceSingleZero k e a c i t ∈ (sourceComplex k e a c).piece
      (d - termShift a c e i - termShift a 1 e 0) (termDegree e i + termDegree e 0) :=
  sourceIncl_mem i (termZero a) (z := (zeroSourceEquiv k a c i).symm t)
    (ofStep_mem (r := zeroRel k a c i) (hr := by
      have h := eval_sourceGamma_zero (k := k) (c := c) (i := (i : ℕ)) (Nat.zero_le a)
        (Nat.zero_le 1)
      rw [eval_mul, eval_sub, eval_X, eval_C] at h
      rw [zeroRel, map_mul, map_sub, aeval_oneRel]
      simpa using h) (Nat.zero_le 1) ht)

/-- A homogeneous element at `j = 1` goes to its bidegree. -/
theorem sourceSingleOne_mem (i : Fin (min a c + 1)) (ha : 0 < a) {d : ℤ} {t : StepOne k a c i}
    (ht : t ∈ stepPiece k a c i _ d) :
    sourceSingleOne k e a c i ha t ∈ (sourceComplex k e a c).piece
      (d - termShift a c e i - termShift a 1 e 1) (termDegree e i + termDegree e 1) :=
  sourceIncl_mem i (termOne ha) (z := (oneSourceEquiv k a c i ha).symm t)
    (ofStep_mem (r := oneRel k a c i) (hr := (aeval_oneRel _ _ _).trans (eval_sourceGamma_one ha))
      le_rfl ht)

/-! ### Generators -/

variable (a c) in
/-- The generators: a term, `false` for `j = 0`, a power of `β` and a monomial in the common
alphabet. -/
abbrev SourceIndex : Type :=
  (i : Fin (min a c + 1)) × Bool × ℕ × (Fin (i : ℕ) →₀ ℕ)

/-- The generator `β ^ m ξ(Y)` of a term. -/
def sourceGenerator (k : Type) [CommRing k] (e : Bool) (a c : ℕ) (ha : 0 < a)
    (v : SourceIndex a c) : (sourceComplex k e a c).carrier :=
  bif v.2.1 then
    sourceSingleOne k e a c v.1 ha (stepBeta _ ^ v.2.2.1 *
      commonValue k (stepPoly _ SquareGen.common) (MvPolynomial.monomial v.2.2.2 (1 : k)))
  else
    sourceSingleZero k e a c v.1 (stepBeta _ ^ v.2.2.1 *
      commonValue k (stepPoly _ SquareGen.common) (MvPolynomial.monomial v.2.2.2 (1 : k)))

/-- The generators are homogeneous. -/
theorem sourceGenerator_mem (ha : 0 < a) (v : SourceIndex a c) :
    sourceGenerator k e a c ha v ∈ (sourceComplex k e a c).piece
      (2 * v.2.2.1 + Finsupp.weight (commonWeight (v.1 : ℕ)) v.2.2.2 - termShift a c e v.1 -
        termShift a 1 e v.2.1.toNat)
      (termDegree e v.1 + termDegree e v.2.1.toNat) := by
  obtain ⟨i, b, m, s⟩ := v
  have h := fun r : MvPolynomial (StepGen a c (i : ℕ)) k => beta_pow_mul_commonValue_mem r m
    (MvPolynomial.isWeightedHomogeneous_monomial (commonWeight (i : ℕ)) s (1 : k) rfl)
  cases b
  · exact sourceSingleZero_mem i (h _)
  · exact sourceSingleOne_mem i ha (h _)

/-- A map of a ring of two crossings over both ends is into a subspace that both ends keep as
soon as it is on `β ^ m ξ(Y)`. -/
theorem mem_of_stepFree {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    {M : GradedBimoduleComplex k wl wr} (S : Submodule k M.carrier)
    (hl : ∀ x m, m ∈ S → M.xl x m ∈ S) (hr : ∀ y m, m ∈ S → M.xr y m ∈ S)
    {r : MvPolynomial (StepGen a c i) k} {s : StepVar a c → StepRing k a c i r}
    (htop : Algebra.adjoin k (Set.range s) ⊔ stepFree r = ⊤)
    (f : StepRing k a c i r →ₗ[k] M.carrier)
    (hs : ∀ x, (∃ x', ∀ t, f (s x * t) = M.xl x' (f t)) ∨
      (∃ y, ∀ t, f (s x * t) = M.xr y (f t)) ∨ (∃ y, ∀ t, f (s x * t) = -M.xr y (f t)))
    (h : ∀ (m : ℕ) (u : Fin i →₀ ℕ), f (stepBeta r ^ m *
      commonValue k (stepPoly r SquareGen.common) (MvPolynomial.monomial u (1 : k))) ∈ S)
    (t : StepRing k a c i r) : f t ∈ S := by
  have htop' : S.comap f = ⊤ := by
    refine submodule_eq_top_of_mul_mem _ htop (fun u hu => ?_) ?_
    · refine (Submodule.span_le.mpr ?_) (stepFree_le_span r u hu)
      rintro _ ⟨⟨m, ξ⟩, rfl⟩
      show f (stepBeta r ^ m * commonValue k (stepPoly r SquareGen.common) ξ) ∈ S
      induction ξ using MvPolynomial.induction_on' with
      | monomial u t =>
        rw [show MvPolynomial.monomial u t = t • MvPolynomial.monomial u (1 : k) by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
          show commonValue k (stepPoly r SquareGen.common) (t • MvPolynomial.monomial u (1 : k)) =
            t • commonValue k (stepPoly r SquareGen.common) (MvPolynomial.monomial u (1 : k))
          from map_smul (MvPolynomial.aeval _) t _, mul_smul_comm, map_smul]
        exact S.smul_mem _ (h m u)
      | add p q hp hq =>
        rw [show commonValue k (stepPoly r SquareGen.common) (p + q) =
            commonValue k (stepPoly r SquareGen.common) p +
              commonValue k (stepPoly r SquareGen.common) q
          from map_add (MvPolynomial.aeval _) p q, mul_add, map_add]
        exact add_mem hp hq
    · rintro _ ⟨x, rfl⟩ u hu
      show f (s x * u) ∈ S
      rcases hs x with ⟨x', hx⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
      · exact hx u ▸ hl x' _ hu
      · exact hy u ▸ hr y _ hu
      · exact hy u ▸ neg_mem (hr y _ hu)
  exact (Submodule.eq_top_iff'.mp htop' t : _)

/-- The variables act through the scalars at `j = 0`. -/
theorem sourceSingleZero_scalar (i : Fin (min a c + 1)) (x : StepVar a c) :
    (∃ x', ∀ t, sourceSingleZero k e a c i (zeroScalar x * t) =
        (sourceComplex k e a c).xl x' (sourceSingleZero k e a c i t)) ∨
      (∃ y, ∀ t, sourceSingleZero k e a c i (zeroScalar x * t) =
        (sourceComplex k e a c).xr y (sourceSingleZero k e a c i t)) ∨
      ∃ y, ∀ t, sourceSingleZero k e a c i (zeroScalar x * t) =
        -(sourceComplex k e a c).xr y (sourceSingleZero k e a c i t) := by
  rcases x with x | s | s | s
  · exact .inl ⟨x, fun t => (xl_sourceSingleZero i x t).symm⟩
  · exact .inr (.inl ⟨.inl (.inl s), fun t => (xr_sourceSingleZero i (.inl (.inl s)) t).symm⟩)
  · exact .inr (.inl ⟨.inr s, fun t => (xr_sourceSingleZero i (.inr s) t).symm⟩)
  · refine .inr (.inr ⟨.inl (.inr 0), fun t => ?_⟩)
    cases s
    refine Eq.trans ?_ (congrArg Neg.neg (xr_sourceSingleZero i (.inl (.inr 0)) t)).symm
    refine (neg_neg (sourceSingleZero k e a c i _)).symm.trans (congrArg Neg.neg ?_)
    exact (map_neg _ _).symm.trans (congrArg (sourceSingleZero k e a c i)
      (neg_mul (zeroScalar (k := k) (.inr (.inr (.inr ())))) t).symm)

/-- The variables act through the scalars at `j = 1`. -/
theorem sourceSingleOne_scalar (i : Fin (min a c + 1)) (ha : 0 < a) (x : StepVar a c) :
    (∃ x', ∀ t, sourceSingleOne k e a c i ha (oneScalar x * t) =
        (sourceComplex k e a c).xl x' (sourceSingleOne k e a c i ha t)) ∨
      (∃ y, ∀ t, sourceSingleOne k e a c i ha (oneScalar x * t) =
        (sourceComplex k e a c).xr y (sourceSingleOne k e a c i ha t)) ∨
      ∃ y, ∀ t, sourceSingleOne k e a c i ha (oneScalar x * t) =
        -(sourceComplex k e a c).xr y (sourceSingleOne k e a c i ha t) := by
  rcases x with x | s | s | s
  · exact .inl ⟨x, fun t => (xl_sourceSingleOne i ha x t).symm⟩
  · exact .inr (.inl ⟨.inl (.inl s), fun t => (xr_sourceSingleOne i ha (.inl (.inl s)) t).symm⟩)
  · exact .inr (.inl ⟨.inr s, fun t => (xr_sourceSingleOne i ha (.inr s) t).symm⟩)
  · refine .inr (.inr ⟨.inl (.inr 0), fun t => ?_⟩)
    cases s
    refine Eq.trans ?_ (congrArg Neg.neg (xr_sourceSingleOne i ha (.inl (.inr 0)) t)).symm
    refine (neg_neg (sourceSingleOne k e a c i ha _)).symm.trans (congrArg Neg.neg ?_)
    exact (map_neg _ _).symm.trans (congrArg (sourceSingleOne k e a c i ha)
      (neg_mul (oneScalar (k := k) (.inr (.inr (.inr ())))) t).symm)

/-- What some elements span over the two ends is kept by the variables of both. -/
theorem span_leftAct_rightAct_stable {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    (M : GradedBimoduleComplex k wl wr) {V : Type} (g : V → M.carrier)
    {S : Submodule k M.carrier} (hS : S = Submodule.span k
      (Set.range fun x : V × MvPolynomial ι k × MvPolynomial κ k =>
        M.leftAct x.2.1 (M.rightAct x.2.2 (g x.1)))) :
    (∀ x m, m ∈ S → M.xl x m ∈ S) ∧ (∀ y m, m ∈ S → M.xr y m ∈ S) ∧ ∀ v, g v ∈ S := by
  subst hS
  refine ⟨fun x m hm => ?_, fun y m hm => ?_, fun v => Submodule.subset_span ⟨(v, 1, 1), by simp⟩⟩
  · induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨v, p, q⟩, rfl⟩ := hm
      refine Submodule.subset_span ⟨(v, MvPolynomial.X x * p, q), ?_⟩
      simp only [map_mul, leftAct_X, Module.End.mul_apply]
    | zero => rw [map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul t u _ hu => rw [map_smul]; exact Submodule.smul_mem _ t hu
  · induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨v, p, q⟩, rfl⟩ := hm
      refine Submodule.subset_span ⟨(v, p, MvPolynomial.X y * q), ?_⟩
      simp only [map_mul, rightAct_X, Module.End.mul_apply]
      exact leftAct_xr M p y _
    | zero => rw [map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul t u _ hu => rw [map_smul]; exact Submodule.smul_mem _ t hu

/-- **The generators span over the two ends.** -/
theorem mem_span_sourceGenerator (ha : 0 < a) (m : (sourceComplex k e a c).carrier) :
    m ∈ Submodule.span k (Set.range fun x : SourceIndex a c ×
        MvPolynomial (Fin a ⊕ Fin (c + 1)) k × MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k =>
      (sourceComplex k e a c).leftAct x.2.1
        ((sourceComplex k e a c).rightAct x.2.2 (sourceGenerator k e a c ha x.1))) := by
  obtain ⟨hl, hr, hgen⟩ := span_leftAct_rightAct_stable (sourceComplex k e a c)
    (sourceGenerator k e a c ha) rfl
  rw [← sum_sourceSingle ha m]
  refine Submodule.sum_mem _ fun i _ => add_mem ?_ ?_
  · exact mem_of_stepFree _ hl hr
      (adjoin_zeroScalar_sup_stepFree k (by omega) (by omega)) (sourceSingleZero k e a c i)
      (sourceSingleZero_scalar i) (fun n u => hgen ⟨i, false, n, u⟩) _
  · exact mem_of_stepFree _ hl hr
      (adjoin_oneScalar_sup_stepFree k ha (by omega) (by omega))
      (sourceSingleOne k e a c i ha) (sourceSingleOne_scalar i ha)
      (fun n u => hgen ⟨i, true, n, u⟩) _

end Soergel.Singular
