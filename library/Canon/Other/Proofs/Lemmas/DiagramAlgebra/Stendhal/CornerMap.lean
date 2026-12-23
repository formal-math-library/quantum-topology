import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Independence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedCorner

/-!
# `T^lam` as a corner of a quotient of the extended KLR algebra

Cutting out the corner of triples and forgetting what begins with a black strand gives a linear map
`cornerMap` from the KLR algebra of the extended datum onto `T^lam`. Its kernel is made of what
vanishes in the corner after killing the red dots and the idempotents of the sequences that begin
with a black colour.

## Main definitions

* `Canon.Stendhal.cornerMap`: the map onto `T^lam`.

## Main statements

* `Canon.Stendhal.cornerMap_mul`: it is multiplicative through the idempotent of triples.
* `Canon.Stendhal.cornerMap_eq_zero_iff`: its kernel.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace Canon.Stendhal

universe u v

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- `T̃^lam` is the corner of triples. -/
def redEquiv : StendhalAlgebra P lam ν ≃ₐ[k] RedCorner P lam ν :=
  AlgEquiv.ofBijective (redEmbedding P lam ν)
    ⟨redEmbedding_injective, redEmbedding_surjective P lam ν⟩

/-- The projection to the corner of triples, as a linear map. -/
def cornerProj : RedAlgebra P lam ν →ₗ[k] RedCorner P lam ν where
  toFun r := .mk' _ (redQuotientMap P lam ν r)
  map_add' r s := IsIdempotentElem.Corner.val_injective <| by
    rw [map_add]
    exact (congrArg (· * _) (mul_add _ _ _)).trans (add_mul _ _ _)
  map_smul' c r := IsIdempotentElem.Corner.val_injective <| by
    rw [map_smul]
    exact (congrArg (· * _) (mul_smul_comm c _ _)).trans (smul_mul_assoc c _ _)

/-- The map of the extended KLR algebra onto `T^lam`. -/
def cornerMap : RedAlgebra P lam ν →ₗ[k] TensorProductAlgebra P lam ν :=
  (TensorProductAlgebra.ofStendhal P lam ν).toLinearMap ∘ₗ
    (redEquiv P lam ν).symm.toLinearMap ∘ₗ cornerProj P lam ν

/-- What factors through the sequences that begin with a black colour. -/
def blackFirst : Submodule k (RedAlgebra P lam ν) :=
  Submodule.span k {y | ∃ (a b : RedAlgebra P lam ν) (f : KLR.Seq (redContent ν ℓ)) (i : I)
    (l : List (I ⊕ ℕ)), f.1 = Sum.inl i :: l ∧ y = a * KLR.e (extParams P lam) f * b}

variable {P lam ν}

/-- The value of the projection. -/
lemma val_cornerProj (r : RedAlgebra P lam ν) : (cornerProj P lam ν r).val =
    redQuotientMap P lam ν (redUnit P lam ν * r * redUnit P lam ν) := by
  rw [map_mul, map_mul]
  rfl

/-- The projection is multiplicative through the idempotent of triples. -/
lemma cornerProj_mul (r s : RedAlgebra P lam ν) :
    cornerProj P lam ν (r * redUnit P lam ν * s) = cornerProj P lam ν r * cornerProj P lam ν s :=
  IsIdempotentElem.Corner.val_injective <| by
    rw [IsIdempotentElem.Corner.val_mul, val_cornerProj, val_cornerProj, val_cornerProj, ← map_mul]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (redUnit P lam ν) (redUnit P lam ν) (s * redUnit P lam ν),
      (isIdempotentElem_redUnit P lam ν).eq]

/-- The map is multiplicative through the idempotent of triples. -/
theorem cornerMap_mul (r s : RedAlgebra P lam ν) :
    cornerMap P lam ν (r * redUnit P lam ν * s) =
      cornerMap P lam ν r * cornerMap P lam ν s := by
  show TensorProductAlgebra.ofStendhal P lam ν ((redEquiv P lam ν).symm _) = _
  rw [cornerProj_mul, map_mul, map_mul]
  rfl

/-- A diagram whose value is the projection of `r` is the image of `r`. -/
lemma cornerMap_eq_of_val {t : StendhalAlgebra P lam ν} {r : RedAlgebra P lam ν}
    (h : (redEmbedding P lam ν t).val =
      redQuotientMap P lam ν (redUnit P lam ν * r * redUnit P lam ν)) :
    cornerMap P lam ν r = TensorProductAlgebra.ofStendhal P lam ν t := by
  show TensorProductAlgebra.ofStendhal P lam ν ((redEquiv P lam ν).symm _) = _
  congr 1
  rw [AlgEquiv.symm_apply_eq]
  exact IsIdempotentElem.Corner.val_injective ((val_cornerProj r).trans h.symm)

/-- The map is onto. -/
theorem cornerMap_surjective : Function.Surjective (cornerMap P lam ν) := fun y => by
  obtain ⟨t, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam y
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam ν)
    (redEmbedding P lam ν t).val
  refine ⟨r, cornerMap_eq_of_val ?_⟩
  rw [map_mul, map_mul, hr, IsIdempotentElem.Corner.mul_val,
    IsIdempotentElem.Corner.val_mul_self]

/-- The map forgets the idempotent of triples on either side. -/
lemma cornerMap_redUnit_mul_mul (r : RedAlgebra P lam ν) :
    cornerMap P lam ν (redUnit P lam ν * r * redUnit P lam ν) = cornerMap P lam ν r := by
  show TensorProductAlgebra.ofStendhal P lam ν ((redEquiv P lam ν).symm _) =
    TensorProductAlgebra.ofStendhal P lam ν ((redEquiv P lam ν).symm _)
  congr 2
  refine IsIdempotentElem.Corner.val_injective ?_
  rw [val_cornerProj, val_cornerProj]
  congr 1
  simp only [← mul_assoc, (isIdempotentElem_redUnit P lam ν).eq]
  rw [mul_assoc (_ * r), (isIdempotentElem_redUnit P lam ν).eq]

/-- The red dots vanish. -/
lemma cornerMap_eq_zero_of_mem_redIdeal {r : RedAlgebra P lam ν} (hr : r ∈ redIdeal P lam ν) :
    cornerMap P lam ν r = 0 := by
  refine (cornerMap_eq_of_val (t := 0) ?_).trans (map_zero _)
  rw [map_zero, IsIdempotentElem.Corner.val_zero, map_mul, map_mul,
    show redQuotientMap P lam ν r = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hr, mul_zero,
    zero_mul]

/-- What begins with a black colour vanishes. -/
lemma cornerMap_eq_zero_of_mem_blackFirst {r : RedAlgebra P lam ν}
    (hr : r ∈ blackFirst P lam ν) : cornerMap P lam ν r = 0 := by
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, f, i, l, hf, rfl⟩ := hy
    obtain ⟨t, ht, hv⟩ := mem_violatedImage_iff.1 (mem_violatedImage (P := P) (lam := lam) hf a b)
    rw [cornerMap_eq_of_val hv, ht]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- Products with what begins with a black colour begin with one. -/
lemma mul_mul_mem_blackFirst {r : RedAlgebra P lam ν} (hr : r ∈ blackFirst P lam ν)
    (a b : RedAlgebra P lam ν) : a * r * b ∈ blackFirst P lam ν := by
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, d, f, i, l, hf, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * c, d * b, f, i, l, hf, by simp only [mul_assoc]⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

variable (P lam ν) in
/-- The diagrams whose value lies in the image of `blackFirst`. -/
def blackFirstPreimage : Ideal (StendhalAlgebra P lam ν) where
  carrier := {t | (redEmbedding P lam ν t).val ∈
    (blackFirst P lam ν).map (redQuotientMap P lam ν).toLinearMap}
  zero_mem' := ⟨0, zero_mem _, (map_zero _).trans
    (congrArg IsIdempotentElem.Corner.val (map_zero (redEmbedding P lam ν))).symm⟩
  add_mem' {s t} hs ht := by
    simp only [Set.mem_ofPred_eq, map_add, IsIdempotentElem.Corner.val_add]
    exact add_mem hs ht
  smul_mem' c t ht := by
    obtain ⟨r, hr, hrt⟩ := ht
    obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam ν)
      (redEmbedding P lam ν c).val
    refine ⟨y * r * 1, mul_mul_mem_blackFirst hr y 1, ?_⟩
    rw [mul_one, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul, map_mul,
      IsIdempotentElem.Corner.val_mul, hy, ← hrt]
    rfl

instance : (blackFirstPreimage P lam ν).IsTwoSided := ⟨fun {t} c ht => by
  obtain ⟨r, hr, hrt⟩ := ht
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam ν)
    (redEmbedding P lam ν c).val
  refine ⟨1 * r * y, mul_mul_mem_blackFirst hr 1 y, ?_⟩
  rw [one_mul, AlgHom.toLinearMap_apply, map_mul, map_mul, IsIdempotentElem.Corner.val_mul, hy,
    ← hrt]
  rfl⟩

/-- A diagram that vanishes in `T^lam` has its value in the image of `blackFirst`. -/
lemma mem_blackFirstPreimage {t : StendhalAlgebra P lam ν}
    (ht : TensorProductAlgebra.ofStendhal P lam ν t = 0) : t ∈ blackFirstPreimage P lam ν := by
  have hviol : ∀ w : Triple ν ℓ, w.IsViolated →
      Ideal.Quotient.mkₐ k (blackFirstPreimage P lam ν) (StendhalAlgebra.e P lam w) = 0 := by
    rintro w ⟨i, l, hw⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨KLR.e (extParams P lam) w.toSeq,
      Submodule.subset_span ⟨1, 1, w.toSeq, i, colours 0 l, ?_, (one_mul _).symm.trans
        (mul_one _).symm⟩, ?_⟩
    · show colours 0 w.1 = _
      rw [hw]
      rfl
    · rw [AlgHom.toLinearMap_apply, redEmbedding_e, val_redGen_e]
  have h := TensorProductAlgebra.descend_ofStendhal _ hviol t
  rw [ht, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm

/-- The kernel of the map onto `T^lam`. -/
theorem cornerMap_eq_zero_iff {r : RedAlgebra P lam ν} : cornerMap P lam ν r = 0 ↔
    redUnit P lam ν * r * redUnit P lam ν ∈
      blackFirst P lam ν ⊔ (redIdeal P lam ν).restrictScalars k := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := mem_embeddedImage.1 (redUnit_mul_mul_redUnit_mem r)
    rw [cornerMap_eq_of_val ht] at h
    obtain ⟨y, hy, hyt⟩ := mem_blackFirstPreimage h
    have hd : redUnit P lam ν * r * redUnit P lam ν - y ∈ redIdeal P lam ν :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 (ht.symm.trans hyt.symm)
    exact Submodule.mem_sup.2 ⟨y, hy, _, hd, add_sub_cancel y _⟩
  · intro h
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h
    rw [← cornerMap_redUnit_mul_mul, ← hyz, map_add, cornerMap_eq_zero_of_mem_blackFirst hy,
      cornerMap_eq_zero_of_mem_redIdeal hz, add_zero]

/-- The idempotent of a triple goes to its vertical strands. -/
lemma cornerMap_e (w : Triple ν ℓ) :
    cornerMap P lam ν (KLR.e (extParams P lam) w.toSeq) = TensorProductAlgebra.e P lam w :=
  cornerMap_eq_of_val (t := StendhalAlgebra.e P lam w) <| by
    rw [redEmbedding_e, val_redGen_e, redUnit_mul_toSeq, toSeq_mul_redUnit]

/-- The dots go to dots. -/
lemma cornerMap_x (a : ℕ) : cornerMap P lam ν (KLR.x (extParams P lam) _ a) =
    TensorProductAlgebra.ofStendhal P lam ν (StendhalAlgebra.x P lam ν a) :=
  cornerMap_eq_of_val <| by
    rw [redEmbedding_x, map_mul, map_mul]
    rfl

/-- The crossings go to crossings. -/
lemma cornerMap_tau (a : ℕ) : cornerMap P lam ν (KLR.tau (extParams P lam) _ a) =
    TensorProductAlgebra.ofStendhal P lam ν (StendhalAlgebra.tau P lam ν a) :=
  cornerMap_eq_of_val <| by
    rw [redEmbedding_tau, map_mul, map_mul]
    rfl

end Canon.Stendhal

end
