/-
The matrix of `ℓ`-th powers of the moment map of a localised family.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentCoefficient

/-!
# `C` of the moment map

Let `G` be a localised family and `M` the family of its matrices of `ℓ`-th powers: `c ^ ℓ X ^ (ℓ)`
and `D ^ (ℓ)` at an arrow between different vertices, `C (A)` and `C (D)` at a loop.  Then `C` of
the moment map of `G` with coefficient `c = q - q⁻¹` is the moment map of `M` with coefficient `1`.

* `ShortProofs.QuiverMoment.IsPowerFamily`: `M` is the family of matrices of `ℓ`-th powers of `G`.
* `ShortProofs.QuiverMoment.exists_hom_arrowMoment`: the identity for one arrow.
* `ShortProofs.QuiverMoment.exists_hom_momentProduct`: the identity for the product.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

open Matrix

namespace ShortProofs.QuiverMoment

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

variable [DecidableEq Q.I₀]

/-- `M` consists of the matrices of `ℓ`-th powers of the family `G`. -/
structure IsPowerFamily (q : kˣ) (ℓ : ℕ) (G M : Q.MatrixFamily d B) : Prop where
  edge : ∀ e, Q.s e ≠ Q.t e →
    M (.inl e) = ((q : k) - ↑q⁻¹) ^ ℓ • (G (.inl e)).map (· ^ ℓ) ∧
      M (.inr e) = (G (.inr e)).map (· ^ ℓ)
  loop : ∀ (e : Q.I₁) (h : Q.s e = Q.t e),
    ∃ fA fD : ReflectionAlgebra q (d (Q.s e)) →ₐ[k] B,
      (reflGen q _).map fA = sourceFactor ((q : k) - ↑q⁻¹) G e ∧
      (reflGen q _).map fD = atVertexMatrix h.symm (targetFactor ((q : k) - ↑q⁻¹) G e) ∧
      (reflectionCoeff q _ ℓ).map fA = sourceFactor (1 : k) M e ∧
      (reflectionCoeff q _ ℓ).map fD = atVertexMatrix h.symm (targetFactor (1 : k) M e)

/-- The source factor of an arrow between different vertices with the given matrices. -/
theorem sourceFactor_eq (c : k) (P : Q.MatrixFamily d B) {e : Q.I₁} (he : Q.s e ≠ Q.t e)
    (X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B)
    (D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B) (hX : P (.inl e) = X)
    (hD : P (.inr e) = D) : sourceFactor c P e = 1 + c • (X * D) := by
  subst hX hD
  exact dif_neg he

/-- The target factor of an arrow between different vertices with the given matrices. -/
theorem targetFactor_eq (c : k) (P : Q.MatrixFamily d B) {e : Q.I₁} (he : Q.s e ≠ Q.t e)
    (X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B)
    (D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B) (hX : P (.inl e) = X)
    (hD : P (.inr e) = D) : targetFactor c P e = 1 + c • (D * X) := by
  subst hX hD
  exact dif_neg he

omit [Algebra k B] [DecidableEq Q.I₀] in
/-- Reading a square matrix at an equal vertex keeps products. -/
theorem atVertexMatrix_mul {x v : Q.I₀} (h : x = v) (A A' : Matrix (Fin (d x)) (Fin (d x)) B) :
    atVertexMatrix h A * atVertexMatrix h A' = atVertexMatrix h (A * A') := by
  subst h
  rfl

omit [Algebra k B] [DecidableEq Q.I₀] in
/-- Reading the identity at an equal vertex gives the identity. -/
theorem atVertexMatrix_one {x v : Q.I₀} (h : x = v) :
    atVertexMatrix h (1 : Matrix (Fin (d x)) (Fin (d x)) B) = 1 := by
  subst h
  rfl

omit [DecidableEq Q.I₀] in
/-- A homomorphism out of the reflection algebra of a vertex read at an equal vertex. -/
theorem exists_hom_atVertexMatrix {x v : Q.I₀} (h : x = v)
    {A A' : Matrix (Fin (d x)) (Fin (d x)) B}
    (hf : ∃ f : ReflectionAlgebra q (d x) →ₐ[k] B,
      (reflGen q _).map f = A ∧ (reflectionCoeff q _ ℓ).map f = A') :
    ∃ f : ReflectionAlgebra q (d v) →ₐ[k] B,
      (reflGen q _).map f = atVertexMatrix h A ∧
        (reflectionCoeff q _ ℓ).map f = atVertexMatrix h A' := by
  subst h
  exact hf

variable {G M : Q.MatrixFamily d B}
  {Gs Ms : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt Mt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

section Arrow

variable [LinearOrder Q.I₁] (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hG : IsLocalizedFamily q G Gs Gt) (hM : IsPowerFamily q ℓ G M)
include hq hℓ hℓ1 hG hM

/-- At the source of an arrow between different vertices, `C` of the inverse of `1 + c X D` is the
inverse of the source factor of the powers. -/
theorem exists_hom_sourceInv (e : Q.I₁) (he : Q.s e ≠ Q.t e)
    (hMs : sourceFactor (1 : k) M e * Ms e = 1) :
    ∃ f : ReflectionAlgebra q (d (Q.s e)) →ₐ[k] B,
      (reflGen q _).map f = Gs e ∧ (reflectionCoeff q _ ℓ).map f = Ms e := by
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  have hE : IsEdgePair q X D := hG.edge e he
  have eG := sourceFactor_eq ((q : k) - ↑q⁻¹) G he X D rfl rfl
  have h1 : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * Gs e = 1 := eG ▸ hG.source_mul e
  have h2 : Gs e * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1 := eG ▸ hG.mul_source e
  refine ⟨reflectionLift (Gs e) _ (hE.momentFactor_inv_reflection h1 h2) h2 h1,
    Matrix.ext fun i j => reflectionLift_gen _ _ _ i j, left_inv_eq_right_inv ?_ hMs⟩
  rw [sourceFactor_eq (1 : k) M he _ _ (hM.edge e he).1 (hM.edge e he).2, one_smul,
    Matrix.smul_mul]
  exact coeff_mul_momentPowers hℓ hℓ1 hq hE h1 h2

/-- At the target of an arrow between different vertices, `C` of `1 + c D X` is the target factor
of the powers. -/
theorem exists_hom_targetFactor (e : Q.I₁) (he : Q.s e ≠ Q.t e) :
    ∃ f : ReflectionAlgebra q (d (Q.t e)) →ₐ[k] B,
      (reflGen q _).map f = targetFactor ((q : k) - ↑q⁻¹) G e ∧
        (reflectionCoeff q _ ℓ).map f = targetFactor (1 : k) M e := by
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  have hE : IsEdgePair q X D := hG.edge e he
  have eG := targetFactor_eq ((q : k) - ↑q⁻¹) G he X D rfl rfl
  have h1 : (1 + ((q : k) - ↑q⁻¹) • (D * X)) * Gt e = 1 := eG ▸ hG.target_mul e
  have h2 : Gt e * (1 + ((q : k) - ↑q⁻¹) • (D * X)) = 1 := eG ▸ hG.mul_target e
  refine ⟨reflectionLift _ (Gt e) hE.coFactor_reflection h1 h2, ?_, ?_⟩
  · rw [eG]
    exact Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
  · rw [targetFactor_eq (1 : k) M he _ _ (hM.edge e he).1 (hM.edge e he).2, one_smul,
      Matrix.mul_smul]
    exact map_reflectionCoeff_coFactor hq hℓ hℓ1 hE _
      (Matrix.ext fun i j => reflectionLift_gen _ _ _ i j)

/-- At the vertex of a loop, `C` of the commutator is the commutator of the powers. -/
theorem exists_hom_loopMoment (e : Q.I₁) (h : Q.s e = Q.t e)
    (hMs : sourceFactor (1 : k) M e * Ms e = 1) (hMt : targetFactor (1 : k) M e * Mt e = 1) :
    ∃ f : ReflectionAlgebra q (d (Q.s e)) →ₐ[k] B,
      (reflGen q _).map f = arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt (Q.s e) e ∧
        (reflectionCoeff q _ ℓ).map f = arrowMoment (1 : k) M Ms Mt (Q.s e) e := by
  obtain ⟨hr, hu⟩ := isReflection_arrowMoment hG (Q.s e) e
  obtain ⟨X', hX1, hX2⟩ := isUnit_iff_exists.1 hu
  obtain ⟨fA, fD, hA, hD, hCA, hCD⟩ := hM.loop e h
  obtain ⟨-, hg1, hg2⟩ := isReflection_reflGen (N := d (Q.s e)) q
  have inv : ∀ f : ReflectionAlgebra q (d (Q.s e)) →ₐ[k] B,
      (reflInv q _).map f * (reflGen q _).map f = 1 ∧
        (reflectionCoeffInv q _ ℓ).map f * (reflectionCoeff q _ ℓ).map f = 1 := fun f => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hg2, reflectionCoeffInv_mul hq hℓ hℓ1, map_one_matrix]
    exact ⟨rfl, rfl⟩
  have key : ∀ (c : k) (P : Q.MatrixFamily d B)
      (Ps : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
      (Pt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B),
      arrowMoment c P Ps Pt (Q.s e) e =
        atVertexMatrix h.symm (targetFactor c P e) * Ps e * atVertexMatrix h.symm (Pt e) *
          sourceFactor c P e := fun c P Ps Pt => by
    unfold arrowMoment
    rw [dif_pos rfl, dif_pos h.symm]
    rfl
  have eA : (reflInv q _).map fA = Gs e :=
    left_inv_eq_right_inv (inv fA).1 (by rw [hA, hG.source_mul])
  have eD : (reflInv q _).map fD = atVertexMatrix h.symm (Gt e) :=
    left_inv_eq_right_inv (inv fD).1 (by
      rw [hD, atVertexMatrix_mul, hG.target_mul, atVertexMatrix_one])
  have eA' : (reflectionCoeffInv q _ ℓ).map fA = Ms e :=
    left_inv_eq_right_inv (inv fA).2 (by rw [hCA, hMs])
  have eD' : (reflectionCoeffInv q _ ℓ).map fD = atVertexMatrix h.symm (Mt e) :=
    left_inv_eq_right_inv (inv fD).2 (by
      rw [hCD, atVertexMatrix_mul, hMt, atVertexMatrix_one])
  have hp : IsLoopPair q ((reflGen q _).map fA) ((reflGen q _).map fD) := by
    rw [hA, hD]
    unfold sourceFactor targetFactor
    rw [dif_pos h, dif_pos h]
    exact hG.loop e h
  let f := reflectionLift _ X' hr hX1 hX2
  have hf : (reflGen q _).map f = arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt (Q.s e) e :=
    Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
  refine ⟨f, hf, ?_⟩
  rw [map_reflectionCoeff_commutator hq hℓ hℓ1 fA fD f hp
    (by rw [hf, key, hA, hD, eA, eD]), key, hCA, hCD, eA', eD']

/-- **`C` of the moment matrix of one arrow.** -/
theorem exists_hom_arrowMoment (e : Q.I₁) (v : Q.I₀)
    (hMs : sourceFactor (1 : k) M e * Ms e = 1) (hMt : targetFactor (1 : k) M e * Mt e = 1) :
    ∃ f : ReflectionAlgebra q (d v) →ₐ[k] B,
      (reflGen q _).map f = arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e ∧
        (reflectionCoeff q _ ℓ).map f = arrowMoment (1 : k) M Ms Mt v e := by
  by_cases hs : Q.s e = v
  · by_cases ht : Q.t e = v
    · subst hs
      exact exists_hom_loopMoment hq hℓ hℓ1 hG hM e ht.symm hMs hMt
    · simp only [arrowMoment, dif_pos hs, dif_neg ht]
      exact exists_hom_atVertexMatrix hs (exists_hom_sourceInv hq hℓ hℓ1 hG hM e
        (fun x => ht (x.symm.trans hs)) hMs)
  · by_cases ht : Q.t e = v
    · simp only [arrowMoment, dif_neg hs, dif_pos ht]
      exact exists_hom_atVertexMatrix ht (exists_hom_targetFactor hq hℓ hℓ1 hG hM e
        fun x => hs (x.trans ht))
    · simp only [arrowMoment, dif_neg hs, dif_neg ht]
      let f : ReflectionAlgebra q (d v) →ₐ[k] B :=
        reflectionLift 1 1 isReflection_one (one_mul 1) (one_mul 1)
      have hf : (reflGen q _).map f = 1 := Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
      refine ⟨f, hf, ?_⟩
      rw [map_reflectionCoeff_scalar hq hℓ hℓ1 1 f (by rw [hf, one_smul]), one_pow, one_smul]

variable [Fintype Q.I₁]

/-- **`C` of the moment map.**  There is a homomorphism out of the reflection algebra of the
vertex `v` carrying the generating matrix to the moment map of `G` and `C` to that of the powers. -/
theorem exists_hom_momentProduct (hMs : ∀ e, sourceFactor (1 : k) M e * Ms e = 1)
    (hMt : ∀ e, targetFactor (1 : k) M e * Mt e = 1) (v : Q.I₀) :
    ∃ f : ReflectionAlgebra q (d v) →ₐ[k] B,
      (reflGen q _).map f = momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v ∧
        (reflectionCoeff q _ ℓ).map f = momentProduct (1 : k) M Ms Mt v := by
  unfold momentProduct
  set g := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v
  set g' := arrowMoment (1 : k) M Ms Mt v
  have hl : ((Finset.univ : Finset Q.I₁).sort.reverse).Pairwise (fun a b => b < a) :=
    List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  revert hl
  generalize (Finset.univ : Finset Q.I₁).sort.reverse = l
  intro hl
  suffices (∀ a, (∀ b ∈ l, b < a) → IsBraidPair q d (l.map g).prod (g a)) ∧
      ∃ f : ReflectionAlgebra q (d v) →ₐ[k] B,
        (reflGen q _).map f = (l.map g).prod ∧
          (reflectionCoeff q _ ℓ).map f = (l.map g').prod from this.2
  induction l with
  | nil =>
    refine ⟨fun a _ => isBraidPair_one_left _ _, reflectionLift 1 1 isReflection_one (one_mul 1)
      (one_mul 1), Matrix.ext fun i j => reflectionLift_gen _ _ _ i j, ?_⟩
    rw [map_reflectionCoeff_scalar hq hℓ hℓ1 1 _
      (by rw [one_smul]; exact Matrix.ext fun i j => reflectionLift_gen _ _ _ i j), one_pow,
      one_smul]
    rfl
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.pairwise_cons.1 hl
    obtain ⟨h3, f, hf, hCf⟩ := ih hl'
    obtain ⟨fx, hfx, hCfx⟩ := exists_hom_arrowMoment hq hℓ hℓ1 hG hM x v (hMs x) (hMt x)
    have hxb : rMat q (d v) * legTwo (d v) (g x) * rMat q⁻¹ (d v) *
        legOne (l.map g).prod (d v) =
        legOne (l.map g).prod (d v) * (rMat q (d v) * legTwo (d v) (g x) * rMat q⁻¹ (d v)) := by
      have := h3 x hx
      simp only [IsBraidPair, vertexRMatrix_self] at this
      simpa only [Matrix.mul_assoc] using this
    obtain ⟨hr, hu⟩ := isReflection_arrowMoment hG v x
    have hF : IsReflection q (l.map g).prod :=
      hf ▸ (isReflection_reflGen q).1.map q f
    have hFu : IsUnit (l.map g).prod := hf ▸
      isUnit_iff_exists.2 ⟨(reflInv q (d v)).map f,
        by rw [← Matrix.map_mul, (isReflection_reflGen q).2.1, map_one_matrix],
        by rw [← Matrix.map_mul, (isReflection_reflGen q).2.2, map_one_matrix]⟩
    obtain ⟨X', hX1, hX2⟩ := isUnit_iff_exists.1 (hu.mul hFu)
    simp only [List.map_cons, List.prod_cons]
    refine ⟨fun a ha => (isBraidPair_arrowMoment hG (ha x List.mem_cons_self) v).mul_left
      (h3 a fun b hb => ha b (List.mem_cons_of_mem _ hb)),
      reflectionLift _ X' (isReflection_mul hF hr hxb) hX1 hX2,
      Matrix.ext fun i j => reflectionLift_gen _ _ _ i j, ?_⟩
    rw [← hCf, show g' x = (reflectionCoeff q (d v) ℓ).map fx from hCfx.symm]
    refine map_reflectionCoeff_mul hq hℓ hℓ1 f fx _ (by rw [hf, hfx]; exact hxb) ?_
    rw [hf, hfx]
    exact Matrix.ext fun i j => reflectionLift_gen _ _ _ i j

end Arrow

end ShortProofs.QuiverMoment

end
