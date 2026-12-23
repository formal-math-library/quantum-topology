import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChangeOfBases
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The based complex of a finite set of graded faces

A finite set of faces with degrees and boundary coefficients that square to zero spans a based
chain complex. Integral incidence numbers twisted by units square to zero when the product of the
two units along a chain of two faces does not depend on the middle face. A change of gauge
multiplies the torsion by the alternating product of the units, and every convex set of faces spans
a complex of its own.

## Main definitions

* `Canon.BasedChainComplex.IsSquareZero`: boundary coefficients that square to zero;
* `Canon.BasedChainComplex.ofFaces`: the based complex of the faces;
* `Canon.BasedChainComplex.twist`: incidence numbers twisted by units;
* `Canon.BasedChainComplex.IsCocycle`: the units depend on the ends of a chain of two faces only.

## Main results

* `Canon.BasedChainComplex.torsion_eq_prod_units`
* `Canon.BasedChainComplex.torsion_ofFaces_gauge`
* `Canon.BasedChainComplex.exists_sign_torsion_ofFaces`
* `Canon.BasedChainComplex.submatrix_faceSplit`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {σ τ : Type*} {R S : Type*} [CommRing R] [CommRing S]

section Faces

variable [Fintype σ] (deg : σ → ℕ)

/-- The coefficients `a r s` of the face `r` in the boundary of `s` compose to zero between
degrees that differ by two. -/
def IsSquareZero (a : σ → σ → R) : Prop :=
  ∀ r s, deg s = deg r + 2 → ∑ t with deg t = deg r + 1, a r t * a t s = 0

/-- The order of the faces of one degree. -/
def faceEquiv (i : ℕ) : Fin (Fintype.card {s // deg s = i}) ≃ {s // deg s = i} :=
  (Fintype.equivFin _).symm

/-- The based chain complex spanned by a finite set of graded faces. -/
def ofFaces (a : σ → σ → R) (ha : IsSquareZero deg a) : BasedChainComplex R where
  length := univ.sup deg
  rank i := Fintype.card {s // deg s = i}
  rank_eq_zero i hi := Fintype.card_eq_zero_iff.2
    ⟨fun s => hi.not_ge (s.2 ▸ le_sup (f := deg) (mem_univ s.1))⟩
  differential i := Matrix.of fun k j => a (faceEquiv deg i k) (faceEquiv deg (i + 1) j)
  differential_mul i := by
    ext k j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have h := ha (faceEquiv deg i k) (faceEquiv deg (i + 1 + 1) j)
      (by rw [(faceEquiv deg i k).2, (faceEquiv deg (i + 1 + 1) j).2])
    rw [(faceEquiv deg i k).2,
      Finset.sum_subtype _ (p := fun t => deg t = i + 1) (fun t => by simp)] at h
    exact ((faceEquiv deg (i + 1)).sum_comp (fun t => a (faceEquiv deg i k) t *
      a t (faceEquiv deg (i + 1 + 1) j))).trans h

variable {deg}

theorem ofFaces_differential {a : σ → σ → R} (ha : IsSquareZero deg a) (i : ℕ)
    (k : Fin ((ofFaces deg a ha).rank i)) (j : Fin ((ofFaces deg a ha).rank (i + 1))) :
    (ofFaces deg a ha).differential i k j = a (faceEquiv deg i k) (faceEquiv deg (i + 1) j) :=
  rfl

theorem IsSquareZero.map {a : σ → σ → R} (ha : IsSquareZero deg a) (f : R →+* S) :
    IsSquareZero deg fun r s => f (a r s) := fun r s h => by
  simp [← map_mul, ← map_sum, ha r s h]

theorem baseChange_ofFaces {a : σ → σ → R} (ha : IsSquareZero deg a) (f : R →+* S) :
    (ofFaces deg a ha).baseChange f = ofFaces deg _ (ha.map f) :=
  rfl

/-- The coefficients restricted to a convex set of faces square to zero. -/
theorem IsSquareZero.restrict {a : σ → σ → R} (ha : IsSquareZero deg a) {p : σ → Prop}
    [Fintype (Subtype p)] (hp : ∀ r t s, p r → p s → a r t ≠ 0 → a t s ≠ 0 → p t) :
    IsSquareZero (fun s : Subtype p => deg s) fun r s => a r s := by
  classical
  intro r s h
  refine Eq.trans ?_ (ha r s h)
  rw [← Finset.sum_subset (s₁ := univ.filter fun t => deg t = deg r + 1 ∧ p t)
    (fun t ht => by simp_all) fun t ht ht' => ?_]
  · refine Finset.sum_nbij Subtype.val (fun t ht => by simpa [t.2] using ht)
      (fun t _ t' _ h => Subtype.ext h) (fun t ht => ?_) fun t _ => rfl
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
    exact ⟨⟨t, ht.2⟩, by simpa using ht.1, rfl⟩
  · by_contra h0
    exact ht' (by simpa using ⟨(mem_filter.1 ht).2,
      hp r t s r.2 s.2 (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)⟩)

end Faces

/-- Incidence numbers twisted by units. -/
def twist (d : σ → σ → ℤ) (w : σ → σ → Rˣ) (r s : σ) : R :=
  (d r s : R) * w r s

/-- Along the chains of two faces between given ends the product of the two weights is one and
the same. -/
def IsCocycle (d : σ → σ → ℤ) (w : σ → σ → Rˣ) : Prop :=
  ∀ r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 → w r t * w t s = w r t' * w t' s

theorem IsCocycle.map {d : σ → σ → ℤ} {w : σ → σ → Rˣ} (hw : IsCocycle d w) (f : R →+* S) :
    IsCocycle d fun r s => Units.map (f : R →* S) (w r s) := fun r t t' s h₁ h₂ h₃ h₄ => by
  rw [← map_mul, ← map_mul, hw r t t' s h₁ h₂ h₃ h₄]

theorem map_twist (d : σ → σ → ℤ) (w : σ → σ → Rˣ) (f : R →+* S) (r s : σ) :
    f (twist d w r s) = twist d (fun r s => Units.map (f : R →* S) (w r s)) r s := by
  simp [twist]

theorem IsSquareZero.twist [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ} (hd : IsSquareZero deg d)
    {w : σ → σ → Rˣ} (hw : IsCocycle d w) : IsSquareZero deg (twist d w : σ → σ → R) := by
  intro r s h
  set T := univ.filter fun t => deg t = deg r + 1
  by_cases h0 : ∃ t, d r t ≠ 0 ∧ d t s ≠ 0
  · obtain ⟨t₀, h₁, h₂⟩ := h0
    calc ∑ t ∈ T, BasedChainComplex.twist d w r t * BasedChainComplex.twist d w t s
        = ∑ t ∈ T, ((d r t * d t s : ℤ) : R) * (w r t₀ * w t₀ s : Rˣ) := by
          refine sum_congr rfl fun t _ => ?_
          by_cases ht : d r t = 0 ∨ d t s = 0
          · rcases ht with ht | ht <;> simp [BasedChainComplex.twist, ht]
          · rw [← hw r t t₀ s (fun e => ht (.inl e)) (fun e => ht (.inr e)) h₁ h₂]
            simp only [BasedChainComplex.twist, Units.val_mul, Int.cast_mul]
            ring
      _ = 0 := by rw [← sum_mul, ← Int.cast_sum, hd r s h, Int.cast_zero, zero_mul]
  · refine sum_eq_zero fun t _ => ?_
    rcases not_and_or.1 (not_exists.1 h0 t) with ht | ht <;>
      simp [BasedChainComplex.twist, not_not.1 ht]

/-- Extension of scalars moves the twisting units. -/
theorem baseChange_ofFaces_twist [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ}
    (hd : IsSquareZero deg d) {w : σ → σ → Rˣ} (hw : IsCocycle d w) (f : R →+* S) :
    (ofFaces deg (twist d w) (hd.twist hw)).baseChange f =
      ofFaces deg (twist d fun r s => Units.map (f : R →* S) (w r s)) (hd.twist (hw.map f)) := by
  rw [baseChange_ofFaces]
  congr 1
  exact funext₂ (map_twist d w f)

section Field

variable {F : Type*} [Field F]

/-- A change of bases by permutations and nonzero scalars multiplies the torsion by the signs of
the permutations and the alternating product of the scalars. -/
theorem torsion_eq_prod_units {C D : BasedChainComplex F}
    (π : ∀ i, Fin (C.rank i) ≃ Fin (D.rank i)) (c : ∀ i, Fin (C.rank i) → Fˣ)
    (hd : ∀ i k j, D.differential i (π i k) (π (i + 1) j) * c (i + 1) j
      = c i k * C.differential i k j)
    {L : ℕ} (hL : C.length ≤ L) :
    (C.IsAcyclic ↔ D.IsAcyclic) ∧ ∀ (hC : C.IsAcyclic) (hD : D.IsAcyclic),
      hD.torsion = (((∏ i ∈ range (L + 1), Equiv.Perm.sign
          ((π i).trans (finCongr (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)) : ℤˣ) : ℤ) : F) *
        (∏ i ∈ range (L + 1), (∏ k, (c i k : F)) ^ ((-1 : ℤ) ^ (i + 1))) * hC.torsion := by
  let e : ∀ i, C.Chains i ≃ₗ[F] D.Chains i := fun i =>
    (LinearEquiv.piCongrRight fun k => LinearEquiv.smulOfUnit (c i k)).trans
      (LinearEquiv.funCongrLeft F F (π i).symm)
  have hap : ∀ i x l, e i x l = c i ((π i).symm l) * x ((π i).symm l) := fun i x l => by
    simp [e, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, LinearEquiv.smulOfUnit]
    rfl
  have he : ∀ i x, D.d i (e (i + 1) x) = e i (C.d i x) := fun i x => by
    funext l
    obtain ⟨k, rfl⟩ := (π i).surjective l
    rw [hap, Equiv.symm_apply_apply]
    change ∑ m, D.differential i (π i k) m * e (i + 1) x m
      = _ * ∑ j, C.differential i k j * x j
    rw [Finset.mul_sum, ← (π (i + 1)).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hap, Equiv.symm_apply_apply, ← mul_assoc, hd, mul_assoc]
  let P i : Equiv.Perm (Fin (C.rank i)) :=
    (π i).trans (finCongr (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)
  have hdet : ∀ i, LinearMap.det (castEndomorphism e i) =
      (((Equiv.Perm.sign (P i) : ℤˣ) : ℤ) : F) * ∏ k, (c i k : F) := fun i => by
    have h : LinearMap.toMatrix' (castEndomorphism e i) =
        (Matrix.diagonal fun k => (c i k : F)).submatrix (P i).symm id := by
      ext m j
      rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
      show e i _ _ = _
      rw [hap]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
      rfl
    rw [← LinearMap.det_toMatrix', h, Matrix.det_permute, Equiv.Perm.sign_symm,
      Matrix.det_diagonal]
  refine ⟨isAcyclic_iff_of_equiv e he, fun hC hD => ?_⟩
  set M := max L D.length
  have hM : ∀ i ∈ range (M + 1), i ∉ range (L + 1) → C.rank i = 0 := fun i _ hi =>
    C.rank_eq_zero i (by simp at hi; omega)
  rw [IsAcyclic.torsion, IsAcyclic.torsion, ← hD.homologyBasis_eq (mapHomologyBasis e he _),
    torsion_mapHomologyBasis e he _ (le_trans hL (le_max_left L D.length)) (le_max_right _ _)]
  congr 1
  rw [← prod_subset (range_subset_range.2 (Nat.succ_le_succ (le_max_left L D.length)))
    fun i hi hi' => ?_]
  · rw [Units.coe_prod, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hdet, mul_zpow]
    change _ = (((Equiv.Perm.sign (P i) : ℤˣ) : ℤ) : F) * _
    rcases Int.units_eq_one_or (Equiv.Perm.sign (P i)) with h | h <;>
      rcases neg_one_pow_eq_or ℤ (i + 1) with h' | h' <;> simp [h, h', inv_neg]
  · have : IsEmpty (Fin (C.rank i)) := by rw [hM i hi hi']; infer_instance
    rw [← LinearMap.det_toMatrix', Matrix.det_isEmpty, _root_.one_zpow]

/-- A change of bases by permutations and nonzero scalars multiplies the torsion, up to sign, by
the alternating product of the scalars. -/
theorem exists_sign_torsion_eq_prod_units {C D : BasedChainComplex F}
    (π : ∀ i, Fin (C.rank i) ≃ Fin (D.rank i)) (c : ∀ i, Fin (C.rank i) → Fˣ)
    (hd : ∀ i k j, D.differential i (π i k) (π (i + 1) j) * c (i + 1) j
      = c i k * C.differential i k j)
    {L : ℕ} (hL : C.length ≤ L) :
    (C.IsAcyclic ↔ D.IsAcyclic) ∧ ∃ ε : ℤˣ, ∀ (hC : C.IsAcyclic) (hD : D.IsAcyclic),
      hD.torsion = ((ε : ℤ) : F) * (∏ i ∈ range (L + 1),
        (∏ k, (c i k : F)) ^ ((-1 : ℤ) ^ (i + 1))) * hC.torsion :=
  ⟨(torsion_eq_prod_units π c hd hL).1, _, (torsion_eq_prod_units π c hd hL).2⟩

/-- The alternating product, degree by degree, of units given on the faces. -/
theorem prod_prod_faceEquiv_zpow [Fintype σ] (deg : σ → ℕ) (c : σ → F) :
    ∏ i ∈ range (univ.sup deg + 1), (∏ k, c (faceEquiv deg i k).1) ^ ((-1 : ℤ) ^ (i + 1)) =
      ∏ s, c s ^ ((-1 : ℤ) ^ (deg s + 1)) := by
  rw [← prod_fiberwise_of_maps_to (g := deg) (t := range (univ.sup deg + 1))
    (fun s _ => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := deg) (mem_univ s))))]
  refine prod_congr rfl fun i _ => ?_
  rw [Finset.prod_subtype _ (p := fun s => deg s = i) (fun s => by simp),
    ← (faceEquiv deg i).prod_comp, ← Finset.prod_zpow]
  exact prod_congr rfl fun k _ => by rw [(faceEquiv deg i k).2]

/-- A change of gauge of the faces multiplies the torsion by the alternating product of the
gauge. -/
theorem torsion_ofFaces_gauge [Fintype σ] {deg : σ → ℕ} {a b : σ → σ → F}
    (ha : IsSquareZero deg a) (hb : IsSquareZero deg b) (c : σ → Fˣ)
    (hab : ∀ r s, deg s = deg r + 1 → b r s * c s = c r * a r s) :
    ((ofFaces deg a ha).IsAcyclic ↔ (ofFaces deg b hb).IsAcyclic) ∧
      ∀ (hC : (ofFaces deg a ha).IsAcyclic) (hD : (ofFaces deg b hb).IsAcyclic),
        hD.torsion = (∏ s, (c s : F) ^ ((-1 : ℤ) ^ (deg s + 1))) * hC.torsion := by
  obtain ⟨h₁, h₂⟩ := torsion_eq_prod_units (C := ofFaces deg a ha) (D := ofFaces deg b hb)
    (fun i => Equiv.refl _) (fun i k => c (faceEquiv deg i k).1)
    (fun i k j => hab (faceEquiv deg i k).1 (faceEquiv deg (i + 1) j).1
      (by rw [(faceEquiv deg i k).2, (faceEquiv deg (i + 1) j).2]))
    (le_refl _)
  refine ⟨h₁, fun hC hD => ?_⟩
  rw [h₂ hC hD, prod_eq_one fun i _ => ?_, Units.val_one, Int.cast_one, _root_.one_mul]
  swap
  · exact (congrArg Equiv.Perm.sign (Equiv.ext fun k => Fin.ext rfl)).trans Equiv.Perm.sign_refl
  congr 1
  exact prod_prod_faceEquiv_zpow deg fun s => (c s : F)

/-- Complexes of faces whose coefficients differ by a bijection and a gauge have torsions that
differ, up to sign, by the alternating product of the gauge. -/
theorem exists_sign_torsion_ofFaces [Fintype σ] [Fintype τ] {deg : σ → ℕ} {deg' : τ → ℕ}
    {a : σ → σ → F} (ha : IsSquareZero deg a) {b : τ → τ → F} (hb : IsSquareZero deg' b)
    (φ : σ ≃ τ) (hφ : ∀ s, deg' (φ s) = deg s) (c : σ → Fˣ)
    (hab : ∀ r s, deg s = deg r + 1 → b (φ r) (φ s) * c s = c r * a r s) :
    ((ofFaces deg a ha).IsAcyclic ↔ (ofFaces deg' b hb).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hC : (ofFaces deg a ha).IsAcyclic) (hD : (ofFaces deg' b hb).IsAcyclic),
        hD.torsion = ((ε : ℤ) : F) * (∏ s, (c s : F) ^ ((-1 : ℤ) ^ (deg s + 1))) * hC.torsion := by
  let φ' i : {s // deg s = i} ≃ {t // deg' t = i} :=
    φ.subtypeEquiv fun s => by rw [hφ]
  obtain ⟨h₁, ε, h₂⟩ := exists_sign_torsion_eq_prod_units (C := ofFaces deg a ha)
    (D := ofFaces deg' b hb)
    (fun i => (faceEquiv deg i).trans ((φ' i).trans (faceEquiv deg' i).symm))
    (fun i k => c (faceEquiv deg i k).1)
    (fun i k j => by
      have h := hab (faceEquiv deg i k).1 (faceEquiv deg (i + 1) j).1
        (by rw [(faceEquiv deg i k).2, (faceEquiv deg (i + 1) j).2])
      change b (faceEquiv deg' i ((faceEquiv deg' i).symm (φ' i (faceEquiv deg i k)))).1
        (faceEquiv deg' (i + 1) ((faceEquiv deg' (i + 1)).symm
          (φ' (i + 1) (faceEquiv deg (i + 1) j)))).1 * _ = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h)
    (le_refl _)
  refine ⟨h₁, ε, fun hC hD => ?_⟩
  rw [h₂ hC hD]
  congr 2
  exact prod_prod_faceEquiv_zpow deg fun s => (c s : F)

/-- Relabelling the faces multiplies all torsions by one sign, whatever the coefficients. -/
theorem exists_sign_forall_torsion_ofFaces_equiv [Fintype σ] [Fintype τ] {deg : σ → ℕ}
    {deg' : τ → ℕ} (φ : σ ≃ τ) (hφ : ∀ s, deg' (φ s) = deg s) :
    ∃ ε : ℤˣ, ∀ (a : σ → σ → F) (b : τ → τ → F) (ha : IsSquareZero deg a)
      (hb : IsSquareZero deg' b), (∀ r s, b (φ r) (φ s) = a r s) →
      ((ofFaces deg a ha).IsAcyclic ↔ (ofFaces deg' b hb).IsAcyclic) ∧
        ∀ (hC : (ofFaces deg a ha).IsAcyclic) (hD : (ofFaces deg' b hb).IsAcyclic),
          hD.torsion = ((ε : ℤ) : F) * hC.torsion := by
  let φ' i : {s // deg s = i} ≃ {t // deg' t = i} := φ.subtypeEquiv fun s => by rw [hφ]
  let π i := (faceEquiv deg i).trans ((φ' i).trans (faceEquiv deg' i).symm)
  refine ⟨∏ i ∈ range (univ.sup deg + 1), Equiv.Perm.sign
    ((π i).trans (finCongr (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)), fun a b ha hb hab => ?_⟩
  obtain ⟨h₁, h₂⟩ := torsion_eq_prod_units (C := ofFaces deg a ha) (D := ofFaces deg' b hb) π
    (fun _ _ => 1) (fun i k j => by
      change b (faceEquiv deg' i ((faceEquiv deg' i).symm (φ' i (faceEquiv deg i k)))).1
        (faceEquiv deg' (i + 1) ((faceEquiv deg' (i + 1)).symm
          (φ' (i + 1) (faceEquiv deg (i + 1) j)))).1 * _ = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Units.val_one, mul_one,
        _root_.one_mul]
      exact hab (faceEquiv deg i k).1 (faceEquiv deg (i + 1) j).1)
    (le_refl _)
  refine ⟨h₁, fun hC hD => ?_⟩
  rw [h₂ hC hD]
  simp only [Units.val_one, prod_const_one, _root_.one_zpow, mul_one]
  rfl

end Field

/-- The division of the faces of each degree into those in a set and the others. -/
def faceSplit [Fintype σ] (deg : σ → ℕ) (p : σ → Prop) [DecidablePred p] (i : ℕ) :
    Fin (Fintype.card {s // deg s = i}) ≃
      Fin (Fintype.card {s : Subtype p // deg s = i}) ⊕
        Fin (Fintype.card {s : {s // ¬p s} // deg s = i}) :=
  ((faceEquiv deg i).trans ((Equiv.sumCompl fun s : {s // deg s = i} => p s).symm.trans
    (Equiv.sumCongr
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ p).trans
        ((Equiv.subtypeEquivRight fun _ => and_comm).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter p fun s => deg s = i).symm))
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun s => ¬p s).trans
        ((Equiv.subtypeEquivRight fun _ => and_comm).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter (fun s => ¬p s) fun s => deg s = i).symm))))).trans
    (Equiv.sumCongr (faceEquiv (fun s : Subtype p => deg s) i).symm
      (faceEquiv (fun s : {s // ¬p s} => deg s) i).symm)

@[simp]
theorem faceEquiv_faceSplit_symm_inl [Fintype σ] (deg : σ → ℕ) (p : σ → Prop) [DecidablePred p]
    (i : ℕ) (k : Fin (Fintype.card {s : Subtype p // deg s = i})) :
    (faceEquiv deg i ((faceSplit deg p i).symm (Sum.inl k))).1 =
      (faceEquiv (fun s : Subtype p => deg s) i k).1.1 := by
  simp [faceSplit]

@[simp]
theorem faceEquiv_faceSplit_symm_inr [Fintype σ] (deg : σ → ℕ) (p : σ → Prop) [DecidablePred p]
    (i : ℕ) (k : Fin (Fintype.card {s : {s // ¬p s} // deg s = i})) :
    (faceEquiv deg i ((faceSplit deg p i).symm (Sum.inr k))).1 =
      (faceEquiv (fun s : {s // ¬p s} => deg s) i k).1.1 := by
  simp [faceSplit]

/-- A set of faces closed under boundaries makes the differential block triangular. -/
theorem submatrix_faceSplit [Fintype σ] {deg : σ → ℕ} {a : σ → σ → R} (ha : IsSquareZero deg a)
    {p : σ → Prop} [DecidablePred p] (hp : ∀ r s, p s → a r s ≠ 0 → p r)
    (hA : IsSquareZero (fun s : Subtype p => deg s) fun r s => a r s)
    (hB : IsSquareZero (fun s : {s // ¬p s} => deg s) fun r s => a r s) (i : ℕ) :
    ((ofFaces deg a ha).differential i).submatrix (faceSplit deg p i).symm
        (faceSplit deg p (i + 1)).symm =
      fromBlocks ((ofFaces _ _ hA).differential i)
        (Matrix.of fun k j => a (faceEquiv (fun s : Subtype p => deg s) i k).1
          (faceEquiv (fun s : {s // ¬p s} => deg s) (i + 1) j).1)
        0 ((ofFaces _ _ hB).differential i) := by
  ext (k | k) (j | j)
  · exact congr_arg₂ a (faceEquiv_faceSplit_symm_inl ..) (faceEquiv_faceSplit_symm_inl ..)
  · exact congr_arg₂ a (faceEquiv_faceSplit_symm_inl ..) (faceEquiv_faceSplit_symm_inr ..)
  · show a _ _ = 0
    rw [faceEquiv_faceSplit_symm_inr, faceEquiv_faceSplit_symm_inl]
    by_contra h
    exact (faceEquiv (fun s : {s // ¬p s} => deg s) i k).1.2
      (hp _ _ (faceEquiv (fun s : Subtype p => deg s) (i + 1) j).1.2 h)
  · exact congr_arg₂ a (faceEquiv_faceSplit_symm_inr ..) (faceEquiv_faceSplit_symm_inr ..)

end Canon.BasedChainComplex
