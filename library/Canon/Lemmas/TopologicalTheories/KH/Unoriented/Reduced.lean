/-
The reduced cone at a block of the family of a grid in characteristic two.
-/
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Cone

/-!
# The reduced cone at a block

The inclusion and the projection of the reduced skew cone are natural in the weights, so they
commute with the gauges of the other blocks and make the reduced cone a retract of the cone in the
sense of families (`FarTopology.KH.isRetraction_skewCone`).  The retract has the matrices of
`skewSmoothing` (`FarTopology.KH.reducedSkewCone_mat`).

## Main declarations

* `FarTopology.KH.reducedSkewCone`, `FarTopology.KH.reducedSkewCone_mat`.
-/

open Finset Function Grid Matrix

noncomputable section

namespace FarTopology.KH

open Dowlin MvPolynomial

variable {A : Type} [CommRing A] [CharP A 2] {n k m : ℕ} (G : BlockGrid A n k) (g : Fin k → A)
  {e : Fin k → Fin m} (he : Injective e) (S : SignAssignment n) (j : Fin k) (c : Fin m → Bool)

omit [CharP A 2] in
/-- The substitution of zero at a block, on the weights. -/
theorem substVar_comp_skewPushWeight (i : Fin m) :
    (substVar i 0).toRingHom ∘ skewPushWeight G g e c =
      skewWeightAt G C g (c ∘ e) ((substVar i 0).toRingHom ∘ X ∘ e) := by
  rw [skewPushWeight, map_skewWeightAt]
  congr 1
  ext a
  simp

/-- The intertwiner at the block `i` on one copy of the states, seen from the block `j`. -/
def otherSkewGauge (i : Fin m) : Equiv.Perm (Fin n) → A :=
  if i = e j then fun _ => 1 else ((skewFamily G g S).push e he).gauge i

/-- The weights on the two sides of the substitution at `i` are balanced. -/
theorem otherSkewGauge_balanced (i : Fin m) (r : EmptyRectB n) :
    (substVar i 0).toRingHom
        (cellWeight (offBlock (skewPushWeight G g e (update c i false)) (G.point j)) r.rect.chain) *
      C (otherSkewGauge G g he S j i r.tgt) =
    C (otherSkewGauge G g he S j i r.src) * cellWeight
        (offBlock ((substVar i 0).toRingHom ∘ skewPushWeight G g e (update c i true)) (G.point j))
        r.rect.chain := by
  rw [map_cellWeight, BlockGrid.comp_offBlock, substVar_comp_skewPushWeight,
    substVar_comp_skewPushWeight]
  by_cases hi : ∃ t, t ≠ j ∧ e t = i
  · obtain ⟨t, ht, rfl⟩ := hi
    have hg : ∀ x, otherSkewGauge G g he S j (e t) x =
        if x (G.point t).1 = (G.point t).2 then g t else 1 := fun x => by
      simp only [otherSkewGauge, if_neg (he.ne ht), Family.push, he.extend_apply]
      rfl
    have hv : (substVar (e t) (0 : MvPolynomial (Fin m) A)).toRingHom ∘ X ∘ e =
        update (X ∘ e) t 0 := by
      funext s
      rcases eq_or_ne s t with rfl | hs
      · simp
      · simp [hs, substVar_X_of_ne (he.ne hs)]
    rw [hv]
    let rest : Fin n × Fin n → MvPolynomial (Fin m) A := (C ∘ G.weight) *
      ∏ s ∈ univ.erase t, cornerWeight (G.point s) (skewValues (c (e s)) (C (g s)) (X (e s)))
    have hsplit : ∀ b, offBlock (skewWeightAt G C g (update c (e t) b ∘ e) (update (X ∘ e) t 0))
        (G.point j) = cornerWeight (G.point t) (skewValues b (C (g t)) 0) *
          offBlock rest (G.point j) := by
      intro b
      funext x
      simp only [offBlock, Pi.mul_apply]
      split_ifs with hx
      · rw [G.cornerWeight_other j ht _ (Or.inl (BlockGrid.mem_block_iff.1 hx).1), one_mul]
      · simp only [skewWeightAt, cornersWeight, Pi.mul_apply, Finset.prod_apply, rest,
          ← mul_prod_erase univ _ (mem_univ t), Function.comp_apply, update_self]
        rw [prod_congr rfl (g := fun s =>
          cornerWeight (G.point s) (skewValues (c (e s)) (C (g s)) (X (e s))) x) fun s hs => by
            rw [update_of_ne (he.ne (ne_of_mem_erase hs)), update_of_ne (ne_of_mem_erase hs),
              Function.comp_apply]]
        ring
    rw [hsplit, hsplit, cellWeight_mul, cellWeight_mul, cellWeight_cornerWeight G.two_le,
      cellWeight_cornerWeight G.two_le, hg, hg]
    have hb := congrArg (fun p : ℕ => (C (g t) : MvPolynomial (Fin m) A) ^ p)
      (balance_at_point (G.point t) r)
    simp only [pow_add, pow_ite, pow_one, pow_zero] at hb
    simp only [skewValues, cond_true, cond_false, add_zero, one_pow, one_mul, mul_one,
      apply_ite C, map_one]
    linear_combination -(cellWeight (offBlock rest (G.point j)) r.rect.chain) * hb
  · push Not at hi
    have hg : ∀ x, otherSkewGauge G g he S j i x = 1 := by
      intro x
      simp only [otherSkewGauge]
      split_ifs with h
      · rfl
      · simp only [Family.push]
        rw [extend_apply' _ _ _ fun ⟨t, ht⟩ => hi t (fun h' => h (by rw [← ht, h'])) ht]
    rw [hg, hg, map_one, mul_one, one_mul]
    congr 1
    refine offBlock_cornersWeight_congr G C j fun t ht => ?_
    simp [update_of_ne (hi t ht)]

/-- The number of steps after which the bend vanishes. -/
def bendBound (n : ℕ) : ℕ := Fintype.card (Equiv.Perm (Fin n))

/-- The matrix of the inclusion of the reduced cone. -/
def skewInclMatrix (e : Fin k → Fin m) (c : Fin m → Bool) :
    Matrix (ThroughState (G.point j) ⊕ ThroughState (G.point j))
      (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) (MvPolynomial (Fin m) A) :=
  coordMatrix (smoothingCoords (G.point j)) (coneCoords (G.point j))
    (skewIncl (skewBlock G g S j e c) (C (skewScalar G g j)) (bendBound n))

/-- The matrix of the projection to the reduced cone. -/
def skewProjMatrix (e : Fin k → Fin m) (c : Fin m → Bool) :
    Matrix (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))
      (ThroughState (G.point j) ⊕ ThroughState (G.point j)) (MvPolynomial (Fin m) A) :=
  coordMatrix (coneCoords (G.point j)) (smoothingCoords (G.point j))
    (skewProj (skewBlock G g S j e c) (C (skewScalar G g j)) (bendBound n))

omit [CharP A 2] in
/-- A balanced rescaling carries the matrices of the natural maps of two block algebras to each
other. -/
theorem semiconj_skewMatrices {P P' : Type} [CommRing P] [CommRing P'] (σ : P →+* P')
    {z : Fin n × Fin n} (hn : 2 ≤ n) {w : Fin n × Fin n → P} {w' : Fin n × Fin n → P'}
    {g : Equiv.Perm (Fin n) → P'}
    (h : ∀ r : EmptyRectB n, σ (cellWeight (offBlock w z) r.rect.chain) * g r.tgt =
      g r.src * cellWeight (offBlock w' z) r.rect.chain)
    (hrow : ∀ i, i = z.2 ∨ i = predCircle z.2 → σ (rowProd z w i) = rowProd z w' i)
    (hcol : ∀ i, i = z.1 ∨ i = predCircle z.1 → σ (colProd z w i) = colProd z w' i)
    (N : ℕ) (t : P) :
    (diagonal (Sum.elim (fun y : ThroughState z => g y.1) fun y => g y.1) *
        coordMatrix (smoothingCoords z) (coneCoords z)
          (skewIncl (blockAlgebra z S w' hn) (σ t) N) =
      (coordMatrix (smoothingCoords z) (coneCoords z)
          (skewIncl (blockAlgebra z S w hn) t N)).map σ *
        diagonal (Sum.elim g g)) ∧
    (diagonal (Sum.elim g g) *
        coordMatrix (coneCoords z) (smoothingCoords z)
          (skewProj (blockAlgebra z S w' hn) (σ t) N) =
      (coordMatrix (coneCoords z) (smoothingCoords z)
          (skewProj (blockAlgebra z S w hn) t N)).map σ *
        diagonal (Sum.elim (fun y : ThroughState z => g y.1) fun y => g y.1)) := by
  obtain ⟨f, h₁, h₂⟩ : ∃ f : BlockAlgebra.Hom σ (blockAlgebra z S w hn) (blockAlgebra z S w' hn),
      (∀ v, f.onSmoothing (smoothingCoords z v) = smoothingCoords z fun x =>
        σ (v x) * Sum.elim (fun y : ThroughState z => g y.1) (fun y => g y.1) x) ∧
      ∀ v, f.onCone (coneCoords z v) = coneCoords z fun x => σ (v x) * Sum.elim g g x :=
    ⟨blockAlgebraHom σ S z hn h hrow hcol, gaugeMap_smoothingCoords z σ g,
      gaugeMap_coneCoords z σ g⟩
  generalize blockAlgebra z S w hn = B, blockAlgebra z S w' hn = B' at f h₁ h₂ ⊢
  have e₁ := coordMatrix_semiconj (smoothingCoords z) (coneCoords z) σ
    (eN := smoothingCoords z) (eN' := coneCoords z) (T := f.onSmoothing) (T' := f.onCone) h₁ h₂
    (map_skewIncl f t N)
  have e₂ := coordMatrix_semiconj (coneCoords z) (smoothingCoords z) σ
    (eN := coneCoords z) (eN' := smoothingCoords z) (T := f.onCone) (T' := f.onSmoothing) h₂ h₁
    (map_skewProj f t N)
  exact ⟨e₁, e₂⟩

/-- The inclusion and the projection intertwine. -/
theorem intertwine_skewMatrices (i : Fin m) :
    (diagonal (fun x => (C (Sum.elim (fun y => otherSkewGauge G g he S j i y.1)
        (fun y => otherSkewGauge G g he S j i y.1) x) : MvPolynomial (Fin m) A)) *
      (skewInclMatrix G g S j e (update c i true)).map (substVar i 0) =
    (skewInclMatrix G g S j e (update c i false)).map (substVar i 0) *
      diagonal (fun x => C (Sum.elim (otherSkewGauge G g he S j i)
        (otherSkewGauge G g he S j i) x))) ∧
    (diagonal (fun x => (C (Sum.elim (otherSkewGauge G g he S j i)
        (otherSkewGauge G g he S j i) x) : MvPolynomial (Fin m) A)) *
      (skewProjMatrix G g S j e (update c i true)).map (substVar i 0) =
    (skewProjMatrix G g S j e (update c i false)).map (substVar i 0) *
      diagonal (fun x => C (Sum.elim (fun y => otherSkewGauge G g he S j i y.1)
        (fun y => otherSkewGauge G g he S j i y.1) x))) := by
  set σ := (substVar i (0 : MvPolynomial (Fin m) A)).toRingHom with hσ
  have hone : ∀ a, σ (C a) = C a := fun a => substVar_C _ _ _
  have hrow : ∀ b a, a = (G.point j).2 ∨ a = predCircle (G.point j).2 →
      σ (rowProd (G.point j) (skewPushWeight G g e (update c i b)) a) =
        rowProd (G.point j) (σ ∘ skewPushWeight G g e (update c i true)) a := fun b a ha => by
    have h : a ∈ pointRows (G.point j) := by simpa [pointRows] using ha
    rw [hσ, substVar_comp_skewPushWeight, skewPushWeight, skewWeightAt, skewWeightAt,
      rowProd_cornersWeight G _ _ _ h, rowProd_cornersWeight G _ _ _ h, ← hσ, hone]
  have hcol : ∀ b a, a = (G.point j).1 ∨ a = predCircle (G.point j).1 →
      σ (colProd (G.point j) (skewPushWeight G g e (update c i b)) a) =
        colProd (G.point j) (σ ∘ skewPushWeight G g e (update c i true)) a := fun b a ha => by
    have h : a ∈ pointCols (G.point j) := by simpa [pointCols] using ha
    rw [hσ, substVar_comp_skewPushWeight, skewPushWeight, skewWeightAt, skewWeightAt,
      colProd_cornersWeight G _ _ _ h, colProd_cornersWeight G _ _ _ h, ← hσ, hone]
  have hplain : ∀ r : EmptyRectB n,
      σ (cellWeight (offBlock (skewPushWeight G g e (update c i true)) (G.point j)) r.rect.chain) *
          1 =
        1 * cellWeight (offBlock (σ ∘ skewPushWeight G g e (update c i true)) (G.point j))
          r.rect.chain := fun r => by
    rw [mul_one, one_mul, map_cellWeight, BlockGrid.comp_offBlock]
  have t := semiconj_skewMatrices S σ G.two_le (g := fun _ => 1) hplain (hrow true) (hcol true)
    (bendBound n) (C (skewScalar G g j))
  have f := semiconj_skewMatrices S σ G.two_le
    (g := fun x => C (otherSkewGauge G g he S j i x))
    (otherSkewGauge_balanced G g he S j c i) (hrow false) (hcol false) (bendBound n)
    (C (skewScalar G g j))
  simp only [Sum.elim_lam_const_lam_const, diagonal_one, Matrix.one_mul, Matrix.mul_one,
    hone] at t f
  have hc : ∀ {α β : Type} (u : α → A) (v : β → A),
      (fun x => (C (Sum.elim u v x) : MvPolynomial (Fin m) A)) =
        Sum.elim (fun x => C (u x)) fun x => C (v x) := fun u v => Sum.comp_elim C u v
  rw [hc, hc]
  exact ⟨BlockGrid.intertwine_of_semiconj t.1.symm f.1,
    BlockGrid.intertwine_of_semiconj t.2.symm f.2⟩

include he in
/-- The composites of the two matrices are the identity and homotopic to it. -/
theorem exists_homotopy_skewMatrices :
    skewInclMatrix G g S j e c * skewProjMatrix G g S j e c = 1 ∧
      ∃ h, skewProjMatrix G g S j e c * skewInclMatrix G g S j e c - 1 =
        (((skewFamily G g S).push e he).cone 1 (e j)).mat c * h +
          h * (((skewFamily G g S).push e he).cone 1 (e j)).mat c := by
  have hK := skewBend_pow_eq_zero (G.point j) S (skewPushWeight G g e c) G.two_le
    (C (skewScalar G g j))
  constructor
  · rw [skewInclMatrix, skewProjMatrix, ← coordMatrix_comp,
      ← coordMatrix_id (smoothingCoords _)]
    exact congrArg _ (LinearMap.ext fun v => skewProj_skewIncl _ _ _ v)
  · refine ⟨coordMatrix (coneCoords (G.point j)) (coneCoords (G.point j))
      (skewHomotopy (skewBlock G g S j e c) (C (skewScalar G g j)) (bendBound n)), ?_⟩
    rw [skewInclMatrix, skewProjMatrix, ← coordMatrix_comp, cone_mat_eq_coordMatrix G g S j c he,
      ← coordMatrix_comp, ← coordMatrix_comp, ← coordMatrix_id (coneCoords _),
      ← coordMatrix_sub, ← coordMatrix_add]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    have h := skewIncl_skewProj (R := MvPolynomial (Fin m) A) hK v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, sub_eq_add_neg, neg_eq_self' (R := MvPolynomial (Fin m) A)]
    rw [add_comm _ v]
    exact h.trans (add_comm _ _)

/-- The intertwiners of the reduced cone. -/
def reducedSkewGauge (i : Fin m) : ThroughState (G.point j) ⊕ ThroughState (G.point j) → A :=
  Sum.elim (fun y => otherSkewGauge G g he S j i y.1) fun y => otherSkewGauge G g he S j i y.1

/-- **The reduced cone is a retract of the cone.** -/
theorem isRetraction_skewCone :
    Family.IsRetraction (((skewFamily G g S).push e he).cone 1 (e j))
      (skewInclMatrix G g S j e) (skewProjMatrix G g S j e) (reducedSkewGauge G g he S j) where
  mul_eq_one c := (exists_homotopy_skewMatrices G g he S j c).1
  exists_homotopy c := (exists_homotopy_skewMatrices G g he S j c).2
  intertwine_incl c i := (intertwine_skewMatrices G g he S j c i).1
  intertwine_proj c i := (intertwine_skewMatrices G g he S j c i).2

/-- **The reduced cone at a block**, a family in the other blocks. -/
def reducedSkewCone : Family A m (ThroughState (G.point j) ⊕ ThroughState (G.point j)) :=
  (((skewFamily G g S).push e he).cone 1 (e j)).retract (isRetraction_skewCone G g he S j)

/-- **The matrices of the reduced cone.** -/
theorem reducedSkewCone_mat :
    (reducedSkewCone G g he S j).mat c = coordMatrix (smoothingCoords (G.point j))
      (smoothingCoords (G.point j))
      (skewSmoothing (skewBlock G g S j e c) (C (skewScalar G g j))) := by
  show skewInclMatrix G g S j e c * (((skewFamily G g S).push e he).cone 1 (e j)).mat c *
    skewProjMatrix G g S j e c = _
  have hK := skewBend_pow_eq_zero (G.point j) S (skewPushWeight G g e c) G.two_le
    (C (skewScalar G g j))
  have hB := blockAlgebra_isShort (G.point j) S (skewPushWeight G g e c) G.two_le
  rw [cone_mat_eq_coordMatrix G g S j c he, skewInclMatrix, skewProjMatrix, ← coordMatrix_comp,
    ← coordMatrix_comp]
  refine congrArg _ (LinearMap.ext fun v => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg _ (skewCone_skewIncl hK hB v)).trans (skewProj_skewIncl _ _ _ _)

end FarTopology.KH

end
