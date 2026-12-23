import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Filtration
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Planar

/-!
# Operators on Lee homology

For a planar diagram two families of operators commute with Lee's differential: the projections
to a residue of the quantum degree modulo `4`, and the multiplication by `x` on the circle through
a marked point, which lowers the filtration by at most two and is diagonal on coloured states.
-/

open Finset Matrix

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {D : LinkDiagram}

variable (D) in
/-- The projection to the generators with quantum degree congruent to `c` modulo `4`. -/
def residuePart (c : ℤ) :
    (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D.toUnorientedDiagram → ℚ) where
  toFun v g := if (4 : ℤ) ∣ g.quantumDegree - c then v g else 0
  map_add' v w := by funext g; by_cases h : (4 : ℤ) ∣ g.quantumDegree - c <;> simp [h]
  map_smul' a v := by funext g; by_cases h : (4 : ℤ) ∣ g.quantumDegree - c <;> simp [h]

lemma residuePart_apply (c : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → ℚ)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    residuePart D c v g = if (4 : ℤ) ∣ g.quantumDegree - c then v g else 0 := rfl

lemma leeDifferential_residuePart (hD : D.IsPlanar) (c : ℤ)
    (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) :
    leeDifferential D (residuePart D c v) = residuePart D c (leeDifferential D v) := by
  funext g'
  simp only [leeDifferential_apply, vecMul, dotProduct, residuePart_apply]
  rw [show (if (4 : ℤ) ∣ g'.quantumDegree - c then ∑ g, v g * D.leeGeneratorMatrix g g' else 0) =
      ∑ g, if (4 : ℤ) ∣ g'.quantumDegree - c then v g * D.leeGeneratorMatrix g g' else 0 by
    split_ifs <;> simp]
  refine sum_congr rfl fun g _ => ?_
  by_cases hne : D.leeGeneratorMatrix g g' = 0
  · simp [hne]
  · obtain ⟨-, h⟩ := lee_degree_of_differentialCoeff_ne_zero hD hne
    have : ((4 : ℤ) ∣ g'.quantumDegree - c) ↔ (4 : ℤ) ∣ g.quantumDegree - c := by
      simp only [quantumDegree]
      omega
    simp only [this]
    split_ifs <;> simp

lemma residuePart_mem_leeFiltration {c j k : ℤ} (hk : (4 : ℤ) ∣ k - c) (hkj : k < j + 4)
    {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ leeFiltration D j) :
    residuePart D c v ∈ leeFiltration D k := by
  intro g hg
  rw [residuePart_apply]
  split_ifs with h
  · exact hv g fun hj => hg (by omega)
  · rfl

/-- The projection to a residue of the quantum degree, on homology. -/
noncomputable def residueClassMap (hD : D.IsPlanar) (c : ℤ) :
    leeHomology D →ₗ[ℚ] leeHomology D :=
  leeHomologyMap (residuePart D c) (leeDifferential_residuePart hD c)

lemma residueClassMap_mem (hD : D.IsPlanar) {c j k : ℤ} (hk : (4 : ℤ) ∣ k - c) (hkj : k < j + 4)
    {a : leeHomology D} (ha : a ∈ leeHomologyFiltration D j) :
    residueClassMap hD c a ∈ leeHomologyFiltration D k := by
  obtain ⟨z, hz, rfl⟩ := mem_leeHomologyFiltration.1 ha
  obtain ⟨z', hz', hF⟩ := leeHomologyMap_leeClass _ (leeDifferential_residuePart hD c) z
  exact mem_leeHomologyFiltration.2
    ⟨z', hz' ▸ residuePart_mem_leeFiltration hk hkj hz, hF.symm⟩

/-- A class of degree `j` fixed by the projection to the residue of `c` has `j` congruent to
`c`. -/
lemma dvd_degree_of_residueClassMap_eq (hD : D.IsPlanar) {c j : ℤ} {a : leeHomology D}
    (hj : HasFiltrationDegree D a j) (ha : residueClassMap hD c a = a) : (4 : ℤ) ∣ j - c := by
  by_contra h
  obtain ⟨k, hk, hjk, hkj⟩ : ∃ k, (4 : ℤ) ∣ k - c ∧ j < k ∧ k < j + 4 :=
    ⟨j + (c - j) % 4, by omega, by omega, by omega⟩
  have := residueClassMap_mem hD hk hkj hj.1
  rw [ha, hj.mem_iff] at this
  omega

/-- Multiplication by `x` on the circle through a marked point, from rows to columns. -/
def markedMulMatrix (D : UnorientedDiagram)
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    Matrix (KhovanovGenerator D) (KhovanovGenerator D) ℚ := fun g g' =>
  if h : g.state = g'.state then
    if ∀ C, C ≠ D.circleOf g.state e → g.label C = g'.label (h ▸ C) then
      frobeniusMul 0 1 .x (g.label (D.circleOf g.state e)) (g'.label (D.circleOf g'.state e))
    else 0
  else 0

/-- The eigenvalue of the marked multiplication on a coloured state. -/
def markedSign {D : UnorientedDiagram} (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (i : D.ColouredState) : ℚ :=
  colourSign (Sum.elim i.key.1 i.key.2 e)

lemma markedSign_eq {D : UnorientedDiagram}
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (i : D.ColouredState) : markedSign e i = colourSign (i.2 (D.circleOf i.1 e)) := by
  rcases e with x | f <;> rfl

lemma markedMulMatrix_mk {D : UnorientedDiagram}
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) (B : Finset (Fin D.numCrossings))
    (l l' : D.Circle B → KhovanovLabel) :
    markedMulMatrix D e ⟨B, l⟩ ⟨B, l'⟩ =
      if ∀ C, C ≠ D.circleOf B e → l C = l' C then
        frobeniusMul 0 1 .x (l (D.circleOf B e)) (l' (D.circleOf B e)) else 0 := by
  simp [markedMulMatrix]

lemma leeBasisMatrix_mul_markedMulMatrix {D : UnorientedDiagram}
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    D.leeBasisMatrix * markedMulMatrix D e = diagonal (markedSign e) * D.leeBasisMatrix := by
  classical
  refine Matrix.ext fun i g' => ?_
  obtain ⟨B', l'⟩ := g'
  obtain ⟨B, c⟩ := i
  rw [mul_apply, sum_leeBasisMatrix, diagonal_mul, markedSign_eq]
  by_cases hB : B = B'
  · subst hB
    rw [leeBasisMatrix_mk]
    simp only [markedMulMatrix_mk]
    set E := D.circleOf B e
    have himage : (univ : Finset (D.Circle B → KhovanovLabel)).filter
        (fun l => ∀ C, C ≠ E → l C = l' C) = univ.image (Function.update l' E) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_image]
      refine ⟨fun h => ⟨l E, ?_⟩, ?_⟩
      · funext C
        rcases eq_or_ne C E with rfl | hC
        · simp
        · rw [Function.update_of_ne hC, h C hC]
      · rintro ⟨p, rfl⟩ C hC
        exact Function.update_of_ne hC _ _
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, himage, sum_image fun p _ q _ h => by simpa using congrFun h E]
    have hprod : ∀ p, leeWeightProd c (Function.update l' E p) =
        leeWeight (c E) p * ∏ C ∈ univ.erase E, leeWeight (c C) (l' C) := by
      intro p
      rw [leeWeightProd, ← mul_prod_erase univ _ (mem_univ E), Function.update_self]
      congr 1
      exact prod_congr rfl fun C hC => by rw [Function.update_of_ne (ne_of_mem_erase hC)]
    simp only [hprod, Function.update_self]
    rw [leeWeightProd, ← mul_prod_erase univ _ (mem_univ E), ← mul_assoc (colourSign (c E)),
      ← sum_leeWeight_mul_x (c E) (l' E), sum_mul]
    exact sum_congr rfl fun p _ => by ring
  · rw [leeBasisMatrix_of_ne (i := ⟨B, c⟩) (g := ⟨B', l'⟩) hB, mul_zero]
    exact sum_eq_zero fun l _ => by simp [markedMulMatrix, hB]

lemma leeGeneratorMatrix_mul_markedMulMatrix {D : UnorientedDiagram} (hD : D.HasSaddles)
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    D.leeGeneratorMatrix * markedMulMatrix D e = markedMulMatrix D e * D.leeGeneratorMatrix := by
  have hX : markedMulMatrix D e =
      D.leeBasisInvMatrix * diagonal (markedSign e) * D.leeBasisMatrix := by
    rw [Matrix.mul_assoc, ← leeBasisMatrix_mul_markedMulMatrix, ← Matrix.mul_assoc,
      leeBasisInvMatrix_mul, Matrix.one_mul]
  have hcomm : D.leeColourMatrix * diagonal (markedSign e) =
      diagonal (markedSign e) * D.leeColourMatrix := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul, mul_comm]
    by_cases h : D.leeColourMatrix i j = 0
    · simp [h]
    · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨-, -, hk⟩ : a ∉ i.1 ∧ j.1 = insert a i.1 ∧ j.key = i.key := by
        by_contra hc
        exact ha (if_neg hc)
      simp only [markedSign, hk]
  have hG := leeGeneratorMatrix_eq hD
  have hcancel : ∀ A B : Matrix D.ColouredState D.ColouredState ℚ,
      D.leeBasisInvMatrix * A * D.leeBasisMatrix * (D.leeBasisInvMatrix * B * D.leeBasisMatrix) =
        D.leeBasisInvMatrix * (A * B) * D.leeBasisMatrix := fun A B => by
    rw [show D.leeBasisInvMatrix * A * D.leeBasisMatrix *
        (D.leeBasisInvMatrix * B * D.leeBasisMatrix) = D.leeBasisInvMatrix * A *
          (D.leeBasisMatrix * D.leeBasisInvMatrix) * B * D.leeBasisMatrix by
      simp only [Matrix.mul_assoc], leeBasisMatrix_mul_inv, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hX, hG, hcancel, hcancel, hcomm]

variable (D) in
/-- Multiplication by `x` at a marked point, on Lee's complex. -/
def markedMul (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  vecMulLinear (markedMulMatrix D.toUnorientedDiagram e)

lemma leeDifferential_markedMul (hD : D.IsPlanar)
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) :
    leeDifferential D (markedMul D e v) = markedMul D e (leeDifferential D v) := by
  simp only [leeDifferential_apply, markedMul, vecMulLinear_apply, vecMul_vecMul,
    leeGeneratorMatrix_mul_markedMulMatrix hD.hasSaddles e]

lemma markedMul_mem_leeFiltration (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    {j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ leeFiltration D j) :
    markedMul D e v ∈ leeFiltration D (j + -2) := by
  classical
  intro g' hg'
  refine sum_eq_zero fun g _ => ?_
  by_cases hj : j ≤ g.quantumDegree
  swap
  · exact mul_eq_zero_of_left (hv g hj) _
  refine mul_eq_zero_of_right _ ?_
  obtain ⟨B', l'⟩ := g'
  obtain ⟨B, l⟩ := g
  by_cases hB : B = B'
  swap
  · simp [markedMulMatrix, hB]
  subst hB
  show markedMulMatrix D.toUnorientedDiagram e ⟨B, l⟩ ⟨B, l'⟩ = 0
  rw [markedMulMatrix_mk]
  split_ifs with h
  swap
  · rfl
  by_contra hne
  set E := D.circleOf B e
  have hE : (l E).degree - 2 ≤ (l' E).degree := by
    revert hne
    cases l E <;> cases l' E <;> simp [frobeniusMul, KhovanovLabel.degree]
  have hrest : ∑ C ∈ univ.erase E, (l' C).degree = ∑ C ∈ univ.erase E, (l C).degree :=
    sum_congr rfl fun C hC => by rw [h C (ne_of_mem_erase hC)]
  refine hg' ?_
  simp only [quantumDegree, bracketDegree] at hj ⊢
  rw [← add_sum_erase univ (fun C => (l C).degree) (mem_univ E)] at hj
  rw [← add_sum_erase univ (fun C => (l' C).degree) (mem_univ E)]
  omega

/-- Multiplication by `x` at a marked point, on homology. -/
noncomputable def markedClassMap (hD : D.IsPlanar)
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    leeHomology D →ₗ[ℚ] leeHomology D :=
  leeHomologyMap (markedMul D e) (leeDifferential_markedMul hD e)

lemma markedClassMap_mem (hD : D.IsPlanar)
    (e : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) {j : ℤ} {a : leeHomology D}
    (ha : a ∈ leeHomologyFiltration D j) :
    markedClassMap hD e a ∈ leeHomologyFiltration D (j + -2) :=
  mapQ_mem_leeHomologyFiltration (leeHomologyMap_leeClass _ (leeDifferential_markedMul hD e))
    (fun _ _ h => markedMul_mem_leeFiltration e h) ha

end Canon.LinkHomology
