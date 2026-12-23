/-
The monodromy of snake matrices as the holonomy of a framed local system with given coordinates.
-/
import Canon.Lemmas.Checks.FockGoncharov.SubdivisionVertices
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Canon.Lemmas.FockGoncharov.FlagSymmetry
import Canon.Lemmas.QuantumTrace.SLn.Holonomy
import Canon.Lemmas.QuantumTrace.SLn.SnakeFrames
import Canon.Lemmas.QuantumTrace.SLn.SnakeLaws
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The monodromy as the holonomy of a framed local system

The Fock–Goncharov coordinates of a framed local system are the vertex functions of the flags at
the corners of each triangle, read counterclockwise, and the edge functions along each edge; read
clockwise they are inverted.  In roots of these inverses the product of the snake matrices along a
tight closed curve is, in `PGL_m`, the holonomy of the framed local system along every curve
homotopic to it.

## Main results

* `FockGoncharov.IsInverseRoot T σ X x`: roots of the inverses of the coordinates.
* `FockGoncharov.exists_isInverseRoot`: they exist over an algebraically closed field.
* `FockGoncharov.exists_monodromy_isConj_transport`: the monodromy is the holonomy.
-/

open Surface Filter Topology Matrix
open Skein.SnakePaths
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

section Classes

variable {K : Type*} [Field K] {m : ℕ}

/-- The matrix `A` is invertible and has the class `P`. -/
def HasProjClass (A : Matrix (Fin m) (Fin m) K) (P : PGL(m, K)) : Prop :=
  ∃ u : GL (Fin m) K, (u : Matrix (Fin m) (Fin m) K) = A ∧ ProjGenLinGroup.mk u = P

/-- The class of a product. -/
theorem HasProjClass.mul {A B : Matrix (Fin m) (Fin m) K} {P Q : PGL(m, K)} (hA : HasProjClass A P)
    (hB : HasProjClass B Q) : HasProjClass (A * B) (P * Q) := by
  obtain ⟨u, rfl, rfl⟩ := hA
  obtain ⟨v, rfl, rfl⟩ := hB
  exact ⟨u * v, rfl, map_mul _ _ _⟩

/-- The class of a multiple. -/
theorem HasProjClass.smul {A B : Matrix (Fin m) (Fin m) K} {P : PGL(m, K)} (hB : HasProjClass B P)
    {κ : K} (hκ : κ ≠ 0) (hm : 0 < m) (h : A = κ • B) : HasProjClass A P := by
  obtain ⟨u, rfl, rfl⟩ := hB
  have hA : A.det ≠ 0 := by
    rw [h, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hκ) ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  exact ⟨GeneralLinearGroup.mkOfDetNeZero A hA, rfl, frameMatrix_eq_smul (κ := κ) h hm⟩

/-- The class of the first factor of a product. -/
theorem HasProjClass.of_mul_right {A B C : Matrix (Fin m) (Fin m) K} {P Q : PGL(m, K)}
    (hB : HasProjClass B P) (hC : HasProjClass C Q) {κ : K} (hκ : κ ≠ 0) (hm : 0 < m)
    (h : A * B = κ • C) : HasProjClass A (Q * P⁻¹) := by
  obtain ⟨u, rfl, rfl⟩ := hB
  obtain ⟨v, hv, hv'⟩ := hC.smul hκ hm h
  refine ⟨v * u⁻¹, ?_, by rw [map_mul, map_inv, hv']⟩
  rw [Units.val_mul, hv, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one]

/-- The class of the second factor of a product. -/
theorem HasProjClass.of_mul_left {A B C : Matrix (Fin m) (Fin m) K} {P Q : PGL(m, K)}
    (hA : HasProjClass A P) (hC : HasProjClass C Q) {κ : K} (hκ : κ ≠ 0) (hm : 0 < m)
    (h : A * B = κ • C) : HasProjClass B (P⁻¹ * Q) := by
  obtain ⟨u, rfl, rfl⟩ := hA
  obtain ⟨v, hv, hv'⟩ := hC.smul hκ hm h
  refine ⟨u⁻¹ * v, ?_, by rw [map_mul, map_inv, hv']⟩
  rw [Units.val_mul, hv, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

/-- The diagonal matrix of alternating signs. -/
def alternatingFrame : GL (Fin m) K where
  val := Matrix.diagonal fun i : Fin m => (-1 : K) ^ (i : ℕ)
  inv := Matrix.diagonal fun i : Fin m => (-1 : K) ^ (i : ℕ)
  val_inv := by simp [← mul_pow]
  inv_val := by simp [← mul_pow]

/-- The class of the frame of a side. -/
theorem hasProjClass_frameMatrix (g : Fin 3 → GL (Fin m) K) (hm : 0 < m)
    (hg : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) K)) :
    HasProjClass (frameMatrix fun i => (g i : Matrix (Fin m) (Fin m) K))
      (projFrame fun i => (g i : Flag K m)) := by
  rw [projFrame_mk g hm hg, projFrameOf, dif_pos (det_frameMatrix_ne_zero hg)]
  exact ⟨_, rfl, rfl⟩

/-- The vertex function of the flags of a face read from one of its sides. -/
theorem vertexCoordinate_add_left (G : Fin 3 → Flag K m) (w : Fin 3 → ℕ) (a : Fin 3) :
    vertexCoordinate (fun i => G (a + i)) (fun i => w (a + i)) = vertexCoordinate G w := by
  fin_cases a
  · simp
  · rw [← vertexCoordinate_cyclic G w]
    simp [add_comm]
  · rw [← vertexCoordinate_cyclic G w, ← vertexCoordinate_cyclic fun p => G (p + 1)]
    congr 1 <;> funext i <;> fin_cases i <;> rfl

end Classes

section Surface

variable {K : Type v} [Field K] {m : ℕ} {S : Type*} [TopologicalSpace S] {F E : Type*}
  {T : Surface.IdealTriangulation S F E} {x : T.smallVertices m → Kˣ} {G : F → Fin 3 → Flag K m}

/-- The class of a left turn. -/
theorem hasProjClass_leftTurn (hm : 0 < m) (hgen : ∀ f, IsGenericTriple (G f))
    (hx : ∀ f (a : TripleIndex m),
      (T.coordinateAt x f a.1 : K) ^ m * vertexCoordinate (G f) a.1 = 1) (f : F) (a : Fin 3) :
    HasProjClass (T.turnMatrix x f a true) (.mk alternatingFrame * projFrame (sideTriple G (f, a)) *
      (.mk revFrame * projFrame (sideTriple G (f, a + 2)))⁻¹) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (G f i)
  have hside : ∀ b : Fin 3, sideTriple G (f, b) = fun i => (g (b + i) : Flag K m) := fun b =>
    funext fun i => (hg _).symm
  have hgb : ∀ b : Fin 3, IsGenericFrames fun i => (g (b + i) : Matrix (Fin m) (Fin m) K) :=
    fun b => by
      rw [isGenericFrames_iff, ← hside]
      exact (hgen f).rotate b
  have hrot : rotateFrames (rotateFrames fun i => (g (a + i) : Matrix (Fin m) (Fin m) K)) =
      fun i => (g (a + 2 + i) : Matrix (Fin m) (Fin m) K) := funext fun i => by
    show (g (a + (i + 1 + 1)) : Matrix (Fin m) (Fin m) K) = g (a + 2 + i)
    rw [(by decide : ∀ a i : Fin 3, a + (i + 1 + 1) = a + 2 + i) a i]
  obtain ⟨κ, hκ, h⟩ := turn_mul_frameMatrix (hgb a) hm
    (z := fun i j => T.coordinateAt x f fun k =>
      if k = a + 2 then m - 1 - i else if k = a then j else i + 1 - j) fun p b c hpbc => by
    let w : Fin 3 → ℕ := fun k => if k = a + 2 then c + 1 else if k = a then p + 1 else b + 1
    have hw : (fun k => if k = a + 2 then m - 1 - (p + b + 1) else
        if k = a then p + 1 else p + b + 1 + 1 - (p + 1)) = w := funext fun k => by
      simp only [w]
      split_ifs <;> omega
    have hw0 : w a = p + 1 ∧ w (a + 1) = b + 1 ∧ w (a + 2) = c + 1 := by
      fin_cases a <;> simp [w]
    have hsum : w 0 + w 1 + w 2 = m := by
      fin_cases a <;> simp [w] <;> omega
    have hpos : ∀ k, w k ≠ 0 := fun k => by
      simp only [w]
      split_ifs <;> omega
    have h1 := hx f ⟨w, Finset.mem_filter.2
      ⟨Finset.Nat.mem_antidiagonalTuple.2 ((Fin.sum_univ_three _).trans hsum), hpos⟩⟩
    have h2 := vertexCoordinate_eq_frameVertexRatio (fun i => g (a + i)) (fun i => w (a + i))
      (by rw [add_zero, hw0.1, hw0.2.1, hw0.2.2]; omega) fun i => hpos _
    rw [add_zero, hw0.1, hw0.2.1, hw0.2.2] at h2
    rw [← h2, ← hside a, hw]
    exact (congrArg _ (vertexCoordinate_add_left (G f) w a)).trans h1
  rw [hrot] at h
  refine HasProjClass.of_mul_right (C := Matrix.diagonal (fun i : Fin m => (-1 : K) ^ (i : ℕ)) *
    frameMatrix fun i => (g (a + i) : Matrix (Fin m) (Fin m) K)) ?_ ?_ hκ hm h
  · rw [hside]
    exact HasProjClass.mul ⟨_, rfl, rfl⟩ (hasProjClass_frameMatrix _ hm (hgb _))
  · rw [hside]
    exact HasProjClass.mul ⟨alternatingFrame, rfl, rfl⟩ (hasProjClass_frameMatrix _ hm (hgb _))

/-- Alternating signs before and after a reversal are a sign. -/
theorem mk_alternating_mul_rev_mul_alternating (hm : 0 < m) :
    (ProjGenLinGroup.mk alternatingFrame * .mk revFrame * .mk alternatingFrame : PGL(m, K)) =
      .mk revFrame := by
  rw [← map_mul, ← map_mul]
  refine frameMatrix_eq_smul (κ := (-1) ^ (m - 1)) ?_ hm
  ext i j
  simp only [Units.val_mul, alternatingFrame, revFrame, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [neg_one_pow_rev]
    linear_combination (-1 : K) ^ (m - 1) * (by rw [← mul_pow]; simp :
      (-1 : K) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1)
  · simp

/-- The alternating signs are their own inverse. -/
theorem mk_alternating_mul_self :
    (ProjGenLinGroup.mk alternatingFrame * .mk alternatingFrame : PGL(m, K)) = 1 := by
  rw [← map_mul, ← map_one ProjGenLinGroup.mk]
  exact congrArg _ (Units.ext alternatingFrame.val_inv)

/-- The reversal is its own inverse. -/
theorem mk_rev_mul_self : (ProjGenLinGroup.mk revFrame * .mk revFrame : PGL(m, K)) = 1 := by
  rw [← map_mul, ← map_one ProjGenLinGroup.mk]
  exact congrArg _ (Units.ext revFrame.val_inv)

/-- The class of a U-turn. -/
theorem hasProjClass_uTurn : HasProjClass (uTurn m : Matrix (Fin m) (Fin m) K)
    (.mk alternatingFrame * .mk revFrame) := by
  refine ⟨alternatingFrame * revFrame, ?_, map_mul _ _ _⟩
  ext i j
  simp [alternatingFrame, revFrame, uTurn, Matrix.diagonal_mul]

/-- The class of a turn. -/
theorem hasProjClass_turn (hm : 0 < m) (hgen : ∀ f, IsGenericTriple (G f))
    (hx : ∀ f (a : TripleIndex m),
      (T.coordinateAt x f a.1 : K) ^ m * vertexCoordinate (G f) a.1 = 1) (f : F) (a : Fin 3)
    (left : Bool) :
    HasProjClass (T.turnMatrix x f a left) (.mk alternatingFrame * projFrame (sideTriple G (f, a)) *
      (.mk revFrame * projFrame (sideTriple G (f, exitSide a left)))⁻¹) := by
  cases left
  · have h1 := hasProjClass_leftTurn hm hgen hx f a
    have h2 := hasProjClass_leftTurn hm hgen hx f (a + 2)
    rw [show a + 2 + 2 = exitSide a false by fin_cases a <;> rfl] at h2
    have h3 := turnMatrix_mul_uTurn_mul_turnMatrix x f a
    have h4 : T.turnMatrix x f a false = (-1 : K) ^ (m - 1) •
        (T.turnMatrix x f a true * uTurn m * T.turnMatrix x f (a + 2) true) := by
      rw [h3, smul_smul, ← mul_pow]
      simp
    have h5 := ((h1.mul hasProjClass_uTurn).mul h2).smul (pow_ne_zero _ (by norm_num)) hm h4
    convert h5 using 1
    have h6 : (.mk revFrame : PGL(m, K))⁻¹ *
        (.mk alternatingFrame * .mk revFrame * .mk alternatingFrame) = 1 := by
      rw [mk_alternating_mul_rev_mul_alternating hm, inv_mul_cancel]
    generalize (.mk revFrame : PGL(m, K)) = j at h6 ⊢
    generalize (.mk alternatingFrame : PGL(m, K)) = s at h6 ⊢
    generalize projFrame (sideTriple G (f, a)) = A
    generalize projFrame (sideTriple G (f, a + 2)) = B
    generalize projFrame (sideTriple G (f, exitSide a false)) = C
    calc s * A * (j * C)⁻¹ = s * A * B⁻¹ * (j⁻¹ * (s * j * s)) * B * (j * C)⁻¹ := by
          rw [h6]; group
      _ = _ := by group
  · exact hasProjClass_leftTurn hm hgen hx f a

/-- The units `x` at the small vertices are `m`-th **roots of the inverses of the coordinates** `X`:
of that at `(f, a)` at the small vertex of `f` with the coordinates `a`, and of that at `(e, a)` at
the small vertex on `e` with the coordinate `a` at the start of `e`. -/
def IsInverseRoot (T : Surface.IdealTriangulation S F E) (σ : E → F × Fin 3)
    (X : ChartIndex F E m → K) (x : T.smallVertices m → Kˣ) : Prop :=
  (∀ f a (b : SmallVertex m), (∀ i, (b.1 i : ℕ) = a.1 i) →
    (x (T.smallVertex f b) : K) ^ m * X (.inl (f, a)) = 1) ∧
  ∀ e (a : Finset.Ioo 0 m) (b : SmallVertex m), (b.1 (σ e).2 : ℕ) = a →
    (b.1 ((σ e).2 + 2) : ℕ) = 0 → (x (T.smallVertex (σ e).1 b) : K) ^ m * X (.inr (e, a)) = 1

/-- The roots in the coordinates of a face. -/
theorem IsInverseRoot.face {σ : E → F × Fin 3} {X : ChartIndex F E m → K}
    (hx : IsInverseRoot T σ X x) (f : F) (a : TripleIndex m) :
    (T.coordinateAt x f a.1 : K) ^ m * X (.inl (f, a)) = 1 := by
  obtain ⟨b, hb⟩ := Checks.SubdivisionVertices.exists_smallVertex a
  rw [coordinateAt_eq, coord_apply _ b fun k => (hb k).symm]
  exact hx.1 f a b hb

/-- The roots in the coordinates of a side. -/
theorem IsInverseRoot.edge {σ : E → F × Fin 3} {X : ChartIndex F E m → K}
    (hx : IsInverseRoot T σ X x) (e : E) (a : Finset.Ioo 0 m) :
    (T.coordinateAt x (σ e).1 (fun k => if k = (σ e).2 then (a : ℕ)
      else if k = (σ e).2 + 1 then m - a else 0) : K) ^ m * X (.inr (e, a)) = 1 := by
  have ha := Finset.mem_Ioo.1 a.2
  rw [coordinateAt_eq, coord_apply _ (sideVertex (σ e).2 a ha.1 ha.2)
    fun k => (sideVertex_apply _ _ _ _ k).symm]
  refine hx.2 e a _ (by simp [sideVertex_apply]) ?_
  rw [sideVertex_apply, if_neg, if_neg] <;> generalize (σ e).2 = k <;> revert k <;> decide

/-- **Roots of the inverse coordinates exist** over an algebraically closed field. -/
theorem exists_isInverseRoot [IsAlgClosed K] (hm : 0 < m) {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {X : ChartIndex F E m → K} (hX : ∀ i, X i ≠ 0) :
    ∃ x : T.smallVertices m → Kˣ, IsInverseRoot T σ X x := by
  have := T.finite_faces
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => T.side p.1 p.2) fun e =>
    ⟨σ e, hσ e⟩
  obtain ⟨φ, h1, h2⟩ := Checks.SubdivisionVertices.exists_equiv T hσ m
  have hroot : ∀ i, ∃ z : Kˣ, (z : K) ^ m * X i = 1 := fun i => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (X i)⁻¹ hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hz
      exact inv_ne_zero (hX i) hz.symm
    exact ⟨Units.mk0 z hz0, by rw [Units.val_mk0, hz, inv_mul_cancel₀ (hX i)]⟩
  choose z hz using hroot
  refine ⟨fun v => z (φ.symm v), fun f a b hb => ?_, fun e a b hb hb' => ?_⟩
  · simpa [← h1 f a b hb] using hz (.inl (f, a))
  · simpa [← h2 e a b hb hb'] using hz (.inr (e, a))

end Surface

section Holonomy

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {P : Finset M} {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {σ : E → F × Fin 3} {L : FramedLocalSystem K m P} {X : ChartIndex F E m → K}
  {x : T.smallVertices m → Kˣ} {G : F → Fin 3 → Flag K m}

/-- The class of the crossing from a side to the one glued to it. -/
def snakeCrossing (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L : FramedLocalSystem K m P) (G : F → Fin 3 → Flag K m) (r q : F × Fin 3) : PGL(m, K) :=
  .mk revFrame * (projFrame (sideTriple G r) * (centreCrossing T L r q)⁻¹ *
    (projFrame (sideTriple G q))⁻¹) * .mk alternatingFrame

/-- The class of the crossing of an edge from its chosen side. -/
theorem hasProjClass_crossing_of_eq (hm : 0 < m) (hL : HasCoordinates T σ L X)
    (hx : IsInverseRoot T σ X x)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {e : E} {q : F × Fin 3}
    (hq : T.IsMate (σ e) q) :
    HasProjClass (T.crossingMatrix x q.1 q.2) (snakeCrossing T L G (σ e) q) := by
  have := T.finite_faces
  have := Fintype.ofFinite F
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (hL.2 e).1
  obtain ⟨h1, h2⟩ := hasCoordinates_spec hσ hL hG
  have hgen : ∀ r : F × Fin 3, IsGenericTriple (sideTriple G r) := fun r => (h1 r.1).1.rotate r.2
  set A := centreCrossing T L (σ e) q with hA
  set y : ℕ → K := fun a => edgeCoordinate ![sideTriple G (σ e) 0, A⁻¹ • sideTriple G q 2,
    sideTriple G (σ e) 1, sideTriple G (σ e) 2] a with hy
  have hAy : A = crossingElement (sideTriple G (σ e)) (sideTriple G q) y :=
    eq_crossingElement (hgen _) (hgen _) hm (by
      have := centreCrossing_smul hG (f := (σ e).1) (k := (σ e).2) (g := q.1) (l := q.2) hq
      simpa [sideTriple] using this) (by
      have := centreCrossing_smul_add_one hG (f := (σ e).1) (k := (σ e).2) (g := q.1) (l := q.2) hq
      simpa [sideTriple] using this)
  set z : ℕ → Kˣ := fun j => T.coordinateAt x q.1 fun k =>
    if k = q.2 then j else if k = q.2 + 1 then m - j else 0 with hz
  have hzy : ∀ j, 0 < j → j < m → (z j : K) ^ m * y (m - j) = 1 := by
    intro j h0 hj
    have h3 := hx.edge e ⟨m - j, Finset.mem_Ioo.2 ⟨by omega, by omega⟩⟩
    rw [h2 e q hq] at h3
    have h4 := coordinateAt_glued x (f := (σ e).1) (e := (σ e).2) (g := q.1) (a := q.2) hq.2 hq.1
      h0 hj
    simp only [Nat.sub_sub_self hj.le] at h3
    rw [h4] at h3
    exact h3
  have hy0 : ∀ a, 0 < a → a < m → y a ≠ 0 := fun a h0 ha hya => by
    have := hzy (m - a) (by omega) (by omega)
    rw [Nat.sub_sub_self ha.le, hya, mul_zero] at this
    exact zero_ne_one this
  obtain ⟨κ, hκ, h⟩ := crossMatrix_mul_diagonal hm hzy
  have hC : T.crossingMatrix x q.1 q.2 = Matrix.diagonal fun r : Fin m => (stripWeight z m r : K) :=
    enterMatrix_eq (fun b => x (T.smallVertex q.1 b)) q.2
  have hcross : HasProjClass (crossMatrix y) (crossClass y : PGL(m, K)) := by
    rw [crossClass, dif_pos (det_crossMatrix_ne_zero hy0)]
    exact ⟨_, rfl, rfl⟩
  have h5 := hcross.of_mul_left (Q := .mk alternatingFrame) ⟨alternatingFrame, rfl, rfl⟩ hκ hm h
  have h6 := HasProjClass.of_mul_left (P := .mk revFrame) ⟨revFrame, rfl, rfl⟩ h5 one_ne_zero hm
    (one_smul _ _).symm
  rw [hC]
  convert h6 using 1
  have h7 : (.mk revFrame : PGL(m, K)) = (.mk revFrame)⁻¹ :=
    eq_inv_of_mul_eq_one_left mk_rev_mul_self
  rw [snakeCrossing, ← hA, hAy, crossingElement, ← h7]
  group

/-- The class of a crossing. -/
theorem hasProjClass_crossing (hm : 0 < m) (hL : HasCoordinates T σ L X)
    (hx : IsInverseRoot T σ X x)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {r q : F × Fin 3}
    (hq : T.IsMate r q) : HasProjClass (T.crossingMatrix x q.1 q.2) (snakeCrossing T L G r q) := by
  have := T.finite_faces
  have := Fintype.ofFinite F
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (hL.2 e).1
  rcases IdealTriangulation.eq_or_eq_of_isMate hσ hq with h | h
  · have hq' : T.IsMate (σ (T.side r.1 r.2)) q := h ▸ hq
    have h1 := hasProjClass_crossing_of_eq hm hL hx hG hq'
    rwa [← h] at h1
  · have hq' : T.IsMate (σ (T.side q.1 q.2)) r := h ▸ hq.symm
    have h1 := hasProjClass_crossing_of_eq hm hL hx hG hq'
    rw [← h] at h1
    have h2 := crossingMatrix_mul_uTurn_mul_crossingMatrix x (f := q.1) (g := r.1) (e := q.2)
      (a := r.2) hq.2.symm hq.1.symm
    have h3 := (h1.mul hasProjClass_uTurn).of_mul_left hasProjClass_uTurn one_ne_zero hm
      (h2.trans (one_smul _ _).symm)
    convert h3 using 1
    rw [snakeCrossing, snakeCrossing, centreCrossing_inv q r]
    have h4 := mk_alternating_mul_rev_mul_alternating (K := K) hm
    have h5 := mk_alternating_mul_self (K := K) (m := m)
    have h6 := mk_rev_mul_self (K := K) (m := m)
    generalize (.mk revFrame : PGL(m, K)) = j at h4 h6 ⊢
    generalize (.mk alternatingFrame : PGL(m, K)) = s at h4 h5 ⊢
    generalize centreCrossing T L q r = A
    generalize projFrame (sideTriple G q) = B
    generalize projFrame (sideTriple G r) = C
    have hj : j⁻¹ = j := (eq_inv_of_mul_eq_one_left h6).symm
    have hjs : j * s * j = s := by
      calc j * s * j = s * (s * j * s) * j := by rw [← mul_assoc, ← mul_assoc, h5, one_mul]
        _ = s := by rw [h4, mul_assoc, h6, mul_one]
    have h7 : (j * (B * A⁻¹ * C⁻¹) * s * (s * j))⁻¹ * (s * j) =
        j⁻¹ * (C * A * B⁻¹) * (j⁻¹ * s * j) := by
      rw [mul_assoc _ s, ← mul_assoc s s, h5, one_mul]
      group
    rw [h7, hj, hjs, inv_inv]

omit [T2Space M] in
/-- Every side of a triangulation with coordinates is glued. -/
theorem HasCoordinates.exists_isMate (hL : HasCoordinates T σ L X) (q : F × Fin 3) :
    ∃ r, T.IsMate q r := by
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (hL.2 e).1
  obtain ⟨-, g, l, hside, hne, -⟩ := hL.2 (T.side q.1 q.2)
  rcases T.side_le_two (σ (T.side q.1 q.2)) q (g, l) (hσ _) hside.symm with h | h | h
  · exact ⟨(g, l), fun e => hne (e ▸ h.symm), hside.symm⟩
  · exact ⟨σ (T.side q.1 q.2), fun e => hne (h.symm.trans e), (hσ _).symm⟩
  · exact absurd h.symm hne

/-- **The monodromy is the holonomy of the framed local system with the given coordinates.**  Let
the framed local system `L` have the Fock–Goncharov coordinates `X`, and let `x` be roots of their
inverses.  Then the monodromy in `x` along the itinerary of a tight closed curve is an invertible
matrix whose class in `PGL_m` is conjugate to the inverse of the transport of `L` round every curve
homotopic to it, as transports compose from right to left. -/
theorem exists_monodromy_isConj_transport (hm : 0 < m) (hL : HasCoordinates T σ L X)
    (hx : IsInverseRoot T σ X x) {α β : C(AddCircle (1 : ℝ), ↥((P : Set M)ᶜ))}
    (hαβ : α.Homotopic β) {l : List (F × Fin 3 × Bool)} (hβ : T.IsTightLoop β l)
    (p : Path (α 0) (α 0)) (hp : ∀ t : unitInterval, p t = α ((t : ℝ) : AddCircle (1 : ℝ))) :
    ∃ u : GL (Fin m) K, (u : Matrix (Fin m) (Fin m) K) =
        T.monodromy m x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) ∧
      IsConj (transport L.localSystem p)⁻¹ (ProjGenLinGroup.mk u) := by
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (hL.2 e).1
  obtain ⟨G, hG⟩ := exists_centreFlags hL
  obtain ⟨h1, -⟩ := hasCoordinates_spec hσ hL hG
  choose mate hmate' using hL.exists_isMate
  have hmate : ∀ q, T.IsMate (mate q) q := fun q => (hmate' q).symm
  let η : F → idealTriangle → PGL(m, K) := fun f y =>
    classTransport L.localSystem (T.faceClass f y triangleCentre)
  have hη : ∀ f y z, classTransport L.localSystem (T.faceClass f y z) = (η f z)⁻¹ * η f y :=
    fun f y z => by
      rw [eq_inv_mul_iff_mul_eq, ← classTransport_trans, T.faceClass_trans]
  let W : F × Fin 3 × Bool → PGL(m, K) := fun s =>
    snakeCrossing T L G (mate (s.1, s.2.1)) (s.1, s.2.1) *
      (.mk alternatingFrame * projFrame (sideTriple G (s.1, s.2.1)) *
        (.mk revFrame * projFrame (sideTriple G (s.1, exitSide s.2.1 s.2.2)))⁻¹)
  have hclass : HasProjClass (T.monodromy m x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)))
      (l.map W).prod := by
    rw [monodromy_turns]
    clear hβ
    induction l with
    | nil => exact ⟨1, rfl, map_one _⟩
    | cons s l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
      have h2 := hasProjClass_crossing hm hL hx hG (hmate (s.1, s.2.1))
      have h3 := hasProjClass_turn (T := T) (x := x) hm (fun f => (h1 f).1)
        (fun f a => (h1 f).2 a ▸ hx.face f a) s.1 s.2.1 s.2.2
      exact (h2.mul h3).mul ih
  let N : F × Fin 3 → PGL(m, K) := fun q =>
    .mk revFrame * projFrame (sideTriple G (mate q)) * η (mate q).1 (triangleMid (mate q).2)
  have hW : ∀ f a left q, T.IsMate (f, exitSide a left) q → W (f, a, left) =
      N (f, a) * ((η f (triangleMid a))⁻¹ * η f (triangleMid (exitSide a left))) * (N q)⁻¹ := by
    intro f a left q hq
    have hr : mate q = (f, exitSide a left) := (hmate' q).unique hq.symm
    have hA : centreCrossing T L (mate (f, a)) (f, a) = η f (triangleMid a) *
        (η (mate (f, a)).1 (triangleMid (mate (f, a)).2))⁻¹ := by
      rw [centreCrossing, classTransport_faceClass_symm (mate (f, a)).1]
    have hs := mk_alternating_mul_self (K := K) (m := m)
    simp only [W, N, hr, snakeCrossing, hA]
    generalize (.mk revFrame : PGL(m, K)) = j
    generalize (.mk alternatingFrame : PGL(m, K)) = s at hs ⊢
    generalize projFrame (sideTriple G (f, a)) = A
    generalize projFrame (sideTriple G (mate (f, a))) = B
    generalize projFrame (sideTriple G (f, exitSide a left)) = C
    rw [mul_assoc s A, mul_assoc _ s, ← mul_assoc s s, hs]
    group
  obtain ⟨u, hu, hu'⟩ := hclass
  exact ⟨u, hu, hu' ▸ hβ.isConj_prod hη hW hαβ p hp⟩

/-- **The holonomy of a framed local system with coordinates** over an algebraically closed field is
the monodromy in roots of the inverse coordinates. -/
theorem HasCoordinates.exists_monodromy [IsAlgClosed K] (hm : 0 < m)
    (hL : HasCoordinates T σ L X) : ∃ x : T.smallVertices m → Kˣ, IsInverseRoot T σ X x ∧
      ∀ {α β : C(AddCircle (1 : ℝ), ↥((P : Set M)ᶜ))}, α.Homotopic β →
        ∀ {l : List (F × Fin 3 × Bool)}, T.IsTightLoop β l → ∀ p : Path (α 0) (α 0),
          (∀ t : unitInterval, p t = α ((t : ℝ) : AddCircle (1 : ℝ))) →
          ∃ u : GL (Fin m) K, (u : Matrix (Fin m) (Fin m) K) =
              T.monodromy m x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) ∧
            IsConj (transport L.localSystem p)⁻¹ (ProjGenLinGroup.mk u) := by
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (hL.2 e).1
  obtain ⟨x, hx⟩ := exists_isInverseRoot hm hσ
    (hasCoordinates_ne_zero hm hσ hL.exists_isMate hL)
  exact ⟨x, hx, fun hαβ _ hβ p hp => exists_monodromy_isConj_transport hm hL hx hαβ hβ p hp⟩

end Holonomy

end FockGoncharov
