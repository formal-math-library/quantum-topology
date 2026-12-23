/-
The local system of the snake matrices lifts the framed local system with the given coordinates.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeSystem
import Canon.Lemmas.QuantumTrace.SLn.FramedHolonomy
import Canon.Lemmas.QuantumTrace.SLn.Representation.Lift

/-!
# The local system of the snake matrices as a lift

Let a framed `PGL_m` local system have the Fock–Goncharov coordinates `X`, and let `x` be roots of
their inverses, the coordinates with the triangles read clockwise.  The frames of the flags at the
sides of a triangle differ from those of the snake matrices in `x` by one element for the whole
triangle.  So over an algebraically closed field the `SL_m` local system of these snake matrices can
be trivialised in such a way that its class is the given local system, for all paths at once.

## Main result

* `FockGoncharov.HasCoordinates.exists_lift`: the lift.
-/

open CategoryTheory Surface
open Skein.SnakePaths
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

section Classes

variable {K : Type v} [Field K] {m : ℕ}

/-- The class of a matrix of determinant one. -/
theorem HasProjClass.toPGL_eq {g : SL(m, K)} {Q : PGL(m, K)}
    (h : HasProjClass (g : Matrix (Fin m) (Fin m) K) Q) :
    Matrix.SpecialLinearGroup.toPGL g = Q := by
  obtain ⟨u, hu, rfl⟩ := h
  exact congrArg Matrix.ProjGenLinGroup.mk (Units.ext hu.symm)

/-- Over an algebraically closed field every class is that of a matrix of determinant one. -/
theorem toPGL_surjective [IsAlgClosed K] (hm : 0 < m) :
    Function.Surjective (Matrix.SpecialLinearGroup.toPGL : SL(m, K) → PGL(m, K)) := fun g => by
  obtain ⟨h, rfl⟩ := Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
    (n := Fin m) (R := K) (fun r => by
      obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (r : K) hm
      have h0 : k ≠ 0 := by
        rintro rfl
        exact r.ne_zero (by rw [← hk, zero_pow hm.ne'])
      exact ⟨Units.mk0 k h0, Units.ext (by simpa using hk)⟩) g
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective h
  exact ⟨a, rfl⟩

/-- Matrices equal up to sign have the same class. -/
theorem toPGL_eq_of_mk_eq {a b : SL(m, K)} (h : (a : SL(m, K) ⧸ signGroup m K) = b) :
    Matrix.SpecialLinearGroup.toPGL a = Matrix.SpecialLinearGroup.toPGL b := by
  obtain ⟨ε, -, hε⟩ := QuotientGroup.eq.1 h
  have h1 : a⁻¹ * b ∈ (Matrix.SpecialLinearGroup.toPGL : SL(m, K) →* PGL(m, K)).ker := by
    rw [Matrix.SpecialLinearGroup.toPGL_ker, Subgroup.mem_center_iff]
    refine fun g => Subtype.ext ?_
    change g.1 * (a⁻¹ * b).1 = (a⁻¹ * b).1 * g.1
    rw [hε, Matrix.mul_smul, mul_one, Matrix.smul_mul, one_mul]
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

/-- The class of the U-turn. -/
theorem toPGL_uTurnSL (hm : 0 < m) : Matrix.SpecialLinearGroup.toPGL (uTurnSL : SL(m, K)) =
    .mk alternatingFrame * .mk revFrame :=
  (hasProjClass_uTurn.smul (pow_ne_zero (m - 1) (by norm_num : (-1 : K) ≠ 0)) hm
    uTurnMatrix_eq).toPGL_eq

end Classes

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {P : Finset M} {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {σ : E → F × Fin 3} {L : FramedLocalSystem K m P} {X : ChartIndex F E m → K}
  {x : T.smallVertices m → Kˣ}

/-- **The local system of the snake matrices lifts the framed local system with the given
coordinates.**  Let the framed local system `L` over an algebraically closed field have the
coordinates `X`, and let `x` be roots of their inverses.  Then one `SL_m` local system is given by
the snake matrices in `x` and has along every path a transport whose class in `PGL_m` is that of
`L`. -/
theorem HasCoordinates.exists_lift [IsAlgClosed K] (hm : 0 < m) (hL : HasCoordinates T σ L X)
    (hx : IsInverseRoot T σ X x) :
    ∃ (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj SL(m, K)) (N : F × Fin 3 → SL(m, K)),
      (∀ {a b : ↥((P : Set M)ᶜ)} (φ : Path.Homotopic.Quotient a b),
        Matrix.SpecialLinearGroup.toPGL (classTransport ρ φ) = classTransport L.localSystem φ) ∧
      IsSnakeSystem x ρ N := by
  classical
  have := T.finite_faces
  have := Fintype.ofFinite F
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (hL.2 e).1
  obtain ⟨G, hG⟩ := exists_centreFlags hL
  obtain ⟨h1, -⟩ := hasCoordinates_spec hσ hL hG
  obtain ⟨B, hB⟩ := exists_turnSL_eq x
  obtain ⟨J, hJ⟩ := exists_edgeCrossing_eq hσ x B
  let p : SL(m, K) →* PGL(m, K) := Matrix.SpecialLinearGroup.toPGL
  let A : F × Fin 3 → PGL(m, K) := fun q => projFrame (sideTriple G q)
  obtain ⟨s, hs⟩ : ∃ s : PGL(m, K), s = .mk alternatingFrame := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : PGL(m, K), j = .mk revFrame := ⟨_, rfl⟩
  have hss : s * s = 1 := hs ▸ mk_alternating_mul_self
  have hjj : j * j = 1 := hj ▸ mk_rev_mul_self
  have hsjs : s * j * s = j := by rw [hs, hj]; exact mk_alternating_mul_rev_mul_alternating hm
  have hU : p uTurnSL = s * j := hs ▸ hj ▸ toPGL_uTurnSL hm
  have hturn : ∀ f a left, p (turnSL x f a left) =
      s * A (f, a) * (j * A (f, exitSide a left))⁻¹ := fun f a left => by
    rw [hs, hj]
    exact (hasProjClass_turn (T := T) (x := x) hm (fun f => (h1 f).1)
      (fun f a => (h1 f).2 a ▸ hx.face f a) f a left).toPGL_eq
  have hcross : ∀ r q, T.IsMate r q → p (crossingSL x q) =
      j * (A r * (centreCrossing T L r q)⁻¹ * (A q)⁻¹) * s := fun r q h => by
    rw [hs, hj]
    exact (hasProjClass_crossing hm hL hx hG h).toPGL_eq
  -- the frames of the snake matrices are those of the flags, up to one element for every face
  let D : F → PGL(m, K) := fun f => (A (f, 0))⁻¹ * s * p (B (f, 0))
  have hstep : ∀ f a left, (A (f, exitSide a left))⁻¹ * s * p (B (f, exitSide a left)) =
      (A (f, a))⁻¹ * s * p (B (f, a)) := fun f a left => by
    have h2 := toPGL_eq_of_mk_eq (hB f a left)
    change p _ = p _ at h2
    rw [hturn, map_mul, map_mul, map_inv, hU] at h2
    generalize A (f, exitSide a left) = a₂ at h2 ⊢
    generalize p (B (f, exitSide a left)) = b₂ at h2 ⊢
    have h3 : p (B (f, a)) = s * A (f, a) * a₂⁻¹ * (j * j)⁻¹ * s⁻¹ * b₂ := by
      have h4 : p (B (f, a)) = p (B (f, a)) * b₂⁻¹ * (s * j) * (s * j)⁻¹ * b₂ := by group
      rw [h4, ← h2]
      group
    rw [h3, hjj, inv_one, mul_one, inv_eq_of_mul_eq_one_left hss]
    calc a₂⁻¹ * s * b₂ = (A (f, a))⁻¹ * 1 * A (f, a) * a₂⁻¹ * s * b₂ := by group
      _ = _ := by rw [← hss]; group
  have hD : ∀ q : F × Fin 3, p (B q) = s * A q * D q.1 := by
    rintro ⟨f, a⟩
    have h2 : D f = (A (f, a))⁻¹ * s * p (B (f, a)) := by
      fin_cases a
      · rfl
      · exact (hstep f 0 false).symm
      · exact (hstep f 0 true).symm
    rw [h2]
    calc p (B (f, a)) = 1 * p (B (f, a)) := (one_mul _).symm
      _ = _ := by rw [← hss]; group
  let η : F → idealTriangle → PGL(m, K) := fun f y =>
    (D f)⁻¹ * classTransport L.localSystem (T.faceClass f y triangleCentre)
  have hη : T.IsGauge (fun q => p (T.edgeCrossing σ J q)) η := by
    intro f g k l y z hq hy hz hyz
    have h2 := toPGL_eq_of_mk_eq (hJ _ _ hq)
    change p _ = p _ at h2
    have h3 := centreCrossing_eq (L := L) hq hy hz hyz
    have h4 : classTransport L.localSystem (T.faceClass g z triangleCentre) =
        centreCrossing T L (f, k) (g, l) *
          classTransport L.localSystem (T.faceClass f y triangleCentre) := by
      rw [← h3, classTransport_faceClass_symm f triangleCentre y]
      group
    simp only [η, h4, h2, map_mul, map_inv, hD, hcross _ _ hq, hU]
    generalize classTransport L.localSystem (T.faceClass f y triangleCentre) = t
    generalize centreCrossing T L (f, k) (g, l) = c
    have h5 : s⁻¹ = s := inv_eq_of_mul_eq_one_left hss
    have h6 : j⁻¹ = j := inv_eq_of_mul_eq_one_left hjj
    have h7 : j * (s * j * s) = 1 := by rw [hsjs, hjj]
    symm
    calc _ = (D g)⁻¹ * (A (g, l))⁻¹ * (s⁻¹ * s⁻¹) * A (g, l) * c * (A (f, k))⁻¹ *
          (j⁻¹ * (s * j * s)) * A (f, k) * D f * (D f)⁻¹ * t := by group
      _ = _ := by
        rw [h5, h6, h7, hss]
        group
  obtain ⟨ρ, η', hη', hρ, hclass⟩ := IdealTriangulation.exists_functor_lift hσ
    (toPGL_surjective hm) (IdealTriangulation.isGauge_edgeGauge (J := J) hσ
      IdealTriangulation.isGauge_one) hη (ρ := L.localSystem) fun f y z => by
        simp only [η]
        rw [← T.faceClass_trans f y triangleCentre z, classTransport_trans,
          classTransport_faceClass_symm f triangleCentre z]
        group
  exact ⟨ρ, _, hclass, isSnakeSystem_of_gauge hB hJ hη' hρ⟩

end FockGoncharov
