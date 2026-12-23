/-
Examples and first properties of p₁-structures.
-/
import Canon.Manifold.P1Structure
import Canon.Lemmas.Manifold.P1Structure
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Manifold.Orientation.Prod
import Canon.Bordism.HalfLine
import Canon.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLine

/-!
# Tests of p₁-structures

The 2-sphere and the circle carry p₁-structures, made from their embeddings in `ℝ³` and `ℝ²`,
normal first.  The orientation and the determinant condition are detected, structures need not be
real, any two differ by a unique family of matrices of positive determinant, and homotopies move
structures only away from the boundary.
-/

namespace Manifold.P1StructureSanity

noncomputable section

open scoped Manifold Topology ContDiff
open Module P1Structure P1Lift

/-- The 2-sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The circle in `ℝ²`. -/
abbrev S1 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The real vectors of `ℝ³` inside `ℂ³`. -/
def toC : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun v i := (v i : ℂ)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

/-- The position vector and the images of a tangent basis of a sphere have non-zero
determinant. -/
theorem cons_det_ne_zero {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j))) ≠
      0 := by
  intro h
  refine sphereForm_ne_zero n x ((AlternatingMap.map_basis_eq_zero_iff b _).1 ?_)
  rw [sphereForm_apply]
  exact h

/-- The p₁-structure of `S²`: `(a, v) ↦ a x + dι v`. -/
def sphereTwo : P1Structure (sphereOrientation 2) 1 where
  toFun x := toC ∘ₗ LinearMap.coprod
    ((LinearMap.proj (0 : Fin 1)).smulRight (x : EuclideanSpace ℝ (Fin 3)))
    (mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) x).toLinearMap
  continuous_toFun := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    refine (LinearMap.continuous_of_finiteDimensional toC).comp ?_
    refine Continuous.add ?_ ((continuous_mvfderiv_bundle
      (contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin 3)))).comp continuous_snd)
    exact ((continuous_apply (0 : Fin 1)).comp continuous_fst).smul
      (continuous_subtype_val.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))
  add_finrank := by simp
  det_sign x b := by
    refine ⟨_, cons_det_ne_zero x b, (basis_orientation_eq_sphereOrientation_iff 2 x b).symm, ?_⟩
    rw [Basis.det_apply, ← Complex.ofRealHom_eq_coe, RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [toC, stabilizedFrame, Basis.toMatrix_apply, Fin.append, Fin.addCases, Fin.castLT]
    · simp [toC, stabilizedFrame, Basis.toMatrix_apply, Fin.append, Fin.addCases]
      rfl

/-- The values of `sphereTwo`. -/
theorem sphereTwo_apply (x : S2) (a : Fin 1 → ℝ) (v : TangentSpace (𝓡 2) x) :
    sphereTwo.toFun x (a, v) =
      toC (a 0 • (x : EuclideanSpace ℝ (Fin 3)) +
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) x v) := rfl

/-- The plane as the first two axes of `ℂ³`, beside a third coordinate. -/
def planeToC : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun w := ![(w.2 0 : ℂ), (w.2 1 : ℂ), (w.1 : ℂ)]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The p₁-structure of the circle: the first stabilising direction goes to the third axis, the
second to the normal, tangent vectors to themselves. -/
def circle : P1Structure (sphereOrientation 1) 2 where
  toFun x := planeToC ∘ₗ LinearMap.prod
    (LinearMap.proj (0 : Fin 2) ∘ₗ LinearMap.fst ℝ (Fin 2 → ℝ) (TangentSpace (𝓡 1) x))
    (LinearMap.coprod ((LinearMap.proj (1 : Fin 2)).smulRight (x : EuclideanSpace ℝ (Fin 2)))
      (mvfderiv (𝓡 1) (Subtype.val : S1 → EuclideanSpace ℝ (Fin 2)) x).toLinearMap)
  continuous_toFun := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
    refine (LinearMap.continuous_of_finiteDimensional planeToC).comp ?_
    refine ((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk ?_
    refine Continuous.add ?_ ((continuous_mvfderiv_bundle
      (contMDiff_coe_sphere (n := 1) (E := EuclideanSpace ℝ (Fin 2)))).comp continuous_snd)
    exact ((continuous_apply (1 : Fin 2)).comp continuous_fst).smul
      (continuous_subtype_val.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))
  add_finrank := by simp
  det_sign x b := by
    refine ⟨_, cons_det_ne_zero x b, (basis_orientation_eq_sphereOrientation_iff 1 x b).symm, ?_⟩
    rw [Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_three]
    simp [planeToC, stabilizedFrame, Fin.append, Fin.addCases, Basis.toMatrix_apply, Fin.castLT,
      Fin.cast, Fin.subNat]

/-! ### The first laws -/

section Laws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {k : ℕ}

/-- A basis of a tangent space, indexed by the dimension. -/
def someBasis (x : M) : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
  show Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) from Module.finBasis ℝ E

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- A stabilized frame is a basis of `ℝᵏ × T_x M`. -/
theorem exists_basis_eq_stabilizedFrame (h : k + finrank ℝ E = 3) {x : M}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ B : Basis (Fin 3) ℝ ((Fin k → ℝ) × TangentSpace I x), ⇑B = stabilizedFrame h b := by
  refine ⟨((Pi.basisFun ℝ (Fin k)).prod b).reindex (finSumFinEquiv.trans (finCongr h)), ?_⟩
  ext1 j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases j with a | a <;> simp [stabilizedFrame]

/-- Two p₁-structures differ at each point by exactly one complex matrix, and its determinant is
positive: over a manifold they form a torsor under the maps to `GL₃(ℂ)₊`. -/
theorem existsUnique_matrix (φ ψ : P1Structure o k) (x : M) :
    ∃! A : Matrix (Fin 3) (Fin 3) ℂ,
      HasPosDet A ∧ ∀ p, ψ.toFun x p = A.mulVec (φ.toFun x p) := by
  classical
  obtain ⟨r, hr, hr', hdet⟩ := φ.det_sign x (someBasis x)
  obtain ⟨r₁, hr₁, hr₁', hdet₁⟩ := ψ.det_sign x (someBasis x)
  obtain ⟨B, hB⟩ := exists_basis_eq_stabilizedFrame φ.add_finrank (someBasis (I := I) x)
  set P := Matrix.of fun i j => φ.toFun x (stabilizedFrame φ.add_finrank (someBasis x) j) i with hP
  set Q := Matrix.of fun i j => ψ.toFun x (stabilizedFrame φ.add_finrank (someBasis x) j) i with hQ
  have hu : IsUnit P.det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 hr)
  have key : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, (∀ p, ψ.toFun x p = A.mulVec (φ.toFun x p)) ↔
      A * P = Q := fun A => by
    constructor
    · intro h
      ext i j
      rw [hQ, Matrix.of_apply, h]
      rfl
    · intro h
      have he : ψ.toFun x = (A.mulVecLin.restrictScalars ℝ) ∘ₗ φ.toFun x := B.ext fun j => by
        ext i
        rw [hB]
        exact (congrFun (congrFun h i) j).symm
      exact fun p => LinearMap.congr_fun he p
  refine ⟨Q * P⁻¹, ⟨⟨r₁ / r, ?_, ?_⟩, (key _).2 (Matrix.nonsing_inv_mul_cancel_right _ _ hu)⟩,
    fun A hA => ?_⟩
  · rcases lt_or_gt_of_ne hr with hn | hp
    · exact div_pos_of_neg_of_neg
        ((lt_or_gt_of_ne hr₁).resolve_right fun h => lt_asymm hn (hr'.2 (hr₁'.1 h))) hn
    · exact div_pos (hr₁'.2 (hr'.1 hp)) hp
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, hQ, hdet₁, hdet, Ring.inverse_eq_inv',
      Complex.ofReal_div, div_eq_mul_inv]
  · rw [← (key A).1 hA.2, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

/-- The map of a p₁-structure is no p₁-structure for the reversed orientation. -/
theorem toFun_ne_neg (φ : P1Structure o k) (x : M) (ψ : P1Structure (-o) k) :
    ψ.toFun x ≠ φ.toFun x := by
  intro h
  obtain ⟨r, -, hr', hdet⟩ := φ.det_sign x (someBasis x)
  obtain ⟨r₁, -, hr₁', hdet₁⟩ := ψ.det_sign x (someBasis x)
  rw [h, hdet, Complex.ofReal_inj] at hdet₁
  subst hdet₁
  change 0 < r ↔ (someBasis x).orientation = -o.toFun x at hr₁'
  rcases Basis.orientation_eq_or_eq_neg (someBasis x) (o.toFun x) with e | e
  · exact Module.Ray.ne_neg_self _ (e.trans (hr₁'.1 (hr'.2 e.symm)))
  · refine Module.Ray.ne_neg_self _ ((hr'.1 (hr₁'.2 ?_)).trans e)
    rw [e]
    exact (_root_.Orientation.neg_neg_eq _).symm

/-- The map of a p₁-structure multiplied by `i` is no p₁-structure: its determinant is not
real. -/
theorem toFun_ne_smul_I (φ ψ : P1Structure o k) (x : M) :
    ψ.toFun x ≠ Complex.I • φ.toFun x := by
  intro h
  obtain ⟨r, hr, -, hdet⟩ := φ.det_sign x (someBasis x)
  obtain ⟨r₁, -, -, hdet₁⟩ := ψ.det_sign x (someBasis x)
  rw [h, show (Matrix.of fun i j => (Complex.I • φ.toFun x)
      (stabilizedFrame φ.add_finrank (someBasis x) j) i) = Complex.I • Matrix.of fun i j =>
        φ.toFun x (stabilizedFrame φ.add_finrank (someBasis x) j) i from rfl,
    Matrix.det_smul, hdet] at hdet₁
  exact hr (by simpa [Complex.I_pow_three] using congrArg Complex.im hdet₁)

/-- The p₁-structures of a manifold are its lifts to the homotopy fibre of `p₁`. -/
theorem eq_p1Lift (o : Manifold.Orientation I M) (k : ℕ) : P1Structure o k = P1Lift o k := rfl

/-- Homotopic p₁-structures agree on the boundary. -/
theorem eq_of_homotopic {φ ψ : P1Structure o k} (h : φ.Homotopic ψ) {x : M}
    (hx : x ∈ I.boundary M) : ψ.toFun x = φ.toFun x := by
  obtain ⟨F, -, rfl, -, hb⟩ := h
  exact hb 1 x hx

/-- Two p₁-structures have the same class exactly when they are homotopic. -/
theorem class_eq_iff (φ ψ : P1Structure o k) :
    @Eq (Class o k) (Quot.mk _ φ) (Quot.mk _ ψ) ↔ φ.Homotopic ψ :=
  ⟨fun h => homotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

end Laws

/-! ### Values on the sphere -/

/-- The first basis vector, a point of `S²`. -/
def pole : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The 2-sphere and the circle have p₁-structures. -/
theorem nonempty_spheres : Nonempty (P1Structure (sphereOrientation 2) 1) ∧
    Nonempty (P1Structure (sphereOrientation 1) 2) :=
  ⟨⟨sphereTwo⟩, ⟨circle⟩⟩

/-- The 2-sphere stabilized by no coordinate is not three-dimensional. -/
theorem isEmpty_sphereTwo_zero : IsEmpty (P1Structure (sphereOrientation 2) 0) :=
  ⟨fun φ => by simpa using φ.add_finrank⟩

/-- The diagonal matrix `(z, z⁻¹, 1)`. -/
def diag (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![z, z⁻¹, 1]

theorem hasPosDet_diag {z : ℂ} (hz : z ≠ 0) : HasPosDet (diag z) :=
  ⟨1, one_pos, by simp [diag, Matrix.det_diagonal, Fin.prod_univ_three, hz]⟩

/-- A p₁-structure need not be real. -/
theorem exists_not_real :
    ∃ (φ : P1Structure (sphereOrientation 2) 1) (x : S2), ∃ p i, (φ.toFun x p i).im ≠ 0 := by
  refine ⟨sphereTwo.twist (fun _ => diag Complex.I) continuous_const
    (fun _ => hasPosDet_diag Complex.I_ne_zero), pole, (Pi.single 0 1, 0), 0, ?_⟩
  rw [twist_toFun, diag, Matrix.mulVec_diagonal]
  rw [sphereTwo_apply, map_zero]
  simp [toC, pole]

/-- On the sphere, which has no boundary, turning by a constant matrix is a homotopy. -/
theorem homotopic_constant_twist (φ : P1Structure (sphereOrientation 2) 1) :
    P1Structure.Homotopic φ (φ.twist (fun _ => diag Complex.I) continuous_const
      fun _ => hasPosDet_diag Complex.I_ne_zero) := by
  let z (t : unitInterval) : ℂ := Complex.exp ((t * (Real.pi / 2) : ℝ) * Complex.I)
  have hz (t : unitInterval) : z t ≠ 0 := Complex.exp_ne_zero _
  have hz' : Continuous z := by fun_prop
  refine ⟨fun t => φ.twist (fun _ => diag (z t)) continuous_const fun _ => hasPosDet_diag (hz t),
    ?_, ?_, ?_, fun t x hx => ?_⟩
  · refine ext_toFun (funext fun x => LinearMap.ext fun v => ?_)
    have h : diag (z 0) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag, z]
    rw [twist_toFun, h, Matrix.one_mulVec]
  · have h : z 1 = Complex.I := by simp [z, Complex.exp_mul_I]
    simp only [h]
  · refine Continuous.matrix_mulVec (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
      (φ.continuous_toFun.comp continuous_snd)
    fin_cases i
    · exact hz'.comp continuous_fst
    · exact (hz'.comp continuous_fst).inv₀ fun _ => hz _
    · exact continuous_const
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-! ### The cylinder -/

/-- The half-cylinder `[0, ∞) × S²`. -/
abbrev Cyl : Type := EuclideanHalfSpace 1 × S2

/-- The model of the half-cylinder. -/
abbrev cylModel := (𝓡∂ 1).prod (𝓡 2)

/-- The orientation of the half-cylinder, the line first. -/
def cylOrientation : Orientation cylModel Cyl := BordismB.halfLine.prod (sphereOrientation 2)

/-- The line of the half-cylinder as the stabilising coordinate of `S²`. -/
def cylMap : (Fin 0 → ℝ) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
    (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2) :=
  LinearMap.prod
    (LinearMap.pi fun _ => (EuclideanSpace.proj (0 : Fin 1)).toLinearMap ∘ₗ
      LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)
    (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)

/-- The standard basis of the line, indexed by the dimension. -/
def lineBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)

/-- The line's vector followed by a basis of the plane. -/
def cylBasis (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2))) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
  (lineBasis.prod c).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)

theorem cylMap_cylBasis_zero
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) (hj : j.1 = 0) :
    cylMap (0, cylBasis c j) = (Pi.single 0 1, 0) := by
  obtain rfl : j = _root_.Orientation.finSumFinrankEquiv ℝ _ _ (Sum.inl ⟨0, by simp⟩) :=
    Fin.ext hj
  simp only [cylBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [cylMap, lineBasis]
  · simp [cylMap]

theorem cylMap_cylBasis_succ
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))))
    (hj : j.1 = a.1 + 1) :
    cylMap (0, cylBasis c j) = (0, c a) := by
  obtain rfl : j = _root_.Orientation.finSumFinrankEquiv ℝ _ _ (Sum.inr a) :=
    Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv, hj, add_comm])
  simp only [cylBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · funext i
    simp [cylMap]
  · simp [cylMap]

theorem orientation_cylBasis_iff
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (cylBasis c).orientation = _root_.Orientation.prod lineBasis.orientation y ↔
      c.orientation = y := by
  rw [show (cylBasis c).orientation = _root_.Orientation.prod lineBasis.orientation c.orientation
    from (_root_.Orientation.prod_basis_orientation lineBasis c).symm]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases Basis.orientation_eq_or_eq_neg c y with h' | h'
  · exact h'.symm
  · rw [h', _root_.Orientation.prod_neg_right] at h
    exact absurd h (Module.Ray.ne_neg_self _)

/-- The product structure on the half-cylinder: the direction of the line goes to the stabilising
coordinate of `S²`. -/
def cylinder : P1Structure cylOrientation 0 where
  toFun p := sphereTwo.toFun p.2 ∘ₗ cylMap
  continuous_toFun := by
    have h₁ : Continuous fun u : TangentBundle cylModel Cyl => (u.2 : EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 2)).1 := by
      have := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).continuous.comp
        ((contMDiff_fst (I := 𝓡∂ 1) (J := 𝓡 2) (M := EuclideanHalfSpace 1) (N := S2)
          (n := 1)).continuous_tangentMap le_rfl))
      refine this.congr fun u => ?_
      change mfderiv cylModel (𝓡∂ 1) Prod.fst u.proj u.2 = _
      rw [mfderiv_fst]
      rfl
    have h₂ : Continuous fun u : TangentBundle cylModel Cyl =>
        (⟨u.proj.2, (u.2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).2⟩ :
          TangentBundle (𝓡 2) S2) := by
      have := (contMDiff_snd (I := 𝓡∂ 1) (J := 𝓡 2) (M := EuclideanHalfSpace 1) (N := S2)
        (n := 1)).continuous_tangentMap le_rfl
      refine this.congr fun u => ?_
      change (⟨u.proj.2, mfderiv cylModel (𝓡 2) Prod.snd u.proj u.2⟩ : TangentBundle (𝓡 2) S2) = _
      rw [mfderiv_snd]
      rfl
    have h₃ : Continuous fun u : TangentBundle cylModel Cyl => fun _ : Fin 1 =>
        (u.2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).1 0 :=
      continuous_pi fun _ => (EuclideanSpace.proj (0 : Fin 1)).continuous.comp h₁
    have h₄ := sphereTwo.continuous_toFun.comp
      ((h₃.comp continuous_snd).prodMk (h₂.comp continuous_snd) :
        Continuous fun q : (Fin 0 → ℝ) × TangentBundle cylModel Cyl => _)
    refine h₄.congr fun q => ?_
    simp only [Function.comp_apply]
    rfl
  add_finrank := by simp
  det_sign p := by
    intro b
    obtain ⟨r, hr, hiff, hdet⟩ := sphereTwo.det_sign p.2 (someBasis p.2)
    refine det_sign_of_basis _ _ (cylBasis (someBasis (I := 𝓡 2) p.2)) hr ?_ ?_ b
    · exact hiff.trans (orientation_cylBasis_iff _ _).symm
    · rw [← hdet]
      congr 1
      ext i j
      refine congrArg (fun q => sphereTwo.toFun p.2 q i) ?_
      fin_cases j
      · exact cylMap_cylBasis_zero _ _ rfl
      · exact cylMap_cylBasis_succ _ ⟨0, by simp⟩ _ rfl
      · exact cylMap_cylBasis_succ _ ⟨1, by simp⟩ _ rfl

/-- The values of `cylinder`. -/
theorem cylinder_apply (q : Cyl) (a : Fin 0 → ℝ) (u : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 2)) :
    cylinder.toFun q (a, (u, v)) =
      toC (u 0 • (q.2 : EuclideanSpace ℝ (Fin 3)) +
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) q.2 v) := rfl

/-- The line goes to the normal of `S²`: its first coordinate at the pole is `1`. -/
theorem cylinder_apply_line (h : EuclideanHalfSpace 1) :
    cylinder.toFun (h, pole) (0, (EuclideanSpace.single 0 1, 0)) 0 = 1 := by
  rw [cylinder_apply]
  erw [map_zero (mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) pole)]
  simp [toC, pole]

/-- The end `{0} × S²` lies in the boundary. -/
theorem mem_boundary (x : S2) : ((halfLineMk 0, x) : Cyl) ∈ cylModel.boundary Cyl := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  refine ⟨?_, Set.mem_univ _⟩
  change (𝓡∂ 1).IsBoundaryPoint _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [halfLineMk, chartAt_self_eq]

/-- The phase `exp (i t s)` at the height `s`. -/
def phase (t : ℝ) (p : Cyl) : ℂ := Complex.exp ((t * p.1.1 0 : ℝ) * Complex.I)

theorem continuous_phase : Continuous fun q : ℝ × Cyl => phase q.1 q.2 := by
  unfold phase
  fun_prop

/-- The product structure turned by the phase `exp (i t s)`. -/
def turned (t : ℝ) : P1Structure cylOrientation 0 :=
  cylinder.twist (fun p => diag (phase t p))
    (Continuous.matrix_diagonal (by
      have hc := continuous_phase.comp (Continuous.prodMk_right t)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact hc
      · exact hc.inv₀ fun _ => Complex.exp_ne_zero _
      · exact continuous_const))
    fun _ => hasPosDet_diag (Complex.exp_ne_zero _)

theorem turned_apply (t : ℝ) (q : Cyl) (v : (Fin 0 → ℝ) × TangentSpace cylModel q) :
    (turned t).toFun q v = (diag (phase t q)).mulVec (cylinder.toFun q v) := rfl

theorem diag_one : diag 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem turned_zero : turned 0 = cylinder :=
  ext_toFun (funext fun x => LinearMap.ext fun v => by
    rw [turned_apply, show phase 0 x = 1 by simp [phase], diag_one, Matrix.one_mulVec])

/-- Turning away from the end is a homotopy relative to the end. -/
theorem homotopic_turned : cylinder.Homotopic (turned 1) := by
  refine ⟨fun t => turned t, turned_zero, rfl, ?_, fun t x hx => ?_⟩
  · have hc : Continuous fun q : unitInterval × (Fin 0 → ℝ) × TangentBundle cylModel Cyl =>
        phase q.1 q.2.2.proj :=
      continuous_phase.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((FiberBundle.continuous_proj _ _).comp (continuous_snd.comp continuous_snd)))
    refine Continuous.matrix_mulVec (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
      (cylinder.continuous_toFun.comp continuous_snd)
    fin_cases i
    · exact hc
    · exact hc.inv₀ fun _ => Complex.exp_ne_zero _
    · exact continuous_const
  · have h0 : x.1.1 0 = 0 := by
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hx
      have h := ((𝓡∂ 1).isBoundaryPoint_iff).1 hx.1
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
      simpa [chartAt_self_eq, eq_comm] using h
    refine LinearMap.ext fun v => ?_
    rw [turned_apply, show phase t x = 1 by simp [phase, h0], diag_one, Matrix.one_mulVec]

/-- The turned structure differs from the product structure. -/
theorem turned_ne : turned 1 ≠ cylinder := by
  intro h
  have h' : (turned 1).toFun (halfLineMk (Real.pi / 2), pole)
      (0, (EuclideanSpace.single 0 1, 0)) 0 = 1 := by rw [h, cylinder_apply_line]
  rw [turned_apply, diag, Matrix.mulVec_diagonal, cylinder_apply_line] at h'
  have hs : max (Real.pi / 2) 0 = Real.pi / 2 := max_eq_left (by positivity)
  simp [phase, halfLineMk, hs, Complex.exp_mul_I] at h'
  simpa using congrArg Complex.im h'

/-- Turning the end itself is not a homotopy relative to the boundary. -/
theorem not_homotopic_constant_twist :
    ¬ cylinder.Homotopic (cylinder.twist (fun _ => diag Complex.I) continuous_const
      fun _ => hasPosDet_diag Complex.I_ne_zero) := by
  intro h
  have h' : (diag Complex.I).mulVec (cylinder.toFun (halfLineMk 0, pole)
      (0, (EuclideanSpace.single 0 1, 0))) 0 = 1 := by
    rw [← twist_toFun cylinder (fun _ => diag Complex.I) continuous_const
      fun _ => hasPosDet_diag Complex.I_ne_zero, eq_of_homotopic h (mem_boundary pole),
      cylinder_apply_line]
  rw [diag, Matrix.mulVec_diagonal, cylinder_apply_line] at h'
  simpa using congrArg Complex.im h'

/-- Structures in different classes exist, and classes forget the turning. -/
theorem class_values :
    @Eq (Class cylOrientation 0) (Quot.mk _ cylinder) (Quot.mk _ (turned 1)) ∧
      ¬ @Eq (Class cylOrientation 0) (Quot.mk _ cylinder)
        (Quot.mk _ (cylinder.twist (fun _ => diag Complex.I) continuous_const
          fun _ => hasPosDet_diag Complex.I_ne_zero)) :=
  ⟨(class_eq_iff _ _).2 homotopic_turned,
    fun h => not_homotopic_constant_twist ((class_eq_iff _ _).1 h)⟩

/-! ### Homotopy of twists on a model space -/

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {o : Manifold.Orientation I H}
  {k : ℕ}

/-- The matrices of positive real determinant, with their topology. -/
abbrev PosDet : Type := {A : Matrix (Fin 3) (Fin 3) ℂ // HasPosDet A}

/-- On a model space two twists of a p₁-structure are homotopic exactly when the twisting maps
are homotopic relative to the boundary, through maps to matrices of positive determinant. -/
theorem homotopic_twist_iff (φ : P1Structure o k) (g g' : C(H, PosDet)) :
    (φ.twist (fun x => (g x : Matrix (Fin 3) (Fin 3) ℂ))
        (continuous_subtype_val.comp g.continuous) fun x => (g x).2).Homotopic
      (φ.twist (fun x => (g' x : Matrix (Fin 3) (Fin 3) ℂ))
        (continuous_subtype_val.comp g'.continuous) fun x => (g' x).2) ↔
      Nonempty (g.HomotopyRel g' (I.boundary H)) := by
  classical
  let c := someBasis (I := I) (M := H)
  have hu : ∀ (χ : P1Structure o k) (x : H), IsUnit
      (Matrix.of fun i j => χ.toFun x (stabilizedFrame φ.add_finrank (c x) j) i).det := fun χ x => by
    obtain ⟨r, hr, -, hd⟩ := χ.det_sign x (c x)
    rw [hd]
    exact isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 hr)
  constructor
  · rintro ⟨F, hF0, hF1, hF, hFb⟩
    have hA := fun t x => (existsUnique_matrix φ (F t) x).exists
    choose A hA using hA
    have hev : ∀ x t, F t = φ.twist (fun x => (g x : Matrix (Fin 3) (Fin 3) ℂ))
        (continuous_subtype_val.comp g.continuous) (fun x => (g x).2) → A t x = g x := fun x t e =>
      (existsUnique_matrix φ (F t) x).unique (hA t x) ⟨(g x).2, fun p => by rw [e]; rfl⟩
    have hev' : ∀ x t, F t = φ.twist (fun x => (g' x : Matrix (Fin 3) (Fin 3) ℂ))
        (continuous_subtype_val.comp g'.continuous) (fun x => (g' x).2) → A t x = g' x := fun x t e =>
      (existsUnique_matrix φ (F t) x).unique (hA t x) ⟨(g' x).2, fun p => by rw [e]; rfl⟩
    let v : Fin 3 → (Fin k → ℝ) × E := fun j =>
      Fin.append (fun i => (Pi.single i 1, 0))
        (fun i => ((0 : Fin k → ℝ), Module.finBasis ℝ E i)) (Fin.cast φ.add_finrank.symm j)
    have hq : ∀ j, Continuous fun z : unitInterval × H =>
        ((z.1, (v j).1, (tangentBundleModelSpaceHomeomorph I).symm (z.2, (v j).2)) :
          unitInterval × (Fin k → ℝ) × TangentBundle I H) := fun j => by
      fun_prop
    have hcP : ∀ (χ : unitInterval → P1Structure o k),
        (Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I H =>
          (χ q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) →
        Continuous fun z : unitInterval × H => Matrix.of fun i j =>
          (χ z.1).toFun z.2 (stabilizedFrame φ.add_finrank (c z.2) j) i := fun χ hχ =>
      continuous_matrix fun i j => (continuous_apply i).comp (hχ.comp (hq j))
    have hval : ∀ t x, A t x = (Matrix.of fun i j =>
        (F t).toFun x (stabilizedFrame φ.add_finrank (c x) j) i) *
          (Matrix.of fun i j => φ.toFun x (stabilizedFrame φ.add_finrank (c x) j) i)⁻¹ :=
      fun t x => by
        rw [show (Matrix.of fun i j => (F t).toFun x (stabilizedFrame φ.add_finrank (c x) j) i) =
            A t x * Matrix.of fun i j => φ.toFun x (stabilizedFrame φ.add_finrank (c x) j) i by
          ext i j; rw [Matrix.of_apply, (hA t x).2]; rfl,
          Matrix.mul_nonsing_inv_cancel_right _ _ (hu φ x)]
    have hc : Continuous fun z : unitInterval × H => A z.1 z.2 := by
      have hP := hcP (fun _ => φ) (φ.continuous_toFun.comp continuous_snd)
      simp only [hval]
      refine (hcP F hF).mul ?_
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hP.matrix_det.inv₀ fun z => (hu φ z.2).ne_zero).smul hP.matrix_adjugate
    exact ⟨{ toFun := fun z => ⟨A z.1 z.2, (hA z.1 z.2).1⟩
             continuous_toFun := hc.subtype_mk _
             map_zero_left := fun x => Subtype.ext (hev x 0 hF0)
             map_one_left := fun x => Subtype.ext (hev' x 1 hF1)
             prop' := fun t x hx => Subtype.ext ((existsUnique_matrix φ (F t) x).unique (hA t x)
               ⟨(g x).2, fun p => by rw [hFb t x hx]; rfl⟩) }⟩
  · rintro ⟨G⟩
    refine ⟨fun t => φ.twist (fun x => (G (t, x) : Matrix (Fin 3) (Fin 3) ℂ))
      (continuous_subtype_val.comp (G.continuous.comp (Continuous.prodMk_right t)))
      fun x => (G (t, x)).2, ?_, ?_, ?_, fun t x hx => ?_⟩
    · exact ext_toFun (funext fun x => LinearMap.ext fun p => by simp [twist_toFun])
    · exact ext_toFun (funext fun x => LinearMap.ext fun p => by simp [twist_toFun])
    · exact ((continuous_subtype_val.comp G.continuous).comp (continuous_fst.prodMk
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp
          (continuous_snd.comp continuous_snd)))).matrix_mulVec
        (φ.continuous_toFun.comp continuous_snd)
    · exact LinearMap.ext fun p => by simp [twist_toFun, G.eq_fst t hx]

end ModelSpace

/-! ### Points and the half-line -/

/-- The point with the sign `+1` carries the structure that is the identity of `ℝ³`. -/
theorem exists_point :
    ∃ φ : P1Structure (Manifold.Orientation.ofModel (𝓡 0)
        ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)).orientation) 3,
      ∀ x a v i, φ.toFun x (a, v) i = (a i : ℂ) := by
  refine ⟨⟨fun x => (LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
      LinearMap.fst ℝ (Fin 3 → ℝ) (TangentSpace (𝓡 0) x), ?_, by simp, fun x => ?_⟩,
    fun _ _ _ _ => rfl⟩
  · exact continuous_pi fun i =>
      Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  · refine det_sign_of_basis (o := Manifold.Orientation.ofModel (𝓡 0) _) _ _
      ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)) one_ne_zero
      (iff_of_true one_pos rfl) ?_
    rw [Matrix.det_fin_three]
    simp [stabilizedFrame, Fin.append, Fin.addCases, Fin.castLT]

/-- Multiplying it by `i` gives no structure. -/
theorem not_exists_point_I :
    ¬ ∃ φ : P1Structure (Manifold.Orientation.ofModel (𝓡 0)
        ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)).orientation) 3,
      ∀ x a v i, φ.toFun x (a, v) i = Complex.I * (a i : ℂ) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨φ, hφ⟩ := exists_point
  exact toFun_ne_smul_I φ ψ 0 (LinearMap.ext fun p => funext fun i => by
    rw [show p = (p.1, p.2) from rfl, hψ, LinearMap.smul_apply, Pi.smul_apply, hφ, smul_eq_mul])

/-- On the half-line, turning the end is not a homotopy relative to the end. -/
theorem not_homotopic_halfLine :
    ¬ ∃ φ ψ : P1Structure BordismB.halfLine 2,
      (∀ x a v, φ.toFun x (a, v) = ![(a 0 : ℂ), (a 1 : ℂ), (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v : ℂ)]) ∧
      (∀ x a v, ψ.toFun x (a, v) =
        ![-(a 0 : ℂ), -(a 1 : ℂ), (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v : ℂ)]) ∧
      φ.Homotopic ψ := by
  rintro ⟨φ, ψ, hφ, hψ, h⟩
  have hb : halfLineMk 0 ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) := by
    change (𝓡∂ 1).IsBoundaryPoint _
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    simp [halfLineMk, chartAt_self_eq]
  have h' := congrFun (LinearMap.congr_fun (eq_of_homotopic h hb) (Pi.single 0 1, 0)) 0
  rw [hφ, hψ] at h'
  norm_num at h'

/-- The frame of the half-line that is the product frame at the end and has its first two vectors
reversed off the end has determinant of the right sign everywhere, but jumps: it is no
structure. -/
theorem not_exists_discontinuous :
    ¬ ∃ φ : P1Structure BordismB.halfLine 2, ∀ x a v,
      φ.toFun x (a, v) = ![(if x.1 0 = 0 then (1 : ℂ) else -1) * (a 0 : ℂ),
        (if x.1 0 = 0 then (1 : ℂ) else -1) * (a 1 : ℂ),
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v : ℂ)] := by
  rintro ⟨φ, hφ⟩
  have hu : Continuous fun s : ℝ =>
      ((Pi.single 0 1 : Fin 2 → ℝ),
        (⟨halfLineMk s, 0⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1))) :=
    continuous_const.prodMk ((tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))
  have hc := (continuous_apply 0).comp (φ.continuous_toFun.comp hu)
  have hs : (fun s : ℝ => if max s 0 = 0 then (1 : ℂ) else -1) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => -1 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [max_eq_left hs.le, if_neg hs.ne']
  have hf : Continuous fun s : ℝ => if max s 0 = 0 then (1 : ℂ) else -1 := by
    refine hc.congr fun s => ?_
    change φ.toFun (halfLineMk s) (Pi.single 0 1, 0) 0 = _
    rw [hφ]
    simp [halfLineMk]
  have h1 : (1 : ℂ) = -1 := tendsto_nhds_unique
    (((hf.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hs |>.trans (by simp)) tendsto_const_nhds
  norm_num at h1

end

end Manifold.P1StructureSanity
