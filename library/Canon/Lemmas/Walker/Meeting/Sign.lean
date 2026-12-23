/-
The sign of an irreducible common point of the representation spaces of two handlebodies.
-/
import Canon.Lemmas.Casson.Sign.LocalSign
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.Lemmas.Walker.Meeting.Matrix

/-!
# The sign of an irreducible meeting

Two maps into the irreducible locus of a surface group, from those of the groups of two
handlebodies, meet at the class of `ρ`.  For the orientations by free bases and by the symplectic
form the sign of the intersection is that of the determinant of
`ComparisonTheorems.Walker.meetingMatrix`: no choice of a slice for the action of conjugation is needed,
and the matrix has a limit where `ρ` becomes reducible.

## Main definitions and results

* `ComparisonTheorems.Walker.IsFramePair`: the differential of a map of irreducible loci in a frame of
  crossed homomorphisms.
* `ComparisonTheorems.Walker.intersectionSign_eq_sign_det`: the sign of a meeting.
-/

open Matrix Casson Casson.HeegaardSign SU2Rep Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g k n : ℕ} {Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂]

/-! ### Frames of crossed homomorphisms of a free group -/

/-- The coordinates in `su(2)` of the values of a function on the members of a family. -/
def sideCoords (c : Fin g → G) : (G → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] (Fin g × Fin 3 → ℝ) :=
  LinearMap.pi fun p => su2CoordLin p.2 ∘ₗ LinearMap.proj (c p.1)

/-- Some crossed homomorphisms at an irreducible representation give a frame of tangent vectors of
the irreducible locus. -/
theorem exists_traceTangentDet_ne_zero [HasTraceCharts G k] (hG : HasTangentCharts G k)
    {σ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ : RepSpace.mk σ ∈ irreducibleLocus G) :
    ∃ f : Fin k → G → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, f j ∈ cocycles σ) ∧
      traceTangentDet σ (chartWords (n := k) ⟨RepSpace.mk σ, hσ⟩) f ≠ 0 := by
  choose f hf hfe using fun j : Fin k =>
    hG.exists_tangentOfCocycle_eq hσ (EuclideanSpace.single j (1 : ℝ))
  refine ⟨f, hf, ?_⟩
  have h : (Matrix.of fun i j => traceTangent σ (chartWords (n := k) ⟨RepSpace.mk σ, hσ⟩) (f j) i) =
      1 := by
    ext i j
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin k) => v i) (hfe j)).trans ?_
    simp [Matrix.one_apply]
  rw [traceTangentDet, h, det_one]
  exact one_ne_zero

/-- Crossed homomorphisms of a free group whose values on a basis are independent span all of
them. -/
theorem exists_eq_sum_smul (c : FreeGroupBasis (Fin g) G) {σ : G →* specialUnitaryGroup (Fin 2) ℂ}
    {f : Fin g × Fin 3 → G → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ p, f p ∈ cocycles σ)
    (hA : (Matrix.of fun s p => sideCoords c (f p) s).det ≠ 0)
    {u : G → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles σ) :
    ∃ ξ : Fin g × Fin 3 → ℝ, u = ∑ p, ξ p • f p := by
  set A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ := Matrix.of fun s p => sideCoords c (f p) s
  refine ⟨A⁻¹ *ᵥ sideCoords c u, sub_eq_zero.1 (eq_zero_of_cocycleCoord_eq_zero
    (closure_range_freeGroupBasis c) (Submodule.sub_mem _ hu (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (hf p))) fun s => ?_)⟩
  have h : sideCoords c u = A *ᵥ (A⁻¹ *ᵥ sideCoords c u) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  rw [cocycleCoord_eq_su2CoordLin]
  change sideCoords c (u - _) (finProdFinEquiv.symm s) = 0
  rw [map_sub, map_sum, Pi.sub_apply, sub_eq_zero, congrFun h]
  simp [A, mulVec, dotProduct, mul_comm]

/-- The order of the slots of a handlebody in which the last three come first. -/
def lastFirst (hk : k + 3 = 3 * g) : Equiv.Perm (Fin g × Fin 3) :=
  ((finSumFinEquiv.trans (finCongr (by omega : 3 + k = g * 3))).trans
    finProdFinEquiv.symm).symm.trans ((Equiv.sumComm _ _).trans (lastThree hk))

/-- The determinant that orients the irreducible locus of a free group, for combinations of a frame
of crossed homomorphisms. -/
theorem freeFrameDet_sum_smul (h : 3 + (k + 0 * 3) = g * 3) (hk : k + 3 = 3 * g) {c : Fin g → G}
    {σ : G →* specialUnitaryGroup (Fin 2) ℂ} {f : Fin g × Fin 3 → G → Matrix (Fin 2) (Fin 2) ℂ}
    (V : Matrix (Fin g × Fin 3) (Fin k) ℝ) {K : Matrix (Fin g × Fin 3) (Fin 3) ℝ}
    (hK : ∀ l, ∑ p, K p l • f p = orbitCocycle σ l) :
    freeFrameDet h c σ (fun j => ∑ p, V p j • f p) = (Equiv.Perm.sign (lastFirst hk) : ℤ) *
      ((Matrix.of fun s p => sideCoords c (f p) s).det *
        ((fromCols V K).submatrix id (lastThree hk).symm).det) := by
  set e : Fin 3 ⊕ Fin k ≃ Fin g × Fin 3 :=
    (finSumFinEquiv.trans (finCongr (by omega))).trans finProdFinEquiv.symm with he
  rw [freeFrameDet_eq_det_sumElim, mul_left_comm, ← det_permute', ← det_mul,
    ← det_submatrix_equiv_self e, ← det_transpose]
  congr 1
  ext r t
  have hr : ∀ u, cocycleCoord c u (finSumFinEquiv.trans (finCongr (by omega)) r) =
      sideCoords c u (e r) := fun u => cocycleCoord_eq_su2CoordLin c u _
  rw [transpose_apply, of_apply, hr]
  rcases t with t | t
  · simp [lastFirst, ← he, Matrix.mul_apply, ← hK, mul_comm]
  · simp [lastFirst, ← he, Matrix.mul_apply, mul_comm]

/-! ### Frames of the surface -/

/-- A change of the normals multiplies the determinant of a frame. -/
theorem det_frame_mul (hn : n + 6 = 6 * g) (T : Matrix (Slot g) (Fin n) ℝ)
    (J N : Matrix (Slot g) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (frame hn T J (N * X)).det = (frame hn T J N).det * X.det := by
  have h : frame hn T J (N * X) = frame hn T J N * (fromBlocks 1 0 0 (fromBlocks 1 0 0 X)).submatrix
      (frameColumns hn).symm (frameColumns hn).symm := by
    rw [frame, frame, submatrix_mul_equiv]
    congr 1
    simp [fromCols_mul_fromBlocks]
  rw [h, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_one,
    det_one, one_mul, one_mul]

/-- The coordinates of the velocity of conjugation. -/
theorem slotCoords_orbitCocycle (a b : Fin g → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (l : Fin 3) (s : Slot g) :
    slotCoords a b (orbitCocycle ρ l) s = (-orbitDirections (letterTuple a b ρ)) s l := by
  have h := congrFun (coord_tangent_of (letterTuple a b ρ)
    (orbit (letterTuple a b ρ) (Pi.single l 1)) s.1) s.2
  rw [Matrix.neg_apply, orbitDirections, LinearMap.toMatrix'_apply]
  refine Eq.trans ?_ (congrArg Neg.neg h)
  rw [tangent_orbit, ← sum_smul_su2Basis, lift_letterTuple, slotCoords_apply, orbitCocycle,
    ← map_neg, neg_sub]
  simp

/-! ### The sign -/

/-- The map `r` of irreducible loci sends the class of `σ` to that of `ρ`, and its differential
sends the crossed homomorphisms `f p`, a positive frame for the basis `c`, to the crossed
homomorphisms `F p`.  The columns of `K` are the coordinates of the velocities of conjugation. -/
structure IsFramePair [HasTraceCharts G k] [HasTraceCharts Γ n] (c : Fin g → G)
    (r : irreducibleLocus G → irreducibleLocus Γ) {σ : G →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : RepSpace.mk σ ∈ irreducibleLocus G) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) (f : Fin g × Fin 3 → G → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Fin g × Fin 3 → Γ → Matrix (Fin 2) (Fin 2) ℂ) (K : Matrix (Fin g × Fin 3) (Fin 3) ℝ) :
    Prop where
  /-- The class of `σ` is sent to that of `ρ`. -/
  map_eq : r ⟨RepSpace.mk σ, hσ⟩ = ⟨RepSpace.mk ρ, hρ⟩
  /-- The members of the frame are crossed homomorphisms. -/
  mem : ∀ p, f p ∈ cocycles σ
  /-- Their images are crossed homomorphisms. -/
  mem_image : ∀ p, F p ∈ cocycles ρ
  /-- The differential of `r` on the frame. -/
  mfderiv_eq : ∀ p, mfderiv (𝓡 k) (𝓡 n) r ⟨RepSpace.mk σ, hσ⟩ (tangentOfCocycle hσ (f p)) =
    tangentOfCocycle (n := n) hρ (F p)
  /-- The velocities of conjugation at `σ`. -/
  orbit_eq : ∀ l, ∑ p, K p l • f p = orbitCocycle σ l
  /-- The velocities of conjugation at `ρ`. -/
  orbit_image_eq : ∀ l, ∑ p, K p l • F p = orbitCocycle ρ l
  /-- The frame is positive. -/
  det_pos : 0 < (Matrix.of fun s p => sideCoords c (f p) s).det

/-- The signs of the factors of the determinant at a meeting. -/
theorem sign_mul_sign_frame {e A₁ A₂ w₁ w₂ p f q c m : ℝ} (he : e * e = 1) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hcq : 0 < c * q)
    (h : m * (w₁ * w₂) = p * (f * q)) :
    SignType.sign (e * (A₁ * w₁)) * SignType.sign (e * (A₂ * w₂)) *
      (SignType.sign p * SignType.sign (f * c ^ 3)) = SignType.sign m := by
  have hc : c ≠ 0 := left_ne_zero_of_mul hcq.ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hcq.ne'
  have key : e * (A₁ * w₁) * (e * (A₂ * w₂)) * (p * (f * c ^ 3)) * q ^ 2 =
      A₁ * A₂ * (w₁ * w₂) ^ 2 * (c ^ 2 * (c * q)) * m := by
    linear_combination (A₁ * A₂ * w₁ * w₂ * c ^ 3 * p * f * q ^ 2) * he -
      (A₁ * A₂ * w₁ * w₂ * c ^ 3 * q) * h
  have h1 := congrArg SignType.sign key
  rw [sign_mul, sign_mul (_ * _) m, sign_pos (show 0 < q ^ 2 by positivity),
    sign_pos (show 0 < A₁ * A₂ * (w₁ * w₂) ^ 2 * (c ^ 2 * (c * q)) by positivity), mul_one,
    one_mul] at h1
  simpa only [sign_mul, mul_assoc] using h1

/-- **The sign of an irreducible meeting.**  At a common point of two maps into the irreducible
locus of a surface group the sign of the intersection is that of the determinant of the matrix with
the rows `D₁, D₂, N` and `P₁, -P₂, 0`, where `D₁`, `D₂` are the differentials in positive frames,
`N` any three normals and `P₁`, `P₂` any three conditions whose determinants, on the relator and on
the velocities of conjugation, have the same sign. -/
theorem intersectionSign_eq_sign_det [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
    [HasTraceCharts Γ (6 * g - 6)] {c₁ : FreeGroupBasis (Fin g) G₁} {c₂ : FreeGroupBasis (Fin g) G₂}
    {a b : Fin g → Γ} {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    {σ₁ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {hσ₁ : RepSpace.mk σ₁ ∈ irreducibleLocus G₁}
    {σ₂ : G₂ →* specialUnitaryGroup (Fin 2) ℂ} {hσ₂ : RepSpace.mk σ₂ ∈ irreducibleLocus G₂}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ}
    {f₁ F₁ K₁ f₂ F₂ K₂}
    (h₁ : IsFramePair (k := 3 * g - 3) (n := 6 * g - 6) c₁ r₁ hσ₁ hρ f₁ F₁ K₁)
    (h₂ : IsFramePair (k := 3 * g - 3) (n := 6 * g - 6) c₂ r₂ hσ₂ hρ f₂ F₂ K₂)
    (N : Matrix (Slot g) (Fin 3) ℝ) (P₁ P₂ : Matrix (Fin 3) (Fin g × Fin 3) ℝ)
    (hpos : 0 < (relatorMatrix (letterTuple a b ρ) * N).det * (P₁ * K₁ + P₂ * K₂).det) :
    Manifold.intersectionSign o₁ o₂ oS r₁ r₂ ⟨RepSpace.mk σ₁, hσ₁⟩ ⟨RepSpace.mk σ₂, hσ₂⟩ =
      SignType.sign (meetingMatrix (Matrix.of fun s p => slotCoords a b (F₁ p) s)
        (Matrix.of fun s p => slotCoords a b (F₂ p) s) N P₁ P₂).det := by
  have hg : 2 ≤ g := by
    by_contra! hg
    exact not_isIrreducible_of_basis_le_one c₁ (by omega) σ₁ (mk_mem_irreducibleLocus_iff.1 hσ₁)
  have hk : 3 * g - 3 + 3 = 3 * g := by omega
  have hkn : 3 * g - 3 + (3 * g - 3) = 6 * g - 6 := by omega
  have hn : 6 * g - 6 + 6 = 6 * g := by omega
  have h0 : 3 + (3 * g - 3 + 0 * 3) = g * 3 := by omega
  have hG₁ := hasTangentCharts_of_freeGroupBasis c₁
  have hG₂ := hasTangentCharts_of_freeGroupBasis c₂
  have hΓ := hoS.1.hasTangentCharts
  -- frames of the two loci, as combinations of the given frames
  obtain ⟨u₁, hu₁, ht₁⟩ := exists_traceTangentDet_ne_zero hG₁ hσ₁
  obtain ⟨u₂, hu₂, ht₂⟩ := exists_traceTangentDet_ne_zero hG₂ hσ₂
  choose V₁ hV₁ using fun j => exists_eq_sum_smul c₁ h₁.mem h₁.det_pos.ne' (hu₁ j)
  choose V₂ hV₂ using fun j => exists_eq_sum_smul c₂ h₂.mem h₂.det_pos.ne' (hu₂ j)
  have hd₁ := freeFrameDet_sum_smul h0 hk (c := c₁) (Matrix.of fun p j => V₁ j p) h₁.orbit_eq
  have hd₂ := freeFrameDet_sum_smul h0 hk (c := c₂) (Matrix.of fun p j => V₂ j p) h₂.orbit_eq
  obtain rfl : u₁ = fun j => ∑ p, V₁ j p • f₁ p := funext hV₁
  obtain rfl : u₂ = fun j => ∑ p, V₂ j p • f₂ p := funext hV₂
  have hne : ∀ {x y z : SignType}, x * x = 1 → y ≠ 0 → x * y = z → z ≠ 0 := by decide
  have hL₁ := locusSign_presentation hG₁ c₁ h0 ho₁ hσ₁ hu₁
  have hL₂ := locusSign_presentation hG₂ c₂ h0 ho₂ hσ₂ hu₂
  have hw₁ := sign_ne_zero.1 (hne (locusSign_mul_self o₁ _) (sign_ne_zero.2 ht₁) hL₁)
  have hw₂ := sign_ne_zero.1 (hne (locusSign_mul_self o₂ _) (sign_ne_zero.2 ht₂) hL₂)
  simp only [of_apply] at hd₁ hd₂
  rw [hd₁] at hL₁ hw₁
  rw [hd₂] at hL₂ hw₂
  -- the frame of the surface
  set c := (relatorMatrix (letterTuple a b ρ) * N).det with hc
  have hN : 0 < (relatorMatrix (letterTuple a b ρ) *
      (N * (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)))).det := by
    rw [← Matrix.mul_assoc, det_mul, det_smul, det_one, mul_one, Fintype.card_fin]
    nlinarith [pow_pos (mul_self_pos.2 (left_ne_zero_of_mul hpos.ne')) 2]
  set E := finSumFinEquiv.trans (finCongr hkn) with hE
  set F : Fin (6 * g - 6) → Γ → Matrix (Fin 2) (Fin 2) ℂ :=
    Sum.elim (fun j => ∑ p, V₁ j p • F₁ p) (fun j => ∑ p, V₂ j p • F₂ p) ∘ E.symm with hF
  have hFc : ∀ j, F j ∈ cocycles ρ := fun j => by
    obtain ⟨j, rfl⟩ := E.surjective j
    rw [hF, Function.comp_apply, E.symm_apply_apply]
    rcases j with j | j
    exacts [Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (h₁.mem_image p),
      Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (h₂.mem_image p)]
  -- its determinant
  have hJ₁ : (Matrix.of fun s p => slotCoords a b (F₁ p) s) * K₁ =
      -orbitDirections (letterTuple a b ρ) := by
    ext s l
    rw [← slotCoords_orbitCocycle, ← h₁.orbit_image_eq l]
    simp [Matrix.mul_apply, mul_comm]
  have hJ₂ : (Matrix.of fun s p => slotCoords a b (F₂ p) s) * K₂ =
      -orbitDirections (letterTuple a b ρ) := by
    ext s l
    rw [← slotCoords_orbitCocycle, ← h₂.orbit_image_eq l]
    simp [Matrix.mul_apply, mul_comm]
  have hT : (Matrix.of fun s j => slotCoords a b (F j) s) =
      (fromCols ((Matrix.of fun s p => slotCoords a b (F₁ p) s) * Matrix.of fun p j => V₁ j p)
        ((Matrix.of fun s p => slotCoords a b (F₂ p) s) * Matrix.of fun p j => V₂ j p)).submatrix
          id E.symm := by
    ext s j
    obtain ⟨j, rfl⟩ := E.surjective j
    rw [of_apply, submatrix_apply, hF, Function.comp_apply, E.symm_apply_apply]
    rcases j with j | j <;> simp [Matrix.mul_apply, mul_comm]
  have hdet := det_meetingMatrix hn hkn hk N P₁ P₂ (Matrix.of fun p j => V₁ j p)
    (Matrix.of fun p j => V₂ j p) (hJ₁.trans hJ₂.symm)
  rw [← hE, ← hT, hJ₁] at hdet
  have h := sign_mul_sign_frame (e := ((Equiv.Perm.sign (lastFirst hk) : ℤ) : ℝ)) (by
    exact_mod_cast Int.units_coe_mul_self _) h₁.det_pos h₂.det_pos
    (right_ne_zero_of_mul (right_ne_zero_of_mul hw₁))
    (right_ne_zero_of_mul (right_ne_zero_of_mul hw₂)) hpos hdet
  rw [sign_pow, Left.sign_neg, sign_one] at h
  rw [intersectionSign_eq_sign hkn o₁ o₂ oS hσ₁ hσ₂ hρ h₁.map_eq h₂.map_eq
    (GA := fun j => ∑ p, V₁ j p • F₁ p) (GB := fun j => ∑ p, V₂ j p • F₂ p)
    (fun j => by simp only [map_sum, map_smul, h₁.mfderiv_eq]; rfl)
    (fun j => by simp only [map_sum, map_smul, h₂.mfderiv_eq]; rfl) ht₁ ht₂,
    ← hE, ← hF, locusSign_symplectic hΓ hn hoS hρ hFc hN, det_frame_mul, hL₁, hL₂, det_smul,
    det_one, mul_one, Fintype.card_fin, h]

end ComparisonTheorems.Walker

end
