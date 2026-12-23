/-
The vectors normal to the moved representations of a handlebody, at abelian representations.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Walker.Passage.Reducible
import Canon.Lemmas.Walker.Stability.Pairs

/-!
# Normal vectors of families of representations of a free group

Let `f t` be a smooth family of maps from `Hom(G, SU(2))` to `Hom(Γ, SU(2))`, for a free group `G`,
that commute with conjugation.  At the abelian representation of a character `η` of `G` the
derivative of `f t` maps the velocities without diagonal part, a complex vector space, to normal
vectors, by a complex linear map which depends continuously on `t` and `η`.  If `f t` has a smooth
left inverse, this map is injective and its image consists of all normal vectors of the image of
`f t`.

This applies to the representations of the surface group `Γ` that come from the group `G` of a
handlebody and are moved by isotopies of `Hom(Γ, SU(2))` compatible with the stratification.

## Main statements

* `ComparisonTheorems.Walker.exists_normalMap_of_family`: the case of a family of maps `f t`.
* `ComparisonTheorems.Walker.exists_normalMap_moved`: the case of moved restrictions.
* `ComparisonTheorems.Walker.exists_normalMap`: one isotopy.
-/

open Matrix SU2Rep Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {T ι F Γ G : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype ι] [Group F]
  [Group Γ] [Group G]

/-- The matrix entries of the values of a representation of a free group are smooth functions of
those of its values on a finite basis. -/
theorem exists_contDiff_basis (x : FreeGroupBasis ι G) (γ : G) :
    ∃ W : (ι → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ W ∧
      ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
        W (fun i p q => (σ (x i)).1 p q) = fun p q => (σ γ).1 p q := by
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift (x.repr γ)
  refine ⟨W, hW, fun σ => ?_⟩
  have h : FreeGroup.lift (fun i => σ (x i)) = σ.comp x.repr.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]
      rfl
  rw [hWu fun i => σ (x i), h]
  simp

/-- A curve of representations of a free group has a velocity if its values on a basis have
derivatives. -/
theorem exists_hasVelocity_of_basis (x : FreeGroupBasis ι G)
    {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ} {D : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i p q, HasDerivAt (fun t => (σ t (x i)).1 p q) (D i p q) 0) :
    ∃ Y, HasVelocity σ Y := by
  have hd : ∀ γ p q, DifferentiableAt ℝ (fun t => (σ t γ).1 p q) 0 := fun γ p q => by
    obtain ⟨W, hW, hWσ⟩ := exists_contDiff_basis x γ
    have h1 : DifferentiableAt ℝ (fun t : ℝ => fun i p q => (σ t (x i)).1 p q) 0 :=
      differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun p =>
        differentiableAt_pi.2 fun q => (h i p q).differentiableAt
    have h2 := ((hW.differentiable (by simp)).differentiableAt
      (x := fun i p q => (σ 0 (x i)).1 p q)).comp (0 : ℝ) h1
    have h3 := differentiableAt_pi.1 (differentiableAt_pi.1 h2 p) q
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      (congrFun (congrFun (hWσ (σ t)) p) q).symm)
  exact ⟨_, hasVelocity_of_hasDerivAt (D := fun γ => of fun p q => deriv _ 0) fun γ p q =>
    (hd γ p q).hasDerivAt⟩

/-- Through every representation of a free group there is a curve with given velocities in `su(2)`
on a basis. -/
theorem exists_hasVelocity_basis (x : FreeGroupBasis ι G) (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ)
    {Z : ι → Matrix (Fin 2) (Fin 2) ℂ} (hZ : ∀ i, Z i ∈ su2) :
    ∃ σ Y, σ 0 = σ₀ ∧ HasVelocity σ Y ∧ ∀ i, Y (x i) = Z i := by
  let σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ := fun t =>
    x.lift fun i => su2Curve (su2Coord (Z i)) t * σ₀ (x i)
  have hσ : ∀ t i, σ t (x i) = su2Curve (su2Coord (Z i)) t * σ₀ (x i) := fun t i => by simp [σ]
  have h0 : σ 0 = σ₀ := x.ext_hom _ _ fun i => by rw [hσ, su2Curve_zero, one_mul]
  have hd : ∀ i p q, HasDerivAt (fun t => (σ t (x i)).1 p q) ((Z i * (σ₀ (x i)).1) p q) 0 :=
    fun i p q => by
      have h1 := hasDerivAt_mul_apply (h := fun _ => σ₀ (x i)) (E := 0)
        (hasDerivAt_su2Curve (su2Coord (Z i))) (fun p q => by simpa using hasDerivAt_const _ _) p q
      rw [su2Mat_su2Coord (hZ i), mul_zero, add_zero] at h1
      simpa only [hσ] using h1
  obtain ⟨Y, hY⟩ := exists_hasVelocity_of_basis x hd
  refine ⟨σ, Y, h0, hY, fun i => ?_⟩
  have h1 : Y (x i) * (σ₀ (x i)).1 = Z i * (σ₀ (x i)).1 := by
    ext p q
    have := (hY.hasDerivAt (x i) p q).unique (hd i p q)
    rwa [h0] at this
  have h2 := congrArg (fun A => A * (σ₀ (x i))⁻¹.1) h1
  simpa only [mul_assoc, coe_mul_coe_inv, mul_one] using h2

omit [Fintype ι] in
/-- The matrix entries of an abelian representation of a free group depend continuously on the
values of the character on a basis. -/
theorem continuous_abelianRep_lift (x : FreeGroupBasis ι G) (i : ι) (p q : Fin 2) :
    Continuous fun u : ι → Circle => (abelianRep (x.lift u) (x i)).1 p q := by
  have h1 : ∀ u : ι → Circle, (abelianRep (x.lift u) (x i)).1 p q =
      diagonal ![(u i : ℂ), ((u i)⁻¹ : Circle)] p q := fun u => by
    rw [← Gauge.coe_torusSU2]
    simp [abelianRep]
  simp only [h1]
  have hi := continuous_apply (A := fun _ : ι => Circle) i
  fin_cases p <;> fin_cases q
  · exact continuous_subtype_val.comp hi
  · exact continuous_const
  · exact continuous_const
  · exact continuous_subtype_val.comp hi.inv

variable {f : T → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The velocities of the images of curves of representations of a free group under a smooth family
of maps, at an abelian representation, are a linear function of the velocity on a basis, continuous
in the parameter and in the character. -/
theorem exists_velocityMap_basis
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (x : FreeGroupBasis ι G) :
    ∃ M : T → (G →* Circle) → (ι → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Γ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t η σ Y, σ 0 = abelianRep η → HasVelocity σ Y →
        HasVelocity (fun s => f t (σ s)) (M t η fun i => Y (x i))) ∧
      ∀ Z γ, Continuous fun a : T × (ι → Circle) => M a.1 (x.lift a.2) Z γ := by
  choose k δ H hH hHf using hf
  choose V hV hVσ using fun γ i => exists_contDiff_basis x (δ γ i)
  let W : Γ → T × (ι → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ :=
    fun γ z => H γ (z.1, fun i => V γ i z.2)
  have hW : ∀ γ, ContDiff ℝ ∞ (W γ) := fun γ =>
    (hH γ).comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => (hV γ i).comp contDiff_snd))
  have hWf : ∀ γ t σ, W γ (t, fun i p q => (σ (x i)).1 p q) = fun p q => (f t σ γ).1 p q :=
    fun γ t σ => by
      rw [← hHf]
      simp only [W, hVσ]
  let e : (G →* Circle) → ι → Fin 2 → Fin 2 → ℂ := fun η i p q => (abelianRep η (x i)).1 p q
  let d : (G →* Circle) → (ι → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ι → Fin 2 → Fin 2 → ℂ := fun η =>
    { toFun := fun Z i p q => (Z i * (abelianRep η (x i)).1) p q
      map_add' := fun Z Z' => by funext i p q; simp [add_mul]
      map_smul' := fun c Z => by funext i p q; simp }
  let m : T → (G →* Circle) → Γ → (ι → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Fin 2 → Fin 2 → ℂ :=
    fun t η γ => (fderiv ℝ (W γ) (t, e η)).toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ d η
  refine ⟨fun t η => LinearMap.pi fun γ => (LinearMap.mulRight ℝ (f t (abelianRep η) γ)⁻¹.1) ∘ₗ
    (Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ m t η γ, fun t η σ Y h0 hY => ?_, fun Z γ => ?_⟩
  · have h1 : HasDerivAt (fun s => (t, fun i p q => (σ s (x i)).1 p q))
        ((0 : T), d η fun i => Y (x i)) 0 := by
      refine (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun p =>
        hasDerivAt_pi.2 fun q => ?_)
      have := hY.hasDerivAt (x i) p q
      rwa [h0] at this
    have h2 := hasVelocity_of_hasDerivAt (ρ := fun s => f t (σ s))
      (D := fun γ => of (m t η γ fun i => Y (x i))) fun γ p q => by
        have h3 := ((hW γ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        simp only [Function.comp_def, hWf, h0] at h3
        exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 p) q
    rw [h0] at h2
    exact h2
  · have he : Continuous fun a : T × (ι → Circle) => (a.1, e (x.lift a.2)) :=
      continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun p => continuous_pi fun r =>
        (continuous_abelianRep_lift x i p r).comp continuous_snd)
    have hd : Continuous fun a : T × (ι → Circle) => ((0 : T), d (x.lift a.2) Z) := by
      refine continuous_const.prodMk (continuous_pi fun i => continuous_pi fun p =>
        continuous_pi fun r => ?_)
      change Continuous fun q : T × (ι → Circle) =>
        ∑ k, Z i p k * (abelianRep (x.lift q.2) (x i)).1 k r
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((continuous_abelianRep_lift x i k r).comp continuous_snd)
    have h1 : Continuous fun a : T × (ι → Circle) => m a.1 (x.lift a.2) γ Z :=
      (((hW γ).continuous_fderiv (by simp)).comp he).clm_apply hd
    have h2 : Continuous fun a : T × (ι → Circle) => (f a.1 (abelianRep (x.lift a.2)) γ).1 := by
      have h3 := (hW γ).continuous.comp he
      simp only [Function.comp_def, e, hWf] at h3
      exact h3
    exact Continuous.matrix_mul h1 h2.star

/-- Conjugation by a diagonal matrix multiplies the upper right entry of a matrix of `su(2)`. -/
theorem torusSU2_mul_su2Mat_mul_inv (v : Circle) (r : ℝ) (z : ℂ) :
    (Gauge.torusSU2 v).1 * su2Mat r z.re z.im * (Gauge.torusSU2 v)⁻¹.1 =
      su2Mat r ((v : ℂ) ^ 2 * z).re ((v : ℂ) ^ 2 * z).im := by
  have h1 : ∀ w : ℂ, su2Mat r w.re w.im = !![r * Complex.I, w; -conj w, -(r * Complex.I)] :=
    fun w => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mat, Complex.ext_iff]
  have h2 : (Gauge.torusSU2 v)⁻¹.1 = diagonal ![((v⁻¹ : Circle) : ℂ), ((v⁻¹⁻¹ : Circle) : ℂ)] := by
    rw [← map_inv, Gauge.coe_torusSU2]
  have h3 : conj (v : ℂ) = (v : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have h4 : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
  rw [h1, h1, h2, Gauge.coe_torusSU2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h3] <;> field_simp

/-- Every element of the circle is a square. -/
theorem exists_circle_sq (u : Circle) : ∃ v : Circle, v ^ 2 = u := by
  refine ⟨Circle.exp (Complex.arg u / 2), ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  simp [mul_div_cancel₀]

/-- The matrices of `su(2)` without diagonal part, as a real linear function of their upper right
entries. -/
def normalVelocity : (ι → ℂ) →ₗ[ℝ] ι → Matrix (Fin 2) (Fin 2) ℂ where
  toFun z i := su2Mat 0 (z i).re (z i).im
  map_add' z w := by
    funext i
    ext p q
    fin_cases p <;> fin_cases q <;> simp [su2Mat, Complex.ext_iff, add_comm]
  map_smul' c z := by
    funext i
    change su2Mat 0 (c • z i).re (c • z i).im = c • su2Mat 0 (z i).re (z i).im
    rw [smul_su2Mat]
    simp

/-- **The normal part of the derivative of a family of maps.**  For a smooth family of maps `f t`
that commute with conjugation, the upper right entries of the velocity of the image of a curve,
which starts at the abelian representation of `η`, are a complex linear function `N t η` of those of
the velocity of the curve on a basis, continuous in `t` and `η`.  If `f t` has a smooth left
inverse, `N t η` is injective and its image consists of the normal vectors of the image of `f t`. -/
theorem exists_normalMap_of_family
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hfc : ∀ t k σ, f t (SU2Rep.conj k σ) = SU2Rep.conj k (f t σ)) (x : FreeGroupBasis ι G) :
    ∃ N : T → (G →* Circle) → (ι → ℂ) →ₗ[ℂ] Γ → ℂ,
      (∀ t η σ Y X, σ 0 = abelianRep η → HasVelocity σ Y → HasVelocity (fun s => f t (σ s)) X →
        ∀ γ, X γ 0 1 = N t η (fun i => Y (x i) 0 1) γ) ∧
      (∀ z γ, Continuous fun a : T × (ι → Circle) => N a.1 (x.lift a.2) z γ) ∧
      ∀ t, (∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
          (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
          ∀ σ, L (fun l p q => (f t σ (δ l)).1 p q) = fun p q => (σ (x i)).1 p q) →
        ∀ η, Function.Injective (N t η) ∧ ∀ χ, f t (abelianRep η) = abelianRep χ →
          normalVectors (range (f t)) χ = range (N t η) := by
  obtain ⟨M, hM, hMc⟩ := exists_velocityMap_basis hf x
  have hconj : ∀ t η (Z : ι → Matrix (Fin 2) (Fin 2) ℂ), (∀ i, Z i ∈ su2) → ∀ (v : Circle) γ,
      M t η (fun i => (Gauge.torusSU2 v).1 * Z i * (Gauge.torusSU2 v)⁻¹.1) γ =
        (Gauge.torusSU2 v).1 * M t η Z γ * (Gauge.torusSU2 v)⁻¹.1 := by
    intro t η Z hZ v γ
    obtain ⟨σ, Y, h0, hY, hYZ⟩ := exists_hasVelocity_basis x (abelianRep η) hZ
    set k := Gauge.torusSU2 v with hk
    have h1 : SU2Rep.conj k (σ 0) = abelianRep η := by
      rw [h0]
      ext1 γ
      change k * Gauge.torusSU2 (η γ) * k⁻¹ = Gauge.torusSU2 (η γ)
      rw [hk, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    have h2 := hM t η _ _ h1 (hY.conj k)
    have h3 := (hM t η σ Y h0 hY).conj k
    simp only [hfc, hYZ] at h2 h3
    exact congrFun (h2.unique h3) γ
  have hupper : ∀ (v : Circle) (A : Matrix (Fin 2) (Fin 2) ℂ),
      ((Gauge.torusSU2 v).1 * A * (Gauge.torusSU2 v)⁻¹.1) 0 1 = (v : ℂ) ^ 2 * A 0 1 := fun v A => by
    have h5 := (conj_apply_of_diag (A := Gauge.torusSU2 v) (by simp [Gauge.coe_torusSU2]) A).1
    rw [h5]
    simp [Gauge.coe_torusSU2]
  obtain ⟨ν, hν⟩ : ∃ v : Circle, (v : ℂ) ^ 2 = -1 := by
    obtain ⟨v, hv⟩ := exists_circle_sq (Circle.exp Real.pi)
    exact ⟨v, by rw [← Circle.coe_pow, hv]; simp⟩
  -- velocities by diagonal matrices have no normal part, as the torus fixes them
  have hdiag : ∀ t η (r : ι → ℝ) γ, M t η (fun i => su2Mat (r i) 0 0) γ 0 1 = 0 := by
    intro t η r γ
    have h1 := hconj t η (fun i => su2Mat (r i) 0 0) (fun i => su2Mat_mem _ _ _) ν γ
    have h2 : ∀ i, (Gauge.torusSU2 ν).1 * su2Mat (r i) 0 0 * (Gauge.torusSU2 ν)⁻¹.1 =
        su2Mat (r i) 0 0 := fun i => by
      simpa using torusSU2_mul_su2Mat_mul_inv ν (r i) 0
    simp only [h2] at h1
    have h3 := congrFun (congrFun h1 0) 1
    rw [hupper, hν] at h3
    linear_combination h3 / 2
  -- the velocities without diagonal part are a complex vector space
  have hI : ∀ t η z γ, M t η (normalVelocity (Complex.I • z)) γ 0 1 =
      Complex.I * M t η (normalVelocity z) γ 0 1 := by
    intro t η z γ
    obtain ⟨v, hv⟩ := exists_circle_sq (Circle.exp (Real.pi / 2))
    have hv' : (v : ℂ) ^ 2 = Complex.I := by
      rw [← Circle.coe_pow, hv]
      simp
    rw [← hv', ← hupper, ← hconj t η (normalVelocity z) (fun i => su2Mat_mem _ _ _) v γ]
    refine congrArg (fun Z => M t η Z γ 0 1) (funext fun i => ?_)
    exact (torusSU2_mul_su2Mat_mul_inv v 0 (z i)).symm
  have hsmul : ∀ t η (c : ℂ) z γ, M t η (normalVelocity (c • z)) γ 0 1 =
      c * M t η (normalVelocity z) γ 0 1 := by
    intro t η c z γ
    have h1 : c • z = c.re • z + c.im • (Complex.I • z) := by
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
      linear_combination -z i * Complex.re_add_im c
    rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      hI]
    linear_combination M t η (normalVelocity z) γ 0 1 * Complex.re_add_im c
  let N : T → (G →* Circle) → (ι → ℂ) →ₗ[ℂ] Γ → ℂ := fun t η =>
    { toFun := fun z γ => M t η (normalVelocity z) γ 0 1
      map_add' := fun z w => by
        funext γ
        rw [map_add, map_add]
        rfl
      map_smul' := fun c z => funext fun γ => hsmul t η c z γ }
  have hvel : ∀ t η σ Y X, σ 0 = abelianRep η → HasVelocity σ Y →
      HasVelocity (fun s => f t (σ s)) X → ∀ γ, X γ 0 1 = N t η (fun i => Y (x i) 0 1) γ := by
    intro t η σ Y X h0 hY hX γ
    have hsum : (fun i => Y (x i)) = normalVelocity (fun i => Y (x i) 0 1) +
        fun i => su2Mat (Y (x i) 0 0).im 0 0 := by
      funext i
      conv_lhs => rw [eq_su2Mat_of_mem (hY.mem_su2 (x i))]
      ext p q
      fin_cases p <;> fin_cases q <;> simp [normalVelocity, su2Mat]
    rw [hX.unique (hM t η σ Y h0 hY), hsum, map_add, Pi.add_apply, Matrix.add_apply, hdiag,
      add_zero]
    rfl
  refine ⟨N, hvel, fun z γ => continuous_pi_iff.1 (continuous_pi_iff.1 (hMc _ _) 0) 1,
    fun t hl η => ?_⟩
  choose k δ L hL hLf using hl
  have hleft : ∀ (σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ) X,
      HasVelocity (fun s => f t (σ s)) X → ∀ i, HasDerivAt (fun s p q => (σ s (x i)).1 p q)
        (fderiv ℝ (L i) (fun l p q => (f t (σ 0) (δ i l)).1 p q)
          fun l p q => (X (δ i l) * (f t (σ 0) (δ i l)).1) p q) 0 := fun σ X hX i => by
    have h1 : HasDerivAt (fun s l p q => (f t (σ s) (δ i l)).1 p q)
        (fun l p q => (X (δ i l) * (f t (σ 0) (δ i l)).1) p q) 0 :=
      hasDerivAt_pi.2 fun l => hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun q =>
        hX.hasDerivAt (δ i l) p q
    have h2 := ((hL i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa only [Function.comp_def, hLf] using h2
  refine ⟨?_, fun χ hχ => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨σ, Y, h0, hY, hYZ⟩ := exists_hasVelocity_basis x (abelianRep η)
      (Z := normalVelocity z) fun i => su2Mat_mem _ _ _
    have hX := hM t η σ Y h0 hY
    rw [funext hYZ] at hX
    have h1 : ∀ γ, M t η (normalVelocity z) γ = 0 := fun γ => by
      have h2 : M t η (normalVelocity z) γ 0 1 = 0 := congrFun hz γ
      have h3 := hconj t η (normalVelocity z) (fun i => su2Mat_mem _ _ _) ν γ
      have h4 : (fun i => (Gauge.torusSU2 ν).1 * normalVelocity z i * (Gauge.torusSU2 ν)⁻¹.1) =
          -normalVelocity z := by
        rw [← map_neg]
        funext i
        refine (torusSU2_mul_su2Mat_mul_inv ν 0 (z i)).trans ?_
        rw [hν, neg_one_mul]
        rfl
      have h5 := eq_su2Mat_of_mem (hX.mem_su2 γ)
      rw [h2, Complex.zero_re, Complex.zero_im] at h5
      have h6 := torusSU2_mul_su2Mat_mul_inv ν (M t η (normalVelocity z) γ 0 0).im 0
      rw [mul_zero, Complex.zero_re, Complex.zero_im, ← h5] at h6
      rw [h4, map_neg, Pi.neg_apply, h6] at h3
      ext p q
      have h7 := congrFun (congrFun h3 p) q
      rw [Matrix.neg_apply] at h7
      rw [Matrix.zero_apply]
      linear_combination -h7 / 2
    funext i
    have h4 := hleft σ _ hX i
    simp only [h1, zero_mul] at h4
    have h5 : Y (x i) * (σ 0 (x i)).1 = 0 := by
      ext p q
      have h6 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 p) q
      rw [(hY.hasDerivAt (x i) p q).unique h6]
      have h7 : (fun l p q => (0 : Matrix (Fin 2) (Fin 2) ℂ) p q) =
          (0 : Fin (k i) → Fin 2 → Fin 2 → ℂ) := rfl
      rw [h7, map_zero]
      rfl
    have h8 : Y (x i) = 0 := by
      have := congrArg (fun A => A * (σ 0 (x i))⁻¹.1) h5
      simpa only [mul_assoc, coe_mul_coe_inv, mul_one, zero_mul] using this
    have h9 := congrFun (congrFun ((hYZ i).symm.trans h8) 0) 1
    simpa [normalVelocity, su2Mat, Complex.re_add_im] using h9
  · ext w
    constructor
    · rintro ⟨ρ, X, hρ, h0, hX, hw⟩
      choose σ hσ using hρ
      obtain rfl : (fun s => f t (σ s)) = ρ := funext hσ
      obtain ⟨Y, hY⟩ := exists_hasVelocity_of_basis x (σ := σ) (D := fun i => of _) fun i p q =>
        hasDerivAt_pi.1 (hasDerivAt_pi.1 (hleft σ X hX i) p) q
      have h1 : σ 0 = abelianRep η := x.ext_hom _ _ fun i => by
        have h2 := hLf i (σ 0)
        rw [show f t (σ 0) = f t (abelianRep η) from h0.trans hχ.symm, hLf i (abelianRep η)] at h2
        exact Subtype.ext h2.symm
      exact ⟨fun i => Y (x i) 0 1, funext fun γ => by rw [hw, hvel t η σ Y X h1 hY hX γ]⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨σ, Y, h0, hY, hYZ⟩ := exists_hasVelocity_basis x (abelianRep η)
        (Z := normalVelocity z) fun i => su2Mat_mem _ _ _
      refine ⟨_, _, fun s => ⟨σ s, rfl⟩, ?_, hM t η σ Y h0 hY, fun γ => ?_⟩
      · simp only [h0, hχ]
      · rw [funext hYZ]
        rfl

variable {φ : T → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- **The normal vectors of the moved representations of a free group.**  At the abelian
representation of a character `η` of `G` they are the image of an injective complex linear map
`N t η`, continuous in the parameter `t` of the movement and in `η`. -/
theorem exists_normalMap_moved
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t ρ, F (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (φ t ρ γ).1 p q)
    (hφ' : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧
        ∀ t ρ, F (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => ((φ t).symm ρ γ).1 p q)
    (hc : ∀ t g ρ, φ t (SU2Rep.conj g ρ) = SU2Rep.conj g (φ t ρ))
    (hr : ∀ t ρ, ¬SU2Rep.IsIrreducible ρ → φ t ρ = ρ) {p : F →* Γ} (hp : Function.Surjective p)
    {j : Γ →* G} (hj : Function.Surjective j) (x : FreeGroupBasis ι G) :
    ∃ N : T → (G →* Circle) → (ι → ℂ) →ₗ[ℂ] F → ℂ, (∀ t η, Function.Injective (N t η)) ∧
      (∀ t η, normalVectors (movedRestrictions p j (φ t)) (η.comp (j.comp p)) = range (N t η)) ∧
      ∀ z γ, Continuous fun q : T × (ι → Circle) => N q.1 (x.lift q.2) z γ := by
  obtain ⟨N, -, hNc, hN⟩ := exists_normalMap_of_family (T := T) (f := fun t σ => φ t (σ.comp j))
    (fun γ => by
      obtain ⟨k, δ, H, hH, hHφ⟩ := hφ γ
      exact ⟨k, fun i => j (δ i), H, hH, fun t σ => hHφ t (σ.comp j)⟩)
    (fun t k σ => hc t k (σ.comp j)) x
  have hN' : ∀ t η, Function.Injective (N t η) ∧
      normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => φ t (σ.comp j))
        (η.comp j) = range (N t η) := fun t η => by
    have h1 := hN t (fun i => by
      obtain ⟨γ, hγ⟩ := hj (x i)
      obtain ⟨k, δ, H, hH, hHφ⟩ := hφ' γ
      refine ⟨k, δ, fun z => H (t, z), hH.comp (contDiff_const.prodMk contDiff_id), fun σ => ?_⟩
      refine (hHφ t (φ t (σ.comp j))).trans ?_
      rw [Equiv.symm_apply_apply, ← hγ]
      rfl) η
    refine ⟨h1.1, h1.2 _ (hr t _ (not_isIrreducible_of_diag fun δ => ?_))⟩
    simp [abelianRep, Gauge.coe_torusSU2]
  refine ⟨fun t η => LinearMap.funLeft ℂ ℂ p ∘ₗ N t η, fun t η => ?_, fun t η => ?_, fun z γ => ?_⟩
  · rw [LinearMap.coe_comp]
    exact (LinearMap.funLeft_injective_of_surjective ℂ ℂ p hp).comp (hN' t η).1
  · have h1 : movedRestrictions p j (φ t) = (fun ρ => ρ.comp p) ''
        range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => φ t (σ.comp j) := by
      rw [← range_comp]
      rfl
    rw [h1, ← MonoidHom.comp_assoc, normalVectors_image_comp hp, (hN' t η).2, ← range_comp]
    rfl
  · exact hNc z (p γ)

/-- A continuous function of a parameter and of the values of a character on a basis, composed with
continuous families of parameters and characters. -/
theorem continuous_comp_character {S T ι : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (x : FreeGroupBasis ι G) {h : T → (G →* Circle) → ℂ}
    (hh : Continuous fun q : T × (ι → Circle) => h q.1 (x.lift q.2)) {τ : S → T}
    (hτ : Continuous τ) {η : S → G →* Circle} (hη : ∀ i, Continuous fun s => η s (x i)) :
    Continuous fun s => h (τ s) (η s) := by
  have h1 : ∀ s, x.lift (fun i => η s (x i)) = η s := fun s => x.ext_hom _ _ fun i => by simp
  simpa only [Function.comp_def, h1] using hh.comp (hτ.prodMk (continuous_pi hη))

/-- **The normal vectors of the representations of a free group moved by an isotopy.**  At the
abelian representation of a character `χ` of `G` they are the image of an injective complex linear
map `N s χ`, which is continuous in the time `s` of the isotopy and in `χ`. -/
theorem exists_normalMap {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) {p : F →* Γ} (hp : Function.Surjective p) {j : Γ →* G}
    (hj : Function.Surjective j) (x : FreeGroupBasis ι G) :
    ∃ N : ℝ → (G →* Circle) → (ι → ℂ) →ₗ[ℂ] F → ℂ, (∀ s χ, Function.Injective (N s χ)) ∧
      (∀ s χ, normalVectors (movedRestrictions p j (Φ s)) (χ.comp (j.comp p)) = range (N s χ)) ∧
      ∀ z f, Continuous fun q : ℝ × (ι → Circle) => N q.1 (x.lift q.2) z f :=
  exists_normalMap_moved hΦ.smooth hΦ.smooth_symm hΦ.map_conj (fun t _ => hΦ.map_reducible t) hp hj
    x

end ComparisonTheorems.Walker

end
