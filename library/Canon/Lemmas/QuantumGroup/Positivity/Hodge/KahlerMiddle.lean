/-
The middle calculus of a Kähler atlas and the sign of middle integrals.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Adjoint
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FirstOrder
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerHodgeStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.MiddleSign

/-!
# The middle calculus of a Kähler atlas

In even complex dimension the star `S` of a Kähler form `w` is an involution and the codifferential
is `S d S`, the adjoint of `d` by Stokes' theorem.  Given the commutation of the codifferential
with the product by `w` and that of the Laplacian with `J`, these operators form a middle
calculus, whence the sign of the integral of the square of a closed invariant middle form whose
product with `w` is exact.

* `HodgeRiemann.ChartAtlas.mapField`: a linear map applied at every point.
* `HodgeRiemann.StarField.codiff`: the codifferential.
* `HodgeRiemann.ChartAtlas.IsKahler.integral_mul_self_nonneg_of_identities`: the sign.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace HodgeRiemann

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- A linear map of forms applied at every point. -/
def mapField (A : Form d →ₗ[ℝ] Form d) :
    (ι → (Fin d → ℂ) → Form d) →ₗ[ℝ] (ι → (Fin d → ℂ) → Form d) where
  toFun f σ z := A (f σ z)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' r f := funext fun σ => funext fun z => A.map_smul r (f σ z)

omit [Fintype ι] in
theorem mapField_apply (A : Form d →ₗ[ℝ] Form d) (f : ι → (Fin d → ℂ) → Form d) (σ : ι)
    (z : Fin d → ℂ) : mapField (ι := ι) A f σ z = A (f σ z) :=
  rfl

theorem mapField_J_mem_globalGr {k : ℕ} {f : ι → (Fin d → ℂ) → Form d} (hf : f ∈ X.globalGr k) :
    mapField (Form.J d).toLinearMap f ∈ X.globalGr k :=
  ⟨⟨fun σ => (LinearMap.toContinuousLinearMap (Form.J d).toLinearMap).contDiff.comp (hf.1.1 σ),
    fun σ τ z hz => by
      simp only [mapField_apply, AlgHom.toLinearMap_apply]
      rw [← X.J_pullback_trans hz, hf.1.2 σ τ z hz]⟩,
    fun σ z => Form.pullback_mem_gr _ (hf.2 σ z)⟩

theorem mapField_Jinv_mem_globalGr {k : ℕ} {f : ι → (Fin d → ℂ) → Form d}
    (hf : f ∈ X.globalGr k) : mapField (Form.Jinv d).toLinearMap f ∈ X.globalGr k :=
  ⟨⟨fun σ => (LinearMap.toContinuousLinearMap (Form.Jinv d).toLinearMap).contDiff.comp (hf.1.1 σ),
    fun σ τ z hz => by
      simp only [mapField_apply, AlgHom.toLinearMap_apply]
      have h := X.J_pullback_trans hz (Form.Jinv d (f τ (X.trans σ τ z)))
      rw [Form.J_Jinv, hf.1.2 σ τ z hz] at h
      exact (Form.Jinv_J _).symm.trans (congrArg (Form.Jinv d) h)⟩,
    fun σ z => Form.pullback_mem_gr _ (hf.2 σ z)⟩

end ChartAtlas

namespace StarField

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (P : StarField X)

/-- The codifferential of an even dimension: the exterior derivative between two stars. -/
def codiff (f : ι → (Fin d → ℂ) → Form d) : ι → (Fin d → ℂ) → Form d :=
  P.starMap (ChartAtlas.extD (P.starMap f))

theorem starMap_starMap (hd : Even d) (f : ι → (Fin d → ℂ) → Form d) :
    P.starMap (P.starMap f) = f := by
  funext σ z
  rw [starMap_apply, starMap_apply, P.star_star, hd.neg_one_pow, one_smul]

theorem codiff_mem_globalGr {j l : ℕ} (h : j + 1 = l) (hl : l ≤ 2 * d)
    {f : ι → (Fin d → ℂ) → Form d} (hf : f ∈ X.globalGr l) : P.codiff f ∈ X.globalGr j := by
  have h1 := P.toHodgeStar.star_mem l f hf
  have h2 := ChartAtlas.extD_mem_globalGr (l := 2 * d - j) (by omega) h1
  have h3 := P.toHodgeStar.star_mem _ _ h2
  rwa [show 2 * d - (2 * d - j) = j by omega] at h3

/-- The codifferential between the spaces of their degrees. -/
def codiffSmooth {j l : ℕ} (h : j + 1 = l) (hl : l ≤ 2 * d) :
    P.toHodgeStar.Smooth l →ₗ[ℝ] P.toHodgeStar.Smooth j where
  toFun a := P.toHodgeStar.ofForm (P.codiff (P.toHodgeStar.toForm l a))
    (P.codiff_mem_globalGr h hl (P.toHodgeStar.toForm_mem a))
  map_add' a b := P.toHodgeStar.toForm_injective <| by
    simp only [map_add, HodgeStar.toForm_ofForm, codiff]
    rw [X.extD_add (P.isGlobal_starMap (P.toHodgeStar.toForm_mem a).1)
      (P.isGlobal_starMap (P.toHodgeStar.toForm_mem b).1), map_add]
  map_smul' r a := P.toHodgeStar.toForm_injective <| by
    simp only [map_smul, RingHom.id_apply, HodgeStar.toForm_ofForm, codiff]
    rw [X.extD_smul r (P.isGlobal_starMap (P.toHodgeStar.toForm_mem a).1), map_smul]

/-- A map that preserves the global forms of a degree, on their space. -/
def fieldSmooth {k l : ℕ} (F : (ι → (Fin d → ℂ) → Form d) →ₗ[ℝ] (ι → (Fin d → ℂ) → Form d))
    (hF : ∀ f ∈ X.globalGr k, F f ∈ X.globalGr l) :
    P.toHodgeStar.Smooth k →ₗ[ℝ] P.toHodgeStar.Smooth l where
  toFun a := P.toHodgeStar.ofForm (F (P.toHodgeStar.toForm k a)) (hF _ (P.toHodgeStar.toForm_mem a))
  map_add' a b := P.toHodgeStar.toForm_injective <| by
    simp only [map_add, HodgeStar.toForm_ofForm]
  map_smul' r a := P.toHodgeStar.toForm_injective <| by
    simp only [map_smul, RingHom.id_apply, HodgeStar.toForm_ofForm]

theorem toForm_codiffSmooth {j l : ℕ} (h : j + 1 = l) (hl : l ≤ 2 * d)
    (a : P.toHodgeStar.Smooth l) :
    P.toHodgeStar.toForm j (P.codiffSmooth h hl a) = P.codiff (P.toHodgeStar.toForm l a) :=
  rfl

theorem toForm_fieldSmooth {k l : ℕ}
    (F : (ι → (Fin d → ℂ) → Form d) →ₗ[ℝ] (ι → (Fin d → ℂ) → Form d))
    (hF : ∀ f ∈ X.globalGr k, F f ∈ X.globalGr l) (a : P.toHodgeStar.Smooth k) :
    P.toHodgeStar.toForm l (P.fieldSmooth F hF a) = F (P.toHodgeStar.toForm k a) :=
  rfl

/-- The codifferential is the adjoint of the exterior derivative. -/
theorem inner_diff_codiffSmooth (hd : Even d) {j l : ℕ} (h : j + 1 = l) (hl : l ≤ 2 * d)
    (b : P.toHodgeStar.Smooth j) (x : P.toHodgeStar.Smooth l) :
    ⟪P.toHodgeStar.diff h b, x⟫_ℝ = ⟪b, P.codiffSmooth h hl x⟫_ℝ := by
  refine P.toHodgeStar.inner_diff h (P.codiffSmooth h hl) (fun y => ?_) b x
  rw [toForm_codiffSmooth]
  exact (P.starMap_starMap hd (ChartAtlas.extD (P.starMap (P.toHodgeStar.toForm l y)))).symm

theorem inner_toForm {k : ℕ} (a b : P.toHodgeStar.Smooth k) :
    ⟪a, b⟫_ℝ = hodgeSign k *
      X.integral (P.toHodgeStar.toForm k a * P.starMap (P.toHodgeStar.toForm k b)) :=
  P.toHodgeStar.inner_eq a b

/-- An inequality of pointwise norms gives one of norms. -/
theorem norm_sq_le_of_density_le {k l : ℕ} (a : P.toHodgeStar.Smooth k)
    (b : P.toHodgeStar.Smooth l) {C : ℝ}
    (h : ∀ σ z, P.density σ k z (P.toHodgeStar.toForm k a σ z) ≤
      C * P.density σ l z (P.toHodgeStar.toForm l b σ z)) : ‖a‖ ^ 2 ≤ C * ‖b‖ ^ 2 := by
  have hg : ∀ m (c : P.toHodgeStar.Smooth m), X.IsGlobal
      (hodgeSign m • (P.toHodgeStar.toForm m c * P.starMap (P.toHodgeStar.toForm m c))) :=
    fun m c => X.globalForms.smul_mem (X.globalForms.mul_mem (P.toHodgeStar.toForm_mem c).1
      (P.isGlobal_starMap (P.toHodgeStar.toForm_mem c).1)) _
  rw [P.norm_sq_eq, P.norm_sq_eq]
  simp only [ChartAtlas.integral, Finset.mul_sum, ← MeasureTheory.integral_const_mul]
  refine Finset.sum_le_sum fun σ _ => MeasureTheory.integral_mono
    (X.integrable_bump_mul_top (hg k a) σ) ((X.integrable_bump_mul_top (hg l b) σ).const_mul _)
    fun z => ?_
  simp only [P.top_smul_starMap]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h σ z) (X.bump_nonneg σ σ z)

variable {w : ι → (Fin d → ℂ) → Form d}

/-- Multiplication by `i` preserves the norm of the star of a form of degree two. -/
theorem norm_fieldSmooth_J (hwS : ∀ σ z, Form.IsStarAt (w σ z) (P.star σ z).toLinearMap) {k : ℕ}
    (x : P.toHodgeStar.Smooth k) :
    ‖P.fieldSmooth (ChartAtlas.mapField (Form.J d).toLinearMap)
      (fun _ hf => X.mapField_J_mem_globalGr hf) x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [P.norm_sq_eq, P.norm_sq_eq]
  refine Finset.sum_congr rfl fun σ _ => MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun z => congrArg (X.bump σ σ z * ·) ?_)
  rw [P.top_smul_starMap, P.top_smul_starMap]
  exact (hwS σ z).top_J_mul ((P.toHodgeStar.toForm_mem x).2 σ z)

/-- The sign of middle integrals for a star field of a closed form of degree two with the two
Kähler identities. -/
theorem integral_mul_self_nonneg_of_identities (hwgr : w ∈ X.globalGr 2)
    (hwcl : ChartAtlas.extD w = 0)
    (hwS : ∀ σ z, Form.IsStarAt (w σ z) (P.star σ z).toLinearMap)
    (hKID : ∀ f, X.IsGlobal f → P.codiff (w * f) = w * P.codiff f -
      ChartAtlas.mapField (Form.Jinv d).toLinearMap
        (ChartAtlas.extD (ChartAtlas.mapField (Form.J d).toLinearMap f)))
    (hLap : ∀ f, X.IsGlobal f →
      ChartAtlas.extD (P.codiff (ChartAtlas.mapField (Form.J d).toLinearMap f)) +
          P.codiff (ChartAtlas.extD (ChartAtlas.mapField (Form.J d).toLinearMap f)) =
        ChartAtlas.mapField (Form.J d).toLinearMap
          (ChartAtlas.extD (P.codiff f) + P.codiff (ChartAtlas.extD f)))
    {m : ℕ} (hd : d = 2 * m) (hm : m ≠ 0) {a : ι → (Fin d → ℂ) → Form d} (ha : X.IsGlobal a)
    (hgr : a ∈ ChartAtlas.gr (2 * m)) (hcl : ChartAtlas.extD a = 0)
    (hJ : ∀ σ z, Form.J d (a σ z) = a σ z)
    (hex : ∃ β, X.IsGlobal β ∧ ChartAtlas.extD β = w * a) :
    0 ≤ (-1) ^ m * X.integral (a * a) := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = d := ⟨d - 1, by omega⟩
  have hev : Even d := ⟨m, by omega⟩
  have hstar : ∀ f ∈ X.globalGr d, P.starMap f ∈ X.globalGr d := fun f hf => by
    have := P.toHodgeStar.star_mem d f hf
    rwa [show 2 * d - d = d by omega] at this
  -- the operators
  set lef : P.toHodgeStar.Smooth d →ₗ[ℝ] P.toHodgeStar.Smooth (d + 2) :=
    P.toHodgeStar.mulMap w hwgr (by omega) with hlef
  set lefBelow : P.toHodgeStar.Smooth k →ₗ[ℝ] P.toHodgeStar.Smooth (d + 1) :=
    P.toHodgeStar.mulMap w hwgr (by omega) with hlefB
  set rot : P.toHodgeStar.Smooth d →ₗ[ℝ] P.toHodgeStar.Smooth d :=
    P.fieldSmooth (ChartAtlas.mapField (Form.J d).toLinearMap)
      (fun _ hf => X.mapField_J_mem_globalGr hf)
    with hrot
  set twist : P.toHodgeStar.Smooth (d + 1) →ₗ[ℝ] P.toHodgeStar.Smooth (d + 1) :=
    -P.fieldSmooth (ChartAtlas.mapField (Form.Jinv d).toLinearMap)
      (fun _ hf => X.mapField_Jinv_mem_globalGr hf) with htwist
  set T : P.toHodgeStar.Smooth d →ₗ[ℝ] P.toHodgeStar.Smooth d :=
    P.fieldSmooth P.starMap hstar with hT
  -- bounds
  have hmul : ∀ σ, Continuous fun z => Form.mulCLM d (w σ z) := fun σ =>
    (Form.mulCLM d).continuous.comp (hwgr.1.1 σ).continuous
  obtain ⟨C₁, hC₁⟩ := P.exists_norm_apply_le _ hmul lef fun _ _ _ => rfl
  obtain ⟨C₂, hC₂⟩ := P.exists_norm_apply_le _ hmul lefBelow fun _ _ _ => rfl
  obtain ⟨C₃, hC₃⟩ := P.exists_norm_apply_le
    (fun _ _ => -LinearMap.toContinuousLinearMap (Form.Jinv d).toLinearMap)
    (fun _ => continuous_const) twist fun _ _ _ => rfl
  obtain ⟨C₄, hC₄⟩ := P.exists_norm_apply_le _ (fun σ => (P.contDiff σ).continuous) T
    fun _ _ _ => rfl
  obtain ⟨C₅, hC₅0, hC₅⟩ := Form.IsStarAt.exists_bound_primitive hd
  set C := max (max C₁ C₂) (max (max C₃ C₄) (Real.sqrt C₅))
  have hrotnorm : ∀ x : P.toHodgeStar.Smooth d, ‖rot x‖ = ‖x‖ := fun x =>
    P.norm_fieldSmooth_J hwS x
  have hrotinner : ∀ x y : P.toHodgeStar.Smooth d, ⟪rot x, rot y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
      ← map_add, hrotnorm, hrotnorm, hrotnorm]
  let K : P.toHodgeStar.MiddleCalculus k d :=
  { dBelow := P.toHodgeStar.diff hk
    dMid := P.toHodgeStar.diff rfl
    dAbove := P.toHodgeStar.diff rfl
    codiffMid := P.codiffSmooth hk (by omega)
    codiffAbove := P.codiffSmooth rfl (by omega)
    codiffTop := P.codiffSmooth rfl (by omega)
    lef := lef
    lefBelow := lefBelow
    rot := rot
    twist := twist
    starInv := T
    bound := C
    norm_lef := fun x => (hC₁ x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg x))
    norm_lefBelow := fun x => (hC₂ x).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg x))
    norm_twist := fun x => (hC₃ x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg x))
    norm_rot := hrotnorm
    norm_starInv := fun x => (hC₄ x).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg x))
    adjoint_below := P.inner_diff_codiffSmooth hev hk _
    adjoint_mid := P.inner_diff_codiffSmooth hev rfl _
    adjoint_above := P.inner_diff_codiffSmooth hev rfl _
    dMid_dBelow := P.toHodgeStar.diff_diff hk rfl
    lef_dBelow := fun b => P.toHodgeStar.exists_mulMap_diff_eq hwgr even_two hwcl hk _ rfl b
    kahler_identity := fun x => P.toHodgeStar.toForm_injective <| by
      simp only [hlef, hlefB, htwist, hrot, LinearMap.neg_apply, map_add, map_neg,
        StarField.toForm_codiffSmooth, HodgeStar.toForm_mulMap, StarField.toForm_fieldSmooth,
        HodgeStar.toForm_diff]
      rw [hKID _ (P.toHodgeStar.toForm_mem x).1, sub_eq_add_neg]
    norm_rot_d := fun x => by
      have key : P.toHodgeStar.diff hk (P.codiffSmooth hk (by omega) (rot x)) +
          P.codiffSmooth rfl (by omega) (P.toHodgeStar.diff rfl (rot x)) =
          rot (P.toHodgeStar.diff hk (P.codiffSmooth hk (by omega) x) +
            P.codiffSmooth rfl (by omega) (P.toHodgeStar.diff rfl x)) :=
        P.toHodgeStar.toForm_injective <| by
        simp only [hrot, map_add, StarField.toForm_codiffSmooth, StarField.toForm_fieldSmooth,
          HodgeStar.toForm_diff]
        rw [hLap _ (P.toHodgeStar.toForm_mem x).1, map_add]
      have hnorm : ∀ y : P.toHodgeStar.Smooth d,
          ⟪P.toHodgeStar.diff hk (P.codiffSmooth hk (by omega) y) +
          P.codiffSmooth rfl (by omega) (P.toHodgeStar.diff rfl y), y⟫_ℝ =
          ‖(P.toHodgeStar.diff rfl y : P.toHodgeStar.Smooth (d + 1))‖ ^ 2 +
            ‖P.codiffSmooth hk (by omega : d ≤ 2 * d) y‖ ^ 2 := fun y => by
        rw [inner_add_left, P.inner_diff_codiffSmooth hev hk (by omega), real_inner_comm y,
          ← P.inner_diff_codiffSmooth hev rfl (by omega),
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_comm]
      rw [← hnorm, ← hnorm, key, hrotinner]
    starInv_dBelow := fun b => by
      refine ⟨P.fieldSmooth P.starMap (fun f hf => ?_) b, P.toHodgeStar.toForm_injective ?_⟩
      · have := P.toHodgeStar.star_mem k f hf
        rwa [show 2 * d - k = d + 1 by omega] at this
      · change P.starMap (ChartAtlas.extD (P.toHodgeStar.toForm k b)) =
          P.codiff (P.starMap (P.toHodgeStar.toForm k b))
        rw [StarField.codiff, P.starMap_starMap hev]
    starInv_symm := fun x z => by
      rw [P.inner_toForm, P.inner_toForm]
      refine congrArg (hodgeSign d * ·) ?_
      change X.integral (P.starMap _ * P.starMap _) =
        X.integral (_ * P.starMap (P.starMap _))
      rw [P.starMap_starMap hev]
      exact Finset.sum_congr rfl fun σ _ => MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun y => congrArg (X.bump σ σ y * ·)
          ((hwS σ y).top_apply_mul_apply hd ((P.toHodgeStar.toForm_mem x).2 σ y)
            ((P.toHodgeStar.toForm_mem z).2 σ y)))
    integral_mul := fun x z => by
      rw [P.inner_toForm, ← mul_assoc, hodgeSign_mul_self, one_mul]
      change _ = X.integral (_ * P.starMap (P.starMap _))
      rw [P.starMap_starMap hev]
    primitive := fun x => by
      have h := P.norm_sq_le_of_density_le (T x - rot x) (lef x) (C := C₅) fun σ z => by
        have h5 := hC₅ (w σ z) _ (hwS σ z) (hwgr.2 σ z) _ ((P.toHodgeStar.toForm_mem x).2 σ z)
        rw [add_comm 2 d] at h5
        rw [map_sub]
        exact h5
      have h' := Real.sqrt_le_sqrt h
      rw [Real.sqrt_mul hC₅0, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)) }
  obtain ⟨A, B, hfo⟩ := P.toHodgeStar.exists_isFirstOrder (D := K.codiffMid)
    (G₁ := P.star) (G₂ := P.star)
    P.contDiff P.contDiff fun _ _ _ => rfl
  have happ : K.HasApproximation :=
    P.hasApproximation K (P.toHodgeStar.isFirstOrder_of_extD fun _ => rfl) hfo
  exact K.integral_mul_self_nonneg happ hd (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) ha hgr hcl hJ hex

end StarField

namespace ChartAtlas.IsKahler

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {w : ι → (Fin d → ℂ) → Form d}

/-- The sign of the integral of the square of a closed invariant middle form whose product with
the Kähler form is exact, given the two Kähler identities. -/
theorem integral_mul_self_nonneg_of_identities (hw : X.IsKahler w)
    (hKID : ∀ f, X.IsGlobal f → hw.starField.codiff (w * f) = w * hw.starField.codiff f -
      mapField (Form.Jinv d).toLinearMap (extD (mapField (Form.J d).toLinearMap f)))
    (hLap : ∀ f, X.IsGlobal f →
      extD (hw.starField.codiff (mapField (Form.J d).toLinearMap f)) +
          hw.starField.codiff (extD (mapField (Form.J d).toLinearMap f)) =
        mapField (Form.J d).toLinearMap
          (extD (hw.starField.codiff f) + hw.starField.codiff (extD f)))
    {m : ℕ} (hd : d = 2 * m) (hm : m ≠ 0) {a : ι → (Fin d → ℂ) → Form d} (ha : X.IsGlobal a)
    (hgr : a ∈ gr (2 * m)) (hcl : extD a = 0) (hJ : ∀ σ z, Form.J d (a σ z) = a σ z)
    (hex : ∃ β, X.IsGlobal β ∧ extD β = w * a) : 0 ≤ (-1) ^ m * X.integral (a * a) :=
  hw.starField.integral_mul_self_nonneg_of_identities ⟨hw.isGlobal, hw.mem_gr⟩ hw.closed
    hw.isStarAt hKID hLap hd hm ha hgr hcl hJ hex

end ChartAtlas.IsKahler

end HodgeRiemann
