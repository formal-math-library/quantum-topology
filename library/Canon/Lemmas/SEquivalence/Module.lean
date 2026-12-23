/-
Isometries of presented modules and isometries by representing matrices.
-/
import Canon.Lemmas.SEquivalence.Isometry

/-!
# Isometries of the presented modules

A module presented by `T V - Vᵀ` is given with a surjection from the Laurent vectors.  A linear
equivalence of two of them that keeps `(x, y) ↦ (1 - T) xᵀ (V - T Vᵀ)⁻¹ ȳ` modulo the Laurent
polynomials is the same as a pair of matrices as in `Matrix.HasSeifertIsometry`.

* `Matrix.IsSeifertIsometry`: a linear equivalence keeps the forms.
-/

open LaurentPolynomial

namespace Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (K : Type) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The value `(1 - T) xᵀ (V - T Vᵀ)⁻¹ ȳ` in the field. -/
noncomputable def seifertFormValue (V : Matrix ι ι ℤ) (x y : ι → ℤ[T;T⁻¹]) : K :=
  algebraMap ℤ[T;T⁻¹] K (1 - T 1) *
    ((fun i => algebraMap ℤ[T;T⁻¹] K (x i)) ⬝ᵥ
      ((seifertForm K V)⁻¹ *ᵥ fun i => algebraMap ℤ[T;T⁻¹] K (invert (y i))))

variable {K}

/-- The entries of the pairing are the values of the form on the columns. -/
theorem seifertFormPairing_apply {μ ν : Type} [Fintype μ] [Fintype ν] (V : Matrix ι ι ℤ)
    (X : Matrix ι μ ℤ[T;T⁻¹]) (Y : Matrix ι ν ℤ[T;T⁻¹]) (i : μ) (j : ν) :
    seifertFormPairing K V X Y i j = seifertFormValue K V (fun a => X a i) fun a => Y a j := by
  rw [seifertFormPairing, smul_apply, Matrix.mul_assoc, mul_apply, smul_eq_mul, seifertFormValue]
  congr 1

variable {A B : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A] [AddCommGroup B]
  [_root_.Module ℤ[T;T⁻¹] B]

variable (K) in
/-- A linear equivalence of presented modules keeps the forms. -/
def IsSeifertIsometry (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ)
    (p : (ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] A) (q : (κ → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] B)
    (φ : A ≃ₗ[ℤ[T;T⁻¹]] B) : Prop :=
  ∀ a b x y, φ (p a) = q x → φ (p b) = q y →
    seifertFormValue K V a b - seifertFormValue K W x y ∈ (algebraMap ℤ[T;T⁻¹] K).range

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A matrix all of whose columns are relations is a multiple of the relations. -/
theorem exists_mul_eq_of_forall_mem_range {μ : Type} [Fintype μ] [DecidableEq μ]
    (P : Matrix κ ι ℤ[T;T⁻¹]) (M : Matrix κ μ ℤ[T;T⁻¹])
    (h : ∀ j, (fun i => M i j) ∈ LinearMap.range P.mulVecLin) : ∃ Y, M = P * Y := by
  choose y hy using h
  refine ⟨(of y).transpose, Matrix.ext fun i j => ?_⟩
  rw [← congrFun (hy j) i, mulVecLin_apply, mul_apply]
  rfl

variable {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ} {p : (ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] A}
  {q : (κ → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] B}
  (hp : Function.Surjective p) (hpk : LinearMap.ker p = LinearMap.range (seifertRel V).mulVecLin)
  (hq : Function.Surjective q) (hqk : LinearMap.ker q = LinearMap.range (seifertRel W).mulVecLin)

include hp hpk hq hqk in
/-- **An equivalence that keeps the forms is given by matrices.** -/
theorem hasSeifertIsometry_of_linearEquiv {φ : A ≃ₗ[ℤ[T;T⁻¹]] B}
    (hφ : IsSeifertIsometry K V W p q φ) : HasSeifertIsometry K V W := by
  choose x hx using fun i => hq (φ (p (Pi.single i 1)))
  choose x' hx' using fun i => hp (φ.symm (q (Pi.single i 1)))
  set X : Matrix κ ι ℤ[T;T⁻¹] := (of x).transpose
  set X' : Matrix ι κ ℤ[T;T⁻¹] := (of x').transpose
  have hX : ∀ v, q (X *ᵥ v) = φ (p v) := by
    intro v
    have h : q ∘ₗ X.mulVecLin = φ.toLinearMap ∘ₗ p := LinearMap.pi_ext' fun i => by
      refine LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply, mulVecLin_apply,
        LinearEquiv.coe_coe, mulVec_single_one]
      exact hx i
    exact LinearMap.congr_fun h v
  have hX' : ∀ v, p (X' *ᵥ v) = φ.symm (q v) := by
    intro v
    have h : p ∘ₗ X'.mulVecLin = φ.symm.toLinearMap ∘ₗ q := LinearMap.pi_ext' fun i => by
      refine LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply, mulVecLin_apply,
        LinearEquiv.coe_coe, mulVec_single_one]
      exact hx' i
    exact LinearMap.congr_fun h v
  have hcol : ∀ {μ ν : Type} [Fintype ν] [DecidableEq ν] (M : Matrix μ ν ℤ[T;T⁻¹]) (j : ν),
      (fun i => M i j) = M *ᵥ Pi.single j 1 := fun M j => by
    rw [mulVec_single_one]
    rfl
  refine ⟨X, X', ?_, ?_, ?_, ?_, ?_⟩
  · refine exists_mul_eq_of_forall_mem_range _ _ fun j => ?_
    rw [← hqk, LinearMap.mem_ker, hcol, ← mulVec_mulVec, hX,
      LinearMap.mem_ker.1 (hpk ▸ LinearMap.mem_range_self (seifertRel V).mulVecLin _), map_zero]
  · refine exists_mul_eq_of_forall_mem_range _ _ fun j => ?_
    rw [← hpk, LinearMap.mem_ker, hcol, ← mulVec_mulVec, hX',
      LinearMap.mem_ker.1 (hqk ▸ LinearMap.mem_range_self (seifertRel W).mulVecLin _), map_zero]
  · obtain ⟨Y, hY⟩ := exists_mul_eq_of_forall_mem_range (seifertRel W) (X * X' - 1) fun j => by
      rw [← hqk, LinearMap.mem_ker, hcol, sub_mulVec, map_sub, ← mulVec_mulVec, hX, hX',
        LinearEquiv.apply_symm_apply, one_mulVec, sub_self]
    exact ⟨Y, by rw [← hY, add_sub_cancel]⟩
  · obtain ⟨Y, hY⟩ := exists_mul_eq_of_forall_mem_range (seifertRel V) (X' * X - 1) fun j => by
      rw [← hpk, LinearMap.mem_ker, hcol, sub_mulVec, map_sub, ← mulVec_mulVec, hX', hX,
        LinearEquiv.symm_apply_apply, one_mulVec, sub_self]
    exact ⟨Y, by rw [← hY, add_sub_cancel]⟩
  · choose u hu using fun i j => hφ (Pi.single i 1) (Pi.single j 1) _ _
      (hX (Pi.single i 1)).symm (hX (Pi.single j 1)).symm
    refine ⟨of u, Matrix.ext fun i j => ?_⟩
    rw [sub_apply, map_apply, of_apply, hu, seifertFormPairing_apply, seifertFormPairing_apply,
      hcol (1 : Matrix ι ι ℤ[T;T⁻¹]), hcol (1 : Matrix ι ι ℤ[T;T⁻¹]), hcol X, hcol X, one_mulVec,
      one_mulVec]

variable [IsFractionRing ℤ[T;T⁻¹] K]

omit [Fintype κ] [DecidableEq κ] in
/-- The form on representatives only depends on them modulo the relations, up to integral
values. -/
theorem seifertFormValue_sub_mem (hV : IsUnit (V - V.transpose).det) {x x' y y' : ι → ℤ[T;T⁻¹]}
    (hx : x - x' ∈ LinearMap.range (seifertRel V).mulVecLin)
    (hy : y - y' ∈ LinearMap.range (seifertRel V).mulVecLin) :
    seifertFormValue K V x y - seifertFormValue K V x' y' ∈ (algebraMap ℤ[T;T⁻¹] K).range := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  -- vectors as matrices with one column
  set col : (ι → ℤ[T;T⁻¹]) → Matrix ι Unit ℤ[T;T⁻¹] := fun v => of fun i _ => v i
  have hmul : ∀ (M : Matrix ι ι ℤ[T;T⁻¹]) (v : ι → ℤ[T;T⁻¹]), col (M *ᵥ v) = M * col v :=
    fun M v => rfl
  have hxc : col x = col x' + seifertRel V * col r := by
    refine Matrix.ext fun i _ => ?_
    rw [← hmul, add_apply]
    exact eq_add_of_sub_eq' (congrFun hr i).symm
  have hyc : col y = col y' + seifertRel V * col s := by
    refine Matrix.ext fun i _ => ?_
    rw [← hmul, add_apply]
    exact eq_add_of_sub_eq' (congrFun hs i).symm
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix Unit Unit ℤ[T;T⁻¹], seifertFormPairing K V (col x) (col y) -
      seifertFormPairing K V (col x') (col y') = Z.map (algebraMap ℤ[T;T⁻¹] K) := by
    refine ⟨((1 - T 1) * T (-1) : ℤ[T;T⁻¹]) • ((col x').transpose * (col s).map invert) +
      -(1 - T 1 : ℤ[T;T⁻¹]) • ((col r).transpose * (col y).map invert), ?_⟩
    rw [Matrix.map_add _ (map_add _), ← seifertFormPairing_rel_right hV,
      ← seifertFormPairing_rel_left hV, hxc, hyc]
    simp only [seifertFormPairing_add_left, seifertFormPairing_add_right]
    abel
  refine ⟨Z () (), ?_⟩
  have h := congrFun (congrFun hZ ()) ()
  rw [sub_apply, seifertFormPairing_apply, seifertFormPairing_apply, map_apply] at h
  exact h.symm

include hp hpk hq hqk in
/-- **Matrices that keep the forms give an equivalence that keeps them.** -/
theorem exists_linearEquiv_of_hasSeifertIsometry (hW : IsUnit (W - W.transpose).det)
    (h : HasSeifertIsometry K V W) :
    ∃ φ : A ≃ₗ[ℤ[T;T⁻¹]] B, IsSeifertIsometry K V W p q φ := by
  obtain ⟨X, X', ⟨C₁, hX⟩, ⟨C₂, hX'⟩, ⟨E, hE⟩, ⟨E', hE'⟩, U, hU⟩ := h
  have hle : LinearMap.ker p ≤ LinearMap.ker (q ∘ₗ X.mulVecLin) := by
    rw [hpk]
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      hX, ← mulVec_mulVec, ← LinearMap.mem_ker, hqk]
    exact ⟨_, rfl⟩
  have hle' : LinearMap.ker q ≤ LinearMap.ker (p ∘ₗ X'.mulVecLin) := by
    rw [hqk]
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      hX', ← mulVec_mulVec, ← LinearMap.mem_ker, hpk]
    exact ⟨_, rfl⟩
  set f : A →ₗ[ℤ[T;T⁻¹]] B :=
    (LinearMap.ker p).liftQ _ hle ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  set g : B →ₗ[ℤ[T;T⁻¹]] A :=
    (LinearMap.ker q).liftQ _ hle' ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hf : ∀ v, f (p v) = q (X *ᵥ v) := by
    intro v
    simp [f, LinearMap.quotKerEquivOfSurjective_symm_apply]
  have hg : ∀ v, g (q v) = p (X' *ᵥ v) := by
    intro v
    simp [g, LinearMap.quotKerEquivOfSurjective_symm_apply]
  have hfg : f ∘ₗ g = LinearMap.id := LinearMap.ext fun b => by
    obtain ⟨v, rfl⟩ := hq b
    rw [LinearMap.comp_apply, hg, hf, mulVec_mulVec, hE, add_mulVec, one_mulVec, map_add,
      ← mulVec_mulVec, LinearMap.id_apply, add_eq_left, ← LinearMap.mem_ker, hqk]
    exact ⟨_, rfl⟩
  have hgf : g ∘ₗ f = LinearMap.id := LinearMap.ext fun a => by
    obtain ⟨v, rfl⟩ := hp a
    rw [LinearMap.comp_apply, hf, hg, mulVec_mulVec, hE', add_mulVec, one_mulVec, map_add,
      ← mulVec_mulVec, LinearMap.id_apply, add_eq_left, ← LinearMap.mem_ker, hpk]
    exact ⟨_, rfl⟩
  refine ⟨LinearEquiv.ofLinearMap f g hfg hgf, fun a b x y ha hb => ?_⟩
  have ha' : q x = q (X *ᵥ a) := ha.symm.trans (hf a)
  have hb' : q y = q (X *ᵥ b) := hb.symm.trans (hf b)
  have h₁ := seifertFormValue_sub_mem (K := K) hW (x := X *ᵥ a) (x' := x) (y := X *ᵥ b) (y' := y)
    (by rw [← hqk, LinearMap.mem_ker, map_sub, ha', sub_self])
    (by rw [← hqk, LinearMap.mem_ker, map_sub, hb', sub_self])
  set col : (ι → ℤ[T;T⁻¹]) → Matrix ι Unit ℤ[T;T⁻¹] := fun v => of fun i _ => v i
  have h₂ : seifertFormPairing K V (col a) (col b) -
      seifertFormPairing K W (X * col a) (X * col b) =
        ((col a).transpose * U * (col b).map invert).map (algebraMap ℤ[T;T⁻¹] K) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← hU, Matrix.mul_sub, Matrix.sub_mul,
      ← seifertFormPairing_mul, ← seifertFormPairing_mul, Matrix.one_mul, Matrix.one_mul]
  have h₃ : seifertFormValue K V a b - seifertFormValue K W (X *ᵥ a) (X *ᵥ b) ∈
      (algebraMap ℤ[T;T⁻¹] K).range := by
    refine ⟨((col a).transpose * U * (col b).map invert) () (), ?_⟩
    have h := congrFun (congrFun h₂ ()) ()
    rw [sub_apply, seifertFormPairing_apply, seifertFormPairing_apply, map_apply] at h
    exact h.symm
  simpa using Subring.add_mem _ h₃ h₁

end Matrix
