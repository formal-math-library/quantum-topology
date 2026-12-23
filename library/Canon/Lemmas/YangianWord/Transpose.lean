/-
Relations between raising operators on a finite-dimensional simple quotient.
-/
import Canon.Lemmas.YangianWord.Relations
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Raising relations by transposition

The dual of a finite-dimensional simple module, with raising and lowering operators exchanged and
transposed, is again simple with the same highest weight, hence isomorphic to the module.  So every
relation between lowering operators holds, reversed, between the raising operators.

## Main declarations

* `YangianWord.qraise_quadratic`, `YangianWord.qraise_serre`: the relations of raising operators.
-/

noncomputable section

namespace YangianWord

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K) (δ : ι → ℕ → K)

/-- The empty component as a functional on the simple module. -/
def emptyComponent : Module.Dual K (Irreducible B δ) :=
  (radical B δ).liftQ (Finsupp.lapply []) fun _ hy => (mem_radical B δ).1 hy []

@[simp] theorem emptyComponent_mk (y : Word K ι) : emptyComponent B δ (mk B δ y) = y [] := rfl

/-- Transposition exchanges raising and lowering in the triangular relations. -/
theorem IsTriangular.dualMap {V : Type*} [AddCommGroup V] [Module K V]
    {e f h : ι → ℕ → Module.End K V} (hT : IsTriangular B e f h) :
    IsTriangular B (fun i r => (f i r).dualMap) (fun i r => (e i r).dualMap)
      (fun i r => (h i r).dualMap) := by
  have hG : ∀ i n, cartanTerm (fun i r => (h i r).dualMap) i n = (cartanTerm h i n).dualMap := by
    rintro i (_ | n)
    · ext φ v; simp
    · rfl
  refine ⟨fun i r j s => ?_, fun i j n s => ?_, fun i j n s => ?_, fun i j r s => ?_⟩
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    simpa using congrArg φ (LinearMap.congr_fun (hT.cartan_comm j s i r).eq v)
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    have h1 := congrArg φ (LinearMap.congr_fun (hT.lower_shift i j n s) v)
    simp only [hG, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, LinearMap.dualMap_apply, map_add, map_sub, map_smul] at h1 ⊢
    linear_combination (norm := module) -h1
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    have h1 := congrArg φ (LinearMap.congr_fun (hT.raise_shift i j n s) v)
    simp only [hG, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, LinearMap.dualMap_apply, map_add, map_sub, map_smul] at h1 ⊢
    linear_combination (norm := module) -h1
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    have h1 := congrArg φ (LinearMap.congr_fun (hT.raise_lower j i s r) v)
    by_cases hij : i = j
    · subst hij
      simpa [add_comm s r] using h1
    · simpa [hij, Ne.symm hij] using h1

/-- `X` corresponds to the transpose of `Y` under `Φ`. -/
def IsTranspose (Φ : Irreducible B δ →ₗ[K] Module.Dual K (Irreducible B δ))
    (X Y : Module.End K (Irreducible B δ)) : Prop :=
  ∀ v, Φ (X v) = (Φ v).comp Y

variable {B δ} {Φ : Irreducible B δ →ₗ[K] Module.Dual K (Irreducible B δ)}
  {X X' Y Y' : Module.End K (Irreducible B δ)}

theorem IsTranspose.mul (h : IsTranspose B δ Φ X Y) (h' : IsTranspose B δ Φ X' Y') :
    IsTranspose B δ Φ (X * X') (Y' * Y) := fun v => by
  rw [Module.End.mul_apply, h, h', Module.End.mul_eq_comp, LinearMap.comp_assoc]

theorem IsTranspose.add (h : IsTranspose B δ Φ X Y) (h' : IsTranspose B δ Φ X' Y') :
    IsTranspose B δ Φ (X + X') (Y + Y') := fun v => by
  rw [LinearMap.add_apply, map_add, h, h', LinearMap.comp_add]

theorem IsTranspose.smul (c : K) (h : IsTranspose B δ Φ X Y) :
    IsTranspose B δ Φ (c • X) (c • Y) := fun v => by
  rw [LinearMap.smul_apply, map_smul, h, LinearMap.comp_smul]

theorem IsTranspose.sub (h : IsTranspose B δ Φ X Y) (h' : IsTranspose B δ Φ X' Y') :
    IsTranspose B δ Φ (X - X') (Y - Y') := fun v => by
  rw [LinearMap.sub_apply, map_sub, h, h', LinearMap.comp_sub]

/-- An operator whose transpose partner vanishes is zero. -/
theorem IsTranspose.eq_zero (hΦ : Function.Surjective Φ) (h : IsTranspose B δ Φ 0 Y) : Y = 0 := by
  refine LinearMap.ext fun v => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  obtain ⟨u, rfl⟩ := hΦ φ
  simpa using (LinearMap.congr_fun (h u) v).symm

/-- Iterated brackets correspond up to the sign of the length. -/
theorem IsTranspose.serreSum {α : Type*} [DecidableEq α] {g g' : α → Module.End K (Irreducible B δ)}
    {x x' : Module.End K (Irreducible B δ)} (hg : ∀ a, IsTranspose B δ Φ (g a) (g' a))
    (hx : IsTranspose B δ Φ x x') (n : ℕ) (s : Finset α) :
    IsTranspose B δ Φ (serreSum g x n s) ((-1 : K) ^ n • serreSum g' x' n s) := by
  induction n generalizing s with
  | zero => simpa using hx
  | succ n ih =>
    intro v
    rw [serreSum_succ, serreSum_succ, LinearMap.sum_apply, map_sum, Finset.smul_sum]
    refine LinearMap.ext fun u => ?_
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := LinearMap.congr_fun (((hg a).mul (ih (s.erase a))).sub ((ih (s.erase a)).mul (hg a)) v) u
    rw [← Ring.lie_def] at h
    rw [h, LinearMap.comp_apply]
    congr 1
    simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, pow_succ]
    module

variable (B δ) [CharZero K] [Fintype ι] [FiniteDimensional K (Irreducible B δ)]

/-- **The simple module is its own transposed dual.** -/
theorem exists_transpose {z : ι → K} (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) :
    ∃ Φ : Irreducible B δ →ₗ[K] Module.Dual K (Irreducible B δ), Function.Surjective Φ ∧
      ∀ j s, IsTranspose B δ Φ (qlower B δ j s) (qraise B δ j s) := by
  set L := Irreducible B δ
  set φ := emptyComponent B δ
  have hφ0 : φ ≠ 0 := fun h => by simpa [φ, highest] using LinearMap.congr_fun h (highest B δ)
  have he : ∀ i r, (qlower B δ i r).dualMap φ = 0 := fun i r => LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    have := lowerPoly_apply_nil i (Polynomial.X ^ r) y
    simpa [φ] using this
  have hv : ∀ i r, (qcartan B δ i r).dualMap φ = δ i r • φ := fun i r => LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    simp [φ, cartan_apply_nil]
  have hsimple : ∀ P : Submodule K (Module.Dual K L), P ≠ ⊥ →
      (∀ i r, ∀ x ∈ P, (qlower B δ i r).dualMap x ∈ P) →
      (∀ i r, ∀ x ∈ P, (qraise B δ i r).dualMap x ∈ P) →
      (∀ i r, ∀ x ∈ P, (qcartan B δ i r).dualMap x ∈ P) → P = ⊤ := by
    intro P hP h1 h2 _
    by_contra hne
    have hQ : P.dualCoannihilator ≠ ⊥ := fun h => hne <| by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P), h,
        Submodule.dualAnnihilator_bot]
    have htop := eq_top_of_invariant (P := P.dualCoannihilator) hQ
      (fun i r x hx => Submodule.mem_dualCoannihilator _ |>.2 fun ψ hψ =>
        (Submodule.mem_dualCoannihilator _).1 hx _ (h2 i r ψ hψ))
      (fun i r x hx => Submodule.mem_dualCoannihilator _ |>.2 fun ψ hψ =>
        (Submodule.mem_dualCoannihilator _).1 hx _ (h1 i r ψ hψ))
    refine hP ((Submodule.eq_bot_iff _).2 fun ψ hψ => LinearMap.ext fun x => ?_)
    exact (Submodule.mem_dualCoannihilator _).1 (htop ▸ Submodule.mem_top) ψ hψ
  obtain ⟨hker, hsurj⟩ := ker_lift hz (isTriangular_irreducible B δ).dualMap hφ0 he hv hsimple
  set Ψ := lift (fun i r => (qraise B δ i r).dualMap) φ
  refine ⟨(radical B δ).liftQ Ψ hker.ge, fun ψ => ?_, fun j s x => ?_⟩
  · obtain ⟨y, hy⟩ := hsurj ψ
    exact ⟨mk B δ y, hy⟩
  · obtain ⟨y, rfl⟩ := mk_surjective B δ x
    rw [qlower_mk, mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      Submodule.liftQ_apply, lift_lower (fun i r => (qraise B δ i r).dualMap) φ (j, s) y]
    rfl

/-- **The quadratic relation of raising operators.** -/
theorem qraise_quadratic (hB : ∀ i j, B i j = B j i) {z : ι → K}
    (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) (i j : ι) (r s : ℕ) :
    qraise B δ i (r + 1) * qraise B δ j s - qraise B δ j s * qraise B δ i (r + 1)
        - (qraise B δ i r * qraise B δ j (s + 1) - qraise B δ j (s + 1) * qraise B δ i r)
      = B i j • (qraise B δ i r * qraise B δ j s + qraise B δ j s * qraise B δ i r) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_transpose B δ hz
  have h1 := ((((h i (r + 1)).mul (h j s)).sub ((h j s).mul (h i (r + 1)))).sub
    (((h i r).mul (h j (s + 1))).sub ((h j (s + 1)).mul (h i r)))).sub
    ((((h i r).mul (h j s)).add ((h j s).mul (h i r))).smul (-B i j))
  rw [qlower_quadratic B δ hB, sub_self] at h1
  have h2 := IsTranspose.eq_zero hΦ h1
  linear_combination (norm := module) -h2

/-- **The Serre relation of raising operators.** -/
theorem qraise_serre (hB : ∀ i j, B i j = B j i) {z : ι → K}
    (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) (i j : ι) (hd : B i i ≠ 0) {M : ℕ} (hM : 0 < M)
    (hij : ((M : K) - 1) * B i i + 2 * B i j = 0) (r : ℕ → ℕ) (t : ℕ) :
    serreSum (fun a => qraise B δ i (r a)) (qraise B δ j t) M (Finset.range M) = 0 := by
  obtain ⟨Φ, hΦ, h⟩ := exists_transpose B δ hz
  have h1 := IsTranspose.serreSum (fun a => h i (r a)) (h j t) M (Finset.range M)
  rw [qlower_serre B δ hB i j hd hM hij] at h1
  exact (smul_eq_zero.1 (IsTranspose.eq_zero hΦ h1)).resolve_left (pow_ne_zero _ (by simp))

end YangianWord
