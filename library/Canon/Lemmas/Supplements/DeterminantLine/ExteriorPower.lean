/-
The orientation of a determinant line that a framing induces, in terms of exterior powers.
-/
import Canon.Lemmas.Supplements.DeterminantLine.FramingRay

/-!
# The orientation that a framing induces, in terms of exterior powers

Let the vectors `ψ₁, …, ψₘ`, the equations `Q = (Q₁, …, Qₙ)` and the matrix `N` be a framing of the
linear map `T`.  The solutions `(u, x)` of the equation `T u + ∑ xⱼ ψⱼ = 0` form a space `W` with
the exact sequence `0 → ker T → W → ℝᵐ → coker T → 0`, and `(u, x) ↦ Q u + N x` is an isomorphism
from `W` to `ℝⁿ`.  So the framing orients the line `⋀^p (ker T) ⊗ (⋀^q (coker T))^*`, where `p` and
`q` are the dimensions of the kernel and of the cokernel.  It gives the orientation of
`k₁ ∧ ⋯ ∧ kₚ ⊗ φ` if a product of two determinants and a value of `φ` is positive.

## Main results

* `Supplements.DeterminantLine.isInducedBy_iff`: the orientation that a framing induces.
* `Supplements.DeterminantLine.exists_equiv_ray_exteriorPower`: the framings of a linear map up to
  relative sign one are the orientations of its determinant line.
-/

open SingularInstanton Module Matrix
open LinearMap (ker range)
open exteriorPower (ιMulti)
open FurtherNotions.OrientationTransport (gen wedge wedgeDual exists_smul_wedge_eq finrank_eq_of_basis)
open scoped TensorProduct

noncomputable section

namespace Supplements.DeterminantLine

/-- An element `k₁ ∧ ⋯ ∧ kₚ ⊗ φ` of a determinant line as a multiple of a generator. -/
private theorem tmul_eq_smul_gen {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (k : Basis (Fin (finrank ℝ A)) ℝ A) (c : Basis (Fin (finrank ℝ B)) ℝ B)
    (φ : Dual ℝ (detLine ℝ B)) :
    (ιMulti ℝ _ k ⊗ₜ φ : detLine ℝ A ⊗[ℝ] Dual ℝ (detLine ℝ B)) = φ (ιMulti ℝ _ c) • gen k c := by
  have h1 : φ = φ (wedge c) • wedgeDual c := LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := exists_smul_wedge_eq c x
    rw [map_smul, map_smul, LinearMap.smul_apply, FurtherNotions.OrientationTransport.wedgeDual_wedge,
      Basis.det_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
  conv_lhs => rw [h1]
  exact TensorProduct.tmul_smul _ _ _

/-- The orientations of a determinant line are those of a product of exterior powers. -/
private theorem exists_equiv_exteriorPower (A B : Type*) [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] :
    ∃ e : Ray ℝ (detLine ℝ A ⊗[ℝ] Dual ℝ (detLine ℝ B)) ≃
        Ray ℝ (⋀[ℝ]^(finrank ℝ A) A ⊗[ℝ] Dual ℝ (⋀[ℝ]^(finrank ℝ B) B)),
      ∀ (k : Fin _ → A) (φ : Dual ℝ (⋀[ℝ]^(finrank ℝ B) B))
        (h : ιMulti ℝ _ k ⊗ₜ φ ≠ 0), e (rayOfNeZero ℝ
          (ιMulti ℝ _ k ⊗ₜ φ : detLine ℝ A ⊗[ℝ] Dual ℝ (detLine ℝ B)) h) = rayOfNeZero ℝ _ h :=
  ⟨Equiv.refl _, fun _ _ _ => rfl⟩

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  {D : U → V} {U0 : Submodule ℝ U} {hD : IsLinearMap ℝ fun u : U0 => D u} {T0 : Submodule ℝ V}
  {r : ℕ}

/-- A framing induces the orientation of `k₁ ∧ ⋯ ∧ kₚ ⊗ φ` if the product of the determinants and of
the value of `φ` is positive. -/
private theorem isInducedBy_of_pos {ψ : Fin (finrank ℝ (T0 ⧸ image hD T0) + r) → T0}
    {Q : U → Fin (finrank ℝ (kernel hD) + r) → ℝ} {N : Matrix _ _ ℝ}
    (hf : Border.IsFraming (⟨_, _, fun j => ψ j, Q, N⟩ : Border U V) D U0 T0 Set.univ)
    {k : Fin (finrank ℝ (kernel hD)) → kernel hD} {φ : Dual ℝ (detLine ℝ (T0 ⧸ image hD T0))}
    {u : Fin r → U0} {X : Matrix _ _ ℝ} (hu : ∀ i, D (u i) + ∑ j, X (i.natAdd _) j • (ψ j : V) = 0)
    (h : 0 < X.det * (of (Fin.append (fun i => Q (k i : U0)) fun i =>
      Q (u i) + N *ᵥ X (i.natAdd _))).det * φ (ιMulti ℝ _ fun i =>
        Submodule.Quotient.mk (∑ j, X (i.castAdd r) j • ψ j))) :
    ∃ h : (ιMulti ℝ _ k ⊗ₜ φ : Line hD T0) ≠ 0,
      IsInducedBy (⟨_, _, fun j => ψ j, Q, N⟩ : Border U V) (rayOfNeZero ℝ _ h) := by
  have := finite_kernel (hD := hD) hf
  have := finite_cokernel (hD := hD) hf
  have h2 := left_ne_zero_of_mul h.ne'
  have h3 := right_ne_zero_of_mul h2
  have h4 := right_ne_zero_of_mul h.ne'
  -- the vectors are bases of the kernel and of the cokernel
  have hk : LinearIndependent ℝ k := by
    obtain ⟨L, hL⟩ : ∃ L : U0 →ₗ[ℝ] Fin (finrank ℝ (kernel hD) + r) → ℝ, ∀ u, L u = Q u :=
      ⟨{ toFun := fun u => Q u
         map_add' := fun u v => hf.2.2.1 u u.2 v v.2
         map_smul' := fun a u => hf.2.2.2.1 a u u.2 }, fun _ => rfl⟩
    have h5 := (linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h3.isUnit)).comp
      (Fin.castAdd r) (Fin.castAdd_injective _ _)
    have h6 : (of (Fin.append (fun i => Q (k i : U0)) fun i =>
        Q (u i) + N *ᵥ X (i.natAdd _))).row ∘ Fin.castAdd r = (L ∘ₗ (kernel hD).subtype) ∘ k :=
      funext fun i => funext fun j => by simp [hL]
    rw [h6] at h5
    exact LinearIndependent.of_comp (L ∘ₗ (kernel hD).subtype) h5
  have hc := not_imp_comm.1 (AlternatingMap.map_linearDependent
    (φ.compAlternatingMap (ιMulti ℝ _)) _) h4
  obtain ⟨k, rfl⟩ : ∃ b : Basis (Fin _) ℝ (kernel hD), ⇑b = k :=
    ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' _ hk (Fintype.card_fin _)⟩
  obtain ⟨c, hc⟩ : ∃ b : Basis (Fin _) ℝ (T0 ⧸ image hD T0), ⇑b = _ :=
    ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' _ hc (Fintype.card_fin _)⟩
  rw [← hc] at h
  have hX : of (Fin.append (fun i => X (i.castAdd r)) fun i => X (i.natAdd _)) = X :=
    Fin.append_castAdd_natAdd
  rw [tmul_eq_smul_gen k c φ]
  have h5 : rayOfNeZero ℝ _ (smul_gen_ne_zero k c (right_ne_zero_of_mul h.ne')) =
      rayOfNeZero ℝ _ (smul_gen_ne_zero k c h2) :=
    (ray_eq_iff _ _).2 (sameRay_smul_smul_of_mul_nonneg (by rw [mul_comm]; exact h.le))
  refine ⟨smul_gen_ne_zero k c (right_ne_zero_of_mul h.ne'), ?_⟩
  rw [h5]
  refine ⟨_, _, r, _, Q, N, k, c, fun i => ∑ j, X (i.castAdd r) j • ψ j, fun i => X (i.castAdd r),
    u, fun i => X (i.natAdd _), rfl, fun i => ⟨by simp, (congrFun hc i).symm⟩, hu, ?_⟩
  rw [hX]
  exact ⟨_, rfl⟩

/-- Each framing has solutions `(u, x)` and combinations `y` of its vectors that determine the
orientation which it induces. -/
private theorem exists_adapted {f : Border U V} (hf : f.IsFraming D U0 T0 Set.univ)
    (k : Basis (Fin (finrank ℝ (kernel hD))) ℝ (kernel hD)) :
    ∃ (r : ℕ) (ψ : Fin (finrank ℝ (T0 ⧸ image hD T0) + r) → T0)
      (Q : U → Fin (finrank ℝ (kernel hD) + r) → ℝ) (N X : Matrix _ _ ℝ) (u : Fin r → U0)
      (c : Basis (Fin (finrank ℝ (T0 ⧸ image hD T0))) ℝ (T0 ⧸ image hD T0)),
      f = ⟨_, _, fun j => ψ j, Q, N⟩ ∧ (∀ i, D (u i) + ∑ j, X (i.natAdd _) j • (ψ j : V) = 0) ∧
        X.det * (of (Fin.append (fun i => Q (k i : U0)) fun i =>
          Q (u i) + N *ᵥ X (i.natAdd _))).det ≠ 0 ∧
        (fun i => Submodule.Quotient.mk (∑ j, X (i.castAdd r) j • ψ j)) = c := by
  obtain ⟨o, p, q, r, ψ, Q, N, k', c, t, y, u, x, rfl, hy, hu, h, -⟩ :=
    exists_isInducedBy (hD := hD) hf
  obtain rfl := (finrank_eq_of_basis k').symm
  obtain rfl := (finrank_eq_of_basis c).symm
  have h0 : (of (Fin.append y x)).det ≠ 0 := fun h0 => h (by rw [h0, zero_mul, zero_smul])
  obtain ⟨-, Q', -, hQ'⟩ := exists_isSplit k c
  have hs : IsSplit k c t Q' := ⟨fun i => (hy i).2, hQ'⟩
  have h1 := relSign_eq_sign_det hf hs (fun i => (hy i).1) hu h0
  have h2 := (isUnit_relSign hD hf (isFraming_split hs)).ne_zero
  rw [h1] at h2
  have hy' (i) : of (Fin.append y x) (i.castAdd r) = y i := Fin.append_left _ _ i
  have hx' (i) : of (Fin.append y x) (i.natAdd _) = x i := Fin.append_right _ _ i
  refine ⟨r, fun j => ⟨ψ j, hf.1 j⟩, Q, N, of (Fin.append y x), u, c, rfl, ?_, ?_, ?_⟩
  · simpa only [hx'] using hu
  · simp only [hx']
    exact fun h3 => h2 (by rw [h3]; simp)
  · refine funext fun i => (congrArg _ (Subtype.ext ?_)).trans (hy i).2
    rw [hy', ← (hy i).1]
    simp

/-- **The orientation that a framing induces** is that of `k₁ ∧ ⋯ ∧ kₚ ⊗ φ` if and only if a product
of two determinants and a value of `φ` is positive.  The first `q` rows of the matrix `X` combine
the vectors of the framing to vectors of the cokernel, and the last `r` rows belong to solutions of
the equation `D u + ∑ xⱼ ψⱼ = 0`. -/
theorem isInducedBy_iff {f : Border U V} (hf : f.IsFraming D U0 T0 Set.univ)
    {k : Fin (finrank ℝ (kernel hD)) → kernel hD} {φ : Dual ℝ (detLine ℝ (T0 ⧸ image hD T0))}
    (h : (ιMulti ℝ _ k ⊗ₜ φ : Line hD T0) ≠ 0) :
    IsInducedBy f (rayOfNeZero ℝ _ h) ↔
      ∃ (r : ℕ) (ψ : Fin (finrank ℝ (T0 ⧸ image hD T0) + r) → T0)
        (Q : U → Fin (finrank ℝ (kernel hD) + r) → ℝ) (N X : Matrix _ _ ℝ) (u : Fin r → U0),
        f = ⟨_, _, fun j => ψ j, Q, N⟩ ∧ (∀ i, D (u i) + ∑ j, X (i.natAdd _) j • (ψ j : V) = 0) ∧
          0 < X.det * (of (Fin.append (fun i => Q (k i : U0)) fun i =>
            Q (u i) + N *ᵥ X (i.natAdd _))).det * φ (ιMulti ℝ _ fun i =>
              Submodule.Quotient.mk (∑ j, X (i.castAdd r) j • ψ j)) := by
  have := finite_kernel (hD := hD) hf
  refine ⟨fun h1 => ?_, ?_⟩
  · have hk : LinearIndependent ℝ k := not_imp_comm.1 (fun h2 =>
      (congrArg (· ⊗ₜ φ) (AlternatingMap.map_linearDependent (ιMulti ℝ _) k h2)).trans
        (TensorProduct.zero_tmul _ _)) h
    obtain ⟨k, rfl⟩ : ∃ b : Basis (Fin _) ℝ (kernel hD), ⇑b = k :=
      ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' _ hk (Fintype.card_fin _)⟩
    obtain ⟨r, ψ, Q, N, X, u, c, rfl, hu, h2, hc⟩ := exists_adapted hf k
    refine ⟨r, ψ, Q, N, X, u, rfl, hu, ?_⟩
    have h3 : φ (ιMulti ℝ _ c) ≠ 0 := fun h3 => h (by rw [tmul_eq_smul_gen k c φ, h3, zero_smul])
    rw [← hc] at h3
    refine (mul_ne_zero h2 h3).lt_or_gt.resolve_left fun h4 => h ?_
    obtain ⟨h5, h6⟩ := isInducedBy_of_pos (k := k) (φ := -φ) hf hu
      ((neg_pos.2 h4).trans_eq (mul_neg _ _).symm)
    obtain ⟨e, he⟩ :=
      exists_equiv_isInducedBy hD T0 (Q0 := Set.univ) (fun _ _ => trivial) trivial hf
    have h7 := (ray_eq_iff _ _).1 (((he ⟨_, hf⟩ _).1 h1).symm.trans ((he ⟨_, hf⟩ _).1 h6))
    have h8 : (ιMulti ℝ _ k ⊗ₜ (-φ) : Line hD T0) = -(ιMulti ℝ _ k ⊗ₜ φ) :=
      TensorProduct.tmul_neg _ _
    rw [h8] at h7
    exact eq_zero_of_sameRay_self_neg h7
  · rintro ⟨r, ψ, Q, N, X, u, rfl, hu, h1⟩
    exact (isInducedBy_of_pos hf hu h1).2

/-- **The framings of a linear map `T`, up to relative sign one, are the orientations of its
determinant line** `⋀^p (ker T) ⊗ (⋀^q (coker T))^*`.  The first `q` rows of the matrix `X` combine
the vectors `ψ` of the framing to vectors of the cokernel, and each of the last `r` rows `x` belongs
to a solution `u` of the equation `T u + ∑ xⱼ ψⱼ = 0`.  The second determinant is that of the values
`Q u + N x` of the framing at the vectors `k` of the kernel and at these solutions. -/
theorem exists_equiv_ray_exteriorPower {Q0 : Set (U → ℝ)} {T : U0 →ₗ[ℝ] T0}
    (hT : ∀ u, (T u : V) = D u) (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (fun _ => 0) ∈ Q0)
    {f₀ : Border U V} (hf₀ : f₀.IsFraming D U0 T0 Q0) :
    ∃ (p q : ℕ) (_ : Basis (Fin p) ℝ T.ker) (_ : Basis (Fin q) ℝ (T0 ⧸ T.range))
      (e : (Quot fun f g : {f : Border U V // f.IsFraming D U0 T0 Q0} =>
        relSign D U0 T0 Q0 f.1 g.1 = 1) ≃
          Ray ℝ (⋀[ℝ]^p T.ker ⊗[ℝ] Dual ℝ (⋀[ℝ]^q (T0 ⧸ T.range)))),
      ∀ f k φ (h : ιMulti ℝ p k ⊗ₜ φ ≠ 0), e (Quot.mk _ f) = rayOfNeZero ℝ _ h ↔
        ∃ (r : ℕ) (ψ : Fin (q + r) → T0) (Q : U → Fin (p + r) → ℝ) (N X : Matrix _ _ ℝ)
          (u : Fin r → U0), f.1 = ⟨q + r, p + r, fun j => ψ j, Q, N⟩ ∧
          (∀ i, T (u i) + ∑ j, X (i.natAdd q) j • ψ j = 0) ∧
          0 < X.det * (of (Fin.append (fun i => Q (k i)) fun i =>
            Q (u i) + N *ᵥ X (i.natAdd q))).det *
              φ (ιMulti ℝ q fun i => Submodule.Quotient.mk (∑ j, X (i.castAdd r) j • ψ j)) := by
  have hD : IsLinearMap ℝ fun u : U0 => D u :=
    (funext hT : (fun u => (T u : V)) = _) ▸ (T0.subtype ∘ₗ T).isLinear
  have hK : T.ker = kernel hD := Submodule.ext fun u => by
    rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero, hT]; rfl
  have hR : T.range = image hD T0 := Submodule.ext fun t => by
    simp only [LinearMap.mem_range, Subtype.ext_iff, hT]; rfl
  have hu (t : T0) (u : U0) : T u + t = 0 ↔ D u + t = 0 := by
    rw [← Submodule.coe_eq_zero, Submodule.coe_add, hT]
  have := finite_kernel (hD := hD) hf₀
  have := finite_cokernel (hD := hD) hf₀
  simp only [hu, Submodule.coe_sum, Submodule.coe_smul]
  rw [hK, hR]
  obtain ⟨e, he⟩ := exists_equiv_isInducedBy hD T0 hQ h0 hf₀
  obtain ⟨e', he'⟩ := exists_equiv_exteriorPower (kernel hD) (T0 ⧸ image hD T0)
  exact ⟨_, _, finBasis ℝ _, finBasis ℝ _, e.trans e', fun f k φ h =>
    (e'.injective.eq_iff' (he' k φ h)).trans ((he f _).symm.trans
      (isInducedBy_iff ⟨f.2.1, fun _ => trivial, f.2.2.2⟩ h))⟩

end Supplements.DeterminantLine
