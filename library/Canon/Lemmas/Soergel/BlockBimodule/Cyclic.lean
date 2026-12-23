import Canon.Lemmas.Soergel.BlockBimodule.Staircase
import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Lemmas.Soergel.Symmetrizer.Conjugation
import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingMaps

/-!
# Maps out of the cyclic bimodule `R ⊗_S R`

A bimodule map out of `R ⊗_S R` is given by the image of `1 ⊗ 1`, which can be any element on
which `S` acts in the same way from both sides (`Soergel.subalgebraLift`).  Bimodule maps into a
complex of negative degree vanish if that complex has nothing there, and the endomorphisms of
`R ⊗_S R` of degree zero are scalars (`Soergel.exists_eq_smul_id_of_isBimodHom`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The left and the right action of polynomials commute. -/
theorem BimoduleComplex.lact_ract_comm (M : BimoduleComplex k n) (f g : MvPolynomial (Fin n) k)
    (m : M.carrier) : lact M f (ract M g m) = ract M g (lact M f m) :=
  (comp_lact M M (ract M g) (fun i m' =>
    (comp_ract M M (M.xl i) (fun j x => M.xl_xr_comm_apply i j x) g m').symm) f m).symm

/-- A polynomial of one degree acts on the right by that degree. -/
theorem BimoduleComplex.ract_mem_piece (M : BimoduleComplex k n) {d p q : ℤ}
    {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n d) {m : M.carrier}
    (hm : m ∈ M.piece p q) : ract M f m ∈ M.piece (p + d) q := by
  have key : ∀ e : Fin n →₀ ℕ, ∀ c : k,
      ract M (monomial e c) m ∈ M.piece (p + 2 * e.degree) q := by
    intro e
    induction e using Finsupp.induction with
    | zero => intro c; simpa [ract_C] using Submodule.smul_mem _ c hm
    | single_add j b e hj hb ih =>
      intro c
      rw [monomial_single_add, map_add, Finsupp.degree_single]
      clear hb
      induction b with
      | zero => simpa using ih c
      | succ b ihb =>
        rw [pow_succ, mul_right_comm, ract_mul_X,
          ← comp_ract M M (M.xr j) (fun i x => M.xr_comm_apply j i x)]
        have := M.xr_mem j _ _ _ ihb
        convert this using 2
        push_cast
        ring
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine sum_mem fun e he => ?_
  rw [← (mem_polyPiece_iff k n).mp hf e (MvPolynomial.mem_support_iff.mp he)]
  exact key e _

/-- A polynomial of negative degree vanishes. -/
theorem eq_zero_of_mem_neg {a : ℤ} (ha : a < 0) {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) : f = 0 := by
  rwa [polyPiece_eq_bot_of_neg k n ha, Submodule.mem_bot] at hf

section Lift

variable {S : Subalgebra k (MvPolynomial (Fin n) k)}

/-- The additive map out of `R ⊗_S R` that sends `f ⊗ g` to `f z g`. -/
def subalgebraLiftAddHom (M : BimoduleComplex k n) (z : M.carrier)
    (hz : ∀ s ∈ S, lact M s z = ract M s z) :
    MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k →+ M.carrier :=
  TensorProduct.liftAddHom
    { toFun := fun f =>
        { toFun := fun g => lact M f (ract M g z)
          map_zero' := by simp
          map_add' := fun x y => by simp }
      map_zero' := by ext g; simp
      map_add' := fun x y => by ext g; simp }
    (fun r f g => by
      change lact M (r.1 * f) (ract M g z) = lact M f (ract M (r.1 * g) z)
      rw [mul_comm r.1 f, map_mul, Module.End.mul_apply, lact_ract_comm M r.1, hz r.1 r.2,
        ← Module.End.mul_apply (ract M g), ← map_mul, mul_comm g r.1])

/-- The value of the additive map on a pure tensor. -/
theorem subalgebraLiftAddHom_tmul (M : BimoduleComplex k n) (z : M.carrier)
    (hz : ∀ s ∈ S, lact M s z = ract M s z) (f g : MvPolynomial (Fin n) k) :
    subalgebraLiftAddHom M z hz (f ⊗ₜ[S] g) = lact M f (ract M g z) := rfl

/-- The map out of `R ⊗_S R` that sends `f ⊗ g` to `f z g`. -/
def subalgebraLift (M : BimoduleComplex k n) (z : M.carrier)
    (hz : ∀ s ∈ S, lact M s z = ract M s z) :
    MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k →ₗ[k] M.carrier where
  toFun := subalgebraLiftAddHom M z hz
  map_add' := map_add _
  map_smul' a t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, RingHom.id_apply, smul_zero]
    | tmul f g =>
      have h : a • (f ⊗ₜ[S] g) = (a • f) ⊗ₜ[S] g := TensorProduct.smul_tmul' a f g
      rw [h, subalgebraLiftAddHom_tmul, subalgebraLiftAddHom_tmul, smul_eq_C_mul, map_mul,
        Module.End.mul_apply, lact_C, RingHom.id_apply]
    | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add]
      simp only [RingHom.id_apply, smul_add]

variable {M : BimoduleComplex k n} {z : M.carrier} {hz : ∀ s ∈ S, lact M s z = ract M s z}

/-- The value of the lift on a pure tensor. -/
theorem subalgebraLift_tmul (f g : MvPolynomial (Fin n) k) :
    subalgebraLift M z hz (f ⊗ₜ[S] g) = lact M f (ract M g z) := rfl

/-- The lift takes `1 ⊗ 1` to the chosen element. -/
theorem subalgebraLift_one : subalgebraLift M z hz ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] 1) = z := by
  rw [subalgebraLift_tmul, map_one, map_one]
  rfl

variable (hS : IsGradedSubalgebra S)

/-- The lift of an element of bidegree `(p, q)` is a bimodule map of that bidegree. -/
theorem isBimodHom_subalgebraLift {p q : ℤ} (hzm : z ∈ M.piece p q) :
    IsBimodHom (subalgebraTensor S hS) M p q (subalgebraLift M z hz) := by
  have hxl : ∀ (i : Fin n) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      subalgebraLift M z hz ((X i ⊗ₜ[S] 1) * t) = M.xl i (subalgebraLift M z hz t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, subalgebraLift_tmul, subalgebraLift_tmul,
        lact_X_mul]
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add]
  have hxr : ∀ (i : Fin n) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      subalgebraLift M z hz ((1 ⊗ₜ[S] X i) * t) = M.xr i (subalgebraLift M z hz t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, subalgebraLift_tmul, subalgebraLift_tmul,
        mul_comm, ract_mul_X, ← comp_ract M M (M.xr i) (fun j x => M.xr_comm_apply i j x),
        comp_lact M M (M.xr i) (fun j x => (M.xl_xr_comm_apply j i x).symm)]
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add]
  have hmem : ∀ (a : ℤ) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      t ∈ subalgebraTensorPiece S a → subalgebraLift M z hz t ∈ M.piece (a + p) q := by
    intro a t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨d, f, g, hf, hg, rfl⟩ := ht
      have := lact_mem_piece M hf (ract_mem_piece M hg hzm)
      rwa [show p + (a - d) + d = a + p by ring] at this
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  refine ⟨hxl, hxr, fun a b t ht => ?_⟩
  change t ∈ (if b = 0 then subalgebraTensorPiece S a else ⊥) at ht
  by_cases hb : b = 0
  · rw [if_pos hb] at ht
    subst hb
    rw [zero_add]
    exact hmem a t ht
  · rw [if_neg hb] at ht
    have h0 : t = 0 := (Submodule.mem_bot k).1 ht
    rw [h0]
    exact (map_zero (subalgebraLift M z hz)).symm ▸ zero_mem _

/-- The lift of a cycle is a chain map. -/
theorem isChainMap_subalgebraLift {p : ℤ} (hzm : z ∈ M.piece p 0) (hd : M.d z = 0) :
    IsChainMap (subalgebraTensor S hS) M p 0 (subalgebraLift M z hz) :=
  IsChainMap.of_comm (isBimodHom_subalgebraLift hS hzm) fun t => by
    change subalgebraLift M z hz 0 = M.d (subalgebraLift M z hz t)
    obtain ⟨t', rfl⟩ : ∃ t' : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k, t' = t :=
      ⟨t, rfl⟩
    rw [map_zero]
    symm
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [subalgebraLift_tmul, comp_lact M M M.d M.d_xl_apply, comp_ract M M M.d M.d_xr_apply,
        hd, map_zero, map_zero]
    | add x y hx hy =>
      exact ((congrArg M.d (map_add _ x y)).trans (map_add _ _ _)).trans (by rw [hx, hy, add_zero])

/-- A linear map out of `R ⊗_S R` that commutes with the variables on both sides sends `f ⊗ g` to
`f z g`, `z` the image of `1 ⊗ 1`. -/
theorem apply_tmul_of_commute
    (ψ : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k →ₗ[k] M.carrier)
    (hl : ∀ (i : Fin n) t, ψ ((X i ⊗ₜ[S] (1 : MvPolynomial (Fin n) k)) * t) = M.xl i (ψ t))
    (hr : ∀ (i : Fin n) t, ψ (((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] X i) * t) = M.xr i (ψ t))
    (f g : MvPolynomial (Fin n) k) :
    ψ (f ⊗ₜ[S] g) = lact M f (ract M g (ψ ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] 1))) := by
  have h1 : ∀ g : MvPolynomial (Fin n) k, ψ ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] g) =
      ract M g (ψ ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] 1)) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [ract_C, ← map_smul, ← TensorProduct.tmul_smul, smul_eq_C_mul, mul_one]
    | add p q hp hq => rw [TensorProduct.tmul_add, map_add, hp, hq, map_add, LinearMap.add_apply]
    | mul_X p j hp =>
      rw [mul_comm p, ← one_mul (1 : MvPolynomial (Fin n) k),
        ← Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr, hp, mul_comm, ract_mul_X,
        ← comp_ract M M (M.xr j) (fun i x => M.xr_comm_apply j i x)]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [lact_C, ← h1, ← map_smul, TensorProduct.smul_tmul', smul_eq_C_mul, mul_one]
  | add p q hp hq => rw [TensorProduct.add_tmul, map_add, hp, hq, map_add, LinearMap.add_apply]
  | mul_X p j hp =>
    have e : (p * X j) ⊗ₜ[S] g = (X j ⊗ₜ[S] (1 : MvPolynomial (Fin n) k)) * (p ⊗ₜ[S] g) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
    rw [e, hl, hp, mul_comm p, lact_X_mul]

/-- A bimodule map out of `R ⊗_S R` sends `f ⊗ g` to `f z g`, `z` the image of `1 ⊗ 1`. -/
theorem isBimodHom_apply_tmul {p q : ℤ} {φ : (subalgebraTensor S hS).carrier →ₗ[k] M.carrier}
    (hφ : IsBimodHom (subalgebraTensor S hS) M p q φ) (f g : MvPolynomial (Fin n) k) :
    φ (f ⊗ₜ[S] g) = lact M f (ract M g (φ ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] 1))) :=
  apply_tmul_of_commute φ (fun i t => hφ.xl i t) (fun i t => hφ.xr i t) f g

/-- An element of `R ⊗_S R`, as an element of the bimodule. -/
def ofSubalgebraTensor :
    MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k ≃ₗ[k] (subalgebraTensor S hS).carrier :=
  LinearEquiv.refl k _

/-- The differential of `R ⊗_S R` vanishes. -/
theorem subalgebraTensor_d_apply (m : (subalgebraTensor S hS).carrier) :
    (subalgebraTensor S hS).d m = 0 := rfl

/-- The left multiplications of `R ⊗_S R`. -/
theorem subalgebraTensor_xl (i : Fin n) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) :
    (subalgebraTensor S hS).xl i (ofSubalgebraTensor hS t) =
      ofSubalgebraTensor hS ((X i ⊗ₜ[S] (1 : MvPolynomial (Fin n) k)) * t) := rfl

/-- The right multiplications of `R ⊗_S R`. -/
theorem subalgebraTensor_xr (i : Fin n) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) :
    (subalgebraTensor S hS).xr i (ofSubalgebraTensor hS t) =
      ofSubalgebraTensor hS (((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] X i) * t) := rfl

/-- Left multiplication by a polynomial on `R ⊗_S R`. -/
theorem lact_ofSubalgebraTensor (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) :
    lact (subalgebraTensor S hS) f (ofSubalgebraTensor hS t) =
      ofSubalgebraTensor hS ((f ⊗ₜ[S] (1 : MvPolynomial (Fin n) k)) * t) := by
  induction f using MvPolynomial.induction_on generalizing t with
  | C a =>
    rw [lact_C, ← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      ← TensorProduct.smul_tmul', smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, TensorProduct.add_tmul, add_mul, map_add]
  | mul_X p j hp =>
    rw [lact_mul_X, subalgebraTensor_xl, hp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]

/-- Right multiplication by a polynomial on `R ⊗_S R`. -/
theorem ract_ofSubalgebraTensor (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) :
    ract (subalgebraTensor S hS) f (ofSubalgebraTensor hS t) =
      ofSubalgebraTensor hS (((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] f) * t) := by
  induction f using MvPolynomial.induction_on generalizing t with
  | C a =>
    rw [ract_C, ← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      TensorProduct.tmul_smul, smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, TensorProduct.tmul_add, add_mul, map_add]
  | mul_X p j hp =>
    rw [ract_mul_X, subalgebraTensor_xr, hp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]

/-- The element `1 ⊗ 1` of the bimodule `R ⊗_S R`. -/
def subalgebraOne : (subalgebraTensor S hS).carrier :=
  ofSubalgebraTensor hS ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] (1 : MvPolynomial (Fin n) k))

/-- Every pure tensor comes from `1 ⊗ 1`. -/
theorem ofSubalgebraTensor_tmul (f g : MvPolynomial (Fin n) k) :
    ofSubalgebraTensor hS (f ⊗ₜ[S] g) =
      ract (subalgebraTensor S hS) g (lact (subalgebraTensor S hS) f (subalgebraOne hS)) := by
  rw [subalgebraOne, lact_ofSubalgebraTensor, ract_ofSubalgebraTensor,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp

/-- The polynomials of `S` act on `1 ⊗ 1` in the same way from both sides. -/
theorem lact_subalgebraOne {s : MvPolynomial (Fin n) k} (hs : s ∈ S) :
    lact (subalgebraTensor S hS) s (subalgebraOne hS) =
      ract (subalgebraTensor S hS) s (subalgebraOne hS) := by
  rw [subalgebraOne, lact_ofSubalgebraTensor, ract_ofSubalgebraTensor,
    ← Algebra.TensorProduct.one_def, mul_one, mul_one]
  congr 1
  have h : (⟨s, hs⟩ : S) • (1 : MvPolynomial (Fin n) k) = s := mul_one s
  conv_lhs => rw [← h, TensorProduct.smul_tmul]
  rw [h]

/-- A bimodule map out of `R ⊗_S R` that vanishes on `1 ⊗ 1` vanishes. -/
theorem eq_zero_of_isBimodHom {p q : ℤ} {φ : (subalgebraTensor S hS).carrier →ₗ[k] M.carrier}
    (hφ : IsBimodHom (subalgebraTensor S hS) M p q φ)
    (h : φ ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] 1) = 0) : φ = 0 := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t', rfl⟩ : ∃ t' : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k, t' = t := ⟨t, rfl⟩
  induction t' using TensorProduct.induction_on with
  | zero => exact map_zero φ
  | tmul f g => rw [isBimodHom_apply_tmul hS hφ, h, map_zero, map_zero]; rfl
  | add x y hx hy =>
    exact ((map_add φ x y).trans (congrArg₂ (· + ·) hx hy)).trans (add_zero (0 : M.carrier))

/-- The element `1 ⊗ 1` has bidegree zero. -/
theorem one_tmul_one_mem_piece :
    ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] (1 : MvPolynomial (Fin n) k) :
      MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) ∈ subalgebraTensorPiece S 0 :=
  Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, by simpa using one_mem_polyPiece k n, rfl⟩

/-- The internal degrees of `R ⊗_S R` are not negative, and in degree zero there are only the
multiples of `1 ⊗ 1`. -/
theorem subalgebraTensorPiece_le {a : ℤ} {t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k}
    (ht : t ∈ subalgebraTensorPiece S a) :
    (a < 0 → t = 0) ∧ (a = 0 → ∃ c : k, t = c • ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] 1)) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · by_cases hp : p < 0
      · rw [eq_zero_of_mem_neg hp hf, TensorProduct.zero_tmul]
      · rw [eq_zero_of_mem_neg (show a - p < 0 by omega) hg, TensorProduct.tmul_zero]
    · rcases lt_trichotomy p 0 with hp | hp | hp
      · exact ⟨0, by rw [eq_zero_of_mem_neg hp hf, TensorProduct.zero_tmul, zero_smul]⟩
      · subst hp ha
        rw [sub_zero] at hg
        refine ⟨f.coeff 0 * g.coeff 0, ?_⟩
        rw [eq_C_of_mem_polyPiece_zero k n hf, eq_C_of_mem_polyPiece_zero k n hg]
        rw [← mul_one (C (f.coeff 0) : MvPolynomial (Fin n) k),
          ← mul_one (C (g.coeff 0) : MvPolynomial (Fin n) k), ← smul_eq_C_mul, ← smul_eq_C_mul,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
        simp
      · exact ⟨0, by
          rw [eq_zero_of_mem_neg (show a - p < 0 by omega) hg, TensorProduct.tmul_zero, zero_smul]⟩
  | zero => exact ⟨fun _ => rfl, fun _ => ⟨0, (zero_smul k _).symm⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨fun ha => by rw [hx.1 ha, hy.1 ha, add_zero], fun ha => ?_⟩
    obtain ⟨c, hc⟩ := hx.2 ha
    obtain ⟨d, hd⟩ := hy.2 ha
    exact ⟨c + d, by rw [hc, hd, add_smul]⟩
  | smul r x _ hx =>
    refine ⟨fun ha => by rw [hx.1 ha, smul_zero], fun ha => ?_⟩
    obtain ⟨c, hc⟩ := hx.2 ha
    exact ⟨r * c, by rw [hc, smul_smul]⟩

/-- The endomorphisms of `R ⊗_S R` of negative degree vanish. -/
theorem eq_zero_of_isBimodHom_of_neg {a : ℤ} (ha : a < 0)
    {φ : (subalgebraTensor S hS).carrier →ₗ[k] (subalgebraTensor S hS).carrier}
    (hφ : IsBimodHom (subalgebraTensor S hS) (subalgebraTensor S hS) a 0 φ) : φ = 0 := by
  refine eq_zero_of_isBimodHom hS hφ ?_
  have h := hφ.mem 0 0 ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] (1 : MvPolynomial (Fin n) k))
    one_tmul_one_mem_piece
  change _ ∈ (if (0 : ℤ) + 0 = 0 then subalgebraTensorPiece S (0 + a) else ⊥) at h
  rw [if_pos (add_zero 0), zero_add] at h
  exact (subalgebraTensorPiece_le h).1 ha

/-- The endomorphisms of `R ⊗_S R` of degree zero are scalars. -/
theorem exists_eq_smul_id_of_isBimodHom
    {φ : (subalgebraTensor S hS).carrier →ₗ[k] (subalgebraTensor S hS).carrier}
    (hφ : IsBimodHom (subalgebraTensor S hS) (subalgebraTensor S hS) 0 0 φ) :
    ∃ c : k, φ = c • LinearMap.id := by
  have h := hφ.mem 0 0 ((1 : MvPolynomial (Fin n) k) ⊗ₜ[S] (1 : MvPolynomial (Fin n) k))
    one_tmul_one_mem_piece
  change _ ∈ (if (0 : ℤ) + 0 = 0 then subalgebraTensorPiece S (0 + 0) else ⊥) at h
  rw [if_pos (add_zero 0), add_zero] at h
  obtain ⟨c, hc⟩ := (subalgebraTensorPiece_le h).2 rfl
  refine ⟨c, sub_eq_zero.1 (eq_zero_of_isBimodHom hS
    (hφ.sub ((IsBimodHom.id _).smul c)) ?_)⟩
  exact (LinearMap.sub_apply _ _ _).trans (sub_eq_zero.2 hc)

/-- The element `1 ⊗ 1` of the bimodule has bidegree zero. -/
theorem subalgebraOne_mem_piece :
    subalgebraOne hS ∈ (subalgebraTensor S hS).piece 0 0 :=
  one_tmul_one_mem_piece

end Lift

variable (k) in
/-- The generator `1 ⊗ 1` of a block bimodule. -/
def blockOne {ι : Type*} (c : Fin n → ι) : (blockBimodule k c).carrier :=
  subalgebraOne (isGradedSubalgebra_blockInvariants k c)

end Soergel
