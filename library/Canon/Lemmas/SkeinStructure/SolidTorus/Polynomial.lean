/-
The skein of the solid torus as a polynomial algebra.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.SkeinStructure.Interface.PowerSum
import Canon.Lemmas.SkeinStructure.SolidTorus.BoundaryAxis
import Canon.Lemmas.SkeinStructure.SolidTorus.Split
import Canon.Lemmas.SkeinStructure.SolidTorus.Triangular
import Canon.Lemmas.SkeinStructure.Spanning.AnnulusGeneration
import Canon.Lemmas.SkeinStructure.Spanning.HelixClosure
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Canon.Lemmas.SkeinStructure.TorusSkein.Collinear
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# `C` is the polynomial algebra on the curves `A_m`

Along `± (1, 0)` the boundary torus acts on the skein `C` of the solid torus by multiplication,
`P_(-k,0)` by the half turn of `P_k`.  So independence of the products of the operators `P_(m,0)`
is algebraic independence of these elements, and by triangularity that of the `A_m`.

## Main results

* `SkeinStructure.exists_algHom_turn`: the half turn of the annulus as an involution of `C`.
* `SkeinStructure.exists_turn_windingClosure`: it takes `A_k` to a multiple of `A_(-k)`.
* `SkeinStructure.adjoin_windingClosure_eq_top`: the `A_m`, `m ≠ 0`, generate `C`.
* `SkeinStructure.exists_algEquiv_windingClosure`: `C` is the polynomial algebra on the `A_m`.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Matrix Homfly Homfly.FramedAnnulus MvPolynomial

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The matrix of the half turn of the torus. -/
def axisReverse : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two_of]⟩

/-- The half turn of the annulus induces an involution of the algebra `C`, which is the value on
the empty link of gluing along the reversed first axis. -/
theorem exists_algHom_turn :
    ∃ T : AnnulusAlgebra v s →ₐ[K] AnnulusAlgebra v s, (∀ x, T (T x) = x) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : Skein.IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
          T (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _
            (fun i p => (annulusTurn (b i p).1, (b i p).2))
            (hb.comp_of_preserves (contMDiff_annulusTurn.prodMap contMDiff_id)
              (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn)) ∧
      ∀ x c, boundaryAction v s (TorusAlgebra.decorate _ _ _ axisReverse x) c = T x * c := by
  set M : AnnulusAlgebra v s →ₗ[K] AnnulusAlgebra v s :=
    FramedSkein.map (o := Skein.thickenedOrientation Skein.annulusOrientation)
      (o' := Skein.thickenedOrientation Skein.annulusOrientation) _ _ _
      (contMDiff_annulusTurn.prodMap contMDiff_id)
      (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn with hM
  obtain ⟨ρ, hρ⟩ := exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  have hmk : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : Skein.IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      M (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _
        (fun i p => (annulusTurn (b i p).1, (b i p).2))
        (hb.comp_of_preserves (contMDiff_annulusTurn.prodMap contMDiff_id)
          (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn) :=
    fun n b hb => FramedSkein.map_mk _ _ _ _ _ _ b hb
  have hact : ∀ x c, boundaryAction v s (TorusAlgebra.decorate _ _ _ axisReverse x) c = M x * c :=
      by
    intro x c
    rw [decorate_neg _ _ _ 1 axisReverse (by simp [axisReverse]) (by simp [axisReverse]) x]
    rw [boundaryAction_eq_collarAction]
    exact collarAction_decorate_one _ _ _ _ c
  have hval : ∀ x, M x = (ρ.comp (decorateAlgHom _ _ _ axisReverse)) x 1 := by
    intro x
    rw [← mul_one (M x), ← hact, boundaryAction_eq_collarAction]
    exact (LinearMap.congr_fun (LinearMap.congr_fun hρ _) _).symm
  have hop : ∀ x c, (ρ.comp (decorateAlgHom _ _ _ axisReverse)) x c = M x * c := fun x c => by
    rw [← hact, boundaryAction_eq_collarAction]
    exact LinearMap.congr_fun (LinearMap.congr_fun hρ _) _
  refine ⟨AlgHom.ofLinearMap M ?_ (fun x y => ?_), fun x => ?_, hmk, hact⟩
  · exact (hval 1).trans (LinearMap.congr_fun (map_one _) _)
  · rw [hval (x * y), map_mul, Module.End.mul_apply, ← hval y, hop]
  · have h : M.comp M = LinearMap.id := FramedSkein.hom_ext fun n b hb => by
      rw [LinearMap.comp_apply, hmk, hmk, LinearMap.id_apply]
      refine FramedSkein.mk_congr _ _ _ _
        (Skein.OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
      funext p
      simp [annulusTurn, Prod.map]
    exact LinearMap.congr_fun h x

/-- The reversed closure of a positive word depends on its length only. -/
theorem closureReversed_congr {a b : ℕ} (h : a = b) :
    (closureReversed (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
      (List.ofFn fun l : Fin (a - 1) => (l, true))) =
    closureReversed _ _ _ (List.ofFn fun l : Fin (b - 1) => (l, true)) := by
  subst h
  rfl

/-- The half turn takes `A_k` to a non-zero multiple of `A_(-k)`, `k > 0`: run backwards, the
turned helix of `k` turns is the helix itself, turned by a half turn in every meridian disc. -/
theorem exists_turn_windingClosure (T : AnnulusAlgebra v s →ₐ[K] AnnulusAlgebra v s)
    (hinv : ∀ x, T (T x) = x)
    (hT : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : Skein.IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
        T (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _
          (fun i p => (annulusTurn (b i p).1, (b i p).2))
          (hb.comp_of_preserves (contMDiff_annulusTurn.prodMap contMDiff_id)
            (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn))
    {k : ℕ} (hk : 0 < k) :
    ∃ μ : K, μ ≠ 0 ∧ T (windingClosure v s (k : ℤ)) = μ • windingClosure v s (-(k : ℤ)) := by
  have ha : IsUnit (↑v⁻¹ : K) := (v⁻¹).isUnit
  obtain ⟨r, hr, hmk⟩ := exists_algEquiv_reversal (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.annulusOrientation
  have hb := Spanning.isBandFamily_helixBand (k : ℤ)
  set y : AnnulusAlgebra v s := FramedSkein.mk _ _ _ _ _ hb with hy
  have hk' : windingClosure v s (k : ℤ) =
      closure _ _ _ (List.ofFn fun l : Fin (k - 1) => (l, true)) := by
    rw [windingClosure, if_pos (Int.natCast_nonneg k)]
    rfl
  have hk'' : windingClosure v s (-(k : ℤ)) =
      closureReversed _ _ _ (List.ofFn fun l : Fin (k - 1) => (l, true)) := by
    rw [windingClosure, if_neg (by omega)]
    exact closureReversed_congr v s (by simp)
  have hflip : r (windingClosure v s (k : ℤ)) = windingClosure v s (-(k : ℤ)) := by
    rw [hk', hk'']
    exact hmk _ _ (isBandFamily_braidBands _)
  have hS : ∀ S : Submodule K (AnnulusAlgebra v s),
      y ∈ S ↔ windingClosure v s (k : ℤ) ∈ S := fun S => by
    rw [hk']
    exact Spanning.helixClass_mem_iff_closure S ha hk
  -- the helix run backwards after the half turn is the helix, turned in the meridian discs
  have hrot : r (T y) ∈ Submodule.span K {y} := by
    have hC : Skein.Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u =>
        Spanning.annulusCurve (fun t => (k : ℝ) * t)
          (fun t => Real.cos (2 * Real.pi * t + u * Real.pi))
          (fun t => Real.sin (2 * Real.pi * t + u * Real.pi)) := by
      refine Spanning.isCoreFamily_annulusCurve (k := (k : ℤ)) (by fun_prop) (by fun_prop)
        (by fun_prop) (fun u t => by push_cast; ring) (fun u t => ?_) (fun u t => ?_)
        (fun u _ t hy hh => ?_) (fun u _ t t' hy hh _ => ?_)
      · rw [show 2 * Real.pi * (t + 1) + u * Real.pi = 2 * Real.pi * t + u * Real.pi + 2 * Real.pi
          by ring, Real.cos_add_two_pi]
      · rw [show 2 * Real.pi * (t + 1) + u * Real.pi = 2 * Real.pi * t + u * Real.pi + 2 * Real.pi
          by ring, Real.sin_add_two_pi]
      · have hθ : HasDerivAt (fun w => 2 * Real.pi * w + u * Real.pi) (2 * Real.pi * 1) t :=
          ((hasDerivAt_id t).const_mul (2 * Real.pi)).add_const _
        rw [hθ.cos.deriv] at hy
        rw [hθ.sin.deriv] at hh
        simp [Real.pi_ne_zero] at hy hh
        have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t + u * Real.pi)
        rw [hy, hh] at h3
        norm_num at h3
      · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj hy.symm hh.symm)
        exact ⟨m, by nlinarith [Real.pi_pos]⟩
    rw [hy, hT, hmk, ← Spanning.mk_mem_iff_of_isCoreFamily (Submodule.span K {y}) (by simp) ha hC
      hb _ (fun i t => ?_) fun i t => ?_]
    · exact Submodule.mem_span_singleton_self _
    · simp [Spanning.helixBand_core, Spanning.annulusCurve, Spanning.helixSign, hk]
    · simp [Spanning.helixBand_core, Spanning.annulusCurve, Spanning.helixSign, hk, annulusTurn,
        ← Circle.exp_neg, Real.cos_add_pi, Real.sin_add_pi]
  by_cases hA : windingClosure v s (k : ℤ) = 0
  · exact ⟨1, one_ne_zero, by rw [← hflip, hA, map_zero, map_zero, smul_zero]⟩
  · obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1
      ((hS (Submodule.span K {y})).1 (Submodule.mem_span_singleton_self y))
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1
      ((hS (Submodule.span K {windingClosure v s (k : ℤ)})).2
        (Submodule.mem_span_singleton_self _))
    obtain ⟨ν, hν⟩ := Submodule.mem_span_singleton.1 hrot
    have hTA : T (windingClosure v s (k : ℤ)) =
        (α * (ν * β)) • windingClosure v s (-(k : ℤ)) := by
      rw [← hflip, ← hr (T (windingClosure v s (k : ℤ))), ← map_smul]
      congr 1
      calc r (T (windingClosure v s (k : ℤ))) = α • r (T y) := by rw [← hα, map_smul, map_smul]
        _ = α • ν • β • windingClosure v s (k : ℤ) := by rw [← hν, hβ]
        _ = (α * (ν * β)) • windingClosure v s (k : ℤ) := by
          rw [smul_smul, smul_smul, mul_assoc]
    refine ⟨_, fun h0 => hA ?_, hTA⟩
    rw [← hinv (windingClosure v s (k : ℤ)), hTA, h0, zero_smul, map_zero]

/-- A linear map whose values at the monomials are independent is injective. -/
theorem injective_of_linearIndependent_monomial {ι V : Type*} [AddCommGroup V] [Module K V]
    (f : MvPolynomial ι K →ₗ[K] V)
    (h : LinearIndependent K fun d : ι →₀ ℕ => f (monomial d (1 : K))) : Function.Injective f := by
  have e : f = (Finsupp.linearCombination K fun d : ι →₀ ℕ => f (monomial d (1 : K))).comp
      (basisMonomials ι K).repr.toLinearMap := by
    refine (basisMonomials ι K).ext fun d => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self]
    simp
  rw [e, LinearMap.coe_comp]
  exact (linearIndependent_iff_injective_finsuppLinearCombination.1 h).comp
    (LinearEquiv.injective _)

/-- The curves `A_m`, `m ≠ 0`, generate the skein of the solid torus. -/
theorem adjoin_windingClosure_eq_top :
    Algebra.adjoin K (Set.range fun m : {m : ℤ // m ≠ 0} => windingClosure v s m) = ⊤ := by
  have ha : IsUnit (↑v⁻¹ : K) := (v⁻¹).isUnit
  refine Spanning.eq_top_of_helixClass_mem ha _ fun k => ?_
  set S : Submodule K (AnnulusAlgebra v s) := Subalgebra.toSubmodule (Algebra.adjoin K
    (Set.range fun m : {m : ℤ // m ≠ 0} => windingClosure v s m)) with hS
  have hA : ∀ m : ℤ, m ≠ 0 → windingClosure v s m ∈ S := fun m hm =>
    Algebra.subset_adjoin ⟨⟨m, hm⟩, rfl⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨p, hp, rfl⟩ : ∃ p : ℕ, 0 < p ∧ k = -(p : ℤ) := ⟨k.natAbs, by omega, by omega⟩
    refine (Spanning.helixClass_neg_mem_iff_closureReversed S ha hp).2 ?_
    have h := hA (-(p : ℤ)) (by omega)
    rw [windingClosure, if_neg (by omega)] at h
    rw [closureReversed_congr v s (a := p) (b := (-(p : ℤ)).natAbs) (by simp)]
    exact h
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (Spanning.helixClass_zero_mem_span (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) ha)
    rw [← hc]
    exact Subalgebra.smul_mem _ (one_mem _) _
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p : ℤ) := ⟨k.natAbs, by omega⟩
    refine (Spanning.helixClass_mem_iff_closure S ha (by omega)).2 ?_
    have h := hA (p : ℤ) (by omega)
    rwa [windingClosure, if_pos (by omega)] at h

variable {z : K} (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) z n →ₗ[K] AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) =
        τ p (SkeinAlgebra.ofBraid _ _ β) * windingClosure v s ((m - p : ℕ) + 1 : ℕ))

include hτ htr hblock in
/-- `C` is the polynomial algebra on the `A_m`, `m ≠ 0`, as soon as the ordered products
of the operators `P_(m,0)` are independent. -/
theorem exists_algEquiv_windingClosure [CharZero K] (hs : ∀ n : ℤ, s ^ n = 1 → n = 0)
    (P : ℤ → TorusAlgebra v s)
    (hP : ∀ m : ℤ, m ≠ 0 → TorusAlgebra.IsSlopePowerSum v s (m, 0) (P m))
    (hind : LinearIndependent K fun l : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} =>
      (l.1.map fun m => boundaryAction v s (P m)).prod) :
    ∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ m, Θ (X m) = windingClosure v s m := by
  classical
  let _ : CommRing (AnnulusAlgebra v s) :=
    { (inferInstance : Ring (AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  obtain ⟨T, hinv, hTmk, hTact⟩ := exists_algHom_turn v s
  let B : {m : ℤ // m ≠ 0} → AnnulusAlgebra v s := fun m => boundaryAction v s (P m.1) 1
  -- the operator of `P_(m,0)` multiplies by its value on the empty link, and this value
  have hB : ∀ (m : {m : ℤ // m ≠ 0}),
      (boundaryAction v s (P m.1) = LinearMap.mulLeft K (B m)) ∧
      (0 < m.1 → B m = powerSum v s m.1.natAbs) ∧
      (m.1 < 0 → B m = T (powerSum v s m.1.natAbs)) := by
    intro m
    rcases lt_or_gt_of_ne m.2 with hm | hm
    · have hsl : P m.1 = TorusAlgebra.decorate _ _ _ axisReverse (powerSum v s m.1.natAbs) :=
        isSlopePowerSum_unique v s (hP m.1 m.2)
          (isSlopePowerSum_decorate v s axisReverse (k := m.1.natAbs) (by omega)
            (Prod.ext (by simp [axisReverse, abs_of_neg hm]) (by simp [axisReverse]))
            fun j hj _ => pow_two_mul_ne_one (fun n hn h => hn (hs n h)) j hj)
      have e : B m = T (powerSum v s m.1.natAbs) := by simp only [B, hsl, hTact, mul_one]
      exact ⟨LinearMap.ext fun c => by rw [hsl, hTact, LinearMap.mulLeft_apply, e],
        fun h => absurd h (by omega), fun _ => e⟩
    · have hsl : P m.1 = TorusAlgebra.decorate _ _ _ 1 (powerSum v s m.1.natAbs) :=
        isSlopePowerSum_unique v s (hP m.1 m.2)
          (isSlopePowerSum_decorate v s 1 (k := m.1.natAbs) (by omega)
            (Prod.ext (by simp [abs_of_pos hm]) (by simp))
            fun j hj _ => pow_two_mul_ne_one (fun n hn h => hn (hs n h)) j hj)
      have hone : ∀ x c, boundaryAction v s (TorusAlgebra.decorate _ _ _ 1 x) c = x * c :=
        fun x c => by rw [boundaryAction_eq_collarAction]; exact collarAction_decorate_one _ _ _ x c
      have e : B m = powerSum v s m.1.natAbs := by simp only [B, hsl, hone, mul_one]
      exact ⟨LinearMap.ext fun c => by rw [hsl, hone, LinearMap.mulLeft_apply, e],
        fun _ => e, fun h => absurd h (by omega)⟩
  -- the values are algebraically independent
  let F : MvPolynomial {m : ℤ // m ≠ 0} K →ₐ[K] AnnulusAlgebra v s := aeval B
  have hF : Function.Injective F := by
    refine injective_of_linearIndependent_monomial F.toLinearMap
      (LinearIndependent.of_comp (LinearMap.mul K (AnnulusAlgebra v s)) ?_)
    let L : ({m : ℤ // m ≠ 0} →₀ ℕ) → {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} := fun d =>
      ⟨(d.toMultiset.map Subtype.val).sort, Multiset.pairwise_sort _ _, by simp⟩
    have hL : Function.Injective L := fun d d' h => by
      have h' := congrArg (fun l : List ℤ => (l : Multiset ℤ)) (Subtype.ext_iff.1 h)
      simp only [L, Multiset.sort_eq] at h'
      simpa using congrArg Multiset.toFinsupp (Multiset.map_injective Subtype.val_injective h')
    convert hind.comp L hL using 1
    funext d
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, F]
    have hmon : monomial d (1 : K) = (d.toMultiset.map X).prod := by
      rw [monomial_eq, C_1, one_mul, Finset.prod_multiset_map_count, Finsupp.prod,
        Finsupp.toFinset_toMultiset]
      simp only [Finsupp.count_toMultiset]
    rw [hmon, map_multiset_prod, Multiset.map_map]
    have hop : ∀ t : List {m : ℤ // m ≠ 0}, LinearMap.mul K (AnnulusAlgebra v s) (t.map B).prod =
        ((t.map Subtype.val).map fun m => boundaryAction v s (P m)).prod := fun t => by
      induction t with
      | nil => exact LinearMap.ext fun c => one_mul c
      | cons m t ih =>
        simp only [List.map_cons, List.prod_cons, ← ih, (hB m).1]
        exact LinearMap.ext fun c => mul_assoc _ _ _
    obtain ⟨t, ht, htl⟩ : ∃ t : List {m : ℤ // m ≠ 0},
        (t : Multiset _) = d.toMultiset ∧ t.map Subtype.val = (L d).1 := by
      have hne : ∀ a ∈ (L d).1, a ≠ 0 := fun a ha h => (L d).2.2 (h ▸ ha)
      refine ⟨(L d).1.attach.map fun a => ⟨a.1, hne a.1 a.2⟩,
        Multiset.map_injective Subtype.val_injective ?_, ?_⟩
      · rw [Multiset.map_coe, List.map_map]
        exact (congrArg _ (List.attach_map_subtype_val (L d).1)).trans (Multiset.sort_eq _ _)
      · rw [List.map_map]
        exact List.attach_map_subtype_val (L d).1
    rw [← ht, Multiset.map_coe, Multiset.prod_coe, ← htl, ← hop]
    congr 2
    exact List.map_congr_left fun a _ => by simp
  -- the values are triangular in the winding closures
  let G : MvPolynomial {m : ℤ // m ≠ 0} K →ₐ[K] AnnulusAlgebra v s :=
    aeval fun m => windingClosure v s m.1
  let A : ℕ → Subalgebra K (AnnulusAlgebra v s) := fun k =>
    Algebra.adjoin K (Set.range fun j : Fin (k - 1) => windingClosure v s (((j : ℕ) + 1 : ℕ) : ℤ))
  have hpos : ∀ k : ℕ, 0 < k →
      powerSum v s k - ((QuantumGroup.qInt s (k : ℤ))⁻¹ * (k : K)) • windingClosure v s (k : ℤ)
        ∈ A k := by
    intro k hk
    rw [powerSum_eq_smul_sum, mul_smul, ← smul_sub]
    exact Subalgebra.smul_mem _ (sum_closure_crossingWord_sub_mem v s τ hτ htr hblock k) _
  have hμ : ∀ k : ℕ, 0 < k → ∃ μ : K, μ ≠ 0 ∧
      T (windingClosure v s (k : ℤ)) = μ • windingClosure v s (-(k : ℤ)) := fun k hk =>
    exists_turn_windingClosure v s T hinv hTmk hk
  choose μ hμ0 hμT using hμ
  let c : {m : ℤ // m ≠ 0} → K := fun m =>
    (QuantumGroup.qInt s (m.1.natAbs : ℤ))⁻¹ * (m.1.natAbs : K) *
      if 0 < m.1 then 1 else μ m.1.natAbs (by have := m.2; omega)
  have hc : ∀ m, c m ≠ 0 := fun m => by
    have hk : 0 < m.1.natAbs := by have := m.2; omega
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (QuantumGroup.qInt_ne_zero s hs (by omega)))
      (Nat.cast_ne_zero.2 hk.ne')) ?_
    split_ifs
    exacts [one_ne_zero, hμ0 _ hk]
  have hG : Function.Injective G := by
    refine injective_of_triangular hF (fun m => m.1.natAbs) hc fun m => ?_
    have hk : 0 < m.1.natAbs := by have := m.2; omega
    simp only [F, G, aeval_X]
    rcases lt_or_gt_of_ne m.2 with hm | hm
    · have e : m.1 = -(m.1.natAbs : ℤ) := by omega
      rw [(hB m).2.2 hm]
      simp only [c, if_neg hm.not_gt]
      have h' : T (powerSum v s m.1.natAbs) -
          (((QuantumGroup.qInt s (m.1.natAbs : ℤ))⁻¹ * (m.1.natAbs : K) * μ _ hk)) •
            windingClosure v s m.1 ∈ (A m.1.natAbs).map T := by
        refine ⟨_, hpos _ hk, ?_⟩
        show T _ = _
        rw [map_sub, map_smul, hμT _ hk, smul_smul, ← e]
      rw [AlgHom.map_adjoin, ← Set.range_comp] at h'
      refine (Algebra.adjoin_le ?_) h'
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Function.comp_apply, hμT _ (Nat.succ_pos _)]
      have hj : (-(((j : ℕ) + 1 : ℕ) : ℤ)).natAbs < m.1.natAbs := by
        have := j.2
        omega
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self
        (⟨⟨-(((j : ℕ) + 1 : ℕ) : ℤ), by omega⟩, hj⟩ :
          {i : {i : ℤ // i ≠ 0} // i.1.natAbs < m.1.natAbs}))) _
    · have e : m.1 = (m.1.natAbs : ℤ) := by omega
      rw [(hB m).2.1 hm]
      simp only [c, if_pos hm, mul_one]
      have h' := hpos _ hk
      rw [show windingClosure v s (m.1.natAbs : ℤ) = windingClosure v s m.1 by rw [← e]] at h'
      refine (Algebra.adjoin_le ?_) h'
      rintro _ ⟨j, rfl⟩
      refine Algebra.subset_adjoin ⟨⟨⟨(((j : ℕ) + 1 : ℕ) : ℤ), by omega⟩, ?_⟩, rfl⟩
      show ((((j : ℕ) + 1 : ℕ) : ℤ)).natAbs < m.1.natAbs
      have := j.2
      omega
  have hsurj : Function.Surjective G := by
    rw [← AlgHom.range_eq_top, ← Algebra.map_top, ← adjoin_range_X, AlgHom.map_adjoin,
      ← Set.range_comp, ← adjoin_windingClosure_eq_top v s]
    congr 2
    funext m
    simp [G]
  exact ⟨AlgEquiv.ofBijective G ⟨hG, hsurj⟩, fun m => aeval_X _ m⟩

end SkeinStructure
