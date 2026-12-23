import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Lemmas.Supergeometry.LinePointPath
import Canon.Lemmas.Supergeometry.OddCoordinates

/-!
# Functions on the super line that do not change under odd shifts

An even function on `ℝ^{1|1}` with the coordinates `x` and `ξ` that does not change if `x` is
replaced by `x + ξη`, for a further odd coordinate `η`, is constant.

## Main results

* `Supermanifold.exists_eq_algebraMap_of_oddShift`: the function is constant.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open LineWitness (eq_algebraMap_of_even smoothEval_algebraMap)

/-- Smooth functions of a number and an element with square zero. -/
theorem smoothEval_add {S : Supermanifold.{u}} (t : ℝ) {e : S.functions ⊤} (he : e * e = 0)
    (k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    smoothEval (algebraMap ℝ _ t + e) k = algebraMap ℝ _ (k t) + deriv k t • e := by
  have hd (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : DifferentiableAt ℝ f t :=
    (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) t
  let φ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤ :=
    { toFun := fun f => algebraMap ℝ _ (f t) + deriv f t • e
      map_one' := by
        rw [show deriv (1 : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) t = 0 from deriv_const t 1, zero_smul, add_zero]
        exact map_one _
      map_mul' := fun f g => by
        rw [show deriv (f * g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) t = deriv f t * g t + f t * deriv g t from
          deriv_mul (hd f) (hd g), add_mul, mul_add, mul_add, smul_mul_smul_comm, he, smul_zero,
          add_zero, ← Algebra.commutes (g t) (deriv f t • e), ← Algebra.smul_def (f t) (_ • e),
          ← Algebra.smul_def (g t) (_ • e), smul_smul, smul_smul, add_assoc, ← add_smul,
          add_comm (f t * _), mul_comm (g t)]
        exact congrArg (· + _) (map_mul _ _ _)
      map_zero' := by
        rw [show deriv (0 : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) t = 0 from deriv_const t 0, zero_smul, add_zero]
        exact map_zero _
      map_add' := fun f g => by
        rw [show deriv (f + g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) t = deriv f t + deriv g t from
          deriv_add (hd f) (hd g), add_smul, add_add_add_comm]
        exact congrArg (· + _) (map_add _ _ _)
      commutes' := fun c => by
        rw [show deriv (algebraMap ℝ C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ c) t = 0 from deriv_const t c, zero_smul,
          add_zero]
        rfl }
  have h : φ lineCoord = algebraMap ℝ _ t + e :=
    congrArg (_ + ·) ((congrArg (· • e) (deriv_id t)).trans (one_smul ℝ e))
  exact (DFunLike.congr_fun (h ▸ eq_smoothEval φ) k).symm

theorem evalAt_smoothEval {S : Supermanifold.{u}} (a : S.functions ⊤)
    (k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (x : (⊤ : Opens S.space)) :
    S.evalAt x (smoothEval a k) = k (S.evalAt x a) := by
  let ev : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] ℝ :=
    { ContMDiffMap.evalRingHom (S.evalAt x a) with commutes' := fun _ => rfl }
  have h : (S.evalAt x).comp (smoothEval a) lineCoord = S.evalAt x a :=
    congrArg (S.evalAt x) (smoothEval_lineCoord a)
  exact DFunLike.congr_fun (algHom_ext_of_isNilpotent ((S.evalAt x).comp (smoothEval a)) ev _ h
    ⟨1, (pow_one _).trans (sub_eq_zero.2 h)⟩) k

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- With at most one odd coordinate, even functions with the same values are equal. -/
theorem eq_of_evalAt (hq : q ≤ 1) {a b : (superDomain p q W).functions ⊤}
    (ha : ((superDomain p q W).functions ⊤).parity a = a)
    (hb : ((superDomain p q W).functions ⊤).parity b = b)
    (h : ∀ x : (⊤ : Opens W), (superDomain p q W).evalAt (U := ⊤) x a =
      (superDomain p q W).evalAt (U := ⊤) x b) : a = b := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨_, x, hx, rfl⟩ := x
  have h' := (evalAt_superDomain (V := ⊤) ⟨x, hx⟩ a).symm.trans
    ((h ⟨x, hx⟩).trans (evalAt_superDomain (V := ⊤) ⟨x, hx⟩ b))
  exact (eq_algebraMap_of_even hq (congrFun (congrArg Subtype.val ha) _)).trans
    ((congrArg _ h').trans (eq_algebraMap_of_even hq (congrFun (congrArg Subtype.val hb) _)).symm)

/-- The line `ℝ` with `q` odd coordinates. -/
abbrev superLine (q : ℕ) : Supermanifold.{0} :=
  superDomain 1 q ⊤

/-- The even functions on `ℝ^{1|1}` are the smooth functions of the even coordinate. -/
theorem exists_eq_smoothEval {r : (superLine 1).functions ⊤}
    (hr : ((superLine 1).functions ⊤).parity r = r) :
    ∃ k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯, r = smoothEval (evenCoordinate 0) k := by
  let a : smoothFunctions (openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) :=
    applyForm ExteriorAlgebra.algebraMapInv.toLinearMap r
  have ha : ContDiff ℝ ∞ (extendByZero a.1) := contDiff_iff_contDiffAt.2 fun x =>
    contDiffAt_extendByZero a ⟨x, ⟨x, trivial⟩, trivial, rfl⟩
  let k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ := ⟨fun t => extendByZero a.1 (t • EuclideanSpace.single 0 1),
    contMDiff_iff_contDiff.2 (ha.comp (contDiff_id.smul contDiff_const))⟩
  have hk (x : EuclideanSpace ℝ (Fin 1)) : k (x 0) = extendByZero a.1 x := by
    refine congrArg (extendByZero a.1) (PiLp.ext fun i => ?_)
    simp [Subsingleton.elim i 0]
  refine ⟨k, eq_of_evalAt le_rfl hr (parity_smoothEval _ (parity_evenCoordinate 0) k) fun x => ?_⟩
  have h := (evalAt_smoothEval (S := superLine 1) (evenCoordinate 0) k x).trans
    ((congrArg k (evalAt_evenCoordinate (q := 1) (V := ⊤) x 0)).trans (hk x.1.1))
  exact (evalAt_superDomain (V := ⊤) x r).trans
    ((extendByZero_apply a.1 ⟨_, _, x.2, rfl⟩).symm.trans h.symm)

/-- An even function on `ℝ^{1|1}` with the coordinates `x` and `ξ` that does not change if `x` is
replaced by `x + ξη`, for a further odd coordinate `η`, is constant. -/
theorem exists_eq_algebraMap_of_oddShift {r : (superLine 1).functions ⊤}
    (hr : ((superLine 1).functions ⊤).parity r = r)
    (h : ∀ f g : Hom (superLine 2) (superLine 1),
      f.onGlobal (oddCoordinate 0) = oddCoordinate 0 →
      g.onGlobal (oddCoordinate 0) = oddCoordinate 0 →
      g.onGlobal (evenCoordinate 0) = f.onGlobal (evenCoordinate 0) +
        oddCoordinate 0 * oddCoordinate 1 → f.onGlobal r = g.onGlobal r) :
    ∃ c : ℝ, r = algebraMap ℝ _ c := by
  obtain ⟨k, rfl⟩ := exists_eq_smoothEval hr
  let e : (superLine 2).functions ⊤ := oddCoordinate 0 * oddCoordinate 1
  have he : ((superLine 2).functions ⊤).parity e = e := by
    rw [map_mul, parity_oddCoordinate, parity_oddCoordinate, neg_mul_neg]
  have h0 : (oddCoordinate 0 * oddCoordinate 0 : (superLine 2).functions ⊤) = 0 :=
    Subtype.ext (funext fun _ => ExteriorAlgebra.ι_sq_zero _)
  have he' : e * e = 0 := by
    rw [show e * e = oddCoordinate 0 * (oddCoordinate 1 * oddCoordinate 0) * oddCoordinate 1 by
      simp only [e, mul_assoc], ((superLine 2).functions ⊤).odd_comm _ _ (parity_oddCoordinate 1),
      parity_oddCoordinate, neg_mul, mul_neg, ← mul_assoc, h0, zero_mul, neg_zero, zero_mul]
  have hk (t : ℝ) : deriv k t = 0 := by
    let f : Hom (superLine 2) (superLine 1) := toDomain (fun _ => algebraMap ℝ _ t)
      (fun _ => oddCoordinate 0) (fun _ => AlgEquiv.commutes _ _) (fun _ => parity_oddCoordinate 0)
      fun x => ⟨EuclideanSpace.single 0 t, trivial, fun i => by
        rw [AlgHom.commutes, Subsingleton.elim i 0]
        simp⟩
    let g : Hom (superLine 2) (superLine 1) := toDomain (fun _ => algebraMap ℝ _ t + e)
      (fun _ => oddCoordinate 0) (fun _ => by rw [map_add, AlgEquiv.commutes, he])
      (fun _ => parity_oddCoordinate 0) fun x => ⟨EuclideanSpace.single 0 t, trivial, fun i => by
        have h₀ := congrArg ((superLine 2).evalAt x) he'
        rw [map_mul, map_zero, mul_self_eq_zero] at h₀
        rw [map_add, AlgHom.commutes, h₀, Subsingleton.elim i 0]
        simp⟩
    have hf : f.onGlobal (evenCoordinate 0) = algebraMap ℝ _ t :=
      toDomain_evenCoordinate _ _ _ _ _ 0
    have hg : g.onGlobal (evenCoordinate 0) = algebraMap ℝ _ t + e :=
      toDomain_evenCoordinate _ _ _ _ _ 0
    have h₁ := h f g (toDomain_oddCoordinate _ _ _ _ _ 0) (toDomain_oddCoordinate _ _ _ _ _ 0)
      (hg.trans (congrArg (· + e) hf.symm))
    rw [onGlobal_smoothEval, onGlobal_smoothEval, hf, hg, smoothEval_algebraMap,
      smoothEval_add t he', left_eq_add] at h₁
    exact (smul_eq_zero.1 h₁).resolve_right
      (oddCoordinate_mul_ne_zero (p := 1) (W := ⊤) ⟨0, trivial⟩ zero_ne_one)
  refine ⟨k 0, ?_⟩
  have hd := (contMDiff_iff_contDiff.1 k.contMDiff).differentiable (by simp)
  have hc : k = algebraMap ℝ _ (k 0) := ContMDiffMap.ext fun t =>
    is_const_of_deriv_eq_zero hd hk t 0
  rw [hc, AlgHom.commutes]
  rfl

end Supermanifold

end
