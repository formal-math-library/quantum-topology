/-
The positive representations of the fundamental group of the flat torus.
-/
import Canon.Lemmas.FundamentalGroup.FlatTorusHolonomy
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Torus.Winding
import Canon.Lemmas.StatementNotions.PairingForm.GroupIsomorphism
import Canon.Lemmas.StatementNotions.PairingForm.TorusQuotient
import Canon.Lemmas.Surface.FlatTorusClass

/-!
# Positive representations of the flat torus

The winding numbers identify the fundamental group of the torus `ℝ² / ℤ²` with `ℤ × ℤ`.  So by the
logarithms of their values at the two coordinate loops its positive representations in the
multiplicative group of the reals have the plane as smooth quotient, and for the standard
orientation the cup product of two velocities on the fundamental class is their area.

## Main results

* `StatementNotions.FlatTorusQuotient.isSmoothQuotient_flatLogs`: the quotient.
* `StatementNotions.FlatTorusQuotient.cupPairing_eq_areaForm`: the pairing on the fundamental class.
-/

noncomputable section

namespace StatementNotions.FlatTorusQuotient

open Goldman Goldman.TorusLog Manifold Manifold.FlatTorus TorusQuotient
open AlgebraicTopology
open scoped Manifold ContDiff

/-- The fundamental group of the flat torus; a product runs through the first loop first. -/
abbrev LoopGroup : Type := (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ

/-- The winding numbers identify the fundamental group of the flat torus with `ℤ × ℤ`. -/
def windings : LoopGroup ≃* Z2 where
  toFun γ := Multiplicative.ofAdd
    (Multiplicative.toAdd (windingEquiv 2 γ.unop 0), Multiplicative.toAdd (windingEquiv 2 γ.unop 1))
  invFun v := MulOpposite.op ((windingEquiv 2).symm
    ![Multiplicative.ofAdd v.toAdd.1, Multiplicative.ofAdd v.toAdd.2])
  left_inv γ := by
    refine MulOpposite.unop_injective ((windingEquiv 2).injective (funext fun i => ?_))
    rw [MulOpposite.unop_op, MulEquiv.apply_symm_apply]
    fin_cases i <;> rfl
  right_inv v := by
    simp
  map_mul' γ δ := by
    rw [MulOpposite.unop_mul, map_mul, Pi.mul_apply, Pi.mul_apply, mul_comm,
      mul_comm (windingEquiv 2 δ.unop 1)]
    rfl

/-- The value of a winding cocycle on a coordinate loop. -/
theorem windHom_coordClass (i j : Fin 2) :
    Torus.windHom i (Additive.ofMul (coordClass j)) = if i = j then 1 else 0 := by
  have := Manifold.FlatTorus.isPathConnected_torus 2
  have h0 : SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0) =
      SingularSimplex.ofPath (coordLoop (0 : Fin 2)) :=
    SingularSimplex.seg_eq_ofPath _ _ _ _ fun t => congrArg proj (by
      ext k
      fin_cases k <;> simp [pt])
  have h1 : SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1) =
      SingularSimplex.ofPath (coordLoop (1 : Fin 2)) :=
    SingularSimplex.seg_eq_ofPath _ _ _ _ fun t => congrArg proj (by
      ext k
      fin_cases k <;> simp [pt])
  rw [Torus.windHom, coordClass, singularCohomologyOneEquivHom_mk]
  fin_cases i <;> fin_cases j
  · rw [← windingCocycleOne_lower ℚ, h0]
    rfl
  · refine Eq.trans ?_ (windingCocycleOne_left ℚ)
    rw [h1]
    rfl
  · refine Eq.trans ?_ (windingCocycleTwo_lower ℚ)
    rw [h0]
    rfl
  · refine Eq.trans ?_ (windingCocycleTwo_left ℚ)
    rw [h1]
    rfl

/-- The winding cocycles are the winding numbers. -/
theorem windHom_eq (i : Fin 2) (γ : FundamentalGroup (FlatTorus 2) 0) :
    Torus.windHom i (Additive.ofMul γ) = ((Multiplicative.toAdd (windingEquiv 2 γ i) : ℤ) : ℚ) := by
  let f : FundamentalGroup (FlatTorus 2) 0 →* Multiplicative ℚ :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd (Torus.windHom i (Additive.ofMul γ)))
      fun a b => by rw [ofMul_mul, map_add, ofAdd_add]
  let k : FundamentalGroup (FlatTorus 2) 0 →* Multiplicative ℚ :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd ((windingEquiv 2 γ i).toAdd : ℚ))
      fun a b => by rw [map_mul, Pi.mul_apply, toAdd_mul, Int.cast_add, ofAdd_add]
  have hj (j : Fin 2) : f (coordClass j) = k (coordClass j) := by
    refine congrArg Multiplicative.ofAdd ((windHom_coordClass i j).trans ?_)
    rw [windingEquiv_coordClass, Pi.mulSingle_apply]
    split_ifs <;> simp
  exact congrArg Multiplicative.toAdd
    (DFunLike.congr_fun (monoidHom_ext_coordClass (hj 0) (hj 1)) γ)

/-- The classes of the two coordinate loops. -/
def loopA : LoopGroup := windings.symm genA

/-- The class of the second coordinate loop. -/
def loopB : LoopGroup := windings.symm genB

/-- The representations of the fundamental group of the flat torus with positive values at the
coordinate loops. -/
def flatPositive : Set (LoopGroup →* ℝˣ) := {φ | φ.comp windings.symm.toMonoidHom ∈ positive}

/-- The logarithms of the values of a positive representation at the coordinate loops. -/
def flatLogs (φ : flatPositive) : Plane := positiveLogs ⟨φ.1.comp windings.symm.toMonoidHom, φ.2⟩

/-- **The quotient.**  By their logarithms the positive representations of the fundamental group of
the flat torus have the plane as smooth quotient. -/
theorem isSmoothQuotient_flatLogs : IsSmoothQuotient 𝓘(ℝ, ℝ) (𝓡 2) flatPositive flatLogs :=
  isSmoothQuotient_comp_mulEquiv windings isSmoothQuotient_positiveLogs

/-- The logarithms of a smooth curve are smooth. -/
theorem contMDiffAt_flatLogs {a : ℝ → flatPositive} (hs : IsSmoothCurve 𝓘(ℝ, ℝ) fun t => (a t).1) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (flatLogs ∘ a) 0 :=
  contMDiffAt_logs (ρ := fun t => (a t).1.comp windings.symm.toMonoidHom)
    fun γ => hs.contMDiffAt (windings.symm γ)

/-- The derivative of the logarithms of a curve consists of the values of its velocity at the
coordinate loops. -/
theorem mfderiv_flatLogs {a : ℝ → flatPositive} (hs : IsSmoothCurve 𝓘(ℝ, ℝ) fun t => (a t).1) :
    @id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (flatLogs ∘ a) 0 (1 : ℝ)) =
      WithLp.toLp 2 ![@id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (a t).1) loopA),
        @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (a t).1) loopB)] := by
  obtain ⟨s, hs, h⟩ := hs
  exact mfderiv_positiveLogs (a := fun t => ⟨(a t).1.comp windings.symm.toMonoidHom, (a t).2⟩)
    ⟨s, hs, fun γ => h (windings.symm γ)⟩

/-- The positive representation with logarithms `x` at the coordinate loops. -/
def flatRep (x : Plane) : flatPositive := ⟨(rep x).comp windings.toMonoidHom, by
  show ((rep x).comp windings.toMonoidHom).comp windings.symm.toMonoidHom ∈ positive
  rw [comp_mulEquiv_comp_symm]
  exact rep_mem_positive x⟩

/-- The logarithms of the representation with given logarithms. -/
theorem flatLogs_flatRep (x : Plane) : flatLogs (flatRep x) = x :=
  (congrArg logs (comp_mulEquiv_comp_symm windings (rep x))).trans (logs_rep x)

/-- A straight line of logarithms: its velocity at the base point. -/
theorem exists_line (x X : Plane) : ∃ a : ℝ → flatPositive, a 0 = flatRep x ∧
    IsSmoothCurve 𝓘(ℝ, ℝ) (fun t => (a t).1) ∧
      @id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (flatLogs ∘ a) 0 (1 : ℝ)) = X := by
  have hl : ContDiff ℝ ∞ fun t : ℝ => x + t • X :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨fun t => flatRep (x + t • X), by simp, ⟨Set.univ, Filter.univ_mem,
    fun γ => ((contMDiff_rep (windings γ)).comp hl.contMDiff).contMDiffOn⟩, ?_⟩
  rw [show flatLogs ∘ (fun t : ℝ => flatRep (x + t • X)) = fun t : ℝ => x + t • X from
    funext fun t => flatLogs_flatRep _, mfderiv_eq_fderiv]
  have : HasDerivAt (fun t : ℝ => x + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add x
  exact this.deriv

/-- The winding number of a class in the direction `i`, as a real number. -/
def winding (i : Fin 2) (γ : LoopGroup) : ℝ :=
  ((Multiplicative.toAdd (windingEquiv 2 γ.unop i) : ℤ) : ℝ)

/-- Winding numbers are additive. -/
theorem winding_mul (i : Fin 2) (γ δ : LoopGroup) :
    winding i (γ * δ) = winding i γ + winding i δ := by
  simp only [winding, MulOpposite.unop_mul, map_mul, Pi.mul_apply, toAdd_mul, Int.cast_add]
  exact add_comm _ _

/-- **The fundamental class.**  The product of the winding numbers in the two directions has the
value `1` on it. -/
theorem linearCombination_winding {c : LoopGroup × LoopGroup →₀ ℤ}
    (hc : IsFundamentalGroupCycle (FlatTorus.orientation 2) 0 c) :
    Finsupp.linearCombination ℤ (fun ab => winding 0 ab.1 * winding 1 ab.2) c = 1 := by
  have := Manifold.FlatTorus.isPathConnected_torus 2
  have : IsManifold (𝓡 2) 1 (FlatTorus 2) := IsManifold.of_le (n := ∞) (by simp)
  have hz := FlatTorus.isFundamentalCycle_fundamentalCycle
  have h : Torus.cupNumber 0 1 c = 1 := by
    refine (hc.linearCombination_mul_eq_selfPairing (FlatTorus.orientation 2) (Torus.windHom 0)
      (Torus.windHom 1)).trans ?_
    simp only [Torus.windHom, if_pos, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    refine (Oriented.selfPairing_mk_eq _ _ (windingCocycleOne ℚ).2 (windingCocycleTwo ℚ).2
      isCompact_univ (fun σ hσ => absurd (Set.mem_univ _) (hσ (stdSimplex.vertex 0)))
      ⟨by rw [hz.boundary_eq_zero]; exact Submodule.zero_mem _, fun y _ =>
        hz.2.2 y BoundarylessManifold.isInteriorPoint⟩).trans
          ((linearCombination_cochainCup_fundamentalCycle _ _).trans ?_)
    rw [windingCocycleOne_lower, windingCocycleTwo_left, windingCocycleOne_left,
      windingCocycleTwo_lower]
    norm_num
  have h := congrArg (fun q : ℚ => (q : ℝ)) h
  simp only [Torus.cupNumber, windHom_eq, Finsupp.linearCombination_apply, Finsupp.sum] at h
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, winding]
  push_cast at h
  simpa [zsmul_eq_mul] using h

/-- The torus has a representative of its fundamental class. -/
theorem exists_cycle : ∃ c, IsFundamentalGroupCycle (FlatTorus.orientation 2) (0 : FlatTorus 2) c :=
  exists_isFundamentalGroupCycle _ Surface.flatTorusClosedOriented.isOfType

/-- An additive function on the fundamental group by its values at the coordinate loops. -/
theorem eq_winding {f : LoopGroup → ℝ} (hf : ∀ γ δ, f (γ * δ) = f γ + f δ) (γ : LoopGroup) :
    f γ = winding 0 γ * f loopA + winding 1 γ * f loopB := by
  let F : Additive LoopGroup →+ ℝ := AddMonoidHom.mk' (fun a => f a.toMul) fun a b => hf _ _
  have h := congrArg windings.symm (eq_zpow_mul_zpow (windings γ))
  rw [windings.symm_apply_apply, map_mul, map_zpow, map_zpow] at h
  have h1 : F (Additive.ofMul γ) = _ := congrArg (fun δ => F (Additive.ofMul δ)) h
  rw [ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    at h1
  exact h1

/-- **The pairing on the fundamental class** of two cocycles is the area of their values at the
coordinate loops, times the value of the form at `1`, `1`. -/
theorem cupPairing_eq_areaForm (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))
    (φ : LoopGroup →* ℝˣ) {c : LoopGroup × LoopGroup →₀ ℤ}
    (hc : IsFundamentalGroupCycle (FlatTorus.orientation 2) 0 c)
    {u v : LoopGroup → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ}
    (hu : ∀ γ δ, u (γ * δ) = u γ + LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (φ γ) (u δ))
    (hv : ∀ γ δ, v (γ * δ) = v γ + LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (φ γ) (v δ)) :
    cupPairing 𝓘(ℝ, ℝ) B φ c u v = B (1 : ℝ) (1 : ℝ) * areaForm
      ![WithLp.toLp 2 ![@id ℝ (u loopA), @id ℝ (u loopB)],
        WithLp.toLp 2 ![@id ℝ (v loopA), @id ℝ (v loopB)]] := by
  have hB (s t : ℝ) : (show LinearMap.BilinForm ℝ ℝ from B) s t =
      s * t * (show LinearMap.BilinForm ℝ ℝ from B) 1 1 := by
    let B' : LinearMap.BilinForm ℝ ℝ := B
    show B' s t = s * t * B' 1 1
    calc B' s t = B' (s • (1 : ℝ)) (t • (1 : ℝ)) := by simp
      _ = s * t * B' 1 1 := by
        rw [map_smul B', LinearMap.smul_apply, map_smul (B' 1), smul_eq_mul, smul_eq_mul]
        ring
  have key (w : LoopGroup → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)
      (hw : ∀ γ δ, w (γ * δ) = w γ + LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (φ γ) (w δ))
      (γ : LoopGroup) :
      @id ℝ (w γ) = winding 0 γ * @id ℝ (w loopA) + winding 1 γ * @id ℝ (w loopB) :=
    eq_winding (f := fun γ => @id ℝ (w γ)) (fun γ δ => by
      have h := hw γ δ
      rw [ad_eq] at h
      exact h) γ
  set K : ℝ := B (1 : ℝ) (1 : ℝ)
  set a : ℝ := @id ℝ (u loopA)
  set b : ℝ := @id ℝ (u loopB)
  set a' : ℝ := @id ℝ (v loopA)
  set b' : ℝ := @id ℝ (v loopB)
  have hs : cupPairing 𝓘(ℝ, ℝ) B φ c u v = Finsupp.linearCombination ℤ (fun ab =>
      (winding 0 ab.1 * a + winding 1 ab.1 * b) * (winding 0 ab.2 * a' + winding 1 ab.2 * b') * K)
        c := by
    rw [cupPairing, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun ab _ => congrArg _ ?_
    rw [ad_eq, ← key u hu, ← key v hv]
    exact hB _ _
  let h (γ : LoopGroup) : ℝ := -K * (a * a' / 2 * winding 0 γ ^ 2 + b * b' / 2 * winding 1 γ ^ 2 +
    b * a' * winding 0 γ * winding 1 γ)
  have h0 := hc.linearCombination_coboundary (FlatTorus.orientation 2)
    Surface.flatTorusClosedOriented.isOfType h
  have hf : (fun ab : LoopGroup × LoopGroup => (winding 0 ab.1 * a + winding 1 ab.1 * b) *
      (winding 0 ab.2 * a' + winding 1 ab.2 * b') * K) = fun ab =>
        K * (a * b' - b * a') * (winding 0 ab.1 * winding 1 ab.2) +
          (h ab.1 + h ab.2 - h (ab.1 * ab.2)) := funext fun ab => by
    simp only [h, winding_mul]
    ring
  have h1 := linearCombination_winding hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0 h1
  rw [hs, hf, Finsupp.linearCombination_apply, Finsupp.sum, areaForm_apply]
  simp only [zsmul_eq_mul] at h0 h1
  simp only [zsmul_eq_mul, mul_add, Finset.sum_add_distrib, h0, add_zero,
    mul_left_comm _ (K * (a * b' - b * a')), ← Finset.mul_sum, h1]
  simp

end StatementNotions.FlatTorusQuotient

end
