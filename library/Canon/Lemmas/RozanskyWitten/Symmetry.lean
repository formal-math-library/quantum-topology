/-
The class `Θ` is symmetric in its three tensor slots.
-/
import Canon.Lemmas.RozanskyWitten.Orderings

/-!
# Symmetry of `Θ`

* The lowered curvature minus its image under an exchange of two slots is `∂̄` of a tensor field:
  the torsion of the connection for the last two slots, the covariant derivative of the two-form
  for the first and the last.
* A representative with permuted slots is a representative, and some representative is symmetric.
-/

open scoped ContDiff Topology Manifold
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m : ℕ}

/-- Permutation of the slots of a tensor. -/
def permTensor (p : Equiv.Perm (Fin 3)) :
    CovariantTensor (Coord m) 3 →L[ℂ] CovariantTensor (Coord m) 3 :=
  (ContinuousMultilinearMap.domDomCongrₗᵢ ℂ (Coord m) ℂ
    p).toContinuousLinearEquiv.toContinuousLinearMap

theorem permTensor_apply (p : Equiv.Perm (Fin 3)) (t : CovariantTensor (Coord m) 3)
    (v : Fin 3 → Coord m) : permTensor p t v = t fun i => v (p i) := rfl

theorem permTensor_one (t : CovariantTensor (Coord m) 3) : permTensor 1 t = t := rfl

theorem permTensor_mul (p q : Equiv.Perm (Fin 3)) (t : CovariantTensor (Coord m) 3) :
    permTensor (p * q) t = permTensor p (permTensor q t) := rfl

/-- The pairing of a two-form as a linear function of the form. -/
def pairingHom : (Coord m [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] (Coord m →L[ℂ] Coord m →L[ℂ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := pairing
      map_add' := fun s t => by ext u v; simp
      map_smul' := fun c s => by ext u v; simp }

theorem pairingHom_apply (s : Coord m [⋀^Fin 2]→L[ℂ] ℂ) (u v : Coord m) :
    pairingHom s u v = s ![u, v] := rfl

/-- The derivative of a two-form as a tensor, the direction in the middle slot. -/
def derivTensor :
    (Coord m →L[ℂ] Coord m [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] CovariantTensor (Coord m) 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S => permTensor (Equiv.swap 0 1)
        (((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℂ).comp S).uncurryLeft)
      map_add' := fun S T => by ext v; rfl
      map_smul' := fun c S => by ext v; rfl }

theorem derivTensor_apply (S : Coord m →L[ℂ] Coord m [⋀^Fin 2]→L[ℂ] ℂ) (v : Fin 3 → Coord m) :
    derivTensor S v = S (v 1) ![v 0, v 2] := by
  show (S (v (Equiv.swap 0 1 0))) (Fin.tail fun i => v (Equiv.swap 0 1 i)) = _
  rw [Equiv.swap_apply_left]
  congr 1
  funext i
  fin_cases i
  · show v (Equiv.swap 0 1 1) = _
    rw [Equiv.swap_apply_right]; rfl
  · show v (Equiv.swap 0 1 2) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

variable (σ Γ) in
/-- The lowered torsion in the chart at `a`. -/
def torsionInChart (a : X) (z : Coord m) : CovariantTensor (Coord m) 3 :=
  permTensor (Equiv.swap 1 2) (lowerIndex (twoFormInChart a σ z) (christoffelInChart Γ a z)) -
    lowerIndex (twoFormInChart a σ z) (christoffelInChart Γ a z)

variable (σ Γ) in
/-- The covariant derivative of the two-form in the chart at `a`, the direction in the middle
slot. -/
def derivInChart (a : X) (z : Coord m) : CovariantTensor (Coord m) 3 :=
  derivTensor (fderiv ℂ (twoFormInChart a σ) z) +
    (permTensor (Equiv.swap 0 2) (lowerIndex (twoFormInChart a σ z) (christoffelInChart Γ a z)) -
      lowerIndex (twoFormInChart a σ z) (christoffelInChart Γ a z))

theorem contDiffAt_lowerChristoffel (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    ContDiffAt ℝ ∞
      (fun y => lowerIndex (twoFormInChart a σ y) (christoffelInChart Γ a y)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y => lowerIndexHom (twoFormInChart a σ y)) z :=
    ((lowerIndexHom.contDiff.contDiffAt.comp z
      (contDiffAt_twoFormInChart hσ hz)).restrict_scalars ℝ).of_le le_top
  exact ((ContinuousLinearMap.restrictScalarsL ℂ (Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
      (CovariantTensor (Coord m) 3) ℝ ℝ).contDiff.contDiffAt.comp z h1).clm_apply
    (contDiffAt_christoffel hΓ hz)

theorem contDiffAt_derivTensor (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    ContDiffAt ℂ ω (fun y => derivTensor (fderiv ℂ (twoFormInChart a σ) y)) z :=
  derivTensor.contDiff.contDiffAt.comp z
    ((contDiffAt_twoFormInChart hσ hz).fderiv_right (m := ω) le_rfl)

theorem contDiffOn_torsionInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (a : X) :
    ContDiffOn ℝ ∞ (torsionInChart σ Γ a) (extChartAt 𝓘(ℂ, Coord m) a).target := fun _ hz =>
  ((((permTensor (Equiv.swap 1 2)).restrictScalars ℝ).contDiff.contDiffAt.comp _
    (contDiffAt_lowerChristoffel hσ hΓ hz)).sub
      (contDiffAt_lowerChristoffel hσ hΓ hz)).contDiffWithinAt

theorem contDiffOn_derivInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (a : X) :
    ContDiffOn ℝ ∞ (derivInChart σ Γ a) (extChartAt 𝓘(ℂ, Coord m) a).target := fun _ hz =>
  ((((contDiffAt_derivTensor hσ hz).restrict_scalars ℝ).of_le le_top).add
    ((((permTensor (Equiv.swap 0 2)).restrictScalars ℝ).contDiff.contDiffAt.comp _
      (contDiffAt_lowerChristoffel hσ hΓ hz)).sub
        (contDiffAt_lowerChristoffel hσ hΓ hz))).contDiffWithinAt

theorem dbarAt_perm_sub (hσ : IsNondegenerateHolomorphicTwoForm σ) (hΓ : IsConnectionOneZero Γ)
    (p : Equiv.Perm (Fin 3)) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u : Coord m) :
    dbarAt (fun y => permTensor p (lowerIndex (twoFormInChart a σ y) (christoffelInChart Γ a y)) -
        lowerIndex (twoFormInChart a σ y) (christoffelInChart Γ a y)) z u =
      permTensor p (thetaInChart σ Γ a z u) - thetaInChart σ Γ a z u := by
  let P : CovariantTensor (Coord m) 3 →L[ℂ] CovariantTensor (Coord m) 3 :=
    permTensor p - ContinuousLinearMap.id ℂ _
  refine (dbarAt_clm P
    ((contDiffAt_lowerChristoffel hσ hΓ hz).differentiableAt (by simp)) u).trans ?_
  rw [show dbarAt (fun y => lowerIndex (twoFormInChart a σ y) (christoffelInChart Γ a y)) z u =
    thetaInChart σ Γ a z u from dbarAt_param (Ψ := fun p : Coord m ×
      (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) => lowerIndexHom (twoFormInChart a σ p.1) p.2)
    (lowerIndex (twoFormInChart a σ z)) (differentiableAt_lowerPair hσ hz _) (fun c => by simp)
    ((contDiffAt_christoffel hΓ hz).differentiableAt (by simp)) u]
  rfl

theorem torsionInChart_eq_chartChange {a b : X} {z : Coord m}
    (hz : z ∈ chartOverlap (E := Coord m) a b) (v : Fin 3 → Coord m) :
    torsionInChart σ Γ a z v =
      torsionInChart σ Γ b (chartChange a b z) fun i => chartChangeDeriv a b z (v i) := by
  simp only [torsionInChart, sub_apply, permTensor_apply, lowerIndex_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)]
  simp only [← pairing_apply]
  rw [← map_sub, ← map_sub, pairing_apply, pairing_apply, twoFormInChart_eq_chartChange hz,
    christoffelInChart_eq_chartChange Γ hz (v 2) (v 1),
    christoffelInChart_eq_chartChange Γ hz (v 1) (v 2), fderiv_fderiv_chartChange_symm hz (v 2)]
  congr 1
  funext i
  fin_cases i
  · rfl
  · show chartChangeDeriv a b z (chartChangeDeriv b a _ _ - chartChangeDeriv b a _ _) = _
    rw [← map_sub, chartDeriv_inv' hz, add_sub_add_left_eq_sub]
    rfl

theorem hasFDerivAt_pairing_chartChange (hσ : IsNondegenerateHolomorphicTwoForm σ) {a b : X}
    {z : Coord m} (hz : z ∈ chartOverlap (E := Coord m) a b) (d p w : Coord m) :
    fderiv ℂ (twoFormInChart a σ) z d ![p, w] =
      fderiv ℂ (twoFormInChart b σ) (chartChange a b z) (chartChangeDeriv a b z d)
          ![chartChangeDeriv a b z p, chartChangeDeriv a b z w] +
        twoFormInChart b σ (chartChange a b z)
          ![fderiv ℂ (fderiv ℂ (chartChange a b)) z d p, chartChangeDeriv a b z w] +
        twoFormInChart b σ (chartChange a b z)
          ![chartChangeDeriv a b z p, fderiv ℂ (fderiv ℂ (chartChange a b)) z d w] := by
  have hb := chartChange_mem_overlap hz
  have hσb := ((contDiffAt_twoFormInChart hσ hb.1).differentiableAt (by simp)).hasFDerivAt
  have hg := hasFDerivAt_chartChange hz
  have hJ := ((contDiffAt_chartDeriv hz).differentiableAt (by simp)).hasFDerivAt
  have e2 : fderiv ℂ (fderiv ℂ (chartChange a b)) z = fderiv ℂ (chartChangeDeriv a b) z :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap a b).mem_nhds hz) fun _ hy => fderiv_chartChange hy)
  have hRHS := (((pairingHom.hasFDerivAt.comp z (hσb.comp z hg)).clm_apply
    (hJ.clm_apply (hasFDerivAt_const p z))).clm_apply (hJ.clm_apply (hasFDerivAt_const w z)))
  have hLHS := (ContinuousAlternatingMap.apply ℂ (Coord m) ℂ ![p, w]).hasFDerivAt.comp z
    ((contDiffAt_twoFormInChart hσ hz.1).differentiableAt (by simp)).hasFDerivAt
  have e : (fun y => twoFormInChart a σ y ![p, w]) =ᶠ[𝓝 z] fun y =>
      pairingHom (twoFormInChart b σ (chartChange a b y)) (chartChangeDeriv a b y p)
        (chartChangeDeriv a b y w) :=
    Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy => by
      show twoFormInChart a σ y ![p, w] = _
      rw [twoFormInChart_eq_chartChange hy]
      show _ = twoFormInChart b σ _ ![_, _]
      congr 1
      funext i; fin_cases i <;> rfl
  have h := DFunLike.congr_fun (hLHS.unique (hRHS.congr_of_eventuallyEq e)) d
  simp only [ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply] at h
  rw [h, e2]
  simp [pairingHom_apply]
  abel

theorem derivInChart_eq_chartChange (hσ : IsNondegenerateHolomorphicTwoForm σ) {a b : X}
    {z : Coord m} (hz : z ∈ chartOverlap (E := Coord m) a b) (v : Fin 3 → Coord m) :
    derivInChart σ Γ a z v =
      derivInChart σ Γ b (chartChange a b z) fun i => chartChangeDeriv a b z (v i) := by
  have hs : ∀ s : Coord m [⋀^Fin 2]→L[ℂ] ℂ, ∀ p w : Coord m, s ![p, w] = -s ![w, p] :=
      fun s p w => by
    rw [twoForm_apply_eq, twoForm_apply_eq, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun (transpose_twoFormMatrix s) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this]
    ring
  have key : ∀ p x y : Coord m,
      twoFormInChart a σ z ![p, christoffelInChart Γ a z x y] =
        twoFormInChart b σ (chartChange a b z)
            ![chartChangeDeriv a b z p, fderiv ℂ (fderiv ℂ (chartChange a b)) z x y] +
          twoFormInChart b σ (chartChange a b z) ![chartChangeDeriv a b z p,
            christoffelInChart Γ b (chartChange a b z) (chartChangeDeriv a b z x)
              (chartChangeDeriv a b z y)] := fun p x y => by
    rw [← pairing_apply, ← pairing_apply (twoFormInChart b σ _),
      ← pairing_apply (twoFormInChart b σ _), ← map_add, pairing_apply, pairing_apply,
      twoFormInChart_eq_chartChange hz, christoffelInChart_eq_chartChange Γ hz]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact chartDeriv_inv' hz _
  simp only [derivInChart, add_apply, sub_apply, permTensor_apply, lowerIndex_apply,
    derivTensor_apply, hasFDerivAt_pairing_chartChange hσ hz, key, Equiv.swap_apply_left,
    Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)]
  rw [hs _ (fderiv ℂ (fderiv ℂ (chartChange a b)) z (v 1) (v 0)) (chartChangeDeriv a b z (v 2))]
  ring

variable (σ Γ) in
/-- A permutation of the slots changes the lowered curvature by `∂̄` of a tensor field. -/
def HasPrimitive (p : Equiv.Perm (Fin 3)) : Prop :=
  ∃ ψ : X → CovariantTensor (Coord m) 3,
    (∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target) ∧
      ∀ x u, permTensor p (thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u) -
          thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u =
        dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, Coord m) x x) u

theorem hasPrimitive_of_family {p : Equiv.Perm (Fin 3)}
    {F : X → Coord m → CovariantTensor (Coord m) 3}
    (hF : ∀ a b : X, ∀ z ∈ chartOverlap (E := Coord m) a b, ∀ v : Fin 3 → Coord m,
      F a z v = F b (chartChange a b z) fun i => chartChangeDeriv a b z (v i))
    (hs : ∀ a : X, ContDiffOn ℝ ∞ (F a) (extChartAt 𝓘(ℂ, Coord m) a).target)
    (hd : ∀ x u, dbarAt (F x) (extChartAt 𝓘(ℂ, Coord m) x x) u =
      permTensor p (thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u) -
        thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u) :
    HasPrimitive σ Γ p := by
  refine ⟨fun x => F x (extChartAt 𝓘(ℂ, Coord m) x x),
    fun a => (hs a).congr fun z hz => tensorFieldInChart_of_family hF hz, fun x u => ?_⟩
  rw [Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
    ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x))
    fun _ hy => tensorFieldInChart_of_family hF hy), hd]

theorem hasPrimitive_swap_one_two (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) : HasPrimitive σ Γ (Equiv.swap 1 2) :=
  hasPrimitive_of_family (F := torsionInChart σ Γ)
    (fun _ _ _ hz v => torsionInChart_eq_chartChange hz v) (contDiffOn_torsionInChart hσ hΓ)
    fun x u => dbarAt_perm_sub hσ hΓ _ (mem_extChartAt_target x) u

theorem hasPrimitive_swap_zero_two (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) : HasPrimitive σ Γ (Equiv.swap 0 2) := by
  refine hasPrimitive_of_family (F := derivInChart σ Γ)
    (fun _ _ _ hz v => derivInChart_eq_chartChange hσ hz v) (contDiffOn_derivInChart hσ hΓ)
    fun x u => ?_
  have hd := contDiffAt_derivTensor hσ (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x)
  have hC := contDiffAt_lowerChristoffel hσ hΓ (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x)
  have h := dbarAt_add (f := fun y => derivTensor (fderiv ℂ (twoFormInChart x σ) y))
    (g := fun y => permTensor (Equiv.swap 0 2)
        (lowerIndex (twoFormInChart x σ y) (christoffelInChart Γ x y)) -
      lowerIndex (twoFormInChart x σ y) (christoffelInChart Γ x y))
    ((hd.differentiableAt (by simp)).restrictScalars ℝ)
    (((((permTensor (Equiv.swap 0 2)).restrictScalars ℝ).contDiff.contDiffAt.comp _ hC).sub
      hC).differentiableAt (by simp))
  rw [dbarAt_eq_zero (hd.differentiableAt (by simp)), zero_add] at h
  refine (DFunLike.congr_fun h u).trans ?_
  exact dbarAt_perm_sub hσ hΓ _ (mem_extChartAt_target x) u

theorem tensorFieldInChart_add_perm (p : Equiv.Perm (Fin 3))
    (ψ ψ' : X → CovariantTensor (Coord m) 3) (a : X) (z : Coord m) :
    tensorFieldInChart a (fun x => permTensor p (ψ x) + ψ' x) z =
      permTensor p (tensorFieldInChart a ψ z) + tensorFieldInChart a ψ' z := by
  ext v
  rfl

theorem HasPrimitive.mul {p q : Equiv.Perm (Fin 3)} (hp : HasPrimitive σ Γ p)
    (hq : HasPrimitive σ Γ q) : HasPrimitive σ Γ (p * q) := by
  obtain ⟨ψ, hψ, hd⟩ := hp
  obtain ⟨ψ', hψ', hd'⟩ := hq
  refine ⟨fun x => permTensor p (ψ' x) + ψ x, fun a => ?_, fun x u => ?_⟩
  · exact ((((permTensor p).restrictScalars ℝ).contDiff.comp_contDiffOn (hψ' a)).add
      (hψ a)).congr fun z _ => tensorFieldInChart_add_perm p ψ' ψ a z
  · have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x)
    have h1 := ((hψ' x).contDiffAt hn).differentiableAt (by simp)
    have h2 := ((hψ x).contDiffAt hn).differentiableAt (by simp)
    rw [show tensorFieldInChart x (fun x => permTensor p (ψ' x) + ψ x) =
      (fun z => permTensor p (tensorFieldInChart x ψ' z)) + tensorFieldInChart x ψ from
        funext (tensorFieldInChart_add_perm p ψ' ψ x),
      dbarAt_add (f := fun z => permTensor p (tensorFieldInChart x ψ' z))
        ((permTensor p).differentiableAt.restrictScalars ℝ |>.comp _ h1) h2,
      add_apply, dbarAt_clm _ h1, ← hd', ← hd, map_sub, permTensor_mul]
    abel

theorem hasPrimitive (hσ : IsNondegenerateHolomorphicTwoForm σ) (hΓ : IsConnectionOneZero Γ)
    (p : Equiv.Perm (Fin 3)) : HasPrimitive σ Γ p := by
  have h12 := hasPrimitive_swap_one_two hσ hΓ
  have h02 := hasPrimitive_swap_zero_two hσ hΓ
  have cases : ∀ p : Equiv.Perm (Fin 3), p = Equiv.swap 1 2 * Equiv.swap 1 2 ∨
      p = Equiv.swap 1 2 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 1 2 * Equiv.swap 0 2 ∨
      p = Equiv.swap 0 2 * Equiv.swap 1 2 ∨
      p = Equiv.swap 1 2 * Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
  rcases cases p with h | h | h | h | h | h <;> rw [h]
  exacts [h12.mul h12, h12, h02, h12.mul h02, h02.mul h12, (h12.mul h02).mul h12]

theorem slotOfForm_addRaised (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {ψ : X → CovariantTensor (Coord m) 3}
    (hψ : ∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target)
    (x : X) :
    slotOfForm (thetaForm σ (addRaised σ Γ ψ)) x =
      thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) +
        dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, Coord m) x x) := by
  have h := dbarAt_connectionDiff hσ hΓ (isConnectionOneZero_addRaised hσ hΓ hψ)
    (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x)
  rw [connectionDiff_addRaised hσ] at h
  rw [slotOfForm_thetaForm, h, add_sub_cancel]

/-- A representative with permuted slots is a representative. -/
theorem IsThetaRepresentative.perm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (h : IsThetaRepresentative σ Φ) (p : Equiv.Perm (Fin 3)) :
    IsThetaRepresentative σ fun x =>
      ((ContinuousMultilinearMap.domDomCongrₗᵢ ℂ (Coord m) ℂ
          p).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
            ℝ).compContinuousAlternatingMap (Φ x) := by
  obtain ⟨Γ, hΓ, rfl⟩ := (isThetaRepresentative_iff hσ).1 h
  obtain ⟨ψ, hψ, hd⟩ := hasPrimitive hσ hΓ p
  have h' := isConnectionOneZero_addRaised hσ hΓ hψ
  refine (isThetaRepresentative_iff hσ).2 ⟨_, h', ?_⟩
  funext x
  rw [thetaForm_eq (addRaised σ Γ ψ), thetaForm_eq Γ]
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  show permTensor p (thetaInChart σ Γ x _ (v 0)) =
    thetaInChart σ (addRaised σ Γ ψ) x (extChartAt 𝓘(ℂ, Coord m) x x) (v 0)
  have h2 := DFunLike.congr_fun (slotOfForm_addRaised hσ hΓ hψ x) (v 0)
  rw [slotOfForm_thetaForm] at h2
  rw [h2, add_apply, ← hd x (v 0), add_sub_cancel]

/-- Some representative is symmetric in its slots. -/
theorem exists_symmetric_representative (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) :
    ∃ Γ', IsConnectionOneZero Γ' ∧ IsSymmetricSlot (slotOfForm (thetaForm σ Γ')) := by
  choose ψ hψ hd using fun p => hasPrimitive (σ := σ) hσ hΓ p
  let Ψ : X → CovariantTensor (Coord m) 3 := fun x => (6 : ℂ)⁻¹ • ∑ p, ψ p x
  have hread : ∀ a z, tensorFieldInChart a Ψ z =
      (6 : ℂ)⁻¹ • ∑ p, tensorFieldInChart a (ψ p) z := fun a z => by
    show tensorPullback 3 _ ((6 : ℂ)⁻¹ • ∑ p, ψ p _) = _
    rw [map_smul, map_sum]
    rfl
  have hΨ : ∀ a : X,
      ContDiffOn ℝ ∞ (tensorFieldInChart a Ψ) (extChartAt 𝓘(ℂ, Coord m) a).target := fun a =>
    ((ContDiffOn.sum fun p _ => hψ p a).const_smul ((6 : ℂ)⁻¹)).congr fun z _ => hread a z
  refine ⟨addRaised σ Γ Ψ, isConnectionOneZero_addRaised hσ hΓ hΨ, fun x u q v => ?_⟩
  let θ := thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) u
  have hd6 : dbarAt (tensorFieldInChart x Ψ) (extChartAt 𝓘(ℂ, Coord m) x x) u =
      (6 : ℂ)⁻¹ • ∑ p, (permTensor p θ - θ) := by
    have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x)
    have hdiff : ∀ p, DifferentiableAt ℝ (tensorFieldInChart x (ψ p))
        (extChartAt 𝓘(ℂ, Coord m) x x) :=
      fun p => ((hψ p x).contDiffAt hn).differentiableAt (by simp)
    have hsum : DifferentiableAt ℝ (fun z => ∑ p, tensorFieldInChart x (ψ p) z)
        (extChartAt 𝓘(ℂ, Coord m) x x) :=
      DifferentiableAt.fun_sum fun p _ => hdiff p
    simp only [θ, hd]
    rw [show tensorFieldInChart x Ψ = fun z => (6 : ℂ)⁻¹ • ∑ p, tensorFieldInChart x (ψ p) z from
      funext (hread x), dbarAt_apply, fderiv_fun_const_smul hsum]
    simp only [smul_apply, fderiv_fun_sum fun p _ => hdiff p, sum_apply, dbarAt_apply,
      Finset.smul_sum, smul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    module
  have hval : slotOfForm (thetaForm σ (addRaised σ Γ Ψ)) x u =
      (6 : ℂ)⁻¹ • ∑ p, permTensor p θ := by
    rw [slotOfForm_addRaised hσ hΓ hΨ, add_apply, hd6, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num [Nat.factorial, θ]
  rw [hval]
  simp only [smul_apply, sum_apply, permTensor_apply, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun p => rfl

end RozanskyWitten

end
