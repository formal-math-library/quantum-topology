import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Constancy
import Canon.Other.Proofs.Lemmas.Knot.WindingParity.OutsideMap

/-!
# The parity of the winding along the motion of a column

Outside the disc of a column the motion carries the first shadow forward onto the last and keeps
the orientation of the plane, so it keeps the colours of the ends there.

## Main results

* `Canon.LinkCobordism.ColumnMotion.outsideMap`: the motion as a map outside the disc;
* `Canon.LinkCobordism.ColumnMotion.endColour_spaceMap`: colours of ends are kept outside.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

namespace LinkCobordism.ColumnMotion

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}
  (M : T.ColumnMotion c r c₀ ρ a b)

/-- The flow of the plane from the first time on, as a map of time and point. -/
def planePath (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  shadowPoint (M.flow (z.1 - a) (!₂[z.2.1, z.2.2, 0], a))

lemma contDiff_planePath : ContDiff ℝ ∞ M.planePath := by
  have h : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => (!₂[z.2.1, z.2.2, 0] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp [contDiff_snd.fst, contDiff_snd.snd, contDiff_const]
  exact ((shadowTime.contDiff.comp (M.contDiff_flow.comp
    ((contDiff_fst.sub contDiff_const).prodMk (h.prodMk contDiff_const)))).fst :)

lemma planePath_eq (σ : ℝ) (P : ℝ × ℝ) : M.planePath (σ, P) = (M.planeFlow (σ - a) (P, a)).1 := by
  rw [planePath, M.shadowPoint_flow]
  simp [shadowPoint]

/-- **The motion of the plane keeps its orientation.** -/
lemma exists_hasDerivAt_planeMap (hab : a ≤ b) (P v n : ℝ × ℝ) (hvn : 0 < Link.planeCross v n) :
    ∃ v' n' : ℝ × ℝ, HasDerivAt (fun h : ℝ => M.planeMap (P + h • v)) v' 0 ∧
      HasDerivAt (fun h : ℝ => M.planeMap (P + h • n)) n' 0 ∧ 0 < Link.planeCross v' n' := by
  have hG := M.contDiff_planePath
  let D : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ w => fderiv ℝ M.planePath (σ, P) (0, w)
  have hD : ∀ σ w, HasDerivAt (fun h : ℝ => M.planePath (σ, P + h • w)) (D σ w) 0 := fun σ w => by
    have h := (hG.differentiable (by simp) (σ, P)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) σ).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add P)) (by simp)
    simpa [D, Function.comp_def] using h
  have hlin : ∀ σ w w' (x : ℝ), D σ (w - x • w') = D σ w - x • D σ w' := fun σ w w' x => by
    simp only [D]
    rw [← map_smul, ← map_sub]
    simp
  have hinj : ∀ σ w, D σ w = 0 → w = 0 := fun σ w h0 => by
    let B : ℝ × ℝ → ℝ × ℝ := fun Q => shadowPoint (M.flow (-(σ - a)) (!₂[Q.1, Q.2, 0], σ))
    have hB : Differentiable ℝ B := by
      have h : ContDiff ℝ ∞ fun Q : ℝ × ℝ => (!₂[Q.1, Q.2, 0] : EuclideanSpace ℝ (Fin 3)) :=
        contDiff_euclidean.2 fun i => by
          fin_cases i <;> simp [contDiff_fst, contDiff_snd, contDiff_const]
      exact ((shadowTime.contDiff.comp (M.contDiff_flow.comp
        (contDiff_const.prodMk (h.prodMk contDiff_const)))).fst :).differentiable (by simp)
    have hBA : ∀ Q, B (M.planePath (σ, Q)) = Q := fun Q => by
      simp only [B, M.shadowPoint_flow, M.planePath_eq]
      have e : ((M.planeFlow (σ - a) (Q, a)).1, σ) = M.planeFlow (σ - a) (Q, a) :=
        Prod.ext rfl (by rw [M.planeFlow_time]; ring)
      simp only [shadowPoint]
      rw [show ((!₂[(M.planeFlow (σ - a) (Q, a)).1.1, (M.planeFlow (σ - a) (Q, a)).1.2, (0 : ℝ)] :
          EuclideanSpace ℝ (Fin 3)) 0, (!₂[(M.planeFlow (σ - a) (Q, a)).1.1,
          (M.planeFlow (σ - a) (Q, a)).1.2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 1) =
          (M.planeFlow (σ - a) (Q, a)).1 by simp]
      rw [e, ← M.planeFlow_add, neg_add_cancel, M.planeFlow_zero]
    have h1 := (hB _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD σ w)
    rw [h0, map_zero] at h1
    simp only [Function.comp_def, hBA] at h1
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add P |>.unique h1
  let f : ℝ → ℝ := fun σ => Link.planeCross (D σ v) (D σ n)
  have hf : Continuous f := by
    have h : ∀ w, Continuous fun σ => D σ w := fun w =>
      ((hG.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    have := h v
    have := h n
    simp only [f, Link.planeCross]
    fun_prop
  have hne : ∀ σ, f σ ≠ 0 := fun σ h0 => by
    have hv0 : v ≠ 0 := fun h => by simp [h, Link.planeCross] at hvn
    set x := D σ v
    set y := D σ n
    have hx : x ≠ 0 := fun h => hv0 (hinj σ v h)
    obtain ⟨α, hα⟩ : ∃ α : ℝ, y = α • x := by
      have h0' : x.1 * y.2 - x.2 * y.1 = 0 := h0
      by_cases hx1 : x.1 = 0
      · have hx2 : x.2 ≠ 0 := fun h => hx (Prod.ext hx1 h)
        refine ⟨y.2 / x.2, Prod.ext ?_ ?_⟩
        · simp [hx1, hx2] at h0'
          simp [hx1, h0']
        · simp [div_mul_cancel₀ _ hx2]
      · refine ⟨y.1 / x.1, Prod.ext ?_ ?_⟩
        · simp [div_mul_cancel₀ _ hx1]
        · simp only [Prod.smul_snd, smul_eq_mul]
          field_simp
          linarith
    have := hinj σ (n - α • v) (by rw [hlin, ← hα, sub_self])
    rw [sub_eq_zero.1 this] at hvn
    simp [Link.planeCross] at hvn
    linarith
  have hfa : 0 < f a := by
    have h : ∀ w, D a w = w := fun w => by
      refine (hD a w).unique ?_
      simpa [M.planePath_eq, M.planeFlow_zero] using
        ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add P
    simpa [f, h] using hvn
  have hfb : 0 < f b := by
    by_contra h
    obtain ⟨σ, -, h0⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨not_lt.1 h, hfa.le⟩
    exact hne σ h0
  have hb : ∀ w h, M.planePath (b, P + h • w) = M.planeMap (P + (h : ℝ) • w) := fun w h =>
    M.planePath_eq b _
  exact ⟨D b v, D b n, by simpa only [hb] using hD b v, by simpa only [hb] using hD b n, hfb⟩

/-- The motion is differentiable on the plane. -/
private lemma differentiable_planeMap : Differentiable ℝ fun P => M.planeMap P := by
  have h := (M.contDiff_planePath.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ ∞ fun P : ℝ × ℝ => (b, P))).differentiable (by simp)
  simpa only [Function.comp_def, M.planePath_eq] using! h

/-- Outside the open disc the moved shadow runs forward along the last one. -/
lemma exists_hasDerivAt_planeMap_shadow (hab : a < b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') {i : Fin L.numComponents} {s : ℝ} {j : Fin L'.numComponents} {t : ℝ}
    (hjt : L'.curve j t = M.spaceMap (L.curve i s)) (hout : L.shadow i s ∉ openRoundDisc c r) :
    ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun u => M.planeMap (L.shadow i u)) (k • deriv (L'.shadow j) t) s := by
  obtain ⟨k, hk, hvel⟩ := M.exists_forward hab hL hL' (.inl hout) hjt
  refine ⟨k, hk, ?_⟩
  have h := (M.hasDerivAt_spaceMap_curve (L := L) i s)
  rw [show (M.trackVelocity L i s b).1 = k • deriv (L'.curve j) t by rw [hvel]; rfl] at h
  have h' := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s h).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s h)
  have hd := ((L'.smooth j).differentiable (by simp) t).hasDerivAt
  have hd' : deriv (L'.shadow j) t = (deriv (L'.curve j) t 0, deriv (L'.curve j) t 1) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd)).deriv
  rw [hd']
  refine (h'.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  show M.planeMap (L.curve i u 0, L.curve i u 1) = _
  rw [← M.spaceMap_shadow]
  rfl

/-- The motion as a map outside the disc of the column. -/
def outsideMap (hab : a < b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') :
    L.OutsideMap L' c r where
  spaceMap := M.spaceMap
  planeMap := M.planeMap
  spaceMap_shadow := M.spaceMap_shadow
  spaceMap_mem_image_iff hx := M.spaceMap_mem_image_iff hab hL hL' (.inl hx)
  differentiable_planeMap := M.differentiable_planeMap
  exists_hasDerivAt_planeMap := M.exists_hasDerivAt_planeMap hab.le
  exists_hasDerivAt_planeMap_shadow := M.exists_hasDerivAt_planeMap_shadow hab hL hL'
  exists_planeMap_eq_self := ⟨|c₀.1| + |ρ|, fun P hP => M.planeMap_of_notMem fun h => by
    have h' : (P.1 - c₀.1) ^ 2 + (P.2 - c₀.2) ^ 2 < ρ ^ 2 := h
    have : |ρ| < P.1 - c₀.1 := by linarith [le_abs_self c₀.1]
    nlinarith [sq_abs ρ, abs_nonneg ρ, sq_nonneg (P.2 - c₀.2)]⟩

/-- **The motion keeps the colours of ends outside the disc**, at the ends whose strands stay
outside it a short way off on the side that counts. -/
theorem endColour_spaceMap (hab : a < b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hg : L.IsGeneric) (hg' : L'.IsGeneric) (hr : 0 ≤ r) {i : Fin L.numComponents} {s : ℝ}
    {fl : Bool} (hout : L.shadow i s ∉ openRoundDisc c r)
    (hside : ∀ᶠ a in 𝓝[>] (0 : ℝ), L.shadow i (if fl then s + a else s - a) ∉ roundDisc c r) :
    L'.endColour (M.spaceMap (L.curve i s), fl) = L.endColour (L.curve i s, fl) :=
  (M.outsideMap hab hL hL').endColour_spaceMap hg hg' hr hout hside

end LinkCobordism.ColumnMotion

end Canon

end
