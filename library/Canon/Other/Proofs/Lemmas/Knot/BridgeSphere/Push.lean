import Canon.Other.Proofs.Lemmas.Analysis.Compression
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.HeightChange
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Leaf
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.VerticalMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A flat leaf is pushed away

Over a flat leaf one motion along the verticals of the polar coordinates squeezes what lies under
the graph into the slab by one change of the height alone, and lowers the graph by its change. No
critical point appears, and the two of the graph disappear.

## Main results

* `Canon.BridgeSphere.IsFlatLeaf.exists_push`.
-/

noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev up : E := EuclideanSpace.single 2 1

/-- The inverse of `directedPolar`. -/
def directedPolarInv (down : Bool) (y : E) : E := flip down (polarInv y)

lemma directedPolarInv_directedPolar (down : Bool) (p : E) :
    directedPolarInv down (directedPolar down p) = p := by
  rw [directedPolarInv, directedPolar, polarInv_polar, flip_flip]

lemma directedPolar_directedPolarInv (down : Bool) {y : E} (h : 0 < ‖y‖ + y 2) :
    directedPolar down (directedPolarInv down y) = y := by
  rw [directedPolarInv, directedPolar, flip_flip, polar_polarInv h]

lemma contDiffAt_directedPolarInv (down : Bool) {y : E} (h : 0 < ‖y‖ + y 2) :
    ContDiffAt ℝ ∞ (directedPolarInv down) y :=
  (contDiff_flip down).contDiffAt.comp y (contDiffAt_polarInv h)

lemma radialHeight_eq_exp {φ : AmbientIsotopy} {down : Bool} {y p : E}
    (h : φ.toFun 1 y = directedPolar down p) :
    radialHeight φ y = exp (2 * sign down * p 2) := by
  rw [radialHeight, h, norm_directedPolar, ← exp_nat_mul]
  ring_nf

/-- A knot with a vertical segment in coordinates runs vertically there. -/
lemma exists_hasDerivAt_of_segment {K : Knot} {down : Bool} {p : E} {t : ℝ}
    (ht : K.curve t = directedPolar down p)
    (hseg : ∀ᶠ u in 𝓝 (0 : ℝ), directedPolar down (p + u • up) ∈ range K.curve) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun s => directedPolarInv down (K.curve s)) (c • up) t := by
  obtain ⟨U, hU, τ, hτ, hτc⟩ := K.exists_local_parameter t
  set ρ : ℝ → E := fun u => directedPolar down (p + u • up) with hρ
  have hρs : ContDiff ℝ ∞ ρ := (contDiff_directedPolar down).comp (by fun_prop)
  have hρ0 : ρ 0 = K.curve t := by simp [hρ, ht]
  set k := τ (K.curve t) - t
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hτc t (mem_of_mem_nhds hU), sub_self]
  set s : ℝ → ℝ := fun u => τ (ρ u) - k with hs
  have hs0 : s 0 = t := by simp [hs, hρ0, k]
  have hsd : DifferentiableAt ℝ s 0 := by
    have h1 : ContDiffAt ℝ ∞ τ (ρ 0) := hτ.contDiffAt (by rw [hρ0]; exact hU)
    exact ((h1.comp 0 hρs.contDiffAt).differentiableAt (by simp)).sub_const k
  have hK : ∀ a b : ℝ, ((a : ℝ) : UnitAddCircle) = b → K.curve a = K.curve b := fun a b h => by
    rw [← K.periodic_curve.lift_coe a, ← K.periodic_curve.lift_coe b, h]
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), K.curve (s u) = ρ u := by
    filter_upwards [hseg, hρs.continuous.continuousAt.preimage_mem_nhds (hρ0 ▸ hU)]
      with u ⟨v, hv⟩ hu
    rw [show ρ u = K.curve v from hv.symm]
    refine hK _ _ ?_
    rw [hs]
    simp only
    rw [AddCircle.coe_sub, hk, sub_zero, show ρ u = K.curve v from hv.symm]
    exact hτc v (by rw [hv]; exact hu)
  set C : ℝ → E := fun w => directedPolarInv down (K.curve w) with hC
  have hCd : DifferentiableAt ℝ C t :=
    ((contDiffAt_directedPolarInv down (by rw [ht]; exact norm_add_polar_two_pos _)).comp t
      K.contDiff_curve.contDiffAt).differentiableAt (by simp)
  have hline : (fun u : ℝ => p + u • up) =ᶠ[𝓝 0] C ∘ s := by
    filter_upwards [hev] with u hu
    simp only [hC, comp_apply, hu, hρ, directedPolarInv_directedPolar]
  have h := (((hs0 ▸ hCd.hasDerivAt).scomp (0 : ℝ) hsd.hasDerivAt).congr_of_eventuallyEq
    hline).unique
      ((((hasDerivAt_id (0 : ℝ)).smul_const up).const_add p).congr_deriv (one_smul ℝ up))
  have hne : deriv s 0 ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at h
    simpa using congrArg (fun v : E => v 2) h
  refine ⟨(deriv s 0)⁻¹, inv_ne_zero hne, ?_⟩
  rw [show (deriv s 0)⁻¹ • up = deriv C t by
    rw [← h, smul_smul, inv_mul_cancel₀ hne, one_smul, hs0]]
  exact hCd.hasDerivAt

lemma sign_mul_exp_le_iff (down : Bool) {a b : ℝ} :
    sign down * exp (2 * sign down * a) ≤ sign down * exp (2 * sign down * b) ↔ a ≤ b := by
  cases down <;> simp [sign]

/-- A change of the values at the critical points and punctures by one injective map into a range
free of the old values keeps them distinct. -/
lemma IsPrePosition.isPosition_of_values {M : Knot} {φ φ' : AmbientIsotopy}
    (h' : IsPrePosition M φ') (h : IsPosition M φ)
    (hsub : sphereCritical (radialHeight φ') ⊆ sphereCritical (radialHeight φ))
    {F : ℝ → ℝ} {J : Set ℝ} (hF : InjOn F (Ioi 0))
    (hJ : ∀ x ∈ sphereCritical (radialHeight φ) ∪ {x ∈ range M.curve | ‖x‖ = 1},
      radialHeight φ x ∉ J)
    (hval : ∀ x, ‖x‖ = 1 →
      x ∈ sphereCritical (radialHeight φ') ∪ {x ∈ range M.curve | ‖x‖ = 1} →
      radialHeight φ' x = radialHeight φ x ∨
        (radialHeight φ' x ∈ J ∧ radialHeight φ' x = F (radialHeight φ x))) :
    IsPosition M φ' := by
  have hn : ∀ x ∈ sphereCritical (radialHeight φ') ∪ {x ∈ range M.curve | ‖x‖ = 1}, ‖x‖ = 1 :=
    fun x hx => hx.elim norm_of_mem_sphereCritical And.right
  have hS : ∀ x ∈ sphereCritical (radialHeight φ') ∪ {x ∈ range M.curve | ‖x‖ = 1},
      radialHeight φ x ∉ J := fun x hx => hJ x (hx.imp (fun hc => hsub hc) id)
  have hp : ∀ x, ‖x‖ = 1 → radialHeight φ x ∈ Ioi (0 : ℝ) := fun x hx => by
    have := norm_pos_iff.2 (h.ne_zero x hx)
    show 0 < ‖φ.toFun 1 x‖ ^ 2
    positivity
  have key : ∀ x ∈ sphereCritical (radialHeight φ') ∪ {x ∈ range M.curve | ‖x‖ = 1},
      ∀ y ∈ sphereCritical (radialHeight φ') ∪ {x ∈ range M.curve | ‖x‖ = 1},
      radialHeight φ' x = radialHeight φ' y → radialHeight φ x = radialHeight φ y := by
    intro x hx y hy e
    rcases hval x (hn x hx) hx with ex | ⟨xJ, ex⟩ <;>
      rcases hval y (hn y hy) hy with ey | ⟨yJ, ey⟩
    · rw [← ex, e, ey]
    · exact absurd (ex ▸ e ▸ yJ) (hS x hx)
    · exact absurd (ey ▸ e.symm ▸ xJ) (hS y hy)
    · exact hF (hp x (hn x hx)) (hp y (hn y hy)) (by rw [← ex, e, ey])
  exact ⟨h', fun x hx y hy e => h.injOn (hsub hx) (hsub hy) (key x (Or.inl hx) y (Or.inl hy) e),
    fun t ht x hx e => h.regular t ht x (hsub hx)
      (key x (Or.inl hx) _ (Or.inr ⟨mem_range_self t, ht⟩) e),
    fun x hx y hy e => h.injOn_punctures hx hy (key x (Or.inr hx) y (Or.inr hy) e)⟩

private lemma deriv_exp_ne_zero {down : Bool} {f : ℝ → ℝ} {D u : ℝ} (hf : HasDerivAt f D u)
    (hD : D ≠ 0) : deriv (fun v => exp (2 * sign down * f v)) u ≠ 0 := by
  rw [((hf.const_mul _).exp).deriv]
  have : sign down ≠ 0 := by cases down <;> simp [sign]
  positivity

variable {M : Knot} {down : Bool} {φ : AmbientIsotopy} {Ω C : Set (ℝ × ℝ)} {P d : ℝ × ℝ → ℝ}
  {lo' lo hi ε : ℝ}

/-- The change of height that pushes a flat leaf away: at the graph it is the change of the leaf,
and at every point of the placed sphere and knot it vanishes nearby, depends on the height alone
nearby, or the point is at the graph or in the slab. -/
lemma IsFlatLeaf.exists_profile (hf : IsFlatLeaf M down φ Ω C P d lo' lo hi ε) :
    ∃ (g : E → ℝ) (G : ℝ → ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ p, -1 < fderiv ℝ g p (EuclideanSpace.single 2 1)) ∧
      ContDiff ℝ ∞ G ∧ (∀ z, 0 < deriv G z) ∧ (∀ x ∈ Ω, g !₂[x.1, x.2, P x] = d x) ∧
      (∀ p : E, p 2 ≤ lo' → g p = 0) ∧
      ∀ p ∈ placed down φ (Metric.sphere 0 1) ∪ placed down φ (range M.curve),
        (g =ᶠ[𝓝 p] fun _ => 0) ∨
        ((g =ᶠ[𝓝 p] fun q => G (q 2) - q 2) ∧ G (p 2) ∈ Ioo lo' lo) ∨
        ((p 0, p 1) ∈ Ω ∧ P (p 0, p 1) - ε < p 2 ∧ p 2 < P (p 0, p 1) + ε) ∨
        ((p 0, p 1) ∈ Ω ∧ p 2 ∈ Ioo lo' lo) := by
  have hlt := hf.lt
  set e := min ε (lo - lo') with he
  have he0 : 0 < e := lt_min hf.pos (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have hel : e ≤ lo - lo' := min_le_right _ _
  set l := lo' + (lo - lo') / 8 with hl
  set c := lo - e / 2 with hc
  have hlc : l < c := by rw [hl, hc]; linarith
  set r := max (hi - l) (c - l) with hr
  have hr0 : 0 < r := lt_max_of_lt_right (sub_pos.2 hlc)
  obtain ⟨θ, δ, hθ, hδ, hθid, hθle, hθ', hθlt, -⟩ :=
    exists_compression (div_pos (sub_pos.2 hlc) hr0)
  set G : ℝ → ℝ := fun z => l + r * θ ((z - l) / r) with hGd
  have hG : ContDiff ℝ ∞ G := contDiff_const.add (contDiff_const.mul (hθ.comp (by fun_prop)))
  have hG' : ∀ z, 0 < deriv G z := fun z => by
    have hd : HasDerivAt G (r * (deriv θ ((z - l) / r) * (1 / r))) z :=
      (((hθ.differentiable (by simp) _).hasDerivAt.comp z
        (((hasDerivAt_id z).sub_const l).div_const r)).const_mul r).const_add l
    rw [hd.deriv]
    exact mul_pos hr0 (mul_pos (hθ' _) (one_div_pos.2 hr0))
  have hGl : ∀ z ≤ l, G z = z := fun z hz => by
    simp only [hGd]
    rw [hθid _ ((div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le).trans hδ.le)]
    field_simp; ring
  have hGle : ∀ z, G z ≤ z := fun z => by
    simp only [hGd]
    calc l + r * θ ((z - l) / r) ≤ l + r * ((z - l) / r) := by nlinarith [hθle ((z - l) / r)]
      _ = z := by field_simp; ring
  have hGhi : ∀ z ≤ hi, G z < c := fun z hz => by
    simp only [hGd]
    calc l + r * θ ((z - l) / r) < l + r * ((c - l) / r) := by
          nlinarith [hθlt ((z - l) / r) ((div_le_one hr0).2
            (by linarith [le_max_left (hi - l) (c - l)]))]
      _ = c := by field_simp; ring
  have hK : IsCompact (C ∪ tsupport d) := hf.isCompact.union hf.compact_change
  obtain ⟨L, hL, hKL, hLΩ⟩ :=
    exists_compact_between hK hf.isOpen (union_subset hf.subset hf.support_change)
  obtain ⟨a, ha1, ha0, ha01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℝ × ℝ) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have has : ContDiff ℝ ∞ a := a.contMDiff.contDiff
  have haL : tsupport (a : ℝ × ℝ → ℝ) ⊆ L :=
    closure_minimal (fun q hq => by_contra fun h => hq (ha0 q h)) hL.isClosed
  set b : ℝ × ℝ → ℝ := fun x => d x / (G (P x) - P x) with hb
  have hden : ∀ x ∈ Ω, G (P x) - P x < d x := fun x hx => by
    have h1 := hGhi (P x) (hf.mem_window x hx).2.le
    have h2 := hf.lt_change x hx
    linarith
  have hden0 : ∀ x ∈ Ω, G (P x) - P x < 0 := fun x hx =>
    (hden x hx).trans_le (hf.change_nonpos x)
  have hbs : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport d
    · exact hf.smooth_change.contDiffAt.div
        ((hG.comp hf.smooth).sub hf.smooth).contDiffAt (hden0 x (hf.support_change hx)).ne
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport d).isOpen_compl.mem_nhds hx] with z hz
      simp [hb, image_eq_zero_of_notMem_tsupport hz]
  have hb0 : ∀ x, x ∉ tsupport d → b x = 0 := fun x hx => by
    simp [hb, image_eq_zero_of_notMem_tsupport hx]
  have hab : ∀ x, 0 ≤ b x ∧ b x ≤ a x := fun x => by
    by_cases hx : x ∈ tsupport d
    · have h1 := hden x (hf.support_change hx)
      have h2 := hden0 x (hf.support_change hx)
      rw [ha1.self_of_nhdsSet x (Or.inr hx)]
      exact ⟨div_nonneg_of_nonpos (hf.change_nonpos x) h2.le,
        (div_le_one_of_neg h2).2 h1.le⟩
    · rw [hb0 x hx]
      exact ⟨le_rfl, (ha01 x).1⟩
  set β : ℝ → ℝ := fun w => smoothTransition ((-w - e / 4) / (e / 4)) with hβ
  set γ : ℝ → ℝ := fun w => smoothTransition ((e / 2 - w) / (e / 4)) with hγ
  have hβs : ContDiff ℝ ∞ β := smoothTransition.contDiff.comp (by fun_prop)
  have hγs : ContDiff ℝ ∞ γ := smoothTransition.contDiff.comp (by fun_prop)
  have hβ1 : ∀ w, w ≤ -(e / 2) → β w = 1 := fun w hw =>
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hγ1 : ∀ w, w ≤ e / 4 → γ w = 1 := fun w hw =>
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hγ0 : ∀ w, e / 2 ≤ w → γ w = 0 := fun w hw => smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hanti : ∀ k : ℝ, Antitone fun w => smoothTransition ((k - w) / (e / 4)) := fun k u v huv =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hβ' : ∀ w, deriv β w ≤ 0 := fun w => by
    have : β = fun w => smoothTransition ((-(e / 4) - w) / (e / 4)) := by
      rw [hβ]; funext w; ring_nf
    rw [this]; exact (hanti _).deriv_nonpos
  have hγ' : ∀ w, deriv γ w ≤ 0 := fun w => (hanti (e / 2)).deriv_nonpos
  set A : (ℝ × ℝ) → ℝ → ℝ := fun x w => γ w * (b x + (a x - b x) * β w) with hA
  have hA01 : ∀ x w, 0 ≤ A x w ∧ A x w ≤ 1 := fun x w => by
    have h1 : 0 ≤ γ w := smoothTransition.nonneg _
    have h2 : γ w ≤ 1 := smoothTransition.le_one _
    have h3 : 0 ≤ β w := smoothTransition.nonneg _
    have h4 : β w ≤ 1 := smoothTransition.le_one _
    have h5 := hab x
    have h6 := ha01 x
    have h7 : (a x - b x) * β w ≤ a x - b x := mul_le_of_le_one_right (by linarith) h4
    have h8 : 0 ≤ (a x - b x) * β w := mul_nonneg (by linarith) h3
    exact ⟨mul_nonneg h1 (by linarith), mul_le_one₀ h2 (by linarith) (by linarith [h6.2])⟩
  have hA0 : ∀ x w, x ∉ L → A x w = 0 := fun x w hx => by
    have h : a x = 0 := ha0 x hx
    have h' := hab x
    simp [hA, h, show b x = 0 by linarith [h'.1, h'.2]]
  set g : E → ℝ := fun p =>
    A (p 0, p 1) (p 2 - P (p 0, p 1)) * (G (p 2) - p 2) with hg
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : E => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hxs : ContDiff ℝ ∞ fun p : E => (p 0, p 1) := (hk 0).prodMk (hk 1)
  have hws : ContDiff ℝ ∞ fun p : E => p 2 - P (p 0, p 1) := (hk 2).sub (hf.smooth.comp hxs)
  have hgs : ContDiff ℝ ∞ g :=
    (((hγs.comp hws).mul ((hbs.comp hxs).add
      (((has.comp hxs).sub (hbs.comp hxs)).mul (hβs.comp hws))))).mul
      ((hG.comp (hk 2)).sub (hk 2))
  refine ⟨g, G, hgs, ?_, fun p => ?_, hG, hG', fun x hx => ?_,
    fun p hp => by simp [hg, hGl _ (show p 2 ≤ l by linarith)], fun p hp => ?_⟩
  · obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hf.smooth.continuous.continuousOn
    refine HasCompactSupport.intro (((hL.prod (isCompact_Icc (a := l) (b := B + e))).image
      (f := fun q : (ℝ × ℝ) × ℝ => (!₂[q.1.1, q.1.2, q.2] : E)) (by fun_prop))) fun p hp => ?_
    by_contra hne
    have hx : (p 0, p 1) ∈ L := by_contra fun h => hne (by simp [hg, hA0 _ _ h])
    have hz : l ≤ p 2 := by_contra fun h => hne (by simp [hg, hGl _ (not_le.1 h).le])
    have hz' : p 2 ≤ B + e := by_contra fun h => hne (by
      have := (le_abs_self _).trans (hB _ hx)
      simp [hg, hA, hγ0 (p 2 - P (p 0, p 1)) (by linarith [not_le.1 h])])
    exact hp ⟨((p 0, p 1), p 2), ⟨hx, hz, hz'⟩, by ext i; fin_cases i <;> simp⟩
  · set x := (p 0, p 1) with hx
    set w := p 2 - P x with hw
    have hline : HasDerivAt (fun u : ℝ => p + u • up) up 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const up).const_add p).congr_deriv (one_smul ℝ up)
    have h1 := (hgs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (show p = p + (0 : ℝ) • up by simp)
    have hsub : HasDerivAt (fun u : ℝ => w + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add w
    have hβd := (hβs.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) hsub
    have hγd := (hγs.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) hsub
    have hzd : HasDerivAt (fun u : ℝ => p 2 + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have hGd := (hG.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) hzd
    have h2 : HasDerivAt (g ∘ fun u : ℝ => p + u • up) _ 0 :=
      ((hγd.mul ((hβd.const_mul (a x - b x)).const_add (b x))).mul
        (hGd.sub hzd)).congr_of_eventuallyEq (Eventually.of_forall fun u => by
        simp [hg, hA, x, w, sub_add_eq_add_sub])
    rw [h1.unique h2]
    simp only [mul_one, add_zero, comp_apply, Pi.mul_apply, Pi.sub_apply]
    have hAx := hA01 x w
    have hG1 := hG' (p 2)
    set A' := deriv γ w * (b x + (a x - b x) * β w) + γ w * ((a x - b x) * deriv β w)
    have hA'0 : A' ≤ 0 := by
      have h3 : 0 ≤ β w := smoothTransition.nonneg _
      have h4 : 0 ≤ γ w := smoothTransition.nonneg _
      have h5 := hab x
      have h6 : 0 ≤ b x + (a x - b x) * β w := by
        nlinarith [mul_nonneg (sub_nonneg.2 h5.2) h3]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (hγ' w) (neg_nonpos.2 h6),
        mul_nonneg (mul_nonneg h4 (sub_nonneg.2 h5.2)) (neg_nonneg.2 (hβ' w))]
    have hA'G : 0 ≤ A' * (G (p 2) - p 2) :=
      mul_nonneg_of_nonpos_of_nonpos hA'0 (sub_nonpos.2 (hGle _))
    have : 0 < 1 + A x w * (deriv G (p 2) - 1) := by
      rcases hAx.2.lt_or_eq with h | h
      · nlinarith
      · rw [h]; linarith
    simp only [hA, A'] at this hA'G ⊢
    linarith
  · have hβ0 : β 0 = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [hg, hA, hγ1 0 (by linarith), hβ0]
    exact div_mul_cancel₀ _ (hden0 x hx).ne
  · set x := (p 0, p 1) with hx
    by_cases hxa : x ∈ tsupport (a : ℝ × ℝ → ℝ)
    swap
    · left
      filter_upwards [hxs.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hxa)] with q hq
      have ha : a (q 0, q 1) = 0 := image_eq_zero_of_notMem_tsupport hq
      have h' := hab (q 0, q 1)
      simp [hg, hA, ha, show b (q 0, q 1) = 0 by linarith [h'.1, h'.2]]
    have hxΩ : x ∈ Ω := hLΩ (haL hxa)
    rcases lt_or_ge (p 2) l with hz | hz
    · left
      filter_upwards [(hk 2).continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz)]
        with q hq
      simp [hg, hGl _ (mem_Iio.1 hq).le]
    rcases lt_or_ge (e / 2) (p 2 - P x) with hw | hw
    · left
      filter_upwards [hws.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hw)] with q hq
      simp [hg, hA, hγ0 _ (mem_Ioi.1 hq).le]
    by_cases hwin : P x - ε < p 2
    · exact Or.inr (Or.inr (Or.inl ⟨hxΩ, hwin, by linarith⟩))
    rcases lt_or_ge (p 2) lo with hlo | hlo
    · exact Or.inr (Or.inr (Or.inr ⟨hxΩ, by rw [hl] at hz; linarith, hlo⟩))
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    rotate_left
    · have h1 : G l < G (p 2) := strictMono_of_deriv_pos hG' (by linarith)
      rw [hGl l le_rfl] at h1
      linarith
    · have h1 := hGhi (p 2) (by linarith [(hf.mem_window x hxΩ).2, hf.pos])
      linarith
    have hxC : x ∈ C := hf.below p hxΩ hlo (by linarith [hf.pos]) hp
    filter_upwards [hxs.continuous.continuousAt.preimage_mem_nhds
      (show ∀ᶠ y in 𝓝 x, a y = 1 from eventually_nhdsSet_iff_forall.1 ha1 x (Or.inl hxC)),
      hws.continuous.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show p 2 - P x < -(e / 2) by linarith))] with q ha hq
    replace ha : a (q 0, q 1) = 1 := ha
    replace hq : q 2 - P (q 0, q 1) < -(e / 2) := hq
    simp [hg, hA, ha, hγ1 _ (show q 2 - P (q 0, q 1) ≤ e / 4 by linarith), hβ1 _ hq.le]

/-- A flat leaf is pushed away: two critical points fewer and no more maxima. Nothing changes at
or below the lower level of the slab, no height falls below that level, along the knot the height
keeps its directions, every new critical point is an old one off the graph, and a position stays
one when no critical value and no height of a puncture
lies in the slab and the change vanishes at the punctures of the graph. -/
theorem IsFlatLeaf.exists_push (h : IsPrePosition M φ)
    (hf : IsFlatLeaf M down φ Ω C P d lo' lo hi ε)
    (hfin : (sphereCritical (radialHeight φ)).Finite) :
    ∃ φ' : AmbientIsotopy, IsPrePosition M φ' ∧
      (sphereCritical (radialHeight φ')).ncard + 2 ≤ (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M ≤ maxima φ M ∧
      (∀ x, directedHeight down φ x ≤ sign down * exp (2 * sign down * lo') →
        φ'.toFun 1 x = φ.toFun 1 x) ∧
      (∀ x, sign down * exp (2 * sign down * lo') < directedHeight down φ x →
        sign down * exp (2 * sign down * lo') < directedHeight down φ' x) ∧
      (∀ t, ∃ r > (0 : ℝ), deriv (fun u => radialHeight φ' (M.curve u)) t =
        r * deriv (fun u => radialHeight φ (M.curve u)) t) ∧
      (IsPosition M φ →
        (∀ x ∈ sphereCritical (radialHeight φ) ∪ {x ∈ range M.curve | ‖x‖ = 1},
          ∀ z ∈ Ioo lo' lo, radialHeight φ x ≠ exp (2 * sign down * z)) →
        (∀ t, ‖M.curve t‖ = 1 → ∀ p : E, φ.toFun 1 (M.curve t) = directedPolar down p →
          (p 0, p 1) ∈ Ω → p 2 = P (p 0, p 1) → d (p 0, p 1) = 0) →
        IsPosition M φ') ∧
      ∀ x ∈ sphereCritical (radialHeight φ'), x ∈ sphereCritical (radialHeight φ) ∧
        ∀ p : E, φ.toFun 1 x = directedPolar down p → (p 0, p 1) ∈ Ω → p 2 ≠ P (p 0, p 1) := by
  obtain ⟨g, G, hg, hgc, hgd, hG, hG', hgP, hlow, hcase⟩ := hf.exists_profile
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_verticalMotion hg hgc hgd
  obtain ⟨Ψ, hΨ, hΨo⟩ := exists_directedPolarConj down ψ hgc fun t p hp =>
    hψ0 t p (image_eq_zero_of_notMem_tsupport hp)
  set φ' := φ.trans Ψ with hφ'
  set σ := sign down with hσ
  have hσσ : σ * σ = 1 := sign_mul_self down
  have hnew : ∀ {y p}, φ.toFun 1 y = directedPolar down p →
      radialHeight φ' y = exp (2 * σ * (p 2 + g p)) := fun {y p} e => by
    rw [radialHeight_eq_exp (p := ψ.toFun 1 p)
      (show φ'.toFun 1 y = _ from (congrArg (Ψ.toFun 1) e).trans (hΨ 1 p)), hψ1, ← hσ]
    simp
  have hΦ : Continuous (φ.toFun 1) := (φ.smooth_at 1).continuous
  have hout : ∀ y, φ.toFun 1 y ∉ directedPolar down '' tsupport g →
      radialHeight φ' =ᶠ[𝓝 y] radialHeight φ := fun y hy => by
    filter_upwards [hΦ.continuousAt.preimage_mem_nhds
      ((hgc.image (contDiff_directedPolar down).continuous).isClosed.isOpen_compl.mem_nhds hy)]
      with z hz
    show ‖Ψ.toFun 1 (φ.toFun 1 z)‖ ^ 2 = _
    rw [hΨo 1 _ hz]
    rfl
  have hpos : ∀ p, 0 < ‖directedPolar down p‖ + directedPolar down p 2 := fun p =>
    norm_add_polar_two_pos _
  have hnear : ∀ {y p}, φ.toFun 1 y = directedPolar down p → ∀ᶠ z in 𝓝 y,
      φ.toFun 1 z = directedPolar down (directedPolarInv down (φ.toFun 1 z)) := fun {y p} e => by
    filter_upwards [hΦ.continuousAt.preimage_mem_nhds ((isOpen_lt continuous_const
      (continuous_norm.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mem_nhds
        (show 0 < ‖φ.toFun 1 y‖ + φ.toFun 1 y 2 by rw [e]; exact hpos p))] with z hz
    exact (directedPolar_directedPolarInv down hz).symm
  have hinv : ∀ {y p}, φ.toFun 1 y = directedPolar down p →
      ContinuousAt (fun z => directedPolarInv down (φ.toFun 1 z)) y := fun {y p} e =>
    ((contDiffAt_directedPolarInv down (e ▸ hpos p)).continuousAt).comp hΦ.continuousAt
  have hsame : ∀ y, radialHeight φ' =ᶠ[𝓝 y] radialHeight φ →
      IsScaled (radialHeight φ) (radialHeight φ') y := fun y e =>
    ⟨id, contDiffAt_id, by simp, e⟩
  have hscal : ∀ {y p}, φ.toFun 1 y = directedPolar down p →
      ((g =ᶠ[𝓝 p] fun _ => 0) ∨ g =ᶠ[𝓝 p] fun q => G (q 2) - q 2) →
      IsScaled (radialHeight φ) (radialHeight φ') y := fun {y p} e hgp => by
    have hp : directedPolarInv down (φ.toFun 1 y) = p := by
      rw [e, directedPolarInv_directedPolar]
    have ht : Tendsto (fun z => directedPolarInv down (φ.toFun 1 z)) (𝓝 y) (𝓝 p) := by
      have := (hinv e).tendsto
      rwa [hp] at this
    rcases hgp with hgp | hgp
    · refine hsame y ?_
      filter_upwards [hnear e, ht.eventually hgp] with z hz hgz
      rw [hnew hz, hgz, radialHeight_eq_exp hz]
      simp [hσ]
    · have hy0 : 0 < radialHeight φ y := by rw [radialHeight_eq_exp e]; exact exp_pos _
      have hz0 : σ * log (radialHeight φ y) / 2 = p 2 := by
        rw [radialHeight_eq_exp e, log_exp, ← hσ]
        linear_combination p 2 * hσσ
      refine ⟨fun r => exp (2 * σ * G (σ * log r / 2)), ?_, ?_, ?_⟩
      · exact (contDiffAt_const.mul (hG.contDiffAt.comp (f := fun r => σ * log r / 2)
          (radialHeight φ y) ((contDiffAt_const.mul
            (contDiffAt_log.2 hy0.ne')).div_const 2))).exp
      · have hd := (((hG.differentiable (by simp) (σ * log (radialHeight φ y) / 2)).hasDerivAt.comp
          (h₂ := G) (radialHeight φ y)
          (((hasDerivAt_log hy0.ne').const_mul σ).div_const 2)).const_mul (2 * σ)).exp
        simp only [comp_apply] at hd
        rw [hd.deriv]
        refine mul_pos (exp_pos _) ?_
        rw [show 2 * σ * (deriv G (σ * log (radialHeight φ y) / 2) *
          (σ * (radialHeight φ y)⁻¹ / 2)) =
          (σ * σ) * deriv G (σ * log (radialHeight φ y) / 2) * (radialHeight φ y)⁻¹ by ring, hσσ]
        have := hG' (σ * log (radialHeight φ y) / 2)
        positivity
      · filter_upwards [hnear e, ht.eventually hgp] with z hz hgz
        set q := directedPolarInv down (φ.toFun 1 z)
        rw [comp_apply, hnew hz, hgz, radialHeight_eq_exp hz, log_exp, ← hσ]
        congr 1
        rw [show σ * (2 * σ * q 2) / 2 = (σ * σ) * q 2 by ring, hσσ, one_mul]
        ring
  have hsegment : ∀ {p : E} {X : Set E}, p ∈ placed down φ X → (p 0, p 1) ∈ Ω →
      p 2 ∈ Ioo lo' lo → VerticalOn (placed down φ X) (column Ω (Icc lo' lo)) →
      ∀ᶠ u in 𝓝 (0 : ℝ), p + u • up ∈ placed down φ X := fun {p X} hp hx hz hv => by
    filter_upwards [(show Continuous fun u : ℝ => p 2 + u by fun_prop).continuousAt
      |>.preimage_mem_nhds
      (show Ioo lo' lo ∈ 𝓝 (p 2 + 0) by rw [add_zero]; exact Ioo_mem_nhds hz.1 hz.2)] with u hu
    refine (hv p ⟨hx, Ioo_subset_Icc_self hz⟩ _ ⟨by simpa using hx, ?_⟩ (by simp) (by simp)).1 hp
    replace hu : p 2 + u ∈ Ioo lo' lo := hu
    exact Ioo_subset_Icc_self (by simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, if_true, mul_one] using hu)
  have hrise : ∀ (p : E) (u : ℝ),
      HasDerivAt (fun v : ℝ => (p + v • up) 2 + g (p + v • up))
        (1 + fderiv ℝ g (p + u • up) up) u := fun p u => by
    refine HasDerivAt.add ?_ ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((((hasDerivAt_id u).smul_const up).const_add p).congr_deriv (one_smul ℝ up)))
    simpa using (hasDerivAt_id u).const_add (p 2)
  have hcurve : ∀ {Γ : ℝ → E} {D : ℝ} {y}, DifferentiableAt ℝ Γ 0 →
      (∀ᶠ u in 𝓝 0, Γ u ∈ placed down φ (Metric.sphere 0 1)) →
      φ.toFun 1 y = directedPolar down (Γ 0) →
      HasDerivAt (fun u => Γ u 2 + g (Γ u)) D 0 → D ≠ 0 →
      IsRegularAt (radialHeight φ') y := fun {Γ D y} hΓ hS e hd hD => by
    refine ⟨fun u => φ.invFun 1 (directedPolar down (Γ u)), 0, by simp [← e, φ.left_inv],
      ?_, ?_, ?_⟩
    · exact ((φ.smooth_inv_at 1).differentiable (by simp) _).comp 0
        (((contDiff_directedPolar down).differentiable (by simp) _).comp 0 hΓ)
    · filter_upwards [hS] with u ⟨x, hx, hxu⟩
      simpa [← hxu, φ.left_inv] using hx
    · rw [show (radialHeight φ' ∘ fun u => φ.invFun 1 (directedPolar down (Γ u))) =
        fun u => exp (2 * σ * (Γ u 2 + g (Γ u))) from funext fun u => hnew (φ.right_inv 1 _)]
      exact deriv_exp_ne_zero hd hD
  have hgraph : ∀ {y : E}, ‖y‖ = 1 → ∀ p, φ.toFun 1 y = directedPolar down p →
      (p 0, p 1) ∈ Ω → P (p 0, p 1) - ε < p 2 → p 2 < P (p 0, p 1) + ε →
      IsRegularAt (radialHeight φ') y := fun {y} hy p e hx h1 h2 => by
    set x := (p 0, p 1) with hx'
    have hpz : p 2 = P x := (hf.graph p hx h1.le h2.le).1 ⟨y, by simpa using hy, e⟩
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun z => P z + d z) x v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf.critical_change x hx (ContinuousLinearMap.ext fun v => by simp [hcon v])
    set X : ℝ → ℝ × ℝ := fun u => x + u • v with hX
    have hXd : HasDerivAt X v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
    have hXΩ : ∀ᶠ u in 𝓝 0, X u ∈ Ω := hXd.continuousAt.eventually_mem
      (by simpa [hX] using hf.isOpen.mem_nhds hx)
    have hin : ∀ u, X u ∈ Ω →
        (!₂[(X u).1, (X u).2, P (X u)] : E) ∈ placed down φ (Metric.sphere 0 1) := fun u hu =>
      (hf.graph !₂[(X u).1, (X u).2, P (X u)] (by simpa using hu) (by simp [hf.pos.le])
        (by simp [hf.pos.le])).2 (by simp)
    refine hcurve (Γ := fun u => !₂[(X u).1, (X u).2, P (X u)]) ?_ (hXΩ.mono hin) ?_ ?_ hv
    · refine differentiableAt_euclidean.2 fun j => ?_
      fin_cases j <;> simp
      · exact hXd.differentiableAt.fst
      · exact hXd.differentiableAt.snd
      · exact (hf.smooth.differentiable (by simp) _).comp 0 hXd.differentiableAt
    · rw [e]
      congr 1
      ext i
      fin_cases i <;> simp [hX, x, hpz]
    · refine (((hf.smooth.add hf.smooth_change).differentiable (by simp)
        x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hXd (by simp [hX])).congr_of_eventuallyEq ?_
      filter_upwards [hXΩ] with u hu
      simp [hgP _ hu]
  have hS : ∀ y, ‖y‖ = 1 →
      IsScaled (radialHeight φ) (radialHeight φ') y ∨ IsRegularAt (radialHeight φ') y := by
    intro y hy
    by_cases hy' : φ.toFun 1 y ∈ directedPolar down '' tsupport g
    swap
    · exact Or.inl (hsame y (hout y hy'))
    obtain ⟨p, -, hp⟩ := hy'
    have hpS : p ∈ placed down φ (Metric.sphere 0 1) := ⟨y, by simpa using hy, hp.symm⟩
    rcases hcase p (Or.inl hpS) with h0 | ⟨h0, -⟩ | ⟨hx, h1, h2⟩ | ⟨hx, hz⟩
    · exact Or.inl (hscal hp.symm (Or.inl h0))
    · exact Or.inl (hscal hp.symm (Or.inr h0))
    · exact Or.inr (hgraph hy p hp.symm hx h1 h2)
    · refine Or.inr (hcurve (Γ := fun u => p + u • up) (by fun_prop)
        (hsegment hpS hx hz hf.slab_sphere) (by simp [hp]) (hrise p 0) ?_)
      linarith [hgd (p + (0 : ℝ) • up)]
  have hK : ∀ t, (IsScaled (fun u => radialHeight φ (M.curve u))
        (fun u => radialHeight φ' (M.curve u)) t ∨
      deriv (fun u => radialHeight φ' (M.curve u)) t ≠ 0) ∧
      ∃ r > (0 : ℝ), deriv (fun u => radialHeight φ' (M.curve u)) t =
        r * deriv (fun u => radialHeight φ (M.curve u)) t := by
    intro t
    have hsc : IsScaled (radialHeight φ) (radialHeight φ') (M.curve t) →
        (IsScaled (fun u => radialHeight φ (M.curve u))
            (fun u => radialHeight φ' (M.curve u)) t ∨
          deriv (fun u => radialHeight φ' (M.curve u)) t ≠ 0) ∧
        ∃ r > (0 : ℝ), deriv (fun u => radialHeight φ' (M.curve u)) t =
          r * deriv (fun u => radialHeight φ (M.curve u)) t := fun h' => by
      have h'' := h'.comp (c := M.curve) M.contDiff_curve.continuous.continuousAt
      obtain ⟨F, hF, hpos', hev⟩ := id h''
      have hd := ((contDiff_radialHeight φ).comp M.contDiff_curve).differentiable (by simp) t
      exact ⟨Or.inl h'', deriv F (radialHeight φ (M.curve t)), hpos',
        hev.deriv_eq.trans (deriv_comp t (hF.differentiableAt (by simp)) hd)⟩
    by_cases hy' : φ.toFun 1 (M.curve t) ∈ directedPolar down '' tsupport g
    swap
    · exact hsc (hsame _ (hout _ hy'))
    obtain ⟨p, -, hp⟩ := hy'
    have hpK : p ∈ placed down φ (range M.curve) := ⟨M.curve t, mem_range_self t, hp.symm⟩
    have hvert : (∀ᶠ u in 𝓝 (0 : ℝ), p + u • up ∈ placed down φ (range M.curve)) →
        (IsScaled (fun u => radialHeight φ (M.curve u))
            (fun u => radialHeight φ' (M.curve u)) t ∨
          deriv (fun u => radialHeight φ' (M.curve u)) t ≠ 0) ∧
        ∃ r > (0 : ℝ), deriv (fun u => radialHeight φ' (M.curve u)) t =
          r * deriv (fun u => radialHeight φ (M.curve u)) t := fun hseg => by
      obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_of_segment (K := M.move φ)
        (by rw [Knot.move_curve_apply, hp]) (hseg.mono fun u hu => by
          obtain ⟨-, ⟨s, rfl⟩, hs⟩ := hu
          exact ⟨s, by rw [Knot.move_curve_apply, hs]⟩)
      simp only [Knot.move_curve_apply] at hd
      set Γ := fun s => directedPolarInv down (φ.toFun 1 (M.curve s)) with hΓ
      have hΓt : Γ t = p := by simp [hΓ, ← hp, directedPolarInv_directedPolar]
      have hev : (fun u => radialHeight φ' (M.curve u)) =ᶠ[𝓝 t]
          fun u => exp (2 * σ * (Γ u 2 + g (Γ u))) :=
        (M.contDiff_curve.continuous.continuousAt.eventually (hnear hp.symm)).mono
          fun u hu => hnew hu
      have hold : (fun u => radialHeight φ (M.curve u)) =ᶠ[𝓝 t]
          fun u => exp (2 * σ * Γ u 2) :=
        (M.contDiff_curve.continuous.continuousAt.eventually (hnear hp.symm)).mono
          fun u hu => radialHeight_eq_exp hu
      have h1 : HasDerivAt (fun u => Γ u 2) c t :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun u => Γ u 2 + g (Γ u)) (c * (1 + fderiv ℝ g p up)) t :=
        (h1.add ((hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq t hd hΓt.symm)
          ).congr_deriv (by simp [mul_add])
      have hfac : 0 < 1 + fderiv ℝ g p up := by linarith [hgd p]
      rw [hev.deriv_eq, hold.deriv_eq]
      refine ⟨Or.inr (deriv_exp_ne_zero h2 (mul_ne_zero hc hfac.ne')),
        exp (2 * σ * g p) * (1 + fderiv ℝ g p up), mul_pos (exp_pos _) hfac, ?_⟩
      rw [((h2.const_mul _).exp).deriv, ((h1.const_mul _).exp).deriv, hΓt, mul_add, exp_add]
      ring
    rcases hcase p (Or.inr hpK) with h0 | ⟨h0, -⟩ | ⟨hx, h1, h2⟩ | ⟨hx, hz⟩
    · exact hsc (hscal hp.symm (Or.inl h0))
    · exact hsc (hscal hp.symm (Or.inr h0))
    · obtain ⟨Z, -, hZ⟩ := hf.knot
      refine hvert ?_
      have hZp := (hZ p hx h1.le h2.le).1 hpK
      filter_upwards [(show Continuous fun u : ℝ => p 2 + u by fun_prop).continuousAt
        |>.preimage_mem_nhds
        (show Ioo (P (p 0, p 1) - ε) (P (p 0, p 1) + ε) ∈ 𝓝 (p 2 + 0) by
          rw [add_zero]; exact Ioo_mem_nhds h1 h2)] with u hu
      refine (hZ (p + u • up) (by simpa using hx) ?_ ?_).2 (by simpa using hZp)
      · simpa using hu.1.le
      · simpa using hu.2.le
    · exact hvert (hsegment hpK hx hz hf.slab_knot)
  have hne : ∀ z : E, φ.toFun 1 z ≠ 0 → φ'.toFun 1 z ≠ 0 := fun z hz e => by
    refine hz (Ψ.injective_at 1 (e.trans (hΨo 1 0 ?_).symm))
    rintro ⟨p, -, hp⟩
    simpa [hp] using hpos p
  obtain ⟨hpre, hsub, hmax⟩ := h.of_change (fun x hx => hne _ (h.ne_zero x hx))
    (fun t => hne _ (by simpa [Knot.move_curve_apply] using h.knot.ne_zero t)) hS fun t => (hK t).1
  have hfix : ∀ x, directedHeight down φ x ≤ σ * exp (2 * σ * lo') →
      φ'.toFun 1 x = φ.toFun 1 x := by
    intro x hx
    by_cases hx' : φ.toFun 1 x ∈ directedPolar down '' tsupport g
    · obtain ⟨p, -, hp⟩ := hx'
      rw [directedHeight, radialHeight_eq_exp hp.symm, ← hσ] at hx
      have hp2 : p 2 ≤ lo' := (sign_mul_exp_le_iff down).1 hx
      show Ψ.toFun 1 (φ.toFun 1 x) = _
      rw [← hp, hΨ, hψ0 1 p (hlow p hp2)]
    · show Ψ.toFun 1 (φ.toFun 1 x) = _
      exact hΨo 1 _ hx'
  refine ⟨φ', hpre, ?_, hmax, hfix, fun x hx => ?_, fun t => (hK t).2, fun hpos' hgap hd0 => ?_,
    fun x hx => ⟨hsub hx, fun p hp hpΩ hpz => (hgraph (norm_of_mem_sphereCritical hx) p hp hpΩ
      (by linarith [hf.pos]) (by linarith [hf.pos])).notMem_sphereCritical
        (contDiff_radialHeight φ') hx⟩⟩
  rotate_left
  · by_cases hx' : φ.toFun 1 x ∈ directedPolar down '' tsupport g
    · obtain ⟨p, -, hp⟩ := hx'
      rw [directedHeight, radialHeight_eq_exp hp.symm, ← hσ] at hx
      rw [directedHeight, hnew hp.symm, ← hσ]
      refine not_le.1 fun hle => not_le.2 hx ((sign_mul_exp_le_iff down).2 ?_)
      have hle' := (sign_mul_exp_le_iff down).1 hle
      refine not_lt.1 fun hlt => ?_
      have hmono : StrictMono fun v : ℝ => (p + v • up) 2 + g (p + v • up) :=
        strictMono_of_hasDerivAt_pos (hrise p) fun u => by linarith [hgd (p + u • up)]
      have := hmono (show lo' - p 2 < 0 by linarith)
      have hg0 := hlow (p + (lo' - p 2) • up) (by simp)
      simp only [hg0, zero_smul, add_zero] at this
      simp at this
      linarith
    · rwa [directedHeight, radialHeight, show φ'.toFun 1 x = φ.toFun 1 x from hΨo 1 _ hx']
  · refine hpre.isPosition_of_values hpos' hsub
      (F := fun v => exp (2 * σ * G (σ * log v / 2)))
      (J := (fun z => exp (2 * σ * z)) '' Ioo lo' lo) (fun v hv w hw e => ?_)
      (fun x hx ⟨z, hz, hzx⟩ => hgap x hx z hz hzx.symm) fun x hx hxS => ?_
    · have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσσ
      simp only [exp_eq_exp, mul_right_inj' (mul_ne_zero two_ne_zero hσ0)] at e
      have := (strictMono_of_deriv_pos hG').injective e
      exact log_injOn_pos hv hw (by simpa [hσ0] using this)
    by_cases hy' : φ.toFun 1 x ∈ directedPolar down '' tsupport g
    swap
    · exact Or.inl (hout x hy').eq_of_nhds
    obtain ⟨p, -, hp⟩ := hy'
    have hpS : p ∈ placed down φ (Metric.sphere 0 1) := ⟨x, by simpa using hx, hp.symm⟩
    rcases hcase p (Or.inl hpS) with h0 | ⟨h0, hG1⟩ | ⟨hxΩ, h1, h2⟩ | ⟨hxΩ, hz⟩
    · refine Or.inl ?_
      rw [hnew hp.symm, h0.eq_of_nhds, radialHeight_eq_exp hp.symm, ← hσ]
      simp
    · refine Or.inr ⟨⟨G (p 2), hG1, ?_⟩, ?_⟩
      · rw [hnew hp.symm, h0.eq_of_nhds]
        ring_nf
      · rw [hnew hp.symm, h0.eq_of_nhds, radialHeight_eq_exp hp.symm, log_exp, ← hσ,
          show σ * (2 * σ * p 2) / 2 = (σ * σ) * p 2 by ring, hσσ, one_mul]
        ring_nf
    · rcases hxS with hxc | ⟨⟨t, rfl⟩, hxn⟩
      · exact absurd hxc ((hgraph hx p hp.symm hxΩ h1 h2).notMem_sphereCritical
          (contDiff_radialHeight φ'))
      · refine Or.inl ?_
        have hpz := (hf.graph p hxΩ h1.le h2.le).1 hpS
        have hpe : (!₂[p 0, p 1, P (p 0, p 1)] : E) = p := by
          ext i; fin_cases i <;> simp [hpz]
        have := hgP _ hxΩ
        rw [hpe, hd0 t hxn p hp.symm hxΩ hpz] at this
        rw [hnew hp.symm, this, radialHeight_eq_exp hp.symm, ← hσ]
        simp
    · rcases hxS with hxc | hxp
      · exact absurd hxc (((hcurve (Γ := fun u => p + u • up) (by fun_prop)
          (hsegment hpS hxΩ hz hf.slab_sphere) (by simp [hp]) (hrise p 0)
          (by linarith [hgd (p + (0 : ℝ) • up)])).notMem_sphereCritical (contDiff_radialHeight φ')))
      · exact absurd (radialHeight_eq_exp hp.symm) (hgap x (Or.inr hxp) (p 2) hz)
  set Y : ℝ × ℝ → E := fun x => φ.invFun 1 (directedPolar down !₂[x.1, x.2, P x]) with hY
  have hYmem : ∀ x ∈ {x ∈ Ω | fderiv ℝ P x = 0},
      Y x ∈ sphereCritical (radialHeight φ) \ sphereCritical (radialHeight φ') := by
    rintro x ⟨hx, hx0⟩
    set p : E := !₂[x.1, x.2, P x] with hp
    have hpS : p ∈ placed down φ (Metric.sphere 0 1) :=
      (hf.graph p (by simpa [hp] using hx) (by simp [hp, hf.pos.le]) (by simp [hp, hf.pos.le])).2
        (by simp [hp])
    obtain ⟨y, hy, hyp⟩ := hpS
    have hYy : Y x = y := by rw [hY]; simp only; rw [← hp, ← hyp, φ.left_inv]
    replace hy : ‖y‖ = 1 := by simpa using hy
    rw [hYy]
    refine ⟨?_, (hgraph hy p hyp (by simpa [hp] using hx) (by simp [hp, hf.pos])
      (by simp [hp, hf.pos])).notMem_sphereCritical (contDiff_radialHeight φ')⟩
    obtain ⟨s, hs⟩ : ∃ s : Bool, 1 + (if s then -1 else 1) * y 2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon false
      have h2 := hcon true
      simp at h1 h2
      linarith
    set c := sphereChartInv s y
    have hc : sphereChart s c = y := sphereChart_sphereChartInv s hy hs
    refine mem_iUnion.2 ⟨s, c, ?_, hc⟩
    set Q := fun w => directedPolarInv down (φ.toFun 1 (sphereChart s w)) with hQ
    have hQd : DifferentiableAt ℝ Q c :=
      ((contDiffAt_directedPolarInv down (by rw [comp_apply, hc, hyp]; exact hpos p)).comp c
        ((φ.smooth_at 1).contDiffAt.comp c (contDiff_sphereChart s).contDiffAt)).differentiableAt
          (by simp)
    have hQc : Q c = p := by simp [hQ, hc, hyp, directedPolarInv_directedPolar]
    have hXd : DifferentiableAt ℝ (fun w => (Q w 0, Q w 1)) c :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt).comp c hQd).prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt).comp c hQd)
    have hev : radialHeight φ ∘ sphereChart s =ᶠ[𝓝 c]
        (fun z => exp (2 * σ * P z)) ∘ fun w => (Q w 0, Q w 1) := by
      have hopen : IsOpen {q : E | (q 0, q 1) ∈ Ω ∧ P (q 0, q 1) - ε < q 2 ∧
          q 2 < P (q 0, q 1) + ε} := by
        have hk : ∀ k : Fin 3, Continuous fun q : E => q k := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
        have hP' : Continuous fun q : E => P (q 0, q 1) :=
          hf.smooth.continuous.comp ((hk 0).prodMk (hk 1))
        exact (hf.isOpen.preimage ((hk 0).prodMk (hk 1))).inter
          ((isOpen_lt (hP'.sub continuous_const) (hk 2)).inter
            (isOpen_lt (hk 2) (hP'.add continuous_const)))
      filter_upwards [(contDiff_sphereChart s).continuous.continuousAt.eventually
        (hnear (show φ.toFun 1 (sphereChart s c) = directedPolar down p by rw [hc, hyp])),
        hQd.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show Q c ∈ _ by
          rw [hQc]; exact ⟨by simpa [hp] using hx, by simp [hp, hf.pos], by simp [hp, hf.pos]⟩))]
        with w hw ⟨hwΩ, hw1, hw2⟩
      have hq : Q w 2 = P (Q w 0, Q w 1) := (hf.graph (Q w) hwΩ hw1.le hw2.le).1
        ⟨sphereChart s w, by simp [norm_sphereChart], hw⟩
      rw [comp_apply, comp_apply, radialHeight_eq_exp hw, ← hσ]
      show exp (2 * σ * Q w 2) = _
      rw [hq]
    show fderiv ℝ _ c = 0
    rw [hev.fderiv_eq, fderiv_comp c ((hf.smooth.differentiable (by simp) _).const_mul _).exp hXd,
      show (Q c 0, Q c 1) = x by simp [hQc, hp],
      (((hf.smooth.differentiable (by simp) x).hasFDerivAt.congr_fderiv hx0).const_mul
        (2 * σ)).exp.fderiv]
    simp
  have hinj : InjOn Y {x ∈ Ω | fderiv ℝ P x = 0} := fun a _ b _ hab => by
    have := congrArg (fun y => directedPolarInv down (φ.toFun 1 y)) hab
    simp only [hY, φ.right_inv, directedPolarInv_directedPolar] at this
    exact Prod.ext (by simpa using congrArg (fun v : E => v 0) this)
      (by simpa using congrArg (fun v : E => v 1) this)
  have h2 := ncard_le_ncard (image_subset_iff.2 hYmem) hfin.sdiff
  rw [hinj.ncard_image, hf.critical] at h2
  have h3 := ncard_sdiff hsub (hfin.subset hsub)
  have h4 := ncard_le_ncard hsub hfin
  have h2' : 2 ≤ (sphereCritical (radialHeight φ) \ sphereCritical (radialHeight φ')).ncard := h2
  omega

end Canon.BridgeSphere
