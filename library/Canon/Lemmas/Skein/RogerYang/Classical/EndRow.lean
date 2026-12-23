/-
The rows of the strips that start at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel
import Canon.Lemmas.Skein.RogerYang.Classical.StripTransport
import Canon.Lemmas.Skein.Relative.Narrow

/-!
# Strips that start at a puncture

A strip of a link has its core over the punctured surface except possibly at its two ends.  When
it starts at a puncture, the lift of its core that ends at the chosen lift of its end has an end
vector at the puncture.  This vector, turned by the correction at the end and multiplied by the
sign of the frames, is the row of the strip.  The row of a strip that is continued over the
punctured surface is the row of the strip times the matrix of the continuation.

## Main definitions and statements

* `Skein.RogerYang.Classical.IsLinkStrip`: the strips of links.
* `Skein.RogerYang.Classical.IsEndData`, `endVec`, `endRow`: the end vector and the row.
* `Skein.RogerYang.Classical.endRow_add`: the row of a continued strip.
-/

open scoped Manifold ContDiff MatrixGroups Matrix
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign
open Skein.RibbonSurgery (IsStrip)

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Type*} {ι : U → Sbar} {S : ℝ × ℝ → Sbar × ℝ} {ℓ : ℝ}

/-! ### The strips of links -/

/-- The map `S` is a strip of a link: a strip of length `ℓ` whose core lies over the punctured
surface between its ends. -/
structure IsLinkStrip (ι : U → Sbar) (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) : Prop where
  /-- The map is a strip. -/
  isStrip : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) univ S ℓ
  /-- Between the ends the core is over the punctured surface. -/
  core_mem : ∀ x ∈ Ioo 0 ℓ, (S (x, 0)).1 ∈ range ι

/-- A strip of a link with both ends over the punctured surface has its core there. -/
theorem IsLinkStrip.forall_mem (hS : IsLinkStrip ι S ℓ) (h₀ : (S (0, 0)).1 ∈ range ι)
    (h₁ : (S (ℓ, 0)).1 ∈ range ι) : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 ∈ range ι := fun x hx => by
  rcases eq_or_ne x 0 with rfl | h
  · exact h₀
  rcases eq_or_ne x ℓ with rfl | h'
  · exact h₁
  exact hS.core_mem x ⟨lt_of_le_of_ne hx.1 (Ne.symm h), lt_of_le_of_ne hx.2 h'⟩

/-- A strip of a link read through an affine change of the parameter along it. -/
theorem IsLinkStrip.affine (hS : IsLinkStrip ι S ℓ) {c w ℓ' : ℝ} (hw : w ≠ 0) (hℓ' : 0 < ℓ')
    (hmap : ∀ y ∈ Icc 0 ℓ', c + w * y ∈ Icc 0 ℓ) :
    IsLinkStrip ι (fun q => S (c + w * q.1, q.2)) ℓ' := by
  let A : ℝ × ℝ → ℝ × ℝ := fun q => (c + w * q.1, q.2)
  have hA : ∀ z, HasFDerivAt A ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := fun z =>
    ((hasFDerivAt_fst.const_mul w).const_add c).prodMk hasFDerivAt_snd
  have hm : MapsTo A (Icc 0 ℓ' ×ˢ Icc (-1) 1) (Icc 0 ℓ ×ˢ Icc (-1) 1) :=
    fun q hq => ⟨hmap _ hq.1, hq.2⟩
  have hAs : ContDiff ℝ ∞ A := by fun_prop
  refine ⟨⟨hℓ', hS.isStrip.contMDiffOn.comp hAs.contMDiff.contMDiffOn hm, fun z hz => ?_,
    mapsTo_univ _ _, fun x _ t _ h => ?_⟩, fun x hx => hS.core_mem _ ?_⟩
  · refine KRel.injective_mfderivWithin_comp hS.isStrip.contMDiffOn
      ((uniqueDiffOn_Icc hℓ').prod (uniqueDiffOn_Icc (by norm_num))) hm hz
      (hA z).differentiableAt ?_ (hS.isStrip.injective_mfderivWithin _ (hm hz))
    rw [(hA z).fderiv]
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    simpa [hw] using e
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  · have h₀ := hmap 0 ⟨le_rfl, hℓ'.le⟩
    have h₁ := hmap ℓ' ⟨hℓ'.le, le_rfl⟩
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨by nlinarith [h₁.1, hx.2], by nlinarith [h₀.2, hx.1]⟩
    · exact ⟨by nlinarith [h₀.1, hx.1], by nlinarith [h₁.2, hx.2]⟩

/-- A first part of a strip of a link. -/
theorem IsLinkStrip.restrict (hS : IsLinkStrip ι S ℓ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ ℓ) :
    IsLinkStrip ι S a := by
  simpa using hS.affine (c := 0) one_ne_zero ha fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- A later part of a strip of a link. -/
theorem IsLinkStrip.shift (hS : IsLinkStrip ι S ℓ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a + b ≤ ℓ) : IsLinkStrip ι (fun q => S (a + q.1, q.2)) b := by
  simpa using hS.affine (c := a) one_ne_zero hb fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- A strip of a link read with a positive speed. -/
theorem IsLinkStrip.scale (hS : IsLinkStrip ι S ℓ) {w ℓ' : ℝ} (hw : 0 < w) (hℓ : w * ℓ' = ℓ) :
    IsLinkStrip ι (fun q => S (w * q.1, q.2)) ℓ' := by
  have hℓ' : 0 < ℓ' := pos_of_mul_pos_right (hℓ.symm ▸ hS.isStrip.pos) hw.le
  simpa using hS.affine (c := 0) hw.ne' hℓ' fun y hy =>
    ⟨by nlinarith [hy.1], by rw [← hℓ]; nlinarith [hy.2]⟩

/-- A strip of a link run backwards. -/
theorem IsLinkStrip.reverse (hS : IsLinkStrip ι S ℓ) :
    IsLinkStrip ι (fun q => S (ℓ - q.1, q.2)) ℓ := by
  simpa [← sub_eq_add_neg] using hS.affine (c := ℓ) (neg_ne_zero.2 one_ne_zero) hS.isStrip.pos
    fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-! ### Velocities -/

/-- The velocity of the core of a strip of length `ℓ` at the time `x`. -/
def stripVelocity (S : ℝ × ℝ → Sbar × ℝ) (ℓ x : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) S (Icc 0 ℓ ×ˢ Icc (-1) 1) (x, 0)
    ((1, 0) : ℝ × ℝ)

/-- The slope of a strip of length `ℓ` at its start. -/
def stripSlope (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) : ℝ :=
  (stripVelocity S ℓ 0).2 / ‖(stripVelocity S ℓ 0).1‖

/-- The velocity depends on the rectangle alone. -/
theorem stripVelocity_congr {S' : ℝ × ℝ → Sbar × ℝ} (h : EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1))
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) : stripVelocity S ℓ x = stripVelocity S' ℓ x := by
  rw [stripVelocity, stripVelocity,
    mfderivWithin_congr (f₁ := S) (f := S') (fun z hz => h hz) (h (mk_zero_mem_rect hx))]
  rfl

/-- The velocity after an affine change of the parameter along the strip. -/
theorem stripVelocity_affine (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) univ S ℓ) {c w ℓ' : ℝ}
    (hℓ' : 0 < ℓ') (hmap : ∀ y ∈ Icc 0 ℓ', c + w * y ∈ Icc 0 ℓ) {x : ℝ} (hx : x ∈ Icc 0 ℓ') :
    stripVelocity (fun q => S (c + w * q.1, q.2)) ℓ' x = w • stripVelocity S ℓ (c + w * x) := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) S (Icc 0 ℓ ×ˢ Icc (-1) 1) (c + w * x, 0)
  refine (mfderivWithin_affine hS hℓ' hmap hx _).trans ?_
  change L (w * 1, 0) = w • L (1, 0)
  rw [← map_smul]
  simp

/-- The slope at the start does not change with the speed. -/
theorem stripSlope_scale (hS : IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) univ S ℓ) {w ℓ' : ℝ} (hw : 0 < w)
    (hℓ' : 0 < ℓ') (hle : w * ℓ' ≤ ℓ) :
    stripSlope (fun q => S (w * q.1, q.2)) ℓ' = stripSlope S ℓ := by
  have h := stripVelocity_affine (c := 0) (w := w) hS hℓ'
    (fun y hy => ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩) (left_mem_Icc.2 hℓ'.le)
  simp only [mul_zero, zero_add] at h
  simp only [stripSlope, h, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hw.le,
    smul_eq_mul, mul_div_mul_left _ _ hw.ne']

/-! ### End vectors -/

variable [TopologicalSpace U] {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → U}
  {Γ : Subgroup SL(2, ℝ)}

variable {h : Puncture ι → ℝ} (E : ∀ v, EndModel ι j N p Γ v (h v)) (σ : Sbar → ℍ)

/-- The vector `u` is the end vector at the start of the strip, which lies at a puncture, of the
lift of the core that ends at the chosen lift of the end. -/
def IsEndData (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) (u : ℝ × ℝ) : Prop :=
  ∃ (α : ℝ → ℍ) (v : Puncture ι), v.1 = (S (0, 0)).1 ∧ ContinuousOn α (Ioc 0 ℓ) ∧
    (∀ x ∈ Ioc 0 ℓ, ι (p (α x)) = (S (x, 0)).1) ∧ α ℓ = σ (S (ℓ, 0)).1 ∧
    (E v).HasEndVec α 0 (stripSlope S ℓ) u

open scoped _root_.Classical in
/-- The end vector at the start of a strip, and `0` when there is none. -/
def endVec (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) : ℝ × ℝ :=
  if H : ∃ u, IsEndData E σ S ℓ u then H.choose else 0

/-- The row of a strip that starts at a puncture: the sign of its frames times its end vector,
turned by a quarter and corrected at the end. -/
def endRow (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) : Fin 2 → ℝ :=
  let F := stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ
  (((seg F 0 ℓ : ℤˣ) : ℤ) : ℝ) •
    (![-(endVec E σ S ℓ).2, (endVec E σ S ℓ).1] ᵥ* (halfTurn (F ℓ))ᵀ)

variable {E σ}

/-- The end vector of a strip is unique. -/
theorem IsEndData.unique (hΓ : IsSpinGroup ι j N p Γ) (hι : Function.Injective ι)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) (hℓ : 0 < ℓ)
    {u u' : ℝ × ℝ} (hu : IsEndData E σ S ℓ u) (hu' : IsEndData E σ S ℓ u') : u = u' := by
  obtain ⟨α, v, e, hα, hp, hend, hv⟩ := hu
  obtain ⟨α', v', e', hα', hp', hend', hv'⟩ := hu'
  obtain rfl : v' = v := Subtype.ext (e'.trans e.symm)
  have hU := hΓ.isUniformization
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  have heq : EqOn α' α (Ioc 0 ℓ) := cov.eqOn_of_comp_eqOn isPreconnected_Ioc hα' hα
    (fun t ht => hι ((hp' t ht).trans (hp t ht).symm)) (right_mem_Ioc.2 hℓ)
    (hend'.trans hend.symm)
  have g := hv.smul Γ.one_mem (α' := α') hℓ fun t ht => by rw [heq ht, one_smul]
  rw [mobVec_one] at g
  exact g.unique hΓ (hj _) (hN _) hv'

/-- The end vector from any data. -/
theorem endVec_eq (hΓ : IsSpinGroup ι j N p Γ) (hι : Function.Injective ι)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) (hℓ : 0 < ℓ)
    {u : ℝ × ℝ} (hu : IsEndData E σ S ℓ u) : endVec E σ S ℓ = u := by
  have H : ∃ u, IsEndData E σ S ℓ u := ⟨u, hu⟩
  rw [endVec, dif_pos H]
  exact H.choose_spec.unique hΓ hι hj hN hℓ hu

omit [TopologicalSpace U] in
/-- Strips with the same data have the same end vector. -/
theorem endVec_congr {S' : ℝ × ℝ → Sbar × ℝ} {ℓ' : ℝ}
    (e : ∀ u, IsEndData E σ S ℓ u ↔ IsEndData E σ S' ℓ' u) :
    endVec E σ S ℓ = endVec E σ S' ℓ' := by
  have e' : IsEndData E σ S ℓ = IsEndData E σ S' ℓ' := funext fun u => propext (e u)
  unfold endVec
  revert e'
  generalize IsEndData E σ S ℓ = P
  rintro rfl
  rfl

omit [TopologicalSpace U] in
/-- The data of a strip are those of any strip equal to it on the rectangle. -/
theorem IsEndData.congr {S' : ℝ × ℝ → Sbar × ℝ} (hℓ : 0 ≤ ℓ)
    (e : EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1)) {u : ℝ × ℝ} (hu : IsEndData E σ S ℓ u) :
    IsEndData E σ S' ℓ u := by
  obtain ⟨α, v, e₀, hα, hp, hend, hv⟩ := hu
  have ez : ∀ x ∈ Icc 0 ℓ, (S (x, 0)).1 = (S' (x, 0)).1 := fun x hx =>
    congrArg Prod.fst (e (mk_zero_mem_rect hx))
  have esl : stripSlope S ℓ = stripSlope S' ℓ := by
    rw [stripSlope, stripSlope, stripVelocity_congr e (left_mem_Icc.2 hℓ)]
  exact ⟨α, v, e₀.trans (ez 0 (left_mem_Icc.2 hℓ)), hα,
    fun x hx => (hp x hx).trans (ez x (Ioc_subset_Icc_self hx)),
    hend.trans (congrArg σ (ez ℓ (right_mem_Icc.2 hℓ))), esl ▸ hv⟩

omit [TopologicalSpace U] in
/-- The row of a strip depends on the rectangle alone. -/
theorem endRow_congr {S' : ℝ × ℝ → Sbar × ℝ} (hℓ : 0 ≤ ℓ)
    (e : EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1)) : endRow E σ S ℓ = endRow E σ S' ℓ := by
  have hF : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ)
      (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S' ℓ) (uIcc 0 ℓ) :=
    fun x hx => stripFrame_congr e (uIcc_of_le hℓ ▸ hx)
  simp only [endRow]
  rw [seg, segValue_congr hF, hF right_mem_uIcc,
    endVec_congr fun u => ⟨IsEndData.congr hℓ e, IsEndData.congr hℓ e.symm⟩]

omit [TopologicalSpace U] in
/-- The data of a strip read with a positive speed. -/
theorem IsEndData.scale (hS : IsLinkStrip ι S ℓ) {w ℓ' : ℝ} (hw : 0 < w) (hℓ : w * ℓ' = ℓ)
    {u : ℝ × ℝ} (hu : IsEndData E σ S ℓ u) :
    IsEndData E σ (fun q => S (w * q.1, q.2)) ℓ' u := by
  obtain ⟨α, v, e₀, hα, hp, hend, hv⟩ := hu
  have hℓ' : 0 < ℓ' := pos_of_mul_pos_right (hℓ.symm ▸ hS.isStrip.pos) hw.le
  have hm : MapsTo (w * ·) (Ioc 0 ℓ') (Ioc 0 ℓ) := fun x hx =>
    ⟨mul_pos hw hx.1, by rw [← hℓ]; exact mul_le_mul_of_nonneg_left hx.2 hw.le⟩
  refine ⟨fun x => α (w * x), v, by simpa using e₀,
    hα.comp (continuous_const_mul w).continuousOn hm, fun x hx => hp _ (hm hx),
    by simp [hℓ, hend], ?_⟩
  rw [stripSlope_scale hS.isStrip hw hℓ' hℓ.le]
  exact hv.comp_mul hw

variable [IsManifold (𝓡 2) ∞ Sbar]

omit [TopologicalSpace U] in
/-- The row of a strip read with a positive speed is the row of the strip. -/
theorem endRow_scale
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hS : IsLinkStrip ι S ℓ) {w ℓ' : ℝ} (hw : 0 < w) (hℓ : w * ℓ' = ℓ) :
    endRow E σ (fun q => S (w * q.1, q.2)) ℓ' = endRow E σ S ℓ := by
  have hℓ' : 0 < ℓ' := pos_of_mul_pos_right (hℓ.symm ▸ hS.isStrip.pos) hw.le
  have hmap : ∀ x ∈ Icc 0 ℓ', 0 + w * x ∈ Icc 0 ℓ := fun x hx =>
    ⟨by nlinarith [hx.1], by rw [← hℓ]; nlinarith [hx.2]⟩
  have hF : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => S (w * q.1, q.2)) ℓ')
      (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ ∘ (w * ·))
      (uIcc 0 ℓ') := fun x hx => by
    simpa using stripFrame_affine hτ hS.isStrip hw hℓ' hmap (uIcc_of_le hℓ'.le ▸ hx)
  have hd : endVec E σ (fun q => S (w * q.1, q.2)) ℓ' = endVec E σ S ℓ := by
    refine endVec_congr fun u => ⟨fun hu => ?_, IsEndData.scale hS hw hℓ⟩
    have hi : w⁻¹ * ℓ = ℓ' := by rw [← hℓ, inv_mul_cancel_left₀ hw.ne']
    have h := hu.scale (hS.scale hw hℓ) (inv_pos.2 hw) hi
    simpa [← mul_assoc, mul_inv_cancel₀ hw.ne'] using h
  simp only [endRow]
  rw [seg, segValue_congr hF, segValue_comp ordConnected_Icc
      (continuousOn_stripFrame hτ hS.isStrip) (by fun_prop)
      (fun x hx => by simpa using hmap x (uIcc_of_le hℓ'.le ▸ hx)),
    hF right_mem_uIcc, hd]
  simp [hℓ]

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The row of a vector times a matrix is the row of the vector moved by the inverse. -/
theorem vecMul_eq_mobVec_inv (g : SL(2, ℝ)) (u : ℝ × ℝ) :
    ![-u.2, u.1] ᵥ* (g : Matrix (Fin 2) (Fin 2) ℝ) =
      ![-(mobVec g⁻¹ u).2, (mobVec g⁻¹ u).1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, mobVec, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two] <;> ring

/-- **The row of a continued strip** is the row of the strip times the matrix of the
continuation. -/
theorem endRow_add (hι : IsOpenEmbedding ι) (hΓ : IsSpinGroup ι j N p Γ)
    (hσ : IsLiftSection ι p σ)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hS : IsLinkStrip ι S (a + b))
    (hend : (S (a + b, 0)).1 ∈ range ι) :
    endRow E σ S (a + b) =
      endRow E σ S a ᵥ* stripMatrix ι j N p Γ σ (fun q => S (a + q.1, q.2)) b := by
  let F := stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S (a + b)
  have hFc : ContinuousOn F (Icc 0 (a + b)) := continuousOn_stripFrame hτ hS.isStrip
  have hab : (0 : ℝ) ≤ a + b := hS.isStrip.pos.le
  have haI : a ∈ Ioo 0 (a + b) := ⟨ha, by linarith⟩
  have hF₁ : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S a) F
      (uIcc 0 a) := fun x hx => by
    have h := stripFrame_affine hτ hS.isStrip one_pos ha
      (c := 0) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) (uIcc_of_le ha.le ▸ hx)
    simp only [zero_add, one_mul] at h
    exact h
  have hF₂ : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => S (a + q.1, q.2)) b) (F ∘ (a + ·)) (uIcc 0 b) := fun x hx => by
    have h := stripFrame_affine hτ hS.isStrip one_pos hb
      (c := a) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) (uIcc_of_le hb.le ▸ hx)
    simp only [one_mul] at h
    exact h
  have hU := hΓ.isUniformization
  have hT : IsLinkStrip ι (fun q => S (a + q.1, q.2)) b := hS.shift ha.le hb le_rfl
  obtain ⟨l, g, hg, hl, h0, h1⟩ := exists_coreLift_of_isStrip hι hU hσ hT.isStrip
    (hT.forall_mem (by simpa using hS.core_mem a haI) hend)
  have hd : stripDeck ι p Γ σ (fun q => S (a + q.1, q.2)) b = g := by
    rw [stripDeck_eq (σ := σ) (S := fun q => S (a + q.1, q.2)) hι.injective hU
      hΓ.neg_one_notMem hb.le hl Γ.one_mem hg
      (by rw [h0, one_smul]) h1, inv_one, one_mul]
  simp only [add_zero] at h0
  dsimp only at hl h1
  have hsl : stripSlope S a = stripSlope S (a + b) := by
    simpa using stripSlope_scale hS.isStrip one_pos ha (by linarith)
  have key : endVec E σ S (a + b) = mobVec g⁻¹ (endVec E σ S a) := by
    by_cases H : ∃ u, IsEndData E σ S a u
    · obtain ⟨u, hu⟩ := H
      rw [endVec_eq hΓ hι.injective hj hN ha hu]
      refine endVec_eq hΓ hι.injective hj hN hS.isStrip.pos ?_
      obtain ⟨α, v, e₀, hα, hp, hαa, hv⟩ := hu
      refine ⟨fun x => g⁻¹ • if x ≤ a then α x else l (x - a), v, e₀, ?_, fun x hx => ?_, ?_,
        hsl ▸ hv.smul (Γ.inv_mem hg) ha fun t ht => by rw [if_pos ht.2]⟩
      · refine (continuous_const_smul g⁻¹).comp_continuousOn (ContinuousOn.if ?_ ?_ ?_)
        · rintro x ⟨-, hx⟩
          obtain rfl : x = a := by simpa [show {y : ℝ | y ≤ a} = Iic a from rfl] using hx
          rw [hαa, sub_self, h0]
        · refine hα.mono fun x hx => ⟨hx.1.1, ?_⟩
          simpa [show {y : ℝ | y ≤ a} = Iic a from rfl] using hx.2
        · exact (l.continuous.comp (continuous_sub_right a)).continuousOn
      · dsimp only
        rw [hU.apply_smul (Γ.inv_mem hg)]
        split_ifs with hxa
        · exact hp x ⟨hx.1, hxa⟩
        · rw [hl (x - a) ⟨by linarith, by linarith [hx.2]⟩, add_sub_cancel]
      · change g⁻¹ • (if a + b ≤ a then α (a + b) else l (a + b - a)) = _
        rw [if_neg (by linarith), add_sub_cancel_left, h1, inv_smul_smul]
    · rw [endVec, endVec, dif_neg H, dif_neg]
      · simp [mobVec, Prod.mk_zero_zero]
      rintro ⟨u, α, v, e₀, hα, hp, -, hv⟩
      obtain ⟨w, hw⟩ := hS.core_mem a haI
      obtain ⟨g', hg', hge⟩ := (hU.2.2.2 (σ (S (a, 0)).1) (α a)).1 (hι.injective (by
        rw [hp a ⟨ha, by linarith⟩, ← hw, hσ w]))
      refine H ⟨mobVec g'⁻¹ u, fun x => g'⁻¹ • α x, v, e₀,
        (continuous_const_smul _).comp_continuousOn (hα.mono (Ioc_subset_Ioc_right (by linarith))),
        fun x hx => ?_, by simp only [← hge, inv_smul_smul],
        hsl.symm ▸ hv.smul (Γ.inv_mem hg') ha fun _ _ => rfl⟩
      rw [hU.apply_smul (Γ.inv_mem hg'), hp x ⟨hx.1, by linarith [hx.2]⟩]
  simp only [endRow, stripMatrix, seg]
  rw [segValue_congr hF₁, segValue_congr hF₂, segValue_comp ordConnected_Icc hFc (by fun_prop)
      (fun x hx => ⟨by linarith [(uIcc_of_le hb.le ▸ hx : x ∈ Icc 0 b).1],
        by linarith [(uIcc_of_le hb.le ▸ hx : x ∈ Icc 0 b).2]⟩),
    hF₁ right_mem_uIcc, hF₂ left_mem_uIcc, hF₂ right_mem_uIcc, hd, key]
  simp only [Function.comp_apply, add_zero]
  rw [← segValue_mul_segValue ordConnected_Icc hFc (left_mem_Icc.2 hab) (Ioo_subset_Icc_self haI)
    (right_mem_Icc.2 hab)]
  simp only [Units.val_mul, Int.cast_mul, Matrix.smul_vecMul, Matrix.vecMul_smul, smul_smul,
    Matrix.vecMul_vecMul]
  congr 1
  · exact mul_comm _ _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_halfTurn_mul_self, Matrix.one_mul,
    ← Matrix.vecMul_vecMul, vecMul_eq_mobVec_inv]

end Skein.RogerYang.Classical

end
