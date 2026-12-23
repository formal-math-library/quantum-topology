import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.StraightVolume
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Lifts into sheets

Two sheets of a local homeomorphism that share one lift over a connected set share all lifts over
it. The points of hyperbolic space on the rays of a convex cone of forms form a connected set,
and representations by isometries preserving orientation act linearly on forms.

## Main results

* `Canon.mem_of_isPreconnected_sheets`
* `Canon.UpperHalfSpace3.isPreconnected_coneRegion`
* `Canon.UpperHalfSpace3.exists_formAction`
-/

noncomputable section

open Set Matrix Topology
open scoped MatrixGroups

namespace Canon

/-- Two sheets with a common lift of one point of a connected set have all lifts over it in
common. -/
theorem mem_of_isPreconnected_sheets {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {f : X → Y} (hf : IsLocalHomeomorph f) {U U' : Set X} (hU : IsOpen U)
    (hU' : IsOpen U') (hi : InjOn f U) (hi' : InjOn f U') {C : Set Y} (hC : IsPreconnected C)
    (hCU : C ⊆ f '' U) (hCU' : C ⊆ f '' U') {a : X} (ha : a ∈ U) (ha' : a ∈ U') (hfa : f a ∈ C)
    {p : X} (hp : p ∈ U) (hfp : f p ∈ C) : p ∈ U' := by
  set A := f '' (U ∩ U') with hA
  set B := {y | ∃ q ∈ U, ∃ q' ∈ U', f q = y ∧ f q' = y ∧ q ≠ q'} with hB
  have hBo : IsOpen B := by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨q, hq, q', hq', hy, hy', hne⟩ => ?_
    obtain ⟨V, V', hV, hV', hqV, hqV', hd⟩ := t2_separation hne
    refine ⟨f '' (U ∩ V) ∩ f '' (U' ∩ V'), ?_,
      (hf.isOpenMap _ (hU.inter hV)).inter (hf.isOpenMap _ (hU'.inter hV')),
      ⟨q, ⟨hq, hqV⟩, hy⟩, q', ⟨hq', hqV'⟩, hy'⟩
    rintro z ⟨⟨r, hr, rfl⟩, r', hr', he⟩
    exact ⟨r, hr.1, r', hr'.1, rfl, he, fun h => Set.disjoint_left.1 hd hr.2 (h ▸ hr'.2)⟩
  have hcov : C ⊆ A ∪ B := fun y hy => by
    obtain ⟨q, hq, hqy⟩ := hCU hy
    obtain ⟨q', hq', hqy'⟩ := hCU' hy
    rcases eq_or_ne q q' with rfl | hne
    · exact Or.inl ⟨q, ⟨hq, hq'⟩, hqy⟩
    · exact Or.inr ⟨q, hq, q', hq', hqy, hqy', hne⟩
  have hdisj : ∀ y, y ∈ A → y ∉ B := by
    rintro y ⟨r, ⟨hr, hr'⟩, rfl⟩ ⟨q, hq, q', hq', hy, hy', hne⟩
    exact hne ((hi hq hr hy).trans (hi' hq' hr' hy').symm)
  rcases hC.subset_or_subset (hf.isOpenMap _ (hU.inter hU')) hBo
    (Set.disjoint_left.2 hdisj) hcov with h | h
  · obtain ⟨q, ⟨hq, hq'⟩, he⟩ := h hfp
    exact hi hq hp he ▸ hq'
  · exact absurd (h hfa) (hdisj _ ⟨a, ⟨ha, ha'⟩, rfl⟩)

namespace UpperHalfSpace3

/-- The points whose forms lie in a set. -/
def coneRegion (C : Set (Fin 4 → ℝ)) : Set UpperHalfSpace3 := {p | lorentzPoint p ∈ C}

/-- The forms of the interior of the cone. -/
def timelike : Set (Fin 4 → ℝ) := {x | 0 < x 1 ∧ x 2 ^ 2 + x 3 ^ 2 < x 0 * x 1}

/-- A point is in the region of a cone when its form is in the cone. -/
theorem mem_coneRegion {C : Set (Fin 4 → ℝ)} {p : UpperHalfSpace3} :
    p ∈ coneRegion C ↔ lorentzPoint p ∈ C :=
  Iff.rfl

/-- The interior of the cone is open. -/
theorem isOpen_timelike : IsOpen timelike :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2))
      ((continuous_apply 0).mul (continuous_apply 1)))

/-- Forms of the interior are forms of the cone. -/
theorem isConeForm_of_timelike {x : Fin 4 → ℝ} (hx : x ∈ timelike) : IsConeForm x := by
  obtain ⟨h1, h2⟩ := hx
  have h0 : 0 < x 0 := pos_of_mul_pos_left
    (lt_of_le_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) h2) h1.le
  exact ⟨h0.le, h1.le, h2.le, add_pos h0 h1⟩

/-- The interior of the cone is convex. -/
theorem convex_timelike : Convex ℝ timelike := by
  intro x hx y hy a b ha hb hab
  have hc := cross_nonneg ⟨(isConeForm_of_timelike hx).1, (isConeForm_of_timelike hx).2.1,
    (isConeForm_of_timelike hx).2.2.1⟩ ⟨(isConeForm_of_timelike hy).1,
    (isConeForm_of_timelike hy).2.1, (isConeForm_of_timelike hy).2.2.1⟩
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    subst hab
    simp [timelike, hy1, hy2]
  refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · nlinarith [mul_pos ha hx1]
  · nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg ha.le hb),
      mul_lt_mul_of_pos_left hx2 (mul_pos ha ha),
          mul_le_mul_of_nonneg_left hy2.le (mul_nonneg hb hb)]

/-- The forms of points lie in the interior. -/
theorem lorentzPoint_timelike (p : UpperHalfSpace3) : lorentzPoint p ∈ timelike := by
  obtain ⟨⟨h0, h1, -, -⟩, hq⟩ := lorentzPoint_mem p
  exact ⟨h1.lt_of_ne fun h => by rw [← h] at hq; nlinarith, by linarith⟩

/-- The points on a ray of the interior. -/
theorem exists_point_of_timelike {x : Fin 4 → ℝ} (hx : x ∈ timelike) :
    ∃ c : ℝ, 0 < c ∧ lorentzPoint (IdealTetrahedron.formPoint (coordForm x)) = c • x := by
  have hdet : (coordForm x).det.re = x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2 := by
    simp [coordForm, Matrix.det_fin_two]
    ring
  have h11 : 0 < (coordForm x 1 1).re := by simpa [coordForm] using hx.1
  have hpos : 0 < (coordForm x).det.re := by rw [hdet]; linarith [hx.2]
  refine ⟨(√(coordForm x).det.re)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hpos), ?_⟩
  rw [lorentzPoint, IdealTetrahedron.toHermitian_formPoint (isHermitian_coordForm x) h11 hpos]
  funext k
  fin_cases k <;> simp [formCoords, coordForm]

/-- The point on the ray of the form of a point. -/
theorem formPoint_lorentzPoint {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace3) :
    IdealTetrahedron.formPoint (coordForm (c • lorentzPoint p)) = p := by
  refine IdealTetrahedron.formPoint_eq_of_eq_smul hc ?_
  have hp : p.toHermitian.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [toHermitian, mul_comm]
  rw [show c • lorentzPoint p = formCoords (c • p.toHermitian) by
    funext k; fin_cases k <;> simp [lorentzPoint, formCoords]]
  exact coordForm_formCoords (hp.smul (IsSelfAdjoint.all c))

/-- The point of a form depends continuously on it. -/
theorem continuousOn_point :
    ContinuousOn (fun x => IdealTetrahedron.formPoint (coordForm x)) timelike := by
  refine IdealTetrahedron.continuousOn_formPoint.comp (Continuous.continuousOn ?_) fun x hx =>
    ⟨by simpa [coordForm] using hx.1,
      by simp [coordForm, Matrix.det_fin_two]; nlinarith [hx.2]⟩
  refine continuous_pi fun a => continuous_pi fun b => ?_
  fin_cases a <;> fin_cases b <;> simp [coordForm, Complex.mk_eq_add_mul_I] <;> fun_prop

/-- The points on the rays of a convex cone form a connected set. -/
theorem isPreconnected_coneRegion {C : Set (Fin 4 → ℝ)} (hC : Convex ℝ C)
    (hsmul : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) : IsPreconnected (coneRegion C) := by
  have e : coneRegion C =
      (fun x => IdealTetrahedron.formPoint (coordForm x)) '' (C ∩ timelike) := by
    ext p
    constructor
    · intro hp
      refine ⟨lorentzPoint p, ⟨hp, lorentzPoint_timelike p⟩, ?_⟩
      simpa using formPoint_lorentzPoint one_pos p
    · rintro ⟨x, ⟨hxC, hxt⟩, rfl⟩
      obtain ⟨c, hc, he⟩ := exists_point_of_timelike hxt
      show lorentzPoint _ ∈ C
      rw [he]
      exact hsmul x hxC c hc
  rw [e]
  exact (hC.inter convex_timelike).isPreconnected.image _
    (continuousOn_point.mono inter_subset_right)

/-- The closed cone spanned by finitely many forms. -/
def spanCone {k : ℕ} (w : Fin k → Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {x | ∃ t : Fin k → ℝ, (∀ l, 0 ≤ t l) ∧ ∑ l, t l • w l = x}

/-- A cone spanned inside a cone lies in it. -/
theorem spanCone_subset {k n : ℕ} {v : Fin k → Fin 4 → ℝ} {w : Fin n → Fin 4 → ℝ}
    (h : ∀ l, v l ∈ spanCone w) : spanCone v ⊆ spanCone w := by
  choose s hs hsv using h
  rintro x ⟨t, ht, rfl⟩
  refine ⟨fun j => ∑ l, t l * s l j,
    fun j => Finset.sum_nonneg fun l _ => mul_nonneg (ht l) (hs l j), ?_⟩
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hsv]

/-- The non-negative multiples of a member lie in the spanned cone. -/
theorem smul_mem_spanCone {k : ℕ} (w : Fin k → Fin 4 → ℝ) (l : Fin k) {c : ℝ} (hc : 0 ≤ c) :
    c • w l ∈ spanCone w :=
  ⟨Pi.single l c, fun j => by by_cases h : j = l <;> simp [h, hc], by
    rw [Fintype.sum_eq_single l fun j hj => by simp [hj], Pi.single_eq_same]⟩

/-- The closed cone is convex and a cone. -/
theorem spanCone_convex_smul {k : ℕ} (w : Fin k → Fin 4 → ℝ) :
    Convex ℝ (spanCone w) ∧ ∀ x ∈ spanCone w, ∀ c : ℝ, 0 < c → c • x ∈ spanCone w := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ a b ha hb -
    exact ⟨fun l => a * t l + b * u l,
      fun l => add_nonneg (mul_nonneg ha (ht l)) (mul_nonneg hb (hu l)),
      by simp [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]⟩
  · rintro _ ⟨t, ht, rfl⟩ c hc
    exact ⟨fun l => c * t l, fun l => mul_nonneg hc.le (ht l),
      by simp [Finset.smul_sum, smul_smul]⟩

/-- Points counted by four forms lie in their closed cone. -/
theorem mem_spanCone_of_coneSign {w : Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (h : coneSign w x ≠ 0) : x ∈ spanCone w := by
  have hdet : (Matrix.of w).det ≠ 0 := fun h0 => h (coneSign_eq_zero_of_det_eq_zero h0 x)
  obtain ⟨c, hc⟩ := exists_coords hdet x
  rw [← hc, coneSign_sum hdet] at h
  exact ⟨c, fun l => ((ite_ne_right_iff.1 h).1 l).le, hc⟩

/-- A cone spanned inside a convex cone has its region in that of the cone. -/
theorem coneRegion_spanCone_subset {k : ℕ} {w : Fin k → Fin 4 → ℝ} {C : Set (Fin 4 → ℝ)}
    (hC : Convex ℝ C) (hCs : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) (hw : ∀ l, w l ∈ C) :
    coneRegion (spanCone w) ⊆ coneRegion C := by
  rintro y ⟨t, ht, hty⟩
  have hS : 0 < ∑ l, t l := by
    refine (Finset.sum_nonneg fun l _ => ht l).lt_of_ne fun h0 => ?_
    have h1 := congrFun hty 1
    simp [(Finset.sum_eq_zero_iff_of_nonneg fun l _ => ht l).1 h0.symm, lorentzPoint_eq] at h1
    exact y.height_pos.ne h1
  rw [mem_coneRegion, ← hty]
  convert hCs _ (hC.sum_mem (t := Finset.univ) (w := fun l => t l / ∑ j, t j)
    (fun l _ => div_nonneg (ht l) hS.le) (by rw [← Finset.sum_div, div_self hS.ne'])
    fun l _ => hw l) _ hS using 1
  simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hS.ne']

/-- A representation by isometries of `SL(2, ℂ)` acts linearly on forms. -/
theorem exists_formAction {Γ : Type*} [Group Γ] (ρ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (hρ : ∀ γ, ∃ g : SL(2, ℂ), ρ γ = toIsometryEquiv g) :
    ∃ A : Γ →* Matrix (Fin 4) (Fin 4) ℝ,
      ∀ γ, ∃ g : SL(2, ℂ), ρ γ = toIsometryEquiv g ∧ A γ = congrMatrix g := by
  choose g hg using hρ
  have hwd : ∀ {a b : SL(2, ℂ)}, toIsometryEquiv a = toIsometryEquiv b →
      congrMatrix a = congrMatrix b := fun {a b} h => by
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq h with rfl | rfl
    · rfl
    · rw [Matrix.SpecialLinearGroup.coe_neg, congrMatrix_neg]
  refine ⟨⟨⟨fun γ => congrMatrix (g γ), ?_⟩, fun γ δ => ?_⟩, fun γ => ⟨g γ, hg γ, rfl⟩⟩
  · rw [hwd (b := 1) (by rw [← hg, map_one, map_one]), Matrix.SpecialLinearGroup.coe_one,
      congrMatrix_one]
  show congrMatrix (g (γ * δ)) = congrMatrix (g γ) * congrMatrix (g δ)
  rw [← congrMatrix_mul, ← Matrix.SpecialLinearGroup.coe_mul]
  exact hwd (by rw [map_mul, ← hg, ← hg, ← hg, map_mul])

/-- The form scaled to trace one. -/
def normalizeForm (x : Fin 4 → ℝ) : Fin 4 → ℝ := (formTrace x)⁻¹ • x

/-- Scaling to trace one keeps the cone, and gives trace one. -/
theorem IsConeForm.normalize {x : Fin 4 → ℝ} (hx : IsConeForm x) :
    IsConeForm (normalizeForm x) ∧ formTrace (normalizeForm x) = 1 :=
  ⟨IsConeForm.smul hx (inv_pos.2 hx.2.2.2), by
    rw [normalizeForm, map_smul, smul_eq_mul, inv_mul_cancel₀ hx.2.2.2.ne']⟩

/-- Positive multiples scale to the same form. -/
theorem normalizeForm_smul {c : ℝ} (hc : c ≠ 0) (x : Fin 4 → ℝ) :
    normalizeForm (c • x) = normalizeForm x := by
  rw [normalizeForm, normalizeForm, map_smul, smul_smul, smul_eq_mul, mul_inv, mul_comm c⁻¹,
    mul_assoc, inv_mul_cancel₀ hc, mul_one]

end UpperHalfSpace3

end Canon

end
