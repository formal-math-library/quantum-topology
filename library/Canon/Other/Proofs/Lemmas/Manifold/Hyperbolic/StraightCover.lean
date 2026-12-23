import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCount
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SheetLift
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Straight covers of a developing pair

A straight cover is a finite family of straight simplices, each lifted into a sheet of the
developing map, whose translates by the group are locally finite and have faces that cancel. The
number of times they cover a point, with signs, is then constant, and when it is one the developed
volume is the sum of the signed volumes.

## Main results

* `Canon.UpperHalfSpace3.StraightCover.exists_degree_eq`: the count is constant.
* `Canon.UpperHalfSpace3.StraightCover.lintegral_fiberCount`: the developed volume.
-/

noncomputable section

open Set Matrix MeasureTheory Topology
open scoped MatrixGroups ENNReal

namespace Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- Around every point there is a small sheet whose image is the points of a convex cone. -/
theorem exists_convexSheet (D : HyperbolicDevelopingPair Γ) (p₀ : UpperHalfSpace3) {ε : ℝ}
    (hε : 0 < ε) : ∃ U, IsOpen U ∧ p₀ ∈ U ∧ U ⊆ Metric.ball p₀ ε ∧ InjOn D.developingMap U ∧
      ∃ K : Set (Fin 4 → ℝ), Convex ℝ K ∧ (∀ x ∈ K, ∀ c : ℝ, 0 < c → c • x ∈ K) ∧ K ⊆ timelike ∧
        D.developingMap '' U = coneRegion K := by
  obtain ⟨e, he, hfe⟩ := D.isLocalHomeomorph p₀
  set V := e.source ∩ Metric.ball p₀ ε
  have hVo : IsOpen V := e.open_source.inter Metric.isOpen_ball
  have hVi : InjOn D.developingMap V := by rw [hfe]; exact e.injOn.mono inter_subset_left
  have himg : IsOpen (D.developingMap '' V) := D.isLocalHomeomorph.isOpenMap V hVo
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((continuousOn_point.isOpen_inter_preimage isOpen_timelike himg).mem_nhds
      (show lorentzPoint (D.developingMap p₀) ∈ _ from ⟨lorentzPoint_timelike _, by
        have := formPoint_lorentzPoint one_pos (D.developingMap p₀)
        rw [one_smul] at this
        rw [mem_preimage, this]
        exact ⟨p₀, ⟨he, Metric.mem_ball_self hε⟩, rfl⟩⟩))
  set K : Set (Fin 4 → ℝ) :=
    {x | ∃ c : ℝ, 0 < c ∧ c • x ∈ Metric.ball (lorentzPoint (D.developingMap p₀)) δ} with hK
  have hKc : Convex ℝ K := by
    rintro x ⟨c, hc, hx⟩ y ⟨d, hd, hy⟩ a b ha hb hab
    have hpos : 0 < a / c + b / d := by
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab; subst hab; positivity
      · positivity
    refine ⟨(a / c + b / d)⁻¹, inv_pos.2 hpos, ?_⟩
    convert (convex_ball (lorentzPoint (D.developingMap p₀)) δ) hx hy
      (show 0 ≤ a / c / (a / c + b / d) by positivity)
      (show 0 ≤ b / d / (a / c + b / d) by positivity)
      (by rw [← add_div, div_self hpos.ne']) using 1
    match_scalars <;> field_simp
  have hKs : ∀ x ∈ K, ∀ c : ℝ, 0 < c → c • x ∈ K := fun x ⟨d, hd, hx⟩ c hc =>
    ⟨d / c, div_pos hd hc, by rwa [smul_smul, div_mul_cancel₀ _ hc.ne']⟩
  have hKV : coneRegion K ⊆ D.developingMap '' V := fun y ⟨c, hc, hy⟩ => by
    have := (hball hy).2
    rwa [mem_preimage, formPoint_lorentzPoint hc] at this
  have hKt : K ⊆ timelike := by
    rintro x ⟨c, hc, hx⟩
    obtain ⟨h1, h2⟩ := (hball hx).1
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    refine ⟨pos_of_mul_pos_right h1 hc.le, lt_of_mul_lt_mul_left ?_ (sq_nonneg c)⟩
    calc c ^ 2 * (x 2 ^ 2 + x 3 ^ 2) = (c * x 2) ^ 2 + (c * x 3) ^ 2 := by ring
      _ < c * x 0 * (c * x 1) := h2
      _ = _ := by ring
  refine ⟨V ∩ D.developingMap ⁻¹' coneRegion K, hVo.inter (IsOpen.preimage
    D.isLocalHomeomorph.continuous ?_), ⟨⟨he, Metric.mem_ball_self hε⟩, 1, one_pos, by
      rw [one_smul]; exact Metric.mem_ball_self hδ⟩, fun q hq => hq.1.2,
    hVi.mono inter_subset_left, K, hKc, hKs, hKt, Subset.antisymm ?_ fun y hy => ?_⟩
  · have : coneRegion K = ⋃ c ∈ Ioi (0 : ℝ),
        (fun y => c • lorentzPoint y) ⁻¹' Metric.ball (lorentzPoint (D.developingMap p₀)) δ := by
      ext y; simp [coneRegion, K]
    rw [this]
    exact isOpen_biUnion fun c _ =>
        Metric.isOpen_ball.preimage (continuous_lorentzPoint.const_smul c)
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2
  · obtain ⟨q, hq, rfl⟩ := hKV hy
    exact ⟨q, ⟨hq, hy⟩, rfl⟩

/-- An open set of points contains a point of a given set of full measure. -/
theorem exists_mem_isOpen_of_ae {O : Set UpperHalfSpace3} (hO : IsOpen O) (hne : O.Nonempty)
    {P : UpperHalfSpace3 → Prop} (hP : ∀ᵐ y ∂hyperbolicMeasure, P y) : ∃ y ∈ O, P y := by
  by_contra h
  push Not at h
  exact (hyperbolicMeasure_pos_of_isOpen hO hne).ne' (measure_mono_null h (ae_iff.1 hP))

/-- The count of a chain of forms is one number at the points in general position in a convex set
of forms that holds an open set of points and is missed by the boundary. -/
theorem coneChain_eq_of_isOffSpan (z : (Fin 4 → Fin 4 → ℝ) →₀ ℤ)
    (htrace : ∀ v ∈ z.support, ∀ i, 0 < formTrace (v i)) {B : Set (Fin 4 → ℝ)} (hB : Convex ℝ B)
    (hbd : ∀ w ∈ (tupleBoundary 3 z).support, ∀ c : Fin 3 → ℝ, (∀ k, 0 ≤ c k) →
      ∑ k, c k • w k ∉ B) {O : Set UpperHalfSpace3} (hO : IsOpen O) (hne : O.Nonempty)
    (hOB : ∀ y ∈ O, lorentzPoint y ∈ B) {x y : UpperHalfSpace3} (hxB : lorentzPoint x ∈ B)
    (hyB : lorentzPoint y ∈ B)
    (hx : ∀ v ∈ z.support, ∀ i : Fin 4, IsOffSpan (v ∘ i.succAbove) (lorentzPoint x))
    (hy : ∀ v ∈ z.support, ∀ i : Fin 4, IsOffSpan (v ∘ i.succAbove) (lorentzPoint y)) :
    coneChain (lorentzPoint x) z = coneChain (lorentzPoint y) z := by
  -- a point generic with respect to both
  have hmut : ∀ x : Fin 4 → ℝ, ∀ᵐ y ∂hyperbolicMeasure, ∀ v ∈ z.support, ∀ (i : Fin 4) (k : Fin 3),
      (Matrix.of (Fin.cons x (v ∘ i.succAbove) : Fin 4 → Fin 4 → ℝ)).det ≠ 0 →
      coneMinor (Fin.cons x (v ∘ i.succAbove)) (lorentzPoint y) k.succ ≠ 0 := fun x => by
    refine (ae_ball_iff z.support.countable_toSet).2 fun v _ => ae_all_iff.2 fun i =>
      ae_all_iff.2 fun k => ?_
    exact (ae_isOffSpan (Fin.cons x (v ∘ i.succAbove))).mono fun y hy h0 =>
      isOffFaces_of_isOffSpan hy h0 k.succ
  obtain ⟨r, hrO, hgr, hrx, hry⟩ := exists_mem_isOpen_of_ae hO hne
    (((ae_ball_iff z.support.countable_toSet).2 fun v _ => ae_isOffSpan v).and
      ((hmut (lorentzPoint x)).and (hmut (lorentzPoint y))))
  rw [coneChain_eq_of_convex z formTrace htrace hB hbd hxB (hOB r hrO) (lorentzPoint_mem _).1.2.2.2
      hx hgr hrx,
    coneChain_eq_of_convex z formTrace htrace hB hbd hyB (hOB r hrO) (lorentzPoint_mem _).1.2.2.2
      hy hgr hry]

/-- The forms of a translated simplex, scaled to trace one. -/
def translateForms {k : ℕ} (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin k → Fin 4 → ℝ) :
    Fin k → Fin 4 → ℝ :=
  fun l => normalizeForm (A *ᵥ w l)

/-- A finite family of straight simplices with sheets of the developing map containing their
lifts, whose translates are locally finite and whose translated faces, with their lifts, cancel. -/
structure StraightCover (D : HyperbolicDevelopingPair Γ) (ι : Type) [Fintype ι] where
  /-- The multiplicities. -/
  coeff : ι → ℤ
  /-- The forms of the vertices. -/
  vert : ι → Fin 4 → Fin 4 → ℝ
  /-- The sheets. -/
  sheet : ι → Set UpperHalfSpace3
  /-- The holonomy on forms. -/
  action : Γ →* Matrix (Fin 4) (Fin 4) ℝ
  action_spec : ∀ γ, ∃ g : SL(2, ℂ), D.holonomy γ = toIsometryEquiv g ∧ action γ = congrMatrix g
  isConeForm : ∀ s l, IsConeForm (vert s l)
  isOpen_sheet : ∀ s, IsOpen (sheet s)
  injOn_sheet : ∀ s, InjOn D.developingMap (sheet s)
  cone_subset : ∀ s, coneRegion (spanCone (vert s)) ⊆ D.developingMap '' sheet s
  finite_meet : ∀ s, ∀ K, IsCompact K → {γ : Γ | ∃ q ∈ sheet s,
    D.developingMap q ∈ coneRegion (spanCone (vert s)) ∧ γ • q ∈ K}.Finite
  cancel : ∀ Φ : (Fin 3 → Fin 4 → ℝ) × Set UpperHalfSpace3 → ℤ,
    {x : ι × Γ × Fin 4 | Φ (translateForms (action x.2.1) (vert x.1) ∘ x.2.2.succAbove,
      {p | x.2.1⁻¹ • p ∈ sheet x.1 ∧ D.developingMap p ∈
        coneRegion (spanCone (translateForms (action x.2.1) (vert x.1) ∘ x.2.2.succAbove))}) ≠
            0}.Finite →
    ∑ᶠ x : ι × Γ × Fin 4, coeff x.1 * (-1) ^ (x.2.2 : ℕ) *
      Φ (translateForms (action x.2.1) (vert x.1) ∘ x.2.2.succAbove,
        {p | x.2.1⁻¹ • p ∈ sheet x.1 ∧ D.developingMap p ∈
          coneRegion (spanCone (translateForms (action x.2.1) (vert x.1) ∘ x.2.2.succAbove))}) = 0

namespace StraightCover

variable {D : HyperbolicDevelopingPair Γ} {ι : Type} [Fintype ι] (S : StraightCover D ι)

/-- The forms of a translated simplex of the cover. -/
def forms (s : ι) (γ : Γ) : Fin 4 → Fin 4 → ℝ := translateForms (S.action γ) (S.vert s)

/-- A face of a translated simplex with its lift. -/
def slot (s : ι) (γ : Γ) (i : Fin 4) : (Fin 3 → Fin 4 → ℝ) × Set UpperHalfSpace3 :=
  (S.forms s γ ∘ i.succAbove, {p | γ⁻¹ • p ∈ S.sheet s ∧
    D.developingMap p ∈ coneRegion (spanCone (S.forms s γ ∘ i.succAbove))})

/-- The action turns forms of points as the holonomy does. -/
theorem lorentzPoint_holonomy (γ : Γ) (p : UpperHalfSpace3) :
    lorentzPoint (D.holonomy γ p) = S.action γ *ᵥ lorentzPoint p := by
  obtain ⟨g, hg, hA⟩ := S.action_spec γ
  rw [hg, hA]
  exact lorentzPoint_smul g p

/-- The action keeps the cone. -/
theorem isConeForm_action (γ : Γ) {x : Fin 4 → ℝ} (hx : IsConeForm x) :
    IsConeForm (S.action γ *ᵥ x) := by
  obtain ⟨g, -, hA⟩ := S.action_spec γ
  exact hA ▸ IsConeForm.congr hx g

/-- The translated forms are forms of the cone of trace one. -/
theorem isConeForm_forms (s : ι) (γ : Γ) (l : Fin 4) :
    IsConeForm (S.forms s γ l) ∧ formTrace (S.forms s γ l) = 1 :=
  IsConeForm.normalize (S.isConeForm_action γ (S.isConeForm s l))

/-- The developing map at a translated point, in forms. -/
theorem lorentzPoint_smul_point (γ : Γ) (p : UpperHalfSpace3) :
    lorentzPoint (D.developingMap p) =
      S.action γ *ᵥ lorentzPoint (D.developingMap (γ⁻¹ • p)) := by
  rw [← S.lorentzPoint_holonomy, ← D.map_smul, smul_inv_smul]

/-- The count of a translated simplex at a point. -/
theorem coneSign_forms (s : ι) (γ : Γ) (p : UpperHalfSpace3) :
    coneSign (S.forms s γ) (lorentzPoint (D.developingMap p)) =
      coneSign (S.vert s) (lorentzPoint (D.developingMap (γ⁻¹ • p))) := by
  obtain ⟨g, -, hA⟩ := S.action_spec γ
  have h := coneSign_smul (v := fun l => S.action γ *ᵥ S.vert s l)
    (c := fun l => (formTrace (S.action γ *ᵥ S.vert s l))⁻¹)
    (fun l => inv_pos.2 (S.isConeForm_action γ (S.isConeForm s l)).2.2.2) one_pos
    (lorentzPoint (D.developingMap p))
  rw [one_smul] at h
  refine h.trans ?_
  rw [S.lorentzPoint_smul_point γ, hA, coneSign_map (det_congrMatrix_pos g)]

/-- The closed cone of a translated simplex has lifts in the translated sheet. -/
theorem exists_lift {s : ι} {γ : Γ} {y : UpperHalfSpace3}
    (hy : lorentzPoint y ∈ spanCone (S.forms s γ)) :
    ∃ p, γ⁻¹ • p ∈ S.sheet s ∧ D.developingMap p = y := by
  obtain ⟨t, ht, hty⟩ := hy
  have hy' : (D.holonomy γ).symm y ∈ coneRegion (spanCone (S.vert s)) := by
    refine ⟨fun l => t l * (formTrace (S.action γ *ᵥ S.vert s l))⁻¹, fun l => mul_nonneg (ht l)
      (inv_nonneg.2 (S.isConeForm_action γ (S.isConeForm s l)).2.2.2.le), ?_⟩
    have hinj : Function.Injective (fun x : Fin 4 → ℝ => S.action γ *ᵥ x) := fun a b h => by
      have h' := congrArg (fun x => S.action γ⁻¹ *ᵥ x) h
      simpa [Matrix.mulVec_mulVec, ← map_mul] using h'
    refine hinj ?_
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [← S.lorentzPoint_holonomy, IsometryEquiv.apply_symm_apply, ← hty]
    exact Finset.sum_congr rfl fun l _ => by rw [forms, translateForms, normalizeForm, smul_smul]
  obtain ⟨q, hq, hqy⟩ := S.cone_subset s hy'
  exact ⟨γ • q, by rwa [inv_smul_smul], by rw [D.map_smul, hqy, IsometryEquiv.apply_symm_apply]⟩

open Classical in
/-- The count of a translated simplex at a point of the domain. -/
def term (s : ι) (γ : Γ) (p : UpperHalfSpace3) : ℤ :=
  if γ⁻¹ • p ∈ S.sheet s then coneSign (S.forms s γ) (lorentzPoint (D.developingMap p)) else 0

/-- The signed number of lifted simplices at a point. -/
def degree (p : UpperHalfSpace3) : ℤ := ∑ s, S.coeff s * ∑ᶠ γ : Γ, S.term s γ p

/-- Only finitely many translates count at a point. -/
theorem finite_support_term (s : ι) (p : UpperHalfSpace3) :
    {γ : Γ | S.term s γ p ≠ 0}.Finite := by
  refine (S.finite_meet s {p} isCompact_singleton).subset fun γ hγ => ?_
  obtain ⟨h1, h2⟩ : γ⁻¹ • p ∈ S.sheet s ∧
      coneSign (S.forms s γ) (lorentzPoint (D.developingMap p)) ≠ 0 := by
    simpa [term] using hγ
  rw [coneSign_forms] at h2
  exact ⟨γ⁻¹ • p, h1, mem_spanCone_of_coneSign h2, by simp⟩

/-- The points in general position for all translated simplices. -/
def IsGeneric (y : UpperHalfSpace3) : Prop :=
  ∀ s γ (i : Fin 4), IsOffSpan (S.forms s γ ∘ i.succAbove) (lorentzPoint y)

/-- Almost all points are generic. -/
theorem ae_isGeneric [Countable Γ] : ∀ᵐ y ∂hyperbolicMeasure, S.IsGeneric y :=
  ae_all_iff.2 fun s => ae_all_iff.2 fun γ => ae_isOffSpan (S.forms s γ)

/-- An open set of the domain contains a point developing into a given set of full measure. -/
theorem exists_mem_of_ae {U : Set UpperHalfSpace3} (hU : IsOpen U) (hne : U.Nonempty)
    {P : UpperHalfSpace3 → Prop} (hP : ∀ᵐ y ∂hyperbolicMeasure, P y) :
    ∃ p ∈ U, P (D.developingMap p) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hPp⟩ :=
    exists_mem_isOpen_of_ae (D.isLocalHomeomorph.isOpenMap U hU) (hne.image _) hP
  exact ⟨p, hp, hPp⟩

/-- Near any point the count is one number at the generic points. -/
theorem exists_nhds_degree_eq [Countable Γ] (p₀ : UpperHalfSpace3) :
    ∃ U, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, ∀ q ∈ U, S.IsGeneric (D.developingMap p) →
      S.IsGeneric (D.developingMap q) → S.degree p = S.degree q := by
  classical
  obtain ⟨U, hUo, hp₀, hUball, hUi, K, hKc, hKs, hKt, hUimg⟩ := exists_convexSheet D p₀ one_pos
  have hKU : coneRegion K ⊆ D.developingMap '' U := hUimg.ge
  have hUK : ∀ q ∈ U, D.developingMap q ∈ coneRegion K := fun q hq => hUimg.le ⟨q, hq, rfl⟩
  -- the translated simplices whose lifts meet `U`
  set R : Set (ι × Γ) := {x | ∃ q ∈ U, x.2⁻¹ • q ∈ S.sheet x.1 ∧
    D.developingMap q ∈ coneRegion (spanCone (S.forms x.1 x.2))} with hR
  have hRfin : R.Finite := by
    refine (Set.finite_univ.prod (Set.finite_iUnion fun s => S.finite_meet s _
      (isCompact_closedBall p₀ 1))).subset fun x ⟨q, hqU, hqs, hqc⟩ => ⟨mem_univ _, ?_⟩
    refine mem_iUnion.2 ⟨x.1, x.2⁻¹ • q, hqs, ?_, by
      simpa using Metric.ball_subset_closedBall (hUball hqU)⟩
    obtain ⟨t, ht, htq⟩ := hqc
    refine ⟨fun l => t l * (formTrace (S.action x.2 *ᵥ S.vert x.1 l))⁻¹, fun l => mul_nonneg (ht l)
      (inv_nonneg.2 (S.isConeForm_action x.2 (S.isConeForm x.1 l)).2.2.2.le), ?_⟩
    have h := congrArg (fun v => S.action x.2⁻¹ *ᵥ v) (htq.trans (S.lorentzPoint_smul_point x.2 q))
    simpa [Matrix.mulVec_mulVec, ← map_mul, Matrix.mulVec_sum, Matrix.mulVec_smul, forms,
      translateForms, normalizeForm, smul_smul] using h
  have agree : ∀ x ∈ R, ∀ p, x.2⁻¹ • p ∈ S.sheet x.1 →
      D.developingMap p ∈ coneRegion (spanCone (S.forms x.1 x.2) ∩ K) → p ∈ U := by
    rintro x ⟨q, hqU, hqs, hqc⟩ p hp hpc
    obtain ⟨hc1, hc2⟩ := spanCone_convex_smul (S.forms x.1 x.2)
    have hsheet : InjOn D.developingMap ((fun p => x.2⁻¹ • p) ⁻¹' S.sheet x.1) := fun a ha b hb h =>
      MulAction.injective x.2⁻¹ (S.injOn_sheet x.1 ha hb (by rw [D.map_smul, D.map_smul, h]))
    exact mem_of_isPreconnected_sheets D.isLocalHomeomorph
      ((S.isOpen_sheet x.1).preimage (continuous_const_smul _)) hUo hsheet hUi
      (isPreconnected_coneRegion (hc1.inter hKc) fun y hy c hc =>
          ⟨hc2 y hy.1 c hc, hKs y hy.2 c hc⟩)
      (fun y hy => S.exists_lift hy.1) (fun y hy => hKU hy.2) hqs hqU ⟨hqc, hUK q hqU⟩ hp hpc
  have agree' : ∀ x ∈ R, ∀ p ∈ U, D.developingMap p ∈ coneRegion (spanCone (S.forms x.1 x.2)) →
      x.2⁻¹ • p ∈ S.sheet x.1 := by
    intro x hx p hp hpc
    obtain ⟨p', hp', he'⟩ := S.exists_lift (s := x.1) (γ := x.2) hpc
    have := agree x hx p' hp' ⟨he' ▸ hpc, he' ▸ hUK p hp⟩
    rwa [← hUi this hp he']
  set z : (Fin 4 → Fin 4 → ℝ) →₀ ℤ :=
    ∑ x ∈ hRfin.toFinset, S.coeff x.1 • Finsupp.single (S.forms x.1 x.2) 1 with hz
  have hzsupp : ∀ v ∈ z.support, ∃ s γ, S.forms s γ = v := fun v hv => by
    obtain ⟨x, -, hv⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hv)
    exact ⟨x.1, x.2, (Finset.mem_singleton.1 (Finsupp.support_single_subset
      (Finsupp.support_smul hv))).symm⟩
  have heval : ∀ p ∈ U, S.degree p = coneChain (lorentzPoint (D.developingMap p)) z := by
    intro p hp
    have hsum : coneChain (lorentzPoint (D.developingMap p)) z = ∑ x ∈ hRfin.toFinset,
        S.coeff x.1 * S.term x.1 x.2 p := by
      rw [hz, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_zsmul, coneChain, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
      congr 1
      rw [term]
      split_ifs with h
      · rfl
      by_contra hne
      exact h (agree' x (hRfin.mem_toFinset.1 hx) p hp (mem_spanCone_of_coneSign hne))
    rw [hsum, degree]
    simp only [mul_finsum' _ _ (S.finite_support_term _ p)]
    have hsub : ∀ s, (fun γ => S.coeff s * S.term s γ p).support ⊆
        ↑(hRfin.toFinset.filter (fun x => x.1 = s) |>.image Prod.snd) := fun s γ hγ => by
      have h : γ⁻¹ • p ∈ S.sheet s ∧
          coneSign (S.forms s γ) (lorentzPoint (D.developingMap p)) ≠ 0 := by
        simpa [term] using right_ne_zero_of_mul hγ
      simp only [Finset.coe_image, Finset.coe_filter, mem_image, mem_ofPred_eq]
      exact ⟨(s, γ), ⟨hRfin.mem_toFinset.2 ⟨p, hp, h.1, mem_spanCone_of_coneSign h.2⟩, rfl⟩, rfl⟩
    rw [Finset.sum_congr rfl fun s _ => finsum_eq_finsetSum_of_support_subset _ (hsub s),
      ← Finset.sum_fiberwise hRfin.toFinset Prod.fst]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_image fun a ha b hb h => Prod.ext ((Finset.mem_filter.1 ha).2.trans
      (Finset.mem_filter.1 hb).2.symm) h]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have hbd : ∀ w ∈ (tupleBoundary 3 z).support, ∀ c : Fin 3 → ℝ, (∀ k, 0 ≤ c k) →
      ∑ k, c k • w k ∉ K := by
    intro w hw c hc hwK
    let Φ : (Fin 3 → Fin 4 → ℝ) × Set UpperHalfSpace3 → ℤ :=
      fun x => if x.1 = w ∧ (x.2 ∩ U).Nonempty then 1 else 0
    have hsub : ∀ x : ι × Γ × Fin 4, Φ (S.slot x.1 x.2.1 x.2.2) ≠ 0 → (x.1, x.2.1) ∈ R := by
      intro x hx
      obtain ⟨-, q, ⟨hqs, hqc⟩, hqU⟩ := (ite_ne_right_iff.1 hx).1
      obtain ⟨t, ht, htq⟩ := hqc
      refine ⟨q, hqU, hqs, Fin.insertNth x.2.2 0 t, fun l => ?_, ?_⟩
      · rcases Fin.eq_self_or_eq_succAbove x.2.2 l with rfl | ⟨m, rfl⟩ <;> simp [ht]
      · rw [Fin.sum_univ_succAbove _ x.2.2]
        simpa using htq
    have hfin : {x : ι × Γ × Fin 4 | Φ (S.slot x.1 x.2.1 x.2.2) ≠ 0}.Finite :=
      ((hRfin.prod (Set.finite_univ : (univ : Set (Fin 4)).Finite)).image
        fun x => (x.1.1, x.1.2, x.2)).subset fun x hx =>
          ⟨((x.1, x.2.1), x.2.2), ⟨hsub x hx, mem_univ _⟩, rfl⟩
    have h0 : ∑ᶠ x : ι × Γ × Fin 4,
        S.coeff x.1 * (-1) ^ (x.2.2 : ℕ) * Φ (S.slot x.1 x.2.1 x.2.2) = 0 := S.cancel Φ hfin
    let emb : (ι × Γ) × Fin 4 ↪ ι × Γ × Fin 4 := (Equiv.prodAssoc _ _ _).toEmbedding
    rw [finsum_eq_finsetSum_of_support_subset _
      (s := (hRfin.toFinset ×ˢ Finset.univ).map emb) (fun x hx => by
        refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨((x.1, x.2.1), x.2.2), ?_, rfl⟩)
        simpa using hsub x (right_ne_zero_of_mul hx))] at h0
    refine Finsupp.mem_support_iff.1 hw ?_
    rw [hz, map_sum, Finsupp.finsetSum_apply]
    refine Eq.trans ?_ h0
    rw [Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [map_zsmul, tupleBoundary, Finsupp.linearCombination_single, one_smul,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.smul_sum,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = S.coeff x.1 * (-1) ^ (i : ℕ) * Φ (S.slot x.1 x.2 i)
    rw [mul_assoc]
    congr 2
    by_cases hτ : S.forms x.1 x.2 ∘ i.succAbove = w
    · rw [if_pos hτ, eq_comm]
      refine if_pos ⟨hτ, ?_⟩
      obtain ⟨a, ha, hy⟩ := exists_point_of_timelike (hKt hwK)
      set y := IdealTetrahedron.formPoint (coordForm (∑ k, c k • w k))
      have hyw : lorentzPoint y ∈ spanCone (S.forms x.1 x.2 ∘ i.succAbove) := by
        rw [hy, hτ]
        exact (spanCone_convex_smul w).2 _ ⟨c, hc, rfl⟩ a ha
      have hys : lorentzPoint y ∈ spanCone (S.forms x.1 x.2) := by
        obtain ⟨t, ht, htq⟩ := hyw
        refine ⟨Fin.insertNth i 0 t, fun l => ?_, ?_⟩
        · rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩ <;> simp [ht]
        · rw [Fin.sum_univ_succAbove _ i]
          simpa using htq
      have hyK : lorentzPoint y ∈ K := by
        rw [hy]
        exact hKs _ hwK a ha
      obtain ⟨p, hp, hpy⟩ := S.exists_lift hys
      exact ⟨p, ⟨hp, show lorentzPoint _ ∈ _ from hpy.symm ▸ hyw⟩,
        agree x (hRfin.mem_toFinset.1 hx) p hp ⟨hpy.symm ▸ hys, hpy.symm ▸ hyK⟩⟩
    · rw [if_neg hτ, eq_comm]
      exact if_neg fun h => hτ h.1
  refine ⟨U, hUo, hp₀, ?_⟩
  intro p hp q hq hgp hgq
  have htrace : ∀ v ∈ z.support, ∀ i, 0 < formTrace (v i) := fun v hv i => by
    obtain ⟨s, γ, rfl⟩ := hzsupp v hv
    rw [(S.isConeForm_forms s γ i).2]
    exact one_pos
  have hoff : ∀ y, S.IsGeneric y → ∀ v ∈ z.support, ∀ i : Fin 4,
      IsOffSpan (v ∘ i.succAbove) (lorentzPoint y) := fun y hy v hv i => by
    obtain ⟨s, γ, rfl⟩ := hzsupp v hv
    exact hy s γ i
  rw [heval p hp, heval q hq]
  exact coneChain_eq_of_isOffSpan z htrace hKc hbd (D.isLocalHomeomorph.isOpenMap U hUo)
    ⟨_, p, hp, rfl⟩ (fun y hy => hUimg.le hy) (hUK p hp) (hUK q hq) (hoff _ hgp) (hoff _ hgq)

/-- The count is one number at all points developing to generic points. -/
theorem exists_degree_eq [Countable Γ] :
    ∃ k : ℤ, ∀ p, S.IsGeneric (D.developingMap p) → S.degree p = k := by
  choose U hUo hU hUeq using S.exists_nhds_degree_eq
  choose q hqU hq using fun x => exists_mem_of_ae (D := D) (hUo x) ⟨x, hU x⟩ S.ae_isGeneric
  have hloc : IsLocallyConstant fun x => S.degree (q x) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨U x, hUo x, hU x, fun y hy => ?_⟩
    obtain ⟨r, ⟨hrx, hry⟩, hr⟩ := exists_mem_of_ae (D := D) ((hUo x).inter (hUo y))
      ⟨y, hy, hU y⟩ S.ae_isGeneric
    exact (hUeq y _ (hqU y) _ hry (hq y) hr).trans (hUeq x _ hrx _ (hqU x) hr (hq x))
  exact ⟨S.degree (q default), fun p hp =>
    (hUeq p p (hU p) _ (hqU p) hp (hq p)).trans (hloc.apply_eq_of_preconnectedSpace p default)⟩

/-- The set where a simplex of the cover is counted, in its sheet. -/
def lift (s : ι) : Set UpperHalfSpace3 :=
  S.sheet s ∩ D.developingMap ⁻¹' {y | coneSign (S.vert s) (lorentzPoint y) ≠ 0}

/-- The set where a simplex is counted is measurable. -/
theorem measurableSet_counted (w : Fin 4 → Fin 4 → ℝ) :
    MeasurableSet {y : UpperHalfSpace3 | coneSign w (lorentzPoint y) ≠ 0} := by
  have h := ((measurable_coneSign w) (measurableSet_singleton (0 : ℝ))).compl
  convert h using 1
  ext y
  simp

/-- The lifts are measurable. -/
theorem measurableSet_lift (s : ι) : MeasurableSet (S.lift s) :=
  (S.isOpen_sheet s).measurableSet.inter
    ((measurableSet_counted _).preimage D.isLocalHomeomorph.continuous.measurable)

/-- The integral of the count of a translated lift over a set of representatives. -/
theorem tsum_lintegral_fiberCount_lift [Countable Γ] {A : Set UpperHalfSpace3}
    (hA : MeasurableSet A) (hA' : ∀ p, ∃! γ : Γ, γ • p ∈ A) (s : ι) :
    ∑' γ : Γ, ∫⁻ y, fiberCount D.developingMap (A ∩ (fun p => γ⁻¹ • p) ⁻¹' S.lift s) y
      ∂hyperbolicMeasure = hyperbolicMeasure {y | coneSign (S.vert s) (lorentzPoint y) ≠ 0} := by
  have hm : ∀ γ : Γ, MeasurableSet ((fun p => γ • p) ⁻¹' A ∩ S.lift s) := fun γ =>
    (hA.preimage (measurable_const_smul γ)).inter (S.measurableSet_lift s)
  have hmove : ∀ γ : Γ, ∀ y,
      fiberCount D.developingMap (A ∩ (fun p => γ⁻¹ • p) ⁻¹' S.lift s) y =
        fiberCount D.developingMap ((fun p => γ • p) ⁻¹' A ∩ S.lift s)
          ((D.holonomy γ).symm y) := by
    intro γ y
    simp only [fiberCount, ← ENNReal.tsum_set_one]
    refine (Equiv.tsum_eq (Equiv.subtypeEquiv (MulAction.toPerm γ⁻¹) fun x => ?_)
      fun _ => (1 : ℝ≥0∞))
    simp only [MulAction.toPerm_apply, mem_inter_iff, mem_preimage, mem_singleton_iff,
      smul_inv_smul]
    refine and_congr Iff.rfl ?_
    rw [IsometryEquiv.eq_symm_apply, ← D.map_smul, smul_inv_smul]
  have hsplit : ∀ y, fiberCount D.developingMap (S.lift s) y =
      ∑' γ : Γ, fiberCount D.developingMap ((fun p => γ • p) ⁻¹' A ∩ S.lift s) y := fun y =>
    fiberCount_eq_tsum (B := fun γ : Γ => (fun p => γ • p) ⁻¹' A ∩ S.lift s)
      (fun x => ⟨fun hx => (hA' x).exists.elim fun γ hγ => ⟨γ, hγ, hx⟩, fun ⟨_, hx⟩ => hx.2⟩)
      (fun x j k hj hk => (hA' x).unique hj.1 hk.1) y
  have hcount : fiberCount D.developingMap (S.lift s) =
      {y | coneSign (S.vert s) (lorentzPoint y) ≠ 0}.indicator 1 := by
    funext y
    by_cases hy : coneSign (S.vert s) (lorentzPoint y) ≠ 0
    · obtain ⟨q, hq, rfl⟩ := S.cone_subset s (mem_spanCone_of_coneSign hy)
      rw [indicator_of_mem (show D.developingMap q ∈
        {y | coneSign (S.vert s) (lorentzPoint y) ≠ 0} from hy), fiberCount,
        show S.lift s ∩ D.developingMap ⁻¹' {D.developingMap q} = {q} from ?_]
      · simp
      · exact Subset.antisymm (fun x hx => S.injOn_sheet s hx.1.1 hq hx.2)
          (singleton_subset_iff.2 ⟨⟨hq, hy⟩, rfl⟩)
    · rw [indicator_of_notMem (show y ∉ {y | coneSign (S.vert s) (lorentzPoint y) ≠ 0} from hy)]
      by_contra h
      obtain ⟨x, hx, rfl⟩ := fiberCount_ne_zero_iff.1 h
      exact hy hx.2
  calc _ = ∑' γ : Γ, ∫⁻ y, fiberCount D.developingMap ((fun p => γ • p) ⁻¹' A ∩ S.lift s) y
        ∂hyperbolicMeasure := tsum_congr fun γ => by
        simp only [hmove γ]
        exact (measurePreserving_isometryEquiv (D.holonomy γ).symm).lintegral_comp
          (measurable_fiberCount D.isLocalHomeomorph (hm γ))
    _ = ∫⁻ y, fiberCount D.developingMap (S.lift s) y ∂hyperbolicMeasure := by
        simp only [hsplit]
        exact (lintegral_tsum fun γ =>
          (measurable_fiberCount D.isLocalHomeomorph (hm γ)).aemeasurable).symm
    _ = _ := by rw [hcount, lintegral_indicator_one (measurableSet_counted _)]

/-- The signed multiplicity of a simplex. -/
def signedCoeff (s : ι) : ℤ := S.coeff s * SignType.sign (Matrix.of (S.vert s)).det

open Classical in
/-- The count of a translated simplex is its sign on its translated lift. -/
theorem coeff_mul_term (s : ι) (γ : Γ) (p : UpperHalfSpace3) :
    S.coeff s * S.term s γ p = if γ⁻¹ • p ∈ S.lift s then S.signedCoeff s else 0 := by
  rw [term, coneSign_forms, signedCoeff]
  by_cases h : γ⁻¹ • p ∈ S.sheet s
  · rw [if_pos h]
    by_cases hc : coneSign (S.vert s) (lorentzPoint (D.developingMap (γ⁻¹ • p))) = 0
    · rw [if_neg fun hl => hl.2 hc, hc, mul_zero]
    · rw [if_pos (show γ⁻¹ • p ∈ S.lift s from ⟨h, hc⟩)]
      congr 1
      unfold coneSign at hc ⊢
      rw [if_pos (ite_ne_right_iff.1 hc).1]
  · rw [if_neg h, if_neg fun hl => h hl.1, mul_zero]

/-- If the count is one, the developed volume is the sum of the signed volumes. -/
theorem lintegral_fiberCount [Countable Γ]
    (hk : ∀ p, S.IsGeneric (D.developingMap p) → S.degree p = 1) {A : Set UpperHalfSpace3}
    (hA : MeasurableSet A) (hA' : ∀ p, ∃! γ : Γ, γ • p ∈ A) :
    0 ≤ ∑ s, (S.coeff s : ℝ) * straightVolume (S.vert s) ∧
      ∫⁻ y, fiberCount D.developingMap A y ∂hyperbolicMeasure =
        ENNReal.ofReal (∑ s, (S.coeff s : ℝ) * straightVolume (S.vert s)) := by
  classical
  set n := S.signedCoeff
  set μ : ι → ℝ≥0∞ := fun s => hyperbolicMeasure {y | coneSign (S.vert s) (lorentzPoint y) ≠ 0}
  set B : ι → Γ → Set UpperHalfSpace3 := fun s γ => A ∩ (fun p => γ⁻¹ • p) ⁻¹' S.lift s with hB
  set count : ι → UpperHalfSpace3 → ℝ≥0∞ := fun s y =>
    ∑' γ : Γ, fiberCount D.developingMap (B s γ) y
  have hBm : ∀ s γ, MeasurableSet (B s γ) := fun s γ =>
    hA.inter ((S.measurableSet_lift s).preimage (measurable_const_smul _))
  have hcm : ∀ s, Measurable (count s) := fun s =>
    Measurable.tsum fun γ => measurable_fiberCount D.isLocalHomeomorph (hBm s γ)
  have hfA := measurable_fiberCount D.isLocalHomeomorph hA
  -- pointwise
  have hpt : ∀ y, S.IsGeneric y → ∑ s, ((n s).toNat : ℝ≥0∞) * count s y =
      fiberCount D.developingMap A y + ∑ s, ((-n s).toNat : ℝ≥0∞) * count s y := by
    intro y hy
    let m : ι → UpperHalfSpace3 → ℝ≥0∞ := fun s p =>
      ∑' γ : Γ, if γ⁻¹ • p ∈ S.lift s then 1 else 0
    have hcount : ∀ s, count s y =
        ∑' p : (A ∩ D.developingMap ⁻¹' {y} : Set UpperHalfSpace3), m s p.1 := by
      intro s
      simp only [count, m]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun γ => ?_
      rw [fiberCount, ← ENNReal.tsum_set_one,
        tsum_subtype (B s γ ∩ D.developingMap ⁻¹' {y}) (fun _ => (1 : ℝ≥0∞)),
        tsum_subtype (A ∩ D.developingMap ⁻¹' {y})
          (fun p => if γ⁻¹ • p ∈ S.lift s then (1 : ℝ≥0∞) else 0)]
      refine tsum_congr fun p => ?_
      by_cases h1 : p ∈ A <;> by_cases h2 : D.developingMap p = y <;>
        by_cases h3 : γ⁻¹ • p ∈ S.lift s <;> simp [hB, h1, h2, h3]
    have hp : ∀ p : (A ∩ D.developingMap ⁻¹' {y} : Set UpperHalfSpace3),
        ∑ s, ((n s).toNat : ℝ≥0∞) * m s p.1 = 1 + ∑ s, ((-n s).toNat : ℝ≥0∞) * m s p.1 := by
      rintro ⟨p, -, hpy⟩
      have hfin : ∀ s, {γ : Γ | γ⁻¹ • p ∈ S.lift s}.Finite := fun s => by
        refine (S.finite_support_term s p).subset fun γ hγ => ?_
        have hc : coneSign (S.forms s γ) (lorentzPoint (D.developingMap p)) ≠ 0 := by
          rw [coneSign_forms]; exact hγ.2
        simp [term, hγ.1, hc]
      set c : ι → ℕ := fun s => (hfin s).toFinset.card
      have hm : ∀ s, m s p = (c s : ℝ≥0∞) := fun s => by
        simp only [m]
        rw [tsum_eq_sum (s := (hfin s).toFinset) fun γ hγ => if_neg (by simpa using hγ)]
        rw [Finset.sum_congr rfl fun γ hγ => if_pos (by simpa using hγ)]
        simp [c]
      have hdeg : S.degree p = ∑ s, n s * (c s : ℤ) := by
        rw [degree]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_finsum' _ _ (S.finite_support_term s p),
          finsum_congr fun γ => S.coeff_mul_term s γ p,
          finsum_eq_finsetSum_of_support_subset _ (s := (hfin s).toFinset)
            (fun γ hγ => by simpa using (ite_ne_right_iff.1 hγ).1),
          Finset.sum_congr rfl fun γ hγ => if_pos (by simpa using hγ)]
        simp [c, n, mul_comm]
      have h1 := hk p ((show D.developingMap p = y from hpy).symm ▸ hy)
      simp only [hm]
      norm_cast
      have key : ((∑ s, (n s).toNat * c s : ℕ) : ℤ) =
          ((1 + ∑ s, (-n s).toNat * c s : ℕ) : ℤ) := by
        push_cast
        rw [← h1, hdeg, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [← add_mul]; congr 1; omega
      exact_mod_cast key
    simp only [hcount]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun s _ => ENNReal.summable,
      ← Summable.tsum_finsetSum fun s _ => ENNReal.summable, fiberCount, ← ENNReal.tsum_set_one,
      ← ENNReal.tsum_add]
    exact tsum_congr hp
  -- integrals
  have hint : ∀ s, ∫⁻ y, count s y ∂hyperbolicMeasure = μ s := fun s => by
    simp only [count]
    rw [lintegral_tsum fun γ => (measurable_fiberCount D.isLocalHomeomorph (hBm s γ)).aemeasurable]
    exact S.tsum_lintegral_fiberCount_lift hA hA' s
  have hμ : ∀ s, μ s ≠ ⊤ := fun s => measure_coneSign_ne_zero (S.isConeForm s)
  have hvol : ∀ s, (S.coeff s : ℝ) * straightVolume (S.vert s) =
      ((n s).toNat : ℝ) * (μ s).toReal - ((-n s).toNat : ℝ) * (μ s).toReal := by
    intro s
    have h : straightVolume (S.vert s) =
        ((SignType.sign (Matrix.of (S.vert s)).det : ℤ) : ℝ) * (μ s).toReal := by
      rw [straightVolume, mul_comm, ← smul_eq_mul, ← measureReal_def,
        ← integral_indicator_const _ (measurableSet_counted (S.vert s))]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hc : coneSign (S.vert s) (lorentzPoint y) = 0
      · simp [indicator, hc]
      · simp only [indicator, mem_ofPred_eq, if_pos hc]
        unfold coneSign at hc ⊢
        rw [if_pos (ite_ne_right_iff.1 hc).1]
    rw [h, ← mul_assoc, ← sub_mul]
    congr 1
    have : (n s : ℤ) = ((n s).toNat : ℤ) - ((-n s).toNat : ℤ) := by omega
    rw [← Int.cast_mul, show S.coeff s * (SignType.sign (Matrix.of (S.vert s)).det : ℤ) = n s
      from rfl]
    conv_lhs => rw [this]
    push_cast
    ring
  set P := ∑ s, ((n s).toNat : ℝ≥0∞) * μ s with hP
  set M := ∑ s, ((-n s).toNat : ℝ≥0∞) * μ s with hM
  have hlin : ∀ c : ι → ℝ≥0∞, ∫⁻ y, ∑ s, c s * count s y ∂hyperbolicMeasure =
      ∑ s, c s * μ s := fun c => by
    rw [lintegral_finsetSum _ fun s _ => (hcm s).const_mul _]
    exact Finset.sum_congr rfl fun s _ => by rw [lintegral_const_mul _ (hcm s), hint]
  have heq : P = ∫⁻ y, fiberCount D.developingMap A y ∂hyperbolicMeasure + M := by
    rw [hP, ← hlin, lintegral_congr_ae (S.ae_isGeneric.mono hpt), lintegral_add_left hfA, hlin]
  have hPt : P ≠ ⊤ := ENNReal.sum_ne_top.2 fun s _ => ENNReal.mul_ne_top (by simp) (hμ s)
  have hMt : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun s _ => ENNReal.mul_ne_top (by simp) (hμ s)
  have hFt : ∫⁻ y, fiberCount D.developingMap A y ∂hyperbolicMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top hPt (heq ▸ self_le_add_right _ _)
  have htotal : ∑ s, (S.coeff s : ℝ) * straightVolume (S.vert s) =
      (∫⁻ y, fiberCount D.developingMap A y ∂hyperbolicMeasure).toReal := by
    have h := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add hFt hMt, hP, hM,
      ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (by simp) (hμ s),
      ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (by simp) (hμ s)] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    simp only [hvol, Finset.sum_sub_distrib]
    linarith
  rw [htotal]
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hFt).symm⟩

end StraightCover

end Canon.UpperHalfSpace3

end
