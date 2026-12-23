/-
Loops of frames that differ by positive scalings and a shear of their first two vectors.
-/
import Canon.Lemmas.Manifold.FrameVectorHomotopy

/-!
# Rescaled and sheared frames

Let `A` be a positively oriented frame of a three-dimensional space, with vectors `e₀`, `e₁`,
`e₂`.  A second positively oriented frame whose first vector is `α e₀` with `α > 0` and whose
second vector is `γ e₁ + δ e₀` with `γ > 0` is joined to `A` by the segment of frames
`(1 - t) A + t B`: all the frames of the segment are positively oriented.  So two continuous
families of frames that are related in this way at every point are homotopic.  The oriented
orthonormal frame obtained from a frame by the Gram–Schmidt process is of this kind.

## Main results

* `AlternatingMap.map_scaled_sheared`: the value of an alternating map on such a family.
* `Module.Basis.det_segment_pos`: the determinant of the frames of the segment is positive.
* `Manifold.OrientedFrameBundle.homotopic_of_scaled_sheared`: the two families are homotopic.
-/

open scoped Manifold
open Module

noncomputable section

/-- Let `ι` have the three elements `i₀`, `i₁`, `i₂`, and let `u` be a family of vectors with
`u i₀ = c₀ • e i₀` and `u i₁ = c₁ • e i₁ + d • e i₀`.  An alternating map `D` takes on `u` the
value `c₀ c₁` times its value on the family `e` with `e i₂` replaced by `u i₂`. -/
theorem AlternatingMap.map_scaled_sheared {V N ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N] [DecidableEq ι] (D : V [⋀^ι]→ₗ[ℝ] N) (e u : ι → V)
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hι : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂) {c₀ c₁ d : ℝ} (h0 : u i₀ = c₀ • e i₀)
    (h1 : u i₁ = c₁ • e i₁ + d • e i₀) :
    D u = (c₀ * c₁) • D (Function.update e i₂ (u i₂)) := by
  set g := Function.update e i₂ (u i₂) with hg
  have hu : u = Function.update (Function.update g i₁ (c₁ • e i₁ + d • e i₀)) i₀
      (c₀ • e i₀) := by
    funext i
    rcases hι i with rfl | rfl | rfl
    · rw [Function.update_self, h0]
    · rw [Function.update_of_ne h01.symm, Function.update_self, h1]
    · rw [Function.update_of_ne h02.symm, Function.update_of_ne h12.symm, hg,
        Function.update_self]
  have e1 : Function.update (Function.update g i₁ (c₁ • e i₁ + d • e i₀)) i₀ (e i₀) =
      Function.update g i₁ (c₁ • e i₁ + d • e i₀) := by
    refine Function.update_eq_self_iff.2 ?_
    rw [Function.update_of_ne h01, hg, Function.update_of_ne h02]
  have e2 : Function.update g i₁ (e i₁) = g := by
    refine Function.update_eq_self_iff.2 ?_
    rw [hg, Function.update_of_ne h12]
  have e3 : D (Function.update g i₁ (e i₀)) = 0 := by
    refine D.map_eq_zero_of_eq _ (i := i₀) (j := i₁) ?_ h01
    rw [Function.update_of_ne h01, Function.update_self, hg, Function.update_of_ne h02]
  rw [hu, AlternatingMap.map_update_smul, e1, AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, AlternatingMap.map_update_smul, e2, e3, smul_zero, add_zero,
    smul_smul]

/-- A family of vectors with positive determinant in a basis `e` is a basis with the orientation
of `e`. -/
theorem Module.Basis.exists_basis_of_det_pos {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ V) {v : ι → V} (hv : 0 < e.det v) :
    ∃ c : Basis ι ℝ V, c.orientation = e.orientation ∧ ⇑c = v := by
  obtain ⟨hli, hsp⟩ := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hv.ne')
  refine ⟨Basis.mk hli hsp.ge, ?_, Basis.coe_mk hli _⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
  exact hv

/-- Let `e` and `f` be bases with the same orientation of a three-dimensional real vector space,
with `f i₀ = α • e i₀` and `f i₁ = γ • e i₁ + δ • e i₀` for positive `α` and `γ`.  For `t`
between `0` and `1` the family `(1 - t) • e + t • f` has positive determinant in the basis
`e`. -/
theorem Module.Basis.det_segment_pos {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] (e f : Basis ι ℝ V) (hef : e.orientation = f.orientation) {i₀ i₁ i₂ : ι}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hι : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂)
    {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (h0 : f i₀ = α • e i₀)
    (h1 : f i₁ = γ • e i₁ + δ • e i₀) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < e.det (fun i => (1 - t) • e i + t • f i) := by
  have hf : e.det f = α * γ * e.det (Function.update e i₂ (f i₂)) := by
    have h := AlternatingMap.map_scaled_sheared e.det (⇑e) (⇑f) h01 h02 h12 hι h0 h1
    rwa [smul_eq_mul] at h
  have hpos : 0 < e.det f := (Basis.orientation_eq_iff_det_pos e f).1 hef
  have hd : 0 < e.det (Function.update e i₂ (f i₂)) := by
    rw [hf] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).1 (mul_pos hα hγ)
  have hu0 : (1 - t) • e i₀ + t • f i₀ = ((1 - t) + t * α) • e i₀ := by
    rw [h0, smul_smul, add_smul]
  have hu1 : (1 - t) • e i₁ + t • f i₁ = ((1 - t) + t * γ) • e i₁ + (t * δ) • e i₀ := by
    rw [h1, smul_add, smul_smul, smul_smul, add_smul, add_assoc]
  have hu := AlternatingMap.map_scaled_sheared e.det (⇑e) (fun i => (1 - t) • e i + t • f i)
    h01 h02 h12 hι hu0 hu1
  have hu2 : e.det (Function.update e i₂ ((1 - t) • e i₂ + t • f i₂)) =
      (1 - t) + t * e.det (Function.update e i₂ (f i₂)) := by
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_smul, Function.update_eq_self, Basis.det_self, smul_eq_mul,
      smul_eq_mul, mul_one]
  rw [hu, hu2, smul_eq_mul]
  have key : ∀ {x : ℝ}, 0 < x → 0 < (1 - t) + t * x := fun {x} hx => by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hx
      linarith
  exact mul_pos (mul_pos (key hα) (key hγ)) (key hd)

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- Let `A` and `B` be positively oriented frames of a three-dimensional manifold such that the
vector `i₀` of `B` is `α` times that of `A` and the vector `i₁` of `B` is `γ` times that of `A`
plus `δ` times the vector `i₀` of `A`, with `α` and `γ` positive.  For `t` between `0` and `1`
the combination `(1 - t) A + t B` of the two frames is a positively oriented frame. -/
theorem isOrientedFrame_segment (A B : OrientedFrameBundle o) {i₀ i₁ i₂ : Fin (finrank ℝ E)}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hι : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂)
    {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (h0 : B.1.2 i₀ = ⟨A.1.1, α • vec A i₀⟩)
    (h1 : B.1.2 i₁ = ⟨A.1.1, γ • vec A i₁ + δ • vec A i₀⟩) {w : ∀ _ : Fin (finrank ℝ E),
      TangentSpace I A.1.1} (hw : ∀ i, (⟨A.1.1, w i⟩ : TangentBundle I M) = B.1.2 i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOrientedFrame o (A.1.1, fun i => ⟨A.1.1, (1 - t) • vec A i + t • w i⟩) := by
  obtain ⟨⟨x, FA⟩, hA⟩ := A
  obtain ⟨⟨x', FB⟩, hB⟩ := B
  change ∀ _ : Fin (finrank ℝ E), TangentSpace I x at w
  change ∀ i, (⟨x, w i⟩ : TangentBundle I M) = FB i at hw
  obtain ⟨bB, hbB, hFB⟩ := hB
  change ∀ i, FB i = ⟨x', bB i⟩ at hFB
  change bB.orientation = o.toFun x' at hbB
  obtain rfl : x = x' := by
    have h := congrArg Bundle.TotalSpace.proj (hw i₀)
    rw [hFB i₀] at h
    exact h
  obtain ⟨bA, hbA, hFA⟩ := hA
  change ∀ i, FA i = ⟨x, bA i⟩ at hFA
  change bA.orientation = o.toFun x at hbA
  have hwB : ∀ i, w i = bB i := fun i => Bundle.TotalSpace.mk_inj.1 ((hw i).trans (hFB i))
  have hvA : ∀ i, vec (⟨(x, FA), ⟨bA, hbA, hFA⟩⟩ : OrientedFrameBundle o) i = bA i := fun i => by
    change (FA i).2 = bA i
    rw [hFA i]
  have hB0 : bB i₀ = α • bA i₀ := by
    rw [← hvA]
    exact Bundle.TotalSpace.mk_inj.1 ((hFB i₀).symm.trans h0)
  have hB1 : bB i₁ = γ • bA i₁ + δ • bA i₀ := by
    rw [← hvA, ← hvA]
    exact Bundle.TotalSpace.mk_inj.1 ((hFB i₁).symm.trans h1)
  have hpos := bA.det_segment_pos bB (hbA.trans hbB.symm) h01 h02 h12 hι hα hγ hB0 hB1 ht0 ht1
  obtain ⟨c, hc, hcv⟩ := bA.exists_basis_of_det_pos hpos
  refine ⟨c, hc.trans hbA, fun i => ?_⟩
  change (⟨x, (1 - t) • vec (⟨(x, FA), _⟩ : OrientedFrameBundle o) i + t • w i⟩ :
    TangentBundle I M) = ⟨x, c i⟩
  rw [hcv, hvA, hwB]

/-- Let `a` and `b` be continuous maps from a space `P` to the oriented frame bundle of a
three-dimensional manifold such that, for every `p`, the vector `i₀` of the frame `b p` is a
positive multiple of that of `a p`, and the vector `i₁` of `b p` is a positive multiple of that
of `a p` plus a multiple of the vector `i₀` of `a p`.  Then `a` and `b` are homotopic, through
the frames `(1 - t) a p + t b p`.  The third vectors are arbitrary. -/
theorem homotopic_of_scaled_sheared {P : Type*} [TopologicalSpace P]
    (a b : C(P, OrientedFrameBundle o)) {i₀ i₁ i₂ : Fin (finrank ℝ E)} (h01 : i₀ ≠ i₁)
    (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hι : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂)
    (h0 : ∀ p, ∃ α : ℝ, 0 < α ∧ (b p).1.2 i₀ = ⟨(a p).1.1, α • vec (a p) i₀⟩)
    (h1 : ∀ p, ∃ γ δ : ℝ, 0 < γ ∧
      (b p).1.2 i₁ = ⟨(a p).1.1, γ • vec (a p) i₁ + δ • vec (a p) i₀⟩) :
    a.Homotopic b := by
  have hbase : ∀ p, (a p).1.1 = (b p).1.1 := fun p => by
    obtain ⟨α, -, h⟩ := h0 p
    exact (congrArg Bundle.TotalSpace.proj ((totalSpaceMk_vec (b p) i₀).trans h)).symm
  set w : ∀ p, Fin (finrank ℝ E) → TangentSpace I (a p).1.1 := fun p i =>
    cast (congrArg (TangentSpace I) (hbase p).symm) (vec (b p) i)
  have hmk : ∀ p i, (⟨(a p).1.1, w p i⟩ : TangentBundle I M) = (b p).1.2 i := fun p i =>
    (Bundle.TotalSpace.mk_cast (hbase p).symm (vec (b p) i)).trans (totalSpaceMk_vec (b p) i)
  have hG : ∀ y : unitInterval × P, IsOrientedFrame o ((a y.2).1.1, fun i =>
      ⟨(a y.2).1.1, (1 - (y.1 : ℝ)) • vec (a y.2) i + (y.1 : ℝ) • w y.2 i⟩) := fun y => by
    obtain ⟨α, hα, e0⟩ := h0 y.2
    obtain ⟨γ, δ, hγ, e1⟩ := h1 y.2
    exact isOrientedFrame_segment (a y.2) (b y.2) h01 h02 h12 hι hα hγ e0 e1 (hmk y.2)
      y.1.2.1 y.1.2.2
  set G : unitInterval × P → OrientedFrameBundle o := fun y =>
    ⟨((a y.2).1.1, fun i =>
      ⟨(a y.2).1.1, (1 - (y.1 : ℝ)) • vec (a y.2) i + (y.1 : ℝ) • w y.2 i⟩), hG y⟩
  have hGc : Continuous G := by
    have ha : Continuous fun y : unitInterval × P => (a y.2).1 :=
      continuous_subtype_val.comp (a.continuous.comp continuous_snd)
    have hb : Continuous fun y : unitInterval × P => (b y.2).1 :=
      continuous_subtype_val.comp (b.continuous.comp continuous_snd)
    have hx : Continuous fun y : unitInterval × P => (a y.2).1.1 := continuous_fst.comp ha
    refine Continuous.subtype_mk (hx.prodMk (continuous_pi fun i => ?_)) _
    refine Bundle.continuous_totalSpace_smul_add_smul (F := E) (E := TangentSpace I) hx
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_fst) ?_ ?_
    · simp only [totalSpaceMk_vec]
      exact (continuous_apply i).comp (continuous_snd.comp ha)
    · simp only [hmk]
      exact (continuous_apply i).comp (continuous_snd.comp hb)
  refine ⟨⟨⟨G, hGc⟩, fun p => ?_, fun p => ?_⟩⟩
  · change G (0, p) = a p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    change (⟨(a p).1.1, (1 - ((0 : unitInterval) : ℝ)) • vec (a p) i +
      ((0 : unitInterval) : ℝ) • w p i⟩ : TangentBundle I M) = (a p).1.2 i
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact totalSpaceMk_vec (a p) i
  · change G (1, p) = b p
    apply Subtype.ext
    refine Prod.ext (hbase p) ?_
    funext i
    change (⟨(a p).1.1, (1 - ((1 : unitInterval) : ℝ)) • vec (a p) i +
      ((1 : unitInterval) : ℝ) • w p i⟩ : TangentBundle I M) = (b p).1.2 i
    rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    exact hmk p i

end OrientedFrameBundle

end Manifold
