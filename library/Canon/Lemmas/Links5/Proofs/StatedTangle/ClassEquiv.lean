/-
The isotopy classes of stated tangles given by framed curves and by bands are the same.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.GermClass

/-!
# The classes of stated tangles given by framed curves and by bands

For an oriented surface the thickenings of tangles of framed curves give a bijection between the
isotopy classes of the two kinds of stated tangles.

## Main definitions and results

* `Links5.exists_thickens_isotopicB`: every stated tangle of bands is isotopic to a thickening.
* `Links5.thickens_coreTangle`: tangles of bands with inner cores are thickenings.
* `Links5.classEquiv`: the bijection of the isotopy classes.
* `Links5.exists_equiv_tangleClass`: it takes a thickening to the tangle of framed curves.
-/

noncomputable section

open Set Function Skein
open Canon.Skein (FramedPoint IsTangleBand TangleClass arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {α : Canon.Skein.StatedTangle F} {T T' : StatedSurfaceTangle (𝓡∂ 2) F} {x y : TangleClass F}

/-- The class `x` of stated tangles of framed curves is the class of the tangle of bands `T`: it is
the class of the germ of a parametrisation of `T`. -/
def IsClassOf (T : StatedSurfaceTangle (𝓡∂ 2) F) (x : TangleClass F) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (s : Fin m → Bool → ℤˣ),
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧ T.1 = (bandSystemSet c a, bandEnds a s) ∧
      IsGermClass c (KRel.clampArc a) (fun q => s q.1 q.2) x

/-- Bands with the curves of a tangle as cores have inner cores. -/
theorem isInner_of_core {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hb : IsTangleBand loop arc) (hc : ∀ i t, c i (t, 0) = (loop i t).proj)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = (arc j t).proj) : IsInner c a := by
  refine ⟨fun i t => ?_, fun j t ht => ?_, fun j b => ?_⟩
  · rw [hc]
    exact hb.loop_height i t
  · rw [ha j t ht]
    exact hb.arc_height j t ht
  · have e : arcVelocity (fun t => a j (t, 0)) (endTime b) =
        arcVelocity (fun t => (arc j t).proj) (endTime b) := by
      show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) _ (1 : ℝ) = _
      rw [mfderivWithin_congr (ha j) (ha j _ (Canon.Skein.endTime_mem b))]
      rfl
    rw [e]
    exact hb.transverse j b

/-- Bands along a tangle have inner cores. -/
theorem IsAlong.isInner {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (h : IsAlong loop arc c a) (hb : IsTangleBand loop arc) : IsInner c a :=
  isInner_of_core hb h.loop_core h.arc_core

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The clamped bands run along the same framed curves. -/
theorem IsAlong.clampArc {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (h : IsAlong loop arc c a) : IsAlong loop arc c (KRel.clampArc a) :=
  ⟨h.loop_core, fun j t ht => (KRel.clampArc_zero a j t).trans (h.arc_core j t ht), h.loop_side,
    fun j t ht => (congrArg (IsBeside _ _) (congrArg FramedPoint.vector
      (congrFun (coreFrame_clampArc a j) t))).mpr (h.arc_side j t ht)⟩

/-- A tangle of framed curves is in the class of its thickenings. -/
theorem Thickens.isClassOf (h : Thickens α T) : IsClassOf T (TangleClass.mk α) := by
  obtain ⟨c, a, hp, hal, hT⟩ := h
  have hg := hp.isTangleGerm_clampArc
  have hi := hal.clampArc.isInner α.isTangleBand
  exact ⟨_, _, c, a, _, hp, hT, c, _, hg, hi, hg.isTangleGermFamily_const.areJoined,
    (Quotient.sound (isIsotopic_of_isBeside α.isTangleBand (isTangleBand_coreFrame hg hi)
      hal.clampArc.loop_core hal.clampArc.arc_core hal.clampArc.loop_side hal.clampArc.arc_side
      α.state)).symm⟩

/-- Bands with inner cores run along their framed cores. -/
theorem isAlong_coreFrame (hb : IsTangleBand (fun i => coreFrame (c i)) fun j => coreFrame (a j)) :
    IsAlong (fun i => coreFrame (c i)) (fun j => coreFrame (a j)) c a :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun i t => isBeside_self.2 (hb.loops.independent i t),
    fun j t ht => isBeside_self.2 (hb.independent j t ht)⟩

/-- **A tangle of bands with inner cores thickens the tangle of its cores.** -/
theorem thickens_coreTangle (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hi : IsInner c (KRel.clampArc a)) (σ : Fin m → Bool → ℤˣ) :
    Thickens ⟨coreTangle h.isTangleGerm_clampArc hi, fun q => σ q.1 q.2⟩
      (StatedTangle.ofParam h σ) := by
  have hb := isTangleBand_coreFrame h.isTangleGerm_clampArc hi
  have e : (fun j => coreFrame (KRel.clampArc a j)) = fun j => coreFrame (a j) :=
    funext (coreFrame_clampArc a)
  refine ⟨c, a, h, ?_, rfl⟩
  show IsAlong (fun i => coreFrame (c i)) (fun j => coreFrame (KRel.clampArc a j)) c a
  rw [e] at hb ⊢
  exact isAlong_coreFrame hb

variable [T2Space F]

/-- Every tangle of bands has a class. -/
theorem exists_isClassOf (T : StatedSurfaceTangle (𝓡∂ 2) F) : ∃ x, IsClassOf T x := by
  obtain ⟨n, m, c, a, s, hp, h, h'⟩ := T.2
  obtain ⟨x, hx⟩ := exists_isGermClass hp.isTangleGerm_clampArc fun q => s q.1 q.2
  exact ⟨x, n, m, c, a, s, hp, Prod.ext h h', hx⟩

/-- A tangle of bands has only one class. -/
theorem IsClassOf.eq (o : Manifold.Orientation (𝓡∂ 2) F) (h : IsClassOf T x) (h' : IsClassOf T y) :
    x = y := by
  obtain ⟨n, m, c, a, s, hp, hT, hx⟩ := h
  obtain ⟨n', m', c', a', s', hp', hT', hy⟩ := h'
  exact (hx.of_eq o hp hp' hT hT').eq hy

/-- Isotopic tangles of bands have the same class. -/
theorem IsClassOf.of_isotopicB (o : Manifold.Orientation (𝓡∂ 2) F) (h : IsClassOf T x)
    (hT : T.IsotopicB T') : IsClassOf T' x := by
  obtain ⟨n, m, c, a, s, hd, hp, h0, h1⟩ := hT
  obtain ⟨y, hy⟩ := exists_isGermClass (hp 0 ⟨le_rfl, zero_le_one⟩).isTangleGerm_clampArc
    fun q => s q.1 q.2
  obtain rfl := h.eq o ⟨n, m, c 0, a 0, s, hp 0 ⟨le_rfl, zero_le_one⟩, h0, hy⟩
  exact ⟨n, m, c 1, a 1, s, hp 1 ⟨zero_le_one, le_rfl⟩, h1,
    hy.of_areJoined (KRel.isTangleGermFamily_clampArc hd hp).areJoined⟩

/-- **Every stated tangle of bands is isotopic to a thickening.** -/
theorem exists_thickens_isotopicB (T : StatedSurfaceTangle (𝓡∂ 2) F) :
    ∃ α T', Thickens α T' ∧ T.IsotopicB T' := by
  obtain ⟨n, m, c, a, s, hp, h, h'⟩ := T.2
  obtain ⟨c', a', hg, ⟨C, A, hf, hC, hA, rfl, rfl⟩, hi⟩ := exists_isInner hp.isTangleGerm_clampArc
  have hb := isTangleBand_coreFrame hg hi
  obtain ⟨w₀, hw₀, hthin⟩ := hf.thinIsotopic (L := ℤˣ)
  obtain ⟨ε, hε, hpar⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w, hw, hw₁, hw₂, hw₃⟩ : ∃ w > 0, w ≤ w₀ ∧ w ≤ ε ∧ w ≤ 1 / 2 :=
    ⟨min w₀ (min ε (1 / 2)), lt_min hw₀ (lt_min hε (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hw' := hpar 0 ⟨le_rfl, zero_le_one⟩ w hw hw₂
  obtain ⟨hp', hiso⟩ := hp.exists_isotopicB_thinBand_clampArc s (Prod.ext h h') hw hw₃
  have hal := isAlong_coreFrame hb
  exact ⟨⟨coreTangle hg hi, fun q => s q.1 q.2⟩, StatedTangle.ofParam hw' s,
    ⟨_, _, hw', hal.thinBand hg hw, rfl⟩,
    hiso.trans (hthin w hw hw₁ s _ _ (by rw [hC, hA]; rfl) rfl)⟩

/-! ### The bijection -/

/-- **The two kinds of stated tangles have the same isotopy classes.**  The class of a tangle of
framed curves corresponds to that of its thickenings. -/
def classEquiv (o : Manifold.Orientation (𝓡∂ 2) F) :
    StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ ≃ TangleClass F where
  toFun := Quot.lift (fun T => (exists_isClassOf T).choose) fun T T' h =>
    ((exists_isClassOf T).choose_spec.of_isotopicB o h).eq o (exists_isClassOf T').choose_spec
  invFun := Quotient.lift (fun α => Quot.mk _ (exists_thickens α).choose) fun α β h =>
    Quot.sound ((exists_thickens α).choose_spec.isotopicB (exists_thickens β).choose_spec h)
  left_inv := by
    rintro ⟨T⟩
    obtain ⟨α, T', hT', h⟩ := exists_thickens_isotopicB T
    have e := ((exists_isClassOf T).choose_spec.of_isotopicB o h).eq o hT'.isClassOf
    refine (congrArg (Quotient.lift _ _) e).trans (Quot.sound ?_)
    exact ((exists_thickens α).choose_spec.isotopicB_self hT').trans h.symm
  right_inv := by
    rintro ⟨α⟩
    exact (exists_isClassOf _).choose_spec.eq o (exists_thickens α).choose_spec.isClassOf

/-- The class of a tangle of framed curves corresponds to that of its thickenings. -/
theorem classEquiv_mk (o : Manifold.Orientation (𝓡∂ 2) F) (h : Thickens α T) :
    classEquiv o (Quot.mk _ T) = TangleClass.mk α :=
  (exists_isClassOf T).choose_spec.eq o h.isClassOf

/-- **The isotopy classes of stated tangles of bands are those of stated tangles of framed curves**:
the thickenings of a tangle of framed curves correspond to it. -/
theorem exists_equiv_tangleClass (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ e : (Quot fun T T' : StatedSurfaceTangle (𝓡∂ 2) F => T.IsotopicB T') ≃ TangleClass F,
      ∀ α T, Thickens α T → e (Quot.mk _ T) = TangleClass.mk α :=
  ⟨classEquiv o, fun _ _ => classEquiv_mk o⟩

end Links5
