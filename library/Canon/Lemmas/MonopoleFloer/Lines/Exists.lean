/-
Lines between two data of one class.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Exact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Between
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Natural
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Patches
import Canon.Lemmas.SeibergWitten.Pullback.Configuration

/-!
# Lines exist

Two data of monopole Floer theory which give one spin-c structure of an oriented three-manifold are
joined by a line.  Gauge transformations of the first slice extend over lines.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_line`
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.extendsGauge`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {o : Manifold.Orientation (𝓡 3) Y}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The frame of a datum gives the orientation. -/
private theorem orientation_frame (h : D.IsOver o s f) (y : Y) :
    (((isLocalFrameOn_pushFrame f D.isLocalFrameOn).toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y := by
  obtain ⟨x, rfl⟩ := f.surjective y
  refine Eq.trans (congrArg (fun b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) =>
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation) ?_) (h.orientation_eq x)
  refine Module.Basis.eq_of_apply_eq fun i => ?_
  have h1 : D.isLocalFrameOn.toBasisAt (mem_univ x) i = D.frame i x :=
    IsLocalFrameOn.toBasisAt_coe _ _ _
  refine (IsLocalFrameOn.toBasisAt_coe _ _ _).trans ((pushFrame_apply f D.frame i x).trans ?_)
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) f x) h1.symm

/-- The end of the cylinder over a datum whose times have the sign `ε`, on the three-manifold. -/
private abbrev halfLine (f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (ε : ℝ) (hε : ε * ε = 1) :
    OpenPartialHomeomorph (ℝ × D.Slice) (ℝ × Y) :=
  (D.metric.cylinderEnd ε hε).map.trans
    ((OpenPartialHomeomorph.refl ℝ).prod f.toHomeomorph.toOpenPartialHomeomorph)

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem mem_target_halfLine {ε : ℝ} (hε : ε * ε = 1) {p : ℝ × Y} :
    p ∈ (halfLine f ε hε).target ↔ 1 < ε * p.1 :=
  (and_iff_right ⟨trivial, trivial⟩).trans (D.metric.mem_target_cylinderEnd hε _)

/-- The spin-c structure of a datum on an end. -/
private theorem exists_isIso_halfLine {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) (h0 : ∀ y, u y ≠ 0)
    (hfu : ∀ x, u (f x) = mfderiv (𝓡 3) (𝓡 3) f x (D.field x))
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {S : SpincBundle T} {O : Set (ℝ × Y)}
    {hO : IsOpen O} (h : (cylinderSpinors (isLocalFrameOn_pushFrame f D.isLocalFrameOn)
      hu h0).plus.IsIdentification S.plus (.ofSet O hO)) {ε : ℝ} (hε : ε * ε = 1)
    (hεO : ∀ p : ℝ × Y, 1 < ε * p.1 → p ∈ O) : ∃ g, D.spinc.IsIso S (halfLine f ε hε) g := by
  obtain ⟨g, hg⟩ := exists_isIso_cylinderSpinors_of_diffeomorph
    (isLocalFrameOn_pushFrame f D.isLocalFrameOn) D.isLocalFrameOn hu h0 D.contMDiff_field
      D.field_ne_zero f (fun i x => (pushFrame_apply f D.frame i x).symm) fun x => (hfu x).symm
  refine ⟨_, (hg.trans (SpincBundle.IsIso.of_isIdentification (S' := cylinderSpinors _ _ _)
    ((MetricBundle.isIdentification_translate _ ε).trans h))).mono
      (fun p hp => ⟨⟨trivial, trivial⟩, trivial, hεO _ ?_⟩) fun _ _ => rfl⟩
  have h1 : 0 < ε * p.1 := hp.1.2
  show 1 < ε * (p.1 + ε)
  linarith

/-- Two half cylinders are the ends of the product with the line. -/
private def lineEnds (R : MetricFrame (𝓡 3) Y 3) [CompactSpace Y] [T2Space Y]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4}
    (h : D.metric.cylinder.IsIdentification T (halfLine f (-1) (by norm_num)))
    (h' : D'.metric.cylinder.IsIdentification T (halfLine f' 1 (by norm_num))) :
    Ends T (Sum.elim (fun _ : Unit => D) fun _ : Unit => D')
      (Sum.elim (fun _ => -1) fun _ => 1) where
  sign_mul_self := by rintro (k | k) <;> norm_num
  map
    | .inl _ => halfLine f (-1) (by norm_num)
    | .inr _ => halfLine f' 1 (by norm_num)
  mem_source_map
    | .inl _ => fun p => (and_iff_left ⟨trivial, trivial⟩).trans
        ((D.metric.cylinderEnd (-1) (by norm_num)).mem_source_map p)
    | .inr _ => fun p => (and_iff_left ⟨trivial, trivial⟩).trans
        ((D'.metric.cylinderEnd 1 (by norm_num)).mem_source_map p)
  isIdentification
    | .inl _ => h
    | .inr _ => h'
  time := R.exists_isEndSystem_cylinder.choose
  isEndSystem := by
    have hτ := R.exists_isEndSystem_cylinder.choose_spec
    refine ⟨hτ.contMDiff, hτ.isCompact_le, ?_, ?_, ?_⟩
    · rintro (k | k) p hp
      · exact hτ.apply_map false (p.1, f p.2) ⟨trivial, hp.1.2⟩
      · exact hτ.apply_map true (p.1, f' p.2) ⟨trivial, hp.1.2⟩
    · refine Eq.trans (Set.ext fun p => ?_) hτ.iUnion_target
      simp only [mem_iUnion, Sum.exists, Bool.exists_bool]
      exact or_congr ((exists_const _).trans
        ((mem_target_halfLine _).trans (R.mem_target_cylinderEnd _ p).symm)) ((exists_const _).trans
          ((mem_target_halfLine _).trans (R.mem_target_cylinderEnd _ p).symm))
    · have h1 (p : ℝ × Y) (hp : p ∈ (halfLine f (-1) (by norm_num)).target)
          (hp' : p ∈ (halfLine f' 1 (by norm_num)).target) : False := by
        linarith [(mem_target_halfLine _).1 hp, (mem_target_halfLine _).1 hp']
      rintro (k | k) (l | l) hkl
      · exact absurd (congrArg Sum.inl (Subsingleton.elim k l)) hkl
      · exact disjoint_left.2 h1
      · exact disjoint_left.2 fun p hp hp' => h1 p hp' hp
      · exact absurd (congrArg Sum.inr (Subsingleton.elim k l)) hkl

namespace Line

/-- **Lines exist** between two data of one class. -/
theorem exists_line (h : D.IsOver o s f) (h' : D'.IsOver o s f') :
    ∃ V : D.Line D' f f', V.base = 0 := by
  have : CompactSpace Y := f.toHomeomorph.compactSpace
  have : T2Space Y := f.toHomeomorph.t2Space
  obtain ⟨u, hu, hs, hfu⟩ := h.exists_field
  obtain ⟨v, hv, hs', hfv⟩ := h'.exists_field
  obtain ⟨hu1, hu0⟩ := (SeibergWitten.contMDiff_ne_zero_iff_of_diffeomorph
    (fun x i => (pushFrame_apply f D.frame i x).symm) fun x => (hfu x).symm).1
      ⟨D.contMDiff_field, D.field_ne_zero⟩
  obtain ⟨hv1, hv0⟩ := (SeibergWitten.contMDiff_ne_zero_iff_of_diffeomorph
    (fun x i => (pushFrame_apply f' D'.frame i x).symm) fun x => (hfv x).symm).1
      ⟨D'.contMDiff_field, D'.field_ne_zero⟩
  have hE := isLocalFrameOn_pushFrame f D.isLocalFrameOn
  obtain ⟨T, S, h1, -, h2, -⟩ := exists_spincBundle_between hE
    (isLocalFrameOn_pushFrame f' D'.isLocalFrameOn) hu1 hu0 hv1 hv0 (fun y => by
      have h3 := (orientation_frame h y).trans (orientation_frame h' y).symm
      rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex] at h3
      exact (_root_.Orientation.reindex ..).injective h3) (Quotient.exact (hs.trans hs'.symm))
  obtain ⟨g, hg⟩ := exists_isIso_halfLine hu1 hu0 hfu h1 (ε := -1) (by norm_num)
    fun p hp => show p.1 < 0 by linarith
  obtain ⟨g', hg'⟩ := exists_isIso_halfLine hv1 hv0 hfv h2 (ε := 1) (by norm_num)
    fun p hp => show 1 < p.1 by linarith
  obtain ⟨S₁, -, W, -, -, hW⟩ := (lineEnds (sliceCover hE hu1 hu0).toMetricFrame
    hg.toIsIdentification hg'.toIsIdentification).exists_isIso (S := S)
      (g := Sum.rec (fun _ => g) fun _ => g') (Sum.rec (fun _ => hg) fun _ => hg') one_pos
  exact ⟨
    { frame := T
      bundle := S₁
      base := 0
      isForm_base := ⟨MetricBundle.isSmooth_zero, .zero, fun _ => ⟨rfl, rfl⟩⟩
      start := -2
      stop := 2
      start_lt_stop := by norm_num
      cylinders := W
      map_inl := fun t x ht => (hW (.inl ()) (t, x) (by simpa using ht)).trans
        (Prod.ext (by show t + -1 * 1 + -1 = -2 + t; ring) rfl)
      map_inr := fun t x ht => (hW (.inr ()) (t, x) (by simpa using ht)).trans
        (Prod.ext (by show t + 1 * 1 + 1 = 2 + t; ring) rfl)
      tsupport_base_subset := by simp }, rfl⟩

/-- **Gauge transformations extend** over lines. -/
theorem extendsGauge (V : D.Line D' f f') : SpincBundle.Ends.ExtendsGauge V.ends := fun h hh => by
  refine ⟨fun p => h () (f.symm p.2), 1, (hh ()).1.comp (f.symm.contMDiff.comp contMDiff_snd),
    fun p => (hh ()).2 _, fun _ t x ht => ?_, fun _ t x ht => ?_⟩
  · refine (congrArg (fun p => h () (f.symm p.2)) (V.map_inl (-1 * t + -1 * 20) x ?_)).trans
      (congrArg (h ()) (f.symm_apply_apply x))
    linarith
  · refine (congrArg (fun p => h () (f.symm p.2)) (V.map_inr (1 * t + 1 * 20) x ?_)).trans
      (congrArg (fun p => h () (f.symm p.2)) (V.map_inr (1 * 1 + 1 * 20) x ?_)).symm <;> linarith

end Line

end FurtherProofs.MonopoleKnot.SliceDatum
