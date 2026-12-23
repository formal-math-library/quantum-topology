/-
Oriented cobordisms given by a map of the boundary, and the cobordisms of the bordism category.
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Back
import Canon.Geometry.Manifold.Bordism.HQFTBridge.EndsInjective
import Canon.Lemmas.SharedLemmasB.BoundaryOrientations
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.OrientedCobordism
import Canon.Models.TangentOrientationChart

/-!
# Two forms of an oriented cobordism

An oriented cobordism is a compact oriented manifold `X` with a map `j` of the disjoint union of two
closed manifolds onto its boundary (`Manifold.IsOrientedCobordism`).  The morphisms of the bordism
category are records with two embedded ends (`ClosedOrientedManifold.Cobordism`).  The first form
has the half-space `0 ≤ x₀` as its model and puts the outward vector first; the second has the model
`ℝⁿ × [0, ∞)` and puts the outward vector last.  The two forms agree, by diffeomorphisms that
preserve the orientations when `n` is even and reverse them when `n` is odd.

## Main results

* `SharedLemmasB.CobordismForms.isBoundaryOrientationOutwardFirst_iff`: the outward vector first or
  last.
* `SharedLemmasB.CobordismForms.isOrientedCobordism_iff_exists_cobordism`: the agreement.
* `SharedLemmasB.CobordismForms.exists_isOrientedCobordism`: every cobordism of the bordism category
  is an oriented cobordism in the first form.
-/

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SharedLemmasB.CobordismForms

open SharedLemmasB.OutwardVectors Bordism.HQFTBridge

/-- To move the first of `n + 1` basis vectors to the last place multiplies the orientation by
`(-1) ^ n`. -/
theorem orientation_reindex_finRotate_symm_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (c : Basis (Fin (n + 1)) ℝ V) (o : Orientation ℝ V (Fin (n + 1))) :
    (c.reindex (finRotate (n + 1)).symm).orientation = o ↔
      c.orientation = if Even n then o else -o := by
  have h : (c.reindex (finRotate (n + 1)).symm).orientation = c.orientation ↔ Even n := by
    have hc : (c.reindex (finRotate (n + 1)).symm : Fin (n + 1) → V) = c ∘ finRotate (n + 1) := by
      ext i
      simp
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, hc, AlternatingMap.map_perm, Basis.det_self,
      sign_finRotate]
    rcases Nat.even_or_odd n with hn | hn
    · simp [hn]
    · simp [hn, Nat.not_even_iff_odd.2 hn, Units.smul_def]
  split_ifs with hn
  · rw [h.2 hn]
  · rw [(c.orientation_ne_iff_eq_neg _).1 fun h' => hn (h.1 h')]
    constructor <;> rintro h1
    · rw [← h1]
      exact (_root_.Orientation.neg_neg_eq _).symm
    · rw [h1]
      exact _root_.Orientation.neg_neg_eq _

section

variable {n : ℕ} {W Y Y' : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 W] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y']

/-- **The outward vector first or last.**  For a map that immerses `Y` in the boundary of `W` the
rule with the outward vector first and the orientation `o'` of `W` is the rule with the outward
vector last and the orientation `o`, when `o'` is `(-1) ^ n` times `o`. -/
theorem isBoundaryOrientationOutwardFirst_iff
    {o o' : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)}
    (ho : ∀ x, o'.toFun x = if Even n then o.toFun x else -o.toFun x) {ι : Y → W}
    (hι : ∀ y, ((𝓡 n).prod (𝓡∂ 1)).IsBoundaryPoint (ι y) ∧
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y ∧
      Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y))
    (s : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) :
    o'.IsBoundaryOrientationOutwardFirst ι s ↔ o.IsBoundaryOrientation ι s := by
  have h0 : (finRotate (n + 1)).symm 0 = Fin.last n := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  have h1 : ∀ i : Fin n, (finRotate (n + 1)).symm i.succ = i.castSucc := fun i => by
    rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
  constructor
  · rintro ⟨-, h⟩ y c e hce hc
    have := h y (c.reindex (finRotate (n + 1))) e
      (fun i => by rw [Basis.reindex_apply, h1]; exact hce i)
      (by rw [Basis.reindex_apply, h0]; exact hc)
    have hd : (c.reindex (finRotate (n + 1))).reindex (finRotate (n + 1)).symm = c :=
      Basis.eq_of_apply_eq fun i => by simp
    rw [← this, ho, ← orientation_reindex_finRotate_symm_eq_iff, hd]
  · refine fun h => ⟨hι, fun y c e hce hc => ?_⟩
    have := h y (c.reindex (finRotate (n + 1)).symm) e
      (fun i => by
        rw [Basis.reindex_apply, ← h1, Equiv.symm_symm, Equiv.apply_symm_apply]
        exact hce i)
      (by rw [Basis.reindex_apply, ← h0, Equiv.symm_symm, Equiv.apply_symm_apply]; exact hc)
    rw [← this, ho, ← orientation_reindex_finRotate_symm_eq_iff]

/-- The rule for a disjoint union is the rule for the two summands. -/
theorem isBoundaryOrientation_sumElim_iff
    (o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)) (i : Y → W) (i' : Y' → W)
    (s : ∀ y : Y ⊕ Y', Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) :
    o.IsBoundaryOrientation (Sum.elim i i') s ↔
      o.IsBoundaryOrientation i (fun y => s (Sum.inl y)) ∧
        o.IsBoundaryOrientation i' fun y => s (Sum.inr y) := by
  have hl : ∀ y, mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) i y =
      mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim i i') (Sum.inl y) := fun y =>
    mfderiv_comp_inl (Sum.elim i i') y
  have hr : ∀ y, mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) i' y =
      mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim i i') (Sum.inr y) := fun y =>
    mfderiv_comp_inr (Sum.elim i i') y
  constructor
  · refine fun h => ⟨fun y c e hc hν => h (Sum.inl y) c e (fun k => ?_) hν,
      fun y c e hc hν => h (Sum.inr y) c e (fun k => ?_) hν⟩
    · exact (hc k).trans (congrArg (fun L => L (e k)) (hl y))
    · exact (hc k).trans (congrArg (fun L => L (e k)) (hr y))
  · rintro ⟨h, h'⟩ (y | y) c e hc hν
    · exact h y c e (fun k => (hc k).trans (congrArg (fun L => L (e k)) (hl y)).symm) hν
    · exact h' y c e (fun k => (hc k).trans (congrArg (fun L => L (e k)) (hr y)).symm) hν

end

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {m : ℕ}

/-- An orientation read in charts is one given by frames. -/
theorem exists_tangentOrientation (hm : finrank ℝ E = m) (o : Manifold.Orientation I M) :
    ∃ o' : TangentOrientation I M m,
      ∀ x, o'.toFun x = Orientation.reindex ℝ _ (finCongr hm) (o.toFun x) := by
  subst hm
  refine ⟨TangentOrientation.ofChartOrientation o, fun x => ?_⟩
  simp only [finCongr_refl, Orientation.reindex_refl]
  rfl

/-- An orientation given by frames is one read in charts. -/
theorem exists_chartOrientation (hm : finrank ℝ E = m) (o' : TangentOrientation I M m) :
    ∃ o : Manifold.Orientation I M,
      ∀ x, o'.toFun x = Orientation.reindex ℝ _ (finCongr hm) (o.toFun x) := by
  subst hm
  refine ⟨o'.toChartOrientation, fun x => ?_⟩
  simp only [finCongr_refl, Orientation.reindex_refl]
  rfl

end

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
  {o₀ : Manifold.Orientation (𝓡 n) Y₀} {o₁ : Manifold.Orientation (𝓡 n) Y₁}

/-- Two maps of the closed manifolds `Y₀` and `Y₁` identify `Y₀` with the reversed orientation and
`Y₁` with the oriented boundary of `W` in one sense exactly when they do so in the other, for the
orientation of `W` times `(-1) ^ n`. -/
theorem isBoundary_sumElim_iff {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 W]
    (h₀ : ∀ y, Y₀.orientation.toFun y =
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o₀.toFun y))
    (h₁ : ∀ y, Y₁.orientation.toFun y =
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o₁.toFun y))
    {o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)}
    {oW : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) W}
    (ho : ∀ x, o.toFun x = Orientation.reindex ℝ _ (finCongr (finrank_model n)) (oW.toFun x))
    {i₀ : Y₀ → W} {i₁ : Y₁ → W}
    (hj : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) 1 (Sum.elim i₀ i₁))
    (he : IsEmbedding (Sum.elim i₀ i₁))
    (hr : range (Sum.elim i₀ i₁) = ((𝓡 n).prod (𝓡∂ 1)).boundary W)
    (hi : ∀ y, Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim i₀ i₁) y)) :
    ((-o₀).sum o₁).IsBoundary (Sum.elim i₀ i₁) (if Even n then oW else -oW) ↔
      o.IsBoundaryOrientation i₀ (fun y => -Y₀.orientation.toFun y) ∧
        o.IsBoundaryOrientation i₁ Y₁.orientation.toFun := by
  have hb : ∀ y, ((𝓡 n).prod (𝓡∂ 1)).IsBoundaryPoint (Sum.elim i₀ i₁ y) ∧
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim i₀ i₁) y ∧
      Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim i₀ i₁) y) := fun y =>
    ⟨hr.subset (mem_range_self y), (hj y).mdifferentiableAt one_ne_zero, hi y⟩
  have hs : ∀ y, Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) ((-o₀).toFun y) =
      -Y₀.orientation.toFun y := fun y => by
    rw [h₀]
    exact Orientation.reindex_neg _ _
  refine (isBoundary_iff_isBoundaryOrientationOutwardFirst _ _ (if Even n then o else o.neg) ?_ hj
    he hr hi).trans ((isBoundaryOrientationOutwardFirst_iff (o := o) ?_ hb _).trans
      ((isBoundaryOrientation_sumElim_iff o i₀ i₁ _).trans (and_congr ?_ ?_)))
  · intro x
    split_ifs
    · exact ho x
    · exact (congrArg Neg.neg (ho x)).trans (Orientation.reindex_neg _ _).symm
  · intro x
    split_ifs <;> rfl
  · exact Iff.of_eq (congrArg _ (funext hs))
  · exact Iff.of_eq (congrArg _ (funext fun y => (h₁ y).symm))

/-- **The two forms agree.**  Let the frames of `Y₀` and `Y₁` be counted as the orientations `o₀`
and `o₁` say.  A compact manifold `X` over the half-space, with an orientation and a map `j` of the
disjoint union of `Y₀` and `Y₁`, is an oriented cobordism from `Y₀` to `Y₁` exactly when some
cobordism of the bordism category is carried to it, with its two ends, by a diffeomorphism that
preserves orientation when `n` is even and reverses it when `n` is odd. -/
theorem isOrientedCobordism_iff_exists_cobordism {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X]
    [CompactSpace X]
    (h₀ : ∀ y, Y₀.orientation.toFun y =
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o₀.toFun y))
    (h₁ : ∀ y, Y₁.orientation.toFun y =
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o₁.toFun y))
    (oX : Manifold.Orientation (𝓡∂ (n + 1)) X) (j : Y₀ ⊕ Y₁ → X) :
    IsOrientedCobordism o₀ o₁ oX j ↔
      ∃ (C : ClosedOrientedManifold.Cobordism Y₀ Y₁)
        (oW : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) C.W)
        (φ : C.W ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ X),
        (∀ x, C.orientation.toFun x =
          Orientation.reindex ℝ _ (finCongr (finrank_model n)) (oW.toFun x)) ∧
        (if Even n then oW.Preserves oX φ else oW.Reverses oX φ) ∧
          φ ∘ Sum.elim C.inclIn C.inclOut = j := by
  constructor
  · rintro ⟨hj, hb⟩
    obtain ⟨oV, hoV, -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oX
      (rechartedDiffeomorph n X ∞)
    have hb' : ((-o₀).sum o₁).IsBoundary (toRecharted n X ∘ j) oV :=
      hb.of_diffeomorph ((finrank_model n).trans finrank_euclideanSpace_fin.symm)
        (rechartedDiffeomorph n X 1).symm hoV.diffeomorph_symm
    obtain ⟨o, ho⟩ := exists_tangentOrientation (finrank_model n) (if Even n then oV else -oV)
    have hjb : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint (j y) := fun y =>
      hb.2.2.1.subset (mem_range_self y)
    have hs : toRecharted n X ∘ j =
        Sum.elim (toRecharted n X ∘ j ∘ Sum.inl) (toRecharted n X ∘ j ∘ Sum.inr) := by
      ext (y | y) <;> rfl
    rw [hs] at hb'
    have key := (isBoundary_sumElim_iff h₀ h₁ ho hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2.1).1 (by
      split_ifs at ho ⊢
      · exact hb'
      · rw [Orientation.neg_neg]
        exact hb')
    have hin : IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ (j ∘ Sum.inl) :=
      isImmersion_of_boundary (hj.comp ContMDiff.inl) (fun y => hjb _) fun y => by
        rw [mfderiv_comp_inl]
        exact hb.2.2.2.1 _
    have hout : IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ (j ∘ Sum.inr) :=
      isImmersion_of_boundary (hj.comp ContMDiff.inr) (fun y => hjb _) fun y => by
        rw [mfderiv_comp_inr]
        exact hb.2.2.2.1 _
    refine ⟨{ W := Recharted n X
              compactSpace := inferInstanceAs (CompactSpace X)
              t2Space := inferInstanceAs (T2Space X)
              orientation := o
              inclIn := toRecharted n X ∘ j ∘ Sum.inl
              inclOut := toRecharted n X ∘ j ∘ Sum.inr
              isSmoothEmbedding_inclIn :=
                ⟨isImmersion_rechart (N := X) hin, hb.2.1.comp IsEmbedding.inl⟩
              isSmoothEmbedding_inclOut :=
                ⟨isImmersion_rechart (N := X) hout, hb.2.1.comp IsEmbedding.inr⟩
              disjoint_range := ?_
              range_union := ?_
              isBoundaryOrientation_in := key.1
              isBoundaryOrientation_out := key.2 },
      if Even n then oV else -oV, (rechartedDiffeomorph n X ∞).symm, ho, ?_, ?_⟩
    · exact disjoint_left.2 fun _ ⟨y, hy⟩ ⟨z, hz⟩ =>
        Sum.inl_ne_inr (hb.2.1.injective (hy.trans hz.symm))
    · rw [← Sum.elim_range]
      exact hb'.2.2.1
    · split_ifs
      · exact hoV.diffeomorph_symm
      · exact Orientation.neg_reverses_iff.2 hoV.diffeomorph_symm
    · ext (y | y) <;> rfl
  · rintro ⟨C, oW, φ, hC, hφ, rfl⟩
    have hin := C.isSmoothEmbedding_inclIn
    have hout := C.isSmoothEmbedding_inclOut
    have hj : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ (Sum.elim C.inclIn C.inclOut) :=
      hin.contMDiff.sumElim hout.contMDiff
    have he : IsEmbedding (Sum.elim C.inclIn C.inclOut) :=
      (hj.continuous.isClosedEmbedding
        (hin.isEmbedding.injective.sumElim hout.isEmbedding.injective fun a b h =>
          disjoint_left.1 C.disjoint_range ⟨a, h⟩ ⟨b, rfl⟩)).isEmbedding
    have hr : range (Sum.elim C.inclIn C.inclOut) = ((𝓡 n).prod (𝓡∂ 1)).boundary C.W := by
      rw [Sum.elim_range, C.range_union]
    have hi : ∀ y, Function.Injective
        (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim C.inclIn C.inclOut) y) := by
      rintro (y | y)
      · rw [← mfderiv_comp_inl]
        exact (endsInjective C).1 y
      · rw [← mfderiv_comp_inr]
        exact (endsInjective C).2 y
    have hb := (isBoundary_sumElim_iff h₀ h₁ hC (hj.of_le (by simp)) he hr hi).2
      ⟨C.isBoundaryOrientation_in, C.isBoundaryOrientation_out⟩
    have hp : (if Even n then oW else -oW).Preserves oX φ := by
      split_ifs at hφ ⊢
      · exact hφ
      · exact Orientation.neg_preserves_iff.2 hφ
    exact ⟨φ.contMDiff.comp hj, hb.of_diffeomorph
      (finrank_euclideanSpace_fin.trans (finrank_model n).symm)
      { φ.symm with
        contMDiff_toFun := φ.symm.contMDiff.of_le (by simp)
        contMDiff_invFun := φ.contMDiff.of_le (by simp) } hp.diffeomorph_symm⟩

/-- Every cobordism of the bordism category is an oriented cobordism in the first form, when its
manifold is given the charts over the half-space. -/
theorem exists_isOrientedCobordism
    (h₀ : ∀ y, Y₀.orientation.toFun y =
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o₀.toFun y))
    (h₁ : ∀ y, Y₁.orientation.toFun y =
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o₁.toFun y))
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    ∃ oX : Manifold.Orientation (𝓡∂ (n + 1)) (Unrecharted n C.W),
      IsOrientedCobordism o₀ o₁ oX (toUnrecharted n C.W ∘ Sum.elim C.inclIn C.inclOut) := by
  obtain ⟨oW, hoW⟩ := exists_chartOrientation (finrank_model n) C.orientation
  obtain ⟨oX, hoX, -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (if Even n then oW else -oW) (unrechartedDiffeomorph n C.W ∞)
  refine ⟨oX, (isOrientedCobordism_iff_exists_cobordism h₀ h₁ oX _).2
    ⟨C, oW, unrechartedDiffeomorph n C.W ∞, hoW, ?_, rfl⟩⟩
  split_ifs at hoX ⊢
  · exact hoX
  · exact Orientation.neg_preserves_iff.1 hoX

end SharedLemmasB.CobordismForms
