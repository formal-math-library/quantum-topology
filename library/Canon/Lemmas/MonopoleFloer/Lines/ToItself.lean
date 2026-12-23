/-
Lines from a datum to itself.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PositiveComponents
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Patches
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pull
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Ends

/-!
# Lines from a datum to itself

A spin-c structure on the product of the line and a three-manifold is determined by its part over
some times, for any metric.  So a line from a datum of monopole Floer theory to itself is isomorphic
to the cylinder over the datum, for another metric between the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.agreesAlong_symm`: structures on the product.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_isFlat`: the isomorphism.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_isFlat_change`: the same for the ends on
  which the perturbations act.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M] {T : MetricFrame I N 3}
  {T₁ : MetricFrame I₁ M 4} {S' : SpincBundle T.cylinder} {S : SpincBundle T₁}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Two structures on a product** which are isomorphic for some times are isomorphic for one of
the two metrics. -/
theorem SpincBundle.IsIso.agreesAlong_symm (hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I₁ ∞ j j.source)
    (hj' : ContMDiffOn I₁ (𝓘(ℝ, ℝ).prod I) ∞ j.symm j.target) (hjs : j.source = univ)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) {g : ℝ × N → ℂ}
    (h : S'.IsIso S (j.restrOpen (Prod.fst ⁻¹' s) (hs.preimage continuous_fst)) g) :
    S.AgreesAlong S' j.symm := by
  have hx (x : ℝ × N) : x ∈ j.source := hjs ▸ mem_univ x
  have hl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) I₁ ∞ j := fun x =>
    ⟨⟨j.toPartialEquiv, j.open_source, j.open_target, hj, hj'⟩, hx x, fun _ _ => rfl⟩
  have h0 : (S.pull hl).IsIso S j 1 := S.isIso_pull hl fun _ _ => rfl
  have hD : IsOpen (Prod.fst ⁻¹' s : Set (ℝ × N)) := hs.preimage continuous_fst
  have h1 := (h.trans h0.symm).mono (i := .ofSet _ hD)
    (fun x hx' => ⟨⟨hx x, hx'⟩, j.map_source (hx x)⟩) fun x _ => (j.left_inv (hx x)).symm
  have h2 (x : ℝ × N) (hx : x ∈ (Prod.fst ⁻¹' s : Set (ℝ × N))) (i : Fin 4) :
      T.cylinder.frame i x = (T₁.pull hl).frame i x := by
    have h3 := h1.mfderiv_frame i x hx
    exact (mfderiv_id (I := 𝓘(ℝ, ℝ).prod I) (x := x) ▸ h3 :)
  have hp : T.cylinder.IsPositive (T₁.pull hl) (.refl _) := by
    refine MetricFrame.isPositive_of_connectedComponentIn contMDiffOn_id contMDiffOn_id
      fun x _ => ⟨(hne.some, x.2), ?_, .ofSet _ hD, hne.some_mem, .rfl,
        h1.toIsIdentification.isPositive⟩
    have h3 : IsPreconnected (range fun t : ℝ => (t, x.2)) := isPreconnected_range (by fun_prop)
    exact h3.subset_connectedComponentIn ⟨x.1, rfl⟩ (subset_univ _) ⟨_, rfl⟩
  obtain ⟨G, A, hG, hi, hG1⟩ := exists_stretch_regauge hp.symm
  obtain ⟨G', A', -, hi', hG1'⟩ := exists_stretch_regauge hp
  have hf : (T₁.pull hl).frame = ((T.cylinder.stretch G).regauge A.matrix A.mem
      A.measurable_matrix).frame := MetricFrame.isIdentification_refl_iff.1 hi
  obtain ⟨G'', hG''⟩ := MetricFrame.exists_stretch_eq hf.symm G'
  have h3 := isIdentification_stretch_regauge (S := S.pull hl) (G := G') hD
    fun x hx => hG1' x (h2 x hx)
  have h4 := isIdentification_stretch_regauge (S := S') (G := G) hD
    fun x hx => hG1 x fun i => (h2 x hx i).symm
  have h5 := isIdentification_stretch_regauge (S := (S'.stretch G).regauge A) (G := G'') hD
    fun x hx => hG'' ▸ hG1' x (h2 x hx)
  obtain ⟨f, h6⟩ := SpincBundle.exists_isIso_cylinder (S' := S') (j := .refl _) hi'
    ordConnected_univ univ_prod_univ.symm hs (by simpa using hne)
      ((h1.trans (.of_isIdentification h3.1)).mono (fun x hx => ⟨hx.2, hx.2⟩) fun _ _ => rfl)
  have hi'' : T.cylinder.IsIdentification ((((T.cylinder.stretch G).regauge A.matrix A.mem
      A.measurable_matrix).stretch G'').regauge A'.matrix A'.mem A'.measurable_matrix)
        (.refl _) := by
    refine ⟨hi'.1, hi'.2, fun i x hx => (hi'.3 i x hx).trans ?_⟩
    show _ = ∑ l, A'.matrix x i l • ∑ q, G''.toFun x l q • ((T.cylinder.stretch G).regauge A.matrix
      A.mem A.measurable_matrix).frame q x
    rw [hG'', ← hf]
    rfl
  obtain ⟨f', h7⟩ := SpincBundle.exists_isIso_cylinder (S' := S')
    (S := (((S'.stretch G).regauge A).stretch G'').regauge A') hi'' ordConnected_univ
      univ_prod_univ.symm hs (by simpa using hne)
        (((SpincBundle.IsIso.of_isIdentification h4.1).trans (.of_isIdentification h5.1)).mono
          (fun x hx => ⟨hx.2, hx.2⟩) fun _ _ => rfl)
  have h8 := (isIso_stretch_regauge_iff isOpen_univ hf hG''.symm).1 ((h6.symm.trans h7).mono
    (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => rfl)
  exact ⟨G, A, _, hG, (h0.symm.trans h8).mono (fun y hy => ⟨hy, trivial⟩) fun _ _ => rfl⟩

end Cylinder

section Late

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {F : S'.Transport S} {W' : S'.Ends N ε}
  {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle}

/-- An isomorphism which is constant in time on the ends is so on later ones. -/
theorem SpincBundle.Transport.IsFlat.late (h : F.IsFlat W' W η) {R : ℝ} (hR : 0 ≤ R) :
    F.IsFlat (W'.late hR) (W.late hR) η := by
  have hε (k : κ) (t : ℝ) : ε k * (t + ε k * R) = ε k * t + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  refine ⟨h.posDef, fun k p hp => h.map_eq k (p.1 + ε k * R, p.2) ?_, fun x hx => h.eq_one x ?_,
    h.contMDiff, fun k t y ht => h.phase_eq k (t + ε k * R) y ?_,
    fun k t y ht => (h.form_eq k (t + ε k * R) y ?_).trans
      (PiLp.ext fun i => congrArg (fun z => ((η k y : ℂ)⁻¹ * z).im) ?_)⟩
  · exact (add_pos_of_pos_of_nonneg hp hR).trans_eq (hε k p.1).symm
  · linarith [W.time_late hR x]
  · linarith [hε k t]
  · linarith [hε k t]
  · exact (((N k).metric.isIdentification_translate (ε k * R)).frameDeriv_comp (x := (t, y))
      (mem_univ _) i (((h.contMDiff k).comp contMDiff_snd).mdifferentiable (by simp) _)).symm

end Late

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- **Lines from a datum to itself** are constant lines for another metric. -/
theorem exists_isFlat (V : D.Line D f f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (F : V.bundle.Transport D.spinc) (θ : _),
      F.IsFlat V.cylinders (SliceDatum.Line.const D hR).cylinders θ := by
  obtain ⟨Φ, -, -, h0, h1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := -(R + 1))
    (b := R + 1) (α₀ := 1) (β₀ := V.start + (R + 1)) (α₁ := 1) (β₁ := V.stop - (R + 1))
    (by linarith) one_pos one_pos (by linarith [V.start_lt_stop])
  let j : OpenPartialHomeomorph (ℝ × D.Slice) (ℝ × Y) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.prod f.toHomeomorph.toOpenPartialHomeomorph
  have h2 : D.spinc.IsIso V.bundle (j.restrOpen (Prod.fst ⁻¹' Iio (-(R + 1)))
      (isOpen_Iio.preimage continuous_fst)) _ :=
    ((SpincBundle.IsIso.of_isIdentification (S' := D.spinc) (S := D.spinc)
      ((sliceSpinors D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero).toMetricBundle.isIdentification_translate (R + 1))).trans
          (.of_isIdentification (V.cylinders.isIdentification_plus (.inl ())))).mono
      (fun p hp => by
        have h3 : p.1 < -(R + 1) := hp.2
        exact ⟨trivial, (V.cylinders.mem_source_map (.inl ()) _).2
          (show 0 < -1 * (p.1 + (R + 1)) by linarith)⟩) fun p hp => by
        have h3 : p.1 < -(R + 1) := hp.2
        show (Φ p.1, f p.2) = V.cylinders.map (.inl ()) (p.1 + (R + 1), p.2)
        rw [V.map_inl _ _ (by linarith), h0 _ h3.le]
        exact Prod.ext (by ring) rfl
  have h3 (t : ℝ) (y : D.Slice) : j.symm (Φ t, f y) = (t, y) :=
    j.left_inv (x := (t, y)) ⟨trivial, trivial⟩
  obtain ⟨F, θ, -, hF⟩ := (h2.agreesAlong_symm (Φ.contMDiff.prodMap f.contMDiff).contMDiffOn
    (Φ.symm.contMDiff.prodMap f.symm.contMDiff).contMDiffOn (by simp [j]) isOpen_Iio
      nonempty_Iio).exists_isFlat V.cylinders (SliceDatum.Line.const D hR).cylinders
        (by simp [j]) (by simp [j]) <| by
      rintro (k | k) ⟨t, y⟩ ht
      · have ht : t < 0 := by linarith [show 0 < -1 * t from ht]
        have h4 : V.start + t = Φ (-(R + 1) + t) := by
          rw [h0 _ (by linarith)]
          ring
        exact (congrArg j.symm ((V.map_inl t y ht).trans (congrArg (·, f y) h4))).trans
          ((h3 _ y).trans ((SliceDatum.Line.const D hR).map_inl t y ht).symm)
      · have ht : 0 < t := by linarith [show 0 < 1 * t from ht]
        have h4 : V.stop + t = Φ (R + 1 + t) := by
          rw [h1 _ (by linarith)]
          ring
        exact (congrArg j.symm ((V.map_inr t y ht).trans (congrArg (·, f y) h4))).trans
          ((h3 _ y).trans ((SliceDatum.Line.const D hR).map_inr t y ht).symm)
  exact ⟨F, θ, hF⟩

/-- The same isomorphism for later ends and other perturbations. -/
theorem exists_isFlat_change {Y' : Type} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {g : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'} {g' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'} {V : D.Line D' f f'}
    {V' : D.Line D' g g'} {F : V.bundle.Transport V'.bundle} {θ}
    (h : F.IsFlat V.cylinders V'.cylinders θ) (c : D.Change) (c' : D'.Change) :
    ∃ θ', F.IsFlat (V.change c c').ends (V'.change c c').ends θ' := by
  have h1 : F.IsFlat (V.cylinders.change c c') (V'.cylinders.change c c')
      (Sum.rec (fun _ => θ (.inl ())) fun _ => θ (.inr ())) := by
    refine ⟨h.posDef, ?_, h.eq_one, ?_, ?_, ?_⟩ <;> rintro (k | k)
    exacts [h.map_eq (.inl ()), h.map_eq (.inr ()), h.contMDiff (.inl ()), h.contMDiff (.inr ()),
      h.phase_eq (.inl ()), h.phase_eq (.inr ()), h.form_eq (.inl ()), h.form_eq (.inr ())]
  exact ⟨_, h1.late _⟩

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
