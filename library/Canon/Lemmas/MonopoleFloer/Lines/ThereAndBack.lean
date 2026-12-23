/-
Lines there and back between data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ConstantHomotopy
import Canon.Lemmas.MonopoleFloer.Lines.ConstantLine
import Canon.Lemmas.MonopoleFloer.Lines.HillJoints
import Canon.Lemmas.MonopoleFloer.Lines.HillLines
import Canon.Lemmas.MonopoleFloer.Lines.JointPath
import Canon.Lemmas.MonopoleFloer.Lines.ToItself
import Canon.Lemmas.MonopoleFloer.Lines.Weights

/-!
# There and back

A line from a datum to a second one and a line back are joined.  For perturbations with hills near
these data the continuation map of the joined line is, up to a sign and a homotopy, the inclusion of
the chains of a closed set of classes in those of a larger one.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.exists_areHomotopic_enlargement`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **There and back** between data with hills. -/
theorem Joint.exists_areHomotopic_enlargement [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {V : D.Line D' f f'} {V' : D'.Line D f' f} (J : V.Joint V') (hr : 21 ≤ J.radius)
    (hV : V.base = 0) (hV' : V'.base = 0) (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) :
    ∃ K : ℝ → ℝ, ∀ L, ∃ B B', V.bundle.IsFormRange V.core B ∧ V'.bundle.IsFormRange V'.core B' ∧
      ∃ R, ∀ {k : ℝ → ℝ} {K₀ K₁ : ℝ}, IsHillProfile k K₀ K₁ → R ≤ K₀ →
      ∀ {p σ p' σ'} (P : D.Push p σ k) (P' : D'.Push p' σ' k),
        ∀ᶠ n in atTop, ∀ {R₀ R₁ L' L₂ : ℝ} {A A₂ : Set (P.datum n).BlownUpClass}
          {A' : Set (P'.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
          (_ : P'.IsClosedRange R₁ L' A') (h₂ : P.IsClosedRange (K L) L₂ A₂)
          (d : (P.datum n).OrientationData) (_ : (P'.datum n).OrientationData)
          (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (0, 0)) (hA : A ⊆ A₂),
          let X := h.enlargement h₂ hA d
          let J' := J.change (P.change n A) (P'.change n A') (P.change n A₂)
          ∀ {g}, SpincBundle.Continuation.IsMapOf (N := h.counted d) (N' := X.datum) J'.line.ends
            (J'.equation hc (J'.weight 0 0)) (J'.forms B B') g →
              ∃ χ : ℤˣ, CountedDatum.AreHomotopic univ g (χ • X.map) := by
  have hR : (0 : ℝ) ≤ 0 := le_rfl
  have h00 (D : SliceDatum) : IsTame D.isLocalFrameOn D.field fun _ => (0, 0) :=
    isTame_zero_of_frame D.contMDiff_field D.field_ne_zero
  have hc₀ := h00 D
  obtain ⟨F, θ, hF⟩ := J.line.exists_isFlat hR
  set V₀ := SliceDatum.Line.const D hR
  obtain ⟨G, hG, hG0, hG1, h0, h1⟩ := hF.exists_isSmoothFamily
  obtain ⟨β, hβ, hβ1, hβr, hβe⟩ := exists_equation_const hR hc₀
  obtain ⟨K₁, hK₁⟩ := V₀.exists_keeps hf hf hc₀ hc₀ (V₀.hasBase_zero rfl) ha ha
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hG fun l x hx => hG1 l x (V₀.time_pos_iff.2 hx)
  obtain ⟨K₂, hK₂⟩ := exists_keepsJoints V V' hf hf hc₀ (h00 D') hc₀ (V.hasBase_zero hV)
    (V'.hasBase_zero hV') ha ha' ha (2 * J.radius + 5)
  obtain ⟨K₃, hK₃⟩ := exists_keeps_of_weight (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × D.Slice) hf ha hc₀
    hβ hβ1 hβr
  refine ⟨fun L => max (K₁ L) (max (K₂ L) (K₃ L)), fun L => ?_⟩
  obtain ⟨B₀, hB₀, R₁, hR₁⟩ := hK₁ L
  obtain ⟨B, B', hB, hB', R₂, hR₂⟩ := hK₂ L
  obtain ⟨R₃, hR₃⟩ := hK₃ L
  refine ⟨B, B', hB, hB', max R₁ (max R₂ R₃), fun {k K₀ K₁'} hk hK p σ p' σ' P P' => ?_⟩
  obtain ⟨hK₁', hK₂₃⟩ := max_le_iff.1 hK
  obtain ⟨hK₂', hK₃'⟩ := max_le_iff.1 hK₂₃
  filter_upwards [hR₁ hk hK₁' P P, hR₂ hk hK₂' P P' P, hR₃ hk hK₃' P] with n h₁ h₂ h₃
  intro R₀ R₁' L' L₂ A A₂ A' h h' h'' d d' hc hA X J' g hg
  have hK := max_le_iff.1 (le_refl (max (K₁ L) (max (K₂ L) (K₃ L))))
  have hL₁ := h''.mono hK.1
  have hL₂ := h''.mono ((le_max_left _ _).trans hK.2)
  have hL₃ := h''.mono ((le_max_right _ _).trans hK.2)
  obtain ⟨θ', hF'⟩ := exists_isFlat_change (V := J.line) (V' := V₀) hF
    (P.change n A) (P.change n A₂)
  set V₁ := V₀.change (P.change n A) (P.change n A₂)
  have hFK : F.map '' J.line.core ⊆ V₀.core :=
    image_subset_core (V := J.line) (V₀ := V₀) hF
  obtain ⟨χ, m, hm, hgm⟩ := KeepsJoints.exists_areHomotopic_of_metric (N := h.counted d)
    (N' := h'.counted d') (N'' := X.datum) (V₀ := V₁) J' hr (h₂ h h' hL₂ d d' d) hV hV' rfl hB hB'
    hFK hF' hG hG0 (fun l x hx => hG1 l x (V₀.time_pos_iff.2 hx)) h0 h1 hB₀
    (fun l hl η hη => h₁ h hL₁ d d η hη l hl) hg
  let W : D.spinc.Continuation (h.counted d) (h.counted d) :=
    (V₀.change (P.change n A) (P.change n A)).ends
  have hW : W.enlarge X = V₁.ends := V₀.ends_change _ _
  have hj : SpincBundle.Cobordism.IsCylinder W fun _ => OpenPartialHomeomorph.refl (ℝ × D.Slice) :=
    isCylinder_const hR (P.change n A)
  have hQ : SpincBundle.Ends.equation V₁.ends 1 = hj.equation hc₀ β :=
    hβe (P.change n A) (P.change n A₂) rfl
  have hQ' : V₁.equation (G 1) = hj.equation hc₀ β :=
    (congrArg V₁.equation h1).trans ((V₁.equation_of_base_eq_zero rfl 1).trans hQ)
  have hm' : (W.enlarge X).IsMapOf (hj.equation hc₀ β) B₀ m := by
    rw [hW, ← hQ]
    exact hm
  have hk₁ (η) (hη : η ∈ B₀) :
      (W.enlarge X).Keeps univ ((hj.equation hc₀ β).add fun _ => (2 : ℝ) • η) := by
    rw [hW, ← hQ']
    exact h₁ h hL₁ d d η hη 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨χ', hχ'⟩ := hj.exists_map_eq X
  exact hgm.exists_smul (hj.areHomotopic hc₀ (C := univ) (by simp) hf hβ hβ1 hβr hB₀
    (h₃ h hL₃ hA d hj) hk₁ zero_lt_one ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩ hm'
    hχ')

end FurtherProofs.MonopoleKnot.SliceDatum.Line
