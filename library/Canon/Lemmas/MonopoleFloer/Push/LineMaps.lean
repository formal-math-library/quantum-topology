/-
The maps of lines between data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Complex.AllDegrees
import Canon.Lemmas.MonopoleFloer.Complex.Shift
import Canon.Lemmas.MonopoleFloer.Lines.Composite
import Canon.Lemmas.MonopoleFloer.Lines.Joints
import Canon.Lemmas.MonopoleFloer.Lines.LineMaps
import Canon.Lemmas.MonopoleFloer.Lines.ThereAndBack
import Canon.Lemmas.MonopoleFloer.Push.Graded

/-!
# The maps of lines between data with hills

Two data for one torsion class are joined by lines, there and back.  The complexes of regular data
with hills near them have the continuation maps of these lines.  There and back they are the
inclusions of larger and larger complexes, up to homotopy.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_lineMaps`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace MonopoleFloer

open Finsupp

/-- A map that changes the degrees induces on the homology the same map as one that keeps them.
Then both are zero there. -/
private theorem mem_range_of_ne_zero {G G' : Type*} {deg : G → ℤ} {deg' : G' → ℤ}
    {δ : Module.End ℤ (G →₀ ℤ)} {δ' : Module.End ℤ (G' →₀ ℤ)} (hδ : HasDegree deg deg (-1) δ)
    (hδ' : HasDegree deg' deg' (-1) δ') {f g : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
    (hf : HasDegree deg deg' 0 f) {k : ℤ} (hg : HasDegree deg deg' k g) (hk : k ≠ 0)
    (h : ∀ x, δ x = 0 → g x - f x ∈ LinearMap.range δ') {x : G →₀ ℤ} (hx : δ x = 0) :
    f x ∈ LinearMap.range δ' := by
  classical
  rw [← sum_filter deg x, map_sum]
  refine sum_mem fun d _ => ?_
  set y := x.filter fun y => deg y = d
  obtain ⟨z, hz⟩ := h y (by rw [hδ.map_filter, hx, filter_zero])
  have hy (a) (ha : y a ≠ 0) : deg a = d := by_contra fun h => ha (filter_apply_neg _ _ h)
  have h1 := hδ'.map_filter z (d + 1)
  have h2 := hg.map_filter y (d - k)
  have h3 := hf.map_filter y d
  rw [(filter_eq_zero_iff _ _).2 fun a ha => by_contra fun h => by have := hy a h; omega, map_zero,
    sub_add_cancel] at h2
  rw [(filter_eq_self_iff _ _).2 hy, add_zero] at h3
  rw [add_neg_cancel_right, hz, filter_sub, ← h2, ← h3, zero_sub] at h1
  exact neg_mem_iff.1 ⟨_, h1⟩

private theorem hasDegree_shift {G G' : Type*} {deg : G → ℤ} {deg' : G' → ℤ}
    {f : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)} {m : ℤ} (h : HasDegree deg (fun y => deg' y + m) 0 f) (c : ℤ) :
    HasDegree (fun x => deg x + c) deg' (-m - c) f := fun x =>
  supported_mono (fun y (hy : deg' y + m = deg x + 0) =>
    show deg' y = deg x + c + (-m - c) by omega) (h x)

private theorem hasDegree_lmapDomain {G G' : Type*} {deg : G → ℤ} {deg' : G' → ℤ} {i : G → G'}
    (h : ∀ x, deg' (i x) = deg x) : HasDegree deg deg' 0 (lmapDomain ℤ ℤ i) := fun x => by
  rw [lmapDomain_apply, mapDomain_single]
  exact single_mem_supported ℤ _ ((h x).trans (add_zero _).symm)

/-- Maps there and back which are the identity on the homology up to signs can be chosen such that
they keep the degrees and the signs are one. -/
private theorem exists_hasDegree_zero {G G₁ G₂ G₃ : Type*} {deg : G → ℤ} {deg₁ : G₁ → ℤ}
    {deg₂ : G₂ → ℤ} {deg₃ : G₃ → ℤ} {δ : Module.End ℤ (G →₀ ℤ)} {δ₁ : Module.End ℤ (G₁ →₀ ℤ)}
    {δ₂ : Module.End ℤ (G₂ →₀ ℤ)} {δ₃ : Module.End ℤ (G₃ →₀ ℤ)} (hδ : HasDegree deg deg (-1) δ)
    (hδ₁ : HasDegree deg₁ deg₁ (-1) δ₁) (hδ₂ : HasDegree deg₂ deg₂ (-1) δ₂)
    (hδ₃ : HasDegree deg₃ deg₃ (-1) δ₃) {f : (G →₀ ℤ) →ₗ[ℤ] (G₁ →₀ ℤ)}
    {g : (G₁ →₀ ℤ) →ₗ[ℤ] (G₂ →₀ ℤ)} {f' : (G₂ →₀ ℤ) →ₗ[ℤ] (G₃ →₀ ℤ)}
    {i : (G →₀ ℤ) →ₗ[ℤ] (G₂ →₀ ℤ)} {j : (G₁ →₀ ℤ) →ₗ[ℤ] (G₃ →₀ ℤ)} {k : ℤ}
    (hf : HasDegree deg deg₁ 0 f) (hg : HasDegree deg₁ deg₂ k g) (hf' : HasDegree deg₂ deg₃ 0 f')
    (hi : HasDegree deg deg₂ 0 i) (hj : HasDegree deg₁ deg₃ 0 j) (hfδ : ∀ x, f (δ x) = δ₁ (f x))
    (hgδ : ∀ x, g (δ₁ x) = δ₂ (g x)) (hfδ' : ∀ x, f' (δ₂ x) = δ₃ (f' x)) {χ χ' : ℤˣ}
    (h : ∀ x, δ x = 0 → χ • g (f x) - i x ∈ LinearMap.range δ₂)
    (h' : ∀ x, δ₁ x = 0 → χ' • f' (g x) - j x ∈ LinearMap.range δ₃) :
    ∃ (g : (G₁ →₀ ℤ) →ₗ[ℤ] (G₂ →₀ ℤ)) (f' : (G₂ →₀ ℤ) →ₗ[ℤ] (G₃ →₀ ℤ)),
      HasDegree deg₁ deg₂ 0 g ∧ (∀ x, g (δ₁ x) = δ₂ (g x)) ∧
      (∀ x, δ x = 0 → g (f x) - i x ∈ LinearMap.range δ₂ ∧
        f' (i x) - j (f x) ∈ LinearMap.range δ₃) ∧
      ∀ x, δ₁ x = 0 → f' (g x) - j x ∈ LinearMap.range δ₃ := by
  have h1 (x) (hx : δ x = 0) : δ₁ (f x) = 0 := by rw [← hfδ, hx, map_zero]
  obtain rfl | hk := eq_or_ne k 0
  · have h2 (x) (hx : δ₁ x = 0) : ((χ * χ') • f') ((χ • g) x) - j x ∈ LinearMap.range δ₃ := by
      have h3 : ((χ * χ') • f') ((χ • g) x) = χ' • f' (g x) := by
        rcases Int.units_eq_one_or χ with rfl | rfl <;> simp
      exact h3 ▸ h' x hx
    refine ⟨χ • g, (χ * χ') • f', fun x => Submodule.smul_mem _ (χ : ℤ) (hg x), fun x => ?_,
      fun x hx => ⟨h x hx, ?_⟩, h2⟩
    · simp [Units.smul_def, hgδ]
    · obtain ⟨y, hy⟩ := h x hx
      have h3 : i x = (χ • g) (f x) - δ₂ y := by
        rw [hy]
        exact (sub_sub_cancel _ _).symm
      have h4 : ((χ * χ') • f') (δ₂ y) = δ₃ (((χ * χ') • f') y) := by simp [Units.smul_def, hfδ']
      rw [h3, map_sub, h4, sub_right_comm]
      exact sub_mem (h2 _ (h1 x hx)) (LinearMap.mem_range_self _ _)
  · have h2 (x) := mem_range_of_ne_zero hδ hδ₂ hi (g := χ • g ∘ₗ f) (k := k) (fun x =>
      Submodule.smul_mem _ (χ : ℤ) (hg.apply_mem (fun y (hy : deg₁ y = deg x + 0) z hz =>
        show deg₂ z = deg x + k by omega) (hf x))) hk h (x := x)
    have h3 (x) := mem_range_of_ne_zero hδ₁ hδ₃ hj (g := χ' • f' ∘ₗ g) (k := k) (fun x =>
      Submodule.smul_mem _ (χ' : ℤ) (hf'.apply_mem (fun y (hy : deg₂ y = deg₁ x + k) z hz =>
        show deg₃ z = deg₁ x + k by omega) (hg x))) hk h' (x := x)
    exact ⟨0, 0, fun _ => zero_mem _, fun _ => (map_zero _).symm, fun x hx =>
      ⟨by simpa using h2 x hx, by simpa using h3 _ (h1 x hx)⟩, fun x hx => by simpa using h3 x hx⟩

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsMapOf)

/-- Homotopic maps differ by boundaries on cycles. -/
private theorem CountedDatum.AreHomotopic.sub_mem_range {N N' : CountedDatum}
    {E : Set (N.CriticalClass × N'.CriticalClass)}
    {f g : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}
    (h : AreHomotopic E f g) {x : N.CriticalClass →₀ ℤ} (hx : N.differential x = 0) :
    g x - f x ∈ LinearMap.range N'.differential := by
  obtain ⟨H, h1, -⟩ := h
  have h2 := LinearMap.congr_fun h1 x
  exact ⟨H x, by simpa [hx] using h2.symm⟩

namespace SliceDatum

private theorem isTame_zero (D : SliceDatum) : IsTame D.isLocalFrameOn D.field fun _ => (0, 0) :=
  isTame_zero_of_frame D.contMDiff_field D.field_ne_zero

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section There

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **There and back** the maps of lines between data with hills are the inclusion on the homology,
up to a sign. -/
private theorem exists_isInverse {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'} {V' : D'.Line D f' f} (hV : V.base = 0)
    (hV' : V'.base = 0) (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) :
    ∃ K : ℝ → ℝ, ∀ L, ∃ B B', V.bundle.IsFormRange V.core B ∧ V'.bundle.IsFormRange V'.core B' ∧
      ∃ R, ∀ {k : ℝ → ℝ} {K₀ K₁ : ℝ}, IsHillProfile k K₀ K₁ → R ≤ K₀ →
      ∀ {p σ p' σ'} (P : D.Push p σ k) (P' : D'.Push p' σ' k),
        ∀ᶠ n in atTop, ∀ {R₀ R₁ L' L₂ : ℝ} {A A₂ : Set (P.datum n).BlownUpClass}
          {A' : Set (P'.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
          (h' : P'.IsClosedRange R₁ L' A') (h₂ : P.IsClosedRange (K L) L₂ A₂)
          (d : (P.datum n).OrientationData) (d' : (P'.datum n).OrientationData) (hA : A ⊆ A₂),
          let W := V.change (P.change n A) (P'.change n A')
          let W' := V'.change (P'.change n A') (P.change n A₂)
          ∀ {F G}, IsMapOf (N := h.counted d) (N' := h'.counted d') W.ends (W.equation 1)
              {η | (2 : ℝ) • η ∈ B} F →
            let X := h.enlargement h₂ hA d
            IsMapOf (N := h'.counted d') (N' := X.datum) W'.ends (W'.equation 1)
              {η | (2 : ℝ) • η ∈ B'} G →
            ∃ χ : ℤˣ, ∀ x, (h.counted d).differential x = 0 →
              χ • G (F x) - X.map x ∈ LinearMap.range X.datum.differential := by
  have hc := isTame_zero D'
  obtain ⟨K, hK⟩ := Line.exists_keepsJoints V V' hf hf (isTame_zero D) hc (isTame_zero D)
    (V.hasBase_zero hV) (V'.hasBase_zero hV') ha ha' ha 42
  obtain ⟨J, hJ⟩ := Line.exists_joint V V' (r := 21) (by norm_num)
  obtain ⟨K', hK'⟩ := J.exists_areHomotopic_enlargement hJ.ge hV hV' hf ha ha'
  refine ⟨fun L => max (K L) (K' L), fun L => ?_⟩
  obtain ⟨B, B', hB, hB', R, hR⟩ := hK L
  obtain ⟨B₁, B₁', hB₁, hB₁', R₁, hR₁⟩ := hK' L
  refine ⟨B ∩ B₁, B' ∩ B₁', hB.inter hB₁, hB'.inter hB₁', max R R₁,
    fun {k K₀ K₁} hk hl _ _ _ _ P P' => ?_⟩
  filter_upwards [hR hk ((le_max_left _ _).trans hl) P P' P,
    hR₁ hk ((le_max_right _ _).trans hl) P P'] with n h1 h2 R₀ R₂ L' L₂ A A₂ A' h h' h₂ d d' hA W W'
      F G hF X hG
  have h3 := h1 h h' (h₂.mono (le_max_left _ _)) d d' d
  have hs (J : W.Joint W') {η : ℝ × Y → PairSpace} (hη : η ∈ J.forms (B ∩ B₁) (B' ∩ B₁')) :
      η ∈ J.forms B B' ∧ η ∈ J.forms B₁ B₁' := by
    obtain ⟨h4, ⟨ζ, hζ, h5⟩, ζ', hζ', h6⟩ := hη
    exact ⟨⟨h4, ⟨ζ, hζ.1, h5⟩, ζ', hζ'.1, h6⟩, h4, ⟨ζ, hζ.2, h5⟩, ζ', hζ'.2, h6⟩
  have h4 : Line.KeepsJoints (N := h.counted d) (N' := h'.counted d') (N'' := X.datum) W W' univ hc
      (B ∩ B₁) (B' ∩ B₁') 21 42 := fun J hJ a ha s hs' η hη => h3 J hJ a ha s hs' η (hs J hη).1
  let J' : W.Joint W' := J.change (P.change n A) (P'.change n A') (P.change n A₂)
  have h5 := hB.inter hB₁
  have h6 := hB'.inter hB₁'
  obtain ⟨g, hg⟩ := h4.exists_isMapOf h5 h6 J' hJ.ge (a := 0) (s := 0) (by simp) (.inl rfl)
  obtain ⟨χ, hχ⟩ := h4.areHomotopic_comp le_rfl h5 h6 J' hJ.ge hF hG hg
  obtain ⟨χ', hχ'⟩ := h2 h h' (h₂.mono (le_max_right _ _)) d d' hc hA
    (hg.mono fun η hη => (hs J' hη).2)
  refine ⟨χ' * χ, fun x hx => ?_⟩
  have h7 := sub_mem (hχ.sub_mem_range hx) (show (χ' • X.map) x - g x ∈
    LinearMap.range X.datum.differential from hχ'.sub_mem_range hx)
  rw [sub_sub_sub_cancel_right] at h7
  have h8 : (χ' * χ) • G (F x) - X.map x =
      (χ' : ℤ) • ((χ • G ∘ₗ F) x - (χ' • X.map) x) := by
    rcases Int.units_eq_one_or χ' with rfl | rfl <;> simp [sub_eq_add_neg]
  rw [h8]
  exact Submodule.smul_mem _ _ h7

/-- **The maps of lines there and back** between data with hills. -/
private theorem exists_maps {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'} {V' : D'.Line D f' f} (hV : V.base = 0)
    (hV' : V'.base = 0) (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) :
    ∃ K : ℝ → ℝ, ∀ L L₁ L₂ L₃ : ℝ, K L ≤ L₁ → K L₁ ≤ L₂ → K L₂ ≤ L₃ → ∃ R, ∀ {k K₀ K₁},
      IsHillProfile k K₀ K₁ → R ≤ K₀ → ∀ {p σ p' σ'} (P : D.Push p σ k) (P' : D'.Push p' σ' k),
        ∀ᶠ n in atTop, ∀ {R₀ : ℝ} {A A₂ : Set (P.datum n).BlownUpClass}
          {A₁ A₃ : Set (P'.datum n).BlownUpClass} (a : P.IsClosedRange R₀ L A)
          (a₁ : P'.IsClosedRange (K L) L₁ A₁) (a₂ : P.IsClosedRange (K L₁) L₂ A₂)
          (a₃ : P'.IsClosedRange (K L₂) L₃ A₃) (hA : A ⊆ A₂) (hA' : A₁ ⊆ A₃)
          (d : (P.datum n).OrientationData) (d' : (P'.datum n).OrientationData),
          let X := a.enlargement a₂ hA d
          let X' := a₁.enlargement a₃ hA' d'
          ∃ F G F', (∃ Q B, IsMapOf (N := a.counted d) (N' := a₁.counted d')
              (V.change (P.change n A) (P'.change n A₁)).ends Q B F) ∧
            (∃ Q B, IsMapOf (N := a₁.counted d') (N' := X.datum)
              (V'.change (P'.change n A₁) (P.change n A₂)).ends Q B G) ∧
            (∃ Q B, IsMapOf (N := X.datum) (N' := X'.datum)
              (V.change (P.change n A₂) (P'.change n A₃)).ends Q B F') ∧
            ∃ χ χ' : ℤˣ, (∀ x, (a.counted d).differential x = 0 →
                χ • G (F x) - X.map x ∈ LinearMap.range X.datum.differential) ∧
              ∀ x, (a₁.counted d').differential x = 0 →
                χ' • F' (G x) - X'.map x ∈ LinearMap.range X'.datum.differential := by
  have hZ := isCompact_singleton (x := (0 : ℝ))
  obtain ⟨K₁, h1⟩ := V.exists_keeps hf hf' (isTame_zero D) (isTame_zero D') (V.hasBase_zero hV) ha
    ha' hZ (MetricFrame.isSmoothFamily_const 1) fun _ _ _ => rfl
  obtain ⟨K₂, h2⟩ := V'.exists_keeps hf' hf (isTame_zero D') (isTame_zero D) (V'.hasBase_zero hV')
    ha' ha hZ (MetricFrame.isSmoothFamily_const 1) fun _ _ _ => rfl
  obtain ⟨K₃, h3⟩ := exists_isInverse hV hV' hf ha ha'
  obtain ⟨K₄, h4⟩ := exists_isInverse hV' hV hf' ha' ha
  choose K hK using fun L => (Set.toFinite {L, K₁ L, K₂ L, K₃ L, K₄ L}).bddAbove
  simp only [upperBounds_insert, mem_inter_iff, mem_Ici, upperBounds_singleton] at hK
  refine ⟨K, fun L L₁ L₂ L₃ hL hL₁ hL₂ => ?_⟩
  obtain ⟨B₁, hB₁, R₁, h1'⟩ := h1 L
  obtain ⟨B₂, hB₂, R₂, h2⟩ := h2 L₁
  obtain ⟨B₅, hB₅, R₅, h5⟩ := h1 L₂
  obtain ⟨B₃, B₃', hB₃, hB₃', R₃, h3⟩ := h3 L
  obtain ⟨B₄', B₄, hB₄', hB₄, R₄, h4⟩ := h4 L₁
  obtain ⟨R, hR⟩ := (Set.toFinite {R₁, R₂, R₃, R₄, R₅}).bddAbove
  simp only [upperBounds_insert, mem_inter_iff, mem_Ici, upperBounds_singleton] at hR
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR
  refine ⟨R, fun {k K₀ K₁} hk hl _ _ _ _ P P' => ?_⟩
  filter_upwards [h1' hk (r1.trans hl) P P', h2 hk (r2.trans hl) P' P, h3 hk (r3.trans hl) P P',
    h4 hk (r4.trans hl) P' P, h5 hk (r5.trans hl) P P'] with n h1 h2 h3 h4 h5 R₀ A A₂ A₁ A₃ a a₁ a₂
      a₃ hA hA' d d'
  -- the maps of the lines
  have a₁' := a₁.mono (hK L).2.1
  have a₂' := a₂.mono (hK L₁).2.2.1
  have a₃' := a₃.mono (hK L₂).2.1
  obtain ⟨F, hF⟩ := Line.exists_isMapOf (hB₁.inter hB₃) fun η hη => h1 a a₁' d d' η hη.1 0 rfl
  obtain ⟨G, hG⟩ := Line.exists_isMapOf (hB₂.inter (hB₃'.inter hB₄')) fun η hη =>
    h2 a₁ a₂' d' d η hη.1 0 rfl
  obtain ⟨F', hF'⟩ := Line.exists_isMapOf (hB₅.inter hB₄) fun η hη => h5 a₂ a₃' d d' η hη.1 0 rfl
  -- there and back
  obtain ⟨χ, hχ⟩ := h3 a a₁ (a₂.mono ((hK L).2.2.2.1.trans (hL.trans (hK L₁).1))) d d' hA
    (hF.mono fun η hη => hη.2) (hG.mono fun η hη => hη.2.1)
  obtain ⟨χ', hχ'⟩ := h4 a₁ a₂ (a₃.mono ((hK L₁).2.2.2.2.trans (hL₁.trans (hK L₂).1))) d' d hA'
    (hG.mono fun η hη => hη.2.2) (hF'.mono fun η hη => hη.2)
  exact ⟨F, G, F', ⟨_, _, hF⟩, ⟨_, _, hG⟩, ⟨_, _, hF'⟩, χ, χ', hχ, hχ'⟩

/-- **The degree of the maps** of a line between data with hills. -/
private theorem exists_hasDegree' {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f')
    (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field) : ∃ m : ℤ,
      ∀ {q q'} (hq : IsTame D.isLocalFrameOn D.field q) (hq' : IsTame D'.isLocalFrameOn D'.field q')
        {k : ℝ → ℝ} {p σ p' σ'} {P : (D.perturb hq).Push p σ k} {P' : (D'.perturb hq').Push p' σ' k}
        {n : ℕ} {R R' L L' : ℝ} {A : Set (P.datum n).BlownUpClass}
        {A' : Set (P'.datum n).BlownUpClass} (a : P.IsClosedRange R L A)
        (a' : P'.IsClosedRange R' L' A') {d d' Q B F},
        IsMapOf (N := a.counted d) (N' := a'.counted d')
          ((V.change ⟨q, hq, D.allowed, D.gaugeField_mem⟩
            ⟨q', hq', D'.allowed, D'.gaugeField_mem⟩).change (P.change n A) (P'.change n A')).ends
              Q B F →
        MonopoleFloer.HasDegree (fun x : (a.counted d).CriticalClass => (P.datum n).degree x.1)
          (fun x : (a'.counted d').CriticalClass => (P'.datum n).degree x.1 + m) 0 F := by
  obtain ⟨m, hm⟩ := V.exists_hasDegree hf hf'
  refine ⟨m, ?_⟩
  intro q q' hq hq' k p σ p' σ' P P' n R R' L L' A A' a a' d d' Q B F hF
  have h1 := hm (c := ⟨_, (P.datum n).isTame, ((P.datum n).restrict A).allowed,
    ((P.datum n).restrict A).gaugeField_mem⟩) (c' := ⟨_, (P'.datum n).isTame,
    ((P'.datum n).restrict A').allowed, ((P'.datum n).restrict A').gaugeField_mem⟩)
    (h := (a.counted d).isRegular) (h' := (a'.counted d').isRegular) (d := d) (d' := d') hF
  exact h1

end There

/-- The classes of the datum of a closed set are the classes in it. -/
private theorem Push.IsClosedRange.classes_eq {D : SliceDatum} {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k} {R L : ℝ} {n : ℕ}
    {A : Set (P.datum n).BlownUpClass} (h : P.IsClosedRange R L A) :
    {a : (P.datum n).BlownUpClass | ∃ x ∈ (P.change n A).datum.allowed,
      a.IsRepresentedBy _ _ _ (blowUp D.frame x)} = A :=
  ext fun _ => exists_isRepresentedBy_iff (D := P.datum n) fun x hx =>
    let ⟨c, hc, hr⟩ := (h.isRange x).2 hx
    ⟨c, hc, (half_pos (P.isPush.pos n)).trans_le hr⟩

variable {D : SliceDatum}

/-- **The maps of lines** between data with hills. -/
theorem exists_lineMaps {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : D.IsOver o s f) (h' : D'.IsOver o s f') (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field) : ∃ c : ℤ, ∀ {q q'}
    (hq : IsTame D.isLocalFrameOn D.field q) (hq' : IsTame D'.isLocalFrameOn D'.field q'),
    IsAdmissiblePerturbation D.isLocalFrameOn D.field q →
    IsAdmissiblePerturbation D'.isLocalFrameOn D'.field q' → ∃ K : ℝ → ℝ, ∀ L L₁ L₂ L₃ : ℝ,
    K L ≤ L₁ → K L₁ ≤ L₂ → K L₂ ≤ L₃ → ∃ R, ∀ k,
      (D.perturb hq).IsHillFor R k → (D'.perturb hq').IsHillFor R k →
      ∀ {p σ p' σ'} (P : (D.perturb hq).Push p σ k) (P' : (D'.perturb hq').Push p' σ' k)
        (d : ∀ n, (P.datum n).OrientationData) (d' : ∀ n, (P'.datum n).OrientationData),
        ∀ᶠ n in atTop, ∀ (R₀ : ℝ) (A A₂ : Set (P.datum n).BlownUpClass)
          (A₁ A₃ : Set (P'.datum n).BlownUpClass) (hA : A ⊆ A₂) (hA' : A₁ ⊆ A₃),
          P.IsClosedRange R₀ L A → P'.IsClosedRange (K L) L₁ A₁ → P.IsClosedRange (K L₁) L₂ A₂ →
          P'.IsClosedRange (K L₂) L₃ A₃ →
          let i := Finsupp.lmapDomain ℤ ℤ (inclusion hA)
          let j := Finsupp.lmapDomain ℤ ℤ (inclusion hA')
          let δ := P.differential (d n) A
          let δ₁ := P'.differential (d' n) A₁
          let δ₃ := P'.differential (d' n) A₃
          ∃ (F : (A →₀ ℤ) →ₗ[ℤ] (A₁ →₀ ℤ)) (G : (A₁ →₀ ℤ) →ₗ[ℤ] (A₂ →₀ ℤ))
            (F' : (A₂ →₀ ℤ) →ₗ[ℤ] (A₃ →₀ ℤ)),
            MonopoleFloer.HasDegree (fun x : A => (P.datum n).degree x)
              (fun x : A₁ => (P'.datum n).degree x + c) 0 F ∧
            MonopoleFloer.HasDegree (fun x : A₁ => (P'.datum n).degree x + c)
              (fun x : A₂ => (P.datum n).degree x) 0 G ∧
            (∀ x, F (δ x) = δ₁ (F x)) ∧ (∀ x, G (δ₁ x) = P.differential (d n) A₂ (G x)) ∧
            (∃ H, F ∘ₗ P.action (d n) A - P'.action (d' n) A₁ ∘ₗ F = δ₁ ∘ₗ H + H ∘ₗ δ) ∧
            (∀ x, δ x = 0 → G (F x) - i x ∈ LinearMap.range (P.differential (d n) A₂) ∧
              F' (i x) - j (F x) ∈ LinearMap.range δ₃) ∧
            ∀ x, δ₁ x = 0 → F' (G x) - j x ∈ LinearMap.range δ₃ := by
  borelize Y
  have : CompactSpace Y := f.toHomeomorph.compactSpace
  have : T2Space Y := f.toHomeomorph.t2Space
  obtain ⟨V, hV⟩ := Line.exists_line h h'
  obtain ⟨V', hV'⟩ := Line.exists_line h' h
  obtain ⟨c, hc⟩ := exists_hasDegree' V hf hf'
  obtain ⟨m, hm⟩ := exists_hasDegree' V' hf' hf
  refine ⟨c, fun {q q'} hq hq' ha ha' => ?_⟩
  let C : D.Change := ⟨q, hq, D.allowed, D.gaugeField_mem⟩
  let C' : D'.Change := ⟨q', hq', D'.allowed, D'.gaugeField_mem⟩
  let W : (D.perturb hq).Line (D'.perturb hq') f f' := V.change C C'
  let W' : (D'.perturb hq').Line (D.perturb hq) f' f := V'.change C' C
  obtain ⟨K, hK⟩ := exists_maps (V := W) (V' := W') hV hV' hf hf' ha ha'
  refine ⟨K, fun L L₁ L₂ L₃ hL hL₁ hL₂ => ?_⟩
  obtain ⟨R, hR⟩ := hK L L₁ L₂ L₃ hL hL₁ hL₂
  refine ⟨R, fun k hk _ _ _ _ _ P P' d d' => ?_⟩
  obtain ⟨K₀, K₁, hl, -, hk⟩ := hk.exists_isHillProfile
  filter_upwards [hR hk hl P P'] with n hn R₀ A A₂ A₁ A₃ hA hA' a a₁ a₂ a₃
  have b := hA
  have b' := hA'
  obtain ⟨F, G, F', ⟨Q, B, hF⟩, ⟨Q', B', hG⟩, ⟨Q₁, B₁, hF'⟩, χ, χ', hχ, hχ'⟩ :=
    hn a a₁ a₂ a₃ b b' (d n) (d' n)
  have f0 := hc hq hq' a a₁ hF
  have f1 := hm hq' hq a₁ a₂ hG
  have f2 := hc hq hq' a₂ a₃ hF'
  have c0 := hF.map_differential (by simp)
  have c1 := hG.map_differential (by simp)
  have c2 := hF'.map_differential (by simp)
  have g := (a.isGradedComplex hf (d n)).hasDegree_differential
  have g₁ := (a₁.isGradedComplex hf' (d' n)).hasDegree_differential.add_const c
  have g₂ := (a₂.isGradedComplex hf (d n)).hasDegree_differential
  have g₃ := (a₃.isGradedComplex hf' (d' n)).hasDegree_differential.add_const c
  revert hA hA'
  rw [← a.classes_eq] at g ⊢
  rw [← a₁.classes_eq] at g₁ ⊢
  rw [← a₂.classes_eq] at g₂ ⊢
  rw [← a₃.classes_eq] at g₃ ⊢
  intro hA hA'
  obtain ⟨G', F'', e1, e2, e3, e4⟩ := exists_hasDegree_zero g g₁ g₂ g₃ f0 (hasDegree_shift f1 c) f2
    (hasDegree_lmapDomain (i := inclusion hA) fun _ => rfl)
    (hasDegree_lmapDomain (i := inclusion hA') fun _ => rfl) c0 c1 c2 hχ hχ'
  exact ⟨F, G', F'', f0, e1, c0, e2, Line.exists_action_sub_eq hF (P.cut n) (P'.cut n), e3, e4⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
