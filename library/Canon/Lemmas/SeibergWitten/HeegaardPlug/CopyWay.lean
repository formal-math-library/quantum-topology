/-
The way from a static field through moved copies to a static field.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FamilyImages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MetricWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.DeRhamHomotopy.Core

/-!
# The way through copies

An isotopy slides a static field, then a full turn of a handle carries it to copies of itself, and
another isotopy slides it on. If the frame changes at the right times, nothing changes near the
lines that lead a point to the handle, except by the two slides. The moved fields in the frame of
the static field form another way with the same ends, and a square of fields joins the two ways.

## Main definition

* `SeibergWitten.HeegaardPlug.IsCopyWay`: the square.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariantFamily.exists_isCopyWay`: **the square exists.**
-/

open Filter HeegaardFloer Manifold Matrix Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- **The way through copies.** The fields `K (u, 0)` begin with the field `G`. From `0` to `1` the
frame changes, but not near `L`. From `1` to `2` the isotopy `Θ` moves the field. From `2` to `3`
the frame changes, but not near the moved set, and from `3` to `4` the fields are copies, by the
isotopy `Φ`. From `4` to `5` the isotopy `Θ'` moves the field in the frame of `G`. The fields
`K (u, 1)` lead to the same field, in the frame of `G`. -/
structure IsCopyWay (G : ExactField o) (L : Set M) (Φ Θ Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (K : ℝ × ℝ → ExactField o) : Prop where
  isIsotopy (Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (h : Ψ = Φ ∨ Ψ = Θ ∨ Ψ = Θ') :
    IsCompactlySupportedIsotopy (𝓡 3) Ψ
  start (v : ℝ) : (K (0, v)).frame = G.frame ∧ (K (0, v)).field = G.field
  finish (v : ℝ) : (K (6, v)).frame = G.frame ∧ (K (6, v)).field = (K (5, 0)).field
  posDef (p : ℝ × ℝ) (x : M) : (frameMatrix G.isFrame (K p).frame x).PosDef
  frame_middle (u : ℝ) : (K (u, 1)).frame = G.frame
  form_first (u : ℝ) (hu : u ≤ 1) : (K (u, 0)).form = (K (0, 0)).form
  eventually_frame_first : ∀ᶠ z in 𝓝ˢ L, ∀ u ≤ 1, ∀ k, (K (u, 0)).frame k z = G.frame k z
  frame_slide (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2) : (K (u, 0)).frame = (K (1, 0)).frame
  form_slide (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2) :
    pullback (𝓡 3) (𝓡 3) (Θ (u - 1)) (K (u, 0)).form = (K (1, 0)).form
  form_third (u : ℝ) (hu : u ∈ Icc (2 : ℝ) 3) : (K (u, 0)).form = (K (2, 0)).form
  eventually_frame_third : ∀ᶠ z in 𝓝ˢ (Θ 1 '' L), ∀ u ∈ Icc (2 : ℝ) 3, ∀ k,
    (K (u, 0)).frame k z = (K (2, 0)).frame k z
  isCopy (u : ℝ) (hu : u ∈ Icc (3 : ℝ) 4) : (K (4, 0)).IsCopy (K (u, 0)) (Φ (4 - u))
  frame_slide' (u : ℝ) (hu : 4 ≤ u) : (K (u, 0)).frame = G.frame
  form_slide' (u : ℝ) (hu : u ∈ Icc (4 : ℝ) 5) :
    pullback (𝓡 3) (𝓡 3) (Θ' (u - 4)) (K (u, 0)).form = (K (4, 0)).form
  form_last (u : ℝ) (hu : 5 ≤ u) : (K (u, 0)).form = (K (5, 0)).form

/-- A carried frame has the lengths of the frame itself, where two maps only turn the space. -/
theorem hasSameLengths_of_turned {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) (hf : IsPositiveFrame o f) {Φ : M → M} {W W' : M → M}
    (hΦ : MDifferentiable (𝓡 3) (𝓡 3) Φ) (hW : MDifferentiable (𝓡 3) (𝓡 3) W)
    (hΦW : Φ ∘ W = W') (hfe : ∀ y k, mfderiv (𝓡 3) (𝓡 3) Φ y (e k y) = f k (Φ y)) {w : M}
    {R R' : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1) (hR' : R' * R'ᵀ = 1)
    (h : ∀ i, mfderiv (𝓡 3) (𝓡 3) W w (e i w) = ∑ k, R k i • e k (W w))
    (h' : ∀ i, mfderiv (𝓡 3) (𝓡 3) W' w (e i w) = ∑ k, R' k i • e k (W' w)) :
    HasSameLengths e f (W' w) := by
  subst hΦW
  have h1 (i : Fin 3) : ∑ k, R k i • f k (Φ (W w)) = ∑ k, R' k i • e k (Φ (W w)) := by
    refine Eq.trans ?_ (h' i)
    rw [mfderiv_comp w (hΦ _) (hW _)]
    refine Eq.trans ?_ (congrArg (mfderiv (𝓡 3) (𝓡 3) Φ (W w)) (h i)).symm
    refine Eq.trans ?_ (map_sum (mfderiv (𝓡 3) (𝓡 3) Φ (W w)) _ _).symm
    refine Finset.sum_congr rfl fun k _ => Eq.trans ?_ (map_smul _ _ _).symm
    rw [hfe]
  let g (i : Fin 3) (x : M) : TangentSpace (𝓡 3) x := ∑ k, R k i • f k x
  have h2 : frameMatrix hf.isFrame g (Φ (W w)) = Rᵀ :=
    frameMatrix_eq_of_forall_eq_sum_smul hf.isFrame fun _ => rfl
  have h3 : frameMatrix he.isFrame g (Φ (W w)) = R'ᵀ :=
    frameMatrix_eq_of_forall_eq_sum_smul he.isFrame h1
  have h4 : frameMatrix he.isFrame e (Φ (W w)) = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => by simp [Matrix.one_apply]
  have h5 := congrArg (fun B => Bᵀ * B) (frameMatrix_mul (g := g) he.isFrame hf.isFrame (Φ (W w)))
  simp only [h2, h3, transpose_mul, transpose_transpose, hR'] at h5
  refine (hasSameLengths_iff he.isFrame (by simp [h4]) (he.det_frameMatrix_pos hf _).ne').2 ?_
  change (frameMatrix he.isFrame e (Φ (W w)))ᵀ * frameMatrix he.isFrame e (Φ (W w)) =
    (frameMatrix he.isFrame f (Φ (W w)))ᵀ * frameMatrix he.isFrame f (Φ (W w))
  rw [h4, transpose_one, Matrix.one_mul, ← h5, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR,
    Matrix.one_mul]

/-- Variants of one field have the same zeros. -/
theorem PlugField.IsVariant.field_eq_zero {G G' : ExactField o} {E E' μ μ' : ℝ}
    (h : F.IsVariant A G E μ) (h' : F.IsVariant A G' E' μ') {x : M} (hx : G.field x = 0) :
    G'.field x = 0 := by
  obtain ⟨i, rfl | rfl⟩ := h.eq_of_field_eq_zero x hx
  exacts [(h'.isSimpleZero_lower i).1, (h'.isSimpleZero_upper i).1]

/-- A family of variants at the values of a smooth function. -/
theorem PlugField.IsVariantFamily.comp {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {E μ : ℝ} {K : V → ExactField o}
    (h : F.IsVariantFamily A E μ K) {m : V' → V} (hm : ContDiff ℝ ∞ m) :
    F.IsVariantFamily A E μ (fun p => K (m p)) where
  isVariant p := h.isVariant (m p)
  contMDiff_frame i j := by
    have h1 := (h.contMDiff_frame i j).comp (hm.contMDiff.prodMap contMDiff_id)
    exact h1
  contMDiff_form i := by
    have h1 := (h.contMDiff_form i).comp (hm.contMDiff.prodMap contMDiff_id)
    exact h1
  isMildPath hγ := h.isMildPath (hm.comp hγ)

/-- **The first square**: images of a family of variants in other frames. The first slide runs in
the frame of a metric between that of `G` and the one that the full turn `W 1` carries to it. -/
theorem PlugField.IsVariantFamily.exists_isCopyWay [T2Space M] [CompactSpace M] {E μ : ℝ}
    {K₀ : ℝ → ExactField o} (h : F.IsVariantFamily A E μ K₀) (ha : ∀ i, c.symm 0 ∉ range (a i))
    {G : ExactField o} (hG : ∀ m, (K₀ m).frame = G.frame) (hG0 : (K₀ 0).field = G.field)
    {Θ W Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΨ : ∀ Ψ, Ψ = Θ ∨ Ψ = W ∨ Ψ = Θ' → IsCompactlySupportedIsotopy (𝓡 3) Ψ) {C : Set M}
    (hC : IsClosed C) (hCA : C ⊆ A)
    (hΨC : ∀ Ψ, Ψ = Θ ∨ Ψ = W ∨ Ψ = Θ' → ∀ s, ∀ x ∉ C, Ψ s x = x)
    (hz : ∀ m x, (K₀ m).field x = 0 → ∀ Ψ, Ψ = Θ ∨ Ψ = W ∨ Ψ = Θ' → ∀ s, Ψ s x = x ∧
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ i,
        mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (G.frame i y) = ∑ k, R k i • G.frame k (Ψ s y))
    {θ : M → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (hθ1 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {L : Set M}
    (hL : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, θ y = 0 ∨ ∀ᶠ z in 𝓝 y, W 1 z = z)
    (hL' : ∀ x ∈ L, ∀ᶠ y in 𝓝 (Θ 1 x), θ y = 1 ∨ ∀ᶠ z in 𝓝 y, W 1 z = z) :
    let q := Real.smoothTransition
    ∃ K, F.IsVariantFamily A E μ K ∧ IsCopyWay G L (fun s => (W 1).symm.trans (W (q (1 - s))))
      (fun s => Θ (q s)) (fun s => Θ' (q s)) K ∧ (∀ p : ℝ × ℝ, pullback (𝓡 3) (𝓡 3)
        (Θ' (q (p.1 - 4)) ∘ W (q (p.1 - 3)) ∘ Θ (q (p.1 - 1))) (K p).form =
          (K₀ (q p.2 * (q p.1 - q (p.1 - 5)))).form) ∧
      ∀ f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y,
        (∀ y k, mfderiv (𝓡 3) (𝓡 3) (W 1) y (f k y) = G.frame k (W 1 y)) →
        ∃ Q : M → Matrix (Fin 3) (Fin 3) ℝ, ∀ y,
          (∀ i, (K (1, 0)).frame i y = ∑ k, Q y i k • G.frame k y) ∧ (Q y).PosDef ∧
            Q y * Q y =
              1 + θ y • ((frameMatrix G.isFrame f y)ᵀ * frameMatrix G.isFrame f y - 1) := by
  intro q
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hq0 {t : ℝ} (h : t ≤ 0) : q t = 0 := Real.smoothTransition.zero_of_nonpos h
  have hq1 {t : ℝ} (h : 1 ≤ t) : q t = 1 := Real.smoothTransition.one_of_one_le h
  have hqs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : V → ℝ} (h : ContDiff ℝ ∞ σ) :
      ContDiff ℝ ∞ fun p => q (σ p) := hq.comp h
  have hΘ := hΨ Θ (.inl rfl)
  have hW := hΨ W (.inr (.inl rfl))
  have hΘ' := hΨ Θ' (.inr (.inr rfl))
  have hid (Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hΨ : IsCompactlySupportedIsotopy (𝓡 3) Ψ) (x : M) :
      Ψ 0 x = x := by
    rw [hΨ.2.1]
    rfl
  -- the isotopy of the copies, and the frames that it carries
  let Φ (t : ℝ) : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := (W 1).symm.trans (W (q (1 - t)))
  have hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ := by
    refine ⟨?_, ?_, univ, isCompact_univ, fun _ x hx => (hx trivial).elim⟩
    · have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
          fun p : ℝ × M => (q (1 - p.1), (W 1).symm p.2) :=
        ((hqs (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst).prodMk
          ((W 1).symm.contMDiff.comp contMDiff_snd)
      have h2 := hW.1.comp h1
      exact h2
    · ext x
      simp [Φ, hq1]
  obtain ⟨f, hf, hfp, hfk⟩ := G.isPositiveFrame.exists_carriedFrame hΦ.1
    (o.preserves_of_diffeomorph_family Φ hΦ.1 hΦ.2.1)
  have hff {s t : ℝ} (h : Φ s = Φ t) : f s = f t := by
    funext k x
    obtain ⟨y, rfl⟩ := (Φ s).surjective x
    have h1 := hfk t y k
    rw [← h] at h1
    exact (hfk s y k).symm.trans h1
  have hf0 {u : ℝ} (hu : 4 ≤ u) : f (4 - u) = G.frame := by
    have h1 (x : M) : Φ (4 - u) x = x := by simp [Φ, hq1 (show 1 ≤ 1 - (4 - u) by linarith)]
    funext k x
    have h2 : mfderiv (𝓡 3) (𝓡 3) (Φ (4 - u)) x (G.frame k x) = G.frame k x := by
      rw [show (Φ (4 - u) : M → M) = id from funext h1, mfderiv_id]
      rfl
    have h3 := (hfk (4 - u) x k).symm.trans h2
    rwa [h1] at h3
  -- the metrics between
  let l (p : (ℝ × ℝ) × M) : ℝ := (1 - q p.1.2) * (q p.1.1 * θ p.2 + q (p.1.1 - 2) * (1 - θ p.2))
  have hl : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ l := by
    have h1 {σ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ σ) :
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : (ℝ × ℝ) × M => σ p.1 :=
      h.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : (ℝ × ℝ) × M => θ p.2 :=
      hθ.comp contMDiff_snd
    exact (contMDiff_const.sub (h1 (hqs contDiff_snd))).mul (((h1 (hqs contDiff_fst)).mul h2).add
      ((h1 (hqs (contDiff_fst.sub contDiff_const))).mul (contMDiff_const.sub h2)))
  have hq01 (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hl1 (p : (ℝ × ℝ) × M) : l p ∈ Icc (0 : ℝ) 1 := by
    have h1 : q p.1.1 * θ p.2 + q (p.1.1 - 2) * (1 - θ p.2) ∈ Icc (0 : ℝ) 1 := by
      have h2 := convex_Icc (0 : ℝ) 1 (hq01 p.1.1) (hq01 (p.1.1 - 2)) (hθ1 p.2).1
        (sub_nonneg.2 (hθ1 p.2).2) (by ring)
      simpa [mul_comm] using h2
    exact ⟨mul_nonneg (sub_nonneg.2 (hq01 _).2) h1.1,
      mul_le_one₀ (sub_le_self _ (hq01 _).1) h1.1 h1.2⟩
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 4 - p.1 := contDiff_const.sub contDiff_fst
  obtain ⟨Q, hQ, hQ'⟩ := G.isPositiveFrame.exists_between (f := fun p : ℝ × ℝ => f (4 - p.1))
    (fun p => hfp _) (fun i j => by
      have h1 := (hf i j).comp (h4.contMDiff.prodMap contMDiff_id)
      exact h1) hl hl1
  have hQ1 {p : ℝ × ℝ} {x : M} (h : l (p, x) = 0 ∨ HasSameLengths G.frame (f (4 - p.1)) x) :
      Q (p, x) = 1 := (hQ' p x).2.1 h
  have hQQ {p p' : ℝ × ℝ} {x : M} (h : l (p, x) = l (p', x)) (h' : f (4 - p.1) = f (4 - p'.1)) :
      Q (p, x) = Q (p', x) :=
    eq_of_mul_self_eq (hQ' p x).1 (hQ' p' x).1 (by
      rw [(hQ' p x).2.2.2, (hQ' p' x).2.2.2, h]
      simp only [h'])
  -- where the maps rest or turn the space
  have hΦW (u : ℝ) : Φ (4 - u) ∘ W 1 = W (q (u - 3)) := by
    have h1 : 1 - (4 - u) = u - 3 := by ring
    funext x
    simp [Φ, h1]
  have hd (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : MDifferentiable (𝓡 3) (𝓡 3) Ψ := Ψ.mdifferentiable (by simp)
  have hrest (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {x : M} (h : ∀ᶠ z in 𝓝 x, Ψ z = z) (i : Fin 3) :
      mfderiv (𝓡 3) (𝓡 3) Ψ x (G.frame i x) =
        ∑ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i • G.frame k (Ψ x) := by
    have h1 : mfderiv (𝓡 3) (𝓡 3) Ψ x (G.frame i x) = G.frame i x := by
      rw [Filter.EventuallyEq.mfderiv_eq (f := id) h, mfderiv_id]
      rfl
    have h2 (z : M) (hz : z = x) : (G.frame i x : EuclideanSpace ℝ (Fin 3)) =
        ∑ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i • G.frame k z := by
      subst hz
      simp [Matrix.one_apply]
    exact h1.trans (h2 _ h.self_of_nhds)
  have hf1 {u : ℝ} {x : M} (h1 : ∀ᶠ z in 𝓝 x, W 1 z = z)
      (h2 : ∀ᶠ z in 𝓝 x, W (q (u - 3)) z = z) : HasSameLengths G.frame (f (4 - u)) x := by
    have h3 := hasSameLengths_of_turned G.isPositiveFrame (hfp (4 - u)) (hd _) (hd _) (hΦW u)
      (hfk _) (R := 1) (R' := 1) (by simp) (by simp) (hrest _ h1) (hrest _ h2)
    rwa [h2.self_of_nhds] at h3
  have hturn {m u : ℝ} {x : M} (hx : (K₀ m).field x = 0) :
      ∀ᶠ y in 𝓝 x, HasSameLengths G.frame (f (4 - u)) y := by
    obtain ⟨-, R, hR, h1⟩ := hz m x hx W (.inr (.inl rfl)) 1
    obtain ⟨hx', R', hR', h2⟩ := hz m x hx W (.inr (.inl rfl)) (q (u - 3))
    have h3 : Tendsto (W (q (u - 3))).symm (𝓝 x) (𝓝 x) :=
      (W (q (u - 3))).symm.continuous.tendsto' _ _ ((W _).symm_apply_eq.2 hx'.symm)
    filter_upwards [h3.eventually (h1.and h2)] with y hy
    have h4 := hasSameLengths_of_turned G.isPositiveFrame (hfp (4 - u)) (hd _) (hd _) (hΦW u)
      (hfk _) hR hR' hy.1 hy.2
    rwa [(W _).apply_symm_apply] at h4
  -- the fields
  let m (p : ℝ × ℝ) : ℝ := q p.2 * (q p.1 - q (p.1 - 5))
  have hm : ContDiff ℝ ∞ m :=
    (hqs contDiff_snd).mul ((hqs contDiff_fst).sub (hqs (contDiff_fst.sub contDiff_const)))
  have h1 (k : Fin 3) (x : M) :
      ∑ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i • G.frame i x = G.frame k x := by
    simp [Matrix.one_apply]
  have h0 {K : ℝ × ℝ → ExactField o} (hK : F.IsVariantFamily A E μ K) {p : ℝ × ℝ} {x : M}
      (hx : (K p).field x = 0) : (K₀ 0).field x = 0 :=
    (hK.isVariant p).field_eq_zero (h.isVariant 0) hx
  obtain ⟨K₁, h₁, hK₁⟩ := (h.comp hm).exists_images ha (fun p => hG _) hΘ
    (σ := fun p => q (p.1 - 1)) (hqs (contDiff_fst.sub contDiff_const)) (Q := fun _ => 1)
    (fun _ _ => contMDiff_const) (fun _ => by simp) hC hCA (hΨC Θ (.inl rfl)) (fun _ _ _ => rfl)
    (fun _ _ _ => .of_forall fun _ => rfl) fun p x hx => hz _ x hx Θ (.inl rfl)
  obtain ⟨K₂, h₂, hK₂⟩ := h₁.exists_images ha (e := G.frame)
    (fun p => funext₂ fun k x => ((hK₁ p).1 k x).trans (h1 k x)) hW
    (σ := fun p => q (p.1 - 3)) (hqs (contDiff_fst.sub contDiff_const)) (Q := fun _ => 1)
    (fun _ _ => contMDiff_const) (fun _ => by simp) hC hCA (hΨC W (.inr (.inl rfl)))
    (fun _ _ _ => rfl) (fun _ _ _ => .of_forall fun _ => rfl)
    fun p x hx => hz 0 x (h0 h₁ hx) W (.inr (.inl rfl))
  have hWC {x : M} (hx : x ∉ C) (s : ℝ) : ∀ᶠ z in 𝓝 x, W s z = z :=
    eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun z hz => hΨC W (.inr (.inl rfl)) s z hz
  obtain ⟨K, h₃, hK⟩ := h₂.exists_images ha (e := G.frame)
    (fun p => funext₂ fun k x => ((hK₂ p).1 k x).trans (h1 k x)) hΘ'
    (σ := fun p => q (p.1 - 4)) (hqs (contDiff_fst.sub contDiff_const)) hQ
    (fun p => (hQ' p.1 p.2).1.det_pos) hC hCA (hΨC Θ' (.inr (.inr rfl)))
    (fun p x hx => hQ1 (.inr (hf1 (hWC hx _) (hWC hx _))))
    (fun p x hx => (hturn (h0 h₂ hx)).mono fun y hy => hQ1 (.inr hy))
    fun p x hx => hz 0 x (h0 h₂ hx) Θ' (.inr (.inr rfl))
  have hKQ (p : ℝ × ℝ) (k : Fin 3) (x : M) : (K p).frame k x = ∑ i, Q (p, x) k i • G.frame i x :=
    (hK p).1 k x
  have hK1 {p : ℝ × ℝ} {x : M} (h : Q (p, x) = 1) (k : Fin 3) : (K p).frame k x = G.frame k x := by
    rw [hKQ, h, h1]
  -- the one-forms
  let Ξ (u : ℝ) : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M :=
    (Θ (q (u - 1))).trans ((W (q (u - 3))).trans (Θ' (q (u - 4))))
  have hKm (p : ℝ × ℝ) : pullback (𝓡 3) (𝓡 3) (Ξ p.1) (K p).form = (K₀ (m p)).form := by
    rw [← (hK₁ p).2, ← (hK₂ p).2, ← (hK p).2, ← pullback_comp (hd _) (hd _),
      ← pullback_comp (hd _) ((hd _).comp (hd _))]
    rfl
  have hKΨ {p p' : ℝ × ℝ} (hm : m p = m p') {Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      (h : ∀ x, Ψ (Ξ p'.1 x) = Ξ p.1 x) :
      pullback (𝓡 3) (𝓡 3) Ψ (K p).form = (K p').form := by
    have h2 : pullback (𝓡 3) (𝓡 3) (Ξ p'.1) (pullback (𝓡 3) (𝓡 3) Ψ (K p).form) =
        pullback (𝓡 3) (𝓡 3) (Ξ p'.1) (K p').form := by
      rw [← pullback_comp (hd _) (hd _), show Ψ ∘ Ξ p'.1 = Ξ p.1 from funext h, hKm, hKm, hm]
    rw [← pullback_symm_pullback (Ξ p'.1) (pullback (𝓡 3) (𝓡 3) Ψ (K p).form), h2,
      pullback_symm_pullback]
  have hKK {p p' : ℝ × ℝ} (hm : m p = m p') (h : ∀ x, Ξ p'.1 x = Ξ p.1 x) :
      (K p).form = (K p').form := by
    have h2 := hKΨ hm (Ψ := .refl _ _ _) h
    rwa [show (Diffeomorph.refl (𝓡 3) M ∞ : M → M) = id from rfl, pullback_id] at h2
  have hm0 (u : ℝ) : m (u, 0) = 0 := by simp [m, hq0]
  have hl0 (u : ℝ) (x : M) : l ((u, 0), x) = q u * θ x + q (u - 2) * (1 - θ x) := by
    simp [l, hq0]
  have hΞ (u : ℝ) (x : M) : Ξ u x = Θ' (q (u - 4)) (W (q (u - 3)) (Θ (q (u - 1)) x)) := rfl
  have hΞ3 {u : ℝ} (hu : u ≤ 3) (x : M) : Ξ u x = Θ (q (u - 1)) x := by
    rw [hΞ, hq0 (show u - 4 ≤ 0 by linarith), hq0 (sub_nonpos.2 hu), hid _ hΘ', hid _ hW]
  have hΞ4 {u : ℝ} (hu : 4 ≤ u) (x : M) : Ξ u x = Θ' (q (u - 4)) (W 1 (Θ 1 x)) := by
    rw [hΞ, hq1 (show 1 ≤ u - 3 by linarith), hq1 (show 1 ≤ u - 1 by linarith)]
  have hf3 {u : ℝ} (hu : u ≤ 3) : f (4 - u) = f 1 := hff (by
    simp only [Φ, hq0 (show 1 - (4 - u) ≤ 0 by linarith), hq0 (sub_self (1 : ℝ)).le])
  have hK4 {p : ℝ × ℝ} (h : 4 ≤ p.1) : (K p).frame = G.frame := funext₂ fun k x =>
    hK1 (hQ1 (.inr (by
      rw [hf0 h]
      exact hasSameLengths_refl G.isFrame (mem_univ x)))) k
  have hcl {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΨ : IsCompactlySupportedIsotopy (𝓡 3) Ψ) :
      IsCompactlySupportedIsotopy (𝓡 3) fun s => Ψ (q s) := by
    obtain ⟨h2, h3, C, hC, h4⟩ := hΨ
    have h5 := h2.comp (hq.contMDiff.prodMap contMDiff_id)
    exact ⟨h5, (congrArg Ψ (hq0 le_rfl)).trans h3, C, hC, fun s => h4 (q s)⟩
  refine ⟨K, h₃, ⟨?_, fun v => ?_, fun v => ?_, fun p x => ?_, fun u => ?_, fun u hu => ?_, ?_,
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_, fun u hu => ?_, fun u hu => hK4 hu,
    fun u hu => ?_, fun u hu => ?_⟩, hKm, fun f' hf' => ⟨fun y => Q ((1, 0), y), fun y =>
      ⟨fun i => hKQ (1, 0) i y, (hQ' _ y).1, ?_⟩⟩⟩
  · rintro _ (rfl | rfl | rfl)
    exacts [hΦ, hcl hΘ, hcl hΘ']
  · have h2 : (K (0, v)).frame = G.frame :=
      funext₂ fun k x => hK1 (hQ1 (.inl (by simp [l, hq0]))) k
    have h3 : (K (0, v)).form = (K₀ 0).form := by
      have h3 := hKm (0, v)
      rwa [show (Ξ 0 : M → M) = id from funext fun x => by simp [hΞ3, hq0, hid, hΘ],
        pullback_id, show m (0, v) = 0 by simp [m, hq0]] at h3
    exact ⟨h2, (congrArg ExactField.field
      (ExactField.eq_of_form_eq (h2.trans (hG 0).symm) h3)).trans hG0⟩
  · have h2 : (K (6, v)).frame = G.frame := hK4 (by norm_num)
    refine ⟨h2, congrArg ExactField.field (ExactField.eq_of_form_eq (h2.trans (hK4 ?_).symm)
      (hKK ?_ fun x => ?_))⟩
    · norm_num
    · rw [hm0]
      norm_num [m, hq1]
    · norm_num [hΞ4, hq1]
  · rw [frameMatrix_eq_of_forall_eq_sum_smul G.isFrame fun k => hKQ p k x]
    exact (hQ' p x).1
  · exact funext₂ fun k x => hK1 (hQ1 (.inl (by simp [l, hq1]))) k
  · exact hKK ((hm0 u).trans (hm0 0).symm) fun x => by
      rw [hΞ3 zero_le_three, hΞ3 (show u ≤ 3 by linarith), hq0 (sub_nonpos.2 hu), hq0 (by simp)]
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => (hL x hx).mono fun y hy u hu k =>
      hK1 (hQ1 ?_) k
    refine hy.imp (fun h => ?_) fun h => hf1 h ?_
    · rw [hl0, h, hq0 (show u - 2 ≤ 0 by linarith)]
      simp
    · simp [hq0 (show u - 3 ≤ 0 by linarith), hid, hW]
  · refine funext₂ fun k x => ?_
    rw [hKQ, hKQ, hQQ (p' := (1, 0)) ?_ ((hf3 (by linarith [hu.2])).trans (hf3 (by norm_num)).symm)]
    rw [hl0, hl0, hq1 hu.1, hq0 (by linarith [hu.2]), hq1 le_rfl, hq0 (by norm_num)]
  · exact hKΨ ((hm0 u).trans (hm0 1).symm) fun x => by
      rw [hΞ3 (show (1 : ℝ) ≤ 3 by norm_num), hΞ3 (show u ≤ 3 by linarith [hu.2]),
        hq0 (sub_self (1 : ℝ)).le, hid _ hΘ]
  · exact hKK ((hm0 u).trans (hm0 2).symm) fun x => by
      rw [hΞ3 (show (2 : ℝ) ≤ 3 by norm_num), hΞ3 hu.2, hq1 (show 1 ≤ u - 1 by linarith [hu.1]),
        hq1 (by norm_num)]
  · rw [hq1 le_rfl]
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    filter_upwards [hL' x hx] with y hy u hu k
    obtain h | h := hy
    · rw [hKQ, hKQ, hQQ (p' := (2, 0)) ?_ ((hf3 hu.2).trans (hf3 (by norm_num)).symm)]
      rw [hl0, hl0, h, hq1 (show 1 ≤ u by linarith [hu.1]), hq1 one_le_two]
      simp
    · have h2 (v : ℝ) (hv : v ≤ 3) : Q ((v, 0), y) = 1 := hQ1 (.inr (hf1 h (by
        simp [hq0 (show v - 3 ≤ 0 by linarith), hid, hW])))
      rw [hK1 (h2 u hu.2), hK1 (h2 2 (by norm_num))]
  · have h2 (x : M) : l ((u, 0), x) = 1 := by
      rw [hl0, hq1 (show 1 ≤ u by linarith [hu.1]), hq1 (show 1 ≤ u - 2 by linarith [hu.1])]
      ring
    refine ExactField.isCopy_of_pullback_eq (hfp (4 - u)) (fun y k => ?_) (fun x => ?_)
      (hKΨ ((hm0 u).trans (hm0 4).symm) fun x => ?_)
    · rw [hK4 le_rfl]
      exact hfk _ y k
    · have h3 := ((hQ' (u, 0) x).2.2.1 (h2 x)).symm
      rwa [← show (K (u, 0)).frame = _ from funext₂ fun k x => hKQ (u, 0) k x] at h3
    · have h3 := congrFun (hΦW u) (Θ 1 x)
      rw [hΞ4 le_rfl, hΞ, hq0 (sub_self (4 : ℝ)).le, hq0 (show u - 4 ≤ 0 by linarith [hu.2]),
        hq1 (show 1 ≤ u - 1 by linarith [hu.1]), hid _ hΘ', hid _ hΘ']
      exact h3
  · exact hKΨ ((hm0 u).trans (hm0 4).symm) fun x => by
      rw [hΞ4 le_rfl, hΞ4 hu.1, hq0 (sub_self (4 : ℝ)).le, hid _ hΘ']
  · exact hKK ((hm0 u).trans (hm0 5).symm) fun x => by
      rw [hΞ4 (show (4 : ℝ) ≤ 5 by norm_num), hΞ4 (show 4 ≤ u by linarith),
        hq1 (show 1 ≤ u - 4 by linarith), hq1 (by norm_num)]
  · have h2 : Φ (4 - 1) = (W 1).symm := by
      ext x
      simp [Φ, hq0 (show (1 : ℝ) - (4 - 1) ≤ 0 by norm_num), hW.2.1]
    have h3 : f (4 - 1) = f' := funext₂ fun k x => by
      obtain ⟨z, rfl⟩ := (W 1).symm.surjective x
      have h3 := hfk (4 - 1) z k
      rw [h2] at h3
      exact h3.symm.trans (mfderiv_symm_of_diffeomorph hf' z k)
    rw [(hQ' (1, 0) y).2.2.2, h3, hl0, hq1 le_rfl, hq0 (by norm_num)]
    simp

end SeibergWitten.HeegaardPlug
