/-
The crossing change for core systems at `A = -1`.
-/
import Canon.Lemmas.Skein.Homotopy.CoreClass
import Canon.Lemmas.Skein.Homotopy.Splice
import Canon.Lemmas.Skein.Homotopy.StandardCrossing
import Canon.Lemmas.Skein.OrientedBall

/-!
# The crossing change at `A = -1`

At `A = -1` the two skein relations at a crossing and at the crossing with the two strands
exchanged have the same right-hand side.  So two core systems which agree outside a chart cube,
and inside are the standard crossing and the standard crossing turned by a quarter, are skein
equivalent.

## Main results

* `Skein.Homotopy.inftyArcs_eq_image_quarterTurn`, `Skein.Homotopy.zeroArcs_eq_image_quarterTurn`:
  the quarter turn exchanges the cores of the two smoothings.
* `Skein.Homotopy.IsUnframed.skeinEq_of_isCrossing`: the crossing change for core systems.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

/-- The quarter turn maps the cores of the `0`-smoothing onto the cores of the `∞`-smoothing. -/
theorem inftyArcs_eq_image_quarterTurn : inftyArcs = quarterTurn '' zeroArcs := by
  rw [image_quarterTurn]
  ext p
  simp only [zeroArcs, inftyArcs, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show -p 0 - p 1 = -(p 0 + p 1) by ring, abs_neg, show p 1 + -p 0 = p 1 - p 0 by ring]

/-- The quarter turn maps the cores of the `∞`-smoothing onto the cores of the `0`-smoothing. -/
theorem zeroArcs_eq_image_quarterTurn : zeroArcs = quarterTurn '' inftyArcs := by
  rw [image_quarterTurn]
  ext p
  simp only [zeroArcs, inftyArcs, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show p 1 + -p 0 = p 1 - p 0 by ring, show -p 0 - p 1 = -(p 0 + p 1) by ring,
    smoothAbs_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The crossing change at `A = -1`.**  Let `c` and `c'` be core systems of an oriented
three-manifold and `φ` a smooth injective orientation-preserving map of `ℝ³`.  If `c` is standard
at a crossing in `φ`, `c'` is standard at a crossing in `φ` turned by a quarter, and `c` and `c'`
have the same points outside the image of the standard ball, then `c` and `c'` are skein
equivalent: the two crossings have the same two smoothings, with the coefficients `A` and `A⁻¹`
exchanged. -/
theorem IsUnframed.skeinEq_of_isCrossing [T2Space M] {o : Manifold.Orientation I M} {R N : Type*}
    [CommRing R] [AddCommGroup N] [Module R N] {T : SkeinModule o R (-1) →ₗ[R] N}
    (hT : IsUnframed T) (hE : Module.finrank ℝ E = 3) {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    {i₁' i₂' : Fin n'} {t₁' c₁' t₂' c₂' : ℝ}
    (hst' : IsCrossing c' (φ ∘ quarterTurn) i₁' i₂' t₁' c₁' t₂' c₂')
    (hout : ∀ x, x ∉ φ '' standardBall → ((∃ i s, c i s = x) ↔ ∃ i s, c' i s = x)) :
    SkeinEq T c c' := by
  rintro L L' ⟨b, hb, hL, hbc⟩ ⟨b', hb', hL', hbc'⟩
  have hball' : IsOrientedBall o (φ ∘ quarterTurn) :=
    IsOrientedBall.comp_quarterTurn ⟨hφs, hφo, hφi.injOn⟩
  obtain ⟨n₀, b₀, n₁, b₁, L₀, L₁, hb₀, hb₁, hL₀, hL₁, hcore₀, hcore₁, hrel⟩ :=
    hst.exists_smoothings hφs hφi hφo R (-1) hb hbc hL
  obtain ⟨m₀, d₀, m₁, d₁, K₀, K₁, hd₀, hd₁, hK₀, hK₁, hdcore₀, hdcore₁, hrel'⟩ :=
    hst'.exists_smoothings hball'.1 (hφi.comp quarterTurn.injective) hball'.2.1 R (-1) hb' hbc'
      hL'
  -- the `0`-smoothing of the turned crossing has the cores of the `∞`-smoothing, and conversely
  have key : ∀ {m m' : ℕ} {d : Fin m → ℝ × ℝ → M} {d' : Fin m' → ℝ × ℝ → M}
      {K K' : FramedLink I M} {S : Set (EuclideanSpace ℝ (Fin 3))}, IsBandFamily I d →
      IsBandFamily I d' → (K : Set M) = bandSet d → (K' : Set M) = bandSet d' →
      (∀ x, (∃ i s, d i (s, 0) = x) ↔ ((∃ i s, c' i s = x) ∧ x ∉ (φ ∘ quarterTurn) '' standardBall) ∨
        x ∈ (φ ∘ quarterTurn) '' (S ∩ standardBall)) →
      (∀ x, (∃ i s, d' i (s, 0) = x) ↔ ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨
        x ∈ φ '' (quarterTurn '' S ∩ standardBall)) →
      T (.mk o R (-1) K) = T (.mk o R (-1) K') := by
    intro m m' d d' K K' S hd hd' hK hK' hcore hcore'
    refine hT.skeinEq_of_iUnion_range_eq hE (isCoreSystem_of_isBandFamily hd)
      (isCoreSystem_of_isBandFamily hd') ?_ K K' (isFraming_of_bandSet hd hK)
      (isFraming_of_bandSet hd' hK')
    ext x
    simp only [mem_iUnion, mem_range]
    rw [hcore x, hcore' x, image_comp_quarterTurn_standardBall, image_comp_quarterTurn]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨(hout x h2).2 h1, h2⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨(hout x h2).1 h1, h2⟩
      · exact Or.inr h
  have h01 : T (.mk o R (-1) K₀) = T (.mk o R (-1) L₁) := by
    refine key hd₀ hb₁ hK₀ hL₁ hdcore₀ ?_
    rw [← inftyArcs_eq_image_quarterTurn]
    exact hcore₁
  have h10 : T (.mk o R (-1) K₁) = T (.mk o R (-1) L₀) := by
    refine key hd₁ hb₀ hK₁ hL₀ hdcore₁ ?_
    rw [← zeroArcs_eq_image_quarterTurn]
    exact hcore₀
  rw [hrel, hrel', map_add, map_add, map_smul, map_smul, map_smul, map_smul, h01, h10]
  simp [add_comm]

end Skein.Homotopy
