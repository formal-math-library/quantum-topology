/-
The lines in a plug can be exchanged with static ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugPartners

/-!
# Static ends as partners of lines

Each line in a plug with a wide curve can exchange its fields in the handles with the static lines
of the reference ends.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.exists_isEndPartner`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open Metric Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ}

/-- **Every static end is a partner** of a line in the plug, if there is room for it over the wide
strip. The exchange may mix the cores of the handles in which the direction `m` is the same. -/
theorem AlignedField.PlugLine.exists_isEndPartner {Z : StripSize (E.genus + 1 - 1)}
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (Λ : N.PlugLine s Z vortexProfile he u)
    (hN : N.IsExchangeScale s Z) (hH : H.core < B) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (hu : direction he u = m)
    (hm : ∀ y, m y ⬝ᵥ m y = 1)
    {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hC : ∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft ∧
      ∀ p ∈ ball 0 (s.right + s.room), m (N.handle j p) = m (N.handle i p))
    {l₀ : N.StripLabel Ω s n₀ m} (h0 : l₀.1.2 = 0) (h : l₀.IsOver Z) {K K' : ExactField (-o)}
    (hK : K.frame = e ∧ K.form = N.form) (hK' : K'.frame = l₀.1.1.1.frame ∧ K'.form = N.form) :
    ∃ Q, N.IsEndPartner Ω s Z C₀ K K' Λ.start.A Λ.start.φ l₀ Q ∧
      Λ.curve.HasPartner he u Λ.turn Z vortexProfile (fun _ => Λ.weight) Λ.column Λ.start.A
        Λ.start.φ Q := by
  have hf : VortexLine.IsProfile (1 / 2) vortexProfile :=
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  obtain ⟨k, hk, hl⟩ := h
  obtain ⟨Λ₀, h1, h2, h3, h4, h5⟩ := hl.exists_line hN.isStripSize hk
  have hdir : direction l₀.1.1.1.isFrame (fun y => l₀.1.1.1.vector (m y) y) = m := by
    funext y
    have h6 : ∑ j, m y j ^ 2 = 1 := by simpa only [dotProduct, sq] using hm y
    rw [ExactField.direction_vector, h6, Real.sqrt_one, inv_one, one_smul]
  have hbase : Λ.base = K :=
    ExactField.eq_of_form_eq (Λ.surface.frame_first.trans hK.1.symm) hK.2.symm
  have hbase' : Λ₀.base = K' :=
    ExactField.eq_of_form_eq (Λ₀.surface.frame_first.trans hK'.1.symm) hK'.2.symm
  have hturn (t : ℝ) : Λ₀.turn t = N.exchangeUnit l₀.curve.form := by
    rw [hl.form_eq, ← h2, PlugLine.turn, h1.field_eq t]
  rw [show (fun ρ => l₀.curve.monopole (ρ ^ 2)) = fun ρ => Λ₀.monopole (ρ ^ 2) 0 from
    funext fun ρ => (h4 _ 0).symm] at h5
  refine ⟨Λ.partner Λ₀ C₀, ⟨h0, hN, ⟨k, hk, hl⟩, rfl, fun _ => rfl, h3, hturn, fun ρ => h4 _ 0, h5,
    ⟨Λ₀, h1, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩, PlugLine.hasPartner hN hH hs hA hf
      (Λ.agreesWith Λ₀ hN.right_add_le fun i j hij => ?_)
      (Λ.agreesWith Λ₀ hN.right_add_le fun i j hij => ⟨(hC i j hij).1, fun p hp => ?_⟩) h1⟩
  · rw [← hbase]
    rfl
  · rw [← hbase']
    rfl
  · obtain rfl : i = j := by_contra fun h => hij (Matrix.one_apply_ne h)
    exact ⟨rfl, fun p _ => by rw [hdir, hu]⟩
  · rw [hdir, hu, (hC i j hij).2 p hp]

end SeibergWitten.HeegaardPlug
