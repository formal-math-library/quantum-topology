/-
The circle of a level wave: fewer crossings, and on a band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BankTurn
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ArcPush
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position

/-!
# The band of a level wave

A wave of the circle of `E` that returns along the meridian and keeps a level in a part is closed
by the arc of a least bottom circle for which it is homotopic to a band line. Pushed beside the
wave, this circle crosses `E` less often than the bottom circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_circle_of_closure`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_band_circle`
-/

open Set Function Topology MarkedSurface Complex
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A band line run backwards. -/
theorem IsBandLine.reverse {i : Fin 3} {d : ℤ} {v : ℂ} {g : ℝ → ℂ} (h : IsBandLine i d v g) :
    IsBandLine i d (-v) fun t => g (-t) where
  continuous := h.continuous.comp continuous_neg
  add_one t := by
    have := h.add_one (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    rw [this]
    ring
  notMem t := h.notMem _
  eq_of_eq s t m n e := by
    obtain ⟨j, hj⟩ := h.eq_of_eq _ _ m n e
    exact ⟨-j, by push_cast; linarith⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E : Set M}

namespace LevelBlocks

/-- **The circle of a closure.** An arc of `E` between two points of the least bottom circle,
closed up along that circle, is homotopic in the level to a simple circle with fewer crossings
with `E`. -/
theorem exists_circle_of_closure (X : LevelBlocks o L A A') (hE : IsSideDisc L A E)
    (hDF : X.IsFramed D F)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {e : ℝ → L} (hec : Continuous e) (hep : Periodic e 1) (hei : InjOn e (Ico 0 1))
    (heE : range e = Subtype.val ⁻¹' E) {θ : ℝ → L} (hθ : Continuous θ) (hθp : Periodic θ 1)
    (hθi : InjOn θ (Ico 0 1)) (hθD : range θ = {x : L | (x : M) ∈ D}) {a b u w : ℝ} (hlt : a < b)
    (hab : b ≤ a + 1) (hoff : ∀ t ∈ Ioo a b, (e t : M) ∉ D) (huw : u < w) (hwu : w < u + 1)
    (hu : θ u = e a) (hw : θ w = e b) :
    ∃ γ' : ℝ → L, Continuous γ' ∧ Periodic γ' 1 ∧ (∀ s t, γ' s = γ' t → ∃ j : ℤ, t = s + j) ∧
      Surface.LoopHomotopic γ' (fun t => if Int.fract t ≤ 1 / 2
        then e (a + 2 * Int.fract t * (b - a))
        else θ (w + (2 * Int.fract t - 1) * (u - w))) ∧
      (Subtype.val '' range γ' ∩ E).encard < (D ∩ E ∩ L).encard := by
  obtain ⟨hfin, htr⟩ := X.transverse_of_least hDF.1.1.1 hE.1 fun h _ hh =>
    hleast _ _ (hh (D, F) hDF)
  obtain ⟨γ', hc', hp', hi', hlt', -, hhom'⟩ := exists_pushed_circle X.hasPlaneCharts hec
    hep hei heE hθ hθp hθi hθD
    ((hfin.preimage Subtype.val_injective.injOn).subset
      fun x hx => ⟨⟨hx.2, hx.1⟩, x.2⟩)
    (fun x hx => htr.1 x hx (notMem_empty x)) hlt hab hoff huw hwu hu hw
  refine ⟨γ', hc', hp', hi', hhom', lt_of_eq_of_lt ?_ (hlt'.trans_le (le_of_eq ?_))⟩
  · rw [← image_inter_preimage, Subtype.val_injective.encard_image]
  · rw [← Subtype.val_injective.encard_image, image_inter Subtype.val_injective]
    show (Subtype.val '' _ ∩ Subtype.val '' (Subtype.val ⁻¹' D)).encard = _
    rw [Subtype.image_preimage_coe, Subtype.image_preimage_coe]
    congr 1
    ext x
    simp only [mem_inter_iff]
    tauto

/-- **The band of a level wave.** A wave with a level in a part gives a circle of the level with
fewer crossings with `E` than the least bottom circle that is homotopic to a band line. -/
theorem exists_band_circle (X : LevelBlocks o L A A') (hE : IsSideDisc L A E)
    (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {γ : ℝ → M} (hγ : Continuous γ) (hper : Periodic γ 1) (hrange : range γ = E ∩ L)
    (hinj : ∀ x, InjOn γ (Ico x (x + 1))) {a b : ℝ} (hab : b < a + 1) (ha : γ a ∈ D)
    (hb : γ b ∈ D) (hoff : ∀ t ∈ Ioo a b, γ t ∉ D) {c : ℝ → ℂ} (hret : Φ.IsReturn γ a b c)
    (hv : c b = c a + (X.β 0 + X.α 0 * I) ∨ c b = c a - (X.β 0 + X.α 0 * I)) {i : Fin 3}
    (hi : i ≠ 0) {d : ℤ} (hlev : IsLevelThrough d i c a b) :
    ∃ (γ' γ₁ : ℝ → L) (g₁ : ℝ → ℂ), Continuous γ' ∧ Periodic γ' 1 ∧
      (∀ s t, γ' s = γ' t → ∃ j : ℤ, t = s + j) ∧
      IsBandLine i d (X.β 0 + X.α 0 * I) g₁ ∧ (∀ t, (γ₁ t : M) = Φ.chart (g₁ t)) ∧
      Surface.LoopHomotopic γ' γ₁ ∧
      (Subtype.val '' range γ' ∩ E).encard < (D ∩ E ∩ L).encard := by
  have hL : ∀ t, γ t ∈ L := fun t => (hrange.le (mem_range_self t)).2
  let e : ℝ → L := fun t => ⟨γ t, hL t⟩
  have hec : Continuous e := hγ.subtype_mk _
  have hei : InjOn e (Ico 0 1) := fun s hs t ht h =>
    hinj 0 (by simpa using hs) (by simpa using ht) (congrArg Subtype.val h)
  have heE : range e = Subtype.val ⁻¹' E := by
    ext ⟨x, hx⟩
    refine ⟨fun ⟨t, ht⟩ => ?_, fun hxE => ?_⟩
    · rw [← ht]
      exact (hrange.le (mem_range_self t)).1
    · obtain ⟨t, ht⟩ := hrange.ge ⟨hxE, hx⟩
      exact ⟨t, Subtype.ext ht⟩
  have hne : e a ≠ e b := fun h => hret.lt.ne (hinj a ⟨le_rfl, by linarith⟩ ⟨hret.lt.le, hab⟩
    (congrArg Subtype.val h))
  have hinjI : InjOn e (Ioo a b) := fun s hs t ht h => hinj a ⟨hs.1.le, hs.2.trans hab⟩
    ⟨ht.1.le, ht.2.trans hab⟩ (congrArg Subtype.val h)
  have h2 := X.two_le 0
  -- the circle for one of the two meridians
  suffices key : ∀ p q : ℤ, c b = c a + (p + q * I) → 2 ≤ |p| →
      ∃ (γ' γ₁ : ℝ → L) (g₁ : ℝ → ℂ), Continuous γ' ∧ Periodic γ' 1 ∧
        (∀ s t, γ' s = γ' t → ∃ j : ℤ, t = s + j) ∧ IsBandLine i d (p + q * I) g₁ ∧
        (∀ t, (γ₁ t : M) = Φ.chart (g₁ t)) ∧ Surface.LoopHomotopic γ' γ₁ ∧
        (Subtype.val '' range γ' ∩ E).encard < (D ∩ E ∩ L).encard by
    rcases hv with hv | hv
    · exact key _ _ hv (le_abs.2 (Or.inl h2))
    obtain ⟨γ', γ₁, g₁, hc', hp', hi', hg₁, hγ₁, hhom, hlt⟩ :=
      key (-X.β 0) (-X.α 0) (by rw [hv]; push_cast; ring) (le_abs.2 (Or.inr (by simpa using h2)))
    refine ⟨fun t => γ' (-t), fun t => γ₁ (-t), fun t => g₁ (-t), hc'.comp continuous_neg,
      fun t => ?_, fun s t h => ?_, ?_, fun t => hγ₁ _, ?_, ?_⟩
    · show γ' (-(t + 1)) = γ' (-t)
      rw [show -(t + 1) = -t - 1 by ring, hp'.sub_eq]
    · obtain ⟨j, hj⟩ := hi' _ _ h
      exact ⟨-j, by push_cast; linarith⟩
    · have := hg₁.reverse
      rwa [show -(((-X.β 0 : ℤ) : ℂ) + ((-X.α 0 : ℤ) : ℂ) * I) = X.β 0 + X.α 0 * I by
        push_cast; ring] at this
    · simpa using hhom.comp_mul (ε := -1) (Or.inr rfl)
    · rwa [show (fun t => γ' (-t)) = γ' ∘ fun t => -t from rfl,
        neg_surjective.range_comp]
  intro p q hpq hp
  obtain ⟨g₁, hg₁, θ, u, w, hθ, hθp, hθi, hθD, huw, hwu, hu, hw, hmem, hhom⟩ :=
    LevelFrame.IsReturn.exists_bandLine X.hasPlaneCharts hec hret (e := e) ha hb hne hinjI hi
      hlev hpq hp
  obtain ⟨γ', hc', hp', hi', hhom', hlt⟩ := X.exists_circle_of_closure hE hDF hleast hec
    (fun t => Subtype.ext (hper t)) hei heE hθ hθp hθi hθD hret.lt hab.le hoff huw hwu hu hw
  exact ⟨γ', fun t => ⟨Φ.chart (g₁ t), hmem t⟩, g₁, hc', hp', hi', hg₁, fun t => rfl,
    hhom'.trans hhom, hlt⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
