/-
A circle of a disc off the bottom circle with a closed lift becomes the bottom circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ClosedLift
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Switch

/-!
# Closed lifts give bottom circles

Let a circle `E` of an essential disc miss the bottom circle, not separate the level and lift to
a closed curve of the plane of a frame. The cell of the lift then holds exactly one spot, so `E`
is homotopic to the bottom circle. An isotopy of the level carries the bottom circle onto it, and
extends to the manifold.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_framed_of_closed_lift`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' : Set M}

namespace LevelBlocks

/-- **A closed lift gives a bottom circle.** Some framed pair has the circle of `E` as its bottom
circle. -/
theorem exists_framed_of_closed_lift (X : LevelBlocks o L A A')
    (hL : ∃ g, Surface.IsOfType L g 0 0) {D F E : Set M} (hE : IsEssentialDiscRel L E)
    (hsep : IsPreconnected (L \ E)) (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) {c : ℝ → ℂ} (hc : Continuous c) (hper : Periodic c 1)
    (hoff : ∀ t, c t ∉ spots)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j)
    (hrange : range (Φ.chart ∘ c) = E ∩ L) :
    ∃ D₁ F₁, X.IsFramed D₁ F₁ ∧ D₁ ∩ L = E ∩ L := by
  obtain ⟨gen, hgen⟩ := hL
  let γ : ℝ → L := fun t => ⟨Φ.chart (c t), (Φ.chart_mem (hoff t)).1⟩
  have hγc : Continuous γ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t =>
    (Φ.continuousAt_chart (hoff t)).comp hc.continuousAt) _
  have hγp : Periodic γ 1 := fun t => Subtype.ext (congrArg Φ.chart (hper t))
  have hγi : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j := fun s t h => by
    obtain ⟨m, n, h'⟩ := (Φ.chart_eq_iff _ (hoff s) _ (hoff t)).1 (congrArg Subtype.val h)
    exact hsimple s t m n h'
  have hγr : range γ = Subtype.val ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (hrange.le (mem_range_self t)).1
    · intro hx
      obtain ⟨t, ht⟩ := hrange.ge (⟨hx, x.2⟩ : (x : M) ∈ E ∩ L)
      exact ⟨t, Subtype.ext ht⟩
  -- the circle of the disc is not null homotopic
  have hnull : ∀ x, ¬Surface.LoopHomotopic γ fun _ => x := fun x hx => by
    refine hE.2 ?_
    have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
        Circle.exp.continuous Circle.exp_surjective
    let f : C(ℝ, L) := ⟨fun a => γ (a / (2 * Real.pi)), hγc.comp (by fun_prop)⟩
    have hfac : FactorsThrough f Circle.exp := fun a b h => by
      obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 h
      show γ _ = γ _
      rw [show (b + j * (2 * Real.pi)) / (2 * Real.pi) = b / (2 * Real.pi) + j * 1 by field_simp]
      exact hγp.int_mul j _
    have hlift : ∀ t, hq.lift f hfac (Circle.exp (2 * Real.pi * t)) = γ t := fun t =>
      (DFunLike.congr_fun (hq.lift_comp f hfac) _).trans (congrArg γ (by field_simp))
    have hexp : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z => by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      exact ⟨a / (2 * Real.pi), congrArg Circle.exp (by field_simp)⟩
    refine ⟨hq.lift f hfac, ((hq.lift f hfac).continuous.isClosedEmbedding ?_).isEmbedding, ?_,
      nullhomotopic_of_loopHomotopic _ hlift hx⟩
    · intro z w h
      obtain ⟨s, rfl⟩ := hexp z
      obtain ⟨t, rfl⟩ := hexp w
      rw [hlift, hlift] at h
      obtain ⟨j, rfl⟩ := hγi s t h
      exact (Circle.exp_eq_exp.2 ⟨j, by ring⟩).symm
    · rw [← hγr]
      refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨_, hlift t⟩)
      rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := hexp z
      exact ⟨t, (hlift t).symm⟩
  -- one spot inside
  obtain ⟨p, hpin, hp⟩ : ∃ p ∈ Jordan.inside (range c), p ∈ spots := by
    by_contra hno
    obtain ⟨x, hx⟩ := Φ.exists_loopHomotopic_const_of_no_spot hc hper hoff hsimple
      (fun z hz hs => hno ⟨z, hz, hs⟩) (γ := γ) fun t => rfl
    exact hnull x hx
  have honly : ∀ z ∈ Jordan.inside (range c), z ∈ spots → z = p := fun z hz hs => by
    refine LevelFrame.eq_zero_of_mem_cell hc hper hsimple (Or.inl hz) (Or.inl hpin) ?_
    by_contra hne
    exact Φ.not_isPreconnected_of_two_spots X.hasPlaneCharts hc hper hoff hsimple hrange hp hs hpin
      hz hne hsep
  obtain ⟨d, δ, hd, hδ, hhom⟩ :=
    Φ.exists_loopHomotopic_bank hc hper hoff hsimple hp hpin honly (γ := γ) fun t => rfl
  -- run once
  have hd1 : d = 1 ∨ d = -1 := by
    rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with rfl | h
    · refine absurd ?_ (hnull (δ 0))
      rwa [show δ = fun _ => δ 0 from funext fun t => Subtype.ext (by simp [hδ])] at hhom
    · exact h
  have hδc : Continuous δ := by
    obtain ⟨H, hH, -, h1, -⟩ := hhom
    exact (hH.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t))).congr h1
  have hδp : Periodic δ 1 := fun t => Subtype.ext (by
    rw [hδ, hδ]
    congr 1
    exact Circle.exp_eq_exp.2 ⟨d, by ring⟩)
  have hδi : ∀ s t, δ s = δ t → ∃ j : ℤ, t = s + j := fun s t h => by
    have h' := congrArg Subtype.val h
    rw [hδ, hδ] at h'
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Φ.injective_bank p hp h')
    refine ⟨-(d * j), ?_⟩
    push_cast
    have hπ := Real.two_pi_pos
    rcases hd1 with rfl | rfl <;> push_cast at hj ⊢ <;> nlinarith
  have hδr : range δ = Subtype.val ⁻¹' D := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      show (δ t : M) ∈ D
      rw [hδ]
      exact ((Φ.range_bank p hp).le (mem_range_self _)).1
    · intro hx
      obtain ⟨u, hu⟩ := (Φ.range_bank p hp).ge (⟨hx, x.2⟩ : (x : M) ∈ D ∩ L)
      obtain ⟨a, rfl⟩ := Circle.exp_surjective u
      refine ⟨d * (a / (2 * Real.pi)), Subtype.ext ?_⟩
      rw [hδ, ← hu]
      congr 2
      rcases hd1 with rfl | rfl <;> push_cast <;> field_simp
  obtain ⟨H, hHc, hH0, hH1⟩ := Surface.exists_family_of_loopHomotopic hgen hδc hδp hδi hγc hγp hγi
    (fun x hx => hnull x (hhom.trans hx)) hhom.symm
  obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move H hHc hH0
  refine ⟨k '' D, k '' F, hkF _ _ hDF, ?_⟩
  rw [hδr, hγr] at hH1
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hxL⟩
    rw [← hkL] at hxL
    have hyL := k.injective.mem_set_image.1 hxL
    have h := hH1.le (mem_image_of_mem _ (show (⟨y, hyL⟩ : L) ∈ Subtype.val ⁻¹' D from hy))
    refine ⟨?_, hkL ▸ mem_image_of_mem k hyL⟩
    rw [show k y = (H 1 ⟨y, hyL⟩ : M) from hk ⟨y, hyL⟩]
    exact h
  · rintro ⟨hxE, hxL⟩
    obtain ⟨y, hy, hyx⟩ := hH1.ge (show (⟨x, hxL⟩ : L) ∈ Subtype.val ⁻¹' E from hxE)
    exact ⟨⟨y, hy, (hk y).trans (congrArg Subtype.val hyx)⟩, hxL⟩

end LevelBlocks

end Manifold3.SeifertIsotopy
