/-
The calm points of a turn about a handle are a closed set around the exchange of two copies.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CalmPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide

/-!
# The set of calm points

On many legs of a turn about a handle nothing moves near the calm points. They are a closed set, and
it contains the places where two copies of the manifold exchange their fields.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.holds_isClosed_calm`: the set of calm points is closed.
* `SeibergWitten.HeegaardPlug.AlignedField.closure_exchangeRoom_subset_calm`: the exchange.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.closure_exchangeRoom_subset`: the exchange after
  a slide.
-/

open Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g}

/-- The places of the exchange are in the inner parts of the handles. -/
private theorem exists_eq_of_mem_closure_exchangeRoom (hs : s.right + s.room ≤ H.radius 0)
    (hB : H.radius 0 < B) {z : M} (hz : z ∈ closure (N.exchangeRoom s)) :
    ∃ i, ∃ p ∈ ball 0 (H.radius 0), p ∈ ball 0 B ∧ N.handle i p = z := by
  have h1 : IsClosed {z | N.roomCutoff s z = 1} :=
    isClosed_eq (N.contMDiff_roomCutoff s (hs.trans hB.le)).continuous continuous_const
  have h2 : N.roomCutoff s z = 1 := closure_minimal interior_subset h1 hz
  obtain ⟨i, p, hp, hp', rfl⟩ := N.exists_of_roomCutoff_ne_zero s (h2 ▸ one_ne_zero)
  exact ⟨i, p, ball_subset_ball hs (s.roomBox_subset (s.tsupport_roomPart_subset
    (subset_tsupport _ hp'))), hp, rfl⟩

/-- **The exchange of two copies is calm.** -/
theorem closure_exchangeRoom_subset_calm (hs : s.right + s.room ≤ H.radius 0)
    (hB : H.radius 0 < B) : closure (N.exchangeRoom s) ⊆ N.calm y x j := fun z hz => by
  obtain ⟨i, p, hp, hpB, rfl⟩ := exists_eq_of_mem_closure_exchangeRoom hs hB hz
  obtain rfl | hij := eq_or_ne i j
  · exact .inl (.inr ⟨p, ball_subset_closedBall hp, rfl⟩)
  · exact .inr fun h => disjoint_left.1 (N.disjoint hij)
      (.inl ((N.handle i).map_source ((N.isScaled i).source_eq ▸ hpB))) (.inl h)

/-- **The exchange of two copies is calm after a slide**, too. -/
theorem IsSlide.closure_exchangeRoom_subset {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K : ℝ → ExactField o} (h : N.IsSlide j E Θ K) (hs : s.right + s.room ≤ H.radius 0)
    (hB : H.radius d + 1 ≤ B) (hB0 : H.radius 0 < B) (t : ℝ) :
    closure (N.exchangeRoom s) ⊆ Θ t '' N.calm y x j := fun z hz => by
  refine ⟨z, closure_exchangeRoom_subset_calm hs hB0 hz, (h.eq_of_notMem z ?_).1 t⟩
  rintro ⟨q, hq, hqz⟩
  obtain ⟨i, p, hp, hpB, rfl⟩ := exists_eq_of_mem_closure_exchangeRoom hs hB0 hz
  have hqB := (N.isScaled j).source_eq ▸ h.isFlat.part_subset hB hq
  have hpB := (N.isScaled i).source_eq ▸ hpB
  obtain rfl | hij := eq_or_ne i j
  · obtain rfl := (N.handle i).injOn hqB hpB hqz
    have h1 : H.radius 0 < ‖q‖ := (H.strictMono_radius (by linarith [h.isFlat.one_le])).trans_le
      (hq.1.1.trans (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        exact Real.sqrt_le_sqrt (by simp [sq_nonneg])))
    exact h1.not_gt (mem_ball_zero_iff.1 hp)
  · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source hpB))
      (.inl (hqz ▸ (N.handle j).map_source hqB))

end AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The set of calm points is closed.** -/
theorem IsAligning.holds_isClosed_calm (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) :
    HoldsForFineFields F w A P ν ε δ fun η N => ∀ G, N.IsStill η x' G →
      ∀ j, IsClosed (N.calm x x' j) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |x' j|
  refine ((hA.holds_isGuided_const hD hw one_pos one_pos fun _ => abs_nonneg C).and
    (hA.holds_sizes hF hD hwind one_half_pos)).mono fun {n d H μ B} η N _ h G hG j => ?_
  obtain ⟨⟨K, h1⟩, hd, hB, hμ, hε, -, hpage, -⟩ := h
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius (by linarith : 0 < d + 1)]
  have hs : closedBall 0 (H.radius 0) ⊆ (N.handle j).source :=
    (closedBall_subset_ball hB0).trans (N.isScaled j).source_eq.ge
  have h2 := (h1 x x' G hx (fun j => ⟨hx' j, (hC j).trans (le_abs_self C)⟩) hG).2.2
  refine (IsClosed.union ?_ ?_).union (N.handle j).open_target.isClosed_compl
  · exact (AlignedField.isClosed_surface (h2.isMovingCurve_const hD (hA.isClosed n) hpage hx one_pos
      hμ.1 ⟨hA.pos_left n, hε⟩ hd hB)).preimage (Continuous.prodMk_right 0)
  · exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((N.handle j).continuousOn.mono hs)).isClosed

end SeibergWitten.HeegaardPlug
