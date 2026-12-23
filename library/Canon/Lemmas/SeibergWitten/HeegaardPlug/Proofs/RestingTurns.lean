/-
Legs of a turn about a handle that rest near a static end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CalmSets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GoodZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegAngles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.NearTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLeg

/-!
# Resting legs of a turn

In one turn about a handle the collars of one curve move once around, in several legs. Three of them
begin at static ends and have no slide: the first one, read backwards, the third one and the last
one. On these legs nothing moves near the static end, and the monopoles near it move with the leg.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsWithScale_isRestingLeg`: **they are resting legs.**
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hD hz hF hcl hv hwind hm hm1 hw hA

/-- **Resting legs exist.** On three legs `D` of a turn about the handle `j` nothing moves near the
static end where the leg begins, and near the places where two copies of the plug are exchanged. The
first leg runs backwards. -/
theorem exists_holdsWithScale_isRestingLeg (Ω : StripSigns E or P ν δ₀)
    (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ) : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ points y.1.1) → ∀ j,
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ D : ℝ → ExactField (-o),
      (D = fun t => K (1 - t, 0)) ∨ (D = fun t => K (2 + t, 0)) ∨ (D = fun t => K' (6 + t, 1)) →
      ∃ B₀ B, ∀ {n₀ : ℕ} (l : N.StripLabel Ω σ n₀ m), l.1.2 = 0 → l.1.1.1.frame = (D 0).frame →
        l.1.1.1.field = (D 0).field → l.1.1.2.1 = y.1 → l.1.1.2.2 < T →
        N.IsEndCurve Ω σ (k n σ) m l.1.1 l.curve → l.IsRestingLeg ε₁ D B₀ B := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_hasNearPaths_turn (s := s) hD hz hF hcl hv hwind hm hm1 hw hA
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine y x hx j => ?_⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hy : y.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨y.1.2.2, y.1.2.1⟩
  -- the handles are those of the scale, with higher barriers
  have hraised : HoldsWithScale F w A P ν ε δ fun {_ _ H _ _} σ _ _ =>
      σ.handle.IsRaised H σ.left σ.right :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ => .of_forall
      fun _ => .of_forall fun _ _ hH _ => .of_forall fun _ => .of_forall fun _ => .of_forall
        fun _ _ _ => hH⟩
  refine ((((h ε₁ hε₁ hfine y x hx j).and (hA.holds_exists_page_eq hF hD hw hy hx)).and
    ((hA.holds_isClosed_calm hF hD hw hwind hy hx).and (hA.holds_isClosed_calm hF hD hw hwind hy
      (hA.mem_points_update hx j)))).holdsWithScale.and hraised).mono
        fun {n d H μ B} σ η N hN G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK D hDK => ?_
  obtain ⟨⟨⟨h, hd, -, hB, -⟩, hcalm, hcalm'⟩, hH⟩ := hN
  have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (lt_add_one d)]
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius.monotone hd]
  have hr : σ.right + σ.room ≤ H.radius 0 := by
    rw [hH.radius_eq]
    linarith [σ.hasLongRay.add_le_tubeLength, σ.handle.tubeLength_le_core,
      σ.handle.le_radius 0 le_rfl]
  have hBc : H.core < B := (H.le_radius 0 le_rfl).trans_lt hB0
  -- the way, and the calm points
  obtain ⟨hDm, C, hC, hCs, hDC⟩ : IsMildPath D ∧ ∃ C : Set Y, IsClosed C ∧
      closure (N.exchangeRoom σ) ⊆ C ∧
      ((D = fun t => K (id (1 - t), 0)) ∧ C = N.calm y.1.1 (Function.update x j (x j + w)) j ∨
      (D = fun t => K (2 + id t, 0)) ∧ C = Θ 1 1 '' N.calm y.1.1 (Function.update x j (x j + w)) j ∨
      (D = fun t => K (5 + id t, 0)) ∧ C = N.calm y.1.1 x j ∨
      (D = fun t => K' (6 + id t, 1)) ∧ C = N.calm y.1.1 x j) := by
    obtain rfl | rfl | rfl := hDK
    · exact ⟨hK.isVariantFamily.isMildPath (γ := fun t => (1 - t, 0)) (by fun_prop), _,
        hcalm' G₁ hG₁ j, N.closure_exchangeRoom_subset_calm hr hB0, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨hK.isVariantFamily.isMildPath (γ := fun t => (2 + t, 0)) (by fun_prop), _,
        (Θ 1 1).toHomeomorph.isClosedMap _ (hcalm' G₁ hG₁ j),
        hK.isSlide_out.closure_exchangeRoom_subset hr hBd hB0 1, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hK.isVariantFamily_straight.isMildPath (γ := fun t => (6 + t, 1)) (by fun_prop), _,
        hcalm G₀ hG₀ j, N.closure_exchangeRoom_subset_calm hr hB0, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
  obtain ⟨hrest, hnear⟩ := h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK id contDiff_id
    (mapsTo_id _) rfl rfl D C hDC
  -- the sets where nothing moves
  obtain ⟨O, hO, hCO, hDO⟩ := eventually_nhdsSet_iff_exists.1 hrest
  obtain ⟨B₁, hB₁, hCB₁, hB₁O⟩ := exists_compact_between hC.isCompact hO hCO
  obtain ⟨B₀, hB₀, hB₁B₀, hB₀O⟩ := exists_compact_between hB₁ hO hB₁O
  obtain ⟨B', hB', hB₀B', hB'O⟩ := exists_compact_between hB₀ hO hB₀O
  have hrest' := eventually_nhdsSet_iff_exists.2 ⟨O, hO, hB'O, hDO⟩
  have hCB₀ : C ⊆ interior B₀ := hCB₁.trans (interior_subset.trans hB₁B₀)
  refine ⟨B₀, B', fun {n₀} l hl hlf hlF hly hlT hlX => ?_⟩
  have hnear' {B₂ : Set Y} (h1 : B₂ ⊆ B') (h2 : C ⊆ interior B₂) :
      (F n).HasNearPaths m ε₁ l.1.1.2.1.1 l.1.1.2.2 D B₂ B' :=
    hly ▸ hnear B₂ B' hB' h1 h2 hrest' l.1.1.2.2 hlT
  exact
  { turns_eq := hl
    frame_eq := hlf
    field_eq := hlF
    isCompact := hB'
    isCompact₀ := hB₀
    subset_interior := hB₀B'
    eventually_eq := hrest'
    contMDiff_field := hDm.isSmoothFunctionFamily_field
    eq_zero := fun _ _ hz => hK.eq_zero_of_restingLeg hBc hDK hz
    closure_zeros_subset := fun hZ => (closure_minimal (fun z hz => interior_subset
      (hlX.mem_interior hZ hm hm1 hDm hlf.symm hlF.symm ((hF.isFine_iff n).2 hfine)
        (hnear' (hB₁B₀.trans (interior_subset.trans (hB₀B'.trans interior_subset))) hCB₁)
          hz.1 hz.2)) hB₁.isClosed).trans hB₁B₀
    closure_exchangeRoom_subset := hCs.trans hCB₀
    hasNearPaths := hnear' (hB₀B'.trans interior_subset) hCB₀
    exists_le := hK.exists_le_of_restingLeg hD.lt hBc hG₀.frame_eq hG₁.frame_eq hDK }

end SeibergWitten.HeegaardPlug
