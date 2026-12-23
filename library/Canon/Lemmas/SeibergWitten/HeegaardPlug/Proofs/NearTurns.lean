/-
Monopoles near explicit pairs on the legs of a turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.NearLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift

/-!
# Monopoles near explicit pairs on the legs of a turn

In one turn about a handle the collars of one curve move once around, in several legs. On the legs
without a slide nothing moves near the lines of a generator. So the monopoles near this generator
stay near the explicit pair at the beginning of the leg.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_hasNearPaths_turn`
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
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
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

/-- **Monopoles on the resting legs of a turn.** The leg `D` rests near `C`, and so it has monopoles
near explicit pairs over each compact set `B` around `C` where it rests, too. The first leg runs
backwards. -/
theorem exists_holds_hasNearPaths_turn : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ SymmetricProductSpace.points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → MapsTo ψ (Icc 0 1)
      (Icc 0 1) → ψ 0 = 0 → ψ 1 = 1 → ∀ (D : ℝ → ExactField (-o)) (C : Set Y),
      (D = fun t => K (ψ (1 - t), 0)) ∧ C = N.calm y.1.1 (Function.update x j (x j + w)) j ∨
      (D = fun t => K (2 + ψ t, 0)) ∧ C = Θ 1 1 '' N.calm y.1.1 (Function.update x j (x j + w)) j ∨
      (D = fun t => K (5 + ψ t, 0)) ∧ C = N.calm y.1.1 x j ∨
      (D = fun t => K' (6 + ψ t, 1)) ∧ C = N.calm y.1.1 x j →
      (∀ᶠ y in 𝓝ˢ C, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, (D t).frame i y = (D 0).frame i y) ∧ (D t).field y = (D 0).field y) ∧
      ∀ B₀ B, IsCompact B → B₀ ⊆ B → C ⊆ interior B₀ → (∀ᶠ y in 𝓝ˢ B, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, (D t).frame i y = (D 0).frame i y) ∧ (D t).field y = (D 0).field y) →
      ∀ k : ℕ, k < T → (F n).HasNearPaths m ε₁ y.1.1 k D B₀ B := by
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_hasNearPaths_leg (s := s) hD hz hF hcl hv hwind hm hm1 hw hA
  refine ⟨e₁, he₁, fun ε₁ hε₁ hfine y x hx j => ?_⟩
  have hx' := hA.mem_points_update hx j
  refine ((h1 ε₁ hε₁ hfine y _ hx' j fun d => outSlide w d (x j + w)).and
    (h1 ε₁ hε₁ hfine y x hx j fun d => backSlide w d (x j + w))).mono
      fun {n d H μ B} η N _ h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK ψ hψ hψ1 hψ0 hψ₁ => ?_
  obtain ⟨h1, h1'⟩ := h
  have hc := hK.isCopyWay
  have hst := hK.isStraightWay
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp0 (k : ℝ) : partOfWay K k 0 = K (k, 0) := by simp [partOfWay]
  have hp1 (k : ℝ) : partOfWay K k 1 = K (k + 1, 0) := by simp [partOfWay]
  have hfield {p q : ℝ × ℝ} {z : Y} (hf : ∀ k, (K p).frame k z = (K q).frame k z)
      (hform : (K p).form = (K q).form) : (K p).field z = (K q).field z :=
    funext fun k => by rw [ExactField.field_apply, ExactField.field_apply, hf, hf, hform]
  rintro D C (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · have h2 : ∀ᶠ z in 𝓝ˢ (N.calm y.1.1 (Function.update x j (x j + w)) j), ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, (K (ψ (1 - t), 0)).frame i z = (K (ψ (1 - 0), 0)).frame i z) ∧
          (K (ψ (1 - t), 0)).field z = (K (ψ (1 - 0), 0)).field z := by
      have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ (1 - t) ≤ 1 :=
        (hψ1 ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
      filter_upwards [hc.eventually_frame_first] with z hz t ht
      have h4 (k) := (hz _ (h3 t ht) k).trans (hz _ (h3 0 h0) k).symm
      exact ⟨h4, hfield h4 ((hc.form_first _ (h3 t ht)).trans (hc.form_first _ (h3 0 h0)).symm)⟩
    refine ⟨h2, fun B₀ B hB hB₀ hCB hBr k hk => ?_⟩
    exact h1 G₁ G Q hG₁ hG hQ hfit hQm hs _ _ hK.isSlide_out ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) 0 h0 hK.isStillAt_out 0 h0
      (fun t => K (ψ (1 - t), 0)) (hK.isVariantFamily.isMildPath (by fun_prop)) ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) (by simp [hp0, hψ₁]) (by simp [hp0, hψ₁]) B₀ B hB
      hB₀ (by rwa [show (fun y => Θ 1 0 ((Θ 1 0).symm y)) = id from
        funext fun y => (Θ 1 0).apply_symm_apply y, image_id]) hBr k hk
  · have h4 (y : Y) : (Θ 1 0).symm y = y := by
      rw [hK.isSlide_out.isIsotopy.2.1]
      rfl
    have h5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 2 + ψ t ∈ Icc (2 : ℝ) 3 :=
      ⟨by linarith [(hψ1 ht).1], by linarith [(hψ1 ht).2]⟩
    refine ⟨?_, fun B₀ B hB hB₀ hCB hBr k hk => ?_⟩
    · filter_upwards [hc.eventually_frame_third] with z hz t ht
      have h6 (k) := (hz _ (h5 t ht) k).trans (hz _ (h5 0 h0) k).symm
      exact ⟨h6, hfield h6 ((hc.form_third _ (h5 t ht)).trans (hc.form_third _ (h5 0 h0)).symm)⟩
    · exact h1 G₁ G Q hG₁ hG hQ hfit hQm hs _ _ hK.isSlide_out ζ
        (fun _ _ => hK.isVariantFamily.isVariant _) 0 h0 hK.isStillAt_out 1 h1m
        (fun t => K (2 + ψ t, 0)) (hK.isVariantFamily.isMildPath (by fun_prop)) ζ
        (fun _ _ => hK.isVariantFamily.isVariant _) (by
          rw [← hK.isSlide_out.frame_eq 1, hp1]
          norm_num [hψ0]) (by norm_num [hp1, hψ0]) B₀ B hB hB₀
        (by simpa only [h4] using hCB) hBr k hk
  · have h4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 5 ≤ 5 + ψ t := by linarith [(hψ1 ht).1]
    have h5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Y) (k) :
        (K (5 + ψ t, 0)).frame k z = (K (5 + ψ 0, 0)).frame k z := by
      rw [hc.frame_slide' _ (by linarith [h4 t ht]), hc.frame_slide' _ (by linarith [h4 0 h0])]
    refine ⟨.of_forall fun z t ht => ⟨h5 t ht z, hfield (h5 t ht z)
      ((hc.form_last _ (h4 t ht)).trans (hc.form_last _ (h4 0 h0)).symm)⟩,
      fun B₀ B hB hB₀ hCB hBr k hk => ?_⟩
    exact h1' G₀ G Q hG₀ hG hQ hfit hQm hs _ _ hK.isSlide_back ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) 1 h1m hK.isStillAt_back 1 h1m
      (fun t => K (5 + ψ t, 0)) (hK.isVariantFamily.isMildPath (by fun_prop)) ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) (by
        rw [← hK.isSlide_back.frame_eq 1, hp1]
        norm_num [hψ0]) (by norm_num [hp1, hψ0]) B₀ B hB hB₀
      (by rwa [show (fun y => Θ 2 1 ((Θ 2 1).symm y)) = id from
        funext fun y => (Θ 2 1).apply_symm_apply y, image_id]) hBr k hk
  · refine ⟨?_, fun B₀ B hB hB₀ hCB hBr k hk => ?_⟩
    · filter_upwards [hst.eventually_field_eq] with z hz t ht
      exact ⟨fun k => by rw [hst.frame_eq, hst.frame_eq],
        (hz _ (by linarith [(hψ1 ht).1])).trans (hz _ (by linarith [(hψ1 h0).1])).symm⟩
    · exact h1' G₀ G Q hG₀ hG hQ hfit hQm hs _ _ hK.isSlide_back ζ
        (fun _ _ => hK.isVariantFamily.isVariant _) 1 h1m hK.isStillAt_back 1 h1m
        (fun t => K' (6 + ψ t, 1)) (hK.isVariantFamily_straight.isMildPath (by fun_prop)) ζ
        (fun _ _ => hK.isVariantFamily_straight.isVariant _)
        (by rw [hp0, hst.frame_eq, hc.frame_slide' _ le_rfl])
        (by
          rw [hp1, hst.field_eq _ (by linarith [(hψ1 h0).1]), hψ0, add_zero, (hc.finish 1).2]
          norm_num) B₀ B hB hB₀
        (by rwa [show (fun y => Θ 2 1 ((Θ 2 1).symm y)) = id from
          funext fun y => (Θ 2 1).apply_symm_apply y, image_id]) hBr k hk

end SeibergWitten.HeegaardPlug
