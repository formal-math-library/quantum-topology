/-
Monopoles near a generator along the ways of one turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RestingLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift

/-!
# Monopoles along the ways of a turn

In one turn about a handle the collars of one curve move once around, in several legs. We follow the
monopoles near a generator of the diagram along these legs. For large multiples of the fields there
is one at each point, up to gauge, and it is not degenerate. On the legs without a slide these
monopoles form paths.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_exists_monopole_path_turn`: the paths.
* `SeibergWitten.HeegaardPlug.exists_holds_exists_monopole_place`: the places of the slides.
* `SeibergWitten.HeegaardPlug.exists_holds_exists_monopole_turn`: all points.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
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

/-- **Paths of monopoles near a generator** along the legs of a turn that do not slide, and along
the straight way beyond them. -/
theorem exists_holds_exists_monopole_path_turn : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ SymmetricProductSpace.points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ᶠ r in atTop, ∀ k : ℕ, k < T →
        (∀ X, IsFieldFamily m r K X → ∀ u ∈ ({0, 2, 3, 5} : Set ℝ), ∃ z,
          X.IsMonopolePath (fun t => (u + t, 0)) ((F n).labelSet m ε₁ r y.1.1 k) z) ∧
        ∀ X, IsFieldFamily m r K' X →
          ∃ z, X.IsMonopolePath (fun t => (6 + t, 1)) ((F n).labelSet m ε₁ r y.1.1 k) z := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_exists_monopole_leg (s := s) hD hz hF hcl hv hwind hm hm1
    hw hA
  obtain ⟨e₂, he₂, h2⟩ :=
    exists_forall_isNondegenerate_of_isCopied hD hF hA.toIsShrinking hm hm1
  obtain ⟨e₃, he₃, h3⟩ := exists_forall_exists_monopole_path hD hF hA.toIsShrinking hm hm1
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun ε₁ hε₁ hfine y x hx j => ?_⟩
  simp only [lt_min_iff] at hε₁
  have hx' := hA.mem_points_update hx j
  have hy : y.1.1 ∈ (torus fun j => range (E.upper j)) ∩ torus fun j => range (E.lower j) :=
    ⟨y.1.2.2, y.1.2.1⟩
  have hn {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => p n :=
    .of_eventually (hp.mono fun n hn _ => hn)
  refine (((h1 ε₁ hε₁.1 hfine y _ hx' j fun d => outSlide w d (x j + w)).and
    (h1 ε₁ hε₁.1 hfine y x hx j fun d => backSlide w d (x j + w))).and
      (hn ((h2 ε₁ hε₁.2.1 hfine).and (h3 ε₁ hε₁.2.2 hfine)))).mono
        fun {n d H μ B} η N _ h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK => ?_
  obtain ⟨⟨h1, h1'⟩, h2, h3⟩ := h
  have hc := hK.isCopyWay
  have hst := hK.isStraightWay
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp0 (k : ℝ) : partOfWay K k 0 = K (k, 0) := by simp [partOfWay]
  have hp1 (k : ℝ) : partOfWay K k 1 = K (k + 1, 0) := by simp [partOfWay]
  have hσ (a b : ℝ) : ContDiff ℝ ∞ fun t : ℝ => (a + b * t, (0 : ℝ)) := by fun_prop
  have hσ' : ContDiff ℝ ∞ fun t : ℝ => (6 + t, (1 : ℝ)) := by fun_prop
  have hfield {p q : ℝ × ℝ} {z : Y} (hf : ∀ k, (K p).frame k z = (K q).frame k z)
      (hform : (K p).form = (K q).form) : (K p).field z = (K q).field z :=
    funext fun k => by rw [ExactField.field_apply, ExactField.field_apply, hf, hf, hform]
  -- the parts that rest
  have l₀ := h1 G₁ G Q hG₁ hG hQ hfit hQm hs _ _ hK.isSlide_out ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) 0 h0 hK.isStillAt_out 0 h0
    (fun t => K (1 + -1 * t, 0)) (hK.isVariantFamily.isMildPath (hσ 1 (-1))) ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) (by simp [hp0]) (by simp [hp0]) (by
      rw [show (fun y => Θ 1 0 ((Θ 1 0).symm y)) = id from
        funext fun y => (Θ 1 0).apply_symm_apply y, image_id]
      filter_upwards [hc.eventually_frame_first] with z hz t ht
      have h4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (k) :
          (K (1 + -1 * t, 0)).frame k z = G₁.frame k z := hz _ (by linarith [ht.1]) k
      have h5 (k) : (K (1 + -1 * t, 0)).frame k z = (K (1 + -1 * 0, 0)).frame k z :=
        (h4 t ht k).trans (h4 0 h0 k).symm
      exact ⟨h5, hfield h5 ((hc.form_first _ (by linarith [ht.1])).trans
        (hc.form_first _ (by norm_num)).symm)⟩)
  have l₂ := h1 G₁ G Q hG₁ hG hQ hfit hQm hs _ _ hK.isSlide_out ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) 0 h0 hK.isStillAt_out 1 h1m
    (fun t => K (2 + 1 * t, 0)) (hK.isVariantFamily.isMildPath (hσ 2 1)) ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) (by
      rw [← hK.isSlide_out.frame_eq 1, hp1]
      norm_num) (by norm_num [hp1]) (by
      have h4 (y : Y) : (Θ 1 0).symm y = y := by
        rw [hK.isSlide_out.isIsotopy.2.1]
        rfl
      simp only [h4]
      filter_upwards [hc.eventually_frame_third] with z hz t ht
      have h5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 2 + 1 * t ∈ Icc (2 : ℝ) 3 :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h6 (k) : (K (2 + 1 * t, 0)).frame k z = (K (2 + 1 * 0, 0)).frame k z :=
        (hz _ (h5 t ht) k).trans (hz _ (h5 0 h0) k).symm
      exact ⟨h6, hfield h6 ((hc.form_third _ (h5 t ht)).trans (hc.form_third _ (h5 0 h0)).symm)⟩)
  have l₄ := h1' G₀ G Q hG₀ hG hQ hfit hQm hs _ _ hK.isSlide_back ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) 1 h1m hK.isStillAt_back 0 h0
    (fun t => K (4 + 0 * t, 0)) (hK.isVariantFamily.isMildPath (hσ 4 0)) ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) (by simp [hp0]) (by simp [hp0])
    (.of_forall fun z t _ => by simp)
  have l₅ := h1' G₀ G Q hG₀ hG hQ hfit hQm hs _ _ hK.isSlide_back ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) 1 h1m hK.isStillAt_back 1 h1m
    (fun t => K (5 + 1 * t, 0)) (hK.isVariantFamily.isMildPath (hσ 5 1)) ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) (by
      rw [← hK.isSlide_back.frame_eq 1, hp1]
      norm_num) (by norm_num [hp1])
    (.of_forall fun z t ht => by
      have h4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 5 ≤ 5 + 1 * t := by linarith [ht.1]
      have h5 (k) : (K (5 + 1 * t, 0)).frame k z = (K (5 + 1 * 0, 0)).frame k z := by
        rw [hc.frame_slide' _ (by linarith [h4 t ht]), hc.frame_slide' _ (by norm_num)]
      exact ⟨h5, hfield h5 ((hc.form_last _ (h4 t ht)).trans (hc.form_last _ (h4 0 h0)).symm)⟩)
  have l₆ := h1' G₀ G Q hG₀ hG hQ hfit hQm hs _ _ hK.isSlide_back ζ
    (fun _ _ => hK.isVariantFamily.isVariant _) 1 h1m hK.isStillAt_back 1 h1m
    (fun t => K' (6 + t, 1)) (hK.isVariantFamily_straight.isMildPath hσ') ζ
    (fun _ _ => hK.isVariantFamily_straight.isVariant _)
    (by rw [hp0, hst.frame_eq, hc.frame_slide' _ le_rfl])
    (by
      rw [hp1, hst.field_eq _ (by norm_num), add_zero, (hc.finish 1).2]
      norm_num) (by
      rw [show (fun y => Θ 2 1 ((Θ 2 1).symm y)) = id from
        funext fun y => (Θ 2 1).apply_symm_apply y, image_id]
      filter_upwards [hst.eventually_field_eq] with z hz t ht
      exact ⟨fun k => by rw [hst.frame_eq, hst.frame_eq],
        (hz _ (by linarith [ht.1])).trans (hz _ (by norm_num)).symm⟩)
  -- the copies
  have hq : ContDiff ℝ ∞ fun t : ℝ => (4 - Real.smoothTransition t, (0 : ℝ)) :=
    (contDiff_const.sub Real.smoothTransition.contDiff).prodMk contDiff_const
  have l₃ := h2 _ (hK.isVariantFamily.isMildPath hq) ζ
    fun _ _ => hK.isVariantFamily.isVariant _
  have l₃' := h3 _ (hK.isVariantFamily.isMildPath (hσ 4 (-1))) ζ
    fun _ _ => hK.isVariantFamily.isVariant _
  filter_upwards [l₀, l₂, l₄, l₅, l₆, l₃, l₃'] with r l₀ l₂ l₄ l₅ l₆ l₃ l₃' k hk
  refine ⟨fun X hX => ?_, fun X hX =>
    l₆ k hk (X.comp hσ') (fun t => (hX.eq _).1) hX.direction_eq fun t _ => (hX.eq _).2⟩
  have hXm := hX.direction_eq
  have hX1 (p) := (hX.eq p).1
  have hX2 (p) := (hX.eq p).2
  rintro u (rfl | rfl | rfl | rfl)
  · obtain ⟨z, hz⟩ := l₀ k hk (X.comp (hσ 1 (-1))) (fun t => hX1 _) hXm fun t _ => hX2 _
    have h4 : X.IsMonopolePath (fun t => (1 + -1 * t, 0)) ((F n).labelSet m ε₁ r y.1.1 k) z := hz
    replace h4 := h4.reverse
    simp only [show ∀ t : ℝ, 1 + -1 * (1 - t) = 0 + t by intro; ring] at h4
    exact ⟨_, h4⟩
  · obtain ⟨z, hz⟩ := l₂ k hk (X.comp (hσ 2 1)) (fun t => hX1 _) hXm fun t _ => hX2 _
    have h4 : X.IsMonopolePath (fun t => (2 + 1 * t, 0)) ((F n).labelSet m ε₁ r y.1.1 k) z := hz
    simp only [one_mul] at h4
    exact ⟨_, h4⟩
  · obtain ⟨z₀, hz₀⟩ := l₄ k hk (X.comp (hσ 4 0)) (fun t => hX1 _) hXm fun t _ => hX2 _
    have hcop := hc.isCopied Real.smoothTransition.contDiff Real.smoothTransition.zero
      (fun s => ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩)
      (P := X.comp hq) (fun _ => hX1 _) fun _ => hX2 _
    have h4 (p : ℝ × ℝ) (hp : p = (4 + 0 * 0, 0)) : IsStationary (X.isLocalFrameOn p)
        (X.datum p).field (X.datum p).perturbation (z₀ 0) ∧
          ∀ x ∈ (F n).labelSet m ε₁ r y.1.1 k, IsStationary (X.isLocalFrameOn p)
            (X.datum p).field (X.datum p).perturbation x → (X.datum p).IsNondegenerate x ∧
              ∃ γ ∈ gaugeGroup Y,
                gaugeField (X.isLocalFrameOn p) (X.datum p).field γ (z₀ 0) = x := by
      subst hp
      refine ⟨((hz₀.1 0 h0).2.1).1.toIsStationary, fun x hx hxs => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := (hz₀.1 0 h0).2.2 x hx hxs
      exact ⟨((hz₀.1 0 h0).2.1).gaugeField hγ, γ, hγ, rfl⟩
    have h5 := l₃ (X.comp hq) (fun t => hX1 _) hXm (fun t _ => hX2 _) _ hcop y.1.1 hy k hk
      fun x hx hxs => ((h4 _ (by simp [Real.smoothTransition.zero])).2 x hx hxs).1
    have h6 (p : ℝ × ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (hp : p = (4 - Real.smoothTransition t, 0)) : ∀ x ∈ (F n).labelSet m ε₁ r y.1.1 k,
          IsStationary (X.isLocalFrameOn p) (X.datum p).field (X.datum p).perturbation x →
            (X.datum p).IsNondegenerate x := by
      subst hp
      exact h5 t ht
    obtain ⟨h7, h8⟩ := h4 (4 + -1 * 0, 0) (by norm_num)
    obtain ⟨z, -, hz⟩ := l₃' (X.comp (hσ 4 (-1))) (fun t => hX1 _) hXm
      (fun t _ => hX2 _) y.1.1 hy k hk (fun t ht => by
        obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc zero_le_one
          Real.smoothTransition.continuous.continuousOn
          (by rwa [Real.smoothTransition.zero, Real.smoothTransition.one])
        exact h6 _ t' ht' (by simp [sub_eq_add_neg])) (z₀ 0) ((hz₀.1 0 h0).1) h7
      fun x hx hxs => (h8 x hx hxs).2
    have h9 : X.IsMonopolePath (fun t => (4 + -1 * t, 0)) ((F n).labelSet m ε₁ r y.1.1 k) z := hz
    have h10 := h9.reverse
    simp only [show ∀ t : ℝ, 4 + -1 * (1 - t) = 3 + t by intro; ring] at h10
    exact ⟨_, h10⟩
  · obtain ⟨z, hz⟩ := l₅ k hk (X.comp (hσ 5 1)) (fun t => hX1 _) hXm fun t _ => hX2 _
    have h4 : X.IsMonopolePath (fun t => (5 + 1 * t, 0)) ((F n).labelSet m ε₁ r y.1.1 k) z := hz
    simp only [one_mul] at h4
    exact ⟨_, h4⟩

/-- **One monopole near a generator** at each place of the slides of a turn. -/
theorem exists_holds_exists_monopole_place : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ SymmetricProductSpace.points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ u ∈ Icc (1 : ℝ) 2 ∪ Icc 4 5, ∀ᶠ r in atTop,
        ∀ k : ℕ, k < T → ∀ X, IsFieldFamily m r K X → ∃ z,
          X.IsMonopolePath (fun _ => (u, 0)) ((F n).labelSet m ε₁ r y.1.1 k) z := by
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_exists_monopole_leg (s := s) hD hz hF hcl hv hwind hm hm1
    hw hA
  refine ⟨e₁, he₁, fun ε₁ hε₁ hfine y x hx j => ?_⟩
  have hx' := hA.mem_points_update hx j
  refine ((h1 ε₁ hε₁ hfine y _ hx' j fun d => outSlide w d (x j + w)).and
    (h1 ε₁ hε₁ hfine y x hx j fun d => backSlide w d (x j + w))).mono
      fun {n d H μ B} η N _ h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK u hu => ?_
  obtain ⟨h1, h1'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp (k t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : partOfWay K k t = K (k + t, 0) := by
    simp [partOfWay, projIcc_of_mem _ ht]
  have hmild := hK.isVariantFamily.isMildPath (γ := fun _ : ℝ => (u, (0 : ℝ))) contDiff_const
  rcases hu with hu | hu
  · have h2 : u - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    filter_upwards [h1 G₁ G Q hG₁ hG hQ hfit hQm hs _ _ hK.isSlide_out ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) 0 h0 hK.isStillAt_out (u - 1) h2
      (fun _ => K (u, 0)) hmild ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) (by
        rw [← hK.isSlide_out.frame_eq (u - 1), hp _ _ h2, add_sub_cancel])
      (by rw [hp _ _ h2, add_sub_cancel]) (.of_forall fun z t _ => by simp)] with r hr k hk X hX
    exact hr k hk (X.comp contDiff_const) (fun _ => (hX.eq _).1) hX.direction_eq
      fun _ _ => (hX.eq _).2
  · have h2 : u - 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    filter_upwards [h1' G₀ G Q hG₀ hG hQ hfit hQm hs _ _ hK.isSlide_back ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) 1 h1m hK.isStillAt_back (u - 4) h2
      (fun _ => K (u, 0)) hmild ζ
      (fun _ _ => hK.isVariantFamily.isVariant _) (by
        rw [← hK.isSlide_back.frame_eq (u - 4), hp _ _ h2, add_sub_cancel])
      (by rw [hp _ _ h2, add_sub_cancel]) (.of_forall fun z t _ => by simp)] with r hr k hk X hX
    exact hr k hk (X.comp contDiff_const) (fun _ => (hX.eq _).1) hX.direction_eq
      fun _ _ => (hX.eq _).2

/-- **One monopole near a generator** at each point of the ways of a turn. -/
theorem exists_holds_exists_monopole_turn : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ SymmetricProductSpace.points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ (H : ℝ × ℝ → ExactField (-o)) (p : ℝ × ℝ),
      H = K ∧ p.1 ∈ Icc 0 6 ∧ p.2 = 0 ∨ H = K' ∧ p = (7, 1) → ∀ᶠ r in atTop, ∀ k : ℕ, k < T →
        ∀ X, IsFieldFamily m r H X → ∃ z ∈ (F n).labelSet m ε₁ r y.1.1 k,
          (X.datum p).IsNondegenerate z ∧ ∀ x ∈ (F n).labelSet m ε₁ r y.1.1 k,
            IsStationary (X.isLocalFrameOn p) (X.datum p).field (X.datum p).perturbation x →
              ∃ γ ∈ gaugeGroup Y, gaugeField (X.isLocalFrameOn p) (X.datum p).field γ z = x := by
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_exists_monopole_path_turn (s := s) hD hz hF hcl hv hwind
    hm hm1 hw hA
  obtain ⟨e₂, he₂, h2⟩ := exists_holds_exists_monopole_place (s := s) hD hz hF hcl hv hwind hm hm1
    hw hA
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ε₁ hε₁ hfine y x hx j =>
    ((h1 ε₁ (hε₁.trans_le (min_le_left _ _)) hfine y x hx j).and
      (h2 ε₁ (hε₁.trans_le (min_le_right _ _)) hfine y x hx j)).mono
        fun {n d H μ B} η N _ h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK H p hp => ?_⟩
  have h1 := h.1 G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK
  rcases hp with ⟨rfl, hp, hp0⟩ | ⟨rfl, hp⟩
  · obtain ⟨u, v⟩ := p
    subst hp0
    by_cases hu : u ∈ Icc (1 : ℝ) 2 ∪ Icc 4 5
    · filter_upwards [h.2 G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ H K' hK u hu] with r hr k hk X hX
      obtain ⟨z, hz, -⟩ := hr k hk X hX
      exact ⟨z 0, hz 0 (left_mem_Icc.2 zero_le_one)⟩
    · obtain ⟨u₀, hu₀, t, ht, rfl⟩ : ∃ u₀ ∈ ({0, 2, 3, 5} : Set ℝ), ∃ t ∈ Icc (0 : ℝ) 1,
          u₀ + t = u := by
        simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hu hp
        obtain h2 | h2 := le_or_gt u 1
        · exact ⟨0, by simp, u, ⟨hp.1, h2⟩, zero_add u⟩
        obtain h3 | h3 := le_or_gt u 3
        · exact ⟨2, by simp, u - 2, ⟨by linarith [hu.1 h2.le], by linarith⟩, by ring⟩
        obtain h4 | h4 := le_or_gt u 4
        · exact ⟨3, by simp, u - 3, ⟨by linarith, by linarith⟩, by ring⟩
        · exact ⟨5, by simp, u - 5, ⟨by linarith [hu.2 h4.le], by linarith [hp.2]⟩, by ring⟩
      filter_upwards [h1] with r hr k hk X hX
      obtain ⟨z, hz, -⟩ := (hr k hk).1 X hX u₀ hu₀
      exact ⟨z t, hz t ht⟩
  · obtain rfl : p = (6 + 1, 1) := hp.trans (by norm_num)
    filter_upwards [h1] with r hr k hk X hX
    obtain ⟨z, hz, -⟩ := (hr k hk).2 X hX
    exact ⟨z 1, hz 1 (right_mem_Icc.2 zero_le_one)⟩

end SeibergWitten.HeegaardPlug
