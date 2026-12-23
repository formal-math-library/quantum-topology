/-
The limit currents of lines that stay at a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurrents

/-!
# The room of a generator

The early and the late label of a solution are the same, and it follows a constant disc. Its field
may move in the time. Then the zeros of its limits lie in a room about the lines of this generator,
and on the short orbit.

## Main definition and result

* `SeibergWitten.HeegaardPlug.AlignedField.room`: the room.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_vanishesOn`: the limits.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Collar

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The closed strips of a collar are compact. -/
private theorem IsCollar.isCompact_image {C : Set S} {w δ : ℝ} {P : ℂ → S} (h : IsCollar C w δ P)
    (hw : 0 < w) {r : ℝ} (hr : r < δ) : IsCompact (P '' {z | |z.im| ≤ r}) := by
  have h1 : P '' {z | |z.im| ≤ r} = P '' (Icc 0 w ×ℂ Icc (-r) r) := by
    refine subset_antisymm ?_ (image_mono fun z hz => abs_le.2 hz.2)
    rintro _ ⟨z, hz : |z.im| ≤ r, rfl⟩
    have h2 := Int.floor_le (z.re / w)
    have h3 := Int.lt_floor_add_one (z.re / w)
    rw [le_div_iff₀ hw] at h2
    rw [div_lt_iff₀ hw] at h3
    have h4 : |(z - ⌊z.re / w⌋ * w).im| ≤ r := by simpa using hz
    refine ⟨z - ⌊z.re / w⌋ * w, ⟨⟨?_, ?_⟩, abs_le.1 h4⟩,
      (h.eq_iff _ _ (h4.trans_lt hr) (hz.trans_lt hr)).2 ⟨⌊z.re / w⌋, by ring⟩⟩ <;>
      simp <;> linarith
  rw [h1]
  exact (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (h.contMDiffOn.continuousOn.mono fun z hz => (abs_le.2 hz.2).trans_lt hr)

end Collar

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The points of the flat balls of radius `r` behind the pages, the pages of the points of `U`, and
the pages near the edges in the collars of width `ε'`, up to the depth `s`. -/
def AlignedField.room {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (r ε' s : ℝ) (U : Set S)
    (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) : Set M :=
  N.back r 0 φ ∪ F.page '' {q | q ∈ F.page.source ∧ q.2 ∈ Ioo (1 + ε) (2 - ε) ∧ (q.1 ∈ U ∨
    (q.2 < 1 + s ∧ ∃ j, q.1 ∈ P (.inl j) '' {z | |z.im| < ε'}) ∨
      2 - s < q.2 ∧ ∃ j, q.1 ∈ P (.inr j) '' {z | |z.im| < ε'})}

variable {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hshort

/-- **Lines that stay at a generator**: off the room of its lines the limit currents vanish, also if
the lines are moved in the time. -/
theorem exists_forall_exists_vanishesOn (x : J) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∀ U : Set S, IsOpen U → (∀ p ∈ points (q x), p ∈ U) →
    ∀ ε' > 0, ∀ s₁ > 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n _ _ _ _} _ N =>
        ∀ (G : ℝ → ExactField o) (G₁ G₂ : ExactField o) (v : (y : M) → TangentSpace (𝓡 3) y),
          IsMovingField G (A n) G₁ G₂ → (∀ y ∉ A n, G₁.form y = (F n).form y ∧
            ∀ k, G₁.frame k y = (F n).frame k y) → direction G₁.isFrame v = d →
          ∀ (k : ℕ) (E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (Q : PathSequence o),
            (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ V (.const _ (q x)) (x, k) (x, k) Q →
          ∀ (z : ℕ → ℝ → MonopoleFloer.Field M) (R : ℕ → ℝ),
            (∀ i, Q.path i = scaledPath (Q.strength i) (z i)) → (∀ i, 0 ≤ R i) →
          ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ) (F₀ : ℝ → M → Fin 3 → ℝ), StrictMono φ →
            (s = 0 ∨ Tendsto s atTop atBot ∨ Tendsto s atTop atTop) →
            (∀ t, ∀ y ∉ A n, F₀ t y = (F n).field y) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (l : Ultrafilter ℕ)
            (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
            (Λ : PathForm M →ₗ[ℝ] ℝ), (l : Filter ℕ) ≤ atTop →
            (∀ i, IsZeroForm G₁.isFrame v (fun t => Q.strength (φ (ψ i)) •
              stoppedField G G₁ G₂ (R (φ (ψ i))) (t + s (ψ i)))
                (fun t => z (φ (ψ i)) (t + s (ψ i))) (τ i)) →
            TendsToCurrent G₁.frame F₀ l τ Λ → IsPositiveCurrent G₁.frame F₀ Λ →
              ∀ y ∉ N.room (ρ / 2) ε' s₁ U (Sum.elim (F 0).lower (F 0).upper),
                (k ≠ 0 → ∀ t, (F n).short (t, 0) ≠ y) →
                  ∃ W ∈ 𝓝 y, VanishesOn F₀ Λ (univ ×ˢ W) := by
  classical
  have hx := hqT x
  have hrad := (F 0).short.radius_pos
  have hδ₀ := hA.pos
  have hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q x)
      (.const _ (q x)) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hu0 (p : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) (q x)) p = q x := by
    unfold stripForm diskExtension
    split <;> rfl
  obtain ⟨ε₁, hε₁, hlim⟩ := exists_forall_exists_limit hD hF hA hd hd1 hqT hshort hu
    (PlaneModel.isHolomorphicDisk_constDisk _ _) C₀
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine c₀ D₀ hc₀ => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ
  refine .of_forall fun δ₁ U hU hxU ε' hε' s₁ hs₁ => ?_
  obtain ⟨Z, hZ, hZF, hZu, s₂, hs₂, hcov⟩ := exists_isCompact_cover (F 0) hD ht (half_pos hρ.1)
    ⟨half_pos hrad, half_le_self hrad.le⟩ hu
  -- the points near the generator
  have hball : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))).isClosed
  obtain ⟨U₁, hU₁, hxU₁, hU₁U⟩ := normal_exists_closure_subset (s := {p | p ∈ points (q x)})
    (Multiset.finite_toSet _).isClosed (hU.inter hball.isOpen_compl) fun p hp => ⟨hxU p hp, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points hx hp).1
      exact fun h => (hD.disjoint_lower j).notMem_of_mem_left hj
        (image_mono (closedBall_subset_closedBall one_le_two) h)⟩
  have hO : {p : SymmetricProductSpace S g × SymmetricProductSpace S g | p.2 = q x →
      ∀ p' ∈ points p.1, p' ∈ U₁} ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨w, w'⟩ hw'
    obtain rfl : w = w' := hw'
    by_cases hw : w = q x
    · exact (continuous_fst.continuousAt.eventually_mem ((isOpen_setOf_forall_mem hU₁).mem_nhds
        (by subst hw; exact fun p hp => hxU₁ hp))).mono fun p hp _ => hp
    · exact (continuous_snd.continuousAt.eventually_ne hw).mono fun p hp h => (hp h).elim
  obtain ⟨ε'', hε'', hε''1⟩ := exists_between (lt_min hε' hδ₀)
  rw [lt_min_iff] at hε''1
  obtain ⟨s₃, hs₃, hlim⟩ := hlim _ hO ε'' ⟨hε'', hε''1.2.le⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_between (lt_min hs₁ hs₃)
  rw [lt_min_iff] at hs₀'
  obtain ⟨V, hV, hlim⟩ := hlim s₀ ⟨hs₀, hs₀'.2⟩ Z hZ hZF hZu ε₀ hε₀ hfine c₀ D₀ hc₀
  obtain ⟨s, hs, hss⟩ : ∃ s ∈ Ioo (0 : ℝ) (1 / 4), s ≤ s₂ :=
    ⟨min (1 / 8) s₂, ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, min_le_right _ _⟩
  -- large numbers
  have hAZ : ∀ᶠ n in atTop, ∀ x ∈ Z, x ∉ A n := by
    have h1 : ∀ᶠ p : ℕ × M in atTop ×ˢ 𝓝ˢ Z, p.2 ∉ A p.1 :=
      hZ.mem_prod_nhdsSet_of_forall fun x hx => hA.eventually_notMem x (.inl (.inl (hZF hx)))
    exact h1.curry.mono fun n hn x hx => hn.self_of_nhdsSet x hx
  have hprod : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
      (F 0).page q ∉ A n := hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1
  refine ⟨V, hV, (holdsInBalls_of_eventually (hlim.and
    ((hA.toIsShrinking.eventually_disjoint_inner hF hD hshort hprod).and
      ((hA.tendsto.eventually_lt_const hs.1).and (hAZ.and (hA.eventually_time s hs.1)))))
    (f := fun _ => 1) fun _ => one_pos).mono ?_⟩
  rintro n d' H μ B' η N - ⟨⟨hlim, hdis, hεs, hAZ, htime⟩, -⟩
  intro G G₁ G₂ v hG hGF hdir k E Q hQ z R hz hR s' φ F₀ hφ hs' hF₀
  obtain ⟨i, u', hsu, hu'⟩ : ∃ (i : Fin 2) (u' : ℂ → SymmetricProductSpace S g),
      (s' = 0 ∧ i = 0 ∧ (u' = fun ζ => stripForm (.const _ (q x)) (ζ.re, ζ.im)) ∨
        Tendsto s' atTop (![atBot, atTop] i) ∧ u' = fun _ => q (![x, x] i)) ∧
          ∀ ζ, u' ζ = q x := by
    obtain rfl | hs' | hs' := hs'
    exacts [⟨0, _, .inl ⟨rfl, rfl, rfl⟩, fun _ => hu0 _⟩, ⟨0, _, .inr ⟨hs', rfl⟩, fun _ => rfl⟩,
      ⟨1, _, .inr ⟨hs', rfl⟩, fun _ => rfl⟩]
  obtain ⟨ψ, hψ, h⟩ := hlim (fun _ => k) (fun _ => E) (fun _ => Q) (by
    rw [sub_self]
    exact hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun j h => disjoint_left.1
      (hD.disjoint_lower j) h ⟨0, by simp, rfl⟩) hx rfl) (fun _ => hQ) φ hφ s' i u' hsu
  obtain ⟨h1, N', B₁, E', U', hL, hU', hZ', hp⟩ := h 0
  refine ⟨ψ, hψ, fun l τ Λ hl hτ hΛ hΛp => ?_⟩
  have hAn := hA.isClosed n
  have hFA := (hA.handles_subset n).trans interior_subset
  have hT := hD.lt
  -- the two-forms of the zeros
  have hfield (E : ExactField o) (hE : ∀ y ∉ A n, E.form y = (F n).form y)
      (hE' : E.frame = G₁.frame) (y : M) (hy : y ∉ A n) : E.field y = (F n).field y :=
    ExactField.field_eq_of_eventually (G := (F n).toExactField)
      (eventually_of_mem (hAn.isOpen_compl.mem_nhds hy) hE) (hE' ▸ (hGF y hy).2)
  have hG₁ := hfield G₁ (fun y hy => (hGF y hy).1) rfl
  have hsame : IsSameOn G₁.isFrame (F n).isFrame v (fun y => (F n).vector (d y) y) G₁.field
      (F n).field (A n)ᶜ :=
    ⟨hAn.isOpen_compl, fun y hy => (hGF y hy).2, fun y _ => (congrFun hdir y).trans
      (direction_sum_smul (F n).isFrame (by simpa only [dotProduct, ← sq] using hd1 y)).symm, hG₁⟩
  have hτ' : ∀ᶠ i in (l : Filter ℕ), ∀ p : ℝ × M, p.2 ∉ A n →
      τ i p = ((Q.comp (hφ.comp hψ)).shift (s' ∘ ψ)).form i p := by
    filter_upwards [hl (((Q.comp (hφ.comp hψ)).shift
      (s' ∘ ψ)).tendsto_strength.eventually_gt_atTop 0)] with i hi p hp
    have h2 := ((Q.comp (hφ.comp hψ)).shift (s' ∘ ψ)).isWindingForm i
    rw [h1.field_eq i] at h2
    refine hsame.eq_of_isZeroForm (hdir ▸ hd) (fun y => hdir ▸ hd1 y) G₁.contMDiff (fun y hy => ?_)
      (w := fun t => stoppedField G G₁ G₂ (R (φ (ψ i))) (t + s' (ψ i))) (fun t y hy => ?_) hi (hτ i)
        (z := fun t => z (φ (ψ i)) (t + s' (ψ i))) ?_ hp
    · rw [hG₁ y hy]
      exact (F n).dotProduct_self y fun h => hy (hFA h)
    · exact hG.stoppedField_mem (convex_singleton (G₁.field y)) isClosed_singleton (fun t =>
        (hfield (G t) (fun y hy => (hG.form_eq t y hy).trans (hGF y hy).1) (hG.frame_eq t) y
          hy).trans (hG₁ y hy).symm) (hR _) _
    · convert h2 using 1
      · exact funext fun y => by rw [← hQ.direction_eq]; rfl
      · exact funext fun t => (congrFun (hz (φ (ψ i))) (t + s' (ψ i))).symm
  -- the points of the pages of the limit
  let K : Set (S × ℝ) := {q | q.1 ∈ closure U₁ ∧ q.2 ∈ Icc (1 + s₀) (2 - s₀)} ∪
    ({q | q.1 ∈ ⋃ j, P (.inl j) '' {z | |z.im| ≤ ε''} ∧ q.2 ≤ 1 + s₀} ∪
      {q | q.1 ∈ ⋃ j, P (.inr j) '' {z | |z.im| ≤ ε''} ∧ 2 - s₀ ≤ q.2})
  have hK : IsClosed K := by
    have h2 (j) := ((hA.isCollar j).isCompact_image hw hε''1.2).isClosed
    exact ((isClosed_closure.preimage continuous_fst).inter (isClosed_Icc.preimage
      continuous_snd)).union ((((isClosed_iUnion_of_finite fun j => h2 (.inl j)).preimage
        continuous_fst).inter (isClosed_le continuous_snd continuous_const)).union
          (((isClosed_iUnion_of_finite fun j => h2 (.inr j)).preimage continuous_fst).inter
            (isClosed_le continuous_const continuous_snd)))
  have hUK (ζ : ℂ) (hζ : ζ.re ∈ Ioo (ε n) (1 - ε n)) (p) (hp : p ∈ points (U' ζ)) :
      (p, 2 - ζ.re) ∈ K := by
    have h2 (f : Fin g → Fin g ⊕ Fin g)
        (h : U' ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => P (f j) '' {z | |z.im| < ε''}) :
        p ∈ ⋃ j, P (f j) '' {z | |z.im| ≤ ε''} := by
      obtain ⟨p', hp', h⟩ := h
      obtain ⟨j, rfl⟩ := mem_points_mk.1 (h ▸ hp)
      obtain ⟨z, hz, h⟩ := hp' j trivial
      exact mem_iUnion.2 ⟨j, z, le_of_lt (α := ℝ) hz, h⟩
    by_cases h3 : ζ.re < s₀
    · exact .inr (.inr ⟨h2 _ ((hU' ζ hζ).2.2.1 h3), by linarith⟩)
    by_cases h4 : 1 - s₀ < ζ.re
    · exact .inr (.inl ⟨h2 _ ((hU' ζ hζ).2.2.2 h4), by linarith⟩)
    · rw [not_lt] at h3 h4
      exact .inl ⟨subset_closure ((hU' ζ hζ).2.1 ⟨h3, h4⟩ (hu' ζ) p hp), by linarith, by linarith⟩
  have hKc (p) (hp : p ∈ K) : p.1 ∉ c.symm '' closedBall 0 1 := by
    have h2 (j) (h : p.1 ∈ P j '' {z | |z.im| ≤ ε''}) : p.1 ∉ c.symm '' closedBall 0 1 := by
      obtain ⟨z, hz, h⟩ := h
      exact h ▸ hA.notMem j z (lt_of_le_of_lt hz hε''1.2)
    obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hp
    · exact (hU₁U h.1).2
    all_goals exact (mem_iUnion.1 h).elim fun j => h2 _
  have hpageMap {ζ : ℂ} (hζ : ζ.re ∈ Ioo (ε n) (1 - ε n)) {p : S} (hp : p ≠ c.symm 0) :
      (p, 2 - ζ.re) ∈ (F n).page.source ∧ 2 - ζ.re ∈ Ioo 1 2 := by
    have h2 : 2 - ζ.re ∈ Ioo (1 : ℝ) 2 :=
      ⟨by linarith [hζ.2, hA.pos_left n], by linarith [hζ.1, hA.pos_left n]⟩
    exact ⟨(F n).mem_page_source_of_mem_Ioo (q := (p, 2 - ζ.re)) hp h2, h2⟩
  -- no zeros on other pages
  have hpage : VanishesOn F₀ Λ (univ ×ˢ ((F n).page '' ((F n).page.source ∩
      (univ ×ˢ Ioo (1 + ε n) (2 - ε n) ∩ Kᶜ)))) := by
    refine h1.vanishesOn hAn hFA hτ' hl hΛ ?_
    rintro ⟨t, _⟩ ⟨-, p, ⟨hp, ⟨-, hp2⟩, hpK⟩, rfl⟩
    have h2 := (h1.isProductAt p hp hp2).1
    let ζ : ℂ := ⟨2 - p.2, t + (F n).height p.1⟩
    have h3 : (F n).pageMap (ζ, p.1) = (t, (F n).page p) := by
      simp [PlugField.pageMap, discMap, ζ]
    have hζ : ζ.re ∈ Ioo (ε n) (1 - ε n) := ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
    have hp' : (p.1, 2 - ζ.re) = p := Prod.ext rfl (sub_sub_cancel _ _)
    have hp0 : p.1 ≠ c.symm 0 := ((F n).page_source ▸ hp).1
    refine ⟨fun h => h2 (hdis.subset_compl_right h), h3 ▸ ((hL.page (ζ, p.1) hp0 hζ).eq_zero_iff
      (h1.isSteadyAt (h3 ▸ h2)) (h1.isBoxAt_pageMap (hp'.symm ▸ hp) ?_).map_nhds).1 ?_⟩
    · simpa [ζ] using hp2
    · exact ((hU' ζ hζ).1.2 p.1 hp0).trans (by
        exact_mod_cast Multiset.count_eq_zero.2 fun h => hpK (hp' ▸ hUK ζ hζ p.1 h))
  -- no other zeros outside the plug and near the short orbit
  have hsource (p : ℂ × ℝ) (hp : p.2 ∈ Ioo (5 / 2) (T + 1 / 2)) : p ∈ (F n).back.source := by
    rw [(F n).back_source]
    exact ⟨⟨by linarith [hp.1], hp.2⟩, fun h => absurd hp.1 h.not_gt⟩
  have hout : VanishesOn F₀ Λ (univ ×ˢ (((F n).short.image ((F n).short.radius / 2) ∪
      (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) ∩ {y | k ≠ 0 → (F n).winding y ≠ 0})) := by
    refine h1.vanishesOn hAn hFA hτ' hl hΛ ?_
    rintro p ⟨-, hp1, hp2⟩
    refine ⟨fun h => ?_, hp p hp1 (fun ζ hζ p' hp' hp0 hpp => ?_) fun hk t ht =>
      hp2 hk (((F n).winding_eq_zero_iff _).2 ⟨t, ht.symm⟩)⟩
    · refine h1.disjoint.notMem_of_mem_left (hdis.subset_compl_right h) ?_
      obtain ⟨y, hy, hyp⟩ | ⟨y, hy, hyp⟩ := hp1
      · exact .inr ⟨y, hy.trans (half_lt_self (F n).short.radius_pos), hyp⟩
      · exact .inl (hyp ▸ (F n).back.map_source (hsource y hy))
    · obtain ⟨h2, h3⟩ := hpageMap hζ hp0
      have h4 : (F n).page (p', 2 - ζ.re) = p.2 := congrArg Prod.snd hpp
      have h5 := (F n).winding_page _ h2
      rw [h4] at h5
      obtain ⟨y, hy, hyp⟩ | ⟨y, hy, hyp⟩ := hp1
      · have h6 : ‖(F n).winding p.2‖ = 1 := by
          rw [h5, norm_exp_time, (F n).height_eq_zero p' (hKc _ (hUK ζ hζ p' hp'))]
          simp
        have h7 := hshort p.2 ⟨y, ?_, ?_⟩
        · rw [← hF.winding_eq n, h6] at h7
          norm_num at h7
        · rw [← (hF.short_eq n).1]
          exact hy.trans (half_lt_self (F n).short.radius_pos)
        · rwa [← (hF.short_eq n).2]
      · have h6 := (F n).winding_back y (hsource y hy)
        rw [hyp, h5] at h6
        have h7 := eq_of_exp_eq (by linarith) (abs_lt.2
          ⟨by linarith [h3.1, hy.2], by linarith [h3.2, hy.1]⟩) h6
        linarith [h3.2, hy.1]
  have hgap : VanishesOn F₀ Λ (univ ×ˢ (F n).gap s) := by
    refine h1.vanishesOn_gap hD hAn hFA G₁.isFrame (fun y hy => ⟨(hGF y hy).2, fun t =>
      hF₀ t y hy⟩) hτ' hl hΛ hΛp hs (half_pos (F n).short.radius_pos) (disjoint_left.2 fun y hy =>
        (F n).notMem_gap hD.lt (fun y hy => by
          rw [hF.winding_eq]
          exact htime y hy) hy) fun p hp1 hp2 => hp p hp2 (fun ζ hζ p' _ hp0 hpp => ?_)
            fun _ t ht => ?_
    · obtain ⟨h2, h3⟩ := hpageMap hζ hp0
      have h4 : (F n).page (p', 2 - ζ.re) = p.2 := congrArg Prod.snd hpp
      exact (F n).page_notMem_gap hD.lt h2 h3 hs.1.le (h4 ▸ hp1)
    · obtain ⟨h, t', -, h2⟩ := hp1
      exact exp_ne_zero _ (h2.symm.trans (((F n).winding_eq_zero_iff _).2 ⟨t, ht.symm⟩))
  -- the points off the room
  intro y hy hyk
  have hy0 : k ≠ 0 → (F n).winding y ≠ 0 := fun hk h => by
    obtain ⟨t, ht⟩ := ((F n).winding_eq_zero_iff _).1 h
    exact hyk hk t ht.symm
  have h2 (p) (hp : p ∈ (F n).page.source) (hp2 : p.2 ∈ Ioo (1 + ε n) (2 - ε n))
      (hpy : (F n).page p = y) : ∃ W ∈ 𝓝 y, VanishesOn F₀ Λ (univ ×ˢ W) := by
    refine ⟨_, ((F n).page.isOpen_image_source_inter ((isOpen_univ.prod isOpen_Ioo).inter
      hK.isOpen_compl)).mem_nhds ⟨p, ⟨hp, ⟨trivial, hp2⟩, fun hpK => ?_⟩, hpy⟩, hpage⟩
    refine hy (.inr ⟨p, ⟨hp, hp2, ?_⟩, hpy⟩)
    have h3 (f : Fin g → Fin g ⊕ Fin g) (h : p.1 ∈ ⋃ j, P (f j) '' {z | |z.im| ≤ ε''}) :
        ∃ j, p.1 ∈ P (f j) '' {z | |z.im| < ε'} := by
      obtain ⟨j, z, hz, h⟩ := mem_iUnion.1 h
      exact ⟨j, z, lt_of_le_of_lt hz hε''1.1, h⟩
    obtain h | ⟨h, h4⟩ | ⟨h, h4⟩ := hpK
    · exact .inl (hU₁U h.1).1
    · exact .inr (.inl ⟨by linarith, h3 _ h⟩)
    · exact .inr (.inr ⟨by linarith, h3 _ h⟩)
  have hback : IsOpen ((F n).short.image ((F n).short.radius / 2) ∪
      (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) := by
    refine ((F n).short.isOpen_image (F n).isFrame (half_le_self (F n).short.radius_pos.le)).union
      ((F n).back.isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_snd) fun p hp => ?_)
    exact hsource p hp
  have h3 (h : y ∈ (F n).short.image ((F n).short.radius / 2) ∪
      (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) :
      ∃ W ∈ 𝓝 y, VanishesOn F₀ Λ (univ ×ˢ W) := by
    refine ⟨_, inter_mem (hback.mem_nhds h) ?_, hout⟩
    by_cases hk : k = 0
    · exact univ_mem' fun y h => absurd hk h
    · exact ((F n).contMDiff_winding.continuous.continuousAt.eventually_ne (hy0 hk)).mono
        fun y hy _ => hy
  rcases hcov s ⟨hs.1, hss⟩ y with ((((h | h) | h) | h) | h) | ⟨j, p', hp', h⟩
  · obtain ⟨y', hy', hyp⟩ := h
    exact h3 (.inl ⟨y', by rwa [(hF.short_eq n).1], by rwa [(hF.short_eq n).2]⟩)
  · exact h3 (.inr (by rwa [hF.back_eq n]))
  · exact ⟨_, ((F n).isOpen_gap (by linarith) s).mem_nhds (by
      simpa only [PlugField.gap, hF.winding_eq n] using h), hgap⟩
  · obtain ⟨p, ⟨hp, hp2⟩, hpy⟩ := h
    rw [← hF.page_eq n] at hp hpy
    exact h2 p hp ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hpy
  · exact ⟨_, isOpen_interior.mem_nhds h, h1.vanishesOn hAn hFA hτ' hl hΛ fun p hp =>
      ⟨hAZ _ (interior_subset hp.2), hZ' _ (interior_subset hp.2) p.1⟩⟩
  · by_cases h4 : ∃ p ∈ (F n).page.source, p.2 ∈ Ioo (1 + ε n) (2 - ε n) ∧ (F n).page p = y
    · obtain ⟨p, hp, hp2, hpy⟩ := h4
      exact h2 p hp hp2 hpy
    · exact absurd (.inl ⟨⟨j, p', hp'.le, h⟩, fun p hp hp2 hpy => h4 ⟨p, hp, by simpa using hp2,
        hpy⟩⟩) hy

end SeibergWitten.HeegaardPlug
