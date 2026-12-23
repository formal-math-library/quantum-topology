/-
The start lines of a rigid surface as a sequence of solutions for the field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LatePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesOfCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedPath

/-!
# The start lines of a rigid surface

For large multiples of the moving field of a rigid surface some solutions of the Seiberg-Witten
equations are known: their zeros tend to the surface. For fine fields these solutions are near the
generators of the disc at early and late times. Over the pages of the plug their limit is the disc.
So near the edges of the pages the limit current is a sum of surfaces over thin collars.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_isPathOn`: off a small
  set the solutions solve the equations of the plug.
* `SeibergWitten.HeegaardPlug.holds_isNearLabel`: the generators.
* `SeibergWitten.HeegaardPlug.holds_exists_hasFieldLimit`: the pages.
* `SeibergWitten.HeegaardPlug.eventually_exists_holds_isPageCurrent`: the currents.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric MonopoleFloer Set SymmetricProductSpace
open Topology
open SeibergWitten.MovingPath (PathForm TendsToCurrent scaledPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- Nothing changes if the times are moved by zero. -/
private theorem shift_zero (Q : PathSequence o) : Q.shift 0 = Q := by
  cases Q
  simp [PathSequence.shift, EmbeddedContact.raise]

/-- The tube about the short orbit, the lines outside the plug and the pages in its middle. -/
theorem PlugField.middle_subset_inner {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    {ε : ℝ} (hε : ε ≤ 1 / 4) : F.middle ⊆ F.inner ε := by
  rintro _ ((⟨q, ⟨hq, hq2⟩, rfl⟩ | ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩) | ⟨p, hp, rfl⟩)
  · exact .inl (.inl ⟨q, ⟨hq, trivial, by linarith [hq2.1], by linarith [hq2.2]⟩, rfl⟩)
  · exact .inl (.inr (F.back.map_source (F.back_source ▸
      ⟨⟨by linarith [ht.1], ht.2⟩, fun h => absurd ht.1 h.not_gt⟩)))
  · exact .inr ⟨p, lt_of_le_of_lt hp (half_lt_self F.short.radius_pos), rfl⟩

/-- **Near the edges** the points of a narrow disc lie in the collars of the curves. -/
private theorem exists_forall_narrowDisc_mem_collars [RiemannSurface S]
    {x y : SymmetricProductSpace S g}
    {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hf : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y f) {w δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) {P : Fin g ⊕ Fin g → ℂ → S}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₁ (P j)) :
    ∃ s₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) (1 / 8), ∀ μ ∈ Ioo 0 ε, ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      (ζ.re < s₀ → narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ ∈
        SymmetricProductSpace.mk '' univ.pi fun j => P (.inr j) '' {z | |z.im| < δ₁}) ∧
      (1 - s₀ < ζ.re → narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ ∈
        SymmetricProductSpace.mk '' univ.pi fun j => P (.inl j) '' {z | |z.im| < δ₁}) := by
  have key (l : Fin g → Fin g ⊕ Fin g) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
      (h : ∀ z, z = x ∨ z = y ∨ (∃ t, stripForm f (e, t) = z) →
        z ∈ torus fun j => range (Sum.elim a b (l j))) :
      ∃ s > 0, ∀ r ∈ Icc (0 : ℝ) 1, |r - e| < s → ∀ t, stripForm f (r, t) ∈
        SymmetricProductSpace.mk '' univ.pi fun j => P (l j) '' {z | |z.im| < δ₁} := by
    have h1 (z) (hz : z = x ∨ z = y ∨ ∃ t, stripForm f (e, t) = z) :
        SymmetricProductSpace.mk '' (univ.pi fun j => P (l j) '' {z | |z.im| < δ₁}) ∈ 𝓝 z := by
      refine (SymmetricProductSpace.isOpenMap_mk _ (isOpen_set_pi finite_univ fun j _ =>
        (hP (l j)).isOpen_image)).mem_nhds ?_
      obtain ⟨p, hp, rfl⟩ := h z hz
      refine ⟨p, fun j _ => (hP (l j)).subset.trans (image_mono fun z (hz : z.im = 0) => ?_) (hp j),
        rfl⟩
      simpa [hz] using hδ₁
    obtain ⟨s, hs, h2⟩ := mem_nhdsWithin_iff.1 (eventually_forall_stripForm_mem hf he
      (h1 x (.inl rfl)) (h1 y (.inr (.inl rfl))) fun t => h1 _ (.inr (.inr ⟨t, rfl⟩)))
    exact ⟨s, hs, fun r hr hre => h2 ⟨hre, hr⟩⟩
  have hxy := FloerAnalysis.mem_inter_of_isWhitneyDisk hf
  obtain ⟨s, hs, h0⟩ := key .inr (left_mem_Icc.2 zero_le_one) (by
    rintro _ (rfl | rfl | ⟨t, rfl⟩)
    exacts [hxy.1.2, hxy.2.2, StripDisc.stripForm_mem_of_zero hf t])
  obtain ⟨s', hs', h1⟩ := key .inl (right_mem_Icc.2 zero_le_one) (by
    rintro _ (rfl | rfl | ⟨t, rfl⟩)
    exacts [hxy.1.1, hxy.2.1, StripDisc.stripForm_mem_of_one hf t])
  refine ⟨min s s' / 2, by positivity, fun ε hε μ hμ ζ hζ => ?_⟩
  have hl : 1 / 2 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have hl0 : 0 < 1 - 2 * ε + 2 * μ := by linarith
  set r := (ζ.re - (ε - μ)) / (1 - 2 * ε + 2 * μ)
  have hr : r * (1 - 2 * ε + 2 * μ) = ζ.re - (ε - μ) := div_mul_cancel₀ _ hl0.ne'
  have hr0 : 0 ≤ r := div_nonneg (by linarith [hζ.1, hμ.1]) hl0.le
  have hr1 : r ≤ 1 := (div_le_one hl0).2 (by linarith [hζ.2, hμ.1])
  have h2 : narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ =
      stripForm f (r, ζ.im / (1 - 2 * ε + 2 * μ)) := by
    simp [narrowDisc, -ofReal_sub, -ofReal_add, r]
  rw [h2]
  refine ⟨fun h3 => h0 r ⟨hr0, hr1⟩ ?_ _, fun h3 => h1 r ⟨hr0, hr1⟩ ?_ _⟩
  · rw [sub_zero, abs_of_nonneg hr0]
    nlinarith [min_le_left s s', hμ.2]
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith [min_le_right s s', hμ.2]

end

section

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
  {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}

/-- **Off the set `A` the start lines** solve the equations of the field of the plug. -/
theorem AlignedField.RigidSurface.AreLines.eventually_isPathOn {σ₀ : Option ℂ}
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} (h : R.AreLines y ε₀ x₁ x₂ z)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (hμ : 0 < μ) (hB : H.radius 0 < B) {E : ℝ}
    (hE : ∀ᶠ r in atTop, ∀ s t, s ≤ t →
      ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r) :
    ∀ᶠ r in atTop, ∀ s, LargeField.IsPathOn F.isFrame
      (fun x => F.vector (direction N.isFrame u x) x) F.field 0 r E s Aᶜ (scaledPath r (z r)) := by
  filter_upwards [R.isMovingField.eventually_isPathOn hA hFA N.isFrame
    ((R.isGuided.frame_eq 0).symm.trans (R.isMovingField.frame_eq 0)) (fun x hx => ⟨fun t =>
      ((R.isGuided.eventually_field_eq_of_notMem hμ hx).self_of_nhds t).trans
        (N.field_eq_of_notMem hA hB hx).1, fun k => N.frame_eq x hx k⟩) hu hu1 E,
    h.eventually_isMovingLine, hE] with r h1 h2 h3
  exact h1 _ (sq_nonneg (Real.log r)) (z r) ⟨h2.2.smooth, fun t _ => h2.2.flow t⟩ h3

variable [RiemannSurface S]

open Classical in
/-- **The pages of the start lines**: after the choice of a subsequence their zeros tend to
holomorphic curves, and over the pages of the plug these are the disc. -/
theorem AlignedField.RigidSurface.AreLines.exists_hasFieldLimit [CompactSpace S] [ConnectedSpace S]
    {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {σ₀ : Option ℂ}
    {R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m n
      δ₁ η₁ σ₀} (h : R.AreLines y ε₀ x₁ x₂ z)
    (hf : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y f)
    (hf' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hm : m < T)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hFA : F.handles ⊆ A)
    (hAF : Disjoint A (F.inner ε))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hμ : μ ∈ Ioo 0 ε)
    (hε : ε < 1 / 8) (hB : H.radius 0 < B) (hε₀ : F.IsFine ε₀) {E : ℝ}
    (hE : ∀ᶠ r in atTop, ∀ s t, s ≤ t →
      ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r)
    {Q : PathSequence o} (hQF : ∀ i, Q.field i = F.toExactField)
    (hQu : Q.direction = direction N.isFrame u)
    (hQ : ∀ i, Q.path i = scaledPath (Q.strength i) (z (Q.strength i))) {t₀ : ℝ}
    (ht₀ : ∀ᶠ i in atTop, ∀ t, (t < -t₀ → IsNearLabel Q F ε₀ x k i t) ∧
      (t₀ < t → IsNearLabel Q F ε₀ y m i t)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N' : ℂ → S → ℕ∞) (B' E' : ℂ → ℂ → ℕ∞),
      IsFieldSequence F (F.inner ε)ᶜ ε E (Q.comp hφ) ∧ HasFieldLimit (Q.comp hφ) F ε N' B' E' ∧
      ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω
        (narrowDisc ε μ fun ζ => stripForm f (ζ.re, ζ.im)) ζ ∧ ∀ p ≠ c.symm 0,
          N' ζ p = (points (narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)).count p := by
  obtain ⟨D, hD'⟩ := h.exists_hasZeroLimit
  have h0 : ∀ᶠ i in atTop, ∀ s, LargeField.IsPathOn (Q.field i).isFrame
      (fun x => (Q.field i).vector (Q.direction x) x) (Q.field i).field 0 (Q.strength i) E s
        (F.inner ε) (Q.path i) := by
    filter_upwards [Q.tendsto_strength.eventually
      (h.eventually_isPathOn hu hu1 hA hFA hμ.1 hB hE),
      Q.tendsto_strength.eventually_ge_atTop 0] with i h1 h2 s
    rw [hQF, hQu, hQ]
    exact (h1 (max s 1)).mono h2 le_rfl hAF.subset_compl_left (le_max_left s 1) (by simp)
  obtain ⟨N₀, hN₀⟩ := exists_forall_isFieldSequence hQF (hAF.mono_left hFA)
    (fun q hq hq2 => (hF q hq hq2).2) h0 hD (by linarith) hε₀ hx hy ht₀
  have hφ : StrictMono fun i : ℕ => i + N₀ := strictMono_id.add_const N₀
  have h1 {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : ∀ i, N₀ ≤ φ i) :
      IsFieldSequence F (F.inner ε)ᶜ ε E (Q.comp hφ) := by
    have h2 := hN₀ φ hφ 0 h
    rwa [shift_zero] at h2
  obtain ⟨ψ, hψ, N', B', E', hL⟩ := (h1 hφ fun i => Nat.le_add_left _ _).exists_hasFieldLimit
    (hμ.1.trans hμ.2)
  have h2 := h1 (hφ.comp hψ) fun i => Nat.le_add_left _ _
  refine ⟨_, hφ.comp hψ, N', B', E', h2, hL, hL.eq_count_narrowDisc hD h2
    ⟨hμ.1.trans hμ.2, hε⟩ hε₀ hy hm (R := t₀) (fun t => ?_) hf hf' hμ fun ζ hζ p hp hpz => ?_⟩
  · filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually ht₀] with i hi s hs
      using isNearLabel_comp_iff.2 ((hi s).2 hs.1)
  · exact R.eq_zero_of_notMem_points hA hB hμ.1
      (fun σ hσ hσ0 => hD' σ hσ hσ0 Q.strength Q.tendsto_strength) hAF.subset_compl_right h2
      (hφ.comp hψ) (fun i => ⟨rfl, hQ _⟩) (hμ.1.trans hμ.2) hL hζ hp hpz

end

section

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [RiemannSurface S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  {x y : SymmetricProductSpace S g}
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  (hf : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y f)
include hD hF hshort hA hd hd1 hx hy hf

/-- **The start lines of fine fields** are near the generators of the disc at early and late
times. -/
theorem holds_isNearLabel {ε₀ : ℝ} (hfine : (F 0).IsFine ε₀) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (C : ℕ → ℝ) : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ (K : ℝ) (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k m l : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂
          x k m l δ₁ η₁ σ₀), direction N.isFrame u = d →
        ∀ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z →
        ∀ Q : PathSequence o, (∀ j, Q.field j = (F n).toExactField) → Q.direction = d →
          (∀ j, Q.path j = scaledPath (Q.strength j) (z (Q.strength j))) →
          ∃ t₀, ∀ᶠ j in atTop, ∀ t, (t < -t₀ → IsNearLabel Q (F n) ε₀ x k j t) ∧
            (t₀ < t → IsNearLabel Q (F n) ε₀ y m j t) := by
  refine ((hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 8 by norm_num)).and
    (.of_eventually (Q := fun {n _ _ _ _} _ _ => (F n).IsThin)
      ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn))).mono ?_
  rintro n d' H μ B η N - ⟨⟨hd', hB, hμ, hε, hH, hpage, hAt, hAi⟩, hthin⟩ K u G₁ G₂ k m l δ₁ η₁ σ₀ R
    rfl x₁ x₂ z hz Q hQF hQu hQ
  have hs : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    have h1 : (F n).short.image (F n).short.radius = (F 0).short.image (F 0).short.radius := by
      rw [(hF.short_eq n).1]
      exact image_congr fun p _ => (hF.short_eq n).2 p
    rwa [h1, hF.winding_eq n]
  have hε0 := hμ.1.trans hμ.2
  exact hz.exists_forall_isNearLabel hd hd1 hD (hA.isClosed n)
    (hAi.mono_right (PlugField.middle_subset_inner _ (by linarith))) hAt hpage hκ hℓ hμ.1 hd'
    ⟨hε0, by linarith⟩ hB hH hs (hD.exists_abs_im_le (by linarith) hμ.1 hf) Q.tendsto_strength
    hthin ((hF.isFine_iff n).2 hfine) (by rintro _ (rfl | rfl); exacts [hx, hy])
    (fun W hW => exists_forall_narrowDisc_mem hμ.1 (by linarith)
      (by simpa using StripDisc.exists_mapsTo_halfStrip_bot hf hW))
    (fun W hW => exists_forall_narrowDisc_mem hμ.1 (by linarith)
      (by simpa using StripDisc.exists_mapsTo_halfStrip_top hf hW)) hQF hQu hQ

variable [CompactSpace S] [ConnectedSpace S]

open Classical in
/-- **The pages of the start lines of fine fields** are the disc. -/
theorem holds_exists_hasFieldLimit
    (hf' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f) {ε₀ : ℝ}
    (hfine : (F 0).IsFine ε₀) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} η N =>
      ∀ (K : ℝ) (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k m l : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂
          x k m l δ₁ η₁ σ₀), direction N.isFrame u = d → m < T →
        ∀ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z → ∀ E : ℝ, (∀ᶠ r in atTop, ∀ s t, s ≤ t →
          ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r) →
        ∀ Q : PathSequence o, (∀ j, Q.field j = (F n).toExactField) → Q.direction = d →
          (∀ j, Q.path j = scaledPath (Q.strength j) (z (Q.strength j))) →
          ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N' : ℂ → S → ℕ∞) (B' E' : ℂ → ℂ → ℕ∞),
            IsFieldSequence (F n) ((F n).inner (ε n))ᶜ (ε n) E (Q.comp hφ) ∧
            HasFieldLimit (Q.comp hφ) (F n) (ε n) N' B' E' ∧
            ∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω
              (narrowDisc (ε n) μ fun ζ => stripForm f (ζ.re, ζ.im)) ζ ∧ ∀ p ≠ c.symm 0, N' ζ p =
                (points (narrowDisc (ε n) μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)).count p := by
  refine ((hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 8 by norm_num)).and
    (holds_isNearLabel hD hF hshort hA hd hd1 hx hy hf hfine hκ hℓ C)).mono ?_
  rintro n d' H μ B η N - ⟨⟨hd', hB, hμ, hε, -, hpage, -, hAi⟩, hlab⟩ K u G₁ G₂ k m l δ₁ η₁ σ₀ R rfl
    hm x₁ x₂ z hz E hE Q hQF hQu hQ
  obtain ⟨t₀, ht₀⟩ := hlab K u G₁ G₂ k m l δ₁ η₁ σ₀ R rfl x₁ x₂ z hz Q hQF hQu hQ
  exact hz.exists_hasFieldLimit hf hf' hx hy hm hd hd1 hD (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) hAi hpage hμ hε
    (by linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d' + 1 by linarith)])
    ((hF.isFine_iff n).2 hfine) hE hQF hQu hQ ht₀

/-- **The currents of the start lines of fine fields** are sums of surfaces over thin collars, near
the edges of the pages. A subsequence has to be chosen. -/
theorem eventually_exists_holds_isPageCurrent (hw : 0 < w)
    (hf' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f) :
    ∀ᶠ δ₂ in 𝓝[>] 0, ∃ ℓ₁ > 0, ∀ {ε₀ : ℝ}, (F 0).IsFine ε₀ → ∀ {κ ℓ : ℝ}, 0 < κ → 0 < ℓ →
    ∀ C : ℕ → ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ (K : ℝ) (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k m l : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂
          x k m l δ₁ η₁ σ₀), direction N.isFrame u = d → m < T →
        ∀ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z → ∀ E : ℝ, (∀ᶠ r in atTop, ∀ s t, s ≤ t →
          ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r) →
        ∀ Q : PathSequence o, (∀ j, Q.field j = (F n).toExactField) → Q.direction = d →
          (∀ j, Q.path j = scaledPath (Q.strength j) (z (Q.strength j))) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (U : Filter ℕ) [U.NeBot], U ≤ map φ atTop →
            ∀ {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
              {Λ : PathForm M →ₗ[ℝ] ℝ},
              (∀ᶠ j in U, ∀ p : ℝ × M, p.2 ∉ A n → τ j p = Q.form j p) →
              TendsToCurrent N.frame (fun t => (R.field t).field) U τ Λ →
                ∀ ℓ' ∈ Ioc 0 ℓ₁, ∃ O Y, N.IsPageCurrent δ₂ ℓ' O Y Λ := by
  classical
  have hP (j : Fin g ⊕ Fin g) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧
      IsSqueeze w δ₀ (P j) (ν j) := ⟨hA.isCollar j, hA.isSqueeze j⟩
  have hdis : ∀ᶠ δ₁ in 𝓝[>] (0 : ℝ), ∀ i j : Fin g ⊕ Fin g, i ≠ j →
      (zeroSign i : ℝ) = zeroSign j →
        Disjoint (P i '' {z | |z.im| < δ₁}) (P j '' {z | |z.im| < δ₁}) := by
    have h1 := eventually_pairwise_disjoint_collar (fun i => (hP (.inl i)).1) hw hA.pos
      (fun i => isCompact_range (hD.isCurveFamily_lower.continuous i))
        hD.isCurveFamily_lower.disjoint
    have h2 := eventually_pairwise_disjoint_collar (fun i => (hP (.inr i)).1) hw hA.pos
      (fun i => isCompact_range (hD.isCurveFamily_upper.continuous i))
        hD.isCurveFamily_upper.disjoint
    filter_upwards [h1, h2] with δ₁ h1 h2 i j hij hs
    have h3 : (-1 : ℝ) ≠ 1 := by norm_num
    rcases i with i | i <;> rcases j with j | j
    exacts [h1 fun h => hij (congrArg _ h), (h3 hs.symm).elim, (h3 hs).elim,
      h2 fun h => hij (congrArg _ h)]
  filter_upwards [eventually_exists_edge_coordinates hD.isCurveFamily_lower hD.isCurveFamily_upper
    hw hA.pos hP, hdis, Ioo_mem_nhdsGT hA.pos] with δ₂ hY hdis hδ₂
  have hPδ (j) := (hP j).1.mono hδ₂.2.le
  obtain ⟨s₁, hs₁, hcol⟩ := exists_forall_narrowDisc_mem_collars hf hδ₂.1 hPδ
  obtain ⟨s₀, hs₀, hs₀1, hs₀2⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ s₁ ∧ s₀ ≤ 1 / 2 :=
    ⟨min s₁ (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨s₀ / 2, half_pos hs₀, fun {ε₀} hfine {κ ℓ} hκ hℓ C => ?_⟩
  refine ((hA.holds_sizes hF hD hshort (show 0 < min (s₀ / 2) (1 / 8) by positivity)).and
    (holds_exists_hasFieldLimit hD hF hshort hA hd hd1 hx hy hf hf' hfine hκ hℓ C)).mono ?_
  rintro n d' H μ B η N - ⟨⟨hd', hB, hμ, hε, -, hpage, -, hAi⟩, hlim⟩
  intro K u G₁ G₂ k m l δ₁ η₁ σ₀ R hu hm x₁ x₂ z hz E hE Q hQF hQu hQ
  obtain ⟨hε₀, hε8⟩ := lt_min_iff.1 hε
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d' + 1 by linarith)]
  obtain ⟨φ, hφ, N', B', E', hseq, hL, hN'⟩ :=
    hlim K u G₁ G₂ k m l δ₁ η₁ σ₀ R hu hm x₁ x₂ z hz E hE Q hQF hQu hQ
  refine ⟨φ, hφ, fun U _ hU τ Λ hτ hΛ ℓ' hℓ' => ?_⟩
  obtain ⟨Y, hY1, hY2⟩ := hY (ε n) s₀ ℓ' _ hℓ'.1 (by linarith [hℓ'.2]) hs₀2 fun ζ hζ =>
    have h1 := hcol (ε n) ⟨hμ.1.trans hμ.2, hε8⟩ μ hμ ζ hζ
    ⟨(hN' ζ hζ).1, fun h => h1.1 (h.trans_le hs₀1), fun h => h1.2 (by linarith)⟩
  have hl : comap φ U ≤ atTop := (comap_mono hU).trans (comap_map hφ.injective).le
  have : (comap φ U).NeBot := NeBot.comap_of_range_mem ‹_› (hU range_mem_map)
  exact ⟨_, Y, hL.isPageCurrent (N := N) (W := ∅) (hμ.1.trans hμ.2) hℓ'.1 (by linarith [hℓ'.2]) hPδ
    hdis (fun j z hz => hA.notMem j z (hz.trans hδ₂.2)) hseq (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) hAi.subset_compl_right hN' hY1 hY2
    (tendsto_comap.eventually hτ) hl (fun t x hx => by
      rw [(R.isGuided.eventually_field_eq_of_notMem hμ.1 hx).self_of_nhds t]
      exact (N.field_eq_of_notMem (hA.isClosed n) hB0 hx).1 ▸
        (N.field_eq_of_notMem (hA.isClosed n) hB0 hx).2)
    (fun θ hθ hc => (hΛ θ hθ hc).comp tendsto_comap) isOpen_empty (by simp)⟩

end

end SeibergWitten.HeegaardPlug
