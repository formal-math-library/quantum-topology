import Canon.Lemmas.Skein.StatedReflection.CapSlide

/-!
# Moving a ribbon in a half-ball at the boundary

In the half-ball of a chart at the boundary of a surface a stated tangle is a vertical ribbon over a
curve which does not meet the boundary.  A family of such ribbons moves the tangle to the tangle
with the last ribbon in the half-ball, with the same ends.

## Main results

* `Published3.Links.Tangles.exists_isotopicB_halfBallMove`: the moved tangle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Skein (planePoint slideRegion standardHalfBall ribbonMap)

/-- The map of the plane to the half-plane is injective on the half-plane. -/
theorem injOn_planePoint : InjOn (Prod.map planePoint (id : ℝ → ℝ))
    {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.1 0} := by
  intro z hz w hw h
  refine Prod.ext ?_ (congrArg Prod.snd h :)
  have e0 := congrArg (fun x : EuclideanHalfSpace 2 × ℝ => x.1.1 0) h
  have e1 := congrArg (fun x : EuclideanHalfSpace 2 × ℝ => x.1.1 1) h
  simp only [Prod.map_fst, Skein.planePoint_val_zero hz, Skein.planePoint_val_one] at e0 e1
  rw [Skein.planePoint_val_zero hw] at e0
  ext k
  fin_cases k
  · exact e0
  · exact e1

/-- The region of the moves lies in the half-ball. -/
theorem image_slideRegion_subset :
    Prod.map planePoint id '' slideRegion ⊆ standardHalfBall := by
  rintro _ ⟨z, ⟨h0, h0', h1, h2⟩, rfl⟩
  refine ⟨fun k => ?_, ⟨by simpa using (abs_lt.1 h2).1.le, by simpa using (abs_lt.1 h2).2.le⟩⟩
  fin_cases k
  · change |(planePoint z.1).1 0| ≤ 3
    rw [Skein.planePoint_val_zero h0.le]
    exact abs_le.2 ⟨by linarith, h0'.le⟩
  · exact h1.le

variable {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {m : ℝ → ℝ → ℝ} {A a b B : ℝ}

/-- The part of the ribbon which moves. -/
def movingPart (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ → ℝ) (a b u : ℝ) :
    Set (EuclideanHalfSpace 2 × ℝ) :=
  Prod.map planePoint id '' (ribbonMap (γ u) (m u) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))

/-- The moving part stays in the half-ball. -/
theorem movingPart_subset (h : Skein.IsRibbonMove slideRegion γ m A a b B) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : movingPart γ m a b u ⊆ standardHalfBall := by
  refine (image_mono ?_).trans image_slideRegion_subset
  rintro _ ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩
  exact h.mem u hu τ hτ σ hσ

/-- The ribbon at the time `1` is the ribbon at the time `0` with the moving part replaced. -/
theorem ribbon_diff_union (h : Skein.IsRibbonMove slideRegion γ m A a b B)
    (h0 : ∀ τ, 0 ≤ γ 0 τ 0) :
    Prod.map planePoint id '' Skein.ribbon (γ 0) (m 0) \ movingPart γ m a b 0 ∪
      movingPart γ m a b 1 = Prod.map planePoint id '' Skein.ribbon (γ 1) (m 1) := by
  have hfix : ∀ τ σ, τ ∉ Icc a b → ribbonMap (γ 1) (m 1) (τ, σ) = ribbonMap (γ 0) (m 0) (τ, σ) :=
    fun τ σ hτ => by simp only [ribbonMap, (h.eq_zero 1 τ hτ).1, (h.eq_zero 1 τ hτ).2]
  ext p
  constructor
  · rintro (⟨⟨z, hz, rfl⟩, hnot⟩ | ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩)
    · obtain ⟨τ, σ, hσ, rfl⟩ := Skein.exists_eq_ribbonMap hz
      have hτ : τ ∉ Icc a b := fun h => hnot ⟨_, ⟨(τ, σ), ⟨h, hσ⟩, rfl⟩, rfl⟩
      rw [← hfix τ σ hτ]
      exact ⟨_, Skein.ribbonMap_mem_ribbon _ _ τ hσ, rfl⟩
    · exact ⟨_, Skein.ribbonMap_mem_ribbon _ _ τ hσ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨τ, σ, hσ, rfl⟩ := Skein.exists_eq_ribbonMap hz
    by_cases hτ : τ ∈ Icc a b
    · exact .inr ⟨_, ⟨(τ, σ), ⟨hτ, hσ⟩, rfl⟩, rfl⟩
    · rw [hfix τ σ hτ]
      refine .inl ⟨⟨_, Skein.ribbonMap_mem_ribbon _ _ τ hσ, rfl⟩, ?_⟩
      rintro ⟨_, ⟨⟨τ', σ'⟩, ⟨hτ', hσ'⟩, rfl⟩, he⟩
      have e := injOn_planePoint (h0 τ') (h0 τ) he
      have hmem := h.mem 0 (left_mem_Icc.2 zero_le_one) τ' hτ' σ' hσ'
      have hAB : τ ∈ Icc A B := h.param_mem τ σ hσ (e ▸ hmem)
      have hτ'' : τ' ∈ Icc A B := h.param_mem τ' σ' hσ' hmem
      exact hτ (h.injOn 0 (left_mem_Icc.2 zero_le_one) hτ'' hAB (congrArg Prod.fst e) ▸ hτ')

/-- If the set `X` is the picture `P` in the image of `D` under `q`, which is injective on `D`, then
replacing the image of `M ⊆ D` by that of `N ⊆ D` replaces the picture. -/
theorem diff_union_image {Y Z : Type*} {q : Y → Z} {D M N P : Set Y} (hq : InjOn q D) (hM : M ⊆ D)
    (hN : N ⊆ D) {X : Set Z} (hX : X ∩ q '' D = q '' (P ∩ D)) :
    X \ q '' M ∪ q '' N = X \ q '' D ∪ q '' ((P \ M ∪ N) ∩ D) := by
  ext y
  constructor
  · rintro (⟨hy, hyM⟩ | ⟨x, hx, rfl⟩)
    · by_cases hyD : y ∈ q '' D
      · obtain ⟨x, hx, rfl⟩ := hX.subset ⟨hy, hyD⟩
        exact .inr ⟨x, ⟨.inl ⟨hx.1, fun h => hyM ⟨x, h, rfl⟩⟩, hx.2⟩, rfl⟩
      · exact .inl ⟨hy, hyD⟩
    · exact .inr ⟨x, ⟨.inr hx, hN hx⟩, rfl⟩
  · rintro (⟨hy, hyD⟩ | ⟨x, ⟨⟨hx, hxM⟩ | hx, hxD⟩, rfl⟩)
    · exact .inl ⟨hy, fun h => hyD (image_mono hM h)⟩
    · refine .inl ⟨(hX.superset ⟨x, ⟨hx, hxD⟩, rfl⟩).1, ?_⟩
      rintro ⟨x', hx', e⟩
      exact hxM (hq (hM hx') hxD e ▸ hx')
    · exact .inr ⟨x, hx, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type*}

/-- **Moving a ribbon in a half-ball at the boundary.**  A stated tangle which in the half-ball of
a chart is the first ribbon of a move is isotopic to the tangle with the last ribbon there. -/
theorem exists_isotopicB_halfBallMove (hψ : Skein.IsOrientedHalfDisc o ψ)
    (hf : Skein.IsHeightChange f) (h : Skein.IsRibbonMove slideRegion γ m A a b B)
    (h0 : ∀ τ, 0 ≤ γ 0 τ 0) {P Q : Set (EuclideanHalfSpace 2 × ℝ)}
    (hP : Prod.map planePoint id '' Skein.ribbon (γ 0) (m 0) ∩ standardHalfBall =
      P ∩ standardHalfBall)
    (hQ : Prod.map planePoint id '' Skein.ribbon (γ 1) (m 1) ∩ standardHalfBall =
      Q ∩ standardHalfBall)
    {T : Skein.StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (P ∩ standardHalfBall)) :
    ∃ T' : Skein.StatedTangle I (I.boundary S) L, T.IsotopicB T' ∧
      T'.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (Q ∩ standardHalfBall) ∧ T'.1.2 = T.1.2 := by
  set q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ := Prod.map ψ f ∘ Prod.map planePoint id with hq
  have hinj := Skein.KRel.injOn_prodMap hψ hf
  have hsub : slideRegion ⊆ {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.1 0} := fun z hz => hz.1.le
  have hqinj : InjOn q slideRegion := hinj.comp (injOn_planePoint.mono hsub) fun z hz =>
    image_slideRegion_subset (mem_image_of_mem _ hz)
  have hloc : ∀ z ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z := fun z hz => hψ.isLocalDiffeomorphAt_planePoint hf hz.1
  have hribbon : Skein.ribbon (γ 0) (m 0) ⊆
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.1 0} := by
    rintro z ⟨τ, hz, -⟩
    show 0 ≤ z.1 0
    rw [hz]
    exact h0 τ
  rw [← hP] at hT
  have himg : ∀ X, q '' X = Prod.map ψ f '' (Prod.map planePoint id '' X) := fun X =>
    image_comp _ _ X
  have hpic : T.1.1 ∩ q '' slideRegion = q '' (Skein.ribbon (γ 0) (m 0) ∩ slideRegion) := by
    rw [himg, himg, injOn_planePoint.image_inter hribbon hsub,
      ← inter_eq_right.2 (image_mono (f := Prod.map ψ f) image_slideRegion_subset), ← inter_assoc,
      hT, ← hinj.image_inter inter_subset_right image_slideRegion_subset, inter_assoc,
      inter_eq_right.2 image_slideRegion_subset]
  obtain ⟨T', hiso, hset, hends⟩ :=
    Skein.StatedTangle.exists_isotopicB_of_isRibbonMove hloc hqinj h T hpic
  refine ⟨T', hiso, ?_, hends⟩
  rw [hset, himg, himg]
  refine (diff_union_image hinj (movingPart_subset h (left_mem_Icc.2 zero_le_one))
    (movingPart_subset h (right_mem_Icc.2 zero_le_one)) hT).trans ?_
  rw [ribbon_diff_union h h0, hQ]

end Published3.Links.Tangles
