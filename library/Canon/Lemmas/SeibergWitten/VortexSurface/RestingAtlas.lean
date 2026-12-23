/-
Pages and sheets of a curve over a wide strip that come to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingSheets

/-!
# Pages and sheets that come to rest

A holomorphic curve lies over a wide strip. Near the edges and behind them it has one sheet for each
component of the functions on the strip. If the pages and these sheets come to rest at an end of the
time, then the functions on the wide strip have limits there.

## Main definition

* `SeibergWitten.VortexSurface.edgeInterval`: the part of a wide interval near an edge.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.imQ_mul_and_inner_eq_zero`: the fields of functions on a
  strip are in the line bundle, and the values are conormal.
* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas.areRestingSheets`
-/

open Complex Filter Manifold SeibergWitten.DiscSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {ι : Type*} {g : ℕ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {K r ℓ : ℝ} {Z : Set ℂ} {p q : Fin g → Bool → ℝ} {π₀ π : ℝ × Y → ℂ}
  {L₀ L₀' L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {m c : Fin g → ℝ × ℝ →ᵇ ℝ} {X : EdgeSheets Y g}

/-- A smooth function on the plane with a given value. -/
private theorem exists_planeTest {W : Fin g → Set ℂ} {z : ℂ} {b : EuclideanSpace ℂ (Fin g)}
    (hb : ∀ i, b i ≠ 0 → W i ∈ 𝓝 z) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => a z i) ∧ a z = b := by
  have h1 (i : Fin g) : ∃ f : ℂ → ℂ, IsPlaneTest (W i) f ∧ f z = b i := by
    by_cases h1 : b i = 0
    · exact ⟨0, ⟨contDiff_const, .zero, by simp⟩, h1.symm⟩
    · obtain ⟨f, h2, h3, h4, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hb i h1)
      refine ⟨fun z => f z • b i, ⟨h4.smul contDiff_const, h3.smul_right, ?_⟩, by simp [h5]⟩
      exact (tsupport_smul_subset_left f _).trans h2
  choose f h1 h2 using h1
  exact ⟨fun z => .toLp 2 fun i => f i z, h1, PiLp.ext h2⟩

/-- Fields of functions on a strip are in the line bundle of a curve, and the values of the
linearised equation are conormal. -/
theorem IsStripLift.imQ_mul_and_inner_eq_zero {W : Fin g → Set ℂ}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) {x : ℝ × Y} (h0 : σ x.1 x.2 = 0)
    {b : EuclideanSpace ℂ (Fin g)} (hb : ∀ i, b i ≠ 0 → W i ∈ 𝓝 (π x)) :
    imQ (v x.1 x.2) * L x b = L x b * imQ (direction he u x.2) ∧ ∀ w w' : ℍ[ℝ],
      imQ (v x.1 x.2) * w = w * imQ (direction he u x.2) →
        imQ (v x.1 x.2) * w' = w' * imQ (direction he u x.2) →
          ⟪L' x b, star (normalVector e σ x.1 x.2 w) * w'⟫ = 0 := by
  obtain ⟨a, ha, rfl⟩ := exists_planeTest hb
  obtain ⟨η, _, -, -, h1, h2, -⟩ := h.exists_field a ha
  obtain ⟨w, -, h3, h4, -⟩ := h.exists_conormal a ha
  have h5 := h1 x.1 x.2
  rw [(h2 _ _ h0).1] at h5
  refine ⟨h5, fun w₁ w' hw hw' => ?_⟩
  have h6 := h3 x.1 x.2 h0 w₁ w' hw hw'
  rwa [h4 _ _ h0] at h6

/-- The part of the wide interval near an edge: up to the distance `ℓ` from the edge, and up to `r`
behind the number `q i s`. -/
def edgeInterval (r ℓ : ℝ) (q : Fin g → Bool → ℝ) (κ : Fin g × Bool) : Set ℝ :=
  if κ.2 then Ioo (1 - ℓ) (q κ.1 true + r) else Ioo (q κ.1 false - r) ℓ

theorem isOpen_edgeInterval (r ℓ : ℝ) (q : Fin g → Bool → ℝ) (κ : Fin g × Bool) :
    IsOpen (edgeInterval r ℓ q κ) := by
  rw [edgeInterval]
  split_ifs <;> exact isOpen_Ioo

/-- Late places over an interval. -/
private theorem eventually_late {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) (ς T : ℝ) :
    ∀ᶠ z in comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop, z.re ∈ I ∧ T ≤ ς * z.im :=
  ((tendsto_comap.mono_left inf_le_left).eventually_mem (hI.mem_nhds hx)).and
    ((tendsto_comap.mono_left inf_le_right).eventually_ge_atTop T)

/-- **Pages and sheets that come to rest.** If the pages `F` of a curve come to rest, and the sheets
at the edges, too, then the functions on the wide strip have limits. -/
theorem EdgeSheets.IsAtlas.areRestingSheets [T2Space Y] [CompactSpace Y] [Nonempty (Fin g)]
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r)
    (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) (hZ : IsClosed Z) {k ς T T₀ : ℝ} (hT : T₀ ≤ T)
    (hZT : ∀ z ∈ Z, ς * z.im < T)
    (hX : ∀ i s, ∀ z ∈ sheetPart r ℓ q i s, (X.point i s z).1 = k * z.im) {δ : ℝ}
    (hδ : δ ∈ Ioc 0 ℓ) {Q : ι → ℝ → Y} {l l' : ι → ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {F : ι → ℂ → ℝ × Y} {Ω₀ : Set (ℝ × Y)}
    (hF : AreRestingSheets he u k ς T₀ (fun _ : Fin g => Icc (δ / 4) (1 - δ / 4)) v Ω₀ σ π₀ L₀ L₀'
      (fun _ => Ioo 0 1) (fun _ => Icc (δ / 4) (1 - δ / 4)) Q l l' F)
    {Q₁ : Fin g × Bool → ℝ → Y} {l₁ l₁' : Fin g × Bool → ℝ → ℂ →L[ℝ] ℍ[ℝ]}
    (h₁ : ∀ κ, ∀ x ∈ edgeInterval r δ q κ,
      let l₀ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
      Tendsto (fun z => (X.point κ.1 κ.2 z).2) l₀ (𝓝 (Q₁ κ x)) ∧
        Tendsto (X.field κ.1 κ.2) l₀ (𝓝 (l₁ κ x)) ∧ Tendsto (X.value κ.1 κ.2) l₀ (𝓝 (l₁' κ x))) :
    let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
      (EuclideanSpace.proj i).restrictScalars ℝ
    AreRestingSheets he u k ς T (fun i => Icc (q i false - r / 2) (q i true + r / 2)) v Ω σ π L L'
      (Sum.elim (fun _ => Ioo 0 1) (edgeInterval r δ q))
      (Sum.elim (fun _ => Icc (δ / 4) (1 - δ / 4)) fun κ =>
        if κ.2 then Icc (1 - δ / 2) (q κ.1 true + r / 2) else Icc (q κ.1 false - r / 2) (δ / 2))
      (Sum.elim Q Q₁) (Sum.elim l fun κ x => (l₁ κ x).comp (pr κ.1))
      (Sum.elim l' fun κ x => (l₁' κ x).comp (pr κ.1)) (Sum.elim F fun κ => X.point κ.1 κ.2) := by
  intro pr
  have hsub {κ : Fin g × Bool} {z : ℂ} (hz : z.re ∈ edgeInterval r δ q κ) :
      z ∈ sheetPart r ℓ q κ.1 κ.2 := by
    obtain ⟨i, s⟩ := κ
    cases s <;> simp only [edgeInterval, sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
      if_false, mem_Ioo] at hz ⊢
    · exact ⟨hz.1, hz.2.trans_le hδ.2⟩
    · exact ⟨by linarith [hz.1, hδ.2], hz.2⟩
  have hpage {κ : ι} {z : ℂ} (hz : z.re ∈ Ioo 0 1) (h : T ≤ ς * z.im) :
      π (F κ z) = z ∧ L (F κ z) = L₀ (F κ z) ∧ L' (F κ z) = L₀' (F κ z) := by
    have h1 := (hF.mem κ z hz (hT.trans h)).2.2.2
    obtain ⟨h2, h3, h4⟩ := hj.page (F κ z) (by rwa [h1])
    exact ⟨h2.trans h1, h3, h4⟩
  have hK : 0 ≤ K := by
    have i : Fin g := Classical.arbitrary _
    have h1 := (h.norm_sub_le i false (-(r / 2) : ℝ) ⟨by simpa using by linarith [(hq i).1],
      by simpa using by linarith [hℓ.1]⟩ fun h => by
        rw [ofReal_re] at h
        linarith [h.1]).2 (EuclideanSpace.single i 1)
    simpa using (norm_nonneg _).trans h1.1
  obtain ⟨A, C, hL⟩ := h.exists_isWideLift hS hj hK hℓ hr hq hZ
  obtain ⟨K', hL⟩ := hL.exists_isStripLift
  -- the sheets at the edges
  have hedge {κ : Fin g × Bool} {z : ℂ} (hz : z.re ∈ edgeInterval r δ q κ)
      (h' : T ≤ ς * z.im) (b : EuclideanSpace ℂ (Fin g)) :
      let x := X.point κ.1 κ.2 z
      imQ (v x.1 x.2) * L x b = L x b * imQ (direction he u x.2) ∧ ∀ w w' : ℍ[ℝ],
        imQ (v x.1 x.2) * w = w * imQ (direction he u x.2) →
          imQ (v x.1 x.2) * w' = w' * imQ (direction he u x.2) →
            ⟪L' x b, star (normalVector e σ x.1 x.2 w) * w'⟫ = 0 := by
    obtain ⟨h1, h2⟩ := hj.sheet κ.1 κ.2 z (hsub hz)
    have h3 := (h.mem_interior κ.1 κ.2 z (hsub hz)).2
    have h4 (i : Fin g) (hi : EuclideanSpace.single κ.1 (b κ.1) i ≠ 0) :
        stripPart r Z q i ∈ 𝓝 (π (X.point κ.1 κ.2 z)) := by
      obtain rfl : i = κ.1 := by
        by_contra h5
        exact hi (by simp [h5])
      rw [h1]
      refine (hZ.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)).mem_nhds
        ⟨fun h5 => ((hZT z h5).trans_le h').false, ?_⟩
      have h5 := hsub hz
      have h6 := hq κ.1
      cases hκ : κ.2 <;> simp only [hκ, sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
        if_false] at h5
      · exact ⟨h5.1, by linarith [h5.2, hℓ.2]⟩
      · exact ⟨by linarith [h5.1, hℓ.2], h5.2⟩
    have h5 := hL.imQ_mul_and_inner_eq_zero h3 h4
    rw [(h2 _).1, (h2 _).2] at h5
    simp only [PiLp.single_apply, if_true] at h5
    intro x
    rw [(h2 _).1, (h2 _).2]
    exact h5
  -- the pages near the edges
  have hsheet {x : ℝ × Y} (h0 : σ x.1 x.2 = 0) (h1 : (π₀ x).re ∈ Ioo 0 1) (s : Bool)
      (hs : if s then 1 - ℓ < (π₀ x).re else (π₀ x).re < ℓ) :
      ∃ i, π₀ x ∈ sheetPart r ℓ q i s ∧ X.point i s (π₀ x) = x := by
    have h2 (i : Fin g) : π₀ x ∈ sheetPart r ℓ q i s := by
      cases s <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
        if_false] at hs ⊢
      · exact ⟨by linarith [h1.1, (hq i).1], hs⟩
      · exact ⟨hs, by linarith [h1.2, (hq i).2]⟩
    obtain ⟨i, h3⟩ := h.exists_point (Classical.arbitrary _) s x.1 x.2 h0 (h2 _) h1
    exact ⟨i, h2 i, h3⟩
  -- the zeros with fields of functions
  have key (x : ℝ × Y) (hx : x ∈ stripZeros σ π L L' fun i =>
      Icc (q i false - r / 2) (q i true + r / 2)) :
      π x = π₀ x ∧ x ∈ stripZeros σ π₀ L₀ L₀' (fun _ : Fin g => Icc (δ / 4) (1 - δ / 4)) ∨
        ∃ κ : Fin g × Bool, ∃ z ∈ sheetPart r ℓ q κ.1 κ.2, (z.re ∈ if κ.2
          then Icc (1 - δ / 2) (q κ.1 true + r / 2) else Icc (q κ.1 false - r / 2) (δ / 2)) ∧
            X.point κ.1 κ.2 z = x := by
    obtain ⟨h0, j, b, hx, hb⟩ := hx
    obtain h1 | ⟨i, s, z, hz, h1, rfl⟩ | ⟨-, -, h1, h2⟩ := hj.cases x
    · obtain ⟨h2, h3, h4⟩ := hj.page x h1
      rw [h2] at hx
      rw [h3, h4] at hb
      by_cases h5 : (π₀ x).re ∈ Icc (δ / 4) (1 - δ / 4)
      · exact .inl ⟨h2, h0, j, b, h5, hb⟩
      rcases not_and_or.1 h5 with h5 | h5
      · obtain ⟨i, h6, h7⟩ := hsheet h0 h1 false (by simpa using by linarith [hδ.1, hδ.2])
        exact .inr ⟨(i, false), _, h6, ⟨by linarith [h1.1, (hq i).1], by linarith [hδ.1]⟩, h7⟩
      · obtain ⟨i, h6, h7⟩ := hsheet h0 h1 true (by simpa using by linarith [hδ.1, hδ.2])
        exact .inr ⟨(i, true), _, h6, ⟨by linarith [hδ.1], by linarith [h1.2, (hq i).2]⟩, h7⟩
    · obtain ⟨h2, h3⟩ := hj.sheet i s z hz
      obtain rfl : i = j := by
        by_contra h4
        simp [(h3 _).1, (h3 _).2, h4] at hb
      rw [h2] at hx
      refine .inr ⟨(i, s), z, hz, ?_, rfl⟩
      have h4 : z.re ≤ 0 ∨ 1 ≤ z.re := by
        rcases not_and_or.1 h1 with h5 | h5
        exacts [.inl (not_lt.1 h5), .inr (not_lt.1 h5)]
      cases s <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
        if_false] at hz ⊢
      · exact ⟨hx.1, by rcases h4 with h4 | h4 <;> linarith [hz.2, hℓ.2, hδ.1]⟩
      · exact ⟨by rcases h4 with h4 | h4 <;> linarith [hz.1, hℓ.2, hδ.1], hx.2⟩
    · simp [h1, h2] at hb
  exact {
    continuousOn := by
      rintro (κ | κ)
      · exact (hF.continuousOn κ).mono fun z hz => ⟨hz.1, hT.trans hz.2⟩
      · exact (h.continuousOn κ.1 κ.2).1.mono fun z hz => hsub hz.1
    mem := by
      rintro (κ | κ) z hz h'
      · obtain ⟨h1, -, h3, h4⟩ := hF.mem κ z hz (hT.trans h')
        refine ⟨h1, ?_, h3, (hpage hz h').1⟩
        by_cases h5 : z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)
        · obtain ⟨_, h6⟩ := h.exists_isStripLift
          exact h6.mem_interior (Classical.arbitrary _) _ _ h3
            (by rw [Prod.mk.eta, h4]; exact ⟨fun h6 => ((hZT z h6).trans_le h').false, h5⟩)
        · obtain ⟨s, hs⟩ : ∃ s : Bool, if s then 1 - ℓ < z.re else z.re < ℓ := by
            rcases not_and_or.1 h5 with h5 | h5
            · exact ⟨false, by simpa using by linarith [hℓ.1]⟩
            · exact ⟨true, by simpa using by linarith [hℓ.1]⟩
          rw [← h4] at hz hs
          obtain ⟨i, h6, h7⟩ := hsheet h3 hz s hs
          exact (congrArg (· ∈ interior Ω) h7).mp (h.mem_interior i s _ h6).1
      · obtain ⟨h1, h2⟩ := h.mem_interior κ.1 κ.2 z (hsub hz)
        exact ⟨hX _ _ z (hsub hz), h1, h2, (hj.sheet _ _ z (hsub hz)).1⟩
    imQ_mul := by
      rintro (κ | κ) z hz h' b
      · have h1 := hF.imQ_mul κ z hz (hT.trans h') b
        rwa [← (hpage hz h').2.1] at h1
      · exact (hedge hz h' b).1
    inner_eq_zero := by
      rintro (κ | κ) z hz h' b w w' hw hw'
      · have h1 := hF.inner_eq_zero κ z hz (hT.trans h') b w w' hw hw'
        rwa [← (hpage hz h').2.2] at h1
      · exact (hedge hz h' b).2 w w' hw hw'
    tendsto := by
      rintro (κ | κ) x hx
      · obtain ⟨h1, h2, h3⟩ := hF.tendsto κ x hx
        have h4 := eventually_late isOpen_Ioo hx ς (T)
        exact ⟨h1, h2.congr' (h4.mono fun z hz => (hpage hz.1 hz.2).2.1.symm),
          h3.congr' (h4.mono fun z hz => (hpage hz.1 hz.2).2.2.symm)⟩
      · obtain ⟨h1, h2, h3⟩ := h₁ κ x hx
        have h4 := eventually_late (isOpen_edgeInterval r δ q κ) hx ς (T)
        have h5 : Continuous fun A : ℂ →L[ℝ] ℍ[ℝ] => A.comp (pr κ.1) := by fun_prop
        refine ⟨h1, ((h5.tendsto _).comp h2).congr' (h4.mono fun z hz => ?_),
          ((h5.tendsto _).comp h3).congr' (h4.mono fun z hz => ?_)⟩
        · ext1 b
          exact ((hj.sheet _ _ z (hsub hz.1)).2 b).1.symm
        · ext1 b
          exact ((hj.sheet _ _ z (hsub hz.1)).2 b).2.symm
    exists_abs_sub_le := by
      obtain ⟨M, hM⟩ := hF.exists_abs_sub_le
      refine ⟨max M 0, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ | ⟨κ, z, hz, -, rfl⟩ := key x hx
      · rw [h1]
        exact (hM x h2).trans (le_max_left _ _)
      · rw [(hj.sheet _ _ z hz).1, hX _ _ z hz, sub_self, abs_zero]
        exact le_max_right _ _
    exists_eq := fun x hx h' => by
      obtain ⟨h1, h2⟩ | ⟨κ, z, hz, h1, rfl⟩ := key x hx
      · rw [h1] at h' ⊢
        obtain ⟨κ, h3⟩ := hF.exists_eq x h2 (hT.trans h')
        exact ⟨.inl κ, h3⟩
      · rw [(hj.sheet _ _ z hz).1]
        exact ⟨.inr κ, h1, rfl⟩ }

end SeibergWitten.VortexSurface
