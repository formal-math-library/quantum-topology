/-
Wide curves that consist of strips which come to rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingAtlas
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingCharts
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingValues
import Canon.Lemmas.SeibergWitten.VortexSurface.WallChart

/-!
# Strips that come to rest

The curve of lines that slide in a neck consists of strips between two handles. At the ends of the
time the lines do not move, and then functions on the wide strip have limits.

## Main results

* `SeibergWitten.HeegaardPlug.IsStripCurve.areRestingSheets`: **the strips come to rest.**
* `SeibergWitten.HeegaardPlug.IsStripCurve.exists_liftEnd`: two curves with the same strips at late
  times have common limits of functions.
-/

open Complex Filter Manifold SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : ℕ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {K r ℓ : ℝ} {Z : Set ℂ} {p q : Fin g → Bool → ℝ} {π₀ π : ℝ × Y → ℂ}
  {L₀ L₀' L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {m c : Fin g → ℝ × ℝ →ᵇ ℝ} {τ : Fin g ≃ Fin g} {a : Fin g → Bool → ℂ} {F : Fin g → ℂ → ℝ × Y}
  {k k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n : Fin g → ℂ → ℂ} {S₀ : Fin g → ℂ → ℂ →L[ℝ] ℂ}

/-- The places of the strip `i` in a wide strip. -/
def stripInterval (τ : Fin g ≃ Fin g) (r : ℝ) (q : Fin g → Bool → ℝ) (i : Fin g) : Set ℝ :=
  Ioo (q (τ i) false - r) (q i true + r)

/-- The limits of functions on the pages and near the edges, if they are `l i` on the strip `i`. -/
def stripFields (τ : Fin g ≃ Fin g) (a : Fin g → Bool → ℂ)
    (G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
    (l : Fin g → ℝ → ℂ →L[ℝ] ℍ[ℝ]) :
    Fin g ⊕ Fin g × Bool → ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ] :=
  let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  Sum.elim (fun i x => (l i x).comp ((pr i).comp (G x))) fun κ x =>
    ((l (stripIndex τ κ.1 κ.2) x).comp (.mul ℝ ℂ (a (stripIndex τ κ.1 κ.2) κ.2))).comp (pr κ.1)

/-- The places of the pages and of the edges. -/
def stripPlaces (r δ : ℝ) (q : Fin g → Bool → ℝ) : Fin g ⊕ Fin g × Bool → Set ℝ :=
  Sum.elim (fun _ => Icc (δ / 4) (1 - δ / 4)) fun κ =>
    if κ.2 then Icc (1 - δ / 2) (q κ.1 true + r / 2) else Icc (q κ.1 false - r / 2) (δ / 2)

private theorem Ioo_subset_stripInterval (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (i : Fin g) : Ioo 0 1 ⊆ stripInterval τ r q i := fun x hx =>
  ⟨by linarith [(hq (τ i)).1, hx.1], by linarith [(hq i).2, hx.2]⟩

/-- The places near an edge belong to one strip. -/
theorem edgeInterval_subset_stripInterval (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (hℓ : ℓ ≤ 1 / 2) (κ : Fin g × Bool) :
    edgeInterval r ℓ q κ ⊆ stripInterval τ r q (stripIndex τ κ.1 κ.2) := by
  obtain ⟨i, s⟩ := κ
  cases s <;> intro x hx <;> simp only [edgeInterval, stripIndex, stripInterval, if_true,
    Bool.false_eq_true, if_false, Equiv.apply_symm_apply] at hx ⊢
  · exact ⟨hx.1, by linarith [hx.2, (hq (τ.symm i)).2]⟩
  · exact ⟨by linarith [hx.1, (hq (τ i)).1], hx.2⟩

/-- **Strips that come to rest.** -/
private theorem areRestingSheets_stripSheets [T2Space Y] [CompactSpace Y]
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : (stripSheets τ a F k k' n S₀).IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hj : (stripSheets τ a F k k' n S₀).IsJoined r ℓ q π₀ L₀ L₀' π L L') (hK : 0 ≤ K)
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (hZ : IsClosed Z) {t ς T : ℝ} (hZT : ∀ z ∈ Z, ς * z.im < T)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 ℓ)
    {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} (hG : Continuous G)
    (hF : ∀ i, ContinuousOn (F i) {z | z.re ∈ stripInterval τ r q i})
    (hF₀ : ∀ i, ∀ z : ℂ, z.re ∈ stripInterval τ r q i →
      (F i z ∈ interior Ω ∧ σ (F i z).1 (F i z).2 = 0) ∧ (F i z).1 = t * z.im)
    (hF₁ : ∀ i, ∀ z : ℂ, z.re ∈ Icc 0 1 → π₀ (F i z) = z ∧ ∀ b : EuclideanSpace ℂ (Fin g),
        L₀ (F i z) b = k i z (G z.re b i) ∧ L₀' (F i z) b = k' i z (G z.re b i))
    (hF₂ : ∀ y, (π₀ y).re ∈ Icc 0 1 → ∃ i, F i (π₀ y) = y)
    {Q : Fin g → ℝ → Y} {l l' : Fin g → ℝ → ℂ →L[ℝ] ℍ[ℝ]}
    (hl : ∀ i, ∀ x ∈ stripInterval τ r q i,
      let l₀ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
      Tendsto (fun z => (F i z).2) l₀ (𝓝 (Q i x)) ∧ Tendsto (k i) l₀ (𝓝 (l i x)) ∧
        Tendsto (k' i) l₀ (𝓝 (l' i x))) :
    let j (κ : Fin g × Bool) := stripIndex τ κ.1 κ.2
    AreRestingSheets he u t ς T (fun i => Icc (q i false - r / 2) (q i true + r / 2)) v Ω σ π L L'
      (Sum.elim (fun _ => Ioo 0 1) (edgeInterval r δ q)) (stripPlaces r δ q)
      (Sum.elim Q fun κ => Q (j κ)) (stripFields τ a G l) (stripFields τ a G l')
      (Sum.elim F fun κ => F (j κ)) := by
  intro j
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      ⟨0, fun _ h => isEmptyElim h.2.choose⟩, fun _ h => isEmptyElim h.2.choose⟩
  let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  have hpage {i : Fin g} {x : ℝ} (hx : x ∈ Ioo 0 1) : x ∈ stripInterval τ r q i :=
    Ioo_subset_stripInterval hr hq i hx
  have hcomp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Filter ℂ}
      {A : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A₀ : ℂ →L[ℝ] ℍ[ℝ]} {C : ℂ → V →L[ℝ] ℂ} {C₀ : V →L[ℝ] ℂ}
      (hA : Tendsto A f (𝓝 A₀)) (hC : Tendsto C f (𝓝 C₀)) :
      Tendsto (fun x => (A x).comp (C x)) f (𝓝 (A₀.comp C₀)) :=
    ((continuous_fst.clm_comp continuous_snd).tendsto (A₀, C₀)).comp (hA.prodMk_nhds hC)
  obtain ⟨A', C, hL⟩ := h.exists_isWideLift hS hj hK hℓ hr hq hZ
  obtain ⟨K', hL⟩ := hL.exists_isStripLift
  have hfield {i : Fin g} {z : ℂ} (hz : z.re ∈ Ioo 0 1) (hT : T ≤ ς * z.im)
      (b : EuclideanSpace ℂ (Fin g)) := by
    have h2 := (hF₁ i z (Ioo_subset_Icc_self hz)).1
    obtain ⟨h3, h4, h5⟩ := hj.page (F i z) (by rwa [h2])
    have h6 := hL.imQ_mul_and_inner_eq_zero (hF₀ i z (hpage hz)).1.2 (b := b) fun i' _ => by
      rw [h3, h2]
      refine (hZ.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)).mem_nhds
        ⟨fun h5 => ((hZT z h5).trans_le hT).false, ?_⟩
      exact ⟨by linarith [(hq i').1, hz.1], by linarith [(hq i').2, hz.2]⟩
    rwa [h4, h5] at h6
  have hpoint {y : ℝ × Y} (hy : y ∈ stripZeros σ π₀ L₀ L₀' fun _ : Fin g =>
      Icc (δ / 4) (1 - δ / 4)) : (π₀ y).re ∈ Icc (δ / 4) (1 - δ / 4) ∧ y.1 = t * (π₀ y).im ∧
        ∃ i, F i (π₀ y) = y := by
    obtain ⟨-, _, _, hb, -⟩ := hy
    have h1 : (π₀ y).re ∈ Ioo 0 1 := ⟨by linarith [hb.1, hδ.1], by linarith [hb.2, hδ.1]⟩
    obtain ⟨i, hi⟩ := hF₂ y (Ioo_subset_Icc_self h1)
    exact ⟨hb, by rw [← (hF₀ i _ (hpage h1)).2, hi], i, hi⟩
  refine h.areRestingSheets hS hj hℓ hr hq hZ le_rfl hZT
    (fun i s z hz => (hF₀ _ z ?_).2) hδ (F := F) (Ω₀ := Ω) ?_ fun κ x hx => ?_
  · refine edgeInterval_subset_stripInterval hr hq hℓ.2 (i, s) ?_
    cases s <;> simpa [sheetPart, edgeInterval] using hz
  · exact {
      continuousOn := fun i => (hF i).mono fun z hz => hpage hz.1
      mem := fun i z hz _ => ⟨(hF₀ i z (hpage hz)).2, (hF₀ i z (hpage hz)).1.1,
        (hF₀ i z (hpage hz)).1.2, (hF₁ i z (Ioo_subset_Icc_self hz)).1⟩
      imQ_mul := fun i z hz hT b => (hfield hz hT b).1
      inner_eq_zero := fun i z hz hT b => (hfield hz hT b).2
      tendsto := fun i x hx => by
        obtain ⟨h1, h2, h3⟩ := hl i x (hpage hx)
        have h4 : Tendsto re (comap re (𝓝 x) ⊓ comap (fun z : ℂ => ς * z.im) atTop) (𝓝 x) :=
          tendsto_comap.mono_left inf_le_left
        have h5 := (((ContinuousLinearMap.compL ℝ _ _ ℂ (pr i)).continuous.comp hG).tendsto x).comp
          h4
        have h6 := h4.eventually_mem (isOpen_Ioo.mem_nhds hx)
        refine ⟨h1, (hcomp h2 h5).congr' ?_, (hcomp h3 h5).congr' ?_⟩ <;>
          filter_upwards [h6] with z hz <;> ext1 b
        · exact ((hF₁ i z (Ioo_subset_Icc_self hz)).2 b).1.symm
        · exact ((hF₁ i z (Ioo_subset_Icc_self hz)).2 b).2.symm
      exists_abs_sub_le := ⟨0, fun y hy => by rw [(hpoint hy).2.1, sub_self, abs_zero]⟩
      exists_eq := fun y hy _ => by
        obtain ⟨h1, -, i, hi⟩ := hpoint hy
        exact ⟨i, h1, hi⟩ }
  · obtain ⟨h1, h2, h3⟩ := hl (j κ) x
      (edgeInterval_subset_stripInterval hr hq (hδ.2.trans hℓ.2) κ hx)
    exact ⟨h1, hcomp h2 tendsto_const_nhds, hcomp h3 tendsto_const_nhds⟩

/-- The strips `F i` with the frames `E i` are parts of the curve `X`. From the time `T` on they do
not move: the points are `Q i`, and the frames of the normal planes are `W i`. The time is `t` times
the time on the strips. -/
structure AreRestingStrips (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (t ς T r : ℝ) (τ : Fin g ≃ Fin g) (q : Fin g → Bool → ℝ) (Q : Fin g → ℝ → Y)
    (W : Fin g → ℝ → ℂ →L[ℝ] ℍ[ℝ]) (F : Fin g → ℂ → ℝ × Y) (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ) (X : WideCurve Y g) : Prop where
  exists_isSurfaceChart (i : Fin g) : ∃ K, IsSurfaceChart he X.v K
    {z | z.re ∈ stripInterval τ r q i} (F i) (E i) (A i) (A' i) (C i)
  mem_interior (i : Fin g) (z : ℂ) (hz : z.re ∈ stripInterval τ r q i) :
    (F i z ∈ interior X.Ω ∧ X.σ (F i z).1 (F i z).2 = 0) ∧ (F i z).1 = t * z.im
  eq_of_le (i : Fin g) (z : ℂ) (hz : z.re ∈ stripInterval τ r q i) (hT : T ≤ ς * z.im) :
    F i z = (t * z.im, Q i z.re) ∧ E i z = W i z.re

/-- The tangent vectors and the frame of the normal planes of a strip at rest. -/
def restingMap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (t : ℝ) (Q : ℝ → Y)
    (W : ℝ → ℂ →L[ℝ] ℍ[ℝ]) (x : ℝ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  surfaceMap he (fun z => (t * z.im, Q z.re)) (fun z => W z.re) x

namespace IsStripCurve

variable {t ς T δ : ℝ} {s w : Y → ℍ[ℝ]}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₁ c₁ : Fin g → ℂ → ℝ} {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {n' : Fin g → ℂ → ℂ} {X : WideCurve Y g} {Q : Fin g → ℝ → Y} {W : Fin g → ℝ → ℂ →L[ℝ] ℍ[ℝ]}

/-- The limits on the strips. -/
private theorem tendsto_value
    (h : IsStripCurve he u K r ℓ τ a G p q F E m₁ c₁ A A' C π₀ L₀ L₀' k' n n' S₀ X)
    (hS : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hF : AreRestingStrips he t ς T r τ q Q W F E A A' C X) (ht : 0 < t) (hς : |ς| = 1)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hσ : HasEnd e s fun t => X.σ (ς * t))
    (hw : Continuous w) (hv : HasEnd e w fun t y => imQ (X.v (ς * t) y)) {i : Fin g} {x : ℝ}
    (hx : x ∈ stripInterval τ r q i) :
    let l := comap re (𝓝 x) ⊓ comap (fun z : ℂ => ς * z.im) atTop
    let D := derivMap e (fun _ => s) (0, Q i x)
    let Θ := restingMap he t (Q i) (W i) x
    Tendsto (fun z => (F i z).2) l (𝓝 (Q i x)) ∧
      Tendsto (fun z => (derivMap e X.σ (F i z)).comp (E i z)) l
        (𝓝 (D.comp (Θ.comp (.inr ℝ ℂ ℂ)))) ∧
      Tendsto (k' i) l (𝓝 (restingValue t (w (Q i x)) D Θ)) ∧
      ∀ b : ℂ, b ≠ 0 → D (Θ (0, b)) ≠ 0 := by
  intro l D Θ
  have hl : l.NeBot := by
    refine (((𝓝 x).basis_sets.comap re).inf (atTop_basis.comap fun z : ℂ => ς * z.im)).neBot_iff.2
      fun {p} hp => ⟨⟨x, ς * p.2⟩, show x ∈ p.1 from mem_of_mem_nhds hp.1, ?_⟩
    change p.2 ≤ ς * (ς * p.2)
    rw [← mul_assoc, ← abs_mul_abs_self, hς, one_mul, one_mul]
  obtain ⟨K', h1⟩ := hF.exists_isSurfaceChart i
  have h2 : ∀ᶠ z in l, z.re ∈ stripInterval τ r q i :=
    (tendsto_comap.mono_left inf_le_left : Tendsto re l (𝓝 x)).eventually_mem
      (isOpen_Ioo.mem_nhds hx)
  obtain ⟨h3, h4⟩ := h1.tendsto_surfaceMap_of_static hς (c := t) (p := Q i) (W := W i) (T := T)
    ((isOpen_Ioo.eventually_mem hx).mono fun s hs z hz hT => by
      subst hz
      exact ⟨hs, hF.eq_of_le i z hs hT⟩)
  have h5 (z : ℂ) (hz : z.re ∈ stripInterval τ r q i) := h.factor i z hz
  obtain ⟨h6, h7, -⟩ := h1.tendsto_value hS ht (fun z hz => ⟨(hF.mem_interior i z hz).1,
    (hF.mem_interior i z hz).2, (h5 z hz).1,
    fun b => ⟨((h5 z hz).2.2.1 b).1, ((h5 z hz).2.2.1 b).2.1⟩, (h5 z hz).2.2.2⟩) hς hs hσ hw hv
    (tendsto_comap.mono_left inf_le_right) h2 h3 h4
  refine ⟨h3, h6, h7, fun b hb h0 => hb (norm_le_zero_iff.1 ?_)⟩
  refine (ge_of_tendsto ((((ContinuousLinearMap.apply ℝ ℍ[ℝ] b).continuous.tendsto _).comp
    h6).norm.const_mul K') (h2.mono fun z hz => (h1.norm_derivMap hS
      (fun z hz => (hF.mem_interior i z hz).1) hz b).1)).trans_eq ?_
  change K' * ‖D (Θ (0, b))‖ = 0
  rw [h0, norm_zero, mul_zero]

variable [T2Space Y] [CompactSpace Y]

/-- **The strips come to rest**, with the functions on them. -/
theorem areRestingSheets
    (h : IsStripCurve he u K r ℓ τ a G p q F E m₁ c₁ A A' C π₀ L₀ L₀' k' n n' S₀ X)
    (hS : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hF : AreRestingStrips he t ς T r τ q Q W F E A A' C X) (hK : 0 ≤ K) (hℓ : ℓ ∈ Ioc 0 (1 / 2))
    (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) (ht : t ∈ Ioc 0 1) (hς : |ς| = 1)
    (hδ : δ ∈ Ioc 0 ℓ) (hG : Continuous G) (hZ : X.Z = ∅) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hσ : HasEnd e s fun t => X.σ (ς * t)) (hw : Continuous w)
    (hv : HasEnd e w fun t y => imQ (X.v (ς * t) y)) :
    let j (κ : Fin g × Bool) := stripIndex τ κ.1 κ.2
    let D (i : Fin g) (x : ℝ) := derivMap e (fun _ => s) (0, Q i x)
    let Θ (i : Fin g) := restingMap he t (Q i) (W i)
    AreRestingSheets he u t ς 0 (fun i => Icc (q i false - r / 2) (q i true + r / 2)) X.v X.Ω X.σ
      X.π X.L X.L' (Sum.elim (fun _ => Ioo 0 1) (edgeInterval r δ q)) (stripPlaces r δ q)
      (Sum.elim Q fun κ => Q (j κ))
      (stripFields τ a G fun i x => (D i x).comp ((Θ i x).comp (.inr ℝ ℂ ℂ)))
      (stripFields τ a G fun i x => restingValue t (w (Q i x)) (D i x) (Θ i x))
      (Sum.elim F fun κ => F (j κ)) := by
  intro j D Θ
  have hA := h.isAtlas
  rw [hZ] at hA
  refine areRestingSheets_stripSheets hS hA h.isJoined hK hℓ hr hq isClosed_empty
    (fun z hz => hz.elim) hδ hG (fun i => ?_) hF.mem_interior h.page h.exists_eq fun i x hx => ?_
  · obtain ⟨K', hF⟩ := hF.exists_isSurfaceChart i
    intro z hz
    obtain ⟨N, G', J, hG', hzN, hN⟩ := hF.exists_isComplexChart z hz
    have h1 : Continuous fun x : ℂ => (x, (0 : ℂ)) := by fun_prop
    have h2 : ContinuousAt (fun x : ℂ => G' (x, 0)) z :=
      ContinuousAt.comp (g := G') (f := fun x : ℂ => (x, (0 : ℂ)))
        (hG'.contMDiffOn.continuousOn.continuousAt (hG'.isOpen.mem_nhds hzN)) h1.continuousAt
    have h3 : ∀ᶠ x in 𝓝 z, (x, (0 : ℂ)) ∈ N :=
      (h1.tendsto z).eventually_mem (hG'.isOpen.mem_nhds hzN)
    exact (h2.congr (h3.mono fun x hx => (hN x hx).2.1)).continuousWithinAt
  · obtain ⟨h1, h2, h3, -⟩ := h.tendsto_value hS hF ht.1 hς hs hσ hw hv hx
    exact ⟨h1, h2, h3⟩

/-- **Two curves with the same strips at late times** and with the same limits have common limits of
functions. -/
theorem exists_liftEnd {K₁ : ℝ} {p' : Fin g → Bool → ℝ} {F₁ : Fin g → ℂ → ℝ × Y}
    {E₁ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₁' c₁' : Fin g → ℂ → ℝ} {A₁ A₁' C₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {π₁ : ℝ × Y → ℂ} {L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {k₁' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n₁' : Fin g → ℂ → ℂ} {S₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {X₁ : WideCurve Y g} {T₁ : ℝ}
    (h : IsStripCurve he u K r ℓ τ a G p q F E m₁ c₁ A A' C π₀ L₀ L₀' k' n n' S₀ X)
    (h₁ : IsStripCurve he u K₁ r ℓ τ a G p' q F₁ E₁ m₁' c₁' A₁ A₁' C₁ π₁ L₁ L₁' k₁' n₁ n₁' S₁ X₁)
    (hS : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hS₁ : IsCurveSetting he u X₁.v X₁.Ω X₁.σ X₁.P X₁.B X₁.d X₁.foot X₁.R)
    (hF : AreRestingStrips he t ς T r τ q Q W F E A A' C X)
    (hF₁ : AreRestingStrips he t ς T₁ r τ q Q W F₁ E₁ A₁ A₁' C₁ X₁) (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁)
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (ht : t ∈ Ioc 0 1) (hς : |ς| = 1) (hG : Continuous G) (hG' : ∀ x, Function.Bijective (G x))
    (ha : ∀ i s, a i s ≠ 0) (hQ : ∀ i, InjOn (Q i) (stripInterval τ r q i)) (hZ : X.Z = ∅)
    (hZ₁ : X₁.Z = ∅) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hw : Continuous w)
    (hσ : HasEnd e s fun t => X.σ (ς * t)) (hv : HasEnd e w fun t y => imQ (X.v (ς * t) y))
    (hσ₁ : HasEnd e s fun t => X₁.σ (ς * t)) (hv₁ : HasEnd e w fun t y => imQ (X₁.v (ς * t) y)) :
    let I (j : Fin g) : Set ℝ := Icc (q j false - r / 2) (q j true + r / 2)
    ∃ A : LiftEnd Y g, IsClosed A.Z ∧ (∀ y ∈ A.Z, ∃ j b,
        A.s y ∈ Ioo (q j false - r) (q j true + r) ∧
          pathDeriv e (fun _ => s) 0 y (A.E y (EuclideanSpace.single j b)) ≠ 0) ∧
      A.IsEnd e t ς I X.σ X.π X.L X.L' ∧ A.IsEnd e t ς I X₁.σ X₁.π X₁.L X₁.L' := by
  intro I
  have h1 := h.areRestingSheets hS hF hK hℓ hr hq ht hς (right_mem_Ioc.2 hℓ.1) hG hZ hs hσ hw hv
  have h2 := h₁.areRestingSheets hS₁ hF₁ hK₁ hℓ hr hq ht hς (right_mem_Ioc.2 hℓ.1) hG hZ₁ hs hσ₁ hw
    hv₁
  have hpage (i : Fin g) := Ioo_subset_stripInterval (τ := τ) hr hq i
  have hedge (κ : Fin g × Bool) := edgeInterval_subset_stripInterval (τ := τ) hr hq hℓ.2 κ
  have hJ (κ : Fin g × Bool) : (if κ.2 then Icc (1 - ℓ / 2) (q κ.1 true + r / 2)
      else Icc (q κ.1 false - r / 2) (ℓ / 2)) ⊆ edgeInterval r ℓ q κ := by
    obtain ⟨i, s⟩ := κ
    cases s <;> intro x hx <;> simp only [edgeInterval, if_true, Bool.false_eq_true,
      if_false] at hx ⊢
    · exact ⟨by linarith [hx.1], by linarith [hx.2, hℓ.1]⟩
    · exact ⟨by linarith [hx.1, hℓ.1], by linarith [hx.2]⟩
  have hne {i : Fin g} {x : ℝ} (hx : x ∈ stripInterval τ r q i) {b : ℂ} (hb : b ≠ 0) :=
    (h.tendsto_value hS hF ht.1 hς hs hσ hw hv hx).2.2.2 b hb
  refine (h1.exists_liftEnd h2 hS hS₁ hς ht.1 hs hs hσ hσ₁ (w := 1)
    (V := fun j => Ioo (q j false - r) (q j true + r)) ?_ ?_ ?_ ?_ (fun κ x hx => by simp) ?_).imp
      fun A h3 => h3.2
  · rintro (i | κ)
    exacts [isOpen_Ioo, isOpen_edgeInterval r ℓ q κ]
  · rintro (i | ⟨i, _ | _⟩)
    exacts [isCompact_Icc, isCompact_Icc, isCompact_Icc]
  · rintro (i | κ)
    · exact fun x hx => ⟨by linarith [hx.1, hℓ.1], by linarith [hx.2, hℓ.1]⟩
    · exact hJ κ
  · rintro (i | κ)
    exacts [(hQ i).mono (hpage i), (hQ _).mono (hedge κ)]
  · rintro (i | κ) x hx
    · replace hx : x ∈ Ioo 0 1 := ⟨by linarith [hx.1, hℓ.1], by linarith [hx.2, hℓ.1]⟩
      obtain ⟨b, hb⟩ := (hG' x).2 (EuclideanSpace.single i 1)
      by_contra h3
      push Not at h3
      have h4 : b = ∑ j, EuclideanSpace.single j (b j) := by
        ext j
        simp
      have h5 (j : Fin g) : G x (EuclideanSpace.single j (b j)) i = 0 := by
        by_contra h5
        exact hne (hpage i hx) h5 (h3 j (b j)
          ⟨by linarith [(hq j).1, hx.1], by linarith [(hq j).2, hx.2]⟩)
      have h6 : G x b i = 0 := by
        rw [h4, map_sum]
        simp [h5]
      simp [hb] at h6
    · replace hx := hJ κ hx
      refine ⟨κ.1, 1, ?_, fun h3 => hne (hedge κ hx) (ha (stripIndex τ κ.1 κ.2) κ.2) ?_⟩
      · have h4 := hq κ.1
        simp only [edgeInterval] at hx
        split_ifs at hx
        · exact ⟨by linarith [hx.1, h4.1, hℓ.2], hx.2⟩
        · exact ⟨hx.1, by linarith [hx.2, h4.2, hℓ.2]⟩
      · simpa [stripFields] using h3

end IsStripCurve

end SeibergWitten.HeegaardPlug
