/-
The wide curves of strips that follow lines at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideFrame

/-!
# Strips at rest

A wide curve that consists of strips of lines at rest is a curve of lines at rest, so it can be
compared with the curves of discs.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.FollowLines.isStillCurve`: **the wide curves of strips at
  rest**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {s : FineScale w d} {τ : Fin g ≃ Fin g} {v : Fin g → ℂ}
  {x' : Fin g ⊕ Fin g → ℝ} {ξ f : Fin g ⊕ Fin g → ℝ → ℝ} {F₁ : Fin g → ℂ → ℝ × M}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {K ℓ : ℝ} {G₀ : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {π₀ : ℝ × M → ℂ} {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {X : WideCurve M g} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {G : ExactField o}

/-- The normal fields of constant functions in a chart are continuous. -/
private theorem continuousAt_chart {v : ℝ → M → Fin 3 → ℝ} {σ P B : ℝ → M → ℍ[ℝ]} {d K : ℝ}
    {foot : ℝ × M → ℝ × M} {U : Set ℂ} {F : ℂ → ℝ × M} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsCurveChart he u v σ P B d foot K U F k k' A A' C) {z : ℂ}
    (hz : U ∈ 𝓝 z) (hF : ContinuousAt F z) (b : ℂ) : ContinuousAt (fun z => k z b) z := by
  obtain ⟨r, hr, hU⟩ := nhds_basis_closedBall.mem_iff.1 hz
  let φ : ContDiffBump z := ⟨r / 2, r, by linarith, by linarith⟩
  obtain ⟨η, _, hη, -, -, -, h1, -⟩ := h.exists_field (fun x => (φ x : ℂ) * b) {
    contDiff := (ofRealCLM.contDiff.comp φ.contDiff).mul contDiff_const
    hasCompactSupport := (φ.hasCompactSupport.comp_left (g := ofReal) ofReal_zero).mul_right
    tsupport_subset := ((tsupport_mul_subset_left).trans
      (tsupport_comp_subset ofReal_zero φ)).trans (φ.tsupport_eq.trans_subset hU) }
  have h2 : ContinuousAt (fun x => η (F x).1 (F x).2) z :=
    (hη.1.continuous.continuousAt (x := F z)).comp hF
  refine h2.congr ?_
  filter_upwards [hz, φ.eventuallyEq_one] with x hx hx'
  rw [(h1 x hx).1, hx', Pi.one_apply, ofReal_one, one_mul]

omit [MeasurableSpace M] [BorelSpace M] [Nonempty S] in
/-- The points of the axes over the wide strip. -/
private theorem point_mem_Ioc [T2Space M] (N : AlignedField F A H P ν ε δ μ B) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right) (hμ : 0 < μ)
    (hε : ε ∈ Ioc 0 (1 / 4)) (j : Fin g ⊕ Fin g) {z : ℂ}
    (hz : N.rayPlace s s.strip j - 4 * μ < (edgeCoord (zeroSign j) z).re)
    (hz' : N.neckTime j z ≤ 0) :
    (s.axis o ι a b c T L j).point (N.neckTime j z) ∈ Ioc 0 (H.radius 0) := by
  have hlr := s.hasLongRay
  have hr : s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    rw [FineScale.strip]
    linarith [hlr.add_le, hlr.lt, hlr.add_le_tubeLength]
  have hr' : 90 ≤ s.strip := by
    rw [FineScale.strip]
    linarith [hlr.one_le]
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  refine ⟨?_, hH.radius_eq ▸ hA.point_zero ▸ hA.strictMono.monotone hz'⟩
  have h1 := N.point_rayPlace (s := s) hs hw hd (by linarith [hε.2]) hμ.ne' hr j
  set t := (N.delay j + (1 - 2 * ε) * N.rayPlace s s.strip j) / μ with ht
  have h2 : t - 4 < N.neckTime j z := by
    have h3 : t * μ = N.delay j + (1 - 2 * ε) * N.rayPlace s s.strip j := div_mul_cancel₀ _ hμ.ne'
    rw [AlignedField.neckTime, lt_div_iff₀ hμ]
    nlinarith [hε.1, hε.2]
  have h3 := (hA.ray (.refl _ _ _) t (h1.trans_le hr)).2.2.2 (t - 4) (by linarith)
  linarith [hA.strictMono h2]

/-- **The wide curve of strips at rest** consists of lines at rest. -/
theorem AlignedField.FollowLines.isStillCurve [T2Space M]
    (hF : N.FollowLines e τ v x' (N.rayPlace s s.strip) ξ f F₁ E m₁ c₁ A₁ A₁' Q univ)
    -- the curve
    (hX : IsStripCurve he u K (4 * μ) ℓ τ (fun i s => if s then (v i)⁻¹ else 1) G₀
      (edgePlaces (N.axisPlace 0)) (edgePlaces (N.rayPlace s s.strip)) F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀'
      k' n n' S₂ X)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => X.σ p.1 p.2)
    (hσ0 : ∀ t, X.σ t = X.σ 0)
    -- the axes
    (hA : ∀ i j, j = .inl i ∨ j = .inr (τ i) → N.FollowsAxis (s.axis o ι a b c T L j) j
      (j.elim (fun _ => v i) fun _ => 1) (N.rayPlace s s.strip j - 8 * μ) (F₁ i) (E i) (m₁ i)
        (c₁ i))
    (he' : ∀ (j : Fin g ⊕ Fin g) (r : ℝ), r ∈ Icc 0 (H.radius 0) → ∀ k : Fin 3,
      e k (N.handle j (spacePoint (r, 0))) = N.frame k (N.handle j (spacePoint (r, 0))))
    -- the field
    (hG : ∀ i (z : ℝ), z ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 4 * μ)
        (1 - N.rayPlace s s.strip (.inl i) + 4 * μ) →
      ∃ k : ℝ, 0 < k ∧ G.field (F₁ i z).2 = k • X.v 0 (F₁ i z).2)
    -- the tuple, and its motions
    (hx : ∀ p, p ∈ points x ↔ ∃ i, P (.inl i) (x' (.inl i)) = p)
    (hv : ∀ i, IsCorner P ν x' i (τ i) (v i)) (hD : IsPlugDiagram a b c T)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j)) (hG₀ : Continuous G₀)
    (hW : ∀ i, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → x ∈ onePoint φ c r g → P (.inl i) (x' (.inl i)) ∈ φ.source →
      ‖φ (P (.inl i) (x' (.inl i))) - c‖ < r → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ b : EuclideanSpace ℂ (Fin g), let k := Sum.inr (α := Fin g) (τ i)
        fderiv ℝ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) x).symm v))
            (extChartAt 𝓘(ℝ, Fin g → ℂ) x x) (W (discPlace ε μ s).re b) =
          fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G₀ s b i)))
    -- the numbers
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hB : H.radius 0 < B) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hℓ : ℓ ∈ Ioc 0 (1 / 2))
    (haxis : ∀ j, N.rayPlace s s.strip j < N.axisPlace 0 j ∧ N.axisPlace 0 j < 0) :
    N.IsStillCurve s G x W ξ f X := by
  set x₁ := N.rayPlace s s.strip
  let i₀ (j : Fin g ⊕ Fin g) : Fin g := j.elim id τ.symm
  let u' (j : Fin g ⊕ Fin g) : ℂ := j.elim (fun _ => v (i₀ j)) fun _ => 1
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hi (j : Fin g ⊕ Fin g) : j = .inl (i₀ j) ∨ j = .inr (τ (i₀ j)) := by
    rcases j with j | j <;> simp [i₀]
  -- the sheets and the walls
  have hsheet (j : Fin g ⊕ Fin g) (z : ℂ)
      (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ j - 4 * μ) ℓ) :
      X.π (F₁ (i₀ j) z) = z ∧ ∀ b, X.L (F₁ (i₀ j) z) b =
        derivMap e X.σ (F₁ (i₀ j) z) (E (i₀ j) z ((u' j)⁻¹ * b (j.elim id id))) := by
    rcases j with i | i
    · obtain ⟨h1, h2⟩ := hX.isJoined.sheet i true z (mem_sheetPart_edgePlaces.2 hz)
      exact ⟨h1, fun b => (h2 b).1⟩
    · obtain ⟨h1, h2⟩ := hX.isJoined.sheet i false z (mem_sheetPart_edgePlaces.2 hz)
      exact ⟨h1, fun b => (h2 b).1.trans (by simp [stripSheets, stripIndex, i₀, u'])⟩
  have hwall (j : Fin g ⊕ Fin g) (z : ℂ)
      (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ j - 4 * μ) 0) :
      X.m (j.elim id id) (z.re, z.im) = -zeroSign j * m₁ (i₀ j) z ∧
        X.c (j.elim id id) (z.re, z.im) = c₁ (i₀ j) z := by
    rcases j with i | i
    · have h1 := hX.wall_right i z (by
        have h1 : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 1 - z.re :=
          re_edgeCoord_edgeHandle i true z
        rw [h1] at hz
        simp only [edgePlaces, if_true]
        constructor <;> linarith [hz.1, hz.2])
      simpa [zeroSign, i₀] using h1
    · have h1 := hX.wall_left (τ.symm i) z (by
        have h1 : (edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) z).re = z.re :=
          re_edgeCoord_edgeHandle i false z
        rw [h1] at hz
        simpa [edgePlaces] using hz)
      simpa [zeroSign, i₀] using h1
  have hzero (i : Fin g) (z : ℂ)
      (hz : z.re ∈ Ioo (x₁ (.inr (τ i)) - 8 * μ) (1 - x₁ (.inl i) + 8 * μ)) :
      X.σ 0 (F₁ i z).2 = 0 := by
    have h1 := (hX.zero i z (by
      simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
      constructor <;> linarith [hz.1, hz.2])).2
    rwa [hσ0] at h1
  have hfst {i : Fin g} {z : ℂ}
      (hz : z.re ∈ Ioo (x₁ (.inr (τ i)) - 4 * μ) (1 - x₁ (.inl i) + 4 * μ)) :
      (F₁ i z).1 = (1 - 2 * ε) * z.im := by
    have h1 := (hF.add_eq i z 0 ⟨by linarith [hz.1], by linarith [hz.2]⟩ trivial trivial).1
    simpa using congrArg Prod.fst h1
  have hu0 (j : Fin g ⊕ Fin g) : u' j ≠ 0 := by
    rcases j with i | i
    · exact fun h => (hv i).im_ne_zero (by rw [show v i = 0 from h, zero_im])
    · exact one_ne_zero
  have hmem {j : Fin g ⊕ Fin g} {z : ℂ}
      (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ j - 4 * μ) 0) :
      z.re ∈ Ioo (x₁ (.inr (τ (i₀ j))) - 4 * μ) (1 - x₁ (.inl (i₀ j)) + 4 * μ) := by
    rcases j with i | i
    · have h1 : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 1 - z.re :=
        re_edgeCoord_edgeHandle i true z
      rw [h1] at hz
      exact ⟨by linarith [hz.2, haxis (.inr (τ (i₀ (.inl i))))], by
        simp only [i₀, Sum.elim_inl, id]
        linarith [hz.1]⟩
    · have h1 : (edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) z).re = z.re :=
        re_edgeCoord_edgeHandle i false z
      rw [h1] at hz
      exact ⟨by simpa [i₀] using hz.1, by linarith [hz.2, haxis (.inl (i₀ (.inr i)))]⟩
  -- the points of the curve
  have hreal {y : M} (hL : X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0) : ∃ i, ∃ z : ℝ,
      z ∈ Ioo (x₁ (.inr (τ i)) - 4 * μ) (1 - x₁ (.inl i) + 4 * μ) ∧ F₁ i z = (0, y) := by
    obtain ⟨i, z, hz, h1⟩ : ∃ i z,
        z.re ∈ Ioo (x₁ (.inr (τ i)) - 4 * μ) (1 - x₁ (.inl i) + 4 * μ) ∧ F₁ i z = (0, y) := by
      obtain h1 | ⟨i, s, z, hz, -, h1⟩ | ⟨-, -, h1, h2⟩ := hX.isJoined.cases (0, y)
      · obtain ⟨i, h2⟩ := hX.exists_eq (0, y) (Ioo_subset_Icc_self h1)
        exact ⟨i, _, ⟨by linarith [h1.1, haxis (.inr (τ i))], by linarith [h1.2, haxis (.inl i)]⟩,
          h2⟩
      · refine ⟨stripIndex τ i s, z, ?_, h1⟩
        cases s
        · have h2 : z.re ∈ Ioo (x₁ (.inr i) - 4 * μ) ℓ := hz
          simp only [stripIndex, Bool.false_eq_true, if_false, Equiv.apply_symm_apply]
          exact ⟨h2.1, by linarith [h2.2, haxis (.inl (τ.symm i)), hℓ.2]⟩
        · have h2 : z.re ∈ Ioo (1 - ℓ) (1 - x₁ (.inl i) + 4 * μ) := hz
          exact ⟨by linarith [h2.1, haxis (.inr (τ (stripIndex τ i true))), hℓ.2], h2.2⟩
      · simp [h1, h2] at hL
    have h2 : z = z.re := by
      have h2 := hfst hz
      rw [h1, eq_comm, mul_eq_zero] at h2
      exact Complex.ext (by simp) (by simpa using h2.resolve_left hc.ne')
    exact ⟨i, z.re, hz, h2 ▸ h1⟩
  have hcont (i : Fin g) (s : Bool) {z : ℂ} (hz : z ∈ sheetPart (4 * μ) ℓ (edgePlaces x₁) i s)
      (b : EuclideanSpace ℂ (Fin g)) :
      ContinuousAt (fun z => X.L (F₁ (stripIndex τ i s) z) b) z := by
    obtain ⟨U, hU, h1⟩ := hX.isAtlas.exists_isCurveChart i s
    have h2 := (isOpen_sheetPart _ _ _ i s).mem_nhds hz
    refine (continuousAt_chart h1 (Filter.mem_of_superset h2 hU)
      ((hX.isAtlas.continuousOn i s).1.continuousAt h2) (b i)).congr ?_
    filter_upwards [h2] with z' hz'
    exact ((hX.isJoined.sheet i s z' hz').2 b).1.symm
  -- the points of the tuple
  have hx0 (k : Fin g ⊕ Fin g) : |((x' k : ℝ) : ℂ).im| < δ := by rwa [ofReal_im, abs_zero]
  have hPx (k : Fin g ⊕ Fin g) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P k) (x' k) :=
    (hP k).contMDiffOn.contMDiffAt ((isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop)
      continuous_const).mem_nhds (hx0 k))
  have hK : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))).isClosed
  have hxK (i : Fin g) : P (.inl i) (x' (.inl i)) ∉ c.symm '' closedBall 0 1 := fun h =>
    disjoint_left.1 (hD.disjoint_lower i) (((hP (.inl i)).mem_iff _ (hx0 _)).2 (ofReal_im _))
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  refine
    { contDiffOn := fun j => (hF.contDiff j).contDiffOn
      mem_points := fun j => ?_
      eventually_eq_zero := hF.eventually_eq_zero
      pos := hF.pos
      page := ?_
      line := ?_
      axis := ?_
      field_eq := ?_
      cases := ?_ }
  · obtain ⟨m, hm⟩ := hF.exists_eq_add j
    have h1 : P j (ξ j 0) = P j (x' j) :=
      (((hP j).eq_iff _ _ (hx0 j) (by rwa [ofReal_im, abs_zero])).2 ⟨m, by simp [hm]⟩).symm
    rw [h1]
    rcases j with i | i
    · exact (hx _).2 ⟨i, rfl⟩
    · have h2 := (hv (τ.symm i)).eq
      rw [τ.apply_symm_apply] at h2
      exact (hx _).2 ⟨_, h2⟩
  · intro z hz φ hφ y r hy hxr f₁ y₀
    obtain ⟨t', k1, k2, k3, k4⟩ := exists_points_eq_cons_coordinate hxr rfl
    have hs : φ.symm y₀ ∈ points x := k1 ▸ Multiset.mem_cons_self _ _
    obtain ⟨i, hi⟩ := (hx _).1 hs
    have hy₀ : φ (φ.symm y₀) = y₀ := by
      have h1 := coordinate_eq k1 k2 k3 k4
      exact (eq_add_of_sub_eq' h1.symm :)
    let k : Fin g ⊕ Fin g := .inr (τ i)
    have hk : P k (x' k) = φ.symm y₀ := (hv i).eq.symm.trans hi
    let f₂ (r : ℝ) (y : ℂ) : M := (F.pageMap (ε + (1 - 2 * ε) * r, φ.symm y)).2
    have hp {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : F₁ i r = (0, f₂ r y₀) := by
      have h1 := hF.page i r hr trivial
      rw [hi] at h1
      refine Prod.ext ?_ ((congrArg Prod.snd h1).trans ?_)
      · simpa using hfst (i := i) (z := r) ⟨by
          rw [ofReal_re]
          linarith [hr.1, haxis (.inr (τ i))], by
          rw [ofReal_re]
          linarith [hr.2, haxis (.inl i)]⟩
      · simp [f₂]
    -- the section over the pages
    have hf₂ {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
        ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun q : ℝ × ℂ => f₂ q.1 q.2) (r, y₀) := by
      have h1 : (φ.symm y₀, 2 - (ε + (1 - 2 * ε) * r)) ∈ F.page.source := by
        refine F.mem_page_source_of_mem_Ioo (fun h => hxK i ?_) ⟨?_, ?_⟩
        · exact ⟨0, mem_closedBall_self zero_le_one, (hi.trans h).symm⟩
        · nlinarith [hr.1, hr.2, hε.1]
        · nlinarith [hr.1, hr.2, hε.1]
      have h2 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds h1)
      have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm y₀ :=
        (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
          (φ.open_target.mem_nhds (hy₀ ▸ φ.map_source k2))
      have h4 : (fun q : ℝ × ℂ => f₂ q.1 q.2) =
          fun q => F.page (φ.symm q.2, 2 - (ε + (1 - 2 * ε) * q.1)) := by
        ext q
        simp [f₂, PlugField.pageMap, discMap]
      rw [h4]
      exact h2.comp (r, y₀) ((h3.comp (r, y₀) contDiffAt_snd.contMDiffAt).prodMk
        (by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => 2 - (ε + (1 - 2 * ε) * q.1))
          (r, y₀)).contMDiffAt)
    have hΦ {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
        ContDiffAt ℝ ∞ (Function.uncurry fun r y => X.σ 0 (f₂ r y)) (r, y₀) :=
      (ContMDiffAt.comp (g := fun p : ℝ × M => X.σ p.1 p.2) (r, y₀) (hσ (0, f₂ r y₀))
        (contMDiffAt_const.prodMk (hf₂ hr))).contDiffAt
    let V (r : ℝ) (b : EuclideanSpace ℂ (Fin g)) : ℂ :=
      fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G₀ r b i))
    have hpage {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : X.π (F₁ i r) = r ∧ ∀ b,
        X.L (F₁ i r) b = fderiv ℝ (fun y => X.σ 0 (f₂ r y)) y₀ (V r b) := by
      have hr' := Ioo_subset_Icc_self hr
      obtain ⟨h1, h2⟩ := hX.page i r hr'
      obtain ⟨h3, h4, -⟩ := hX.isJoined.page (F₁ i r) (by rwa [h1])
      refine ⟨h3.trans h1, fun b => ?_⟩
      have h5 : (fun y => F.pageMap (ε + (1 - 2 * ε : ℝ) * r, P k y)) =ᶠ[𝓝 (x' k : ℂ)]
          fun y => ((0 : ℝ), f₂ r (φ (P k y))) := by
        filter_upwards [(hPx k).continuousAt.eventually_mem (φ.open_source.mem_nhds (hk ▸ k2)),
          (hPx k).continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds (hk ▸ hi ▸ hxK i))]
          with y hy hy'
        simp [f₂, PlugField.pageMap, discMap, φ.left_inv hy, F.height_eq_zero _ hy']
      have h6 := ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
        (φ.open_source.mem_nhds (hk ▸ k2))).comp (x' k : ℂ) (hPx k)
      have h7 : φ (P k (x' k)) = y₀ := by rw [hk, hy₀]
      have h8 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
          (fun y => F.pageMap (ε + (1 - 2 * ε : ℝ) * r, P k y)) (x' k) := by
        have h8 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y => f₂ r (φ (P k y))) (x' k) :=
          ContMDiffAt.comp (g := fun q : ℝ × ℂ => f₂ q.1 q.2) (f := fun y => (r, φ (P k y)))
            (x' k : ℂ) (h7 ▸ hf₂ hr') (contMDiffAt_const.prodMk_space h6)
        exact ((contMDiffAt_const.prodMk h8).mdifferentiableAt (by simp)).congr_of_eventuallyEq h5
      have h9 := hF.page i r hr' trivial
      have h10 := hF.frame i r hr trivial (G₀ r b i)
      rw [(hv i).eq] at h9
      rw [h4, (h2 b).1, ofReal_re]
      rw [h9] at h10 ⊢
      refine (derivMap_eq_fderiv hσ h8 h10.symm).trans ?_
      have h11 : (fun y => X.σ (F.pageMap (ε + (1 - 2 * ε : ℝ) * r, P k y)).1
          (F.pageMap (ε + (1 - 2 * ε : ℝ) * r, P k y)).2) =ᶠ[𝓝 (x' k : ℂ)]
            (fun y => X.σ 0 (f₂ r y)) ∘ fun y => φ (P k y) :=
        h5.mono fun y hy => by simp only [hy, Function.comp_apply]
      rw [h11.fderiv_eq, fderiv_comp]
      · rw [h7]
        rfl
      · rw [h7]
        exact (ContDiffAt.comp y₀ (hΦ hr') (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)
      · exact h6.contDiffAt.differentiableAt (by simp)
    have hall : X.π (F₁ i z) = z ∧ ∀ b,
        X.L (F₁ i z) b = fderiv ℝ (fun y => X.σ 0 (f₂ z y)) y₀ (V z b) := by
      by_cases hz' : z ∈ Ioo (0 : ℝ) 1
      · exact hpage hz'
      obtain ⟨i', s', rfl, hz₁⟩ : ∃ i' s', stripIndex τ i' s' = i ∧
          (z : ℂ) ∈ sheetPart (4 * μ) ℓ (edgePlaces x₁) i' s' := by
        obtain rfl | h1 := hz.1.eq_or_lt
        · refine ⟨τ i, false, by simp [stripIndex], mem_sheetPart_edgePlaces.2 ?_⟩
          rw [re_edgeCoord_edgeHandle, if_neg Bool.false_ne_true, ofReal_re]
          exact ⟨(by linarith [haxis (.inr (τ i))] : x₁ (.inr (τ i)) - 4 * μ < 0), hℓ.1⟩
        · obtain rfl := hz.2.eq_of_not_lt fun h2 => hz' ⟨h1, h2⟩
          refine ⟨i, true, by simp [stripIndex], mem_sheetPart_edgePlaces.2 ?_⟩
          rw [re_edgeCoord_edgeHandle, if_pos rfl, ofReal_re, sub_self]
          exact ⟨(by linarith [haxis (.inl i)] : x₁ (.inl i) - 4 * μ < 0), hℓ.1⟩
      refine ⟨(hX.isJoined.sheet i' s' z hz₁).1, fun b => ?_⟩
      have h1 := mem_closure_iff_nhdsWithin_neBot.1
        (by rwa [closure_Ioo zero_ne_one] : z ∈ closure (Ioo (0 : ℝ) 1))
      have h2 : ContinuousAt (fun r : ℝ => fderiv ℝ (fun y => X.σ 0 (f₂ r y)) y₀ (V r b)) z := by
        refine ((hΦ hz).fderiv (m := 0) (g := fun _ => y₀) contDiffAt_const
          (by simp)).continuousAt.clm_apply ?_
        have h3 : Continuous fun r => G₀ r b (stripIndex τ i' s') := by fun_prop
        simp only [V, collarFrame]
        fun_prop
      refine tendsto_nhds_unique (f := fun r : ℝ => X.L (F₁ (stripIndex τ i' s') r) b)
        (l := 𝓝[Ioo 0 1] z) ((ContinuousAt.comp (f := ofReal) (hcont i' s' hz₁ b)
          continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
        ((h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((hpage hr).2 b).symm
    rw [hp hz] at hall
    refine ⟨?_, hall.1, fun b => (hall.2 b).trans (congrArg _ ?_)⟩
    · have h1 := hzero i z ⟨by
        rw [ofReal_re]
        linarith [hz.1, haxis (.inr (τ i))], by
        rw [ofReal_re]
        linarith [hz.2, haxis (.inl i)]⟩
      rwa [hp hz] at h1
    · have h1 := hW i φ hφ y r hy hxr (hi ▸ k2) (hi ▸ k3) z hz b
      refine h1.symm.trans ?_
      rw [(mdifferentiableAt_coordinate hφ hy hxr).mfderiv, modelWithCornersSelf_coe, range_id,
        fderivWithin_univ]
      rfl
  · intro j z hz i c₁ p t f₁
    have hz0 := hmem (j := j) (z := z) ⟨by linarith [hz.1, haxis j], hz.2⟩
    have h1 := hF.line (i₀ j) j (hi j) z hz trivial
    obtain ⟨h2, h3⟩ := hsheet j z ⟨by linarith [hz.1, haxis j], by linarith [hz.2, hℓ.1]⟩
    have hF1 : F₁ (i₀ j) z = (0, f₁ (ξ j t)) := h1.eq.trans (Prod.ext (by simp) rfl)
    have h4 := hzero (i₀ j) z ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
    rw [hF1] at h2 h4
    refine ⟨h4, h2, fun t' => ?_, fun b => ?_⟩
    · have h5 := hwall j (z + t' * I) (by
        have h5 : (edgeCoord (zeroSign j) (z + t' * I)).re = p.re := by simp [edgeCoord, p]
        rw [h5]
        exact ⟨by linarith [hz.1, haxis j], hz.2⟩)
      obtain ⟨-, -, h6, h7, -⟩ := hF.add_eq (i₀ j) z t'
        ⟨by linarith [hz0.1], by linarith [hz0.2]⟩ trivial trivial
      rw [h6, h7, h1.mass, h1.shear] at h5
      simpa using h5
    · -- the normal vectors
      have ht : t ∈ Ioo 0 (N.delay j) := by
        have h5 := hz.1
        rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub, div_lt_iff₀ hc] at h5
        exact ⟨by nlinarith [hz.2], by linarith⟩
      have h5 : ((ξ j t : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
        ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using by positivity⟩
      have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y : ℂ => ((0 : ℝ), f₁ y))
          (ξ j t : ℂ) ((0 : ℂ →L[ℝ] ℝ).prod ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (ξ j t, t) :
            ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (.inl ℝ ℂ ℝ))) :=
        (hasMFDerivAt_const (c := (0 : ℝ)) (ξ j t : ℂ)).prodMk
          ((((N.isLineStrip j).contMDiffAt _ h5).mdifferentiableAt (by simp)).hasMFDerivAt.comp
            (ξ j t : ℂ) ((hasFDerivAt_id (𝕜 := ℝ) (ξ j t : ℂ)).prodMk
              (hasFDerivAt_const t (ξ j t : ℂ))).hasMFDerivAt)
      have h7 := h1.frame ((u' j)⁻¹ * b i)
      change _ = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) ((ξ j t : ℂ), t)
        (turnFrame (N.turn j (ξ j t, t)) ((u' j * ((u' j)⁻¹ * b i)).re / f j t +
          (u' j * ((u' j)⁻¹ * b i)).im * I), (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3)) at h7
      rw [mul_inv_cancel_left₀ (hu0 j)] at h7
      have h8 := h3 b
      rw [hF1] at h7 h8
      rw [h8]
      refine derivMap_eq_fderiv hσ h6.mdifferentiableAt ?_
      rw [h6.mfderiv]
      exact h7.symm
  · intro j z hz i Γ t₀ p
    have ht : N.neckTime j z ≤ 0 := (N.neckTime_nonpos_iff hμ (by linarith [hε.2])).2 hz.2
    have h1 (t' : ℝ) : (edgeCoord (zeroSign j) (z + t' * I)).re =
        (edgeCoord (zeroSign j) z).re := by
      simp [edgeCoord]
    have h2 (t' : ℝ) : N.neckTime j (z + t' * I) = t₀ := by
      simp only [AlignedField.neckTime, h1, t₀]
    obtain ⟨h3, -, -, h4⟩ := hA (i₀ j) j (hi j) z (by linarith [hz.1]) ht
    obtain ⟨h5, h6⟩ := hsheet j z ⟨hz.1, by linarith [hz.2, (haxis j).2, hℓ.1]⟩
    have hp := point_mem_Ioc N hs hw hd hH hμ hε j hz.1 ht
    rw [ofReal_im, mul_zero] at h3
    have h0 : X.σ 0 (N.handle j p) = 0 := by
      have h7 := hmem (j := j) (z := z) ⟨hz.1, by linarith [hz.2, (haxis j).2]⟩
      have h8 := hzero (i₀ j) z ⟨by linarith [h7.1], by linarith [h7.2]⟩
      rwa [h3] at h8
    rw [h3] at h5 h6
    refine ⟨h0, h5, fun t' => ?_, fun b => (h6 b).trans ?_⟩
    · obtain ⟨-, h7, h8, -⟩ := hA (i₀ j) j (hi j) (z + t' * I) (by rw [h1]; linarith [hz.1])
        (by rwa [h2])
      obtain ⟨h9, h10⟩ := hwall j (z + t' * I) (by
        rw [h1]
        exact ⟨hz.1, by linarith [hz.2, (haxis j).2]⟩)
      rw [h2] at h7 h8
      rw [h7] at h9
      rw [h8] at h10
      simpa using And.intro h9 h10
    · have hp' : p ∈ (N.handle j).source := N.axis_mem_source j (by
        rw [abs_of_pos hp.1]
        exact hp.2.trans_lt hB)
      have h7 : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q => ((0 : ℝ), N.handle j q)) p
          ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p)) :=
        (hasMFDerivAt_const (c := (0 : ℝ)) p).prodMk
          (((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
            ((N.handle j).open_source.mem_nhds hp')).mdifferentiableAt (by simp)).hasMFDerivAt
      refine derivMap_eq_fderiv hσ h7.mdifferentiableAt ?_
      have h8 (k : Fin 3) : e k (N.handle j p) = N.frame k (N.handle j p) :=
        he' j _ ⟨hp.1.le, hp.2⟩ k
      replace h8 : tangentVector e (0, N.handle j p) = tangentVector N.frame (0, N.handle j p) := by
        funext x
        simp only [tangentVector, h8]
        rfl
      have h9 := h4 ((u' j)⁻¹ * b i)
      rw [h3, ← h8, show _ * ((u' j)⁻¹ * b i) = b i from mul_inv_cancel_left₀ (hu0 j) _] at h9
      rw [h7.mfderiv]
      exact h9.symm
  · intro y h0 hL
    obtain ⟨i, z, hz, h1⟩ := hreal hL
    simpa only [h1] using hG i z hz
  · intro y h0 hL
    obtain ⟨i, z, hz, h1⟩ := hreal hL
    by_cases h4 : z ∈ Icc (0 : ℝ) 1
    · refine .inl ⟨z, h4, P (.inl i) (x' (.inl i)), (hx _).2 ⟨i, rfl⟩, ?_⟩
      have h5 := hF.page i z h4 trivial
      rw [h1] at h5
      simpa using congrArg Prod.snd h5.symm
    · obtain ⟨j, hj, h5⟩ : ∃ j, (j = .inl i ∨ j = .inr (τ i)) ∧
          (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ j - 4 * μ) 0 := by
        rcases lt_or_ge z 0 with h5 | h5
        · exact ⟨.inr (τ i), .inr rfl, by simpa [edgeCoord, zeroSign] using ⟨hz.1, h5⟩⟩
        · have h6 : 1 < z := not_le.1 fun h => h4 ⟨h5, h⟩
          refine ⟨.inl i, .inl rfl, ?_⟩
          norm_num [edgeCoord, zeroSign]
          constructor <;> linarith [hz.2]
      refine .inr ⟨j, z, ?_⟩
      rcases lt_or_ge (N.axisPlace 0 j) (edgeCoord (zeroSign j) z).re with h6 | h6
      · have h7 := (hF.line i j hj z ⟨h6, h5.2⟩ trivial).eq
        rw [h1] at h7
        exact .inl ⟨⟨h6, h5.2⟩, (congrArg Prod.snd h7).symm⟩
      · have h7 := (hA i j hj z (by linarith [h5.1])
          ((N.neckTime_nonpos_iff hμ (by linarith [hε.2])).2 h6)).1
        rw [h1] at h7
        exact .inr ⟨⟨h5.1, h6⟩, (congrArg Prod.snd h7).symm⟩

end SeibergWitten.HeegaardPlug
