/-
The limits of a line near a rigid surface are a setting of a constant disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticEnds

/-!
# The own end of a line near a rigid surface

A line near a rigid surface of the plug has limits at its ends. We show that these limits are a
setting of a constant disc that is at rest, and that the fields of the line converge to those of the
setting with all derivatives.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_setting_end`.
-/

open Filter FloerAnalysis HeegaardFloer Metric Set SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ δ₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G : ExactField o}
  {x y z : SymmetricProductSpace S g} {k m n j : ℕ} {σ₀ : Option ℂ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ς : ℤˣ} {z' : Fin g ⊕ Fin g → ℝ}
  {K₀ κ₀ ℓ₀ l a₀ a₁ b₁ t : ℝ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **The limits of a line** near a rigid surface are a setting of a constant disc, which is at
rest. -/
theorem AlignedField.RigidSurface.exists_setting_end
    (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hD : IsPlugDiagram a b c T) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hμℓ : μ < 2 * ℓ) (hd : 0 ≤ d) (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hε : ε ∈ Ioo 0 (1 / 2))
    (hA : IsClosed A) (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y)
    -- the end
    (hς : ς = 1 ∧ G = G₂ ∧ z = y ∧ j = m ∨ ς = -1 ∧ G = G₁ ∧ z = x ∧ j = k)
    (hz' : ∀ j, Tendsto (fun s : ℝ => R.edge j ((ς : ℤ) * s, 0)) atTop (𝓝 (z' j : ℂ)))
    -- the constant disc
    (hP : IsDiscPlan F H P ν ε δ K₀ κ₀ ℓ₀ l a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) z) (ζ.re, ζ.im)) fun j _ => z' j)
    (hG : N.IsGuided K₀ κ₀ ℓ₀ η (fun _ => z) (fun _ => G)
      (fun j => (N.guide j fun _ => z' j).curve) V)
    (hH : H.IsRaised H' a₁ b₁) (ht : t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x) (hμt : μ ≤ t) (hη : 0 < η)
    (hB : H.radius (d + 1) + 1 ≤ B)
    -- the line
    {S' r c' d' : ℝ} {σ P' B' : ℝ → M → ℍ[ℝ]} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Ω : Set (ℝ × M)}
    (hΩ : Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m) S' r
      (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) (hr : 2 * r ≤ R.radius)
    (hσ : IsCurveSetting N.isFrame u R.unit Ω σ P' B' d' foot R')
    (hσ' : IsTransverseSection N.isFrame u R.unit σ)
    (hσs : ∀ i : Fin 3, IsSteady N.frame (![σ, P', B'] i)) (hσσ : IsPositiveMultiple Ω c' R.σ σ)
    {W : Set M} (hW : IsOpen W) (hStW : R.still.carrier ⊆ W)
    (hξW : ∀ p ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve, p.2 ∈ W →
      ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) :
    ∃ (D : DiscSetting F H P ν ε δ K₀ κ₀ ℓ₀ a₀ a₁ b₁
        (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) z) (ζ.re, ζ.im)) (fun j _ => z' j) t)
      (h : M → ℝ) (U Q : Set M),
      D.IsOver N ∧ D.IsAtRest ∧ D.u = u ∧ D.moving = (fun _ => G) ∧
      (∀ j, D.curve j = (N.guide j fun _ => z' j).curve) ∧ (∀ s, D.HasRegion s) ∧
      D.domain = univ ×ˢ U ∧ D.region = univ ×ˢ Q ∧ (∀ y ∈ Q, y ∉ W) ∧
      (∀ s, D.form s = D.form 0 ∧ D.spinor s = D.spinor 0) ∧
      IsTransverseSection N.isFrame u D.v D.σ ∧
      -- the strength
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ (∃ m₀ > 0, ∀ y, m₀ ≤ h y) ∧
      (∃ M', ∀ y ∈ U, |h y - 1| ≤ M' * ‖D.σ 0 y‖ ^ 2) ∧
      -- the limits
      (∀ y ∈ U, ∀ᶠ s : ℝ in atTop, ((ς : ℤ) * s, y) ∈ Ω) ∧
      HasEnd N.frame (fun y => imQ (D.v 0 y)) (fun s y => imQ (R.unit ((ς : ℤ) * s) y)) ∧
      HasEnd N.frame (D.σ 0) (fun s => σ ((ς : ℤ) * s)) ∧
      HasEnd N.frame (D.form 0) (fun s => P' ((ς : ℤ) * s)) ∧
      HasEnd N.frame (D.spinor 0) (fun s => B' ((ς : ℤ) * s)) ∧
      HasEnd N.frame (fun y => (h y : ℍ[ℝ])) fun s y => (R.length ((ς : ℤ) * s) y : ℍ[ℝ]) := by
  have hn := contMDiff_direction N.isFrame u hσ.contMDiff_field hσ.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self N.isFrame u (hσ.field_ne_zero y)
  have hς' : ((ς : ℤ) : ℝ) = 1 ∨ ((ς : ℤ) : ℝ) = -1 := by
    obtain rfl | rfl := Int.units_eq_one_or ς <;> simp
  have hς1 : |((ς : ℤ) : ℝ)| = 1 := by rcases hς' with h | h <;> simp [h]
  have hH1 : H'.radius = H.radius := hH.radius_eq
  have hB1 : H'.radius 1 < B := by
    rw [hH1]
    linarith [H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  -- the limits of the functions
  have hst (i : Fin 4) :
      IsSteady N.frame (![σ, P', B', fun t y => imQ (R.unit t y)] i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact R.hasSurface.isSteady_field.clm N.isFrame imQCLM
    · convert hσs i using 1
      fin_cases i <;> rfl
  choose X hX hXe using fun i => (hst i).exists_hasEnd_mul (he := N.isFrame) hς'
  obtain ⟨v₀, -, hv₀⟩ := R.hasSurface.isSteady_field.exists_tendsto (he := N.isFrame) ς
  have hv (y : M) : imQ (v₀ y) = X 3 y :=
    tendsto_nhds_unique ((imQCLM.continuous.tendsto _).comp (hv₀ y)) ((hXe 3).tendsto y)
  obtain ⟨s₁, -, hs₁⟩ := R.hasSurface.isSteady.exists_hasEnd_mul (he := N.isFrame) hς'
  obtain ⟨-, hξ, Z, h, hZ, hZF, hsurf, hh, hfill, hS⟩ := R.exists_hasSurface_end hD hn hn1 hκ hℓ hμ
    hμℓ hd hδ hδ₀ hν hε hB1 hA hFA hf hfe hς hz' hv₀ hs₁.tendsto
  -- the set where the limits are good
  let U : Set M := {y | y ∉ interior R.still.carrier ∧ y ∉ F.short.image (R.radius / 2)}
  have hU (y : M) (hy : y ∈ U) : ∀ᶠ s : ℝ in atTop, ((ς : ℤ) * s, y) ∈ Ω := .of_forall fun s => by
    have h1 {x : ℝ} (hx : x ≤ R.radius / 2) : y ∉ F.short.image x := fun h =>
      hy.2 (image_mono (fun _ hp => lt_of_lt_of_le hp hx) h)
    have h2 : y ∉ F.short.image (1 / 2 * R.radius) := h1 (by linarith)
    rw [hΩ]
    exact ⟨fun _ => ⟨fun _ => h1 (by linarith), fun _ _ => h2, fun _ _ => h2⟩, hy.1⟩
  obtain ⟨d₀, foot₀, R₀, hσ₀, hσ₀'⟩ := hσ.exists_static hσ' hς1 (fun i => ⟨hX i, hXe i⟩) hv hU
  have hq : (fun ζ : ℂ => stripForm (.const (closedBall (0 : ℂ) 1) z) (ζ.re, ζ.im)) = fun _ => z :=
    funext fun ζ => stripForm_const z _
  have hZW (y : M) (hy : y ∈ Z) (hyW : y ∈ W) :
      ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = y := by
    refine R.isGuided.exists_handle_eq_end (p := (0, y)) hD hκ hℓ hμ hd hε hB1 hA hFA hf hfe ς
      (hς.imp (fun h => ⟨h.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.2.1⟩) hξ hW ?_ hξW ?_ hyW
    · linarith [hP.one_le, hP.add_le, hP.lt, hP.add_le_tubeLength, H.tubeLength_le_core,
        H.le_radius 0 le_rfl, hP.nine_le, H.strictMono_radius (show 0 < d + 1 by linarith)]
    · rw [hsurf]
      exact ⟨trivial, hy⟩
  have hZp (p : ℝ × M) (hp : p ∈ N.surface (fun ζ : ℂ => stripForm (.const (closedBall (0 : ℂ) 1) z)
      (ζ.re, ζ.im)) fun j => (N.guide j fun _ => z' j).curve)
      (hi : ∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) : p.2 ∈ Z \ W := by
    rw [hq, hsurf] at hp
    refine ⟨hp.2, fun h1 => ?_⟩
    obtain ⟨j, r, hr, h2⟩ := hZW p.2 hp.2 h1
    refine hi j ⟨_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (hr.1.trans hr.2)).2, h2⟩
    rw [norm_spacePoint_sq]
    simpa using pow_le_pow_left₀ hr.1 hr.2 2
  -- the two sections have the same zeros
  obtain ⟨b₀, C₀, hb₀, hσ1⟩ : ∃ b₀ C₀ : ℝ, 0 < b₀ ∧
      ∀ y ∈ U, b₀ * ‖s₁ y‖ ≤ ‖X 0 y‖ ∧ ‖X 0 y‖ ≤ C₀ * ‖s₁ y‖ := by
    obtain ⟨C₀, b₀, hb₀, h1⟩ := hσσ
    refine ⟨b₀ / 2, 2 * C₀, half_pos hb₀, fun y hy => ?_⟩
    have h2 : ∀ᶠ s : ℝ in atTop, b₀ / 2 * ‖R.σ ((ς : ℤ) * s) y‖ ≤ ‖σ ((ς : ℤ) * s) y‖ ∧
        ‖σ ((ς : ℤ) * s) y‖ ≤ 2 * C₀ * ‖R.σ ((ς : ℤ) * s) y‖ := by
      filter_upwards [hU y hy] with s hs
      obtain ⟨f, hf, hfC, h2, -⟩ := h1 _ hs
      have h3 := norm_sub_norm_le (f • R.σ ((ς : ℤ) * s) y) (σ ((ς : ℤ) * s) y)
      have h4 := norm_le_norm_add_norm_sub' (σ ((ς : ℤ) * s) y) (f • R.σ ((ς : ℤ) * s) y)
      rw [norm_smul, Real.norm_of_nonneg (hb₀.le.trans hf)] at h3 h4
      rw [norm_sub_rev] at h3
      have h5 := norm_nonneg (R.σ ((ς : ℤ) * s) y)
      dsimp only at h2
      constructor <;> nlinarith
    have h3 := (hXe 0).tendsto y
    have h4 := (hs₁.tendsto y).norm
    exact ⟨le_of_tendsto_of_tendsto (h4.const_mul _) h3.norm (h2.mono fun _ => And.left),
      le_of_tendsto_of_tendsto h3.norm (h4.const_mul _) (h2.mono fun _ => And.right)⟩
  let D : DiscSetting F H P ν ε δ K₀ κ₀ ℓ₀ a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) z) (ζ.re, ζ.im)) (fun j _ => z' j) t :=
    { support := A
      handle := H'
      μ := μ
      size := B
      width := η
      field := N
      moving := fun _ => G
      curve := fun j => (N.guide j fun _ => z' j).curve
      guide := V
      u := u
      v := fun _ => v₀
      domain := univ ×ˢ U
      σ := fun _ => X 0
      form := fun _ => X 1
      spinor := fun _ => X 2
      radius := d₀
      foot := fun p => (p.1, foot₀ p.2)
      footDeriv := R₀
      region := univ ×ˢ (Z \ W)
      isRaised := hH
      inv_le_integral := ht
      pos := hμ
      le := hμt
      width_pos := hη
      radius_le := hB
      page_notMem := hFA
      frame_eq := R.frame_eq
      direction_eq := fun p hp _ hF => (disjoint_left.1 hZF hp.2.1 hF).elim
      isDiscSection := {
        isGuided := hq ▸ hG
        curve_eq := fun j s t ht => edgeCurve_eq_of_le (σ := zeroSign j) (f := fun _ => (z' j : ℂ))
          hμ (by linarith [ht.2])
        isCurveSetting := hσ₀
        eventually_field_eq := fun p hp hr => by
          filter_upwards [continuousAt_snd.eventually_mem (hfill.isClosed.isOpen_compl.mem_nhds
            fun h1 => (hZp p hp hr).2 (hStW (interior_subset (R.hasSurface.subset_interior h1))))]
            with x hx using ⟨_, hfill.pos _, hfill.field_eq _ hx⟩
        eq_zero_iff := fun p hp h0 => by
          obtain ⟨-, h1⟩ := interior_subset hp
          rw [hq, hsurf]
          refine Iff.trans ?_ ((hS.isMovingSectionAt p fun h2 => h1.1
            (R.hasSurface.subset_interior h2)).eventually_eq_zero_iff.self_of_nhds.trans
              (or_iff_left fun ⟨_, s, _, h3⟩ => h0 ((F.winding_eq_zero_iff _).2 ⟨s, h3⟩)))
          obtain ⟨h2, h3⟩ := hσ1 p.2 h1
          rw [← norm_eq_zero, ← norm_eq_zero (a := s₁ p.2)]
          constructor <;> intro h4 <;> rw [h4] at h2 h3
          · exact le_antisymm (nonpos_of_mul_nonpos_right h2 hb₀) (norm_nonneg _)
          · exact le_antisymm (by simpa using h3) (norm_nonneg _) }
      isClosed_region := isClosed_univ.prod (hZ.sdiff hW)
      region_subset := by
        rw [interior_prod_eq, interior_univ]
        refine prod_mono subset_rfl fun y hy => mem_interior.2 ⟨(R.still.carrier ∪
          R.tube '' {p | ‖p.2‖ ≤ R.radius / 2})ᶜ, fun y hy => ?_, ?_, fun h1 => ?_⟩
        · exact ⟨fun h1 => hy (.inl (interior_subset h1)), fun ⟨p, hp, h1⟩ =>
            hy (.inr ⟨p, (show ‖p.2‖ < R.radius / 2 from hp).le, h1⟩)⟩
        · exact (R.still.isClosed_carrier.union (VortexLine.LinearTube.isClosed_image
            (half_lt_self R.radius_pos))).isOpen_compl
        · rcases h1 with h1 | ⟨p, hp, h1⟩
          · exact hy.2 (hStW h1)
          · exact disjoint_left.1 hZF hy.1 ⟨p, hp.trans_lt ((half_lt_self R.radius_pos).trans_le
              R.radius_le), h1⟩
      mem_region := fun p hp hi _ => ⟨trivial, hZp p hp hi⟩ }
  refine ⟨D, h, U, Z \ W, ⟨rfl, rfl, rfl, rfl, .rfl⟩, ⟨fun j r t => N.curve_guide_const_eq j _ r t,
    fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, rfl, rfl, fun _ => rfl, ?_, rfl, rfl,
    fun y hy => hy.2, fun _ => ⟨rfl, rfl⟩, hσ₀', hfill.contMDiff_length, ?_, ?_, hU, ?_, hXe 0,
    hXe 1, hXe 2, ?_⟩
  · exact fun s p hp hi _ => ⟨trivial, hZp p hp hi⟩
  · obtain ⟨c, hc, h1⟩ := hS.exists_pos
    exact ⟨c, hc, h1 0⟩
  · obtain ⟨C₁, h1⟩ := hS.exists_abs_sub_le
    refine ⟨|C₁| * b₀⁻¹ ^ 2, fun y hy => (h1 0 y fun h2 => hy.1
      (R.hasSurface.subset_interior h2)).trans ?_⟩
    have h3 : ‖s₁ y‖ ≤ b₀⁻¹ * ‖X 0 y‖ := by
      rw [le_inv_mul_iff₀ hb₀]
      exact (hσ1 y hy).1
    calc C₁ * ‖s₁ y‖ ^ 2 ≤ |C₁| * (b₀⁻¹ * ‖X 0 y‖) ^ 2 := by gcongr; exact le_abs_self _
      _ = _ := by rw [mul_pow, mul_assoc]
  · rw [show (fun y => imQ (D.v 0 y)) = X 3 from funext hv]
    exact hXe 3
  · obtain ⟨h₁, -, h1⟩ := (R.hasSurface.isSteady_length.clm N.isFrame
      (algebraMapCLM ℝ ℍ[ℝ])).exists_hasEnd_mul (he := N.isFrame) hς'
    have h2 : (fun y => (h y : ℍ[ℝ])) = h₁ := funext fun y => tendsto_nhds_unique
      (((algebraMapCLM ℝ ℍ[ℝ]).continuous.tendsto _).comp (hh y)) (h1.tendsto y)
    rw [h2]
    exact h1

end SeibergWitten.HeegaardPlug
