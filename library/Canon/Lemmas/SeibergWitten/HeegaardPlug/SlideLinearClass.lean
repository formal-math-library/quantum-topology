/-
The linearised equations near lines that slide slowly are nearly complex linear.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ProductSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomCore
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSurfaceDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# Nearly complex linear equations near lines that slide

In an aligned field of a plug, one line of a generator slides slowly in the neck of a handle. Two
copies of the manifold exchange their fields near the zeros. We show that the linearised equations
near the sliding lines are nearly complex linear where this exchange is not complete.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_isLinearClass_slide`
-/

open Filter HeegaardFloer Manifold SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The linearised equations near lines that slide slowly are nearly complex linear** for the
direction of the moving field, where the exchange of two copies is not complete. -/
theorem IsAligning.exists_holds_isLinearClass_slide (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram a b c T) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) (j : Fin g ⊕ Fin g) (E : ℝ → Slide) {f : ℂ → ℝ}
    (hf : VortexLine.IsProfile (1 / 2) f) :
    ∃ E' : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ,
      (∀ n {d : ℝ} (s : FineScale w d) M, E' n { s with bound := M } = E' n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n d _ _ _} s η N =>
      ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : ℝ → ExactField o),
        N.IsSlide j (E d) Θ K → ∀ s₁, N.IsStillAt j (E d) K x x' G s₁ →
      let n' (p : ℂ × ℝ) : M := N.neck j (p.1 + (E d).curve (0, p.2), p.2)
      ∀ Z₁, ∀ ζ ∈ Ioc (0 : ℝ) (1 / 4),
        MapsTo n' (lineBox (E d).first (E d).last ζ) (N.handle j).target →
        IsSlidingLine K Θ Z₁ n' (E d).first (E d).last ζ →
        ∀ Γ, IsSpeedFamily K Θ Z₁ n' (E d).first (E d).last ζ Γ →
      ∃ κ > 0, ∀ {c' : ℝ → ℝ}, ContDiff ℝ ∞ c' →
        (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ) →
      -- the surface and its lines
      ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ K₂ : ℝ}
        {R : N.SolvableSurface (K 0).isFrame u G₁ G₂ k k 0 δ₁ η₁}, R.IsSliding Γ Θ c' s₁ x x' K₂ →
        R.HasRoom s → ∀ {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
          {z : ℝ → ℝ → MonopoleFloer.Field M} (Λ : R.LineStart f ε₁ x₁ x₂ z), 4 * Λ.r < R.radius →
      -- the weight
      ∀ {θ θ' : M → ℝ} {ℓ r₁ r₂ : ℝ}, N.IsEdgeFunction ℓ r₁ r₂ θ → r₂ ≤ s.right + s.room / 2 →
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' → (∀ y ∈ R.still.carrier, θ' y = 0) →
        (∀ y ∈ R.tube.image R.radius, θ' y = 0) → EqOn θ' θ (Prod.snd '' R.surface) →
      ∀ {Z : StripSize g}, N.IsStripSize s Z → E' n s ≤ Z.exchange → ∀ ε₂ : ℝ,
        WideCurve.IsLinearClass (K 0).isFrame u (Z.exchange / (8 * Z.r))
          (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (R.field t).field)
          (fun _ => θ') (Λ.IsStart ε₂) := by
  obtain ⟨C₀, hC₀, hlin⟩ := AlignedField.SolvableSurface.exists_isLinearClass hf
  obtain ⟨C, hC⟩ := hA.exists_holds_norm_fieldDeriv_slide_le hF hD hw hx hx' j E
  obtain ⟨d₁, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hx hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hx' one_pos one_pos
  obtain ⟨r₀, hr₀, hcol⟩ := hA.exists_hasCollar
  refine ⟨fun n _ s => 32 * C₀ * |C n s.handle|, fun _ _ _ _ => rfl, ((hC.and
    (hA.holds_apply_two_eq_zero hF hw hr₀ hr₀ hcol).holdsWithScale).and (.of_isFlat
      (Q := fun {n d H μ B} s η N => (0 < μ ∧ ε n ∈ Ioo 0 (1 / 4) ∧ H.radius (d + 1) + 1 ≤ B ∧
        s.handle.IsRaised H s.left s.right ∧ ∀ q ∈ (F n).page.source,
          q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).page q ∉ A n ∧
            (F n).IsProductAt (F n).height (F n).page q) ∧ ∀ G, N.IsStill η x' G →
          ∃ (K : ℝ) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ),
            N.IsGuided K 1 1 η (fun _ => x) (fun _ => G) ξ V ∧
              ∀ j t, ξ j (0, t) = (N.guide j fun _ => x' j).curve (0, t))
      ⟨0, d₁, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH hH' _ => ?_⟩)).mono
        fun {n d H μ B} s η N h => ?_⟩
  · obtain ⟨K, hK⟩ := hstill d hd H
    filter_upwards [hA.eventually_isProductAt, hA.eventually_le,
      hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn hδ hε
    rw [← hF.page_eq n, ← hF.height_eq n] at hn
    refine .of_forall fun _ => .of_forall fun _ H' hr _ => ?_
    filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
    obtain ⟨η₁, hη₁, h1⟩ := hK H' hr.stretch_eq hr.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
      ⟨hA.pos_right n, hδ⟩ hB
    filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
    filter_upwards [h1 η hη, self_mem_nhdsWithin] with μ h1 hμ N _
    refine ⟨⟨hμ, ⟨hA.pos_left n, hε⟩, hr.radius_eq ▸ hB, hr, hn⟩, fun G hG => ?_⟩
    obtain ⟨ξ, V, h2, -, h3⟩ := (h1 N).2 G hG
    exact ⟨K, ξ, V, h2, fun j t => (h3 j 0 t).2⟩
  · obtain ⟨⟨hC, hline⟩, ⟨hμ, hε, hB, hH, hpage⟩, hG⟩ := h
    intro G hGs Θ K hK s₁ hKG n' Z₁ ζ hζ hn' hZ₁ Γ hΓ
    obtain ⟨κ, hκ, hC⟩ := hC G hGs Θ K hK s₁ hKG Z₁ ζ hζ hn' hZ₁ Γ hΓ
    refine ⟨κ, hκ, ?_⟩
    intro c' hc hc' u G₁ G₂ k δ₁ η₁ K₂ R hR hroom ε₁ x₁ x₂ z Λ hr θ θ' ℓ r₁ r₂ hθ hr₂ hθ' hθN
      hθT hθθ' Z hZ hCZ ε₂
    have hd : 0 < d := by linarith [hK.isFlat.one_le, hK.isFlat.lt, hK.isFlat.le_sub]
    have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius (by linarith : 0 < d + 1)]
    have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (by linarith : d < d + 1)]
    have hHB : H.core < B := (H.le_radius 0 le_rfl).trans_lt hB0
    have hsB : s.right + s.room ≤ B := by
      linarith [s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core, hH.core_eq]
    have hs (p : ℝ × M) (hp : p ∈ R.surface) :
        p.2 ∈ (fun y => Θ (c' p.1) ((Θ s₁).symm y)) '' N.stillLines x x' := by
      rwa [hR.surface_eq] at hp
    refine hlin Λ (s := s) hsB hHB hr (fun y hy h0 => hroom.mem_interior_core hμ hsB hy h0) hθ' hθN
      hθT rfl (r := C n s.handle / μ) (fun p hp _ h0 => ?_) (fun p hp hp1 h0 hpT hσ => ?_) ?_ ?_ ε₂
    · simp only [hR.field_eq]
      exact hC hc (hc' p.1).1 (hc' p.1).2.1 (hc' p.1).2.2 p.2 (hs p hp.1) h0
    · have hθ1 : θ p.2 ≠ 1 := hθθ' ⟨p, hp.1, rfl⟩ ▸ hp1
      obtain ⟨z, hz, hzp⟩ := hs p hp.1
      obtain ⟨t, ht, h1⟩ | ⟨h1, h2⟩ := hK.eq_neck_or hμ (hA.pos_right n)
        ⟨hε.1, by linarith [hε.2]⟩ hBd (fun q hq hq2 => (hpage q hq hq2).1) (hline j) hKG rfl hζ hn'
          hZ₁ hΓ hz
      · refine (hθ1 ?_).elim
        rw [← hzp]
        change θ (Θ (c' p.1) ((Θ s₁).symm z)) = 1
        rw [h1, (N.mfderiv_neck hμ (hA.pos_right n) (by linarith) j _ ht).1]
        have h3 := N.lt_delay j
        have h4 : μ * t < μ * (d + 2) := by gcongr; linarith [ht.2]
        have h5 := hA.pos_right n
        refine hθ.line_eq ⟨⟨by dsimp only; linarith, by
          dsimp only; linarith [mul_pos hμ ht.1]⟩, ?_⟩ (by dsimp only; linarith)
        rw [Complex.ofReal_im, abs_zero]
        positivity
      · obtain rfl : z = p.2 := (h1 (c' p.1)).symm.trans hzp
        obtain ⟨K₀, ξ, V, hGu, hξ⟩ := hG G hGs
        have hz0 : (0, p.2) ∈ N.surface (fun _ => x) ξ := by
          obtain (h7 | ⟨j, t, ht, h7⟩) | h7 := hz
          · exact .inl (.inl h7)
          · exact .inl (.inr ⟨j, t, ht, by rw [hξ j t]; exact h7⟩)
          · exact .inr h7
        obtain ⟨y, hy, hy2, hyz⟩ | ⟨i, r, hr, hrz⟩ :=
          hθ.page_or_axis hGu hμ one_pos hd.le hε.1 hB0 hz0 hθ1
        · have hyA := hyz ▸ (hpage y hy hy2).1
          refine R.spinor_eq_zero_of_isProductAt Λ.isCurveSetting hp.2 (fun h3 =>
            (interior_subset hp.2).2 (R.hasSurface.subset_interior h3)) (h := (F n).height)
              (F n).isSmoothChart_page (hyz ▸ (F n).page.map_source hy) ?_ hσ
          have h3 : ∀ᶠ q in 𝓝 p.2, q ∈ (F n).page.target ∧
              ((F n).page.symm q).2 ∈ Ioo (1 + ε n) (2 - ε n) := by
            have h4 := (F n).page.map_source hy
            rw [hyz] at h4
            refine ((F n).page.open_target.eventually_mem h4).and
              (((F n).page.continuousAt_symm h4).snd.eventually (isOpen_Ioo.mem_nhds ?_))
            change ((F n).page.symm p.2).2 ∈ _
            rwa [← hyz, (F n).page.left_inv hy]
          filter_upwards [h2, hGu.eventually_field_eq_of_notMem hμ hyA,
            (hA.isClosed n).isOpen_compl.mem_nhds hyA, h3] with q h2 h4 hqA ⟨h5, h6⟩
          have h7 := N.field_eq_of_notMem (hA.isClosed n) hB0 hqA
          refine ⟨(hpage _ ((F n).page.map_target h5) h6).2, h7.2, fun t => ?_, fun i =>
            (h2.1 i).trans (N.frame_eq q hqA i)⟩
          rw [hR.field_eq, h2.2, h4 0, h7.1]
        · refine (h0 ?_).elim
          rw [← hrz, N.exchangeAngle_axis s i ⟨hr.1, by linarith [hr.2, s.nine_le_room]⟩,
            FineScale.exchangePart_eq_one, sub_self, mul_zero]
          linarith [hr.2, s.nine_le_room]
    · rw [hZ.r_eq, mul_div_assoc', div_le_div_iff₀ hμ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (C n s.handle)) hC₀]
    · have h1 := Z.r_pos
      exact div_nonneg ((by positivity : 0 ≤ 32 * C₀ * |C n s.handle|).trans hCZ) (by positivity)

end SeibergWitten.HeegaardPlug
