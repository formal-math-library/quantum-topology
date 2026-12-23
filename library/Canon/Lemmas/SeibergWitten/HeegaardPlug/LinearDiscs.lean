/-
The linearised Seiberg-Witten equations near the surfaces of discs in a plug are nearly complex
linear.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidAntilinear
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomCore
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceFieldDeriv

/-!
# The equations near discs in a plug

Two copies of a manifold exchange the fields in the handles of a plug, and elsewhere they turn the
fields by the direction of a moving field. If this field follows a holomorphic disc, its derivatives
along the surface of the disc are at most a constant over the scale of the handles. In the pages,
away from their edges, the linearised equation of the surface is complex linear. So the linearised
Seiberg-Witten equations near the lines of the disc are nearly complex linear, if the bound for the
exchange in the numbers of the strip is not small.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isLinearClass`: one field of the plug.
* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_isLinearClass`: all fine fields.
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℝ}

/-- On the first part of the rays the exchange is complete. -/
private theorem exchangeAngle_axis_eq_zero {H : Handle w d} {μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} (hs : s.right + s.room ≤ B)
    {j : Fin g ⊕ Fin g} {r : ℝ} (hr : r ∈ Ico 0 (s.right + s.room / 2)) :
    N.exchangeAngle s (N.handle j (spacePoint (r, 0))) = 0 :=
  (N.eventually_exchangeAngle_eq_zero s j hs (p := spacePoint (r, 0))
    (by simpa [spacePoint] using ⟨by linarith [hr.1], hr.2⟩)
    (by simp [spacePoint])).self_of_nhds

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ) ω S]

/-- **The linearised equations near the surfaces of discs**, for one field of the plug: they are
nearly complex linear, up to terms of the size `E / μ`. -/
theorem PlugField.exists_isLinearClass (F : PlugField o ι a b c thin T L) (H : Handle w d)
    (hw : 0 < w) (hd : 2 < d) (hδ : 0 < δ) (K : ℝ)
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hA : IsClosed A) (hε : 0 < ε)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.IsProductAt F.height F.page x)
    (hAF : Disjoint A (F.inner ε)) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ E μ₀ : ℝ, 0 < μ₀ ∧ ∀ {s : FineScale w d} {H' : Handle w d} {μ B κ ℓ η : ℝ}
      {N : AlignedField F A H' P ν ε δ μ B} {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
      {k m n : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ}
      (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀), R.toSolvable.HasRoom s →
      H.IsRaised H' s.left s.right → 0 < μ → μ ≤ μ₀ → H'.radius 0 < B → H'.core < B →
      s.right + s.room ≤ B → 0 < ℓ →
      -- the weight
      ∀ {x₀ r₁ r₂ : ℝ} {θ θ' : M → ℝ}, N.IsEdgeFunction x₀ r₁ r₂ θ → r₂ ≤ s.right + s.room / 2 →
      (∀ p ∈ N.surface q R.curve, θ' p.2 = θ p.2) → (∀ y, θ' y ≠ 0 → θ y ≠ 0) →
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' →
      (∀ y ∈ R.still.carrier ∪ R.toSolvable.tube.image R.radius, θ' y = 0) →
      -- the lines
      ∀ {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
        (Λ : R.toSolvable.LineStart f ε₁ x₁ x₂ z), 4 * Λ.r < R.radius → ∀ {c₀ : ℝ}, E / μ ≤ c₀ →
      ∀ ε₂ : ℝ, WideCurve.IsLinearClass N.isFrame u c₀
        (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (R.field t).field)
        (fun _ => θ') (Λ.IsStart ε₂) := by
  have hFA (x : S × ℝ) (hx : x ∈ F.page.source) (hxε : x.2 ∈ Ioo (1 + ε) (2 - ε)) :
      F.page x ∉ A := fun h => disjoint_left.1 hAF h (.inl (.inl ⟨x, ⟨hx, trivial, hxε⟩, rfl⟩))
  obtain ⟨C₀, hC₀, hlin⟩ := AlignedField.SolvableSurface.exists_isLinearClass hf
  obtain ⟨K', μ₀, hμ₀, hder⟩ :=
    F.exists_norm_fieldDeriv_surface_le H hw hd hδ (le_max_right K 0) hP hν hA hε hFA
  refine ⟨C₀ * |K'|, min μ₀ 1, lt_min hμ₀ one_pos, ?_⟩
  intro s H' μ B κ ℓ η N C q u G₁ G₂ x k m n δ₁ η₁ σ₀ R hR hH hμ hμμ hB hcore hsB hℓ x₀ r₁ r₂ θ θ'
    hθ hr₂ hθs hθ0 hθ' hθ1 ε₁ x₁ x₂ z Λ hr c₀ hc₀ ε₂
  have hd0 : 0 ≤ d := by linarith
  have hK : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (R.norm_deriv_le 0 (F.short (0, 0)))
    exact nonneg_of_mul_nonneg_left (mul_assoc K μ _ ▸ h1) (by positivity)
  have hE : 0 ≤ C₀ * |K'| / μ := by positivity
  -- the parts of the surface
  have hcases {p : ℝ × M} (hp : p ∈ N.surfaceWith q R.curve σ₀) :
      p ∈ N.surface q R.curve ∨ ∃ σ ∈ σ₀, p ∈ F.plane σ := by
    cases σ₀
    · exact .inl hp
    · exact hp.imp_right fun h => ⟨_, rfl, h⟩
  refine hlin Λ hsB hcore hr (fun y hy h0 => hR.mem_interior_core hμ hsB hy h0) hθ'
    (fun y hy => hθ1 y (.inl hy)) (fun y hy => hθ1 y (.inr hy)) (r := |K'| / μ) rfl
    (fun p hp hpθ hps => ?_) (fun p hp hpθ hps hpT h0 => ?_) (by rwa [mul_div_assoc'])
    (hE.trans hc₀) ε₂
  · obtain h1 | ⟨σ, hσ, h1⟩ := hcases hp.1
    · have h2 (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Icc s.left s.right) :
          N.handle j (spacePoint (r, 0)) ≠ p.2 := fun h2 => hps <| by
        rw [← h2]
        exact exchangeAngle_axis_eq_zero hsB ⟨by
          linarith [hr.1, s.hasLongRay.one_le, s.hasLongRay.add_le, s.room_pos], by
          linarith [hr.2, s.room_pos]⟩
      have h3 : N.IsGuided (max K 0) κ ℓ η q R.field R.curve R.guide := by
        rw [max_eq_left hK]
        exact R.isGuided
      obtain ⟨h3, h4⟩ := hder hH hμ (hμμ.trans (min_le_left _ _)) (hH.radius_eq ▸ hB) hℓ h3 p h1 h2
      refine ⟨fun i => (h3 i).trans (by gcongr; exact le_abs_self K'), h4.trans ?_⟩
      rw [le_div_iff₀ hμ]
      exact (mul_le_mul (le_abs_self K') (hμμ.trans (min_le_right _ _)) hμ.le
        (abs_nonneg K')).trans_eq (mul_one _)
    · refine absurd (hθ.back_eq ?_) (hθ0 _ hpθ)
      have h2 := R.im_mem σ hσ
      exact mem_iUnion₂.2 ⟨σ.im, ⟨h2.1.le, h2.2.le⟩, PlugField.mem_slice_of_mem_plane h1⟩
  · have hpA : p.2 ∉ A := by
      obtain h1 | ⟨σ, hσ, h1⟩ := hcases hp.1
      · obtain ⟨y, hy, hyε, h2⟩ | ⟨j, r, hr, h2⟩ :=
          hθ.page_or_axis R.isGuided hμ hℓ hd0 hε hB h1 (hθs p h1 ▸ hpθ)
        · exact h2 ▸ hFA y hy hyε
        · exact absurd (h2 ▸ exchangeAngle_axis_eq_zero hsB ⟨hr.1, hr.2.trans_le hr₂⟩) hps
      · exact fun h2 => disjoint_left.1 hAF h2 (.inl (.inr (F.mem_back p.2 _
          (by simpa using R.im_mem σ hσ) (PlugField.mem_plane_iff.1 h1))))
    exact R.spinor_eq_zero hA hμ hd0 hB hε hℓ hF Λ.isCurveSetting Λ.isPositiveMultiple hp.2 hpA
      (fun h1 => (interior_subset hp.2).2 (R.hasSurface.subset_interior h1)) h0

/-- **The linearised equations near the surfaces of discs** are nearly complex linear over all fine
fields, where the fields are turned by the direction of the moving field, if the bound for the
exchange in the numbers of the strips is not small. -/
theorem IsAligning.exists_holds_isLinearClass {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :
    ∃ E : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), E n { s with bound := M } = E n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n d H _ _} s _ N => ∀ {Z : StripSize g}, N.IsStripSize s Z →
        E n s ≤ Z.exchange →
      ∀ {κ ℓ η : ℝ} {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g}
        {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
        {k m n₁ : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ}
        (R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η q u G₁ G₂ x k m n₁ δ₁ η₁ σ₀), 0 < ℓ →
        R.toSolvable.HasRoom s →
      -- the weight
      ∀ {x₀ r₁ r₂ : ℝ} {θ θ' : M → ℝ}, N.IsEdgeFunction x₀ r₁ r₂ θ → r₂ ≤ s.right + s.room / 2 →
        (∃ O, IsOpen O ∧ EqOn θ' θ O ∧ closure (Prod.snd '' N.surface q R.curve) ⊆ O) →
        (∀ y, θ' y ≠ 0 → θ y ≠ 0) → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' →
        (∀ y ∈ R.still.carrier ∪ R.tube.image R.radius, θ' y = 0) →
      -- the lines
      ∀ {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
        (Λ : R.toSolvable.LineStart f ε₁ x₁ x₂ z), 4 * Λ.r < R.radius → ∀ ε₂ : ℝ,
        WideCurve.IsLinearClass N.isFrame u (Z.exchange / (8 * Z.r))
          (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (R.field t).field)
          (fun _ => θ') (Λ.IsStart ε₂) := by
  let Q (n : ℕ) (d : ℝ) : Prop := 2 < d ∧ δ n ≤ δ₀ ∧ (∀ x ∈ (F n).page.source,
    x.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).IsProductAt (F n).height (F n).page x) ∧
      Disjoint (A n) ((F n).inner (ε n))
  choose! E μ₀ hμ₀ hE using fun (n : ℕ) (d : ℝ) (H : Handle w d) (h : Q n d) =>
    (F n).exists_isLinearClass H hw h.1 (hA.pos_right n) (K d H.stretch H.radius)
      (fun j z hz => (hA.isCollar j).injective_mfderiv z (hz.trans_le h.2.1))
      (fun j => (hA.isSqueeze j).mono h.2.1) (hA.isClosed n) (hA.pos_left n) h.2.2.1 h.2.2.2 hf
  refine ⟨fun n {d} s => 32 * E n d s.handle, fun _ {_} _ _ => rfl,
    .of_isFlat ⟨0, 3, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd hH _ _ => ?_⟩⟩
  filter_upwards [hA.eventually_le, hA.eventually_isProductAt,
    hA.eventually_disjoint_inner hF hD hshort (hA.eventually_isProductAt.mono fun n h q hq hq2 =>
      (h q hq hq2).1)] with n h1 h2 h3
  rw [← hF.page_eq n, ← hF.height_eq n] at h2
  have hQ : Q n d := ⟨by linarith, h1, fun x hx hx' => (h2 x hx hx').2, h3⟩
  refine .of_forall fun M => .of_forall fun _ H' hr _ => ?_
  filter_upwards [eventually_ge_atTop (b₁ + l), eventually_gt_atTop (H'.radius 0),
    eventually_gt_atTop H'.core] with B hB hB' hB''
  refine .of_forall fun η => ?_
  filter_upwards [Ioc_mem_nhdsGT (hμ₀ n d H hQ)] with μ hμ N _ Z hZ hZE
  rw [hr.stretch_eq, hr.radius_eq]
  intro κ ℓ η C q u G₁ G₂ x k m n₁ δ₁ η₁ σ₀ R hℓ hR x₀ r₁ r₂ θ θ' hθ hr₂ hO hθ0 hθ' hθ1 ε₁ x₁ x₂ z Λ
    hΛ ε₂
  obtain ⟨O, -, hO, hsO⟩ := hO
  refine hE n d H hQ R hR hr hμ.1 hμ.2 hB' hB'' hB hℓ hθ hr₂
    (fun p hp => hO (hsO (subset_closure ⟨p, hp, rfl⟩))) hθ0 hθ' hθ1 Λ hΛ ?_ ε₂
  rw [hZ.r_eq, div_le_div_iff₀ hμ.1 (by linarith [hμ.1])]
  nlinarith [hμ.1]

end SeibergWitten.HeegaardPlug
