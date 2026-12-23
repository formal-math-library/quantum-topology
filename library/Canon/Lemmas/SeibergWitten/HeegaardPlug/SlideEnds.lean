/-
The ends of the surfaces of lines that slide have the zeros of generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticEnd
import Canon.Lemmas.SeibergWitten.VortexEnd.EndSection

/-!
# The ends of the surfaces of lines that slide

A line of a generator slides and comes to rest. The limits of the section of its surface, continued
by the vacuum near the zeros of the field, have the zeros of the generator.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_isEndSection`
-/

open Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- **The ends of a surface of lines that slide**: at the place `s₀` where the lines come to rest,
the limit of the section, continued by the vacuum, has the zeros of the generator. -/
theorem AlignedField.IsSlide.exists_isEndSection (hK : N.IsSlide j E Θ K)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} {K₁ κ ℓ η : ℝ} (hℓ : 0 < ℓ) {G : ExactField o}
    {X₁ : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K₁ κ ℓ η (fun _ => x) (fun _ => G)
      (fun j => (N.guide j fun _ => x' j).curve) X₁) {s₁ : ℝ} (hKG : N.IsStillAt j E K x x' G s₁)
    {u : (y : M) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (K 0).isFrame u))
    (hn1 : ∀ y, direction (K 0).isFrame u y ⬝ᵥ direction (K 0).isFrame u y = 1)
    (hFK : ∀ y ∈ F.short.image F.short.radius, ∀ k, (K 0).frame k y = F.frame k y) {s₀ E₀ μ₀ : ℝ}
    (hKv : F.IsVariant A (K s₀) E₀ μ₀) {ρ : ℝ} {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius}
    {St : StillSet (K 0).isFrame u (Fin g ⊕ Fin g)} {V : Set M} {k : ℕ} {v : ℝ → M → Fin 3 → ℝ}
    {l : ℝ → M → ℝ} {X : Set (ℝ × M)} {σ : ℝ → M → ℍ[ℝ]}
    (h : St.HasSurface v l (fun _ : Unit => (F.short.congr hFK).shrink hρ hρF) (fun _ => k)
      (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) V X (fun _ _ _ => 0)
      (fun _ _ _ => 0) σ)
    (hStK : ∀ y ∈ St.domain, St.field y = (K s₀).field y)
    (hStA : ∀ j, (St.chart j).toFun '' closure (St.chart j).region ⊆ (N.handle j).target)
    (hStF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ St.carrier)
    {Γ : ℝ → ExactField o} (hfill : ∀ t, (Γ t).IsFilled V (v t) (l t)) {ς : ℤˣ}
    (hΓ : ∀ᶠ t : ℝ in atTop, Γ ((ς : ℤ) * t) = K s₀)
    (hX : ∀ᶠ t : ℝ in atTop, ∀ y, ((ς : ℤ) * t, y) ∈ X ↔
      y ∈ (fun y => Θ s₀ ((Θ s₁).symm y)) '' N.stillLines x x') :
    ∃ s', F.IsLabelSection (K s₀) (direction (K 0).isFrame u) x k s' ∧
      St.IsEndSection v l σ ((ς : ℤ) : ℝ) (K s₀).field s' := by
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius (by linarith : 0 < d + 1)]
  have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (lt_add_one d)]
  have hx0 {p : S} (hp : p ∈ points x) : p ≠ c.symm 0 := hD.ne_basepoint hx.1 hp
  have hps {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) :
      (p, t) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo (hx0 hp)
    ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩
  -- nothing moves off the handles
  have hQA : N.handle j '' E.part H ⊆ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      hK.isFlat.part_subset hBd hp))
  have hL : IsClosed ((fun y => Θ s₀ ((Θ s₁).symm y)) '' N.stillLines x x') :=
    ((Θ s₁).symm.toHomeomorph.trans (Θ s₀).toHomeomorph).isClosedMap _
      (hG.isClosed_slice hD hF hμ hε hd hB hx hℓ)
  have hLA {y : M} (hy : y ∈ (fun y => Θ s₀ ((Θ s₁).symm y)) '' N.stillLines x x') (hyA : y ∉ A) :
      ∃ p ∈ points x, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = y := by
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨-, h1⟩ | ⟨-, h1⟩ := hK.apply_eq_or s₀ s₁ z
    · simp only [h1] at hyA ⊢
      exact hG.exists_page_eq hμ hε hd hB0 hℓ hz hyA
    · exact (hyA (hQA h1)).elim
  have hpage {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) :
      F.page (p, t) ∈ (fun y => Θ s₀ ((Θ s₁).symm y)) '' N.stillLines x x' := by
    refine ⟨F.page (p, t), .inl (.inl ⟨⟨2 - t, F.height p⟩, ⟨by linarith [ht.2],
      by linarith [ht.1]⟩, p, hp, hx0 hp, Prod.ext (sub_self _) (by simp [discMap])⟩), ?_⟩
    have h1 : ContinuousOn (fun t : ℝ => F.page (p, t)) (Icc (1 + ε) (2 - ε)) := fun t ht =>
      (ContinuousAt.comp (g := F.page) (f := fun t : ℝ => (p, t)) (F.page.continuousAt (hps hp ht))
        (by fun_prop)).continuousWithinAt
    have h2 : EqOn (fun t => Θ s₀ ((Θ s₁).symm (F.page (p, t)))) (fun t => F.page (p, t))
        (Ioo (1 + ε) (2 - ε)) := fun t ht => (hK.apply_eq_or s₀ s₁ _).elim And.right fun h =>
      ((hF _ (hps hp (Ioo_subset_Icc_self ht)) ht).1 (hQA h.1)).elim
    exact h2.of_subset_closure
      (((Θ s₀).continuous.comp (Θ s₁).symm.continuous).comp_continuousOn h1) h1 Ioo_subset_Icc_self
      (closure_Ioo (by linarith [hε.2] : 1 + ε ≠ 2 - ε)).ge ht
  -- the limits
  have hς : ((ς : ℤ) : ℝ) = 1 ∨ ((ς : ℤ) : ℝ) = -1 := by
    obtain rfl | rfl := Int.units_eq_one_or ς <;> simp
  obtain ⟨v', -, hv⟩ := h.isSteady_field.exists_tendsto (he := (K 0).isFrame) ς
  obtain ⟨σ', -, hσ⟩ := h.isSteady.exists_hasEnd_mul (he := (K 0).isFrame) hς
  obtain ⟨l', hl, h'⟩ := h.exists_isFilled_limit hX hσ.tendsto hn hn1 hL hΓ hfill hv
  obtain ⟨s, hs, h1, h2⟩ := SeibergWitten.HeegaardPlug.exists_isLabelSection hD.lt hKv
    (hK.frame_eq s₀) hn hn1 hε (fun p hp => hx0 hp) hFK hρ hρF h' hl.field_eq hStK
    (fun j => (hStA j).trans (N.handle_subset j)) (fun p hp t ht => hpage hp ht)
    (fun y hy => hLA hy.1 hy.2) (fun p hp t ht => hStF _ (hps hp (Ioo_subset_Icc_self ht)) ht)
    fun γ hγ ⟨p, hp, t, ht⟩ h0 => hLA (hK.mem_of_isTrajectory hD hA hF hμ hε hd hB hx hℓ hG hKG hγ
      (t := t) (ht ▸ hpage hp ⟨by linarith [hε.2], by linarith [hε.2]⟩) 0) h0
  refine ⟨s, hs, hStK, fun y hy => tendsto_const_nhds.congr' ?_,
    ⟨σ', hσ.tendstoUniformly, h1⟩, h2⟩
  filter_upwards [hΓ] with t ht
  rw [← (hfill _).field_eq y fun h3 => hy (h.subset_interior h3), ht]

end SeibergWitten.HeegaardPlug
