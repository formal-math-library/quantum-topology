/-
Exact solutions near solvable surfaces whose explicit pairs have a given property.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GivenLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStarts

/-!
# Exact solutions near changed pairs

The solutions of the Seiberg-Witten equations along a surface are found near explicit approximate
solutions. These may be given. They may also be changed, for instance to a given pair near the zeros
of the field, as long as the errors stay small.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_lineStart_of_areStarts`: solutions
  near given pairs.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_lineStart_of_changes`: solutions
  near changed pairs.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Exact solutions near given pairs** along a solvable surface. For all large `l`, small `ε'`,
large `S` and small `r` the normal section with its retraction and the pairs may be given. -/
theorem AlignedField.SolvableSurface.exists_lineStart_of_areStarts (hD : IsPlugDiagram a b c T)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) : ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₁' G₂' : ExactField o}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁), δ₁ ≤ 1 → η₁ ≤ η₀ →
      (R.still.surface R.ends R.surface).Nonempty → R.still.surface R.ends R.surface ⊆ R.surface →
      0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = e ∧ G₁'.field = G₁.field → G₂'.frame = e ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction he u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
        ∀ {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
          R.IsSection l ε' S r σ P B d foot R' → ∀ K₀ : ℝ, ∃ K N' : ℝ, 1 ≤ N' ∧ ∀ᶠ τ in 𝓝[>] 0,
            ∀ {ε C : ℝ} {A φ : ℝ → ℝ → M → ℍ[ℝ]}, ε ≤ pairBound M g f →
              R.AreStarts f ε l ε' S r K₀ τ C σ P B A φ →
              ∃ x₁ x₂ z, R.AreLines x y ε₀ x₁ x₂ z ∧ ∃ s : R.LineStart f ε x₁ x₂ z,
                (s.l = l ∧ s.ε' = ε' ∧ s.S = S ∧ s.r = r ∧ s.K = K ∧ s.τ = τ ∧ s.τ' = N' * τ) ∧
                (s.σ = σ ∧ s.P = P ∧ s.B = B ∧ s.d = d ∧ s.foot = foot ∧ s.R = R') ∧
                s.C = C ∧ s.A = A ∧ s.φ = φ := by
  obtain ⟨η₀, -, hη₀, H⟩ :=
    (StillSet.HasSurface.exists_lineStart_of_isSurfaceStart (Y := M) hf).choose_spec
  refine ⟨η₀ / (Nat.card (Fin g ⊕ Fin g) + 1), by positivity, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N e he u G₁ G₂ G₁' G₂' x y k m n δ₁ η₁ ε₀ R hδ₁ hη₁ hne hsub hw
    hμ hB hu0 hu hε₀ hN₁ hN₂ hend
  obtain ⟨ε₃, hε₃, S₀, h1⟩ :=
    R.exists_forall_areLines hD hf hsub hw hμ hB hu0 hu hε₀ hN₁ hN₂ hend
  obtain ⟨hirr, S₃, hS₃⟩ := R.irrational_and_isNonresonant hD.irrational
  obtain ⟨D, hD'⟩ := R.isMovingField.exists_isPerturbation_derivSize_le R.frame_first (N := R.still)
    (v := R.unit) (μ := R.length) (fun t y hy => (R.isFilled t).field_eq y fun h =>
      hy (R.hasSurface.subset_interior h)) fun t y hy => R.field_eq t y (.inr hy)
  filter_upwards [H hu0 hu R.hasSurface hne (R.isSlow.mono hδ₁) (R.areCutoffs.mono hη₁)
    (fun _ _ => hirr) ⟨S₃, fun _ => hS₃⟩ R.isInvertible fun i => ⟨R.contDiff_weight i,
      R.hasCompactSupport_weight i, R.contMDiff_test i,
      disjoint_left.2 fun y hy => (R.notMem_tsupport i y hy).1,
      fun _ s hs => (R.notMem_tsupport i _ hs).2 s rfl, R.clockField_ne_zero i⟩] with l H
  filter_upwards [H, Ioc_mem_nhdsGT hε₃] with ε' H hε'
  filter_upwards [H, eventually_ge_atTop S₀] with S H hS
  filter_upwards [H, Ioc_mem_nhdsGT (half_pos R.radius_pos)] with r H hr
  intro σ P B d foot R' h2 K₀
  obtain ⟨K, N', hN', H⟩ := H h2.1 h2.2 h2.3 h2.4 h2.5 K₀ D
  refine ⟨K, N', hN', ?_⟩
  filter_upwards [H, eventually_mem_nhdsWithin] with τ H hτ
  intro ε C A φ hε h7
  obtain ⟨x₁, x₂, z, s, h8, h9, h10, h11⟩ := H
    (F := fun r => stoppedField R.field G₁ G₂ (Real.log r ^ 2))
    (hε.trans (pairBound_le_lineStart M g hf)) (by
      filter_upwards [hD' τ hτ, h7] with ρ ⟨k1, k2, k3, k4⟩ ⟨k5, k6⟩
      exact ⟨k1, k2, fun s hs => ⟨(k3 s hs).1, fun t ht => ⟨(k3 s hs).2 t ht, k5 s hs t ht⟩⟩, k4,
        k6⟩)
  exact ⟨x₁, x₂, z, h1 s (h8.2.1 ▸ hε'.2) (h8.2.2.1 ▸ hS) (by linarith [hr.2, h8.2.2.2.1]) h11, s,
    h8, h9, h10⟩

/-- **Exact solutions near a solvable surface**, with a normal section that has the property `Q` and
pairs that have the property `W`, if the pairs along the surface can be changed to such pairs. The
sizes of the pairs have the property `p`, if all sizes have it that are large or small enough. -/
theorem AlignedField.SolvableSurface.exists_lineStart_of_changes (hD : IsPlugDiagram a b c T)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) : ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₁' G₂' : ExactField o}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      (R.still.surface R.ends R.surface).Nonempty → R.still.surface R.ends R.surface ⊆ R.surface →
      0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = e ∧ G₁'.field = G₁.field → G₂'.frame = e ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction he u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ {Q : (σ P B : ℝ → M → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × M → ℝ × M) →
        (R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop}, R.still.HasSections R.unit R.length
          (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
          (fun _ => F.short.rotation 0) R.ends (fun _ _ _ => 0) (fun _ => R.sheet) R.σ Q →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∀ {W : (A φ : ℝ → ℝ → M → ℍ[ℝ]) → Prop},
        (∀ {l ε' S r K K' τ C d : ℝ} {σ P B : ℝ → M → ℍ[ℝ]} {foot : ℝ × M → ℝ × M}
          {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {A φ : ℝ → ℝ → M → ℍ[ℝ]}, p l ε' S r K τ → 0 < τ →
          R.IsSection l ε' S r σ P B d foot R' → Q σ P B d foot R' →
          R.AreStarts f (pairBound M g f) l ε' S r K' τ C σ P B A φ →
          ∃ (C' : ℝ) (A' φ' : ℝ → ℝ → M → ℍ[ℝ]), W A' φ' ∧
            R.AreStarts f (pairBound M g f) l ε' S r K' τ C' σ P B A' φ') →
      ∃ x₁ x₂ z, R.AreLines x y ε₀ x₁ x₂ z ∧ ∃ s : R.LineStart f (pairBound M g f) x₁ x₂ z,
        (Q s.σ s.P s.B s.d s.foot s.R ∧ W s.A s.φ) ∧ p s.l s.ε' s.S s.r s.K s.τ ∧
          p s.l s.ε' s.S s.r s.K s.τ' := by
  obtain ⟨η₀, hη₀, H⟩ :=
    AlignedField.SolvableSurface.exists_lineStart_of_areStarts (L := L) (ι := ι) (o := o) hD hf
  obtain ⟨δ₀, hδ₀, Ht⟩ :=
    StillSet.exists_isSurfaceStart_of_hasSections (Y := M) hf (pairBound_pos M g hf)
  refine ⟨min δ₀ 1, by positivity, η₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N e he u G₁ G₂ G₁' G₂' x y k m n δ₁ η₁ ε₀ R hδ₁ hη₁ hne hsub hw
    hμ hB hu0 hu hε₀ hN₁ hN₂ hend Q hQ p hp W hW
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : M) := dotProduct_direction_self he u (hu0 y)
  have h := R.hasSurface
  have hv := h.isSteady_field.toHasBoundedDerivs
  obtain ⟨D, hD'⟩ := R.isMovingField.exists_isPerturbation_derivSize_le R.frame_first (N := R.still)
    (v := R.unit) (μ := R.length) (fun t y hy => (R.isFilled t).field_eq y fun h =>
      hy (R.hasSurface.subset_interior h)) fun t y hy => R.field_eq t y (.inr hy)
  -- the sizes
  obtain ⟨l, H, hp, hl⟩ := ((H R (hδ₁.trans (min_le_right _ _)) hη₁ hne hsub hw hμ hB hu0 hu hε₀ hN₁
    hN₂ hend).and (hp.and (eventually_ge_atTop 0))).exists
  obtain ⟨ε', H, hp, hε'⟩ := (H.and (hp.and eventually_mem_nhdsWithin)).exists
  obtain ⟨S₀, Ht⟩ := Ht hu0 hu h hQ (R.isSlow.mono (hδ₁.trans (min_le_left _ _))) hl hε'
  obtain ⟨S, H, hp, hS⟩ := (H.and (hp.and (eventually_ge_atTop S₀))).exists
  obtain ⟨r₀, hr₀, Ht⟩ := Ht S hS
  obtain ⟨r, H, hp, hr⟩ := (H.and (hp.and (Ioc_mem_nhdsGT hr₀))).exists
  obtain ⟨σ, P', B', d', M', foot, R', hσt, hσ, hs, hret, h0, hj, hQ, Ht⟩ := Ht r hr.1 hr.2
  obtain ⟨d, hdd, hret, hd⟩ := hret.exists_coordinate hn hn1 hv.contMDiff hv.exists_norm_le
    h.dotProduct_self hσt.contMDiff hσt.exists_norm_le hσt.imQ_mul
  replace hQ := hQ d ⟨hret.pos, hdd⟩
  have hσ' : R.IsSection l ε' S r σ P' B' d foot R' := ⟨⟨hu, hu0, hv.contMDiff, h.dotProduct_self,
    hv.exists_norm_le, hσ, hret, hd⟩, hσt, hs, h0, hj⟩
  obtain ⟨K, N', hN', H⟩ := H hσ' M'
  have hN'τ : Tendsto (fun τ => N' * τ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul N').tendsto' 0 0 (mul_zero N')).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) => show 0 < N' * τ by positivity⟩
  obtain ⟨τ, H, hp, hp', hτ⟩ :=
    (H.and ((hp K).and ((hN'τ.eventually (hp K)).and eventually_mem_nhdsWithin))).exists
  replace hτ : 0 < τ := hτ
  -- the pairs
  obtain ⟨C, ρ₁, Ht⟩ := Ht τ 1 hτ
  obtain ⟨ρ₂, hρ₂⟩ := eventually_atTop.1 ((hD' τ hτ).and (eventually_ge_atTop ρ₁))
  have hex (ρ : ℝ) (hρ : ρ₂ ≤ ρ) :=
    Ht ρ (hρ₂ ρ hρ).2 _ (by simpa only [one_div] using (hρ₂ ρ hρ).1.1)
  choose! A φ hA using hex
  obtain ⟨C', A', φ', hW, hA'⟩ := hW (A := A) (φ := φ) (C := C) hp hτ hσ' hQ
    (eventually_atTop.2 ⟨ρ₂, fun ρ hρ => by
      obtain ⟨h8, h9, h10, h11⟩ := hA ρ hρ
      exact ⟨fun s hs t ht => ⟨funext fun y => (h9 s hs t ht y).1,
        funext fun y => (h9 s hs t ht y).2⟩, h8, h10, h11⟩⟩)
  -- the solutions
  obtain ⟨x₁, x₂, z, h3, s, ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, -,
    rfl, rfl⟩ := H le_rfl hA'
  exact ⟨x₁, x₂, z, h3, s, ⟨hQ, hW⟩, hp, h1 ▸ hp'⟩

end SeibergWitten.HeegaardPlug
