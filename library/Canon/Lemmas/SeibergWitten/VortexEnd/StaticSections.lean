/-
Normal sections with a given property, for surfaces that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticStart
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowTubes

/-!
# Normal sections at rest with a given property

A surface that does not move has normal sections that do not move either, with retractions to their
zeros. The approximate solutions along the surface depend on this choice. We say what a choice with
a property `Q` has to be for them.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.HasStaticSections`: there are normal sections at rest with the
  property `Q`.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.hasStaticSections`: normal sections at rest exist.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.hasStaticSections_and`: the tube about the surface
  may be narrow.
* `SeibergWitten.VortexEnd.StillSet.exists_isSurfaceStart_of_hasStaticSections`: approximate
  solutions at rest with these sections.
-/

open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*}

/-- **There are normal sections at rest with the property `Q`**, for all small `r` and `ε`. They are
positive multiples of `s`, and near the lines of zeros they are explicit. With a section `σ`, its
one-form and its spinor `Q` speaks of a retraction to the zeros of `σ` and of its differential, on
the part where `σ` is smaller than `d`. -/
def StillSet.HasStaticSections (N : StillSet he u J) (v : Y → Fin 3 → ℝ) (μ : Y → ℝ)
    (T : ι → LinearTube e) (k : ι → ℕ) (V : Set Y) (s : Y → ℍ[ℝ])
    (Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
      (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop) : Prop :=
  ∀ r > 0, ∀ ε > 0, ∃ V' : Set Y, V ⊆ V' ∧ closure V' ⊆ interior N.carrier ∧
    let Ω : Set (ℝ × Y) := univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r}
    ∃ (σ P B : Y → ℍ[ℝ]) (d : ℝ) (foot : Y → Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsTransverseSection he u (fun _ => v) (fun _ => σ) ∧
      IsNormalSection he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) (fun _ => B) ∧
      IsPositiveMultiple Ω ε (fun _ => s) (fun _ => σ) ∧
      N.IsJoined (interior N.carrier) (fun _ => v) (fun _ => μ) (fun _ => σ) (fun _ => P)
        (fun _ => B) ∧ IsRetraction e (fun _ => σ) d (fun p => (p.1, foot p.2)) R ∧
      ∀ d' ∈ Ioc 0 d, Q (fun _ => σ) (fun _ => P) (fun _ => B) d' (fun p => (p.1, foot p.2)) R

variable {N : StillSet he u J} {v : Y → Fin 3 → ℝ} {μ : Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ}
  {V : Set Y} {s : Y → ℍ[ℝ]} {Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
    (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop}

/-- Normal sections at rest with a weaker property. -/
theorem StillSet.HasStaticSections.mono (h : N.HasStaticSections v μ T k V s Q)
    {Q' : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
      (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop}
    (hQ : ∀ σ P B d foot R, Q σ P B d foot R → Q' σ P B d foot R) :
    N.HasStaticSections v μ T k V s Q' := by
  intro r hr ε hε
  obtain ⟨V', hVV', hV', σ, P, B, d, foot, R, h1, h2, h3, h4, h5, h6⟩ := h r hr ε hε
  exact ⟨V', hVV', hV', σ, P, B, d, foot, R, h1, h2, h3, h4, h5,
    fun d' hd' => hQ _ _ _ _ _ _ (h6 d' hd')⟩

variable [T2Space Y] [CompactSpace Y] {ν : ι → ℝ} {Z : Set (ℝ × Y)}
  {a a' : (i : ι) → Fin (k i) → ℂ → ℂ}

/-- **Normal sections at rest** exist along a surface that does not move. -/
theorem StillSet.HasSurface.hasStaticSections [Finite J] [Finite ι]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s) (hN : N.IsSlow 1) :
    N.HasStaticSections v μ T k V s fun _ _ _ _ _ _ => True := by
  intro r hr ε hε
  obtain ⟨V', hVV', hV', σ, P, B, d, foot, R, h1, h2, h3, h4⟩ :=
    h.exists_isJoined_const hu hu0 hN hr hε
  exact ⟨V', hVV', hV', σ, P, B, d, foot, R, h1, h2.isNormalSection, h3, h4, h2.isRetraction,
    fun _ _ => trivial⟩

/-- **The tube about a surface at rest may be narrow**: over a closed set `S` it is near `S`. -/
theorem StillSet.HasSurface.hasStaticSections_and
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s)
    (hQ : N.HasStaticSections v μ T k V s Q) {S O : Set Y} (hS : IsClosed S) (hO : IsOpen O)
    (hSO : S ⊆ O) :
    N.HasStaticSections v μ T k V s fun σ P B d foot R =>
      Q σ P B d foot R ∧ ∀ t y, ‖σ t y‖ < d → (foot (t, y)).2 ∈ S → y ∈ O := by
  have hv := h.isSteady_field
  intro r hr ε hε
  obtain ⟨V', hVV', hV', σ, P, B, d, foot, R, h2, h3, h4, h5, h6, h7⟩ := hQ r hr ε hε
  obtain ⟨d₁, hd₁, h8, h9⟩ := h6.exists_coordinate (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hv.contMDiff hv.exists_norm_le
    h.dotProduct_self h2.contMDiff h2.exists_norm_le h2.imQ_mul
  obtain ⟨d₂, hd₂, h10⟩ := IsCurveSetting.exists_forall_mem ⟨hu, hu0, hv.contMDiff,
    h.dotProduct_self, hv.exists_norm_le, h3, h8, h9⟩ h2 hS hO hSO
  exact ⟨V', hVV', hV', σ, P, B, d₂, foot, R, h2, h3, h4, h5, h8.mono hd₂.1 hd₂.2, fun d' hd' =>
    ⟨h7 d' ⟨hd'.1, hd'.2.trans (hd₂.2.trans hd₁)⟩, fun t y hy => h10 t y (hy.trans_le hd'.2)⟩⟩

/-- **Approximate solutions at rest** along a surface that does not move, with a normal section that
has the property `Q`. -/
theorem StillSet.exists_isSurfaceStart_of_hasStaticSections [MeasurableSpace Y] [BorelSpace Y]
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {v : Y → Fin 3 → ℝ} {μ : Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ}
      {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {s : Y → ℍ[ℝ]}
      {Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
        (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop},
      N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' (fun _ => s) →
      N.HasStaticSections v μ T k V s Q → N.IsSlow δ → ∃ S₀ : ℝ, ∀ {r c ε' : ℝ}, 0 < ε' → 0 < r →
      (∀ i, r ≤ (T i).radius / 3) → 0 < c →
      let Ω : Set (ℝ × Y) := univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r}
      ∃ (σ P B : Y → ℍ[ℝ]) (d K : ℝ) (foot : Y → Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsTransverseSection he u (fun _ => v) (fun _ => σ) ∧
        IsCurveSetting he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) (fun _ => B) d
          (fun p => (p.1, foot p.2)) R ∧ IsPositiveMultiple Ω c (fun _ => s) (fun _ => σ) ∧
        N.IsJoined (interior N.carrier) (fun _ => v) (fun _ => μ) (fun _ => σ) (fun _ => P)
          (fun _ => B) ∧ Q (fun _ => σ) (fun _ => P) (fun _ => B) d (fun p => (p.1, foot p.2)) R ∧
        ∀ C : ℝ, ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ w : Y → Fin 3 → ℝ,
          N.IsPerturbation (fun _ => v) (fun _ => μ) (1 / 2) ρ (C / ρ) 0 (fun _ => w) →
            ∃ A φ : Y → ℍ[ℝ], (∀ S l, S₀ ≤ S → IsSurfaceStart N (fun _ => v) (fun _ => μ) T k k k
                ν (1 / 2) ρ S l r (C' / ρ) ε ε' K f (fun _ => σ) (fun _ => P) (fun _ => B) a a'
                  (fun _ => A) fun _ => φ) ∧
              let E := pathError he u (fun _ => w) (fun _ => A) fun _ => φ
              (∀ y, ‖A y‖ ≤ C' * ρ ∧ ‖φ y‖ ≤ C' * ρ ∧ ‖E 0 y‖ ≤ C') ∧
                windowMean e E 0 ≤ C' / ρ := by
  obtain ⟨δ, hδ, H⟩ := StillSet.exists_isSurfaceStart_const_of_isJoined (Y := Y) hf hε
  refine ⟨δ, hδ, fun {e he u} hu0 hu {J ι} _ _ {N v μ T k ν V Z a a' s Q} h hQ hN => ?_⟩
  obtain ⟨S₀, H⟩ := H hu0 hu h hN
  refine ⟨S₀, fun {r c ε'} hε' hr hrT hc => ?_⟩
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s := h.isSteady.contMDiff.comp
    (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨c₁, hc₁, hsc⟩ := h.exists_le_norm_const hs (r := r / 4) (by positivity)
  obtain ⟨V', hVV', hV', σ, P, B, d₀, foot, R, h1, h2, h3, h4, h5, hQ⟩ :=
    hQ (r / 4) (by positivity) (min c c₁) (by positivity)
  obtain ⟨d, hd, h6, h7⟩ := h5.exists_coordinate (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) h.isSteady_field.contMDiff
    h.isSteady_field.toHasBoundedDerivs.exists_norm_le
    h.dotProduct_self h1.contMDiff h1.exists_norm_le h1.imQ_mul
  obtain ⟨K, hK⟩ := H hε' hr hrT hVV' hV' h1 h2 h6 h3
    (fun i p hp hp' => (min_le_right _ _).trans (hsc i p hp hp')) h4
  have hΩ : univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r} ⊆
      (univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image (r / 4)} : Set (ℝ × Y)) :=
    prod_mono_right fun y hy => ⟨fun h => hy.1 (hV' (subset_closure h)), fun i hi h =>
      hy.2 i hi ((T i).image_subset (by linarith) h)⟩
  exact ⟨σ, P, B, d, K, foot, R, h1, ⟨hu, hu0, h.isSteady_field.contMDiff, h.dotProduct_self,
    h.isSteady_field.toHasBoundedDerivs.exists_norm_le, h2.mono hΩ, h6, h7⟩,
    h3.mono hΩ (min_le_left _ _) fun _ _ => rfl, h4, hQ d ⟨h6.pos, hd⟩, hK⟩

end SeibergWitten.VortexEnd
