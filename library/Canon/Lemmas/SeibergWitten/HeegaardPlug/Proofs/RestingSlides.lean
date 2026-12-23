/-
The lines of a generator at each place of a slide, for all fine fields.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSurface

/-!
# Slides at rest

A slide moves a line of a generator in a neck. At each place of the slide the lines are a surface
where nothing moves.

## Main result

* `SeibergWitten.HeegaardPlug.exists_restingSurface_slide`
-/

open Filter FloerAnalysis HeegaardFloer Manifold FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The surface of the lines at rest**, at each place `t` of a slide. -/
theorem exists_restingSurface_slide {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (x : E.Generator)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (S : ℝ → Slide) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hη₁ : 0 < η₁) :
    HoldsWithScale F w A P ν ε δ fun {n d _ _ _} s η N =>
      ∀ (G₀ : ExactField (-o)) (Q : DataPath Y) (s₀ : Manifold.VectorFieldClass (𝓡 3) Y),
        G₀.frame = N.frame → IsFieldPath Q G₀ → N.IsFitting Q.direction → Q.direction = m →
        x ∈ E.spinGenerators s₀ → (Q.opposite.datum 0).IsOver o s₀ (.refl (𝓡 3) Y ∞) →
        ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (K : ℝ → ExactField (-o)),
        N.IsSlide j (S d) Θ K → ∀ μ₁, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K t) L μ₁) →
        ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1 x' G s₁ → ∀ k : ℕ, k < T →
        let f (p : ℂ × ℝ) : Y := N.neck j (p.1 + (S d).curve (0, p.2), p.2)
        ∃ (Z : ℝ → Y → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField (-o)), ζ ∈ Ioc 0 (1 / 4) ∧
          MapsTo f (lineBox (S d).first (S d).last ζ) (N.handle j).target ∧
          IsSlidingLine K Θ Z f (S d).first (S d).last ζ ∧
          IsSpeedFamily K Θ Z f (S d).first (S d).last ζ Γ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            ∃ R : N.SolvableSurface (K 0).isFrame (fun y => (K 0).vector (m y) y) (K t) (K t) k k 0
                δ₁ η₁,
              R.IsSliding Γ Θ (fun _ => t) s₁ x.1 x' s.bound ∧ R.HasTimes ∧ R.HasRoom s ∧
              (∃ s₀, (F n).IsLabelSection (K t) m x.1 k s₀ ∧
                R.zeros = {p | (K t).field p.2 = 0 ∨ s₀ p.2 = 0}) ∧
              ∀ t', R.unit t' = R.unit 0 ∧ R.length t' = R.length 0 ∧ R.σ t' = R.σ 0 := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  refine (exists_solvableSurface_slide hD hF hcl hv hwind hA hw ⟨x.2.2, x.2.1⟩ hx' hδ₁ hη₁ j S).mono
    fun {n d H μ B} s η N h G₀ Q s₀ hG₀ hQ hfit hQm hx hs G hG Θ K hK μ₁ hKv s₁ hs₁ hKG k hk => ?_
  have hdir₀ : direction N.isFrame (fun y => G₀.vector (m y) y) = m :=
    ExactField.direction_eq_of_frame_eq _ hG₀ hm1
  have hdir : direction (K 0).isFrame (fun y => (K 0).vector (m y) y) = m :=
    ExactField.direction_eq_of_frame_eq _ rfl hm1
  have hclass (t) (ht : SymmetricProductSpace.mk t = x.1) :
      IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
        (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ t)
          (VectorFieldClass.mk (fun y => G₀.vector (m y) y) (isRelativeVectorField_of_contMDiff
            (G₀.contMDiff_vector_comp hm) (G₀.vector_ne_zero hm1))) := by
    obtain ⟨t₀, hu, h1, h2⟩ := hQ.exists_isGeneratorSpinClass hs hx
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff t₀ t).1 (h1.trans ht.symm)
    simp only [hQm] at h2
    rw [hz]
    exact SpinClass.isGeneratorSpinClass_comp_perm τ h2
  obtain ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, κ, hκ, h⟩ := h _ (G₀.contMDiff_vector_comp hm)
    (G₀.vector_ne_zero hm1) (by rwa [hdir₀, ← hQm]) hclass G hG k hk Θ K hK hKv s₁ hs₁ hKG _
      (hdir.trans hdir₀.symm)
  refine ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, fun t ht => ?_⟩
  obtain ⟨R, hR, hT, hR', hroom⟩ := h (fun _ => t) t t contDiff_const (.of_forall fun _ => rfl)
    (.of_forall fun _ => rfl) fun _ => ⟨ht, by simpa using hκ.le, by simpa using hκ.le⟩
  obtain ⟨hrest, σ, hσ, hz⟩ := hR' t fun _ => rfl
  exact ⟨R, hR, hT fun _ => by simpa using hκ.le, hroom, ⟨σ, hdir ▸ hσ, hz⟩, hrest⟩

end SeibergWitten.HeegaardPlug
