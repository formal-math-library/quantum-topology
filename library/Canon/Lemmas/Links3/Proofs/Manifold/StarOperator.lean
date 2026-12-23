import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.Links3.Proofs.Manifold.StarField

/-!
# Star operators on global forms

The proof of the Hodge-Riemann relations works with the global forms of one degree on a compact
complex manifold that is given by charts, and with star operators on them. The global forms are the
smooth forms on the manifold glued from the charts. The Hodge stars of Riemannian metrics are star
operators. The converse is false, as the zero operator is a star operator.

## Main results

* `Published3.Links.GluedAtlas.bijOn_form`: the global forms of one degree.
* `Published3.Links.StarOperator.exists_hodgeStar`: the Hodge stars of metrics are star operators.
* `Published3.Links.StarOperator.exists_ne_hodgeStar`: some star operators are no Hodge stars.
-/

open HodgeRiemann
open scoped Manifold ContDiff

namespace Published3.Links

open CoordinateForms KahlerHodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- **Global forms of one degree.** A global form of degree `k` is the same as a smooth form of
degree `k` on the glued manifold. -/
theorem GluedAtlas.bijOn_form (k : ℕ) :
    Set.BijOn (fun f => GluedAtlas.form (X := X) f k) (X.globalGr k)
      {η | Manifold.IsSmoothForm 𝓘(ℝ, Fin d → ℂ) η} := by
  refine ⟨fun f hf => GluedAtlas.isSmoothForm_form hf.1 k, fun f hf f' hf' h => ?_, fun η hη => ?_⟩
  · exact (GluedAtlas.existsUnique_global (GluedAtlas.isSmoothForm_form hf'.1 k)).unique
      ⟨hf, h⟩ ⟨hf', rfl⟩
  · obtain ⟨f, ⟨hf, h⟩, -⟩ := GluedAtlas.existsUnique_global hη
    exact ⟨f, hf, h⟩

namespace StarOperator

open StarField

/-- **Hodge stars are star operators**: if the transitions are isometries for Riemannian metrics on
the charts, then there is a star operator that is in each degree the official Hodge star of these
metrics, up to the sign of the degree. -/
theorem exists_hodgeStar (X : ChartAtlas ι d) (g : ι → ChartMetric d)
    (hg : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∀ u v : Fin d → ℂ,
      (g τ).inner (X.trans σ τ z) (fderiv ℝ (X.trans σ τ) z u) (fderiv ℝ (X.trans σ τ) z v) =
        (g σ).inner z u v) :
    ∃ S : HodgeStar X, ∀ (σ : ι) {k l : ℕ} (_ : k + l = 2 * d)
      (f : ι → (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (S.star f σ z) = hodgeSign k •
          Manifold.hodgeStar (g σ) (complexOrientation d) l (fun z => alternating k (f σ z)) z := by
  obtain ⟨P, hP⟩ := exists_starField X g hg
  exact ⟨P.toHodgeStar, fun σ _ _ hkl f z => hP σ hkl (f σ) z⟩

/-- **Not every star operator is a Hodge star**: the zero operator is a star operator, but in no
chart it is the Hodge star of a metric. -/
theorem exists_ne_hodgeStar (X : ChartAtlas ι d) :
    ∃ S : HodgeStar X, ∀ σ : ι, ¬ ∃ g : ChartMetric d, ∀ {k l : ℕ} (_ : k + l = 2 * d)
      (f : ι → (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (S.star f σ z) = hodgeSign k •
          Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f σ z)) z := by
  let S : HodgeStar X :=
    { star := 0
      star_mem := fun _ _ _ => zero_mem _
      pairing_comm := fun _ _ _ _ _ => by simp
      pairing_nonneg := fun _ _ _ => by simp [ChartAtlas.integral] }
  refine ⟨S, fun σ => ?_⟩
  rintro ⟨g, h⟩
  obtain ⟨G, hG, -, -⟩ := exists_isFrame g
  have h0 : 0 = frameStar (G 0) := (hG 0).eq_frameStar fun hkl f => h hkl (fun _ => f) 0
  have h1 : (0 : ℝ) = (-1) ^ d := by
    simpa [← h0, alternating_one] using
      congrArg (fun u => alternating 0 u ![]) (frameStar_frameStar (G 0) 1)
  exact pow_ne_zero d (neg_ne_zero.2 one_ne_zero) h1.symm

end StarOperator

end Published3.Links
