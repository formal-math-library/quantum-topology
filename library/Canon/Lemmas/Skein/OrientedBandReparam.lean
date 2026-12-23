/-
Reparametrised and renumbered bands are isotopic as oriented framed links.
-/
import Canon.Lemmas.Skein.BandLengthwise
import Canon.Lemmas.Skein.OrientedBandIsotopy

/-!
# Reparametrised and renumbered bands

* `Skein.OrientedFramedLink.isotopic_comp_lengthwise`: reparametrised bands are isotopic.
* `Skein.OrientedFramedLink.isotopic_reindex`: renumbered bands are isotopic.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.OrientedFramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A change of parameter along the bands is an isotopy. -/
theorem isotopic_comp_lengthwise {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hper : ∀ i x, φ i (x + 1) = φ i x + 1)
    (hder : ∀ i x, 0 < deriv (φ i) x) :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M)
      ⟨n, fun i p => b i (φ i p.1, p.2), hb.comp_lengthwise hφ hper hder⟩ := by
  refine isotopic_of_family hb _
    (F := fun u i (p : ℝ × ℝ) => b i ((1 - u) * p.1 + u * φ i p.1, p.2)) (fun i => ?_)
    (fun u hu => ?_) ?_ ?_
  · exact (hb.1 i).comp ((((contDiff_const.sub contDiff_fst).mul
      (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.mul ((hφ i).comp
        (contDiff_fst.comp contDiff_snd)))).prodMk (contDiff_snd.comp contDiff_snd)).contMDiff
  · refine hb.comp_lengthwise (ρ := fun i x => (1 - u) * x + u * φ i x)
      (fun i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i)))
      (fun i x => by rw [hper i x]; ring) fun i x => ?_
    have h1 : HasDerivAt (fun x => (1 - u) * x + u * φ i x)
        ((1 - u) * 1 + u * deriv (φ i) x) x :=
      ((hasDerivAt_id x).const_mul _).add
        ((((hφ i).differentiable (by simp)) x).hasDerivAt.const_mul u)
    rw [h1.deriv, mul_one]
    rcases hu.2.eq_or_lt with h | h
    · rw [h]
      simpa using hder i x
    · nlinarith [hu.1, hder i x]
  · funext i p
    simp
  · funext i p
    simp

/-- Renumbering the bands is an isotopy. -/
theorem isotopic_reindex {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {m : ℕ}
    (σ : Fin m ≃ Fin n) (hb' : IsBandFamily I fun i => b (σ i)) :
    Isotopic (⟨m, fun i => b (σ i), hb'⟩ : OrientedFramedLink I M) ⟨n, b, hb⟩ :=
  Relation.EqvGen.rel _ _ ⟨fun _ i => b (σ i), σ, fun _ => 1,
    fun i => (hb.1 (σ i)).comp contDiff_snd.contMDiff, fun _ _ => hb', fun _ => abs_one, rfl,
    fun i s t => by simp⟩

end Skein.OrientedFramedLink
