/-
Loose webs every edge of which is moved by a diffeomorphism of its own.
-/
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnWeb.LooseWebs

/-!
# Loose webs moved edge by edge

Let every edge of a loose `n`-web be carried along by a diffeomorphism of its own. The result is a
loose `n`-web if the diffeomorphisms fix the ends of the edges with their framings and no two of
the moved edges meet in new points.

## Main result

* `Skein.IsLooseWebParam.tangentMap_edges`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A diffeomorphism carries regular framed curves to regular framed curves. -/
theorem IsFramedCurve.tangentMap_diffeomorph {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} (hF : IsFramedCurve F s) (hs : UniqueMDiffOn 𝓘(ℝ, ℝ) s)
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) :
    IsFramedCurve (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (F t)) s := by
  refine ⟨Φ.contMDiff.comp_contMDiffOn hF.1,
    (Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1, fun t ht => ?_⟩
  rw [curveVelocity_tangentMap (Φ.mdifferentiable (by simp) _)
    ((hF.1 t ht).mdifferentiableWithinAt (by simp)) (hs t ht)]
  refine LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 (hF.2.2 t ht) a b ?_
  refine (Φ.mfderivToContinuousLinearEquiv (by simp) (F t).proj).injective ?_
  rw [map_zero, map_add, map_smul, map_smul]
  exact hab

/-- **Loose webs moved edge by edge.**  If diffeomorphisms, one for every edge of a loose web, fix
the points over the boundary and the ends of the edges with their framings, and if the moved edges
do not meet the circles, and meet each other only where the edges did, then they form a loose web
together with the circles. -/
theorem IsLooseWebParam.tangentMap_edges (h : IsLooseWebParam n c e)
    (Ψ : Fin nE → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ j, ∀ x : S × ℝ, x.1 ∈ I.boundary S → Ψ j x = x)
    (hend : ∀ x, tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ x.1) (endFrame e x) =
      endFrame e x)
    (hcirc : ∀ i j t, ∀ t' ∈ Icc (0 : ℝ) 1, (c i t).proj ≠ Ψ j (e j t').proj)
    (hedge : ∀ j j', j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      Ψ j (e j t).proj = Ψ j' (e j' t').proj → (e j t).proj = (e j' t').proj) :
    IsLooseWebParam n c
      fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ j) (e j t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  have hef : ∀ x, endFrame (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ j)
      (e j t)) x = endFrame e x := hend
  have hefr : ∀ x, endFraming (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ j)
      (e j t)) x = endFraming e x := fun x => by
    unfold endFraming
    rw [hef]
  refine ⟨h1, fun j => ⟨(h2 j).1.tangentMap_diffeomorph hI (Ψ j),
      fun t ht => (fst_mem_interior_of_fix (Ψ j) (hfix j)).2 ((h2 j).2 t ht)⟩, h3, hcirc,
    fun j j' t ht t' ht' heq => ?_, fun x hx => ?_, fun x y hx hy ha hb => ?_, fun x hx => ?_⟩
  · have ha : (e j t).proj = (e j' t').proj := by
      by_cases hj : j = j'
      · subst hj
        exact (Ψ j).injective heq
      · exact hedge j j' hj t ht t' ht' heq
    exact (h5 j j' t ht t' ht' ha).imp_right fun h' =>
      ⟨h'.1, h'.2.1, (fst_mem_interior_of_fix (Ψ j) (hfix j)).2 h'.2.2⟩
  · rw [hef] at hx
    rw [hefr]
    exact h6 x hx
  · rw [hef] at hx ha hb
    rw [hef] at hy ha hb
    exact h7 x y hx hy ha hb
  · simp only [hef] at hx ⊢
    exact h8 x hx

end Skein
