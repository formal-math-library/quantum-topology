/-
The relative intersection number of surfaces with braid ends.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Pushed
import Canon.Lemmas.RefinedNotions.BraidIntersection.Basic

/-!
# Relative intersection numbers and linking numbers

The relative intersection number of two surfaces whose ends are disjoint braids is the number of
their common points less the linking number of the ends.

## Main results

* `RefinedNotions.HasTotalLinking.exists_eq_sub`: for any common points.
* `RefinedNotions.HasTotalLinking.hasRelativeIntersection_iff`: for transverse common points.
-/

open Complex EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- The strands of two closed braids in the direction of the coordinate of a half-plane.  At a
negative end it is opposite to the direction of the orbit. -/
theorem HasLinkingNumber.hasWinding {h h' : ℂ → ℂ} {a b : ℕ} {σ : ℤˣ} {x : ℝ} {l : ℤ}
    (hp : Function.Periodic h (a * I)) (hp' : Function.Periodic h' (b * I))
    (hl : HasLinkingNumber (fun θ => h (x + (σ : ℤ) * θ * I)) (fun θ => h' (x + (σ : ℤ) * θ * I))
      a b l) : Ends.HasWinding (fun τ : ℝ => ∏ q : Fin a × Fin b,
        strandDifference h h' 0 (q.1, q.2) (x + τ * I)) 1 (σ * l) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [Units.val_one, one_mul]
    simpa [HasLinkingNumber, strandDifference, add_mul, add_assoc] using hl
  · obtain ⟨h0, φ, hφ, h1, h2⟩ := hl
    beta_reduce at h0 h1
    -- the strands in the opposite order
    have hrev (τ : ℝ) : ∏ q : Fin a × Fin b, strandDifference h h' 0 (q.1, q.2) (x + τ * I) =
        ∏ k : Fin a × Fin b, (h (x + ((-1 : ℤˣ) : ℤ) * ((1 - τ + (k.1 : ℕ) : ℝ) : ℂ) * I) -
          h' (x + ((-1 : ℤˣ) : ℤ) * ((1 - τ + (k.2 : ℕ) : ℝ) : ℂ) * I)) := by
      have h3 {c : ℕ} {f : ℂ → ℂ} (hf : Function.Periodic f (c * I)) (k : Fin c) :
          f (x + ((-1 : ℤˣ) : ℤ) * ((1 - τ + (k : ℕ) : ℝ) : ℂ) * I) =
            f (x + τ * I + (Fin.rev k : ℕ) * I) := by
        rw [← hf]
        congr 1
        rw [Fin.val_rev, Nat.cast_sub k.2]
        push_cast
        ring
      refine ((Fin.revPerm.prodCongr Fin.revPerm).prod_comp _).symm.trans ?_
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [h3 hp, h3 hp', strandDifference, add_zero]
      rfl
    refine ⟨fun τ => (hrev τ).trans_ne (h0 (1 - τ)), fun τ => φ (1 - τ), by fun_prop, fun τ => ?_,
      ?_⟩
    · beta_reduce
      rw [hrev]
      exact h1 (1 - τ)
    · simp only [sub_self, sub_zero]
      push_cast
      linarith

variable [CompactSpace M] [T2Space M]

/-- Surfaces whose ends are disjoint braids have compactly many common points.  Their relative
intersection number is the number of intersections, less the linking number of the ends. -/
theorem HasTotalLinking.exists_eq_sub (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l q : ℤ}
    (hl : HasTotalLinking α ψ u v l) (hq : HasRelativeIntersection α ψ u v q) :
    IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2} ∧
      ∃ n, HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map v.map n ∧ q = n - l := by
  obtain ⟨hu1, hu2, hu3, hus, hue⟩ := hq.1
  obtain ⟨hv1, hv2, hv3, hvs, hve⟩ := hq.2.1
  choose! σ C a hue using hue
  choose! σ' C' b hve using hve
  obtain ⟨k, hk, rfl⟩ := hl
  obtain ⟨hc, n, hn, rfl⟩ := hq.exists_eq_add hα he (fun p hp => (hue p hp).1)
    (fun p hp => (hve p hp).1) (k := fun p p' => -k p p') fun p hp p' hp' => by
      obtain ⟨h1, h2⟩ := hk p hp p' hp' _ _ _ _ _ _ (hue p hp).1 (hve p' hp').1
      refine ⟨fun h => ?_, fun h => by rw [h2 h, neg_zero]⟩
      obtain ⟨γ, T, Ψ, x₀, R, R', g, g', -, hΨ, hG, hG', hW⟩ := h1 h
      refine hG.hasEndNumber hα ⟨hΨ.isOrbitTube, hΨ.isReebOrbit, hΨ.exists_smul⟩ hG' ?_
      filter_upwards [hW] with x hx
      have h3 := hx.hasWinding hG.periodic hG'.periodic
      rwa [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul] at h3
  exact ⟨hc, n, hn, by simp only [Finset.sum_neg_distrib, sub_eq_add_neg]⟩

/-- **The relative intersection number** of two surfaces with transverse common points whose ends
are disjoint braids: the number of the common points, with signs, less the linking number of the
ends. -/
theorem HasTotalLinking.hasRelativeIntersection_iff (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) {l : ℤ}
    (hl : HasTotalLinking α ψ u v l) {S : Finset (u.Domain × v.Domain)}
    (hS : (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2})
    (hS0 : ∀ r ∈ S, intersectionSign α u.map v.map r.1 r.2 ≠ 0) {q : ℤ} :
    HasRelativeIntersection α ψ u v q ↔
      q = ∑ r ∈ S, intersectionSign α u.map v.map r.1 r.2 - l := by
  suffices h : ∀ {q}, HasRelativeIntersection α ψ u v q →
      q = ∑ r ∈ S, intersectionSign α u.map v.map r.1 r.2 - l by
    refine ⟨h, ?_⟩
    rintro rfl
    obtain ⟨q, hq⟩ := exists_hasRelativeIntersection hα he hψ hu hv
    exact h hq ▸ hq
  intro q hq
  obtain ⟨hc, n, hn, rfl⟩ := hl.exists_eq_sub hα he hq
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := hu
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := hv
  have hΩ := u.isOpen_interior.prod v.isOpen_interior
  have hcont : ContinuousOn (fun r : u.Domain × v.Domain => (u.map r.1, v.map r.2))
      (u.interior ×ˢ v.interior) :=
    (hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have h1 := hasIntersectionNumber_of_transverse (α := α) hΩ hcont hc (fun r hr _ => ⟨by
    filter_upwards [u.isOpen_interior.mem_nhds hr.1] with z hz using
      hus.contMDiffAt (u.isOpen_interior.mem_nhds hz), by
    filter_upwards [v.isOpen_interior.mem_nhds hr.2] with z hz using
      hvs.contMDiffAt (v.isOpen_interior.mem_nhds hz)⟩)
    fun r hr h => hS0 r (Finset.mem_coe.1 (hS ▸ ⟨hr, h⟩))
  have h2 : intersectionCount α u.map v.map (u.interior ×ˢ v.interior) =
      ∑ r ∈ S, intersectionSign α u.map v.map r.1 r.2 := by
    rw [← finsum_mem_coe_finset, hS]
    rfl
  rw [hn.unique hα he hΩ hcont h1, h2]

end RefinedNotions
