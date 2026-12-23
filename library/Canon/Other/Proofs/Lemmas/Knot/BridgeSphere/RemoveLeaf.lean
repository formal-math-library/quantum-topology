import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Flat
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Outer
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Push

/-!
# Removing a free leaf below

A leaf below without puncture is made outer by fingers, flattened without change of height and
pushed away, all above a given level under its saddle.

## Main statements

* `Canon.BridgeSphere.exists_removeLeaf`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {A B M : Knot} {φ : AmbientIsotopy} {σ m : E} {D : Set E}

/-- A free leaf below can be removed by a change that keeps the places at or below a level `c`
under its saddle and sends nothing above `c` to it or below: two critical points on the sphere
fewer, none new and neither of the leaf, no more maxima, and along the knot the height keeps its
directions. -/
theorem exists_removeLeaf (hM : IsSphereSum A B M) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight true φ) σ m D) (hfree : ∀ t, M.curve t ∉ closure D) {c : ℝ}
    (hc : c < directedHeight true φ σ) :
    ∃ φ₀, IsPosition M φ₀ ∧
      (sphereCritical (radialHeight φ₀)).ncard + 2 ≤ (sphereCritical (radialHeight φ)).ncard ∧
      sphereCritical (radialHeight φ₀) ⊆ sphereCritical (radialHeight φ) \ {σ, m} ∧
      maxima φ₀ M ≤ maxima φ M ∧
      (∀ x, directedHeight true φ x ≤ c → directedHeight true φ₀ x = directedHeight true φ x) ∧
      (∀ x, c < directedHeight true φ x → c < directedHeight true φ₀ x) ∧
      ∀ t, ∃ r > (0 : ℝ), deriv (fun u => radialHeight φ₀ (M.curve u)) t =
        r * deriv (fun u => radialHeight φ (M.curve u)) t := by
  obtain ⟨φ₁, h₁, hcrit₁, hmax₁, hl₁, ho₁, hk₁, hfix₁, hlow₁⟩ := exists_isOuter_down h hl
  have hdir : ∀ (ψ : AmbientIsotopy) x, directedHeight true ψ x = -radialHeight ψ x := fun ψ x => by
    simp [directedHeight, sign]
  have hσ₁ : directedHeight true φ₁ σ = directedHeight true φ σ := by
    simp [hdir, radialHeight, hfix₁ σ le_rfl]
  have hcσ : c < directedHeight true φ₁ σ := hσ₁ ▸ hc
  have hd₁ : DescendsInside true M φ₁ σ D := fun t ht => absurd ht (hfree t)
  have hp₁ : (range M.curve ∩ closure D).Subsingleton := by
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    exact absurd ht (hfree t)
  obtain ⟨φ₂, Ω, C, P, d, lo', lo, hi, ε, he, hflat, hslab, hnok, hsm⟩ :=
    exists_isFlatLeaf h₁ hl₁ ho₁ hd₁ hp₁ (fun t ht => hM.inner_deriv_ne_zero ht) hcσ
  have h₂ := h₁.of_radialHeight_eq he
  have hd : directedHeight true φ₂ = directedHeight true φ₁ := funext fun x => by rw [hdir, hdir, he]
  have hcurve₁ : (fun u => radialHeight φ₁ (M.curve u)) = fun u => radialHeight φ (M.curve u) :=
    funext fun u => by rw [radialHeight, hk₁]; rfl
  obtain ⟨φ₀, -, hcount, hmax, hfix, hup, hder, hposkeep,
      hnew⟩ :=
    hflat.exists_push h₂.toIsPrePosition (h₂.morse.finite_sphereCritical (contDiff_radialHeight φ₂))
  have hlo : c < sign true * exp (2 * sign true * lo') :=
    (hslab lo' ⟨le_rfl, hflat.lt.le⟩).1
  have h₀ : IsPosition M φ₀ := by
    refine hposkeep h₂ (fun x hx z hz => ?_) fun t _ p hp hpΩ hp2 =>
      absurd (show p ∈ placed true φ₂ (range M.curve) from ⟨M.curve t, mem_range_self t, hp⟩)
        (hnok hfree p hpΩ hp2)
    obtain ⟨-, -, hs, hk⟩ := hslab z (Ioo_subset_Icc_self hz)
    rw [he] at hx ⊢
    rcases hx with hx | ⟨⟨t, rfl⟩, ht⟩
    exacts [hs x hx, hk t ht]
  refine ⟨φ₀, h₀, ?_, fun y hy => ⟨?_, fun hyl => ?_⟩, ?_, fun x hx => ?_, fun x hx => ?_,
    fun t => ?_⟩
  · rw [he, hcrit₁] at hcount
    exact hcount
  · rw [← hcrit₁, ← he]
    exact (hnew y hy).1
  · obtain ⟨x, hx, hxy⟩ := hsm y hyl
    exact (hnew y hy).2 _ hxy (by simpa using hx) (by simp)
  · rw [← hmax₁, show maxima φ₁ M = maxima φ₂ M by rw [maxima, maxima, he]]
    exact hmax
  · have hσx : radialHeight φ σ ≤ radialHeight φ x := by
      rw [hdir] at hx hc
      linarith
    have h1 : directedHeight true φ₁ x = directedHeight true φ x := by
      rw [hdir, hdir, radialHeight, hfix₁ x hσx]; rfl
    have h2 : directedHeight true φ₂ x = directedHeight true φ x := by rw [hd, h1]
    rw [← h2, directedHeight, radialHeight, hfix x (by rw [h2]; linarith)]
    rfl
  · have h1 : c < directedHeight true φ₂ x := by
      rw [hd]
      rcases le_or_gt (radialHeight φ σ) (radialHeight φ x) with hle | hlt
      · rwa [hdir, radialHeight, hfix₁ x hle, ← radialHeight, ← hdir]
      · have := (hlow₁ x).2 hlt
        rw [hdir] at hc ⊢
        linarith
    rcases le_or_gt (directedHeight true φ₂ x) (sign true * exp (2 * sign true * lo')) with hle | hlt
    · rwa [directedHeight, radialHeight, hfix x hle, ← radialHeight, ← directedHeight]
    · exact hlo.trans (hup x hlt)
  · obtain ⟨r, hr, hrt⟩ := hder t
    refine ⟨r, hr, ?_⟩
    rwa [he, hcurve₁] at hrt

end Canon.BridgeSphere
