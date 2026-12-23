/-
The legs of a vertex, seen from its point.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Columns
import Canon.Lemmas.Skein.Spider.Drawing.Slabs
import Canon.Lemmas.Skein.Spider.Drawing.View

/-!
# The legs of a vertex, seen from its point

Near its point one sees the legs of a vertex as straight segments. A homeomorphism of the plane that
carries the legs of a vertex to those of another carries what one sees near its point.

## Main definitions

* `Skein.WebDrawing.CarriesLegs`: a map carries the legs of a vertex to those of another.
-/

open Set Complex Topology

namespace Skein.WebDrawing

open PlanarWebSignature (legDirection mem_segment_legDirection_iff)

/-- The map `g` carries the legs of a vertex at `p` with `n` legs to those of a vertex at `p'`, as
far as one sees near `p`. The leg number `i + k` becomes the leg number `i`. -/
def CarriesLegs (g : ℂ → ℂ) (n k : ℕ) (p p' : ℂ) : Prop :=
  g p = p' ∧ ∀ i < n, ∀ᶠ w in 𝓝 p, w ∈ segment ℝ p (p + legDirection n ((i + k) % n)) ↔
    g w ∈ segment ℝ p' (p' + legDirection n i)

/-- Near the point of a vertex one sees its legs as straight segments. -/
theorem eventually_mem_graph_iff {f : ℝ → ℝ} {o s v : ℝ} {n i : ℕ} {p : ℂ} (hv : p.im < v)
    (hre : p.re = o + (n - 1) / 2) (him : p.im = s + 1)
    (hf : ∀ y, s + 1 ≤ y → y ≤ s + 2 → f y = o + arm 0 n s i y) :
    ∀ᶠ w in 𝓝 p, w ∈ graph f p.im v ↔ w ∈ segment ℝ p (p + legDirection n i) := by
  filter_upwards [continuous_im.continuousAt.eventually_lt_const hv,
    continuous_im.continuousAt.eventually_lt_const (lt_add_one p.im)] with w h₁ h₂
  have key (h : p.im ≤ w.im) : f w.im = p.re + (w.im - p.im) * (i - (n - 1) / 2) := by
    have h₃ : w.im ≤ s + 2 := by linarith
    rw [him] at h
    rw [hf _ h h₃, arm, gap_of_mem_right h h₃, hre, him]
    push_cast
    ring
  rw [mem_segment_legDirection_iff]
  constructor
  · rintro ⟨⟨h, -⟩, e⟩
    exact ⟨h, h₂.le, e.trans (key h)⟩
  · rintro ⟨h, -, e⟩
    exact ⟨⟨h, h₁.le⟩, e.trans (key h).symm⟩

/-- A homeomorphism that carries the legs of a vertex carries what one sees near its point. -/
theorem carriesLegs_of_image {g : ℂ ≃ₜ ℂ} {n k : ℕ} {p p' : ℂ} {a a' : Fin n → Set ℂ}
    (hp : g p = p')
    (h : ∀ i : Fin n, ∀ᶠ w in 𝓝 p, w ∈ a i ↔ w ∈ segment ℝ p (p + legDirection n ((i + k) % n)))
    (h' : ∀ i : Fin n, ∀ᶠ w in 𝓝 p', w ∈ a' i ↔ w ∈ segment ℝ p' (p' + legDirection n i))
    (hg : ∀ i, g '' a i = a' i) : CarriesLegs g n k p p' := by
  subst hp
  refine ⟨rfl, fun i hi => ?_⟩
  filter_upwards [h ⟨i, hi⟩, g.continuous.continuousAt.eventually (h' ⟨i, hi⟩)] with w h₁ h₂
  rw [← h₁, ← h₂, ← hg, g.injective.mem_set_image]

end Skein.WebDrawing
