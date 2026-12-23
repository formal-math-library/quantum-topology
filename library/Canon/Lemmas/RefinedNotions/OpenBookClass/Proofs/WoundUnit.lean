/-
The one arrow of the wound family after the last turn.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundHandle
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundStepped

/-!
# The arrow after the last turn

Between the two generators of the wound family over the least generator of the cores there is a
lens, with multiplicity zero after the last turn of the returning longitude.  In a handle triple all
discs with this multiplicity have its domain.  So if the lens has one disc, the arrow from the first
generator to the last one is a unit.

## Main results

* `RefinedNotions.IsTurnFamily.degree_of_lens`: the degrees of the two generators.
* `RefinedNotions.IsTurnFamily.eq_of_lens`: the domains.
* `RefinedNotions.IsTurnFamily.isUnit_weightCount`: the arrow.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.OpenBook
open FloerAnalysis.DiscLevels (weightCount Counted)

noncomputable section

namespace RefinedNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {X : Type*} {π : X → Gen F.lower (F.wound (bumpShift n))}
  {σ : X → Fin d → Circle} {k : X → ℕ} {b : X → Bool} {deg : X → ℤ} {s : ℤ}
  (hn : 3 ≤ n) (hX : IsTurnFamily π σ k b) (hdeg : IsStepDegree π b s deg) {p q : X}
  (hp : k p = 0 ∧ b p = false) (hq : k q = 0 ∧ b q = true)
include hn hX hdeg hp hq

/-- A disc between the two generators with multiplicity zero after the last turn. -/
theorem IsTurnFamily.exists_step_of_zero {φ : Cls F.lower (F.wound (bumpShift n)) (π p) (π q)}
    {g : S → ℤ} (hμ : IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ 1)
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ g)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), 0 ≤ g p)
    (h0 : g (F.bumpPoint n 0) = 0) :
    ∃ N : ℤ, g (F.bumpPoint n (n - 2)) - g (F.bumpPoint n (n - 1)) = N - 1 ∧
      g (F.bumpPoint n 1) = 1 - N ∧ deg p - deg q = (s + 2) * N - 1 := by
  obtain ⟨N, h1, -, -, h2⟩ := exists_step hn (hX.isCrossingTuple p) (hX.isCrossingTuple q)
    (hX.lt p) (hX.lt q) (isEdgeDomain_of_isDomain (hX.apply_eq p) (hX.apply_eq q) hg hpos)
  obtain ⟨-, -, h3⟩ := h2 h0 hp.1
  obtain ⟨h3, -⟩ := h3 hp.2 hq.2
  refine ⟨N, by rw [h1, hp.2, hq.2]; simp, h3, ?_⟩
  rw [hdeg p q φ 1 g N hμ hg h1, h3]
  ring

variable {φ₀ : Cls F.lower (F.wound (bumpShift n)) (π p) (π q)} {ℓ : S → ℤ}
  (hμ₀ : IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ₀ 1)
  (hℓ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ₀ ℓ)
  (hℓpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), 0 ≤ ℓ p)
  (hℓ₀ : ℓ (F.bumpPoint n 0) = 0) (hℓ₁ : ℓ (F.bumpPoint n 1) = 1)
include hμ₀ hℓ hℓpos hℓ₀ hℓ₁

/-- **The degrees of the two generators.** -/
theorem IsTurnFamily.degree_of_lens : deg q = deg p + 1 := by
  obtain ⟨N, -, h1, h2⟩ := hX.exists_step_of_zero hn hdeg hp hq hμ₀ hℓ hℓpos hℓ₀
  obtain rfl : N = 0 := by omega
  omega

/-- **The discs between the two generators** with multiplicity zero after the last turn have the
domain of the lens. -/
theorem IsTurnFamily.eq_of_lens (hs : 0 ≤ s)
    (h : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ)
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.wound (bumpShift n))) {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0)
    {φ : Cls F.lower (F.wound (bumpShift n)) (π p) (π q)} {g : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ 1)
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ g)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), 0 ≤ g p)
    (h0 : g (F.bumpPoint n 0) = 0) {x : S}
    (hx : x ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) : g x = ℓ x := by
  obtain ⟨N, h1, h2, h3⟩ := hX.exists_step_of_zero hn hdeg hp hq hμ hg hpos h0
  obtain ⟨N', h4, h5, h6⟩ := hX.exists_step_of_zero hn hdeg hp hq hμ₀ hℓ hℓpos hℓ₀
  obtain rfl : N' = 0 := by omega
  obtain rfl : N = 0 := by
    have h7 : (s + 2) * N = 0 := by linarith
    exact (mul_eq_zero.1 h7).resolve_left (by omega)
  obtain ⟨ε, hε⟩ := F.exists_isGap
  have hbes := areBeside_bumpPoint hε (n := n) (m := n - 2) (by omega)
  have hoff := wound_returnHeight_add_notMem hε (n := n) (m := n - 2 + 1) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hbes hoff
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hR := IsDomain.isPeriodicDomain_sub F.isCurveFamily_lower.isClosed_range hw.isClosed_range
    hℓ hg (B := {F.bumpPoint n 1}) fun p hp => by
      rw [mem_singleton_iff.1 hp, h2, h5]
  obtain ⟨E, -, hE⟩ := h.exists_generator hP hne
  -- neither domain jumps across the longitude there more than the other
  have hjump : ∀ {φ : Cls F.lower (F.wound (bumpShift n)) (π p) (π q)} {f : S → ℤ},
      IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ f →
        f (F.bumpPoint n (n - 2)) - f (F.bumpPoint n (n - 1)) = 0 - 1 →
          HasJump f (F.wound (bumpShift n) F.μ) (returnHeight n ((n - 1 : ℕ) + ε)) (-1) :=
    fun hf hf1 => by
      obtain ⟨-, -, u, u', -, -, -, -, -, hj⟩ := exists_boundary_jumps F.isCurveFamily_lower hw hf
      have hj := hj F.μ (returnHeight n ((n - 1 : ℕ) + ε)) fun j hj =>
        hoff (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
      rwa [← (hbes.mono fun y hy h => h (Or.inl hy)).2.2 _ (fun y hy z hz =>
        hf.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range hw.isClosed_range
          hy hz) _ hj, hf1] at hj
  have := hE _ hR _ 0 (fun h => hoff (Or.inl h)) ((hjump hg h1).sub (hjump hℓ h4)) x hx
  rwa [zero_mul, Pi.sub_apply, sub_eq_zero] at this

/-- **The arrow from the first generator to the last one** is a unit, if the lens has one disc. -/
theorem IsTurnFamily.isUnit_weightCount (hs : 0 ≤ s)
    (h : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ)
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.wound (bumpShift n))) {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hf : AreDiscClasses fun x y (t : Disc F.lower (F.wound (bumpShift n)) J x y) => t.1.1)
    (hone : (⋃ (ψ : Cls F.lower (F.wound (bumpShift n)) (π p) (π q))
      (_ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ ℓ),
        Orbits F.lower (F.wound (bumpShift n)) J ψ).ncard = 1)
    {R : Type*} [CommRing R] {w : ∀ x y, Disc F.lower (F.wound (bumpShift n)) J x y → R}
    (hw : ∀ t, IsUnit (w (π p) (π q) t)) :
    IsUnit (weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 0) (π p) (π q) 0) := by
  have hoff : ∀ j < n, F.bumpPoint n j ∈
      offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) := fun j hj h =>
    F.bumpPoint_notMem hj (Or.inl h)
  obtain ⟨O₀, hO₀⟩ := Set.ncard_eq_one.1 hone
  obtain ⟨ψ₀, hψ₀, hmem⟩ := mem_iUnion₂.1 (hO₀.ge (mem_singleton O₀))
  have hind : IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ₀ 1 := by
    obtain ⟨-, ha, hb, -, hab, -⟩ := id h.isPointed
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha.isCurveFamily
      hb.isCurveFamily hab.crosses ψ₀
    obtain ⟨N, h1, h2, h3⟩ := hX.exists_step_of_zero hn hdeg hp hq hμ₀ hℓ hℓpos hℓ₀
    have h4 := hdeg p q ψ₀ μ ℓ N hμ hψ₀ (by rw [h1, hp.2, hq.2]; simp)
    obtain rfl : N = 0 := by omega
    obtain rfl : μ = 1 := by omega
    exact hμ
  let t₀ : Disc F.lower (F.wound (bumpShift n)) J (π p) (π q) := ⟨⟨ψ₀, hind⟩, O₀, hmem⟩
  have huniq : ∀ t : Counted (fun x y (t : Disc F.lower (F.wound (bumpShift n)) J x y) => t.1.1)
      (F.bumpPoint n 0) (π p) (π q) 0, t.1 = t₀ := by
    rintro ⟨⟨⟨ψ, hψμ⟩, O, hO⟩, h0⟩
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    have hgℓ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ ℓ := fun x hx m => by
      rw [hg x hx m, hX.eq_of_lens hn hdeg hp hq hμ₀ hℓ hℓpos hℓ₀ hℓ₁ hs h hP hne hψμ hg
        (fun y hy => (hf _ _ ⟨⟨ψ, hψμ⟩, O, hO⟩).2 y hy _ ((hg y hy _).2 rfl))
        ((hg _ (hoff 0 (by omega)) 0).1 h0).symm hx]
    obtain rfl : O = O₀ := hO₀.le (mem_iUnion₂.2 ⟨ψ, hgℓ, hO⟩)
    obtain rfl : ψ = ψ₀ := eq_of_mem_unparametrizedModuli hO hmem
    rfl
  have : Unique (Counted (fun x y (t : Disc F.lower (F.wound (bumpShift n)) J x y) => t.1.1)
      (F.bumpPoint n 0) (π p) (π q) 0) :=
    ⟨⟨⟨t₀, (hψ₀ _ (hoff 0 (by omega)) 0).2 hℓ₀.symm⟩⟩, fun t => Subtype.ext (huniq t)⟩
  unfold weightCount
  rw [finsum_unique]
  exact hw _

end RefinedNotions

end
