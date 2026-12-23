/-
The data without a sphere with one special point.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Tail

/-!
# Leaving out a sphere with one special point, for a family of curves

Curves eventually nearly within data for all radii and bounds, by maps holomorphic on the collars
`r < |v| < 1/2`, are so within the data without a sphere with one special point.

## Main results

* `StableMappingClass.Moduli.forall_restrict_tail`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {U : TopologicalSpace.Opens X} {ι ι' : Type*}
  {q : (ι × Bool) ⊕ Fin n → X} {w : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
  {q' : (ι' × Bool) ⊕ Fin n → U} {z' : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}
  {φ : ι' → ι} {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n}

omit [RiemannSurface X] in
/-- On the part, a map is holomorphic on the smaller collar at a point when it agrees there with
a map holomorphic on the larger. -/
theorem mdifferentiableOn_collar_restrict {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v) {h h' : X → Y}
    {r₀ r : ℝ} (hr : r₀ ≤ r) (s : (ι' × Bool) ⊕ Fin n)
    (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((w (e s)).symm '' ring r₀ (1 / 2)))
    (heq : EqOn h' h ((w (e s)).symm '' closedBall 0 1)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (h' ∘ Subtype.val) ((z' s).symm '' ring r (1 / 2)) := by
  have hmem : ∀ y ∈ (z' s).symm '' ring r (1 / 2),
      (y : X) ∈ (w (e s)).symm '' ring r₀ (1 / 2) ∧ (y : X) ∈ (w (e s)).symm '' closedBall 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := hv.2.le.trans (by norm_num)
    exact ⟨⟨v, ⟨hr.trans_lt hv.1, hv.2⟩, (hsymm s v hv1).symm⟩,
      ⟨v, mem_closedBall_zero_iff.2 hv1, (hsymm s v hv1).symm⟩⟩
  exact (hh.comp ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp)).mdifferentiableOn
    fun y hy => (hmem y hy).1).congr fun y hy => heq (hmem y hy).2

variable [CompactSpace X] [Finite ι]

/-- **A sphere with one special point is left out for a family of curves.** -/
theorem forall_restrict_tail (hw : IsCoordinateSystem q w) (hz' : IsCoordinateSystem q' z')
    (hUc : IsClopen (U : Set X)) (hconn : IsConnected (U : Set X)ᶜ)
    (hgen : Surface.genus ↥((U : Set X)ᶜ) = 0) {k : ι} {bk : Bool}
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hφ : Injective φ) (hrange : range φ = {k}ᶜ)
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (her : ∀ i, e (.inr i) = .inr i)
    {l : Filter (StableNodalCurve g n)}
    (hyp : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, ∃ h : X → D.carrier,
      IsNearlyWithinBy w r ε D h ∧
        ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((w s).symm '' ring r (1 / 2))) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, ∃ h : U → D.carrier,
      IsNearlyWithinBy z' r ε D h ∧
        ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z' s).symm '' ring r (1 / 2)) := by
  intro r hr ε hε
  obtain ⟨r₀, htail, hr₀, hr₀r⟩ := ((eventually_restrict_tail (g := g) hw hUc hconn hgen hU hφ
    hrange hsymm hei her hε).and (Ioo_mem_nhdsGT hr.1)).exists
  filter_upwards [hyp r₀ ⟨hr₀, hr₀r.le.trans hr.2⟩ ε hε] with D ⟨h, hD, hhol⟩
  obtain ⟨h', heq, hD'⟩ := htail D h hD (hhol _)
  refine ⟨_, hD'.of_le hz' hr₀ hr₀r.le hr.2, fun s =>
    mdifferentiableOn_collar_restrict hsymm hr₀r.le s (hhol _) fun x hx => heq ?_⟩
  refine Set.disjoint_left.1 (hw.2 fun h' => ?_) hx
  rcases s with ⟨j, β⟩ | i
  · rw [hei, Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hrange.subset (mem_range_self j) h'.1
  · simp [her] at h'

end StableMappingClass.Moduli
