/-
The operator space of a surface whose thickening embeds in three-space is not zero at a twelfth
root of unity, when the marked points and the boundary components have the colour zero.
-/
import Canon.Lemmas.Skein.CylinderLinking
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.PlanarDomain.Polar

/-!
# The operator space of an embedded surface is not zero

Let `S` be a surface whose thickening `S × ℝ` has a smooth injective orientation-preserving map
`j` into `ℝ³`.  A linear functional on the skein module of `ℝ³`, applied after `j`, vanishes on
the radical.  To show that the class of the empty link, the identity operator, is not zero in the
operator space of `S` with marked points and coloured boundary components, the functional also
has to vanish on the relations around the marked points and along the boundary components.

At a parameter with `A ^ 12 = 1`, as at the primitive twelfth roots of unity of the level
`r = 3`, the linking functional sends a framed link with `c` components and total self-linking
number `σ` to `(-A² - A⁻²) ^ c * (-A³) ^ σ`.  A band on the side of a solid cylinder of `ℝ³` that
misses a link adds one component and no linking.  The band around a marked point is on the side
of the thickened disc.  The band along a boundary component is on the side of a solid cylinder
when the boundary circle is capped in `ℝ³` outside the image of `j`: the thickened collar and
the cap make the cylinder.  So the functional vanishes on the relations of the marked points
and of the capped boundary components of colour `0`.

## Main results

* `QuantumRep.exists_cap_of_collar`: a cap of a circle outside the image of `j` gives a cap of
  the inner circle of every closed collar of the circle.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_solidCylinder`: with marked points
  and boundary components of colour `0` the class of the empty link is not zero at a parameter
  with `A ^ 12 = 1`, when every band along a boundary component is on the side of a solid
  cylinder of `ℝ³` that misses the rest of the link.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_cap`: with marked points and
  capped boundary components of colour `0` the class of the empty link is not zero at a
  parameter with `A ^ 12 = 1`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve`: the same for a surface without
  boundary.
-/

open Set

open scoped Manifold ContDiff

namespace QuantumRep

open Function

section Cap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- **Capping a collar.**  Let `j` be a continuous injective map of `X × ℝ` into a Hausdorff
space, let `g` be a continuous injective map of the circle into `X`, and let `κ` be a solid
cylinder that caps `g`: continuous and injective on `D × [-1, 1]`, equal to `j (g ζ, t)` on the
side and outside the image of `j` over the open disc.  Then every closed collar `e` of the
circle `g`, a continuous injective map of `Circle × [0, 1]` into `X` whose level `0` lies on `g`,
has a solid cylinder that caps its inner circle `e (·, 1)`: the side of the cylinder is the band
of height `[-1, 1]` over the inner circle, and the cylinder stays in the image of the thickened
collar and the complement of the image of `j`.  The cylinder is the thickened collar on the
outer half of the disc and `κ`, reparametrised by the cone `z ↦ 2 ‖z‖ β (z / ‖z‖)` of the map
`β` of the circle with `g ∘ β = e (·, 0)`, on the inner half. -/
theorem exists_cap_of_collar {j : X × ℝ → Y} (hj : Continuous j) (hinj : Injective j)
    {g : Circle → X} {κ : ℂ × ℝ → Y} (hg : Continuous g) (hgi : Injective g)
    (hκc : ContinuousOn κ Skein.solidCylinder) (hκi : InjOn κ Skein.solidCylinder)
    (hκj : ∀ (ζ : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → κ ((ζ : ℂ), t) = j (g ζ, t))
    (hκo : ∀ (z : ℂ) (t : ℝ), ‖z‖ < 1 → t ∈ Icc (-1 : ℝ) 1 → κ (z, t) ∉ range j)
    {e : Circle × ℝ → X} (hec : ContinuousOn e (univ ×ˢ Icc 0 1))
    (hei : InjOn e (univ ×ˢ Icc 0 1)) (heb : e '' (univ ×ˢ {0}) ⊆ range g) :
    ∃ Ψ : ℂ × ℝ → Y, ContinuousOn Ψ Skein.solidCylinder ∧ InjOn Ψ Skein.solidCylinder ∧
      Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) = j '' ((e '' (univ ×ˢ {1})) ×ˢ Icc (-1) 1) ∧
      Ψ '' Skein.solidCylinder ⊆ j '' ((e '' (univ ×ˢ Icc 0 1)) ×ˢ univ) ∪ (range j)ᶜ := by
  -- the map `β` of the circle with `g ∘ β = e (·, 0)` is continuous and injective
  have hex : ∀ u : Circle, ∃ ζ : Circle, g ζ = e (u, 0) := fun u =>
    heb ⟨(u, 0), ⟨mem_univ u, rfl⟩, rfl⟩
  choose β hβ using hex
  have h0 : ∀ u : Circle, ((u, 0) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
    fun u => ⟨mem_univ u, by norm_num⟩
  have hβi : Injective β := by
    intro u u' h
    have h' : e (u, 0) = e (u', 0) := by rw [← hβ, ← hβ, h]
    exact (Prod.mk.injEq _ _ _ _ ▸ hei (h0 u) (h0 u') h').1
  have hβc : Continuous β := by
    have hf : Topology.IsClosedEmbedding fun ζ : Circle => j (g ζ, 0) :=
      Continuous.isClosedEmbedding (hj.comp (hg.prodMk continuous_const)) fun ζ ζ' h =>
        hgi (Prod.mk.injEq _ _ _ _ ▸ hinj h).1
    rw [hf.isInducing.continuous_iff]
    have h1 : ((fun ζ : Circle => j (g ζ, 0)) ∘ β) = fun u : Circle => j (e (u, 0), 0) :=
      funext fun u => by simp only [comp_apply, hβ]
    rw [h1]
    have h2 : Continuous fun u : Circle => e (u, 0) :=
      continuousOn_univ.1 (hec.comp (Continuous.continuousOn (by fun_prop)) fun u _ => h0 u)
    exact hj.comp (h2.prodMk continuous_const)
  -- its cone at twice the scale doubles the norm, and is continuous and injective
  set C : ℂ → ℂ := fun z => ((2 * ‖z‖ : ℝ) : ℂ) * (β (PlanarDomain.dir z) : ℂ) with hC
  have hCn : ∀ z : ℂ, ‖C z‖ = 2 * ‖z‖ := fun z => by
    rw [hC, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hCc : Continuous C := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hC0 : C 0 = 0 := by simp [hC]
      rw [ContinuousAt, hC0, tendsto_zero_iff_norm_tendsto_zero, funext hCn]
      have hc : Continuous fun z : ℂ => 2 * ‖z‖ := by fun_prop
      simpa using hc.tendsto 0
    · have h1 : ContinuousAt (fun z : ℂ => ((2 * ‖z‖ : ℝ) : ℂ)) z :=
        Continuous.continuousAt (by fun_prop)
      have h2 : ContinuousAt (fun z : ℂ => (β (PlanarDomain.dir z) : ℂ)) z :=
        (continuous_subtype_val.comp hβc).continuousAt.comp
          (PlanarDomain.contMDiffAt_dir hz).continuousAt
      exact h1.mul h2
  have hCi : Injective C := by
    intro z w h
    have hn : ‖z‖ = ‖w‖ := by
      have h' := congrArg norm h
      rw [hCn, hCn] at h'
      linarith
    by_cases hz : z = 0
    · subst hz
      rw [norm_zero] at hn
      exact (norm_eq_zero.1 hn.symm).symm
    · have hw : w ≠ 0 := by
        rw [← norm_ne_zero_iff, ← hn]
        exact norm_ne_zero_iff.2 hz
      have hne : ((2 * ‖z‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos (norm_pos_iff.2 hz)).ne'
      simp only [hC] at h
      rw [← hn] at h
      have hd : PlanarDomain.dir z = PlanarDomain.dir w :=
        hβi (Circle.ext (mul_left_cancel₀ hne h))
      rw [← PlanarDomain.norm_mul_dir hz, ← PlanarDomain.norm_mul_dir hw, hn, hd]
  -- the two halves of the cylinder
  set Ψ₁ : ℂ × ℝ → Y := fun p => j (e (PlanarDomain.dir p.1, 2 * ‖p.1‖ - 1), p.2) with hΨ₁
  set Ψ₂ : ℂ × ℝ → Y := fun p => κ (C p.1, p.2) with hΨ₂
  set Ψ : ℂ × ℝ → Y := fun p => if 1 / 2 ≤ ‖p.1‖ then Ψ₁ p else Ψ₂ p with hΨ
  have hcyl : ∀ {z : ℂ} {t : ℝ}, (z, t) ∈ Skein.solidCylinder ↔ ‖z‖ ≤ 1 ∧ t ∈ Icc (-1 : ℝ) 1 := by
    intro z t
    simp [Skein.solidCylinder]
  have hmem₁ : ∀ {z : ℂ}, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      ((PlanarDomain.dir z, 2 * ‖z‖ - 1) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
    fun h1 h2 => ⟨mem_univ _, by constructor <;> linarith⟩
  have hmem₂ : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ 1 / 2 → t ∈ Icc (-1 : ℝ) 1 →
      (C z, t) ∈ Skein.solidCylinder := by
    intro z t hz ht
    rw [hcyl, hCn]
    exact ⟨by linarith, ht⟩
  have hne : ∀ {z : ℂ}, 1 / 2 ≤ ‖z‖ → z ≠ 0 := fun h hz => by
    rw [hz, norm_zero] at h
    norm_num at h
  -- the halves agree on the seam `‖z‖ = 1 / 2`
  have hseam : ∀ {z : ℂ} {t : ℝ}, ‖z‖ = 1 / 2 → t ∈ Icc (-1 : ℝ) 1 → Ψ₁ (z, t) = Ψ₂ (z, t) := by
    intro z t hz ht
    have hCz : C z = β (PlanarDomain.dir z) := by
      simp only [hC, hz]
      norm_num
    simp only [hΨ₁, hΨ₂]
    rw [hCz, hκj _ _ ht, hβ, hz]
    norm_num
  have hΨ_of_le : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ 1 / 2 → t ∈ Icc (-1 : ℝ) 1 → Ψ (z, t) = Ψ₂ (z, t) := by
    intro z t hz ht
    rcases hz.lt_or_eq with h | h
    · simp only [hΨ]
      rw [if_neg (not_le.2 h)]
    · simp only [hΨ]
      rw [if_pos h.ge, hseam h ht]
  have hΨ_of_ge : ∀ {z : ℂ} {t : ℝ}, 1 / 2 ≤ ‖z‖ → Ψ (z, t) = Ψ₁ (z, t) := by
    intro z t hz
    simp only [hΨ]
    rw [if_pos hz]
  refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
  · -- continuity: the two halves of the solid cylinder are closed
    have hs₁ : IsClosed (Skein.solidCylinder ∩ {p : ℂ × ℝ | 1 / 2 ≤ ‖p.1‖}) :=
      (Metric.isClosed_closedBall.prod isClosed_Icc).inter
        (isClosed_le continuous_const (continuous_norm.comp continuous_fst))
    have hs₂ : IsClosed (Skein.solidCylinder ∩ {p : ℂ × ℝ | ‖p.1‖ ≤ 1 / 2}) :=
      (Metric.isClosed_closedBall.prod isClosed_Icc).inter
        (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)
    have hc₁ : ContinuousOn Ψ (Skein.solidCylinder ∩ {p : ℂ × ℝ | 1 / 2 ≤ ‖p.1‖}) := by
      have hd : ContinuousOn (fun p : ℂ × ℝ => (PlanarDomain.dir p.1, 2 * ‖p.1‖ - 1))
          (Skein.solidCylinder ∩ {p : ℂ × ℝ | 1 / 2 ≤ ‖p.1‖}) := by
        refine ContinuousOn.prodMk (fun p hp => ?_) (Continuous.continuousOn (by fun_prop))
        exact ((PlanarDomain.contMDiffAt_dir (hne hp.2)).continuousAt.comp
          continuous_fst.continuousAt).continuousWithinAt
      have hc : ContinuousOn Ψ₁ (Skein.solidCylinder ∩ {p : ℂ × ℝ | 1 / 2 ≤ ‖p.1‖}) :=
        hj.comp_continuousOn ((hec.comp hd fun p hp =>
          hmem₁ hp.2 (hcyl.1 hp.1).1).prodMk continuousOn_snd)
      exact hc.congr fun p hp => hΨ_of_ge hp.2
    have hc₂ : ContinuousOn Ψ (Skein.solidCylinder ∩ {p : ℂ × ℝ | ‖p.1‖ ≤ 1 / 2}) := by
      have hd : Continuous fun p : ℂ × ℝ => (C p.1, p.2) :=
        (hCc.comp continuous_fst).prodMk continuous_snd
      have hc : ContinuousOn Ψ₂ (Skein.solidCylinder ∩ {p : ℂ × ℝ | ‖p.1‖ ≤ 1 / 2}) :=
        hκc.comp hd.continuousOn fun p hp => hmem₂ hp.2 (hcyl.1 hp.1).2
      exact hc.congr fun p hp => hΨ_of_le hp.2 (hcyl.1 hp.1).2
    refine (hc₁.union_of_isClosed hc₂ hs₁ hs₂).mono fun p hp => ?_
    rcases le_total (1 / 2) ‖p.1‖ with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · -- injectivity: the outer half lies in the image of `j`, the open inner half outside
    rintro ⟨z, t⟩ hp ⟨z', t'⟩ hp' h
    rw [hcyl] at hp hp'
    rcases le_or_gt (1 / 2) ‖z‖ with hz | hz <;> rcases le_or_gt (1 / 2) ‖z'‖ with hz' | hz'
    · rw [hΨ_of_ge hz, hΨ_of_ge hz'] at h
      have h1 := hinj h
      rw [Prod.mk.injEq] at h1
      have h2 := hei (hmem₁ hz hp.1) (hmem₁ hz' hp'.1) h1.1
      rw [Prod.mk.injEq] at h2
      have hn : ‖z‖ = ‖z'‖ := by linarith [h2.2]
      refine Prod.ext ?_ h1.2
      change z = z'
      rw [← PlanarDomain.norm_mul_dir (hne hz), ← PlanarDomain.norm_mul_dir (hne hz'), hn, h2.1]
    · rw [hΨ_of_ge hz, hΨ_of_le hz'.le hp'.2] at h
      refine absurd ⟨_, h⟩ (hκo _ _ ?_ hp'.2)
      rw [hCn]
      linarith
    · rw [hΨ_of_le hz.le hp.2, hΨ_of_ge hz'] at h
      refine absurd ⟨_, h.symm⟩ (hκo _ _ ?_ hp.2)
      rw [hCn]
      linarith
    · rw [hΨ_of_le hz.le hp.2, hΨ_of_le hz'.le hp'.2] at h
      have h1 := hκi (hmem₂ hz.le hp.2) (hmem₂ hz'.le hp'.2) h
      rw [Prod.mk.injEq] at h1
      exact Prod.ext (hCi h1.1) h1.2
  · -- the side is the band over the inner circle of the collar
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [hΨ_of_ge (by rw [hz]; norm_num)]
      refine ⟨(e (PlanarDomain.dir z, 1), t),
        ⟨⟨(PlanarDomain.dir z, 1), ⟨mem_univ _, mem_singleton _⟩, rfl⟩, ht⟩, ?_⟩
      simp only [hΨ₁, hz]
      norm_num
    · rintro ⟨⟨y, t⟩, ⟨⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hs
      subst hs
      have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
      refine ⟨((u : ℂ), t), ⟨mem_sphere_zero_iff_norm.2 hu, ht⟩, ?_⟩
      rw [hΨ_of_ge (by rw [hu]; norm_num)]
      have hd : PlanarDomain.dir (u : ℂ) = u := by
        have := PlanarDomain.dir_mul_coe one_pos u
        rwa [Complex.ofReal_one, one_mul] at this
      simp only [hΨ₁, hu, hd]
      norm_num
  · -- the cylinder stays in the thickened collar and the complement of the image of `j`
    rintro x ⟨⟨z, t⟩, hp, rfl⟩
    rw [hcyl] at hp
    rcases le_or_gt (1 / 2) ‖z‖ with hz | hz
    · rw [hΨ_of_ge hz]
      exact Or.inl ⟨(e (PlanarDomain.dir z, 2 * ‖z‖ - 1), t),
        ⟨⟨_, hmem₁ hz hp.1, rfl⟩, mem_univ _⟩, rfl⟩
    · rw [hΨ_of_le hz.le hp.2]
      refine Or.inr (hκo _ _ ?_ hp.2)
      rw [hCn]
      linarith

end Cap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S]

/-- **The operator space at a twelfth root of unity, bands on sides of solid cylinders.**  Let
`A ^ 12 = 1`, let `S` be a surface whose thickening `S × ℝ` has a smooth injective
orientation-preserving map `j` into `ℝ³`, and let all marked points and all boundary components
have the colour `0`.  Suppose that for every closed collar `e` of a boundary component and every
framed link `L` with no point above the collar there is a solid cylinder in `ℝ³`, the image of
`D × [-1, 1]` under a continuous injective map `Ψ`, which misses the image of `L` and whose side
is the image of the band of height `[-1, 1]` over the inner circle `e (·, 1)` of the collar; the
cylinder may depend on `L`.  Then the class of the empty link in the operator space is not zero.
The linking functional of `ℝ³`, applied after `j`, vanishes on the radical, and it vanishes on
the relations around the marked points and along the boundary components: the band of such a
relation is on the side of a solid cylinder of `ℝ³` that misses the link, the thickened disc
around the marked point or the given cylinder, so that it adds one component and no linking, as
the scalar `-(A² + A⁻²)` of the colour `0` requires. -/
theorem OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_solidCylinder
    {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ} (hA : A ^ 12 = 1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (hc : ∀ b, c b = 0)
    (hd : ∀ p ∈ P, d p = 0)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    (hb : ∀ (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (e : Circle × ℝ → S)
      (b : ConnectedComponents (I.boundary S)),
      ContinuousOn e (univ ×ˢ Icc 0 1) → InjOn e (univ ×ˢ Icc 0 1) →
      e '' (univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) →
      Disjoint (shadow L) ((e '' (univ ×ˢ Icc 0 1)) ×ˢ univ) →
      ∃ Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn Ψ Skein.solidCylinder ∧
        InjOn Ψ Skein.solidCylinder ∧ Disjoint (Ψ '' Skein.solidCylinder) (j '' shadow L) ∧
        Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) = j '' ((e '' (univ ×ˢ {1})) ×ˢ Icc (-1) 1)) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  set ι : punctured P × ℝ → S × ℝ := Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)
    with hιdef
  have hι : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ ι :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (o.prod Manifold3.realLine) ι :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured P))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  have hj' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (j ∘ ι) := hj.comp hι
  have hinj' : Injective (j ∘ ι) := hinj.comp (Subtype.val_injective.prodMap injective_id)
  have ho' : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (Manifold.Orientation.euclidean 3) (j ∘ ι) := fun q =>
    (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
  have hdisj : Disjoint (range (j ∘ ι))
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured P)) with ho₃
  set Φ : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] ℂ :=
    (Skein.linkingFunctional ℂ A hA).comp
      (Skein.SkeinModule.unionRight o₃ (Manifold.Orientation.euclidean 3) ℂ A (j ∘ ι) ∅) with hΦ
  have hΦmk : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      Φ (Skein.SkeinModule.mk o₃ ℂ A L) = Skein.linkingValue ℂ A 1 (L.map (j ∘ ι)) := by
    intro L
    rw [hΦ, LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj,
      Skein.FramedLink.union_empty, Skein.linkingFunctional_mk]
  have hcoe : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow L := by
    intro L
    rw [Skein.FramedLink.coe_map hj' hinj' ho' L, image_comp]
    rfl
  -- a band on the side of a solid cylinder of `ℝ³` that misses the link `L` gives a relation
  -- of the colour `0` on which the functional vanishes
  have hband : ∀ (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (R : Set S)
      (Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)), ContinuousOn Ψ Skein.solidCylinder →
      InjOn Ψ Skein.solidCylinder → Disjoint (Ψ '' Skein.solidCylinder) (j '' shadow L) →
      Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) = j '' (R ×ˢ Icc (-1) 1) →
      shadow L' = shadow L ∪ R ×ˢ Icc (-1) 1 →
      Φ (Skein.SkeinModule.mk o₃ ℂ A L' -
        peripheralValue (A : ℂ) 0 • Skein.SkeinModule.mk o₃ ℂ A L) = 0 := by
    intro L L' R Ψ hΨc hΨi hΨL hside hL'
    have hdisjΨ : Disjoint (Ψ '' Skein.solidCylinder)
        ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [hcoe]
      exact hΨL
    have hunion : ((L'.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
        ((L.map (j ∘ ι) : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) := by
      rw [hcoe, hcoe, hL', image_union, hside]
    obtain ⟨hn, hs⟩ :=
      Skein.FramedLink.numComponents_selfLinking_cylinderUnion hΨc hΨi hdisjΨ hunion
    rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_trivialUnion 1 hn hs, peripheralValue,
      Units.val_inv_eq_inv_val, smul_eq_mul]
    ring
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  intro hmem
  have hle : relations o₃ A c d ≤ LinearMap.ker Φ := by
    unfold relations
    refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, hΦ, LinearMap.comp_apply,
        mem_radical_iff.mp hx (j ∘ ι) ∅ hj' hinj' ho' hdisj, map_zero]
    rintro x (⟨L, L', e, he0, hec, hei, -, hL, hL', rfl⟩ |
      ⟨L, L', e, b, hec, hei, heb, -, hL, hL', rfl⟩)
    · -- a marked point: the solid cylinder is the thickened disc
      rw [SetLike.mem_coe, LinearMap.mem_ker, hd _ he0]
      have hΨc : ContinuousOn (fun p : ℂ × ℝ => j (e p.1, p.2)) Skein.solidCylinder :=
        hj.continuous.comp_continuousOn
          ((hec.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
      have hΨi : InjOn (fun p : ℂ × ℝ => j (e p.1, p.2)) Skein.solidCylinder := by
        rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
        have h' := hinj h
        rw [Prod.mk.injEq] at h'
        exact Prod.ext (hei hz hz' h'.1) h'.2
      have himg : ∀ (U : Set ℂ) (T : Set ℝ),
          (fun p : ℂ × ℝ => j (e p.1, p.2)) '' (U ×ˢ T) = j '' ((e '' U) ×ˢ T) := by
        intro U T
        ext x
        constructor
        · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
          exact ⟨(e z, t), ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
        · rintro ⟨⟨y, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
          exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
      refine hband L L' (e '' Metric.sphere 0 1) _ hΨc hΨi ?_ (himg _ _) hL'
      rw [Skein.solidCylinder, himg]
      exact (disjoint_image_iff hinj).2
        (hL.mono_right (prod_mono subset_rfl (subset_univ _))).symm
    · -- a boundary component: the solid cylinder is given
      obtain ⟨Ψ, hΨc, hΨi, hΨL, hside⟩ := hb L e b hec hei heb hL
      rw [SetLike.mem_coe, LinearMap.mem_ker, hc b]
      exact hband L L' _ Ψ hΨc hΨi hΨL hside hL'
  have h1 := hle hmem
  rw [LinearMap.mem_ker, hΦmk, Skein.FramedLink.map_empty, Skein.linkingValue_empty] at h1
  exact one_ne_zero h1

/-- **The operator space at a twelfth root of unity, colour `0`.**  Let `A ^ 12 = 1`, let `S` be
a surface whose thickening `S × ℝ` has a smooth injective orientation-preserving map `j` into
`ℝ³`, and let all marked points and all boundary components have the colour `0`.  Suppose that
every boundary component is capped in `ℝ³`: it is the image of the circle under a continuous
injective map `g`, and there is a solid cylinder `κ`, continuous and injective on `D × [-1, 1]`,
which is `j (g ζ, t)` on the side and lies outside the image of `j` over the open disc.  Then
the class of the empty link in the operator space is not zero.  The linking functional of `ℝ³`,
applied after `j`, vanishes on the radical, and it vanishes on the relations around the marked
points and along the boundary components: the band of such a relation is on the side of a solid
cylinder of `ℝ³` that misses the link, the thickened disc around the marked point or the
thickened collar with the cap (`QuantumRep.exists_cap_of_collar`), so that it adds one component
and no linking, as the scalar `-(A² + A⁻²)` of the colour `0` requires. -/
theorem OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_cap
    {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ} (hA : A ^ 12 = 1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (hc : ∀ b, c b = 0)
    (hd : ∀ p ∈ P, d p = 0)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    (hcap : ∀ b : ConnectedComponents (I.boundary S),
      ∃ (g : Circle → S) (κ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)), Continuous g ∧ Injective g ∧
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) ⊆ range g ∧
        ContinuousOn κ Skein.solidCylinder ∧ InjOn κ Skein.solidCylinder ∧
        (∀ (ζ : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → κ ((ζ : ℂ), t) = j (g ζ, t)) ∧
        ∀ (z : ℂ) (t : ℝ), ‖z‖ < 1 → t ∈ Icc (-1 : ℝ) 1 → κ (z, t) ∉ range j) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  refine OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_solidCylinder hA c d hc hd hj hinj ho
    fun L e b hec hei heb hL => ?_
  obtain ⟨g, κ, hg, hgi, hgb, hκc, hκi, hκj, hκo⟩ := hcap b
  obtain ⟨Ψ, hΨc, hΨi, hside, hsub⟩ := exists_cap_of_collar hj.continuous hinj hg hgi hκc
    hκi hκj hκo hec hei (heb.trans_subset hgb)
  refine ⟨Ψ, hΨc, hΨi, Set.disjoint_left.2 ?_, hside⟩
  rintro x hx ⟨q, hq, rfl⟩
  rcases hsub hx with ⟨q', hq', h⟩ | hx'
  · rw [hinj h] at hq'
    exact Set.disjoint_left.1 hL hq hq'
  · exact hx' ⟨q, rfl⟩

/-- **The operator space at a twelfth root of unity, marked points of colour `0`.**  Let
`A ^ 12 = 1`, let `S` be a surface without boundary whose thickening `S × ℝ` has a smooth
injective orientation-preserving map `j` into `ℝ³`, and let all marked points have the colour
`0`.  Then the class of the empty link in the operator space is not zero.  The linking
functional of `ℝ³`, applied after `j`, vanishes on the radical, and it vanishes on the relations
around the marked points: a band around a marked point of colour `0` bounds a disc in `S × ℝ`,
so that it adds one component and no linking, as the scalar `-(A² + A⁻²)` of the colour `0`
requires. -/
theorem OperatorSpace.mk_empty_ne_zero_of_pow_twelve [IsEmpty (I.boundary S)]
    {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ} (hA : A ^ 12 = 1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (hd : ∀ p ∈ P, d p = 0)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  have hb : ∀ b : ConnectedComponents (I.boundary S), False := fun b =>
    (ConnectedComponents.surjective_coe b).elim fun y _ => IsEmpty.false y
  exact OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_cap hA c d (fun b => (hb b).elim) hd hj
    hinj ho fun b => (hb b).elim

end QuantumRep
