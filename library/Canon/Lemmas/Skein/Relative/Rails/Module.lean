/-
Relative skein modules of standard framed points, given the invariance under sub-arcs.
-/
import Canon.Lemmas.Skein.Relative.Rails.Standard
import Canon.Lemmas.Skein.Relative.Rails.StandardEnds
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.Skein.Relative.Shear.CentresStandard

/-!
# From sub-arcs to standard framed points: the skein modules

The relative skein module reads its framed points on `[-1, 1]` only
(`Skein.exists_linearEquiv_of_eqOn`).  Together with the travel of framed points along the
boundary of a bundle of intervals (`Skein.exists_standard_of_subArc_rel`) this shows: if
replacing one framed point by a sub-arc never changes the relative skein module up to linear
equivalence, then every relative skein module of the bundle is linearly equivalent to one whose
framed points lie in the zero section over the boundary of the surface
(`Skein.exists_linearEquiv_standard_of_subArc`), and even are in standard position with respect
to half-plane charts of the surface (`Skein.exists_linearEquiv_isStandardEnds_of_subArc`).

If the centres of the framed points lie on the zero section over the boundary of the surface,
the standard framed points can be taken with the same centres, and the equivalence carries
framings of the copy of a relative multicurve in the zero section to framings of the same copy
(`Skein.exists_linearEquiv_isStandardEnds_of_centres`); here the passage to sub-arcs around the
centres, with its effect on framings, is the hypothesis.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- **The relative skein module reads the framed points on `[-1, 1]` only.**  Two systems of
framed points that agree on `[-1, 1]` have linearly equivalent relative skein modules, by an
equivalence which sends the class of every relative framed link to the class of the same
set. -/
theorem exists_linearEquiv_of_eqOn (o : Manifold.Orientation I W) {N : Set W} {k : ℕ}
    {ξ ξ' : Fin k → ℝ → W} (hξ : IsFramedPoints I N ξ)
    (h : ∀ i, EqOn (ξ i) (ξ' i) (Icc (-1) 1)) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o N ξ R A ≃ₗ[R] Directed.RelSkeinModule o N ξ' R A,
      ∀ L, Directed.IsRelLink I N ξ L →
        e (Directed.RelSkeinModule.mk o N ξ R A L) = Directed.RelSkeinModule.mk o N ξ' R A L := by
  have hτ : ∀ _ : Fin k, KRel.IsEndReparam fun t : ℝ => t := fun _ =>
    ⟨contDiffOn_id, fun t ht => by
      have hd : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
      exact one_pos, rfl, rfl⟩
  have h1 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i t := fun i t ht => (h i ht).symm
  have h2 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t = ξ' i t := fun i t ht => h i ht
  have hξ' : IsFramedPoints I N ξ' := hξ.reparam hτ h1
  exact Directed.RelSkeinModule.exists_linearEquiv_of_forall_imp
    (fun _ hL => hL.reparam hξ hτ h1) (fun _ _ hL => hL.reparam hξ hτ h1)
    (fun _ _ _ hL => hL.reparam hξ hτ h1) (fun _ hL => hL.reparam hξ' hτ h2)
    (fun _ _ hL => hL.reparam hξ' hτ h2) (fun _ _ _ hL => hL.reparam hξ' hτ h2) R A

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {p : W → F} {s : F → W} [IsManifold (𝓡∂ 2) ∞ F]

/-- **From sub-arcs to standard framed points.**  Let `W` be an oriented bundle of intervals
with zero section `s` over a surface `F` every component of which meets the boundary.  Suppose
that replacing one arc of a system of `k` framed points on the boundary of `W` by a sub-arc
never changes the relative skein module up to linear equivalence.  Then the relative skein
module of every system of `k` framed points is linearly equivalent to that of a system all of
whose arcs lie in the image under `s` of the boundary of `F`. -/
theorem exists_linearEquiv_standard_of_subArc (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) {k : ℕ}
    (R : Type*) [CommRing R] (A : Rˣ)
    (hsub : ∀ ξ : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ (i : Fin k) (φ : ℝ → ℝ),
      ContDiffOn ℝ ∞ φ (Icc (-1) 1) →
      (∀ t ∈ Icc (-1 : ℝ) 1, 0 < derivWithin φ (Icc (-1) 1) t) →
      MapsTo φ (Icc (-1) 1) (Icc (-1) 1) →
      Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o univ (Function.update ξ i (ξ i ∘ φ)) R A))
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    ∃ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ' ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t ∈ s '' (𝓡∂ 2).boundary F) ∧
      Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A) :=
  exists_standard_of_subArc_rel
    (r := fun ξ ξ' => Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o univ ξ' R A))
    hps hF
    ⟨fun _ => ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩
    (fun ξ hξ i φ hφ => hsub ξ hξ i φ hφ.1 hφ.2.1 hφ.2.2)
    (fun _ _ hξ h => let ⟨e, _⟩ := exists_linearEquiv_of_eqOn o hξ h R A; ⟨e⟩) hξ

/-- **From sub-arcs to framed points in standard position.**  Let `W` be an oriented bundle of
intervals with zero section `s` over a surface `F` every component of which meets the boundary.
Suppose that replacing one arc of a system of `k` framed points on the boundary of `W` by a
sub-arc never changes the relative skein module up to linear equivalence.  Then the relative
skein module of every system of `k` framed points is linearly equivalent to that of a system in
standard position: its arcs are the edges `t ↦ s ((χ i).symm (0, t))` of the collar bands of
pairwise disjoint smooth half-plane charts `χ i` of `F`.  Moreover the charts are so small that
the zero section over the domain of each `χ i` lies in the domain of one chart of `W`. -/
theorem exists_linearEquiv_isStandardEnds_of_subArc (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) {k : ℕ}
    (R : Type*) [CommRing R] (A : Rˣ)
    (hsub : ∀ ξ : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ (i : Fin k) (φ : ℝ → ℝ),
      ContDiffOn ℝ ∞ φ (Icc (-1) 1) →
      (∀ t ∈ Icc (-1 : ℝ) 1, 0 < derivWithin φ (Icc (-1) 1) t) →
      MapsTo φ (Icc (-1) 1) (Icc (-1) 1) →
      Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o univ (Function.update ξ i (ξ i ∘ φ)) R A))
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    ∃ (ξ' : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      IsFramedPoints I univ ξ' ∧ RelFibred.IsStandardEnds s ξ' χ ∧
      Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A) ∧
      ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source := by
  obtain ⟨ξ₁, hξ₁, hb, ⟨e₁⟩⟩ := exists_linearEquiv_standard_of_subArc o hps hF R A hsub hξ
  obtain ⟨δ, χ, hδ, hξ₂, hst, hsrc⟩ := exists_isStandardEnds_shrink hps hξ₁ hb
  obtain ⟨-, ⟨e₂⟩⟩ := rel_mul_of_subArc
    (r := fun ξ ξ' => Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o univ ξ' R A))
    ⟨fun _ => ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩
    (fun ξ hξ i φ hφ => hsub ξ hξ i φ hφ.1 hφ.2.1 hφ.2.2) hξ₁ hδ
  exact ⟨_, χ, hξ₂, hst, ⟨e₁.trans e₂⟩,
    fun i => ⟨_, hsrc i⟩⟩

/-- **Centres on the zero section: framed points in standard position with the same centres.**
Let `ξ` be a system of `k` framed points on the boundary of the total space `W`, of dimension
`3`, of a bundle of intervals with zero section `s` over a surface `F`, with all centres on the
zero section over the boundary of `F`.  Suppose that replacing the arcs of a system of `k`
framed points by sub-arcs around their centres gives a linearly equivalent relative skein
module, by an equivalence which carries the class of a framing of a set to the class of a
framing of the same set.  Then there is a system of framed points `ξ'` in standard position
with the same centres, and a linear equivalence of the relative skein modules of `ξ` and `ξ'`
which carries the class of a framing of `s '' C`, for every smooth relative multicurve `C` of
`F` with end points under the centres, to the class of a framing of `s '' C`.  Moreover the
charts are so small that the zero section over the domain of each `χ i` lies in the domain of
one chart of `W`. -/
theorem exists_linearEquiv_isStandardEnds_of_centres [T2Space F]
    (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} (R : Type*) [CommRing R]
    (A : Rˣ)
    (hshrink : ∀ ξ : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ δ : Fin k → ℝ,
      (∀ i, 0 < δ i ∧ δ i ≤ 1) → ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
          Directed.RelSkeinModule o univ (fun i t => ξ i (δ i * t)) R A,
        ∀ L K, Directed.IsRelFramingOf I univ ξ L K →
          ∃ L', Directed.IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) L' K ∧
            e (Directed.RelSkeinModule.mk o univ ξ R A L) =
              Directed.RelSkeinModule.mk o univ (fun i t => ξ i (δ i * t)) R A L')
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) :
    ∃ (ξ' : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      IsFramedPoints I univ ξ' ∧ RelFibred.IsStandardEnds s ξ' χ ∧ (∀ i, ξ' i 0 = ξ i 0) ∧
      (∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A,
        ∀ (C : Set F) (L : Set W),
          Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
          Directed.IsRelFramingOf I univ ξ L (s '' C) →
          ∃ L', Directed.IsRelFramingOf I univ ξ' L' (s '' C) ∧
            e (Directed.RelSkeinModule.mk o univ ξ R A L) =
              Directed.RelSkeinModule.mk o univ ξ' R A L') ∧
      ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source := by
  obtain ⟨δ, Θ, hδ, hΘ, hcen, hfr, hstd, hK⟩ :=
    exists_diffeomorph_standard_of_centres hI o hps hξ hc
  obtain ⟨e₁, he₁⟩ := hshrink ξ hξ δ hδ
  obtain ⟨e₂, he₂⟩ := exists_linearEquiv_of_diffeomorph o (fun i t => ξ i (δ i * t)) Θ hΘ R A
  obtain ⟨δ', χ, hδ', hfr', hst, hsrc⟩ := exists_isStandardEnds_shrink hps hfr hstd
  obtain ⟨e₃, he₃⟩ := hshrink _ hfr δ' hδ'
  refine ⟨_, χ, hfr', hst, fun i => ?_, ⟨(e₁.trans e₂).trans e₃, fun C L hC hL => ?_⟩,
    fun i => ⟨_, hsrc i⟩⟩
  · simp only [mul_zero]
    exact hcen i
  · obtain ⟨L₁, hL₁, h1⟩ := he₁ L _ hL
    obtain ⟨L₂, hL₂, hiso⟩ := hK C L₁ hC hL₁
    obtain ⟨L₃, hL₃, h3⟩ := he₃ L₂ _ hL₂
    refine ⟨L₃, hL₃, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, he₂,
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hiso, h3]

end Skein
