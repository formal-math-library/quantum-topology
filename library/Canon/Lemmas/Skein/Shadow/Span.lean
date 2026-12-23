/-
The classes of the links of the torus span the skein module of the thickened torus.
-/
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Skein.Shadow.FlatBand
import Canon.Lemmas.Skein.Shadow.GeneralPosition
import Canon.Lemmas.Skein.Shadow.Lift
import Canon.Lemmas.Skein.Shadow.Smoothing
import Canon.Lemmas.Skein.Shadow.Standard
import Canon.Lemmas.Skein.Shadow.Vertical

/-!
# Vertical links span the skein module of the thickened torus

Every framed link of the thickened torus is, in the Kauffman bracket skein module, a linear
combination of vertical links over links of the torus.  The framed link is lifted to a family of
bands of `ℝ³` modulo the lattice `ℤ² × 0`, put in general position, and replaced, up to a power
of `-A³`, by the thin flat band over its cores: a diagram.  A diagram with a crossing is, by the
skein relation in a chart at the crossing, a combination of its two smoothings, which are
diagrams with fewer crossings; a diagram without crossings is a vertical link.

## Main results

* `Skein.Shadow.exists_resolve`: the skein relation at a crossing of a diagram.
* `Skein.Shadow.mk_mem_of_isDiagram`: induction on the number of crossings.
* `Skein.span_curveClass_torus_eq_top`: the classes of the vertical links over the links of the
  torus span the skein module of the thickened torus.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The skein relation at a crossing of a diagram.**  The class of a diagram with a crossing
is the combination, with the coefficients `A` and `A⁻¹`, of the classes of two diagrams with
fewer crossings. -/
theorem exists_resolve [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b)
    (hx : (crossingSet fun i s => b i (s, 0)).Nonempty) :
    ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h₀ : IsDiagram b₀) (n₁ : ℕ)
      (b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h₁ : IsDiagram b₁),
      (crossingSet fun i s => b₀ i (s, 0)).ncard < (crossingSet fun i s => b i (s, 0)).ncard ∧
      (crossingSet fun i s => b₁ i (s, 0)).ncard < (crossingSet fun i s => b i (s, 0)).ncard ∧
      SkeinModule.mk o R A (hπ.link hb.isBandFamilyMod) =
        (A : R) • SkeinModule.mk o R A (hπ.link h₀.isBandFamilyMod) +
          ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A (hπ.link h₁.isBandFamilyMod) := by
  obtain ⟨b', hb', q₀, u, v, η, hs, hiso, hcard⟩ := exists_isStandardAt hπ hb hx
  obtain ⟨n₀, b₀, h₀, h0i, h0d, h0c⟩ := hs.exists_isDiagram_smoothing hb' (Or.inl rfl)
  obtain ⟨n₁, b₁, h₁, h1i, h1d, h1c⟩ := hs.exists_isDiagram_smoothing hb' (Or.inr rfl)
  refine ⟨n₀, b₀, h₀, n₁, b₁, h₁, hcard ▸ h0c, hcard ▸ h1c, ?_⟩
  have htriple : IsSkeinTriple o (hπ.link hb'.isBandFamilyMod) (hπ.link h₀.isBandFamilyMod)
      (hπ.link h₁.isBandFamilyMod) :=
    hs.isSkeinTriple hπ ho hb'.isBandFamilyMod (hπ.coe_link _) (hπ.coe_link _) (hπ.coe_link _)
      h0i h1i h0d h1d
  rw [SkeinModule.mk_eq_of_isotopic o R A hiso]
  exact SkeinModule.mk_skeinTriple o R A htriple

/-- **Induction on the number of crossings.**  A submodule of the skein module which contains
the classes of the diagrams without crossings contains the class of every diagram. -/
theorem mk_mem_of_isDiagram [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    (S : Submodule R (SkeinModule o R A))
    (hS : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb : IsDiagram b),
      (crossingSet fun i s => b i (s, 0)) = ∅ →
        SkeinModule.mk o R A (hπ.link hb.isBandFamilyMod) ∈ S)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) :
    SkeinModule.mk o R A (hπ.link hb.isBandFamilyMod) ∈ S := by
  suffices H : ∀ (c : ℕ) (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hb : IsDiagram b), (crossingSet fun i s => b i (s, 0)).ncard = c →
        SkeinModule.mk o R A (hπ.link hb.isBandFamilyMod) ∈ S from H _ n b hb rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n b hb hc
    rcases (crossingSet fun i s => b i (s, 0)).eq_empty_or_nonempty with h0 | hx
    · exact hS n b hb h0
    · obtain ⟨n₀, b₀, h₀, n₁, b₁, h₁, hc₀, hc₁, hrel⟩ := exists_resolve hπ ho R A hb hx
      rw [hrel]
      exact S.add_mem (S.smul_mem _ (ih _ (hc ▸ hc₀) n₀ b₀ h₀ rfl))
        (S.smul_mem _ (ih _ (hc ▸ hc₁) n₁ b₁ h₁ rfl))

end Shadow

open Shadow in
/-- **Vertical links span the skein module of the thickened torus.**  The classes of the
vertical links over the links of the torus span the Kauffman bracket skein module of the
thickened torus, over every commutative ring and for every unit `A`. -/
theorem span_curveClass_torus_eq_top (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule.span R {x | ∃ (n : ℕ) (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n),
      x = curveClass Surface.torusOrientation R A K.carrier} = ⊤ := by
  set S := Submodule.span R {x | ∃ (n : ℕ)
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n),
      x = curveClass Surface.torusOrientation R A K.carrier} with hSdef
  have hπ := RibbonGrid.isLatticeCover_torusCover
  have ho := RibbonGrid.preserves_torusCover
  have hflat : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb : IsDiagram b),
      (crossingSet fun i s => b i (s, 0)) = ∅ →
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
          (hπ.link hb.isBandFamilyMod) ∈ S := by
    intro n b hb h0
    obtain ⟨K, hK⟩ := exists_link_mk_eq_curveClass R A hb h0
    rw [hK]
    exact Submodule.subset_span ⟨n, K, rfl⟩
  rw [eq_top_iff, ← SkeinModule.span_range_mk (thickenedOrientation Surface.torusOrientation) R A,
    Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, rfl⟩ := exists_isBandFamilyMod_torusCover L
  obtain ⟨b₁, hb₁, hiso, hreg⟩ := exists_isotopic_isRegularCores hπ hb
  obtain ⟨b₂, hb₂, hcore⟩ := exists_isDiagram_of_isRegularCores hb₁ hreg
  obtain ⟨k, hk⟩ := hπ.exists_zpow_smul_mk_eq_of_core_eq ho R A hb₂.isBandFamilyMod hb₁
    (fun i s => (hcore i s).symm)
  change SkeinModule.mk _ R A (hπ.link hb) ∈ S
  rw [SkeinModule.mk_eq_of_isotopic _ R A hiso, hk]
  exact S.smul_mem _ (mk_mem_of_isDiagram hπ ho R A S hflat hb₂)

end Skein
