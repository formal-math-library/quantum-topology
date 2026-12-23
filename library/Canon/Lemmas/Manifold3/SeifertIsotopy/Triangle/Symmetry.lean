/-
Symmetries of Seifert fibrations over the sphere with three cone points.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# Symmetries over the sphere with three cone points

A homeomorphism of the base carrying cone points to cone points of equal pairs is covered by a
positive fibre-preserving homeomorphism. So every permutation of the cone points that keeps the
pairs is realised, and so is a reflection of the base in a circle through the cone points, which
in a symmetric chart at the first cone point is the conjugation.

## Main results

* `Manifold3.SeifertIsotopy.exists_symmetries`
-/

open Set Filter Topology Manifold3
open scoped Manifold ComplexConjugate

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- A symmetric chart: the conjugation fixes the real points of the sphere. -/
theorem isOpenEmbedding_translate (a : ℂ) :
    IsOpenEmbedding fun v : ℂ => ((a + v : ℂ) : OnePoint ℂ) :=
  OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addLeft a).isOpenEmbedding

/-- **The symmetries.** -/
theorem exists_symmetries {I : SeifertSymbol} (hS : S.HasInvariants o I)
    (ho : I.orientableBase = true) (hg : I.genus = 0) (hc : Multiset.card I.pairs = 3) :
    ∃ (α : Fin 3 → ℕ) (β : Fin 3 → ℤ) (c : Fin 3 → Quotient S.fibres),
      I.pairs = Finset.univ.val.map (fun i => (α i, β i)) ∧ Function.Injective c ∧
      (∀ i, ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
        2 ≤ α i ∧ S.IsTubeChart p (α i) φ j ∧ j 0 = c i) ∧
      (∀ π : Equiv.Perm (Fin 3), (∀ i, α (π i) = α i ∧ β (π i) = β i) →
        ∃ g : M ≃ₜ M, o.HomeomorphPreserves o g ∧
          (∀ x y, S.fibres x y ↔ S.fibres (g x) (g y)) ∧
          ∀ i x, S.fibreMk x = c i → S.fibreMk (g x) = c (π i)) ∧
      ∃ g : M ≃ₜ M, o.HomeomorphPreserves o g ∧
        (∀ x y, S.fibres x y ↔ S.fibres (g x) (g y)) ∧
        (∀ i x, S.fibreMk x = c i → S.fibreMk (g x) = c i) ∧
        ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
          S.IsTubeChart p (α 0) φ j ∧
          ∀ v x, S.fibreMk x = j v → S.fibreMk (g x) = j (conj v) := by
  obtain ⟨hB, r, V, σ, β', hV, hpos, hσ, hβ, -, hpairs⟩ := hS
  rw [if_pos ho, hg] at hB
  obtain rfl : r = 3 := by simpa [hpairs] using hc
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  -- coordinates of the base with the centres real
  obtain ⟨e₀⟩ : Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) :=
    Surface.nonempty_homeomorph_of_closedType (b := true) (by simpa using hB)
      (by simpa using Surface.isOfType_onePoint_complex)
  set z : Fin 4 → Quotient S.fibres := fun i => S.fibreMk (V i).centre
  have hz : Function.Injective z := hV.injective_centre
  obtain ⟨h, -, hh⟩ := SurfaceHomogeneous.exists_homeo_comp_eq (a := z)
    (b := fun i => e₀.symm (((i : ℕ) : ℂ) : OnePoint ℂ)) hz
    (e₀.symm.injective.comp (OnePoint.coe_injective.comp
      (Nat.cast_injective.comp Fin.val_injective)))
  set e : Quotient S.fibres ≃ₜ OnePoint ℂ := h.trans e₀
  have he : ∀ i, e (z i) = (((i : ℕ) : ℂ) : OnePoint ℂ) := fun i => by simp [e, hh]
  refine ⟨fun i => (V i.succ).α, fun i => β' i.succ, fun i => z i.succ, hpairs,
    hz.comp (Fin.succ_injective 3), fun i => ?_, fun π hπ => ?_, ?_⟩
  · obtain ⟨j, hj, hj0⟩ := (V i.succ).exists_isTubeChart
    exact ⟨_, _, j, hV.2.2.1 i, hj, hj0⟩
  · let ε : Fin 4 → Fin 4 := Fin.cons 0 fun i => (π i).succ
    have hεb : Function.Bijective ε := Finite.injective_iff_bijective.1
      (Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi,
        (Fin.succ_injective 3).comp π.injective⟩)
    obtain ⟨f, -, hf⟩ := SurfaceHomogeneous.exists_homeo_comp_eq (a := z) (b := z ∘ ε) hz
      (hz.comp hεb.1)
    obtain ⟨g, hg, hfib, hgf⟩ := S.exists_homeomorph_over hV hpos hσ hβ hV hpos hσ hβ f hεb
      (fun i => by
        cases i using Fin.cases with
        | zero => simp [ε]
        | succ i => simpa [ε] using And.intro (hπ i).1.symm (hπ i).2.symm) hf
    exact ⟨g, hg, hfib, fun i x hx => by rw [hgf, hx]; exact hf i.succ⟩
  · let κ : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr
    have hκ : ∀ w : ℂ, κ (w : OnePoint ℂ) = ((conj w : ℂ) : OnePoint ℂ) := fun w => rfl
    set f : Quotient S.fibres ≃ₜ Quotient S.fibres := (e.trans κ).trans e.symm
    have hf : ∀ i, f (z i) = z i := fun i => by
      simp [f, he, hκ, e.symm_apply_eq]
    obtain ⟨g, hg, hfib, hgf⟩ := S.exists_homeomorph_over hV hpos hσ hβ hV hpos hσ hβ f
      (e := id) Function.bijective_id (fun i => ⟨rfl, rfl⟩) hf
    refine ⟨g, hg, hfib, fun i x hx => by rw [hgf, hx]; exact hf i.succ, ?_⟩
    -- the symmetric chart at the first cone point
    set j₀ : ℂ → Quotient S.fibres := fun v => e.symm (((1 + v : ℂ)) : OnePoint ℂ)
    have hj₀ : IsOpenEmbedding j₀ :=
      e.symm.isOpenEmbedding.comp (isOpenEmbedding_translate 1)
    obtain ⟨p, q, φ, ρ, hρ, hφ, hfibre⟩ := S.exists_adapted_tube hM hj₀
    have hT : S.IsTubeChart p q φ (fun v => j₀ (discMap 0 ρ v)) :=
      ⟨hφ, hj₀.comp (isOpenEmbedding_discMap 0 hρ), fun a => (hfibre a).symm⟩
    obtain ⟨j₁, hj₁, hj₁0⟩ := (V (0 : Fin 3).succ).exists_isTubeChart
    obtain rfl : q = (V (0 : Fin 3).succ).α := hT.multiplicity_eq hj₁ (by
      rw [discMap_zero, hj₁0, e.symm_apply_eq]
      exact (by simp [he] : e (z (0 : Fin 3).succ) = ((1 : ℂ) : OnePoint ℂ)).symm ▸ by simp)
    refine ⟨p, φ, _, hT, fun v x hx => ?_⟩
    rw [hgf, hx]
    simp [f, j₀, hκ, discMap, Complex.conj_ofReal]

end Manifold3.SeifertIsotopy
