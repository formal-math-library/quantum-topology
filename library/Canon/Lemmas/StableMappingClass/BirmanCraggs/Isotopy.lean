/-
Regluings by isotopic maps of the splitting surface.
-/
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Lemmas.Manifold3.HeegaardPieces
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Regluing
import Canon.Lemmas.StableMappingClass.BirmanCraggs.TorelliExtension
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Isotopic regluings

Regluings of a Heegaard splitting by isotopic maps are homeomorphic: a collar of the surface in
the second piece carries the isotopy to a homeomorphism of that piece.  So the space reglued by
the extension of a representative of a mapping class depends only on the class.

## Main results

* `StableMappingClass.BirmanCraggs.exists_homeomorph_of_isotopy`
* `StableMappingClass.BirmanCraggs.exists_homeomorph_of_mk_eq`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace StableMappingClass.BirmanCraggs

variable {M : Type} [TopologicalSpace M] [T2Space M] {g' : ℕ} {H₁ H₂ : Set M} {N N' : Type*}
  [TopologicalSpace N] [TopologicalSpace N']

/-- Regluings by maps which differ by a homeomorphism of the surface isotopic to the identity are
homeomorphic. -/
theorem exists_homeomorph_of_isotopy (h : Manifold3.IsHeegaardSplitting g' H₁ H₂)
    {Ψ : unitInterval → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂))}
    (hΨ : Continuous fun p : unitInterval × ↥(H₁ ∩ H₂) => Ψ p.1 p.2) (h1 : ∀ y, Ψ 1 y = y)
    {ψ ψ' : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (hψ : ∀ x, ψ' x = Ψ 0 (ψ x))
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) (hN' : Manifold3.IsRegluing H₁ H₂ ψ' N') :
    Nonempty (N ≃ₜ N') := by
  have := h.compactSpace
  have : CompactSpace ↥H₂ := isCompact_iff_compactSpace.1 h.isClosed_snd.isCompact
  obtain ⟨k, hk, hk0, -, hkopen⟩ :=
    TopManifold.exists_boundaryCollar h.isTopologicalManifold_snd
  have hB : IsClosed (TopManifold.boundary 3 ↥H₂) := by
    rw [h.boundary_snd]
    exact h.isClosed_fst.preimage continuous_subtype_val
  have : CompactSpace ↥(TopManifold.boundary 3 ↥H₂) :=
    isCompact_iff_compactSpace.1 hB.isCompact
  let σ : ↥(TopManifold.boundary 3 ↥H₂) → ↥(H₁ ∩ H₂) := fun b =>
    ⟨b, h.boundary_snd.subset b.2, b.1.2⟩
  let τ : ↥(H₁ ∩ H₂) → ↥(TopManifold.boundary 3 ↥H₂) := fun y =>
    ⟨⟨y, y.2.2⟩, h.boundary_snd.superset y.2.1⟩
  have hσ : Continuous σ := by fun_prop
  have hτ : Continuous τ := by fun_prop
  have hστ : ∀ y, σ (τ y) = y := fun y => rfl
  have hτσ : ∀ b, τ (σ b) = b := fun b => rfl
  let Θ : ↥(TopManifold.boundary 3 ↥H₂) × unitInterval →
      ↥(TopManifold.boundary 3 ↥H₂) × unitInterval := fun p => (τ (Ψ p.2 (σ p.1)), p.2)
  have hΘc : Continuous Θ :=
    (hτ.comp (hΨ.comp (continuous_snd.prodMk (hσ.comp continuous_fst)))).prodMk continuous_snd
  let E : ↥(TopManifold.boundary 3 ↥H₂) × unitInterval ≃
      ↥(TopManifold.boundary 3 ↥H₂) × unitInterval :=
    { toFun := Θ
      invFun := fun p => (τ ((Ψ p.2).symm (σ p.1)), p.2)
      left_inv := fun p => by simp [Θ, hστ, hτσ]
      right_inv := fun p => by simp [Θ, hστ, hτσ] }
  obtain ⟨T, hT⟩ := Manifold3.GluePieces.exists_homeomorph_extend hk hkopen
    (Continuous.homeoOfEquivCompactToT2 (f := E) hΘc) (fun p hp => by
      have hp1 : p.2 = 1 := Subtype.ext (le_antisymm p.2.2.2 (not_lt.1 hp))
      obtain ⟨b, t⟩ := p
      obtain rfl : t = 1 := hp1
      exact Prod.ext ((congrArg τ (h1 (σ b))).trans (hτσ b)) rfl)
  refine exists_homeomorph_of_isRegluing hN hN' T fun x => ?_
  have hx := hT (τ (ψ x), 0)
  rw [hk0] at hx
  refine hx.trans ((hk0 _).trans (Subtype.ext ?_))
  exact (congrArg (fun y => (y : ↥(H₁ ∩ H₂)).1) (hψ x)).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} {e : S → M}

/-- Regluings by extensions of two representatives of one mapping class are homeomorphic. -/
theorem exists_homeomorph_of_mk_eq (hS : Surface.IsOfType S g 1 0)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e)
    (hr : range e ⊆ H₁ ∩ H₂) {f f' : Surface.diffeoGroup o (∅ : Set S)}
    (hff : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f')
    {ψ ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x))
    (hψo : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y)
    (hψe' : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ' y : M) = e ((f' : S ≃ₜ S) x))
    (hψo' : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ' y = y)
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) (hN' : Manifold3.IsRegluing H₁ H₂ ψ' N') :
    Nonempty (N ≃ₜ N') := by
  have := hS.compactSpace
  obtain ⟨F, hF, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 hff.symm
  let e' : S → ↥(H₁ ∩ H₂) := fun s => ⟨e s, hr (mem_range_self s)⟩
  have he' : IsEmbedding e' := he.codRestrict _ fun s => hr (mem_range_self s)
  have hopen := isOpen_image_compl_boundary hS.isTopologicalManifold (exists_chart_inter h) he'
  have hfix : ∀ t : unitInterval, ∀ s ∈ TopManifold.boundary 2 S, F (t : ℝ) s = s :=
    fun t s hs => apply_eq_of_mem_boundary o ⟨F (t : ℝ), hF _⟩ hs
  choose G hG using fun t : unitInterval => exists_extend he' hopen (F (t : ℝ)) (hfix t)
  have hψ : ∀ {u : Surface.diffeoGroup o (∅ : Set S)} {v : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)},
      (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (v y : M) = e ((u : S ≃ₜ S) x)) →
      (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → v y = y) →
        ⇑v = extendFun e' (u : S ≃ₜ S) := fun hv hv' => funext fun y => by
    by_cases hy : (y : M) ∈ range e
    · obtain ⟨x, hx⟩ := hy
      obtain rfl : y = e' x := Subtype.ext hx.symm
      rw [extendFun_apply he'.injective]
      exact Subtype.ext (hv _ x rfl)
    · rw [extendFun_of_notMem, hv' y hy]
      rintro ⟨x, rfl⟩
      exact hy ⟨x, rfl⟩
  have hFc : Continuous fun p : unitInterval × S => F (p.1 : ℝ) p.2 :=
    hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine exists_homeomorph_of_isotopy h (Ψ := fun t => ψ.symm.trans (G t)) ?_ (fun y => ?_)
    (fun x => ?_) hN hN'
  · refine ((continuous_extendFun (T := unitInterval) (F := fun t => F (t : ℝ)) he' hopen hFc
      hfix).comp (continuous_fst.prodMk (ψ.symm.continuous.comp continuous_snd))).congr fun p => ?_
    exact (congrFun (hG p.1) (ψ.symm p.2)).symm
  · rw [Homeomorph.trans_apply, hG, Set.Icc.coe_one, h1, ← hψ hψe hψo, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hG, Set.Icc.coe_zero, h0,
      ← hψ hψe' hψo']

end StableMappingClass.BirmanCraggs
