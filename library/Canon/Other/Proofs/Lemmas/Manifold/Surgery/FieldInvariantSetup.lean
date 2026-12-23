import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedReading

/-!
# The reading for the shifted singular fields on a surgery

Let the new cores of a surgery be carried by a homeomorphism, a local diffeomorphism off them,
onto a subcomplex of a triangulation with a subdivision along flags. Then the added point is moved
to small weight off the subcomplex by a diffeomorphism fixing smaller weights, and the map so
composed reads space without the link where the invariants of the shifted singular fields of the
two triangulations and of their hybrid are compared. Stages of the homeomorphism isotopic to the
identity give gluings with every charge of the given one.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_isShiftRegions_reading`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Link.IsSurgeryGluing

open SphereThree SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- On a surgery whose cores go onto a subcomplex there are parts for the collar shift and a
reading onto the complement of the subcomplex and one point off the parts; the stages give
gluings along the same tubes with the same charges. -/
theorem exists_isShiftRegions_reading (g : L.IsSurgeryGluing o τ ψ σ)
    {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
    (hF : T.IsFlagSubdivision T' F) {C : Finset (Fin T.numVertices)} (h : M ≃ₜ M)
    (hloc : ∀ x ∉ tubeCores σ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x)
    (hK : h '' tubeCores σ = T.simplex C) (hne : (tubeCores σ).Nonempty) {P : M → Prop}
    (hP : ∀ w ∈ Ioo (0 : ℝ) 1, ∀ q,
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = w →
      ∃ q', T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q' = w ∧ P q') :
    let D := Finset.univ.filter fun v => ¬F v ⊆ C
    ∃ (A B : Finset (Fin T.numVertices) → Set M) (θ : ℝ) (χ : C(M, ℝ)) (ε : ℝ)
      (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (δ : ℝ),
      T.IsShiftRegions T' C F A B θ χ ε ∧ 0 < δ ∧ P (φ (h (ψ northPole))) ∧
      IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ ∧
      (∀ q, T'.offWeight D q < δ → ∀ᶠ y in 𝓝 q, φ y = y) ∧
      (∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (h (ψ northPole)) ∉ A s ∪ B s) ∧
      T'.offWeight D (φ (h (ψ northPole))) ∈ Ioo 0 (min ε (1 / 4)) ∧
      (∀ x ∈ L.complement,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ h ∘ ψ ∘ toSphereThree) x) ∧
      InjOn (φ ∘ h ∘ ψ ∘ toSphereThree) L.complement ∧
      (φ ∘ h ∘ ψ ∘ toSphereThree) '' L.complement =
        {q | 0 < T'.offWeight D q} \ {φ (h (ψ northPole))} ∧
      ∀ (U : Set M) (H : M → M), IsIsotopicToIdIn (𝓡 3) U H →
        L.IsSurgeryGluing o τ (φ ∘ H ∘ ψ) (fun i => φ ∘ H ∘ σ i) ∧
        ∀ u k, L.HasCharge o τ ψ σ u k →
          L.HasCharge o τ (φ ∘ H ∘ ψ) (fun i => φ ∘ H ∘ σ i) u k := by
  intro D
  obtain ⟨A, B, θ, χ, ε, hR⟩ := hF.exists_isShiftRegions C
  obtain ⟨φ, δ, hδ, hPφ, hφ, hfix, hpole, hf, hinj, him⟩ := g.exists_reading_offWeight (D := D) h
    hloc (fun q => (hF.offWeight_eq_zero_iff C q).trans (by rw [hK])) hne
    (lt_min hR.pos (by norm_num : (0 : ℝ) < 1 / 4)) hP
  refine ⟨A, B, θ, χ, ε, φ, δ, hR, hδ, hPφ, hφ, hfix,
    fun s hs hsC => hR.notMem_of_offWeight_lt (hpole.2.trans_le (min_le_left _ _)) hs hsC,
    hpole, hf, hinj, him,
    fun U H hH => ?_⟩
  obtain ⟨η, rfl⟩ := hH.exists_diffeomorph
  exact ⟨(g.comp_isIsotopicToIdIn hH).comp_isIsotopicToIdIn hφ,
    fun u k hk => (hk.comp_isIsotopicToIdIn hH).comp_isIsotopicToIdIn hφ⟩

end Canon.Link.IsSurgeryGluing

end
