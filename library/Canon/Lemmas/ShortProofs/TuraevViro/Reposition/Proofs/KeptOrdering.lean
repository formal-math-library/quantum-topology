/-
A positive ordering stays positive after a motion fixed near one point of its tetrahedron.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.KeptOrientation

/-!
# Positive orderings kept by a motion fixed near one point

Let a triangulation with positive orderings of all tetrahedra agree on the triangles with a second
one, and let the second agree with a third near one point of a tetrahedron.  An ordering of that
tetrahedron positive for the third is then positive for the first.

## Main results

* `ShortProofs.TuraevViroExtended.isPositiveOrderingOver_of_eventuallyEq`
-/

open Set Filter Module TopologicalSpace Topology TriangulationB AbstractSimplicialComplex
open Function (Injective)
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {L : AbstractSimplicialComplex (Fin n)} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {X : Type*} [TopologicalSpace X] {π : M → X}

/-- **An ordering positive before the motion is positive after it.**  The triangulation `h'` has
positive orderings of all tetrahedra and agrees with `h` on the triangles, and `h` agrees with
`h₀` near the point `z` inside the tetrahedron of `u`, which is positive for `h₀`. -/
theorem isPositiveOrderingOver_of_eventuallyEq (hL : ∀ a ∈ L.faces, a.card ≤ 4)
    (hn : finrank ℝ E = 3)
    (hfib : ∀ p q : M, I.IsInteriorPoint p → π q = π p → q = p)
    (h₀ h h' : L.stdRealization ≃ₜ X)
    (hfix : ∀ (z : L.stdRealization) (b : Finset (Fin n)), b.card ≤ 3 →
      (z : Fin n → ℝ) ∈ closedFace b → h' z = h z)
    (hint : ∀ v : Fin 4 → Fin n, Injective v →
      ∀ z ∈ openCell L v, ∃ p, I.IsInteriorPoint p ∧ π p = h' z)
    (hsmooth : (TriangulationB.ofHomeomorph L h').IsSmoothlyOrientable o π 3)
    {u : Fin 4 → Fin n} (hu : (TriangulationB.ofHomeomorph L h₀).IsPositiveOrderingOver o π u)
    {z : L.stdRealization} (hz : z ∈ openCell L u) (hnear : ∀ᶠ y in 𝓝 z, h y = h₀ y) :
    (TriangulationB.ofHomeomorph L h').IsPositiveOrderingOver o π u := by
  classical
  obtain ⟨hui, huL, F, hFπ, hF⟩ := hu
  have huL' : Finset.univ.image u ∈ L.faces := huL
  have hc4 : (Finset.univ.image u).card = 4 := by
    rw [Finset.card_image_of_injective _ hui]; simp
  obtain ⟨v, hv, hvpos⟩ := (hsmooth _ huL).2 hc4
  have hvi : Injective v := hvpos.1
  have hmem : ∀ i, ∃ j, v j = u i := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1
      (hv.symm ▸ Finset.mem_image_of_mem u (Finset.mem_univ i))
    exact ⟨j, hj⟩
  choose g hg using hmem
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin 4), u = v ∘ τ :=
    ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1
      fun i j hij => hui ((hg i).symm.trans ((congrArg v hij).trans (hg j)))),
      funext fun i => (hg i).symm⟩
  have hvL : Finset.univ.image v ∈ L.faces := hv.symm ▸ huL'
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hnear
  let O : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' (simplexPoint L huL' ⁻¹' N)
  have hO : IsOpen O := (openSimplex 3).isOpen.isOpenMap_subtype_val _
    (hNo.preimage (((continuous_affinePoint _).comp continuous_subtype_val).subtype_mk _))
  have hsign : Equiv.Perm.sign τ = 1 := sign_eq_one_of_eqOn_faces hL hn hfib h h' hfix hvi hvL
    (hint v hvi) hvpos huL' hF hO (fun t ⟨s, _, hs⟩ => hs ▸ s.2)
    ⟨_, ⟨_, coordinates_mem_openSimplex hL hui hz⟩, by
      show simplexPoint L huL' _ ∈ N
      rwa [simplexPoint_coordinates hL hui huL' hz], rfl⟩
    fun t ⟨s, hs, hst⟩ => by
      obtain rfl := Subtype.ext hst
      exact (hFπ s).trans (hN _ hs).symm
  exact (TriangulationB.IsPositiveOrderingOver.comp_perm hvpos τ).1 hsign

end ShortProofs.TuraevViroExtended
