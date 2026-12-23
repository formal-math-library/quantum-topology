/-
The product of the module of states is multiplicative on transverse unions of curve diagrams.
-/
import Canon.Lemmas.MarkedSurface.StateSum.ClassProduct
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.StateSum.ResolutionUnion
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.Isotopy

/-!
# Multiplicativity of the state sum on transverse unions

Let `N` be a state sum on the curve diagrams of a marked surface `(S, M)` and let `mul` be a
bilinear product on the module of states with `N (K ∪ L) = mul [K] [L]` for irreducible diagrams
`K`, `L` in transverse position.  If `N` satisfies the three reduction relations (U), (P), (M)
for a loop or a monogon of one diagram that is crossed by a second, transverse diagram, then
`N (K ∪ L) = mul (N K) (N L)` for all curve diagrams `K`, `L` in transverse position.

The proof reduces the second diagram to irreducible ones along the relations, for a first
diagram that is irreducible; then it exchanges the roles of the two diagrams and reduces again.

## Main statements

* `MarkedSurface.IsStateSum.union_eq_of_forall_isIrreducible`: the reduction of the second
  diagram, for first diagrams in a class that is stable under homeomorphisms fixing the marked
  points.
* `MarkedSurface.IsStateSum.mul_of_union`: multiplicativity on all transverse unions.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S} {N : Set S → StateModule M}

/-- The image of a curve diagram under a homeomorphism that fixes the marked points is a curve
diagram. -/
theorem IsCurveDiagram.image_of_forall_eq {K : Set S} (hK : IsCurveDiagram M K) (g : S ≃ₜ S)
    (hg : ∀ x ∈ M, g x = x) : IsCurveDiagram M (g '' K) := by
  have h := hK.image g
  rwa [image_eq_self_of_forall_apply_eq g hg] at h

/-- An ambient isotopy from `L` to `L'` ends at a homeomorphism whose inverse `g` fixes the
marked points, maps `L'` onto `L`, and maps every subset to an ambient isotopic one. -/
theorem AmbientIsotopic.exists_homeomorph {L L' : Set S} (h : AmbientIsotopic M L L') :
    ∃ g : S ≃ₜ S, (∀ x ∈ M, g x = x) ∧ g '' L' = L ∧
      ∀ X : Set S, AmbientIsotopic M X (g '' X) := by
  obtain ⟨k, hc, h0, hM, rfl⟩ := h
  refine ⟨(k 1).symm, fun x hx => ?_, ?_, fun X => ?_⟩
  · rw [Homeomorph.symm_apply_eq]
    exact (hM 1 x hx).symm
  · rw [Set.image_image]
    simp
  · refine exists_isotopy_symm ⟨k, hc, h0, hM, ?_⟩
    rw [Set.image_image]
    simp

variable [T2Space S]

/-- The reduction step of the product.  Let `N` be a state sum for which a loop bounding a disc
with no or with one marked point, and a monogon, of the second of two transverse diagrams can
be reduced in the union (`hloop`, `hpunc`, `hmono`).  Then a bilinear map which computes the
state sum of a transverse union when the second diagram is irreducible computes it for every
second diagram.  The first diagram ranges over a class `𝒦` of curve diagrams that is stable
under the homeomorphisms fixing the marked points. -/
theorem IsStateSum.union_eq_of_forall_isIrreducible (hM : IsClosed M) (hN : IsStateSum M N)
    (hloop : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → IsCurveDiagram M L' →
      Transverse M K L → IsCurveDiagram M (K ∪ L) → IsLoopRemoval M L L' ∅ →
      N (K ∪ L) = (-2 : ℤ) • N (K ∪ L'))
    (hpunc : ∀ (K L L' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M L →
      IsCurveDiagram M L' → Transverse M K L → IsCurveDiagram M (K ∪ L) →
      IsLoopRemoval M L L' {p} → N (K ∪ L) = (2 : ℤ) • N (K ∪ L'))
    (hmono : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → HasMonogon M L → N (K ∪ L) = 0)
    (m : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M)
    (𝒦 : Set S → Prop) (h𝒦d : ∀ K, 𝒦 K → IsCurveDiagram M K)
    (h𝒦g : ∀ K (g : S ≃ₜ S), (∀ x ∈ M, g x = x) → 𝒦 K → 𝒦 (g '' K))
    (hbase : ∀ K L, 𝒦 K → IsIrreducible M L → Transverse M K L → IsCurveDiagram M (K ∪ L) →
      N (K ∪ L) = m (N K) (N L)) :
    ∀ L, IsCurveDiagram M L → ∀ K, 𝒦 K → Transverse M K L → IsCurveDiagram M (K ∪ L) →
      N (K ∪ L) = m (N K) (N L) := by
  -- the statement for `L` passes to every diagram ambient isotopic to `L`
  have transfer : ∀ {L L' : Set S}, IsCurveDiagram M L →
      (∀ K, 𝒦 K → Transverse M K L → IsCurveDiagram M (K ∪ L) → N (K ∪ L) = m (N K) (N L)) →
      AmbientIsotopic M L L' → ∀ K, 𝒦 K → Transverse M K L' → IsCurveDiagram M (K ∪ L') →
      N (K ∪ L') = m (N K) (N L) := by
    intro L L' hL ih hi K hK hKL' hu'
    obtain ⟨g, hg, hgL, hgX⟩ := hi.exists_homeomorph
    have h1 : N (K ∪ L') = N (g '' K ∪ L) := by
      have := hN.isotopy _ _ hu' (hu'.image_of_forall_eq g hg) (hgX _)
      rwa [Set.image_union, hgL] at this
    have ht : Transverse M (g '' K) L := by
      have := hKL'.image_of_forall_eq g hg
      rwa [hgL] at this
    have hd : IsCurveDiagram M (g '' K ∪ L) := by
      have := hu'.image_of_forall_eq g hg
      rwa [Set.image_union, hgL] at this
    have h2 := ih (g '' K) (h𝒦g K g hg hK) ht hd
    have h3 : N K = N (g '' K) :=
      hN.isotopy K (g '' K) (h𝒦d K hK) ((h𝒦d K hK).image_of_forall_eq g hg) (hgX K)
    rw [h1, h2, ← h3]
  refine IsCurveDiagram.induction_reduction hM ?_ ?_ ?_ ?_
  · intro L hL K hK hKL hu
    exact hbase K L hK hL hKL hu
  · intro L L₁ L₂ p hL hL₁ hL₂ hres ih₁ ih₂ K hK hKL hu
    obtain ⟨L₁', L₂', hi₁, hi₂, -, -, ht₁, ht₂, hu₁, hu₂, hres'⟩ :=
      hres.exists_union_of_isClosed hM (h𝒦d K hK) hL hKL hu
    rw [hN.resolution (K ∪ L) (K ∪ L₁') (K ∪ L₂') p hu hu₁ hu₂ hres',
      hN.resolution L L₁ L₂ p hL hL₁ hL₂ hres, map_add,
      transfer hL₁ ih₁ hi₁ K hK ht₁ hu₁, transfer hL₂ ih₂ hi₂ K hK ht₂ hu₂]
  · intro L L' Q hL hL' hrem hQ ih K hK hKL hu
    have h1 := ih K hK (hKL.of_isLoopRemoval hrem)
      (hu.union_of_isLoopRemoval (h𝒦d K hK) hL' hrem)
    rcases hQ with rfl | ⟨p, rfl⟩
    · rw [hloop K L L' (h𝒦d K hK) hL hL' hKL hu hrem, hN.loop L L' hL hL' hrem, h1, map_zsmul]
    · rw [hpunc K L L' p (h𝒦d K hK) hL hL' hKL hu hrem, hN.puncture L L' p hL hL' hrem, h1,
        map_zsmul]
  · intro L hL hmon K hK hKL hu
    rw [hmono K L (h𝒦d K hK) hL hKL hu hmon, hN.monogon L hL hmon, map_zero]

/-- **The product is multiplicative on all transverse unions.**  Let `N` be a state sum on a
Hausdorff space with a closed set of marked points, for which the relations (U), (P), (M) hold
for a loop or a monogon of the second of two transverse diagrams (`hloop`, `hpunc`, `hmono`),
and let `mul` be a bilinear product on the module of states that computes `N` on the transverse
unions of two irreducible diagrams.  Then `N (K ∪ L) = mul (N K) (N L)` for all curve diagrams
`K`, `L` in transverse position whose union is a curve diagram. -/
theorem IsStateSum.mul_of_union (hM : IsClosed M) (hN : IsStateSum M N)
    (hloop : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → IsCurveDiagram M L' →
      Transverse M K L → IsCurveDiagram M (K ∪ L) → IsLoopRemoval M L L' ∅ →
      N (K ∪ L) = (-2 : ℤ) • N (K ∪ L'))
    (hpunc : ∀ (K L L' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M L →
      IsCurveDiagram M L' → Transverse M K L → IsCurveDiagram M (K ∪ L) →
      IsLoopRemoval M L L' {p} → N (K ∪ L) = (2 : ℤ) • N (K ∪ L'))
    (hmono : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → HasMonogon M L → N (K ∪ L) = 0)
    {mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M}
    (hmul : ∀ K L (hK : IsIrreducible M K) (hL : IsIrreducible M L), Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (StateModule.of M hK) (StateModule.of M hL))
    {K L : Set S} (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) (hKL : Transverse M K L)
    (hu : IsCurveDiagram M (K ∪ L)) : N (K ∪ L) = mul (N K) (N L) := by
  have hirr_image : ∀ K (g : S ≃ₜ S), (∀ x ∈ M, g x = x) → IsIrreducible M K →
      IsIrreducible M (g '' K) := by
    intro K g hg hK
    have h := IsIrreducible.image g hK
    rwa [image_eq_self_of_forall_apply_eq g hg] at h
  -- first diagram irreducible, second arbitrary
  have stepA : ∀ L, IsCurveDiagram M L → ∀ K, IsIrreducible M K → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L) := by
    refine hN.union_eq_of_forall_isIrreducible hM hloop hpunc hmono mul (IsIrreducible M)
      (fun K hK => hK.1) hirr_image ?_
    intro K L hK hL hKL hu
    rw [hN.irreducible K hK, hN.irreducible L hL]
    exact hmul K L hK hL hKL hu
  -- both arbitrary: the same step for the flipped product, with the roles exchanged
  have stepB : ∀ L, IsCurveDiagram M L → ∀ K, IsCurveDiagram M K → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul.flip (N K) (N L) := by
    refine hN.union_eq_of_forall_isIrreducible hM hloop hpunc hmono mul.flip (IsCurveDiagram M)
      (fun K hK => hK) (fun K g hg hK => hK.image_of_forall_eq g hg) ?_
    intro K L hK hL hKL hu
    have h := stepA K hK L hL (transverse_comm.mp hKL) (by rwa [Set.union_comm])
    rw [Set.union_comm] at h
    exact h
  have h := stepB K hK L hL (transverse_comm.mp hKL) (by rwa [Set.union_comm])
  rw [Set.union_comm] at h
  exact h

end MarkedSurface
