/-
The bangles, bands and bracelets are bases of the skein algebra, given a state sum with its
product and the dictionary between irreducible diagrams and integer laminations.
-/
import Canon.Lemmas.MarkedSurface.Basis.Chebyshev
import Canon.Lemmas.MarkedSurface.Basis.LaminationIsotopy
import Canon.Lemmas.MarkedSurface.Basis.Unitriangular
import Canon.Lemmas.MarkedSurface.StateSum.LinearMap
import Canon.Lemmas.MarkedSurface.StateSum.Multiplicative
import Canon.Lemmas.MarkedSurface.StateSum.Ring
import Canon.Lemmas.MarkedSurface.StateSum.Span

/-!
# The three bases from a state sum

Let `(S, M)` be a Hausdorff space with a closed set of marked points, and `N` a state sum on its
curve diagrams.  This file derives the basis property of the bangles, the bands and the
bracelets from the following inputs:

* general position (`hG`): a diagram can be moved by an ambient isotopy into transverse position
  against a given diagram;
* invariance (`hR`): `N (K ∪ L) = N (K ∪ L')` for ambient isotopic `L`, `L'` both transverse to
  `K`;
* the relations (U), (P), (M) for a loop or a monogon of the second of two transverse diagrams
  (`hloop`, `hpunc`, `hmono`);
* every irreducible diagram is a bangle (`hD2L`);
* every integer lamination has a diagram of parallel copies (`hL2D`).

## Main statements

* `MarkedSurface.IsStateSum.exists_linearMap`: the state sum extends to a linear map on the
  skein algebra.
* `MarkedSurface.IsStateSum.bangle_basis`: the bangles are a basis, labelled by the integer
  laminations up to isotopy.
* `MarkedSurface.IsStateSum.bangles_bands_bracelets_basis`: the same for the three families.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- A state sum that is invariant under moving one of two transverse diagrams, and satisfies the
reduction relations in transverse unions, extends to a linear map on the skein algebra. -/
theorem IsStateSum.exists_linearMap (hM : IsClosed M) (hN : IsStateSum M N)
    (hG : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L'))
    (hR : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → AmbientIsotopic M L L' →
      Transverse M K L → Transverse M K L' → IsCurveDiagram M (K ∪ L) →
      IsCurveDiagram M (K ∪ L') → N (K ∪ L) = N (K ∪ L'))
    (hloop : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → IsCurveDiagram M L' →
      Transverse M K L → IsCurveDiagram M (K ∪ L) → IsLoopRemoval M L L' ∅ →
      N (K ∪ L) = (-2 : ℤ) • N (K ∪ L'))
    (hpunc : ∀ (K L L' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M L →
      IsCurveDiagram M L' → Transverse M K L → IsCurveDiagram M (K ∪ L) →
      IsLoopRemoval M L L' {p} → N (K ∪ L) = (2 : ℤ) • N (K ∪ L'))
    (hmono : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → HasMonogon M L → N (K ∪ L) = 0) :
    ∃ Φ : SkeinAlgebra M →ₗ[ℤ] StateModule M,
      ∀ K, IsCurveDiagram M K → Φ (SkeinAlgebra.mk M K) = N K := by
  obtain ⟨mul₀, hmul₀⟩ := hN.exists_mul_of hG hR
  obtain ⟨mul, hmul, hcomm, hassoc, hone⟩ := hN.exists_mul_comm_assoc_of hG
    (fun _ _ h => transverse_comm.mp h)
    (fun _ _ _ hK hL hJ h1 _ h3 h4 => h1.union_assoc hK hL hJ h3 h4)
    ⟨mul₀, fun _ _ hK hL hKL hu =>
      hN.mul_of_union hM hloop hpunc hmono hmul₀ hK hL hKL hu⟩
  exact hN.exists_linearMap_of_mul mul hmul hcomm hassoc hone

omit [T2Space S] in
/-- The bangles are a basis of the skein algebra, labelled by the integer laminations up to
isotopy, as soon as a state sum extends to a linear map `Φ` on the skein algebra, the classes of
the irreducible diagrams span, every irreducible diagram is a bangle, and every integer
lamination `μ` has an irreducible diagram `D μ` whose class is the bangle of `μ`, such that an
ambient isotopy between `D μ` and `D ν` gives an isotopy of the laminations. -/
theorem IsStateSum.bangle_basis (hN : IsStateSum M N)
    {Φ : SkeinAlgebra M →ₗ[ℤ] StateModule M}
    (hΦ : ∀ K, IsCurveDiagram M K → Φ (SkeinAlgebra.mk M K) = N K)
    (hspan : Submodule.span ℤ {x | ∃ K, IsIrreducible M K ∧ x = SkeinAlgebra.mk M K} = ⊤)
    (hD2L : ∀ K : Set S, IsIrreducible M K →
      ∃ μ : Set S →₀ ℕ, IsIntegerLamination M μ ∧ bangle M μ = SkeinAlgebra.mk M K)
    {D : (Set S →₀ ℕ) → Set S}
    (hD : ∀ μ, IsIntegerLamination M μ →
      IsIrreducible M (D μ) ∧ bangle M μ = SkeinAlgebra.mk M (D μ))
    (hDiso : ∀ μ ν, IsIntegerLamination M μ → IsIntegerLamination M ν →
      AmbientIsotopic M (D μ) (D ν) → LaminationIsotopic M μ ν) :
    LinearIndepOn ℤ id (bangle M '' {μ | IsIntegerLamination M μ}) ∧
      Submodule.span ℤ (bangle M '' {μ | IsIntegerLamination M μ}) = ⊤ ∧
      ∀ μ ∈ {μ | IsIntegerLamination M μ}, ∀ ν ∈ {μ | IsIntegerLamination M μ},
        (bangle M μ = bangle M ν ↔ LaminationIsotopic M μ ν) := by
  -- the value of `Φ` on a bangle
  have hΦD : ∀ μ (hμ : IsIntegerLamination M μ),
      Φ (bangle M μ) = StateModule.of M (hD μ hμ).1 := by
    intro μ hμ
    exact (congrArg Φ (hD μ hμ).2).trans
      ((hΦ _ (hD μ hμ).1.1).trans (hN.irreducible _ (hD μ hμ).1))
  have hiff : ∀ μ ∈ {μ | IsIntegerLamination M μ}, ∀ ν ∈ {μ | IsIntegerLamination M μ},
      (bangle M μ = bangle M ν ↔ LaminationIsotopic M μ ν) := by
    intro μ hμ ν hν
    refine ⟨fun h => ?_, fun h => h.bangle_eq⟩
    have h1 := congrArg Φ h
    rw [hΦD μ hμ, hΦD ν hν, StateModule.of_eq_of_iff] at h1
    exact hDiso μ ν hμ hν h1
  refine ⟨?_, ?_, hiff⟩
  · -- independence: `Φ` sends the set of bangles injectively to basis vectors
    rw [LinearIndepOn]
    have hchoose : ∀ x : ↥(bangle M '' {μ | IsIntegerLamination M μ}),
        ∃ μ, IsIntegerLamination M μ ∧ bangle M μ = (x : SkeinAlgebra M) := fun x => x.2
    choose c hc hcx using hchoose
    let κ : ↥(bangle M '' {μ | IsIntegerLamination M μ}) → IrrClass M :=
      fun x => IrrClass.mk M (hD (c x) (hc x)).1
    have hκ : Function.Injective κ := by
      intro x y hxy
      have h1 : AmbientIsotopic M (D (c x)) (D (c y)) := (IrrClass.mk_eq_mk_iff _ _).mp hxy
      have h2 := (hDiso _ _ (hc x) (hc y) h1).bangle_eq
      rw [hcx x, hcx y] at h2
      exact Subtype.ext h2
    have hcomp : (Φ ∘ fun x : ↥(bangle M '' {μ | IsIntegerLamination M μ}) =>
        id (x : SkeinAlgebra M)) = fun x => Finsupp.single (κ x) (1 : ℤ) := by
      funext x
      exact (congrArg Φ (hcx x)).symm.trans (hΦD (c x) (hc x))
    refine LinearIndependent.of_comp Φ ?_
    rw [hcomp]
    exact (Finsupp.basisSingleOne (R := ℤ)).linearIndependent.comp κ hκ
  · rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro x ⟨K, hK, rfl⟩
    obtain ⟨μ, hμ, hμK⟩ := hD2L K hK
    exact ⟨μ, hμ, hμK⟩

/-- **The bangles, the bands and the bracelets are bases**, given a state sum `N` with general
position (`hG`), invariance (`hR`), the reduction relations in transverse unions (`hloop`,
`hpunc`, `hmono`), and the dictionary between irreducible diagrams and integer laminations
(`hD2L`, `hD`, `hDiso`): each of the three families is linearly independent and spans the skein
algebra over `ℤ`, and two integer laminations label the same element exactly when they are
isotopic. -/
theorem IsStateSum.bangles_bands_bracelets_basis (hM : IsClosed M) (hN : IsStateSum M N)
    (hG : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L'))
    (hR : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → AmbientIsotopic M L L' →
      Transverse M K L → Transverse M K L' → IsCurveDiagram M (K ∪ L) →
      IsCurveDiagram M (K ∪ L') → N (K ∪ L) = N (K ∪ L'))
    (hloop : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → IsCurveDiagram M L' →
      Transverse M K L → IsCurveDiagram M (K ∪ L) → IsLoopRemoval M L L' ∅ →
      N (K ∪ L) = (-2 : ℤ) • N (K ∪ L'))
    (hpunc : ∀ (K L L' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M L →
      IsCurveDiagram M L' → Transverse M K L → IsCurveDiagram M (K ∪ L) →
      IsLoopRemoval M L L' {p} → N (K ∪ L) = (2 : ℤ) • N (K ∪ L'))
    (hmono : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → HasMonogon M L → N (K ∪ L) = 0)
    (hD2L : ∀ K : Set S, IsIrreducible M K →
      ∃ μ : Set S →₀ ℕ, IsIntegerLamination M μ ∧ bangle M μ = SkeinAlgebra.mk M K)
    {D : (Set S →₀ ℕ) → Set S}
    (hD : ∀ μ, IsIntegerLamination M μ →
      IsIrreducible M (D μ) ∧ bangle M μ = SkeinAlgebra.mk M (D μ))
    (hDiso : ∀ μ ν, IsIntegerLamination M μ → IsIntegerLamination M ν →
      AmbientIsotopic M (D μ) (D ν) → LaminationIsotopic M μ ν) :
    ∀ F ∈ ({bangle M, band M, bracelet M} : Set ((Set S →₀ ℕ) → SkeinAlgebra M)),
      LinearIndepOn ℤ id (F '' {μ | IsIntegerLamination M μ}) ∧
        Submodule.span ℤ (F '' {μ | IsIntegerLamination M μ}) = ⊤ ∧
        ∀ μ ν : Set S →₀ ℕ, IsIntegerLamination M μ → IsIntegerLamination M ν →
          (F μ = F ν ↔ LaminationIsotopic M μ ν) := by
  obtain ⟨Φ, hΦ⟩ := hN.exists_linearMap hM hG hR hloop hpunc hmono
  have hB := hN.bangle_basis hΦ (span_mk_isIrreducible hM hG) hD2L hD hDiso
  have key : ∀ G : (Set S →₀ ℕ) → SkeinAlgebra M,
      (∀ μ ν, LaminationIsotopic M μ ν → G μ = G ν) →
      (∀ μ, IsIntegerLamination M μ → G μ - bangle M μ ∈ Submodule.span ℤ
        (bangle M '' {ν | IsIntegerLamination M ν ∧ weight ν < weight μ})) →
      LinearIndepOn ℤ id (G '' {μ | IsIntegerLamination M μ}) ∧
        Submodule.span ℤ (G '' {μ | IsIntegerLamination M μ}) = ⊤ ∧
        ∀ μ ν : Set S →₀ ℕ, IsIntegerLamination M μ → IsIntegerLamination M ν →
          (G μ = G ν ↔ LaminationIsotopic M μ ν) := by
    intro G hG hGF
    obtain ⟨h1, h2, h3⟩ := unitriangular_transfer (bangle M) G {μ | IsIntegerLamination M μ}
      (LaminationIsotopic M) weight hB.1 hB.2.1 hB.2.2 (fun μ _ ν _ h => hG μ ν h)
      (fun μ hμ => hGF μ hμ)
    exact ⟨h1, h2, fun μ ν hμ hν => h3 μ hμ ν hν⟩
  intro F hF
  rcases hF with rfl | rfl | rfl
  · exact ⟨hB.1, hB.2.1, fun μ ν hμ hν => hB.2.2 μ hμ ν hν⟩
  · exact key _ (fun μ ν h => h.band_eq) fun μ hμ => band_sub_bangle_mem_span hμ
  · exact key _ (fun μ ν h => h.bracelet_eq) fun μ hμ => bracelet_sub_bangle_mem_span hμ

end MarkedSurface
