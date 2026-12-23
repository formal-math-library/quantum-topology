import Canon.MicrolocalSheaf.HamiltonianIsotopy
import Canon.Lemmas.MicrolocalSheaf.CotangentModelSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Elementary properties of homogeneous Hamiltonian isotopies

Injectivity, homogeneity of the generating function, the conicity of the lifted graph, and how
the conditions read on `E × E*` when the manifold is a normed space `E`.
-/

open Set Bundle Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At the image of `p`, the generating function is the pairing of the image covector with the
velocity of the base point of the trajectory of `p`. -/
theorem generatingHamiltonian_apply_of_injOn
    {Φ : ℝ → Manifold.CotangentBundle I M → Manifold.CotangentBundle I M} {t : ℝ}
    {p : Manifold.CotangentBundle I M} (hinj : InjOn (Φ t) (puncturedCotangent I))
    (hp : p ∈ puncturedCotangent I) :
    generatingHamiltonian I Φ t (Φ t p) =
      ((Φ t p).2 : E →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ) I (fun s => (Φ s p).proj) t (1 : ℝ)) := by
  have : Nonempty (Manifold.CotangentBundle I M) := ⟨p⟩
  have h : invFunOn (Φ t) (puncturedCotangent I) (Φ t p) = p :=
    hinj (invFunOn_mem ⟨p, hp, rfl⟩) hp (invFunOn_eq ⟨p, hp, rfl⟩)
  exact congrArg (fun r => ((Φ t p).2 : E →L[ℝ] ℝ)
    (mfderiv 𝓘(ℝ, ℝ) I (fun s => (Φ s r).proj) t (1 : ℝ))) h

variable [IsManifold I ∞ M] {J : Set ℝ}
  {Φ : ℝ → Manifold.CotangentBundle I M → Manifold.CotangentBundle I M}

omit [IsManifold I ∞ M] in
/-- A positive multiple of a nonzero covector is nonzero. -/
theorem smul_mem_puncturedCotangent {r : ℝ} (hr : 0 < r) {p : Manifold.CotangentBundle I M}
    (hp : p ∈ puncturedCotangent I) :
    (⟨p.proj, r • p.2⟩ : Manifold.CotangentBundle I M) ∈ puncturedCotangent I :=
  smul_ne_zero hr.ne' hp

namespace IsHomogeneousHamiltonianIsotopy

/-- An isotopy is injective on the punctured bundle at each time. -/
theorem injOn (h : IsHomogeneousHamiltonianIsotopy I J Φ) {t : ℝ} (ht : t ∈ J) :
    InjOn (Φ t) (puncturedCotangent I) := by
  obtain ⟨Ψ, _, hΨ, _⟩ := h.exists_inverse t ht
  exact hΨ.1.injOn

/-- An isotopy is onto the punctured bundle at each time. -/
theorem surjOn (h : IsHomogeneousHamiltonianIsotopy I J Φ) {t : ℝ} (ht : t ∈ J) :
    SurjOn (Φ t) (puncturedCotangent I) (puncturedCotangent I) := by
  obtain ⟨Ψ, hm, hΨ, _⟩ := h.exists_inverse t ht
  exact hΨ.2.surjOn hm

/-- The generating function is homogeneous of degree one at interior times. -/
theorem generatingHamiltonian_smul (h : IsHomogeneousHamiltonianIsotopy I J Φ) {t : ℝ}
    (ht : J ∈ 𝓝 t) {r : ℝ} (hr : 0 < r) {q : Manifold.CotangentBundle I M}
    (hq : q ∈ puncturedCotangent I) :
    generatingHamiltonian I Φ t ⟨q.proj, r • q.2⟩ = r * generatingHamiltonian I Φ t q := by
  have ht' : t ∈ J := mem_of_mem_nhds ht
  obtain ⟨p, hp, rfl⟩ := h.surjOn ht' hq
  have hrp := smul_mem_puncturedCotangent hr hp
  rw [← h.homogeneous t ht' r hr p hp, generatingHamiltonian_apply_of_injOn (h.injOn ht') hrp,
    generatingHamiltonian_apply_of_injOn (h.injOn ht') hp]
  have he : (fun s => (Φ s ⟨p.proj, r • p.2⟩).proj) =ᶠ[𝓝 t] fun s => (Φ s p).proj := by
    filter_upwards [ht] with s hs using by rw [h.homogeneous s hs r hr p hp]
  rw [he.mfderiv_eq, h.homogeneous t ht' r hr p hp]
  rfl

end IsHomogeneousHamiltonianIsotopy

end General

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E}

/-- Preservation of the Liouville form, read on `E × E*`. -/
theorem preservesLiouvilleAt_iff_of_hasFDerivAt
    {F : Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E}
    {p : Manifold.CotangentBundle 𝓘(ℝ, E) E} {D : E × (E →L[ℝ] ℝ) →L[ℝ] E}
    (h : HasFDerivAt (fun z => (F (ofPair z)).proj) D (toPair p)) :
    PreservesLiouvilleAt 𝓘(ℝ, E) F p ↔
      ∀ v, ((F p).2 : E →L[ℝ] ℝ) (D v) = (p.2 : E →L[ℝ] ℝ) v.1 := by
  rw [PreservesLiouvilleAt, mfderiv_of_hasFDerivAt h, mfderiv_of_hasFDerivAt
    (D := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) hasFDerivAt_fst]
  exact ContinuousLinearMap.ext_iff

/-- The generating function, read on `E × E*`. -/
theorem generatingHamiltonian_eq_of_hasDerivAt {t : ℝ}
    {p : Manifold.CotangentBundle 𝓘(ℝ, E) E} (hinj : InjOn (Φ t) (puncturedCotangent 𝓘(ℝ, E)))
    (hp : p ∈ puncturedCotangent 𝓘(ℝ, E)) {w : E} (h : HasDerivAt (fun s => (Φ s p).proj) w t) :
    generatingHamiltonian 𝓘(ℝ, E) Φ t (Φ t p) = ((Φ t p).2 : E →L[ℝ] ℝ) w := by
  rw [generatingHamiltonian_apply_of_injOn hinj hp, mfderiv_eq_fderiv]
  exact congrArg _ h.deriv

/-- A family of self-maps of `E × E*` gives a homogeneous Hamiltonian isotopy of `Ṫ*E` when it is
smooth, starts at the identity, is bijective with smooth inverse, is positively homogeneous and
preserves the form `ξ dx`, all away from `ξ = 0`. -/
theorem isHomogeneousHamiltonianIsotopy_ofPair {J : Set ℝ} (h0 : (0 : ℝ) ∈ J)
    (hJ : J.OrdConnected)
    {F G : ℝ → E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)}
    (hsmooth : ContDiffOn ℝ ∞ (fun q : ℝ × (E × (E →L[ℝ] ℝ)) => F q.1 q.2) {q | q.2.2 ≠ 0})
    (hzero : ∀ z, z.2 ≠ 0 → F 0 z = z)
    (hF : ∀ t z, z.2 ≠ 0 → (F t z).2 ≠ 0) (hG : ∀ t z, z.2 ≠ 0 → (G t z).2 ≠ 0)
    (hGsmooth : ∀ t, ContDiffOn ℝ ∞ (G t) {z | z.2 ≠ 0})
    (hGF : ∀ t z, z.2 ≠ 0 → G t (F t z) = z) (hFG : ∀ t z, z.2 ≠ 0 → F t (G t z) = z)
    (hhom : ∀ t z, z.2 ≠ 0 → ∀ r : ℝ, 0 < r →
      F t (z.1, r • z.2) = ((F t z).1, r • (F t z).2))
    (hliou : ∀ t z, z.2 ≠ 0 → ∃ D : E × (E →L[ℝ] ℝ) →L[ℝ] E,
      HasFDerivAt (fun z => (F t z).1) D z ∧ ∀ v, (F t z).2 (D v) = z.2 v.1) :
    IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J fun t p => ofPair (F t (toPair p)) where
  zero_mem := h0
  ordConnected := hJ
  contMDiffOn := (contMDiffOn_family_of_contDiffOn hsmooth (fun _ _ => rfl)).mono fun _ hz => hz.2
  apply_zero p hp := by
    rw [hzero (toPair p) hp]
  mapsTo t _ p hp := hF t _ hp
  exists_inverse t _ := ⟨fun p => ofPair (G t (toPair p)), fun p hp => hG t _ hp,
    ⟨fun p hp => show ofPair (G t (toPair (ofPair (F t (toPair p))))) = p by
        rw [show toPair (ofPair (F t (toPair p))) = F t (toPair p) from rfl, hGF t (toPair p) hp],
      fun p hp => show ofPair (F t (toPair (ofPair (G t (toPair p))))) = p by
        rw [show toPair (ofPair (G t (toPair p))) = G t (toPair p) from rfl, hFG t (toPair p) hp]⟩,
    contMDiffOn_of_contDiffOn (hGsmooth t)⟩
  homogeneous t _ r hr p hp := congrArg ofPair (hhom t (toPair p) hp r hr)
  preservesLiouville t _ p hp := by
    obtain ⟨D, hD, h⟩ := hliou t (toPair p) hp
    exact (preservesLiouvilleAt_iff_of_hasFDerivAt (by exact hD)).2 h

/-- An isotopy of `Ṫ*E` with open set of times is given by a smooth map on `J × (E × (E* ∖ 0))`. -/
theorem IsHomogeneousHamiltonianIsotopy.contDiffOn_toPair {J : Set ℝ}
    (h : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (E × (E →L[ℝ] ℝ)) => toPair (Φ q.1 (ofPair q.2)))
      (J ×ˢ {z | z.2 ≠ 0}) :=
  contDiffOn_of_contMDiffOn_family h.contMDiffOn

/-- The inverse at a given time is given by a smooth map on `E × (E* ∖ 0)`. -/
theorem IsHomogeneousHamiltonianIsotopy.exists_contDiffOn_inverse {J : Set ℝ}
    (h : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {t : ℝ} (ht : t ∈ J) :
    ∃ G : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ), ContDiffOn ℝ ∞ G {z | z.2 ≠ 0} ∧
      (∀ z, z.2 ≠ 0 → (G z).2 ≠ 0) ∧
      (∀ z, z.2 ≠ 0 → G (toPair (Φ t (ofPair z))) = z) ∧
      ∀ z, z.2 ≠ 0 → toPair (Φ t (ofPair (G z))) = z := by
  obtain ⟨Ψ, hm, hΨ, hs⟩ := h.exists_inverse t ht
  refine ⟨fun z => toPair (Ψ (ofPair z)), ?_, fun z hz => hm (x := ofPair z) hz,
    fun z hz => congrArg toPair (hΨ.1 (x := ofPair z) hz),
    fun z hz => congrArg toPair (hΨ.2 (x := ofPair z) hz)⟩
  have h' := contDiffOn_of_contMDiffOn_family
    (Φ := fun (_ : ℝ) p => Ψ p) (hs.comp contMDiffOn_snd
      (s := univ ×ˢ puncturedCotangent 𝓘(ℝ, E)) fun _ h => h.2)
  exact h'.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
    fun _ hz => ⟨trivial, hz⟩

end Model

end MicrolocalSheaf
