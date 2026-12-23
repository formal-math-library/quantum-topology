import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Image
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedFamilies

/-!
# Closures of immersed families on the affine Grassmannian

The rational values of an immersed family of loops have, as points of the affine Grassmannian, the
Zariski topology of their parameters. So a function that vanishes at the parameters of some values
vanishes at those of the values in the closure.

## Main results

* `SatakeTheory.MainEquivalence.apply_eq_zero_of_mem_closure`: this statement.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  {ρ : MatrixRealisation k H} {N : ℕ}

include hH P in
/-- **A function that vanishes on some values of an immersed family** vanishes on the values in
their closure. -/
theorem apply_eq_zero_of_mem_closure {v : LoopGroup k H k} {A : CommAlgCat.{u} k}
    {U : LoopGroup k H A} (h : OneLabel.HasLevel ρ N (constantLoop k H A v * U))
    [IsImmersion (windowPoint h)] {p : A} {f : A →ₐ[k] k}
    (hf : loopQuotientPoint k H (CommAlgCat.of k k) (pointsMap k H (mapCoeffAlgHom f) U) ∈
      closure {z | ∃ f' : A →ₐ[k] k, f' p = 0 ∧ loopQuotientPoint k H (CommAlgCat.of k k)
        (pointsMap k H (mapCoeffAlgHom f') U) = z}) : f p = 0 := by
  let T := closure (windowPoint h '' PrimeSpectrum.zeroLocus {p})
  let q (f : A →ₐ[k] k) : Spec (.of A) :=
    Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)
  have hq (f : A →ₐ[k] k) : q f ∈ PrimeSpectrum.zeroLocus {p} ↔ f p = 0 :=
    Set.singleton_subset_iff.trans ((IsLocalRing.mem_maximalIdeal _).trans
      (mem_nonunits_iff.trans (isUnit_iff_ne_zero.not.trans not_not)))
  have he (f : A →ₐ[k] k) : pointsMap k H (mapCoeffAlgHom f) (constantLoop k H A v * U) =
      v * pointsMap k H (mapCoeffAlgHom f) U := by
    rw [map_mul]
    exact congrArg (· * _) ((map_constantLoop k H (CommAlgCat.ofHom f) v).trans
      (constantLoop_self k H v))
  have hb (f : A →ₐ[k] k) : ρ.IsBounded N (v * pointsMap k H (mapCoeffAlgHom f) U) :=
    he f ▸ OneLabel.hasLevel_iff_isBounded.1 (h.map f)
  have hw (f : A →ₐ[k] k) : ρ.loopClosedPoint N (v * pointsMap k H (mapCoeffAlgHom f) U) =
      windowPoint h (q f) := by
    have e := (map_windowPoint h f).trans (windowPoint_eq_loopPoint (h.map f))
    rw [← he]
    exact congr($e (IsLocalRing.closedPoint k)).symm
  obtain ⟨τ, hτ, hτ'⟩ := exists_homeomorph_loopQuotient_translation k H v
  have hT := (MatrixRealisation.isClosed_image_loopClosedPoint_mem hH P ρ (N := N)
    (Z := T) isClosed_closure).preimage hτ.continuous
  obtain ⟨g, ⟨hg, hgT⟩, hgf⟩ := closure_minimal (t := τ ⁻¹' _) (fun z hz => by
    obtain ⟨f', hf', rfl⟩ := hz
    exact ⟨_, ⟨hb f', hw f' ▸ subset_closure ⟨_, (hq f').2 hf', rfl⟩⟩, (hτ' _).symm⟩) hT hf
  rw [hτ'] at hgf
  rw [(ρ.loopClosedPoint_eq_iff_class hH P hg (hb f)).2 hgf, hw] at hgT
  refine (hq f).1 ((PrimeSpectrum.isClosed_zeroLocus _).closure_subset ?_)
  exact (windowPoint h).isEmbedding.isInducing.closure_eq_preimage_closure_image _ ▸ hgT

end SatakeTheory.MainEquivalence
