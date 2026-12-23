/-
Ample generators are roots of determinant bundles.
-/
import Canon.Lemmas.Supplements.BasicLineBundle.LineExponent
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.ExternalProduct
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.GroupIsomorphism
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleFactor

/-!
# Ample generators are roots of determinant bundles

On the stack of bundles of a simple simply connected group on a curve there is only one ample
generator of the group of line bundles, up to isomorphism: the root of determinant bundles.

## Main results

* `Supplements.nonempty_iso_of_sections_ne_bot`: a generator with sections is isomorphic to the
  root.
* `Supplements.nonempty_iso_of_isDeterminantRoot`: an ample generator is isomorphic to the root.
* `Supplements.isAmpleGenerator_of_isProductOfAmpleGenerators`: for a simple group, products of
  ample generators are ample generators.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open ClassicalLanglands StackVerlinde StackVerlinde.Bridge
open HopfAlgebra.CellDatum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Supplements

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver in
/-- For a group with simple Lie algebra a product of ample generators is an ample generator. -/
theorem isAmpleGenerator_of_isProductOfAmpleGenerators {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hA : LieAlgebra.IsSimple k (PointDerivation k A)) {C : Over (Spec (CommRingCat.of k))}
    {L : StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))))}
    (hL : IsProductOfAmpleGenerators L) : IsAmpleGenerator Bun.IsSemistable L := by
  obtain ⟨r, S, _, _, _, p, _, N, ⟨hp⟩, hS, ⟨e⟩⟩ := hL
  obtain ⟨rfl, h⟩ := eq_one_and_isIso_of_isSimple hA (fun i => (hS i).2.1) hp
  have := h 0
  exact (hS 0).2.2.of_iso_pullbackAlong (p 0)
    (e ≪≫ (nonempty_externalProduct_iso p (hS 0).2.2.1).some)

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
  {M L : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
  [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
  [Module.Finite ℤ X]

/-- **The positive generator of the group of line bundles is a root of determinant bundles**: if
some positive power of a root of determinant bundles has a non-zero section, then every generator of
which a positive power has one is isomorphic to it. -/
theorem nonempty_iso_of_sections_ne_bot
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {I : Type} [Fintype I] [DecidableEq I] {A : LieAlgebra.AffineDatum I (PointDerivation ℂ H)}
    (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)
    (hL : FurtherNotions.IsDeterminantRoot Z A.form L) {l : ℕ} (hl : 0 < l)
    (hs : (L.tensorPow l).sections ≠ ⊥) (hM : M.IsLineBundle)
    (hgen : ∃ m : ℕ, Nonempty (L ≅ M.tensorPow m) ∨
      Nonempty (L.tensor (M.tensorPow m) ≅ M.tensorPow 0))
    {m : ℕ} (hm : 0 < m) (hms : (M.tensorPow m).sections ≠ ⊥) : Nonempty (M ≅ L) := by
  have : Algebra.FinitePresentation ℂ H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt Z
  obtain ⟨C, L₀, l₀, hC, hL₀, hl₀, hLC⟩ := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨E, -⟩ := exists_disc ht hC
  obtain ⟨i, hi⟩ := exists_long_root (D := D)
  obtain ⟨N⟩ := D.nonempty_vacuumModule (hκ := A.form_inv) (hκs := A.form_symm) hA rfl 1
  obtain ⟨τ, e, h⟩ := WordCocycle.exists_isFrame (D := D) (C := C) hM
  obtain ⟨τ', e', h'⟩ := WordCocycle.exists_isFrame (D := D) (C := C) hL.1
  obtain ⟨n, hn⟩ := τ.exists_hasExponent E i
  obtain ⟨n', hn', hτ'⟩ := h'.hasExponent hD hA hL hL₀ hl₀ hLC E hi
  have hMn : HasLineExponent D E i M n := ⟨τ, e, h, hn⟩
  have hLn : HasLineExponent D E i L n' := ⟨τ', e', h', hτ'⟩
  have h1 : 0 ≤ n := (mul_nonneg_iff_of_pos_left (Int.natCast_pos.2 hm)).1
    ((hMn.tensorPow m).nonneg hD (hM.tensorPow m) hms)
  have h2 : 0 ≤ n' := (mul_nonneg_iff_of_pos_left (Int.natCast_pos.2 hl)).1
    ((hLn.tensorPow l).nonneg hD (hL.1.tensorPow l) hs)
  obtain rfl : n' = 1 := hn'.resolve_right (by omega)
  -- `L` is a power of `M`, so `M` has the exponent `1` too
  obtain rfl : n = 1 := by
    obtain ⟨j, hj | hj⟩ := hgen
    · exact Int.eq_one_of_mul_eq_one_left h1 (hLn.eq_of_iso (hMn.tensorPow j) hj.some).symm
    · have h3 := (hLn.tensor (hMn.tensorPow j)).eq_of_iso (hMn.tensorPow 0) hj.some
      have h4 := mul_nonneg (Int.natCast_nonneg j) h1
      omega
  have h3 := h.nonempty_iso hD hM hL.1 h' E (n := 1) fun hw => by
    simpa using hn.unit_zpow hD one_ne_zero (fun h => by simpa [h] using A.form_E_F) N hi hτ' hw
  rwa [← hM.class_eq_iff (hL.1.tensorPow 1), hL.1.class_tensorPow, pow_one, hM.class_eq_iff] at h3

/-- **An ample generator is a root of determinant bundles**: if some positive power of a root of
determinant bundles has a non-zero section, then every ample generator is isomorphic to it. -/
theorem nonempty_iso_of_isDeterminantRoot
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {I : Type} [Fintype I] [DecidableEq I] {A : LieAlgebra.AffineDatum I (PointDerivation ℂ H)}
    (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)
    (hL : FurtherNotions.IsDeterminantRoot Z A.form L) {l : ℕ} (hl : 0 < l)
    (hs : (L.tensorPow l).sections ≠ ⊥) {P : ObjectProperty (Bun Z _)}
    (hM : IsAmpleGenerator P M) : Nonempty (M ≅ L) := by
  obtain ⟨hM, hgen, -, -, -, m, -, -, hm, hms, -⟩ := hM
  exact nonempty_iso_of_sections_ne_bot hD hA hL hl hs hM (hgen L hL.1) hm hms

end Supplements
