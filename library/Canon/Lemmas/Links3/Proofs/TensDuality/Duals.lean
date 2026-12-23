import Canon.BraidedDualizability.TensExistence.Proofs
import Canon.Lemmas.Links3.Proofs.TensDuality.Equivalence
import Canon.Lemmas.Links3.Proofs.TensDuality.Opposite
import Canon.Lemmas.PrTensor.ReverseMonoidal
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorDuality
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.Flip
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.RestrictedComposites

/-!
# Duals of tensor categories

Let `C` and `D` be tensor categories in the presentable setting. An evaluation and a coevaluation
given over the factors are bimodule categories between `C` and the monoidal opposite of `D`, and
their zigzag identities say that these are mutually inverse. So they exist exactly when `C` and
the opposite of `D` are equivalent in the Morita category, that is, when `C` and `D` are dual.

* `Published3.Links.TensDuals.exists_tensorCatDuality_iff_exists_inverse`: dualities over the
  factors are mutually inverse bimodule categories.
* `Published3.Links.TensDuals.exists_tensorCatDuality_iff`: a tensor category has a duality over the
  factors with a given dual exactly when the two are dual.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability BraidedDualizability.TensBridge
open Canon.Bridge.PrTensorCells

namespace Published3.Links.TensDuals

universe v u

variable {k : Type u} [Field k]

/-- Two tensor categories have isomorphic labels exactly when some bimodule categories between them
are mutually inverse. -/
theorem nonempty_iso_iff_exists_inverse {H : Type v} [Category.{v} H] [MonoidalCategory H]
    (L : LabelData k H) (C D : TensCat k) :
    Nonempty (L.obj C ≅ L.obj D) ↔ ∃ (M : BimodCatB C D) (N : BimodCatB D C),
      Nonempty (BimodCatB.Composite M N (BimodCatB.regular C)) ∧
        Nonempty (BimodCatB.Composite N M (BimodCatB.regular D)) := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨M, hM⟩ := L.hom_surjective φ.hom
    obtain ⟨N, hN⟩ := L.hom_surjective φ.inv
    have key {A B : TensCat k} {R : BimodCatB A B} {S : BimodCatB B A}
        (h : L.hom R ≫ L.hom S = 𝟙 _) :
        Nonempty (BimodCatB.Composite R S (BimodCatB.regular A)) := by
      obtain ⟨Q, ⟨c⟩⟩ := exists_bimodComposite R S
      obtain ⟨e⟩ := (L.hom_eq_iff (BimodCatB.regular A) Q).1
        (by rw [L.hom_regular, ← h, L.hom_composite c])
      exact RigidField.nonempty_composite_of_equivalence c e
    exact ⟨M, N, key (by rw [hM, hN, φ.hom_inv_id]), key (by rw [hM, hN, φ.inv_hom_id])⟩
  · rintro ⟨M, N, ⟨c⟩, ⟨c'⟩⟩
    exact ⟨⟨L.hom M, L.hom N, by rw [← L.hom_composite c, L.hom_regular],
      by rw [← L.hom_composite c', L.hom_regular]⟩⟩

/-- Dualities over the factors are mutually inverse bimodule categories. -/
theorem exists_tensorCatDuality_iff_exists_inverse (C D : TensCat k) :
    (∃ X : Canon.TensorCatDuality (tens C), X.dual = tens D) ↔
      ∃ (M : BimodCatB C (tensBack (tens D).mop)) (N : BimodCatB (tensBack (tens D).mop) C),
        Nonempty (BimodCatB.Composite M N (BimodCatB.regular C)) ∧
          Nonempty (BimodCatB.Composite N M (BimodCatB.regular (tensBack (tens D).mop))) := by
  constructor
  · rintro ⟨⟨dual, P, π, P', π', ev, coev, M, N, hev, hcoev, ⟨T, hT⟩, ⟨T', hT'⟩⟩, hX⟩
    obtain rfl : dual = tens D := hX
    exact ⟨bimodBack M, bimodBack N, ⟨bimodCompositeBack T hT⟩, ⟨bimodCompositeBack T' hT'⟩⟩
  · rintro ⟨M, N, ⟨c⟩, ⟨c'⟩⟩
    obtain ⟨P, ⟨π⟩⟩ := Canon.TensorCat.exists_product (tens C) (tens D)
    obtain ⟨P', ⟨π'⟩⟩ := Canon.TensorCat.exists_product (tens D) (tens C)
    obtain ⟨ev, ⟨hev⟩⟩ := π.exists_leftFlip (bimod M)
    obtain ⟨coev, ⟨hcoev⟩⟩ := π'.exists_rightFlip (bimod N)
    exact ⟨⟨tens D, P, π, P', π', ev, coev, bimod M, bimod N, hev, hcoev,
      ⟨bimodComposite c, isBalancedDeligneKellyProduct_bimodComposite c⟩,
      ⟨bimodComposite c', isBalancedDeligneKellyProduct_bimodComposite c'⟩⟩, rfl⟩

/-- The two versions of the multiplication opposite have isomorphic labels. -/
theorem nonempty_iso_mulOpposite {H : Type v} [Category.{v} H] [MonoidalCategory H]
    (L : LabelData k H) (D : TensCat k) :
    Nonempty (L.obj D.mulOpposite ≅ L.obj (tensBack (tens D).mop)) := by
  let e : D.mulOpposite.carrier ≌ (tensBack (tens D).mop).carrier :=
    MonoidalOpposite.mopEquiv D.carrier
  have : e.functor.Monoidal := PrTensorLemmas.mopFunctorMonoidal D.carrier
  exact nonempty_iso_obj L e ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩

/-- A tensor category has a duality over the factors with a given dual exactly when the two are
dual. -/
theorem exists_tensorCatDuality_iff (C D : TensCat k) :
    (∃ X : Canon.TensorCatDuality (tens C), X.dual = tens D) ↔ Nonempty (TensDuality C D) := by
  obtain ⟨_, _, ⟨P⟩⟩ := (exists_tens_and_isKDualizable_one_proved k).1
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨L⟩ := exists_labelData P
  obtain ⟨φ⟩ := nonempty_iso_mulOpposite L D
  rw [exists_tensorCatDuality_iff_exists_inverse, ← nonempty_iso_iff_exists_inverse L,
    nonempty_tensDuality_iff_nonempty_iso L]
  exact ⟨fun ⟨ψ⟩ => ⟨ψ ≪≫ φ.symm⟩, fun ⟨ψ⟩ => ⟨ψ ≪≫ φ⟩⟩

end Published3.Links.TensDuals
