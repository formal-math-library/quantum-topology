/-
The spherical cover of a fusion category is a fusion category; its simple objects and its rank.
-/
import Canon.Lemmas.SphericalCover.Additive
import Canon.Lemmas.SphericalCover.Frame
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# The spherical cover of a fusion category is a fusion category

Let `C` be a fusion category over an algebraically closed field `k` in which `2` is invertible.
No pivotal structure on `C` is assumed.

* `TensorCat.SphericalCover.exists_isNormalizedFrame_out`: the representatives of the classes
  of simple objects carry two-sided duals for which the two dimensions of each are equal: a
  normalised frame.
* `TensorCat.SphericalCover.isFusion`: the spherical cover `TensorCat.SphericalCover C` is a
  fusion category. It is pivotal and spherical by construction.
* `TensorCat.SphericalCover.exists_simple_signObj`: its simple objects are the simple objects
  of `C`, each with the two structures of `TensorCat.SphericalCover.signObj`.
* `TensorCat.SphericalCover.rank_eq_two_mul`: its rank is twice that of `C`.

The spherical cover plays the part of the pivotalization of Etingof, Nikshych and Ostrik
(*On fusion categories*, Remark 3.1): an object with an isomorphism to its double dual there is
an object with a two-sided dual here.

Nothing here uses the global dimension, so that the tests of the global dimension can build on
this file; the global dimension of the cover is in `Canon/Lemmas/SphericalCover/Fusion.lean`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe w v u

namespace TensorCat

namespace SphericalCover

section Normalize

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} {X Y : I → C} [p : ∀ i, ExactPairing (X i) (Y i)]
  [q : ∀ i, ExactPairing (Y i) (X i)]

/-- Over an algebraically closed field, the second pairings of a frame with split duals, split
unit and nonzero dimensions can be rescaled so that the frame becomes normalised. -/
theorem exists_isNormalizedFrame_rescale (hX : SquaredNorm.IsFrame k X)
    (hY : ∀ i, SquaredNorm.IsSplit k (Y i)) (h1 : SquaredNorm.IsSplit k (𝟙_ C))
    (hr : ∀ i, rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)
    (hl : ∀ i, leftTrace (X i) (Y i) (𝟙 (X i)) ≠ 0) :
    ∃ (c : I → k) (hc : ∀ i, c i ≠ 0) (d : I → k),
      @SquaredNorm.IsNormalizedFrame k _ C _ _ _ _ I X Y p
        (fun i => SquaredNorm.rescale (c i) (hc i) (Y i) (X i)) d := by
  have hdp : ∀ i, SquaredNorm.coeff k (rightTrace (X i) (Y i) (𝟙 (X i))) ≠ 0 := fun i h0 =>
    hr i ((h1.coeff_eq_zero_iff _).mp h0)
  have hdm : ∀ i, SquaredNorm.coeff k (leftTrace (X i) (Y i) (𝟙 (X i))) ≠ 0 := fun i h0 =>
    hl i ((h1.coeff_eq_zero_iff _).mp h0)
  have hsq : ∀ i, ∃ c : k, c ^ 2 = SquaredNorm.coeff k (leftTrace (X i) (Y i) (𝟙 (X i))) /
      SquaredNorm.coeff k (rightTrace (X i) (Y i) (𝟙 (X i))) := fun i =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose c hc using hsq
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h0
    have := hc i
    rw [h0, zero_pow (by norm_num)] at this
    exact div_ne_zero (hdm i) (hdp i) this.symm
  refine ⟨c, hc0, fun i => c i * SquaredNorm.coeff k (rightTrace (X i) (Y i) (𝟙 (X i))), ?_⟩
  refine @SquaredNorm.IsNormalizedFrame.mk k _ C _ _ _ _ I X Y p
    (fun i => SquaredNorm.rescale (c i) (hc0 i) (Y i) (X i)) _ hX hY h1 ?_ ?_ ?_
  · intro i
    rw [SquaredNorm.rightTrace_rescale, mul_smul, ← h1.eq_smul]
  · intro i
    rw [SquaredNorm.leftTrace_rescale]
    conv_lhs => rw [h1.eq_smul (leftTrace (X i) (Y i) (𝟙 (X i))), smul_smul]
    congr 1
    have h2 := hc i
    have h3 := hdp i
    have h4 := hc0 i
    rw [eq_div_iff h3] at h2
    field_simp
    rw [← h2]
  · intro i
    exact mul_ne_zero (hc0 i) (hdp i)

end Normalize

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]

/-- **A normalised frame of a fusion category.** In a fusion category over an algebraically
closed field, the representatives of the classes of simple objects, with their right duals,
carry second pairings for which they form a normalised frame. -/
theorem exists_isNormalizedFrame_out :
    ∃ (q : ∀ a : SimpleClass C, ExactPairing (a.outᘁ : C) a.out) (d : SimpleClass C → k),
      @SquaredNorm.IsNormalizedFrame k _ C _ _ _ _ (SimpleClass C) (fun a => a.out)
        (fun a => (a.outᘁ : C)) (fun _ => inferInstance) q d := by
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    (isSplit_of_simple k X).exists_smul f
  have hX : SquaredNorm.IsFrame k (fun a : SimpleClass C => a.out) := by
    refine ⟨fun a => isSplit_of_simple k a.out, fun a b hab f => ?_⟩
    let _ := IsLocallyFinite.toAbelian k C
    exact (SimpleClass.homOrthogonal_out.eq_zero hab f)
  have hY : ∀ a : SimpleClass C, SquaredNorm.IsSplit k (a.outᘁ : C) := fun a =>
    have : Simple (a.outᘁ : C) := IsMultitensor.simple_of_exactPairing k a.out (a.outᘁ : C)
    isSplit_of_simple k (a.outᘁ : C)
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  have hr : ∀ a : SimpleClass C, @rightTrace C _ _ a.out (a.outᘁ : C) _
      (exactPairingCongrRight (ψ a)) (𝟙 a.out) ≠ 0 := fun a =>
    @rightTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit a.out (a.outᘁ : C) _ _
      (exactPairingCongrRight (ψ a))
  have hl : ∀ a : SimpleClass C, @leftTrace C _ _ a.out (a.outᘁ : C) _
      (exactPairingCongrRight (ψ a)) (𝟙 a.out) ≠ 0 := fun a =>
    @leftTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit a.out (a.outᘁ : C) _ _
      (exactPairingCongrRight (ψ a))
  obtain ⟨c, hc, d, hN⟩ := @exists_isNormalizedFrame_rescale k _ _ C _ _ _ _ _ _ (SimpleClass C)
    (fun a => a.out) (fun a => (a.outᘁ : C)) (fun _ => inferInstance)
    (fun a => exactPairingCongrRight (ψ a)) hX hY h1 hr hl
  exact ⟨_, d, hN⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
include k in
/-- In a fusion category every object decomposes into representatives of the classes of simple
objects, grouped by the class. -/
theorem nonempty_decomp_out [Fintype (SimpleClass C)] (V : C) :
    Nonempty (SquaredNorm.Decomp (fun a : SimpleClass C => a.out) V) := by
  classical
  exact (nonempty_decomposition_out k V).elim fun D =>
    SquaredNorm.Decomp.nonempty_of_decomposition D

/-- **The spherical cover of a fusion category is a fusion category.** Let `C` be a fusion
category over an algebraically closed field in which `2` is invertible. Then its spherical
cover is a fusion category. -/
theorem isFusion (h2 : (2 : k) ≠ 0) : IsFusion k (SphericalCover C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨q, d, hN⟩ := exists_isNormalizedFrame_out k (C := C)
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete (SphericalCover C) := isIdempotentComplete
  have : HasFiniteBiproducts (SphericalCover C) := hasFiniteBiproducts k
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ (SphericalCover C)))) :=
    algebraMap_end_bijective (𝟙_ (SphericalCover C)) (IsTensor.unit_end (k := k) (C := C))
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => exists_regular hN (nonempty_decomp_out k) h2
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    (finite_hom fun V W => IsLocallyFinite.finite_hom V W) (signObj hN)
    (exists_signObj_hom_ne_zero hN (nonempty_decomp_out k) h2)
    ⟨inferInstance⟩ inferInstance inferInstance hunit

/-- **The simple objects of the spherical cover.** Let `C` be a fusion category over an
algebraically closed field in which `2` is invertible. For some normalised frame on the
representatives of the classes of simple objects of `C`, the objects of
`TensorCat.SphericalCover.signObj`, a representative with one of its two structures, are simple
objects of the spherical cover, and every simple object of the cover is isomorphic to one of
them. -/
theorem exists_simple_signObj (h2 : (2 : k) ≠ 0) :
    ∃ (q : ∀ a : SimpleClass C, ExactPairing (a.outᘁ : C) a.out) (d : SimpleClass C → k)
      (hN : @SquaredNorm.IsNormalizedFrame k _ C _ _ _ _ (SimpleClass C) (fun a => a.out)
        (fun a => (a.outᘁ : C)) (fun _ => inferInstance) q d),
      (∀ t, Simple (signObj hN t)) ∧
        ∀ A : SphericalCover C, Simple A → ∃ t, Nonempty (A ≅ signObj hN t) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨q, d, hN⟩ := exists_isNormalizedFrame_out k (C := C)
  have hP : IsFusion k (SphericalCover C) := isFusion k h2
  have hsimple : ∀ t, Simple (signObj hN t) := fun t =>
    (IsSemisimple.isSemisimpleObject (signObj hN t)).simple_of_bijective k
      (algebraMap_end_frameObj_bijective hN t.1 _ _)
  refine ⟨q, d, hN, hsimple, fun A hA => ?_⟩
  obtain ⟨t, f, hf⟩ := exists_signObj_hom_ne_zero hN (nonempty_decomp_out k) h2 A
    (id_nonzero A)
  have := SemisimpleAbelian.isIso_of_simple_of_isLocallyFinite k (hsimple t) hA f hf
  exact ⟨t, ⟨(asIso f).symm⟩⟩

/-- **The rank of the spherical cover.** Let `C` be a fusion category over an algebraically
closed field in which `2` is invertible. The spherical cover has twice as many classes of
simple objects as `C`: every simple object of `C` carries exactly two structures. -/
theorem rank_eq_two_mul (h2 : (2 : k) ≠ 0) : rank (SphericalCover C) = 2 * rank C := by
  obtain ⟨q, d, hN, hsimple, hsurj⟩ := exists_simple_signObj k h2 (C := C)
  unfold rank
  rw [SimpleClass.card_eq_of_complete (signObj hN) (signObj_injective hN h2) hsurj,
    Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

end Fusion

end SphericalCover

end TensorCat
