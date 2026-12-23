import Canon.Lemmas.PerronFrobenius.EigenFunctional
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.ZPlusRing.Basic

/-!
# Uniqueness of the Frobenius–Perron dimension among eigenfunctions

Let `C` be a fusion category and `G` an object whose tensor powers contain every simple object.
A real function `ρ` on the objects of `C` that is invariant under isomorphism, additive on short
exact sequences, non-negative on simple objects and is multiplied by a number `lam` under
`- ⊗ G` is the Frobenius–Perron dimension up to the factor `ρ (𝟙_ C)`:
`ρ X = ρ (𝟙_ C) * FPdim X`.

The statement is the uniqueness half of the Frobenius–Perron theorem for the transpose of the
fusion matrix of `G`; the proof passes to the Grothendieck ring and applies
`ZPlusRingB.eq_mul_FPdim_of_map_mul_right`.

## Main results

* `TensorCat.GrothendieckRing.exists_addMonoidHom_of_map_shortExact`: a function on the objects
  of a multitensor category that is additive on short exact sequences induces an additive map
  on the Grothendieck ring.
* `TensorCat.GrothendieckRing.repr_mk_ne_zero_of_hom_ne_zero`: a simple object with a non-zero
  morphism to `Y` occurs in the class of `Y`.
* `TensorCat.FrobeniusPerron.eq_mul_FPdim_of_map_tensor_right`: the uniqueness statement, with
  the variant `eq_mul_FPdim_of_map_biprod` for functions that are additive on binary direct
  sums.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

namespace GrothendieckRing

section Lift

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

include k

/-- In a multitensor category, a function on objects that is invariant under isomorphism and
additive on short exact sequences induces an additive map on the Grothendieck ring: the tensor
product with an object on either side is exact. -/
theorem exists_addMonoidHom_of_map_shortExact {A : Type*} [AddCommGroup A] (φ : C → A)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃) :
    ∃ m : GrothendieckRing C →+ A, ∀ X : C, m (mk X) = φ X := by
  let := IsLocallyFinite.toAbelian k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  refine exists_addMonoidHom_of_shortExact φ hiso ?_
  intro S hS U V
  have h1 : PreservesFiniteLimits (tensorLeft U) := by
    have : PreservesLimitsOfSize.{0, 0} (tensorLeft U) :=
      (tensorLeftAdjunction U (Uᘁ)).rightAdjoint_preservesLimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h2 : PreservesFiniteColimits (tensorLeft U) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorLeft U) :=
      (tensorLeftAdjunction (ᘁU) U).leftAdjoint_preservesColimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h3 : PreservesFiniteLimits (tensorRight V) := by
    have : PreservesLimitsOfSize.{0, 0} (tensorRight V) :=
      (tensorRightAdjunction (ᘁV) V).rightAdjoint_preservesLimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h4 : PreservesFiniteColimits (tensorRight V) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight V) :=
      (tensorRightAdjunction V (Vᘁ)).leftAdjoint_preservesColimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h5 : PreservesFiniteLimits (tensorLeft U ⋙ tensorRight V) :=
    comp_preservesFiniteLimits _ _
  have h6 : PreservesFiniteColimits (tensorLeft U ⋙ tensorRight V) :=
    comp_preservesFiniteColimits _ _
  exact hadd _ (hS.map_of_exact (tensorLeft U ⋙ tensorRight V))

end Lift

section Coordinates

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k

/-- In a semisimple multitensor category, let `b` be a basis of the Grothendieck ring formed by
the classes of the chosen simple objects. If the simple object of the class `a` has a non-zero
morphism to `Y`, then the coordinate of the class of `Y` at `a` is not zero. -/
theorem repr_mk_ne_zero_of_hom_ne_zero (b : Basis (SimpleClass C) ℤ (GrothendieckRing C))
    (hb : ∀ a, b a = mk a.out) {a : SimpleClass C} {Y : C} {f : a.out ⟶ Y} (hf : f ≠ 0) :
    b.repr (mk Y) a ≠ 0 := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k a.out
  intro h0
  have key : m (mk Y) = 0 := by
    have h := addMonoidHom_ext_int b (f := m)
      (g := (AddMonoidHom.mulLeft (m (b a))).comp ((Finsupp.applyAddHom a).comp
        b.repr.toLinearMap.toAddMonoidHom)) (fun j => ?_) (mk Y)
    · rw [h]
      change m (b a) * b.repr (mk Y) a = 0
      rw [h0, mul_zero]
    · change m (b j) = m (b a) * b.repr (b j) a
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs with hja
      · rw [hja, mul_one]
      · rw [mul_zero, hb j, hm]
        have : Subsingleton (a.out ⟶ j.out) :=
          SimpleClass.homOrthogonal_out (fun h => hja h.symm)
        rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  rw [hm] at key
  have hpos : 0 < finrank k (a.out ⟶ Y) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩
  omega

end Coordinates

end GrothendieckRing

namespace FrobeniusPerron

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- **Uniqueness of the Frobenius–Perron dimension among eigenfunctions.** In a fusion category
let every simple object have a non-zero morphism to some tensor power `G ⊗ (G ⊗ ⋯ (G ⊗ 𝟙))` of
`G`. A real function `ρ` on objects that is invariant under isomorphism, additive on short
exact sequences, non-negative on simple objects and satisfies `ρ (X ⊗ G) = lam * ρ X` for all
`X` is `ρ (𝟙_ C)` times the Frobenius–Perron dimension. -/
theorem eq_mul_FPdim_of_map_tensor_right (G : C)
    (hgen : ∀ X : C, Simple X →
      ∃ (n : ℕ) (f : X ⟶ (fun Y : C => G ⊗ Y)^[n] (𝟙_ C)), f ≠ 0)
    (ρ : C → ℝ) (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → ρ X = ρ Y)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → ρ S.X₂ = ρ S.X₁ + ρ S.X₃)
    (hnn : ∀ X : C, Simple X → 0 ≤ ρ X) {lam : ℝ} (hlam : ∀ X : C, ρ (X ⊗ G) = lam * ρ X)
    (X : C) : ρ X = ρ (𝟙_ C) * FPdim X := by
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_of_map_shortExact k ρ hiso hadd
  obtain ⟨b, hb, hr, hZ, hT⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have := GrothendieckRing.finite_of_isFusion k b hr
  have hpow : ∀ n : ℕ, GrothendieckRing.mk ((fun Y : C => G ⊗ Y)^[n] (𝟙_ C)) =
      (GrothendieckRing.mk G : GrothendieckRing C) ^ n := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero, id, GrothendieckRing.mk_unit, pow_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', GrothendieckRing.mk_tensor, ih, pow_succ']
  have h := eq_mul_FPdim_of_map_mul_right b hZ hT
    (fun i => by
      rw [← GrothendieckRing.mk_unit]
      exact GrothendieckRing.repr_mk_nonneg_of_isFusion k b hr (𝟙_ C) i)
    (g := GrothendieckRing.mk G)
    (fun i => GrothendieckRing.repr_mk_nonneg_of_isFusion k b hr G i)
    (fun a => by
      obtain ⟨n, f, hf⟩ := hgen a.out inferInstance
      refine ⟨n, ?_⟩
      rw [← hpow n]
      exact GrothendieckRing.repr_mk_ne_zero_of_hom_ne_zero k b hb hf)
    m (fun a => by rw [hb a, hm]; exact hnn _ inferInstance) (lam := lam)
    (fun x => by
      refine addMonoidHom_ext_basis b (f := m.comp (AddMonoidHom.mulRight (GrothendieckRing.mk G)))
        (g := (AddMonoidHom.mulLeft lam).comp m) (fun a => ?_) x
      change m (b a * GrothendieckRing.mk G) = lam * m (b a)
      rw [hb a, ← GrothendieckRing.mk_tensor, hm, hm, hlam])
    (GrothendieckRing.mk X)
  rw [hm, ← GrothendieckRing.mk_unit, hm] at h
  rw [h]
  congr 1
  exact (GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hr X).symm

/-- The uniqueness of the Frobenius–Perron dimension among eigenfunctions, for a function `ρ`
that is additive on binary direct sums: `ρ` of the vertex of a binary bicone that is a bilimit
is the sum of the values at the two summands. In a fusion category every short exact sequence
splits, so such a function is additive on short exact sequences. -/
theorem eq_mul_FPdim_of_map_biprod (G : C)
    (hgen : ∀ X : C, Simple X →
      ∃ (n : ℕ) (f : X ⟶ (fun Y : C => G ⊗ Y)^[n] (𝟙_ C)), f ≠ 0)
    (ρ : C → ℝ) (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → ρ X = ρ Y)
    (hadd : ∀ (X Y : C) (c : BinaryBicone X Y), c.IsBilimit → ρ c.pt = ρ X + ρ Y)
    (hnn : ∀ X : C, Simple X → 0 ≤ ρ X) {lam : ℝ} (hlam : ∀ X : C, ρ (X ⊗ G) = lam * ρ X)
    (X : C) : ρ X = ρ (𝟙_ C) * FPdim X := by
  refine eq_mul_FPdim_of_map_tensor_right k G hgen ρ hiso (fun S hS => ?_) hnn hlam X
  let := IsLocallyFinite.toAbelian k C
  rw [hiso _ _ (CategoryTheory.Semisimple.nonempty_iso_biprod_of_shortExact
    IsSemisimple.isSemisimpleObject S hS)]
  exact hadd _ _ _ (BinaryBiproduct.isBilimit S.X₁ S.X₃)

end FrobeniusPerron

end TensorCat
