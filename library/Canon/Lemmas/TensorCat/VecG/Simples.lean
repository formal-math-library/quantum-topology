/-
Graded vector spaces in the matrix model: the classes of simple objects, and morphisms from
the unit object to direct sums of tensor products of one-dimensional objects.
-/
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Lemmas.Semisimple.PointedFamily
import Canon.Lemmas.TensorCat.SimpleClassBiproduct
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# The simple objects of `Vec_G^ω` up to isomorphism

Over a field `k` the simple objects of `TensorCat.VecG k ω` are, up to isomorphism, the
one-dimensional objects `δ_g = single k ω g`, one for each element `g` of the group.

* `TensorCat.VecG.simpleClassEquiv k ω : G ≃ SimpleClass (VecG k ω)`, and the rank
  `TensorCat.VecG.rank_eq`.
* `δ_g ⊗ δ_h ≅ δ_{gh}`, `𝟙 = δ_1`, `δ_g* = δ_{g⁻¹}`, and the space of morphisms `δ_g ⟶ δ_h` has
  dimension `1` for `g = h` and `0` otherwise.
* `TensorCat.VecG.nonempty_biproduct_out_iso`: a direct sum over the classes of simple objects
  is a direct sum over the group.
* `TensorCat.VecG.finrank_unit_hom_tensorPow_biproduct_single_tensor_inv`: the space of
  morphisms from the unit object to the `n`-th tensor power of `⨁ δ_g ⊗ δ_{g⁻¹}` has dimension
  `|G| ^ n`; `TensorCat.VecG.finrank_unit_hom_biproduct_single_tensor`: the space of morphisms
  from the unit object to `⨁ δ_g ⊗ δ_{φ(g)}` has one dimension for each `g` with `g φ(g) = 1`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace TensorCat

namespace VecG

section Classes

variable (k : Type u) [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The isomorphism classes of simple objects of `Vec_G^ω` are the elements of the group:
`g` corresponds to the class of the one-dimensional object of degree `g`. -/
noncomputable def simpleClassEquiv : G ≃ SimpleClass (VecG k ω) :=
  Equiv.ofBijective (fun g => SimpleClass.mk (single k ω g)) (by
    constructor
    · intro g h hgh
      exact single_iso_iff.mp ((SimpleClass.mk_eq_mk_iff _ _).mp hgh)
    · intro a
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple a.out
      exact ⟨a.out.deg i, ((SimpleClass.mk_eq_mk_iff _ _).mpr ⟨asIso (incl a.out i)⟩).trans
        (SimpleClass.mk_out a)⟩)

theorem simpleClassEquiv_apply (g : G) :
    simpleClassEquiv k ω g = SimpleClass.mk (single k ω g) := rfl

/-- The chosen representative of the class of `g` is isomorphic to the one-dimensional
object of degree `g`. -/
theorem nonempty_out_simpleClassEquiv_iso (g : G) :
    Nonempty ((simpleClassEquiv k ω g).out ≅ single k ω g) :=
  SimpleClass.nonempty_out_mk_iso (single k ω g)

/-- For a finite group there are finitely many classes of simple objects. -/
instance finite_simpleClass [Finite G] : Finite (SimpleClass (VecG k ω)) :=
  Finite.of_equiv G (simpleClassEquiv k ω)

/-- The rank of `Vec_G^ω` is the order of `G`. -/
theorem rank_eq : rank (VecG k ω) = Nat.card G :=
  (Nat.card_congr (simpleClassEquiv k ω)).symm

end Classes

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The space of morphisms between the one-dimensional objects of degrees `g` and `h` has
dimension `1` when `g = h` and `0` otherwise. -/
theorem finrank_single_hom_single [DecidableEq G] (g h : G) :
    finrank k (single k ω g ⟶ single k ω h) = if g = h then 1 else 0 := by
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, (singleEndEquiv g).finrank_eq, finrank_self]
  · rw [if_neg hgh]
    have : Subsingleton (single k ω g ⟶ single k ω h) :=
      ⟨fun f f' => (single_hom_eq_zero hgh f).trans (single_hom_eq_zero hgh f').symm⟩
    exact finrank_zero_of_subsingleton

/-- The space of endomorphisms of the unit object of `Vec_G^ω` has dimension `1`. -/
theorem finrank_unit_hom_unit : finrank k (𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω)) = 1 :=
  (singleEndEquiv (k := k) (ω := ω) (1 : G)).finrank_eq.trans (finrank_self k)

/-- The tensor product of the one-dimensional objects of degrees `g` and `h` is the
one-dimensional object of degree `g * h`. -/
theorem nonempty_single_tensor_single_iso (g h : G) :
    Nonempty (single k ω g ⊗ single k ω h ≅ single k ω (g * h)) :=
  ⟨monoIso (X := single k ω g ⊗ single k ω h) (Y := single k ω (g * h))
    (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1⟩

/-- The unit object is the one-dimensional object of degree `1`. -/
theorem nonempty_unit_iso_single : Nonempty (𝟙_ (VecG k ω) ≅ single k ω 1) :=
  ⟨Iso.refl _⟩

/-- The dual of the one-dimensional object of degree `g` is the one-dimensional object of
degree `g⁻¹`. -/
theorem nonempty_rightDual_single_iso (g : G) :
    Nonempty (((single k ω g)ᘁ : VecG k ω) ≅ single k ω g⁻¹) :=
  ⟨Iso.refl _⟩

variable [Finite G]

/-- A direct sum over the classes of simple objects of a construction that respects
isomorphisms is the direct sum of its values on the one-dimensional objects. -/
theorem nonempty_biproduct_out_iso (F : VecG k ω → VecG k ω)
    (hF : ∀ X Y : VecG k ω, Nonempty (X ≅ Y) → Nonempty (F X ≅ F Y)) :
    Nonempty ((⨁ fun a : SimpleClass (VecG k ω) => F a.out) ≅
      ⨁ fun g : G => F (single k ω g)) :=
  SimpleClass.nonempty_biproduct_out_iso (single k ω) (fun _ _ => single_iso_iff.mp)
    (fun X hX => by
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
      exact ⟨X.deg i, ⟨(asIso (incl X i)).symm⟩⟩) F hF

/-- The space of morphisms from the unit object to the `n`-th tensor power of
`⨁ δ_g ⊗ δ_{g⁻¹}`, the sum over the elements `g` of `G`, has dimension `|G| ^ n`. -/
theorem finrank_unit_hom_tensorPow_biproduct_single_tensor_inv (n : ℕ) :
    finrank k (𝟙_ (VecG k ω) ⟶
      BraidRep.tensorPow (⨁ fun g : G => single k ω g ⊗ single k ω g⁻¹) n) = Nat.card G ^ n := by
  classical
  have := Fintype.ofFinite G
  have := fun X Y : VecG k ω => finite_hom X Y
  have hf : ∀ g : G, Nonempty (single k ω g ⊗ single k ω g⁻¹ ≅ 𝟙_ (VecG k ω)) := fun g => by
    obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g⁻¹
    exact ⟨e ≪≫ eqToIso (by rw [mul_inv_cancel]; rfl)⟩
  rw [Semisimple.finrank_hom_tensorPow_of_iso_unit
    (fun g : G => single k ω g ⊗ single k ω g⁻¹) hf (𝟙_ (VecG k ω)) n, finrank_unit_hom_unit,
    mul_one, Nat.card_eq_fintype_card]

/-- The space of morphisms from the unit object to `⨁ δ_g ⊗ δ_{φ(g)}`, the sum over the
elements `g` of `G`, has one dimension for each `g` with `g * φ g = 1`. -/
theorem finrank_unit_hom_biproduct_single_tensor (φ : G → G) :
    finrank k (𝟙_ (VecG k ω) ⟶ ⨁ fun g : G => single k ω g ⊗ single k ω (φ g)) =
      Nat.card {g : G // g * φ g = 1} := by
  classical
  have := Fintype.ofFinite G
  have := fun X Y : VecG k ω => finite_hom X Y
  rw [Semisimple.finrank_unit_hom_biproduct_tensor_of_pointed (δ := single k ω)
    finrank_single_hom_single nonempty_single_tensor_single_iso nonempty_unit_iso_single φ,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

end VecG

end TensorCat
