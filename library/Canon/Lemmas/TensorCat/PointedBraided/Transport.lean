import Canon.GroupCohomology.AbelianCohomologyComap
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.TensorCat.BraidedEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Self-braiding scalars of pointed braided categories and their transport

* `Units.exists_pow_eq_of_isAlgClosed`: the units of an algebraically closed field are divisible.
* `TensorCat.VecG.exists_isBraidedEquivalence_comap`: relabelling along an isomorphism of groups
  is a braided equivalence taking `δ_h` to `δ_{e h}`.
* `TensorCat.IsGroupOfSimples.exists_units_braiding_self`: the braiding of a simple object with
  itself is a scalar, which depends only on its class.
* `TensorCat.IsBraidedEquivalence.exists_mulEquiv_braiding_self`: a braided equivalence induces an
  isomorphism of groups of simple objects preserving these scalars.
-/

universe w w' w'' v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- In an algebraically closed field every unit has an `n`-th root among the units, `n ≠ 0`. -/
theorem Units.exists_pow_eq_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] (x : kˣ) (n : ℕ)
    (hn : n ≠ 0) : ∃ y : kˣ, y ^ n = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := fun h => x.ne_zero (by rw [← hz, h, zero_pow hn])
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {H : Type w'} [CommGroup H] {G : Type w} [CommGroup G]

/-- Relabelling the degrees along an isomorphism of groups `e` is a braided equivalence from the
category of the pulled back abelian 3-cocycle, taking `δ_h` to `δ_{e h}`. -/
theorem exists_isBraidedEquivalence_comap (e : H ≃* G) (ζ : mulAbelianCocycles₃ G kˣ) :
    ∃ (F : VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.comap e.toMonoidHom ζ)) ⥤
        VecG k (mulAbelianCocycles₃.toCocycle ζ)) (_ : F.Braided),
      IsBraidedEquivalence k F ∧
        ∀ h, Nonempty (F.obj (single k _ h) ≅
          single k (mulAbelianCocycles₃.toCocycle ζ) (e h)) := by
  let φ : AbelianCocycleHom (mulAbelianCocycles₃.comap e.toMonoidHom ζ) ζ :=
    { toMonoidHom := e.toMonoidHom
      map_cocycle := fun _ _ _ => rfl
      map_braid := fun _ _ => rfl }
  have := pushforward_full φ.toCocycleHom e.injective
  have : (pushforward φ.toCocycleHom).EssSurj :=
    ⟨fun X => (essImage_pushforward_iff φ.toCocycleHom X).2 fun i => e.surjective (X.deg i)⟩
  have : (pushforward φ.toCocycleHom).IsEquivalence := { }
  exact ⟨pushforward φ.toCocycleHom, pushforward_braided φ,
    ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩, fun h => ⟨Iso.refl _⟩⟩

end VecG

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

/-- A braided linear functor preserves a scalar self-braiding. -/
theorem map_braiding_self_eq_smul (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] {X : C}
    {s : k} (h : (β_ X X).hom = s • 𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = s • 𝟙 (F.obj X ⊗ F.obj X) := by
  have hb := Functor.LaxBraided.braided (F := F) X X
  rw [h, F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id] at hb
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← hb, Linear.smul_comp, Category.id_comp]

end Scalar

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {G : Type w'} [Group G]
  {x : G → C}

/-- In a pointed braided fusion category over an algebraically closed field the braiding of
`x g` with itself, and with it that of every object isomorphic to `x g`, is a unit scalar. -/
theorem IsGroupOfSimples.exists_units_braiding_self (hx : IsGroupOfSimples x) :
    ∃ q : G → kˣ, ∀ (g : G) (X : C), Nonempty (X ≅ x g) →
      (β_ X X).hom = (q g : k) • 𝟙 (X ⊗ X) := by
  have hs : ∀ g, ∃ a : kˣ, (β_ (x g) (x g)).hom = (a : k) • 𝟙 (x g ⊗ x g) := by
    intro g
    have : Simple (x g ⊗ x g) := hx.simple_tensor (hx.simple g) (hx.simple g)
    obtain ⟨a, ha⟩ := (IsLocallyFinite.bijective_algebraMap_end k (x g ⊗ x g)).2
      ((β_ (x g) (x g)).hom)
    have ha' : (β_ (x g) (x g)).hom = a • 𝟙 (x g ⊗ x g) := by
      rw [← ha, Algebra.algebraMap_eq_smul_one]
      rfl
    have ha0 : a ≠ 0 := fun h0 => by
      have h1 := (β_ (x g) (x g)).hom_inv_id
      rw [ha', h0, zero_smul, zero_comp] at h1
      exact id_nonzero _ h1.symm
    exact ⟨Units.mk0 a ha0, ha'⟩
  choose q hq using hs
  exact ⟨q, fun g X ⟨e⟩ => braiding_self_eq_smul_of_iso e.symm (hq g)⟩

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D] {H : Type w''} [Group H] {y : H → D}

omit [IsAlgClosed k] [IsFusion k C] [IsFusion k D] in
/-- A braided equivalence induces an isomorphism of groups of simple objects under which the
self-braiding scalars correspond. -/
theorem IsBraidedEquivalence.exists_mulEquiv_braiding_self {F : C ⥤ D} [F.Braided]
    (hF : IsBraidedEquivalence k F) (hx : IsGroupOfSimples x) (hy : IsGroupOfSimples y)
    {q : G → kˣ} {r : H → kˣ}
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g))
    (hr : ∀ h, (β_ (y h) (y h)).hom = (r h : k) • 𝟙 (y h ⊗ y h)) :
    ∃ e : G ≃* H, (∀ g, Nonempty (F.obj (x g) ≅ y (e g))) ∧ ∀ g, r (e g) = q g := by
  have := hF.2
  have := hF.1.additive
  have := hF.1.linear
  obtain ⟨e, he⟩ := (hx.map_of_isEquivalence F).exists_mulEquiv hy
  refine ⟨e, he, fun g => Units.ext ?_⟩
  have := hy.simple_tensor (hy.simple (e g)) (hy.simple (e g))
  exact smul_id_injective k (id_nonzero _) ((hr (e g)).symm.trans
    (braiding_self_eq_smul_of_iso (he g).some (map_braiding_self_eq_smul F (hq g))))

end Fusion

end TensorCat
