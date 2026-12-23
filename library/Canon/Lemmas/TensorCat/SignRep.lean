/-
Characters of a monoid as one-dimensional representations; representations of a commutative
group of exponent two; the group of sequences of signs, with infinitely many simple
representations; the units of a field acting on the line.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.SimpleBicone
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.FieldTheory.Finite.Basic

/-!
# Characters and representations of groups of exponent two

In Mathlib's terms alone, for a field `K`:

## Characters

For a monoid `G` and a character `χ : G →* K`, `TensorCat.characterLine χ` is the line `K` on
which `g` acts as multiplication by `χ g`, an object of `FDRep K G`.

* `TensorCat.characterLine_simple`: it is simple.
* `TensorCat.eq_of_characterLine_iso`: lines with isomorphic actions have equal characters.
* `TensorCat.characterLine_one_iso`, `TensorCat.characterLine_tensor_iso`: the line of the
  trivial character is the unit object, and the tensor product of two lines is the line of
  the product character.
* `TensorCat.finrank_end_characterLine`, `TensorCat.finrank_hom_characterLine_of_ne`,
  `TensorCat.finrank_hom_characterLine_tensor`,
  `TensorCat.finrank_hom_characterLine_tensor_of_ne`: the dimensions of the spaces of
  morphisms between lines, and from a line to a tensor product of two lines.
* `TensorCat.unitsLine K`, `TensorCat.unitsInvLine K`: the lines on which a unit `u` of `K`
  acts by `u` and by `u⁻¹`. Each is a tensor inverse of the other, and they are not isomorphic
  as soon as some unit is not its own inverse. For a finite field `K` the order of `Kˣ` is not
  zero in `K` (`TensorCat.natCard_units_ne_zero`).
* `TensorCat.characterLineHom`, `TensorCat.nonempty_iso_characterLine_of_simple`: a vector on
  which the monoid acts through `χ` gives a morphism from the line of `χ`; a simple
  representation with such a nonzero vector is isomorphic to that line.

## Groups of exponent two

Let `2 ≠ 0` in `K` and let `G` be a commutative monoid in which `g * g = 1` for every `g` (so
`G` is a commutative group of exponent at most two).

* `TensorCat.exists_equivariant_section`: a surjective equivariant linear map between
  finite-dimensional representations of `G` has an equivariant linear section. A linear
  section is averaged over finitely many commuting involutions, and finitely many of them
  already cut out the space of all equivariant maps.
* `TensorCat.fdRep_exists_section_of_epi`, `TensorCat.fdRep_projective_of_mul_self`,
  `TensorCat.fdRep_enoughProjectives_of_mul_self`: every epimorphism of `FDRep K G` splits,
  so every object is projective.
* `TensorCat.fdRep_exists_bicone_simple_of_mul_self`: every object of `FDRep K G` is a finite
  direct sum of simple objects.
* `TensorCat.exists_iso_characterLine_of_simple`: every simple object of `FDRep K G` is
  isomorphic to the line of a character (over any field): by Schur's lemma each element acts
  on it as `1` or `-1`.
* `TensorCat.intUnitsSign`, `TensorCat.fdRep_intUnits_simple_iso`,
  `TensorCat.fdRep_intUnits_finite_simples`: the group `ℤˣ` of order two has two characters,
  so its simple representations are the trivial line and the sign line; the sign line is its
  own tensor inverse and, when `2 ≠ 0`, is not isomorphic to the trivial line.
* `TensorCat.signLine`: for the group `ℕ → ℤˣ` of sequences of signs, the line on which a
  sequence acts by its `n`-th sign. These lines are simple and pairwise non-isomorphic, so
  `FDRep K (ℕ → ℤˣ)` has infinitely many simple objects up to isomorphism
  (`TensorCat.fdRep_signs_not_finite_simples`).
* `TensorCat.finite_of_finite_simples`: in a category with a finite list of all simple
  objects up to isomorphism, every family of pairwise non-isomorphic simple objects is finite.

Thus `FDRep K (ℕ → ℤˣ)` is a semisimple abelian linear monoidal category with
finite-dimensional morphism spaces and enough projectives which is not finite: the
representations of an infinite group.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe v u

section Involutions

variable {K : Type*} [Field K] {G : Type*} [CommMonoid G]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A surjective equivariant linear map between representations of a commutative monoid all of
whose elements square to one has a linear section that commutes with any given finite set of
elements, when `2` is invertible: average a linear section over one element after another. -/
theorem exists_section_commuting_finset (hG : ∀ g : G, g * g = 1) (h2 : (2 : K) ≠ 0)
    (ρV : Representation K G V) (ρW : Representation K G W) (p : V →ₗ[K] W)
    (hp : Function.Surjective p) (hpe : ∀ g, p ∘ₗ ρV g = ρW g ∘ₗ p) (F : Finset G) :
    ∃ s : W →ₗ[K] V, p ∘ₗ s = LinearMap.id ∧ ∀ g ∈ F, ρV g ∘ₗ s = s ∘ₗ ρW g := by
  classical
  have hVV : ∀ (h : G) (x : V), ρV h (ρV h x) = x := fun h x => by
    rw [← Module.End.mul_apply, ← map_mul, hG, map_one, Module.End.one_apply]
  have hWW : ∀ (h : G) (x : W), ρW h (ρW h x) = x := fun h x => by
    rw [← Module.End.mul_apply, ← map_mul, hG, map_one, Module.End.one_apply]
  have hV : ∀ (a b : G) (x : V), ρV a (ρV b x) = ρV b (ρV a x) := fun a b x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have hW : ∀ (a b : G) (x : W), ρW a (ρW b x) = ρW b (ρW a x) := fun a b x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have hpe' : ∀ (g : G) (x : V), p (ρV g x) = ρW g (p x) := fun g x =>
    LinearMap.congr_fun (hpe g) x
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
    exact ⟨s, hs, by simp⟩
  | insert g F hg ih =>
    obtain ⟨s, hs, hF⟩ := ih
    have hs' : ∀ w : W, p (s w) = w := fun w => LinearMap.congr_fun hs w
    have hF' : ∀ h ∈ F, ∀ w : W, ρV h (s w) = s (ρW h w) := fun h hh w =>
      LinearMap.congr_fun (hF h hh) w
    refine ⟨(2⁻¹ : K) • (s + ρV g ∘ₗ s ∘ₗ ρW g), ?_, ?_⟩
    · ext w
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
        map_add, hpe', hs', hWW, LinearMap.id_apply]
      rw [← two_smul K w, smul_smul, inv_mul_cancel₀ h2, one_smul]
    · intro h hh
      ext w
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
        map_add]
      rcases Finset.mem_insert.1 hh with rfl | hh
      · rw [hVV, hWW, add_comm]
      · rw [hV h g, hF' h hh, hF' h hh, hW h g]

/-- Complete reducibility for commuting involutions: a surjective equivariant linear map
between finite-dimensional representations of a commutative monoid all of whose elements
square to one has an equivariant linear section, when `2` is invertible. -/
theorem exists_equivariant_section (hG : ∀ g : G, g * g = 1) (h2 : (2 : K) ≠ 0)
    [FiniteDimensional K V] [FiniteDimensional K W]
    (ρV : Representation K G V) (ρW : Representation K G W) (p : V →ₗ[K] W)
    (hp : Function.Surjective p) (hpe : ∀ g, p ∘ₗ ρV g = ρW g ∘ₗ p) :
    ∃ s : W →ₗ[K] V, p ∘ₗ s = LinearMap.id ∧ ∀ g, ρV g ∘ₗ s = s ∘ₗ ρW g := by
  classical
  -- the linear maps that commute with the elements of a finite set `F`
  let U : Finset G → Submodule K (W →ₗ[K] V) := fun F =>
    { carrier := {s | ∀ g ∈ F, ρV g ∘ₗ s = s ∘ₗ ρW g}
      add_mem' := fun {a b} ha hb g hg => by
        rw [LinearMap.comp_add, LinearMap.add_comp, ha g hg, hb g hg]
      zero_mem' := fun g _ => by rw [LinearMap.comp_zero, LinearMap.zero_comp]
      smul_mem' := fun c a ha g hg => by
        rw [LinearMap.comp_smul, LinearMap.smul_comp, ha g hg] }
  -- a finite set for which this space has the least dimension
  obtain ⟨F₀, -, hmin⟩ := (measure fun F : Finset G => finrank K (U F)).wf.has_min Set.univ
    ⟨∅, trivial⟩
  obtain ⟨s, hs, hF⟩ := exists_section_commuting_finset hG h2 ρV ρW p hp hpe F₀
  refine ⟨s, hs, fun g => ?_⟩
  have hle : U (insert g F₀) ≤ U F₀ := fun a ha h hh => ha h (Finset.mem_insert_of_mem hh)
  have heq : U (insert g F₀) = U F₀ :=
    Submodule.eq_of_le_of_finrank_le hle (not_lt.1 (hmin (insert g F₀) trivial))
  have hmem : s ∈ U (insert g F₀) := heq ▸ (show s ∈ U F₀ from hF)
  exact hmem g (Finset.mem_insert_self g F₀)

end Involutions

section Split

variable {K : Type u} [Field K] {G : Type v} [CommMonoid G]

/-- Every epimorphism of finite-dimensional representations of a commutative monoid all of
whose elements square to one has a section, when `2` is invertible in the field. -/
theorem fdRep_exists_section_of_epi (hG : ∀ g : G, g * g = 1) (h2 : (2 : K) ≠ 0)
    {X Y : FDRep K G} (f : X ⟶ Y) [Epi f] : ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  obtain ⟨s, hs, hsg⟩ := exists_equivariant_section hG h2 X.ρ Y.ρ f.hom.hom.hom
    (fdRep_hom_surjective_of_epi f) (fun g => LinearMap.ext (fdRep_hom_comm_apply f g))
  refine ⟨⟨FGModuleCat.ofHom s, fun g => ?_⟩, ?_⟩
  · ext x
    exact (LinearMap.congr_fun (hsg g) x).symm
  · ext x
    exact LinearMap.congr_fun hs x

/-- Every finite-dimensional representation of a commutative monoid all of whose elements
square to one is a projective object, when `2` is invertible in the field. -/
theorem fdRep_projective_of_mul_self (hG : ∀ g : G, g * g = 1) (h2 : (2 : K) ≠ 0)
    (X : FDRep K G) : Projective X := by
  refine ⟨fun {E Y} f e he => ?_⟩
  obtain ⟨s, hs⟩ := fdRep_exists_section_of_epi hG h2 e
  exact ⟨f ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

/-- The category of finite-dimensional representations of a commutative monoid all of whose
elements square to one has enough projectives, when `2` is invertible in the field. -/
theorem fdRep_enoughProjectives_of_mul_self (hG : ∀ g : G, g * g = 1) (h2 : (2 : K) ≠ 0) :
    EnoughProjectives (FDRep K G) :=
  ⟨fun X => ⟨{ p := X, projective := fdRep_projective_of_mul_self hG h2 X, f := 𝟙 X }⟩⟩

/-- Every finite-dimensional representation of a commutative monoid all of whose elements
square to one is a finite direct sum of simple representations, when `2` is invertible in the
field. -/
theorem fdRep_exists_bicone_simple_of_mul_self (hG : ∀ g : G, g * g = 1) (h2 : (2 : K) ≠ 0)
    (X : FDRep K G) :
    ∃ (n : ℕ) (S : Fin n → FDRep K G) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  refine fdRep_induction_simple_extension K G
    (P := fun X => ∃ (n : ℕ) (S : Fin n → FDRep K G) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (fun X h => exists_bicone_simple_of_isZero h) ?_ X
  rintro X Y Z i p w hi ⟨hp⟩ hX hZ
  have hepi : Epi p := epi_of_isColimit_cofork hp
  obtain ⟨t, ht⟩ := fdRep_exists_section_of_epi hG h2 p
  have hsplit : IsSplitEpi p := IsSplitEpi.mk' ⟨t, ht⟩
  have hker : IsLimit (KernelFork.ofι i w) := Abelian.monoIsKernelOfCokernel _ hp
  exact exists_bicone_simple_of_binaryBicone (binaryBiconeOfIsSplitEpiOfKernel hker)
    (isBilimitBinaryBiconeOfIsSplitEpiOfKernel hker) hX (exists_bicone_simple_of_simple Z)

end Split

section Character

variable {K : Type u} [Field K] {G : Type v} [Monoid G]

/-- The representation of a monoid `G` on the line `K` in which `g` acts as multiplication by
`χ g`, for a character `χ : G →* K`. -/
def characterRep (χ : G →* K) : Representation K G K :=
  (algebraMap K (Module.End K K) : K →* Module.End K K).comp χ

/-- In the representation of a character `χ`, the element `g` multiplies by `χ g`. -/
theorem characterRep_apply (χ : G →* K) (g : G) (x : K) : characterRep χ g x = χ g * x := rfl

/-- The line on which a monoid acts through a character, as a finite-dimensional
representation. -/
noncomputable def characterLine (χ : G →* K) : FDRep K G :=
  FDRep.of (characterRep χ)

/-- The line of a character has dimension one. -/
theorem finrank_characterLine (χ : G →* K) : finrank K (characterLine χ) = 1 :=
  finrank_self K

/-- Lines with isomorphic actions have the same character. -/
theorem eq_of_characterLine_iso {χ ψ : G →* K} (e : characterLine χ ≅ characterLine ψ) :
    χ = ψ := by
  let a : K →ₗ[K] K := e.hom.hom.hom.hom
  let b : K →ₗ[K] K := e.inv.hom.hom.hom
  have hba : b ∘ₗ a = LinearMap.id :=
    congrArg (fun f : characterLine χ ⟶ characterLine χ => f.hom.hom.hom) e.hom_inv_id
  have h1 : b (a 1) = 1 := LinearMap.congr_fun hba 1
  have hc : a 1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hcomm : ∀ g, a ∘ₗ characterRep χ g = characterRep ψ g ∘ₗ a := fun g =>
    congrArg (fun φ : (characterLine χ).V ⟶ (characterLine ψ).V => φ.hom.hom) (e.hom.comm g)
  ext g
  have h2 : a (χ g * 1) = ψ g * a 1 := LinearMap.congr_fun (hcomm g) 1
  have h3 : a (χ g * 1) = χ g * a 1 := by
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  exact mul_right_cancel₀ hc (h3.symm.trans h2)

/-- The line of a character is a simple representation. -/
theorem characterLine_simple (χ : G →* K) : Simple (characterLine χ) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (finrank_characterLine χ))

/-- The line of the trivial character is isomorphic to the unit object. -/
theorem characterLine_one_iso : Nonempty (characterLine (1 : G →* K) ≅ 𝟙_ (FDRep K G)) := by
  refine ⟨Action.mkIso (Iso.refl _) (fun g => ?_)⟩
  rw [Action.tensorUnit_ρ]
  apply FGModuleCat.hom_ext
  refine LinearMap.ext_ring ?_
  change (1 : G →* K) g * (1 : K) = 1
  simp

/-- The tensor product of the lines of two characters is isomorphic to the line of the
product of the characters. -/
theorem characterLine_tensor_iso (χ ψ : G →* K) :
    Nonempty (characterLine χ ⊗ characterLine ψ ≅ characterLine (χ * ψ)) := by
  refine ⟨Action.mkIso (TensorProduct.lid K K).toFGModuleCatIso (fun g => ?_)⟩
  rw [Action.tensor_ρ]
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext' fun (a b : K) => ?_
  change χ g * a * (ψ g * b) = (χ * ψ) g * (a * b)
  rw [MonoidHom.mul_apply]
  ring

/-- If the product of two characters is trivial, the tensor product of their lines is
isomorphic to the unit object. -/
theorem characterLine_tensor_iso_unit {χ ψ : G →* K} (h : χ * ψ = 1) :
    Nonempty (characterLine χ ⊗ characterLine ψ ≅ 𝟙_ (FDRep K G)) := by
  obtain ⟨e⟩ := characterLine_tensor_iso χ ψ
  obtain ⟨e'⟩ := characterLine_one_iso (K := K) (G := G)
  exact ⟨e ≪≫ eqToIso (congrArg characterLine h) ≪≫ e'⟩

/-- The linear map `K → K` underlying a morphism between the lines of two characters. -/
noncomputable def characterLineLin {χ ψ : G →* K} (f : characterLine χ ⟶ characterLine ψ) :
    K →ₗ[K] K :=
  f.hom.hom.hom

/-- A morphism between the lines of two characters intertwines the two characters. -/
theorem characterLineLin_mul {χ ψ : G →* K} (f : characterLine χ ⟶ characterLine ψ)
    (g : G) (x : K) : characterLineLin f (χ g * x) = ψ g * characterLineLin f x :=
  LinearMap.congr_fun
    (congrArg (fun φ : (characterLine χ).V ⟶ (characterLine ψ).V => φ.hom.hom) (f.comm g)) x

/-- A morphism between the lines of two characters is determined by its linear map. -/
theorem characterLineLin_injective {χ ψ : G →* K} :
    Function.Injective (characterLineLin : (characterLine χ ⟶ characterLine ψ) → K →ₗ[K] K) :=
  fun _ _ h => Action.Hom.ext (FGModuleCat.hom_ext h)

/-- There is no nonzero morphism between the lines of two different characters. -/
theorem characterLine_hom_eq_zero {χ ψ : G →* K} (h : χ ≠ ψ)
    (f : characterLine χ ⟶ characterLine ψ) : f = 0 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 h
  have h1 := characterLineLin_mul f g 1
  rw [← smul_eq_mul, map_smul, smul_eq_mul] at h1
  have h2 : characterLineLin f 1 = 0 := by
    have h3 : (χ g - ψ g) * characterLineLin f 1 = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hg)
  apply characterLineLin_injective
  refine LinearMap.ext_ring ?_
  exact h2

/-- Every endomorphism of the line of a character is a scalar multiple of the identity. -/
theorem characterLine_end_eq_smul (χ : G →* K) (f : characterLine χ ⟶ characterLine χ) :
    f = characterLineLin f 1 • 𝟙 (characterLine χ) := by
  apply characterLineLin_injective
  refine LinearMap.ext_ring ?_
  change characterLineLin f 1 = characterLineLin f 1 • (1 : K)
  rw [smul_eq_mul, mul_one]

/-- The endomorphisms of the line of a character form a space of dimension one. -/
theorem finrank_end_characterLine (χ : G →* K) :
    finrank K (characterLine χ ⟶ characterLine χ) = 1 := by
  rw [finrank_eq_one_iff']
  refine ⟨𝟙 _, fun h0 => ?_, fun f => ⟨_, (characterLine_end_eq_smul χ f).symm⟩⟩
  have h1 : (LinearMap.id : K →ₗ[K] K) = 0 := congrArg characterLineLin h0
  exact one_ne_zero (LinearMap.congr_fun h1 1)

/-- The morphisms between the lines of two different characters form the zero space. -/
theorem finrank_hom_characterLine_of_ne {χ ψ : G →* K} (h : χ ≠ ψ) :
    finrank K (characterLine χ ⟶ characterLine ψ) = 0 := by
  have : Subsingleton (characterLine χ ⟶ characterLine ψ) :=
    ⟨fun a b => (characterLine_hom_eq_zero h a).trans (characterLine_hom_eq_zero h b).symm⟩
  exact finrank_zero_of_subsingleton

/-- Fusion of character lines: the space of morphisms from the line of `χ * ψ` to the tensor
product of the lines of `χ` and `ψ` has dimension one. -/
theorem finrank_hom_characterLine_tensor (χ ψ : G →* K) :
    finrank K (characterLine (χ * ψ) ⟶ characterLine χ ⊗ characterLine ψ) = 1 := by
  obtain ⟨e⟩ := characterLine_tensor_iso χ ψ
  rw [(Linear.homCongr K (Iso.refl (characterLine (χ * ψ))) e).finrank_eq]
  exact finrank_end_characterLine (χ * ψ)

/-- Fusion of character lines: there is no nonzero morphism from the line of `φ` to the tensor
product of the lines of `χ` and `ψ` when `φ ≠ χ * ψ`. -/
theorem finrank_hom_characterLine_tensor_of_ne {φ χ ψ : G →* K} (h : φ ≠ χ * ψ) :
    finrank K (characterLine φ ⟶ characterLine χ ⊗ characterLine ψ) = 0 := by
  obtain ⟨e⟩ := characterLine_tensor_iso χ ψ
  rw [(Linear.homCongr K (Iso.refl (characterLine φ)) e).finrank_eq]
  exact finrank_hom_characterLine_of_ne h

/-- The morphism from the line of a character `χ` to a representation `X` that sends `1` to a
vector `x` on which the monoid acts through `χ`. -/
noncomputable def characterLineHom (χ : G →* K) (X : FDRep K G) (x : X)
    (hx : ∀ g : G, X.ρ g x = χ g • x) : characterLine χ ⟶ X where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton K X x)
  comm g := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change LinearMap.toSpanSingleton K X x (χ g * 1) = X.ρ g (LinearMap.toSpanSingleton K X x 1)
    simp [hx g]

/-- The morphism `characterLineHom χ X x hx` sends `1` to `x`. -/
theorem characterLineHom_apply_one (χ : G →* K) (X : FDRep K G) (x : X)
    (hx : ∀ g : G, X.ρ g x = χ g • x) :
    (characterLineHom χ X x hx).hom.hom.hom (1 : K) = x := by
  change LinearMap.toSpanSingleton K X x 1 = x
  simp

/-- A simple representation with a nonzero vector on which the monoid acts through a character
`χ` is isomorphic to the line of `χ`. -/
theorem nonempty_iso_characterLine_of_simple (χ : G →* K) (X : FDRep K G) [Simple X] (x : X)
    (hx0 : x ≠ 0) (hx : ∀ g : G, X.ρ g x = χ g • x) : Nonempty (X ≅ characterLine χ) := by
  have := characterLine_simple χ
  have hne : characterLineHom χ X x hx ≠ 0 := by
    intro h0
    apply hx0
    rw [← characterLineHom_apply_one χ X x hx, h0]
    rfl
  have := isIso_of_hom_simple hne
  exact ⟨(asIso (characterLineHom χ X x hx)).symm⟩

end Character

section Units

variable (K : Type u) [Field K]

/-- The line on which the group of units of a field acts by multiplication. -/
noncomputable def unitsLine : FDRep K Kˣ :=
  characterLine (Units.coeHom K)

/-- The line on which a unit `u` of a field acts by multiplication with `u⁻¹`. -/
noncomputable def unitsInvLine : FDRep K Kˣ :=
  characterLine ((Units.coeHom K).comp invMonoidHom)

/-- The two lines of the group of units are simple representations. -/
theorem unitsLine_simple : Simple (unitsLine K) :=
  characterLine_simple _

/-- The line on which units act by their inverses is a simple representation. -/
theorem unitsInvLine_simple : Simple (unitsInvLine K) :=
  characterLine_simple _

/-- The line on which units act by their inverses is a tensor inverse, on the right, of the
line on which they act by multiplication. -/
theorem unitsLine_tensor_unitsInvLine :
    Nonempty (unitsLine K ⊗ unitsInvLine K ≅ 𝟙_ (FDRep K Kˣ)) :=
  characterLine_tensor_iso_unit (by ext u; simp)

/-- The line on which units act by their inverses is a tensor inverse, on the left, of the
line on which they act by multiplication. -/
theorem unitsInvLine_tensor_unitsLine :
    Nonempty (unitsInvLine K ⊗ unitsLine K ≅ 𝟙_ (FDRep K Kˣ)) :=
  characterLine_tensor_iso_unit (by ext u; simp)

/-- If some unit is not its own inverse, the line on which units act by multiplication is
not isomorphic to the line on which they act by their inverses. -/
theorem unitsLine_not_iso_unitsInvLine (u : Kˣ) (hu : u * u ≠ 1) :
    IsEmpty (unitsLine K ≅ unitsInvLine K) := by
  refine ⟨fun e => hu ?_⟩
  have h : (u : K) = ((u⁻¹ : Kˣ) : K) := DFunLike.congr_fun (eq_of_characterLine_iso e) u
  have h2 : u = u⁻¹ := Units.ext h
  calc u * u = u * u⁻¹ := by rw [← h2]
    _ = 1 := mul_inv_cancel u

/-- The order of the group of units of a finite field is not zero in the field: it is one
less than the number of elements of the field, which is zero there. -/
theorem natCard_units_ne_zero [Finite K] : ((Nat.card Kˣ : ℕ) : K) ≠ 0 := by
  have := Fintype.ofFinite K
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_pred Fintype.card_pos,
    FiniteField.cast_card_eq_zero, zero_sub]
  exact neg_ne_zero.2 one_ne_zero

end Units

section Signs

variable (K : Type u) [Field K]

/-- Every sequence of signs squares to the constant sequence `1`. -/
theorem signs_mul_self (g : ℕ → ℤˣ) : g * g = 1 :=
  funext fun n => Int.units_mul_self (g n)

/-- The character of the group of sequences of signs that reads off the `n`-th sign. -/
def signCharacter (n : ℕ) : (ℕ → ℤˣ) →* K :=
  ((Int.castRingHom K : ℤ →* K).comp (Units.coeHom ℤ)).comp
    (Pi.evalMonoidHom (fun _ : ℕ => ℤˣ) n)

/-- The `n`-th sign character sends a sequence of signs to its `n`-th entry. -/
theorem signCharacter_apply (n : ℕ) (g : ℕ → ℤˣ) : signCharacter K n g = ((g n : ℤ) : K) :=
  rfl

/-- Different places give different sign characters, when `2 ≠ 0` in the field: they differ on
the sequence with a single entry `-1`. -/
theorem signCharacter_injective (h2 : (2 : K) ≠ 0) : Function.Injective (signCharacter K) := by
  intro n m h
  by_contra hne
  have h1 := DFunLike.congr_fun h (Function.update (1 : ℕ → ℤˣ) n (-1))
  rw [signCharacter_apply, signCharacter_apply, Function.update_self,
    Function.update_of_ne (Ne.symm hne)] at h1
  apply h2
  have h3 : (-1 : K) = 1 := by simpa using h1
  calc (2 : K) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [h3]
    _ = 0 := by norm_num

/-- The line on which a sequence of signs acts by its `n`-th sign. -/
noncomputable def signLine (n : ℕ) : FDRep K (ℕ → ℤˣ) :=
  characterLine (signCharacter K n)

/-- The sign lines are simple representations. -/
theorem signLine_simple (n : ℕ) : Simple (signLine K n) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (finrank_characterLine (signCharacter K n)))

/-- The sign lines at different places are not isomorphic, when `2 ≠ 0` in the field. -/
theorem eq_of_signLine_iso (h2 : (2 : K) ≠ 0) {n m : ℕ} (e : signLine K n ≅ signLine K m) :
    n = m :=
  signCharacter_injective K h2 (eq_of_characterLine_iso e)

end Signs

section ExponentTwoSimple

variable {K : Type u} [Field K] {G : Type v} [CommMonoid G]

/-- The action of an element of a commutative monoid on a representation, as an endomorphism
of the representation. -/
def fdRepActionEnd (X : FDRep K G) (g : G) : X ⟶ X where
  hom := Action.ρ X g
  comm h := by
    change Action.ρ X g * Action.ρ X h = Action.ρ X h * Action.ρ X g
    rw [← map_mul, ← map_mul, mul_comm]

/-- A simple finite-dimensional representation of a monoid has a nonzero vector. -/
theorem fdRep_exists_ne_zero_of_simple {H : Type v} [Monoid H] (X : FDRep K H) [Simple X] :
    ∃ x : X, x ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  refine id_nonzero X (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  rw [hcon x]
  exact (hcon _).trans (hcon _).symm

/-- In a simple representation of a commutative monoid all of whose elements square to one,
every element acts as the identity or as minus the identity (Schur's lemma for an
involution). -/
theorem fdRep_ρ_eq_one_or_neg_one (hG : ∀ g : G, g * g = 1) (X : FDRep K G) [Simple X] (g : G) :
    X.ρ g = 1 ∨ X.ρ g = -1 := by
  let T : X ⟶ X := fdRepActionEnd X g
  have hTT : T ≫ T = 𝟙 X := by
    apply Action.Hom.ext
    change Action.ρ X g * Action.ρ X g = 1
    rw [← map_mul, hG, map_one]
  have hprod : (𝟙 X - T) ≫ (𝟙 X + T) = 0 := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      hTT]
    abel
  have hlin : ∀ f : X ⟶ X, f = T → (f.hom.hom.hom : X →ₗ[K] X) = X.ρ g := fun f hf => by
    rw [hf]; rfl
  by_cases h1 : 𝟙 X - T = 0
  · left
    have h2 : T = 𝟙 X := (sub_eq_zero.1 h1).symm
    have h3 := hlin T rfl
    rw [h2] at h3
    exact h3.symm
  · right
    have := isIso_of_hom_simple h1
    have h2 : 𝟙 X + T = 0 := by
      rw [← cancel_epi (𝟙 X - T), hprod, comp_zero]
    have h3 : T = -𝟙 X := eq_neg_of_add_eq_zero_right h2
    have h4 := hlin T rfl
    rw [h3] at h4
    exact h4.symm

/-- Every simple finite-dimensional representation of a commutative monoid all of whose
elements square to one is isomorphic to the line of a character. -/
theorem exists_iso_characterLine_of_simple (hG : ∀ g : G, g * g = 1) (X : FDRep K G)
    [Simple X] : ∃ χ : G →* K, Nonempty (X ≅ characterLine χ) := by
  obtain ⟨v, hv⟩ := fdRep_exists_ne_zero_of_simple X
  have hc : ∀ g : G, ∃ c : K, ∀ x : X, X.ρ g x = c • x := by
    intro g
    rcases fdRep_ρ_eq_one_or_neg_one hG X g with h | h
    · exact ⟨1, fun x => by rw [h, one_smul]; rfl⟩
    · exact ⟨-1, fun x => by rw [h, neg_smul, one_smul]; rfl⟩
  choose c hc using hc
  have hinj := smul_left_injective K hv
  let χ : G →* K :=
    { toFun := c
      map_one' := hinj (by
        change c 1 • v = (1 : K) • v
        rw [← hc 1 v, map_one, one_smul]
        rfl)
      map_mul' := fun g h => hinj (by
        change c (g * h) • v = (c g * c h) • v
        rw [← hc (g * h) v, map_mul, Module.End.mul_apply, hc h v, map_smul, hc g v, smul_smul,
          mul_comm]) }
  exact ⟨χ, nonempty_iso_characterLine_of_simple χ X v hv (fun g => hc g v)⟩

end ExponentTwoSimple

section IntUnits

variable (K : Type u) [Field K]

/-- The sign character of the group `ℤˣ = {1, -1}` of order two, with values in a field. -/
def intUnitsSign : ℤˣ →* K :=
  (Int.castRingHom K : ℤ →* K).comp (Units.coeHom ℤ)

/-- The sign character sends `-1` to `-1`. -/
theorem intUnitsSign_neg_one : intUnitsSign K (-1) = -1 := by
  simp [intUnitsSign]

/-- The sign character squares to the trivial character. -/
theorem intUnitsSign_mul_self : intUnitsSign K * intUnitsSign K = 1 := by
  ext u
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [intUnitsSign]

/-- The sign character is not trivial when `2 ≠ 0` in the field. -/
theorem intUnitsSign_ne_one (h2 : (2 : K) ≠ 0) : intUnitsSign K ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h (-1)
  rw [intUnitsSign_neg_one, MonoidHom.one_apply] at h1
  apply h2
  calc (2 : K) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [h1]
    _ = 0 := by norm_num

/-- The group of order two has only two characters: the trivial one and the sign. -/
theorem monoidHom_intUnits_eq (χ : ℤˣ →* K) : χ = 1 ∨ χ = intUnitsSign K := by
  have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have h' : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by ring_nf; rw [sq, h]; ring
  rcases mul_eq_zero.1 h' with h1 | h1
  · left
    ext u
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [sub_eq_zero.1 h1, MonoidHom.one_apply]
  · right
    ext u
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [eq_neg_of_add_eq_zero_left h1, intUnitsSign_neg_one]

/-- Up to isomorphism, the simple finite-dimensional representations of the group of order
two are the trivial line and the sign line. -/
theorem fdRep_intUnits_simple_iso (X : FDRep K ℤˣ) [Simple X] :
    Nonempty (X ≅ characterLine (1 : ℤˣ →* K)) ∨
      Nonempty (X ≅ characterLine (intUnitsSign K)) := by
  obtain ⟨χ, hχ⟩ := exists_iso_characterLine_of_simple (fun u => Int.units_mul_self u) X
  rcases monoidHom_intUnits_eq K χ with rfl | rfl
  · exact Or.inl hχ
  · exact Or.inr hχ

end IntUnits

section IntUnitsSimples

variable (K : Type u) [Field K]

/-- The trivial line and the sign line of the group of order two are not isomorphic when
`2 ≠ 0` in the field. -/
theorem characterLine_intUnitsSign_not_iso (h2 : (2 : K) ≠ 0) :
    IsEmpty (characterLine (intUnitsSign K) ≅ characterLine (1 : ℤˣ →* K)) :=
  ⟨fun e => intUnitsSign_ne_one K h2 (eq_of_characterLine_iso e)⟩

/-- The tensor square of the sign line of the group of order two is isomorphic to the unit
object. -/
theorem characterLine_intUnitsSign_tensor_self :
    Nonempty (characterLine (intUnitsSign K) ⊗ characterLine (intUnitsSign K) ≅
      𝟙_ (FDRep K ℤˣ)) :=
  characterLine_tensor_iso_unit (intUnitsSign_mul_self K)

/-- The trivial line and the sign line form a list of all simple finite-dimensional
representations of the group of order two, up to isomorphism. -/
theorem fdRep_intUnits_finite_simples :
    ∃ (n : ℕ) (S : Fin n → FDRep K ℤˣ),
      (∀ i, Simple (S i)) ∧ ∀ X : FDRep K ℤˣ, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  refine ⟨2, ![characterLine (1 : ℤˣ →* K), characterLine (intUnitsSign K)], fun i => ?_,
    fun X hX => ?_⟩
  · fin_cases i
    · exact characterLine_simple _
    · exact characterLine_simple _
  · rcases fdRep_intUnits_simple_iso K X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

end IntUnitsSimples

section Finite

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a category with a finite list of simple objects containing every simple object up to
isomorphism, a family of pairwise non-isomorphic simple objects is finite. -/
theorem finite_of_finite_simples
    (h : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
    {ι : Type*} (L : ι → C) (hL : ∀ a, Simple (L a))
    (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b) : Finite ι := by
  obtain ⟨n, S, -, hS⟩ := h
  choose f hf using fun a => hS (L a) (hL a)
  refine Finite.of_injective f fun a b hab => hinj a b ?_
  obtain ⟨e⟩ := hf a
  obtain ⟨e'⟩ := hf b
  exact ⟨e ≪≫ eqToIso (congrArg S hab) ≪≫ e'.symm⟩

/-- The category of finite-dimensional representations of the group of sequences of signs, over
a field in which `2 ≠ 0`, has no finite list of simple objects containing every simple object
up to isomorphism. -/
theorem fdRep_signs_not_finite_simples (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ (n : ℕ) (S : Fin n → FDRep K (ℕ → ℤˣ)),
      (∀ i, Simple (S i)) ∧ ∀ X : FDRep K (ℕ → ℤˣ), Simple X → ∃ i, Nonempty (X ≅ S i) :=
  fun h =>
    have : Finite ℕ := finite_of_finite_simples h (signLine K) (signLine_simple K)
      fun _ _ ⟨e⟩ => eq_of_signLine_iso K h2 e
    not_finite ℕ

end Finite

end TensorCat
