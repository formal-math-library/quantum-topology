/-
One-dimensional representations of a Hopf algebra and the tensor product of two characters; the
group algebra `ℂ[ℤ/4]`, where the square of the character `χ` is a third simple representation.
-/
import Canon.Lemmas.RingTheory.HopfAlgebra.CyclicFour
import Canon.Lemmas.RingTheory.HopfAlgebra.LabelMultiplicity
import Canon.Lemmas.RingTheory.HopfAlgebra.GoodSubsemigroup

/-!
# Characters as representations, and a label set that is not closed under fusion

Let `U` be an algebra over a field `k`.

* `FDRep.isSimpleModule_of_finrank_eq_one`: a representation of dimension one is simple.
* `FDRep.ofCharacter χ`: the representation of a character `χ : U → k` on `k`; for a bialgebra
  a group-like element `a` acts on `ofCharacter χ ⊗ ofCharacter ψ` by `χ a * ψ a`
  (`FDRep.tensor_ofCharacter_ρ`).
* `FDRep.eq_of_iso_of_ρ_eq_smul`: isomorphic non-zero representations on which an element acts by
  scalars have the same scalar.
* `RepresentationSemiring.exists_add_closed_not_mem`: a simple representation that is isomorphic
  to no member of a finite set `L` of simple representations is not a direct sum of members of
  `L`.
* For a pivotal element with value `1` over a field of characteristic zero, the quantum dimension
  is the dimension, only the zero class is bad, and the additive closure `A` of a set of good
  representations is its own good part, each `x` in `A` being `x + 0` in exactly one way
  (`RepresentationSemiring.goodPart_sInter_add_closed`,
  `RepresentationSemiring.existsUnique_add_of_val_eq_one`).

In `ℂ[ℤ/4]` (`HopfAlgebra.CyclicFour`) the trivial representation and the character `χ`,
`χ g = i`, form the set `chiLabels`.  Its members are simple, good for the pivotal element `1`
and not isomorphic, but `χ ⊗ χ`, on which `g` acts by `-1`, is a good simple representation
isomorphic to neither (`CyclicFour.exists_add_closed_not_mem_chiLabels`).
-/

universe u v

open CategoryTheory

noncomputable section

namespace HopfAlgebra

namespace FDRep

section Algebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

/-- A representation of dimension one is simple: a non-zero subrepresentation is a non-zero
subspace of a line. -/
theorem isSimpleModule_of_finrank_eq_one (X : FDRep k U) (h : Module.finrank k X = 1) :
    letI := Module.compHom X X.ρ.toRingHom
    IsSimpleModule U X := by
  let _ := Module.compHom X X.ρ.toRingHom
  have hsmul (c : k) (x : X) : algebraMap k U c • x = c • x := by
    show X.ρ (algebraMap k U c) x = c • x
    rw [AlgHom.commutes]
    rfl
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h' => ?_⟩, eq_bot_or_eq_top := fun p => ?_ }
  · have h1 : v ∈ (⊤ : Submodule U X) := Submodule.mem_top
    rw [← h', Submodule.mem_bot] at h1
    exact hv h1
  · by_cases hp : p = ⊥
    · exact Or.inl hp
    · refine Or.inr (Submodule.eq_top_iff'.2 fun y => ?_)
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
      obtain ⟨c, rfl⟩ := hspan x
      obtain ⟨d, rfl⟩ := hspan y
      have hc : c ≠ 0 := fun h0 => hx0 (by rw [h0, zero_smul])
      have hy := p.smul_mem (algebraMap k U (d * c⁻¹)) hx
      rw [hsmul, smul_smul, inv_mul_cancel_right₀ hc] at hy
      exact hy

/-- The representation of a character `χ : U → k` on `k`: `a` acts by the scalar `χ a`. -/
def ofCharacter (χ : U →ₐ[k] k) : FDRep k U where
  carrier := k
  ρ := (Algebra.ofId k (Module.End k k)).comp χ

theorem ofCharacter_ρ_apply (χ : U →ₐ[k] k) (a : U) (x : ofCharacter χ) :
    (ofCharacter χ).ρ a x = χ a • x :=
  Module.algebraMap_end_apply k k k (χ a) x

theorem finrank_ofCharacter (χ : U →ₐ[k] k) : Module.finrank k (ofCharacter χ) = 1 :=
  Module.finrank_self k

/-- Isomorphic non-zero representations on which `a` acts by the scalars `c` and `d`: then
`c = d`. -/
theorem eq_of_iso_of_ρ_eq_smul {X Y : FDRep k U} [Nontrivial X] (e : X ≅ Y) (a : U) {c d : k}
    (hX : ∀ x : X, X.ρ a x = c • x) (hY : ∀ y : Y, Y.ρ a y = d • y) : c = d := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h := LinearMap.congr_fun (e.hom.comm a) x
  simp only [LinearMap.comp_apply] at h
  rw [hX, hY, map_smul] at h
  have hex : e.hom.toLinearMap x ≠ 0 := fun h0 => hx (by
    have h1 : e.inv.toLinearMap (e.hom.toLinearMap x) = x :=
      LinearMap.congr_fun (congrArg Hom.toLinearMap e.hom_inv_id) x
    rw [h0, map_zero] at h1
    exact h1.symm)
  exact smul_left_injective k hex h

end Algebra

section Bialgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]

/-- A group-like element acts on a tensor product of representations factor by factor. -/
theorem tensor_ρ_of_isGroupLikeElem (X Y : FDRep k U) {a : U} (ha : IsGroupLikeElem k a) :
    (X.tensor Y).ρ a = TensorProduct.map (X.ρ a) (Y.ρ a) := by
  show Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map X.ρ Y.ρ (Bialgebra.comulAlgHom k U a)) = _
  rw [Bialgebra.comulAlgHom_apply, ha.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul]
  refine TensorProduct.ext' fun x y => ?_
  simp only [Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    TensorProduct.map_tmul]

/-- On the tensor product of two characters a group-like element `a` acts by `χ a * ψ a`. -/
theorem tensor_ofCharacter_ρ (χ ψ : U →ₐ[k] k) {a : U} (ha : IsGroupLikeElem k a)
    (z : (ofCharacter χ).tensor (ofCharacter ψ)) :
    ((ofCharacter χ).tensor (ofCharacter ψ)).ρ a z = (χ a * ψ a) • z := by
  have h : TensorProduct.map ((ofCharacter χ).ρ a) ((ofCharacter ψ).ρ a) =
      (χ a * ψ a) • LinearMap.id := TensorProduct.ext' fun x y => by
    rw [TensorProduct.map_tmul, ofCharacter_ρ_apply, ofCharacter_ρ_apply,
      TensorProduct.smul_tmul_smul]
    rfl
  exact LinearMap.congr_fun ((tensor_ρ_of_isGroupLikeElem _ _ ha).trans h) z

/-- The tensor product of two characters has dimension one. -/
theorem finrank_tensor_ofCharacter (χ ψ : U →ₐ[k] k) :
    Module.finrank k ((ofCharacter χ).tensor (ofCharacter ψ)) = 1 := by
  show Module.finrank k (TensorProduct k k k) = 1
  rw [Module.finrank_tensorProduct, Module.finrank_self, mul_one]

end Bialgebra

section Hopf

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- For a pivotal element with value `1` the quantum dimension is the dimension. -/
theorem quantumDimension_of_val_eq_one {g : PivotalElement k U} (hg : g.val = 1)
    (X : FDRep k U) : quantumTrace g (𝟙 X) = Module.finrank k X := by
  show LinearMap.trace k X (X.ρ g.val ∘ₗ LinearMap.id) = _
  rw [hg, map_one, LinearMap.comp_id, LinearMap.trace_one]

/-- A representation of dimension one is good for a pivotal element with value `1`. -/
theorem isGood_of_finrank_eq_one {g : PivotalElement k U} (hg : g.val = 1) (X : FDRep k U)
    (h : Module.finrank k X = 1) : X.IsGood g :=
  ⟨isSimpleModule_of_finrank_eq_one X h, by
    rw [quantumDimension_of_val_eq_one hg, h, Nat.cast_one]
    exact one_ne_zero⟩

end Hopf

end FDRep

namespace RepresentationSemiring

open FDRep (classOf exists_classOf_eq classOf_eq_classOf_iff)

section Bialgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]


/-- A simple representation `Z` that is isomorphic to no member of a finite set `L` of simple
representations is not a direct sum of members of `L`: the classes that receive no non-zero
morphism from `Z` contain `0` and the members of `L` and are closed under direct sums, and the
class of `Z` is not among them. -/
theorem exists_add_closed_not_mem (L : Finset (FDRep k U))
    (hs : ∀ a ∈ L, letI := Module.compHom a a.ρ.toRingHom; IsSimpleModule U a) {Z : FDRep k U}
    (hZ : letI := Module.compHom Z Z.ρ.toRingHom; IsSimpleModule U Z)
    (hiso : ∀ a ∈ L, ¬ Nonempty (Z ≅ a)) :
    ∃ S : Set (Hopf.RepSemiring.Carrier k U), 0 ∈ S ∧
      (∀ a ∈ L, (FDRep.classOf a) ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (FDRep.classOf Z) ∉ S := by
  refine ⟨{x | homRank Z x = 0}, map_zero (homRank Z), fun a ha => ?_, fun x hx y hy => ?_,
    fun h => ?_⟩
  · exact FDRep.homRank_eq_zero_of_simple hZ (hs a ha) (hiso a ha)
  · exact (map_add (homRank Z) x y).trans (by rw [hx, hy])
  · exact (FDRep.homRank_self_pos hZ).ne' h

end Bialgebra

section Hopf

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]


/-- The zero class is bad for every pivotal element. -/
theorem zero_mem_badPart_of_zero_mem (g : PivotalElement k U) {R : Set (Hopf.RepSemiring.Carrier k U)}
    (h0 : 0 ∈ R) : 0 ∈ badPart g R := by
  refine ⟨h0, fun X hX f => ?_⟩
  obtain ⟨e⟩ := (classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).1 hX
  have : Subsingleton (FDRep.trivial (k := k) (U := U) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton X :=
    ⟨fun x y => by
      have hx : e.inv.toLinearMap (e.hom.toLinearMap x) = x :=
        LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.hom_inv_id) x
      have hy : e.inv.toLinearMap (e.hom.toLinearMap y) = y :=
        LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.hom_inv_id) y
      rw [← hx, ← hy, Subsingleton.elim (e.hom.toLinearMap x) (e.hom.toLinearMap y)]⟩
  have hf : X.ρ g.val ∘ₗ f.toLinearMap = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [FDRep.quantumTrace, hf, map_zero]

/-- For a pivotal element with value `1` over a field of characteristic zero only the zero class
is bad: the quantum dimension of a bad representation, its dimension, vanishes. -/
theorem eq_zero_of_mem_badPart_of_val_eq_one [CharZero k] {g : PivotalElement k U}
    (hg : g.val = 1) {R : Set (Hopf.RepSemiring.Carrier k U)} {y : Hopf.RepSemiring.Carrier k U}
    (hy : y ∈ badPart g R) : y = 0 := by
  obtain ⟨X, rfl⟩ := exists_classOf_eq y
  have h : FDRep.quantumTrace g (𝟙 X) = 0 := hy.2 X rfl (𝟙 X)
  rw [FDRep.quantumDimension_of_val_eq_one hg, Nat.cast_eq_zero] at h
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  have : Subsingleton (FDRep.trivial (k := k) (U := U) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).2
    ⟨FDRep.isoMk (LinearEquiv.ofSubsingleton X (FDRep.trivial (k := k) (U := U) PUnit)) fun _ =>
      LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- The additive closure of a set `L` of good representations is its own good part. -/
theorem goodPart_sInter_add_closed (g : PivotalElement k U) (L : Finset (FDRep k U))
    (hL : ∀ a ∈ L, a.IsGood g) :
    (insert 0 (goodSubsemigroup g (⋂₀ {S : Set (Hopf.RepSemiring.Carrier k U) | 0 ∈ S ∧
      (∀ a ∈ L, (FDRep.classOf a) ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S}) : Set _)) =
    ⋂₀ {S : Set (Hopf.RepSemiring.Carrier k U) | 0 ∈ S ∧
      (∀ a ∈ L, (FDRep.classOf a) ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S} := by
  rw [insert_zero_goodSubsemigroup]
  refine Set.Subset.antisymm (fun x hx => Set.mem_sInter.1 hx _
    ⟨Set.mem_sInter.2 fun _ hS => hS.1, fun _ _ hX => hX, fun x hx y hy =>
      Set.mem_sInter.2 fun S hS => hS.2.2 x (Set.mem_sInter.1 hx S hS) y
        (Set.mem_sInter.1 hy S hS)⟩) fun x hx => Set.mem_sInter.1 hx _
    ⟨Set.mem_sInter.2 fun _ hS => hS.1, fun a ha => Set.mem_sInter.2 fun _ hS =>
      hS.2.1 a (hL a ha) (Set.mem_sInter.2 fun _ hT => hT.2.1 a ha), fun x hx y hy =>
      Set.mem_sInter.2 fun S hS => hS.2.2 x (Set.mem_sInter.1 hx S hS) y
        (Set.mem_sInter.1 hy S hS)⟩

/-- For a pivotal element with value `1` over a field of characteristic zero, every `x` in a set
`A` of classes that contains `0` is `x + 0`, and in no other way the sum of an element of `A`
and a bad element of `A`. -/
theorem existsUnique_add_of_val_eq_one [CharZero k] {g : PivotalElement k U} (hg : g.val = 1)
    {A : Set (Hopf.RepSemiring.Carrier k U)} (h0 : 0 ∈ A) {x : Hopf.RepSemiring.Carrier k U}
    (hx : x ∈ A) :
    ∃! p : Hopf.RepSemiring.Carrier k U × Hopf.RepSemiring.Carrier k U,
      p.1 ∈ A ∧ p.2 ∈ badPart g A ∧ x = p.1 + p.2 := by
  refine ⟨(x, 0), ⟨hx, zero_mem_badPart_of_zero_mem g h0, (add_zero x).symm⟩, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨-, hp₂, hxp⟩
  obtain rfl : p₂ = 0 := eq_zero_of_mem_badPart_of_val_eq_one hg hp₂
  rw [hxp, add_zero]

end Hopf

end RepresentationSemiring

namespace CyclicFour

/-- The pivotal element `1` of the commutative Hopf algebra `ℂ[ℤ/4]`. -/
def pivotalOne : PivotalElement ℂ C4 where
  val := 1
  isGroupLikeElem := IsGroupLikeElem.one
  antipode_antipode x := by rw [one_mul, antipode_one, mul_one, antipode_antipode]

theorem isGroupLikeElem_g : IsGroupLikeElem ℂ g :=
  MonoidAlgebra.isGroupLikeElem_of (R := ℂ) _

/-- The representation of `ℂ[ℤ/4]` on `ℂ` by the character `χ`: the generator `g` acts by `i`. -/
def chiRep : FDRep ℂ C4 := FDRep.ofCharacter chi

theorem chiRep_ρ_g (x : chiRep) : chiRep.ρ g x = Complex.I • x :=
  (FDRep.ofCharacter_ρ_apply chi g x).trans (by rw [chi_g]; rfl)

theorem trivial_ρ_g (x : FDRep.trivial (k := ℂ) (U := C4) ℂ) :
    (FDRep.trivial (k := ℂ) (U := C4) ℂ).ρ g x = (1 : ℂ) • x :=
  (FDRep.ofCharacter_ρ_apply (Bialgebra.counitAlgHom ℂ C4) g x).trans (by
    rw [Bialgebra.counitAlgHom_apply, isGroupLikeElem_g.counit_eq_one]; rfl)

/-- On `χ ⊗ χ` the generator `g` acts by `i * i = -1`. -/
theorem tensor_chiRep_ρ_g (z : chiRep.tensor chiRep) :
    (chiRep.tensor chiRep).ρ g z = (-1 : ℂ) • z :=
  (FDRep.tensor_ofCharacter_ρ chi chi isGroupLikeElem_g z).trans (by
    rw [chi_g, Complex.I_mul_I]; rfl)

theorem finrank_tensor_chiRep : Module.finrank ℂ (chiRep.tensor chiRep) = 1 :=
  FDRep.finrank_tensor_ofCharacter chi chi

theorem nontrivial_tensor_chiRep : Nontrivial (chiRep.tensor chiRep) :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_tensor_chiRep]; exact one_pos)

/-- `χ ⊗ χ` is not the trivial representation: `g` acts by `-1` and by `1`. -/
theorem not_nonempty_tensor_chiRep_iso_trivial :
    ¬ Nonempty (chiRep.tensor chiRep ≅ FDRep.trivial (k := ℂ) (U := C4) ℂ) := fun ⟨e⟩ => by
  have := nontrivial_tensor_chiRep
  have h : (-1 : ℂ) = 1 := FDRep.eq_of_iso_of_ρ_eq_smul e g tensor_chiRep_ρ_g trivial_ρ_g
  norm_num at h

/-- `χ ⊗ χ` is not `χ`: `g` acts by `-1` and by `i`. -/
theorem not_nonempty_tensor_chiRep_iso_chiRep :
    ¬ Nonempty (chiRep.tensor chiRep ≅ chiRep) := fun ⟨e⟩ => by
  have := nontrivial_tensor_chiRep
  have h : (-1 : ℂ) = Complex.I := FDRep.eq_of_iso_of_ρ_eq_smul e g tensor_chiRep_ρ_g chiRep_ρ_g
  have h' := congrArg Complex.re h
  norm_num at h'

/-- The trivial representation is not isomorphic to `χ`: `g` acts by `1` and by `i`. -/
theorem not_nonempty_trivial_iso_chiRep :
    ¬ Nonempty (FDRep.trivial (k := ℂ) (U := C4) ℂ ≅ chiRep) := fun ⟨e⟩ => by
  have hn : Nontrivial (FDRep.trivial (k := ℂ) (U := C4) ℂ) := inferInstanceAs (Nontrivial ℂ)
  have h1 : (1 : ℂ) = Complex.I := FDRep.eq_of_iso_of_ρ_eq_smul e g trivial_ρ_g chiRep_ρ_g
  have h' := congrArg Complex.re h1
  norm_num at h'

open Classical in
/-- The set `{1, χ}` of representations of `ℂ[ℤ/4]`. -/
def chiLabels : Finset (FDRep ℂ C4) := {FDRep.trivial ℂ, chiRep}

theorem mem_chiLabels {a : FDRep ℂ C4} : a ∈ chiLabels ↔ a = FDRep.trivial ℂ ∨ a = chiRep := by
  classical
  rw [chiLabels, Finset.mem_insert, Finset.mem_singleton]

theorem trivial_mem_chiLabels : FDRep.trivial ℂ ∈ chiLabels := mem_chiLabels.2 (Or.inl rfl)

theorem chiRep_mem_chiLabels : chiRep ∈ chiLabels := mem_chiLabels.2 (Or.inr rfl)

/-- The members of `{1, χ}` have dimension one. -/
theorem finrank_of_mem_chiLabels {a : FDRep ℂ C4} (ha : a ∈ chiLabels) :
    Module.finrank ℂ a = 1 := by
  rcases mem_chiLabels.1 ha with rfl | rfl
  · exact Module.finrank_self ℂ
  · exact FDRep.finrank_ofCharacter chi

/-- The members of `{1, χ}` are good for the pivotal element `1`. -/
theorem isGood_of_mem_chiLabels {a : FDRep ℂ C4} (ha : a ∈ chiLabels) : a.IsGood pivotalOne :=
  FDRep.isGood_of_finrank_eq_one rfl a (finrank_of_mem_chiLabels ha)

/-- `χ ⊗ χ` is good for the pivotal element `1`. -/
theorem isGood_tensor_chiRep : (chiRep.tensor chiRep).IsGood pivotalOne :=
  FDRep.isGood_of_finrank_eq_one rfl _ finrank_tensor_chiRep

/-- `χ ⊗ χ` is isomorphic to no member of `{1, χ}`. -/
theorem not_nonempty_tensor_chiRep_iso_of_mem {a : FDRep ℂ C4} (ha : a ∈ chiLabels) :
    ¬ Nonempty (chiRep.tensor chiRep ≅ a) := by
  rcases mem_chiLabels.1 ha with rfl | rfl
  · exact not_nonempty_tensor_chiRep_iso_trivial
  · exact not_nonempty_tensor_chiRep_iso_chiRep

/-- `χ ⊗ χ` is not a direct sum of copies of `1` and `χ`: a set of classes contains `0`, `1` and
`χ`, is closed under direct sums and misses `χ ⊗ χ`. -/
theorem exists_add_closed_not_mem_chiLabels :
    ∃ S : Set (Hopf.RepSemiring.Carrier ℂ C4), 0 ∈ S ∧
      (∀ a ∈ chiLabels, (FDRep.classOf a) ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
      (FDRep.classOf (chiRep.tensor chiRep)) ∉ S :=
  RepresentationSemiring.exists_add_closed_not_mem chiLabels
    (fun _ ha => (isGood_of_mem_chiLabels ha).1) isGood_tensor_chiRep.1
    fun _ ha => not_nonempty_tensor_chiRep_iso_of_mem ha

end CyclicFour

end HopfAlgebra
