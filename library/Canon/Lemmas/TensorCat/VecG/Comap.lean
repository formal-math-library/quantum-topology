/-
Restriction of graded vector spaces with twisted associator to the kernel of a
homomorphism.
-/
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.GradingTransport
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Solvable

/-!
# Pulling a cocycle back, and the trivial component of a grading of `Vec_G^ω`

A homomorphism `f : H →* G` of groups pulls a 3-cocycle `ω` on `G` back to a 3-cocycle on
`H`, and relabelling degrees along `f` is the change of group functor
`TensorCat.VecG.pushforward` from `Vec_H` with the pulled back cocycle to `Vec_G^ω`.

* `groupCohomology.mulCocycles₃.comap f ω`: the pulled back cocycle.
* `TensorCat.VecG.CocycleHom.ofComap f ω`: `f` as a homomorphism compatible with the
  cocycles `comap f ω` and `ω`.
* `TensorCat.VecG.isTensorEquivalent_comap_ker`: for a homomorphism `φ : G →* Z`, the
  component of degree `1` of the grading defined by `φ` is tensor equivalent to `Vec` of
  the kernel of `φ` with the restricted cocycle.
* `TensorCat.VecG.isTensorEquivalent_comap_ker_degHom`: the same for an arbitrary grading
  and the kernel of its degree homomorphism.
* `TensorCat.VecG.exists_hom_isTensorEquivalent_comap_ker`: the same for a grading of any
  category tensor equivalent to `Vec_G^ω`.
* `TensorCat.VecG.isSolvable_of_grading`: the group `G` is solvable when a category tensor
  equivalent to `Vec_G^ω` is graded by a solvable group and the component of degree `1` is
  only tensor equivalent to `Vec` of solvable groups.
* `TensorCat.VecG.exists_grading_zmod_of_isSolvable`: for a non-trivial finite solvable
  group `G`, a faithful grading of `Vec_G^ω` by a cyclic group whose component of degree
  `1` is `Vec` of a subgroup with fewer elements.
-/

universe u v v' w u₁ v₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace groupCohomology

variable {H G M : Type*} [Group H] [Group G] [CommGroup M]

/-- A 3-cocycle composed with a group homomorphism in each argument is a 3-cocycle. -/
theorem IsMulCocycle₃B.comp_hom {ω : G → G → G → M} (h : IsMulCocycle₃B ω) (f : H →* G) :
    IsMulCocycle₃B fun a b c => ω (f a) (f b) (f c) := by
  intro a b c d
  simpa only [map_mul] using h (f a) (f b) (f c) (f d)

/-- The pullback of a 3-cocycle on `G` along a group homomorphism `f : H →* G`: the
3-cocycle `(a, b, c) ↦ ω (f a) (f b) (f c)` on `H`. -/
def mulCocycles₃.comap (f : H →* G) (ω : mulCocycles₃ G M) : mulCocycles₃ H M :=
  ⟨fun a b c => ω.1 (f a) (f b) (f c), (groupCohomology.mem_mulCocycles₃.1 ω.2).comp_hom f⟩

theorem mulCocycles₃.comap_apply (f : H →* G) (ω : mulCocycles₃ G M) (a b c : H) :
    (mulCocycles₃.comap f ω).1 a b c = ω.1 (f a) (f b) (f c) := rfl

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

/-- A group homomorphism is compatible with a cocycle and its pullback. -/
def CocycleHom.ofComap {k : Type u} [CommRing k] {H : Type v'} [Group H] {G : Type v}
    [Group G] (f : H →* G) (ω : mulCocycles₃ G kˣ) :
    CocycleHom (mulCocycles₃.comap f ω) ω where
  toMonoidHom := f
  map_cocycle _ _ _ := rfl

variable {k : Type u} [Field k] {G : Type v} [Group G] {Z : Type w} [Group Z]
  (φ : G →* Z) (ω : mulCocycles₃ G kˣ)

/-- Relabelling along the inclusion of the kernel of `φ` gives objects of degree `1` for the
grading defined by `φ`. -/
theorem fibre_one_pushforward_ker (X : VecG k (mulCocycles₃.comap φ.ker.subtype ω)) :
    fibre φ 1 ((pushforward (CocycleHom.ofComap φ.ker.subtype ω)).obj X) :=
  fun i => MonoidHom.mem_ker.1 (X.deg i).2

/-- Every object of degree `1` for the grading defined by `φ` is, up to isomorphism, a
relabelling of an object graded by the kernel of `φ`. -/
theorem exists_iso_pushforward_ker {Y : VecG k ω} (hY : fibre φ 1 Y) :
    ∃ X, Nonempty ((pushforward (CocycleHom.ofComap φ.ker.subtype ω)).obj X ≅ Y) :=
  ⟨Obj.of k _ Y.ι fun i => ⟨Y.deg i, MonoidHom.mem_ker.2 (hY i)⟩,
    ⟨monoIso (Equiv.refl Y.ι) (fun _ => rfl) (fun _ => 1)⟩⟩

/-- For a homomorphism `φ : G →* Z`, the component of degree `1` of the grading of `Vec_G^ω`
defined by `φ` is tensor equivalent to `Vec` of the kernel of `φ` with the restricted
cocycle. -/
theorem isTensorEquivalent_comap_ker :
    IsTensorEquivalent k (VecG k (mulCocycles₃.comap φ.ker.subtype ω))
      ((gradingOfHom (k := k) (ω := ω) φ).component 1).FullSubcategory := by
  have := pushforward_full (CocycleHom.ofComap (k := k) φ.ker.subtype ω)
    (Subgroup.subtype_injective _)
  exact SubcategoryLift.isTensorEquivalent ((gradingOfHom (k := k) (ω := ω) φ).component 1)
    (pushforward (CocycleHom.ofComap φ.ker.subtype ω)) (fibre_one_pushforward_ker φ ω)
    (fun _ hY => exists_iso_pushforward_ker φ ω hY)

/-- For any grading `γ` of `Vec_G^ω` by a group `Z`, the component of degree `1` is tensor
equivalent to `Vec` of the kernel of the degree homomorphism of `γ`, with the restricted
cocycle. -/
theorem isTensorEquivalent_comap_ker_degHom (γ : Grading Z (VecG k ω)) :
    IsTensorEquivalent k (VecG k (mulCocycles₃.comap (degHom γ).ker.subtype ω))
      (γ.component 1).FullSubcategory := by
  have := pushforward_full (CocycleHom.ofComap (k := k) (degHom γ).ker.subtype ω)
    (Subgroup.subtype_injective _)
  exact SubcategoryLift.isTensorEquivalent (γ.component 1)
    (pushforward (CocycleHom.ofComap (degHom γ).ker.subtype ω))
    (fun X => (component_iff_degHom γ 1 _).2 (fibre_one_pushforward_ker (degHom γ) ω X))
    (fun Y hY => exists_iso_pushforward_ker (degHom γ) ω ((component_iff_degHom γ 1 Y).1 hY))

section Transport

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Every grading `γ` of a category tensor equivalent to `Vec_G^ω` comes from a homomorphism
`ψ` from `G` to the grading group: the component of degree `1` is tensor equivalent to `Vec`
of the kernel of `ψ` with the restricted cocycle, and `ψ` is onto when `γ` is faithful. -/
theorem exists_hom_isTensorEquivalent_comap_ker (γ : Grading Z C)
    (e : IsTensorEquivalent k C (VecG k ω)) :
    ∃ ψ : G →* Z, (γ.IsFaithful → Function.Surjective ψ) ∧
      IsTensorEquivalent k (γ.component 1).FullSubcategory
        (VecG k (mulCocycles₃.comap ψ.ker.subtype ω)) := by
  obtain ⟨F, hM, hF, hE⟩ := e
  have := hF.additive
  have := hF.linear
  exact ⟨degHom (γ.map F), fun hγ => degHom_surjective _ ((γ.map_isFaithful_iff F).2 hγ),
    (γ.isTensorEquivalent_component_one_map F).trans_right
      (isTensorEquivalent_comap_ker_degHom ω (γ.map F)).symm⟩

/-- Let a category tensor equivalent to `Vec_G^ω` be graded by a solvable group, with
component of degree `1` tensor equivalent to a category `D`. If every group `H` such that
`D` is tensor equivalent to some `Vec_H^{ω'}` is solvable, then `G` is solvable: the kernel
of the degree homomorphism is such a group `H`. -/
theorem isSolvable_of_grading (γ : Grading Z C) (hZ : Group.IsSolvable Z)
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory)
    (ih : ∀ (H : Type v) [Group H] (ω' : mulCocycles₃ H kˣ),
      IsTensorEquivalent k D (VecG k ω') → Group.IsSolvable H)
    (e : IsTensorEquivalent k C (VecG k ω)) : Group.IsSolvable G := by
  obtain ⟨ψ, -, hψ⟩ := exists_hom_isTensorEquivalent_comap_ker ω γ e
  have hK : Group.IsSolvable ψ.ker := ih _ _ (hD.trans_left hψ)
  exact Group.isSolvable_of_ker_le_range ψ.ker.subtype ψ (by rw [Subgroup.range_subtype])

end Transport

section Cyclic

/-- A non-trivial finite solvable group has a homomorphism onto a non-trivial cyclic
group. -/
theorem exists_surjective_zmod_of_isSolvable (G : Type v) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (n : ℕ) (φ : G →* Multiplicative (ZMod n)), 1 < n ∧ Function.Surjective φ := by
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  have hA : Nontrivial (Abelianization G) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hlt.ne (QuotientGroup.subgroup_eq_top_of_subsingleton _ h)
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Abelianization G)
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton (Abelianization G) e.toEquiv.subsingleton
  obtain ⟨i⟩ := hι
  refine ⟨n i, (Pi.evalMonoidHom _ i).comp (e.toMonoidHom.comp Abelianization.of), hn i, ?_⟩
  exact (Function.surjective_eval i).comp
    (e.surjective.comp (QuotientGroup.mk'_surjective (commutator G)))

/-- The kernel of a homomorphism onto a non-trivial group has fewer elements. -/
theorem card_ker_lt [Finite G] [Nontrivial Z] (hφ : Function.Surjective φ) :
    Nat.card φ.ker < Nat.card G := by
  refine lt_of_le_of_ne (Subgroup.card_le_card_group _) fun h => ?_
  have htop : φ.ker = ⊤ := Subgroup.eq_top_of_card_eq _ h
  obtain ⟨z, hz⟩ := exists_ne (1 : Z)
  obtain ⟨g, rfl⟩ := hφ z
  exact hz (MonoidHom.mem_ker.1 (htop ▸ Subgroup.mem_top g))

/-- For a non-trivial finite solvable group `G`, the category `Vec_G^ω` has a faithful
grading by a finite cyclic group whose component of degree `1` is `Vec` of a subgroup with
fewer elements, the kernel of a homomorphism onto the cyclic group, with the restricted
cocycle. -/
theorem exists_grading_zmod_of_isSolvable [Finite G] [Nontrivial G]
    (hG : Group.IsSolvable G) :
    ∃ (n : ℕ) (_ : NeZero n) (ψ : G →* Multiplicative (ZMod n)),
      Nat.card ψ.ker < Nat.card G ∧ (gradingOfHom (k := k) (ω := ω) ψ).IsFaithful ∧
      IsTensorEquivalent k (VecG k (mulCocycles₃.comap ψ.ker.subtype ω))
        ((gradingOfHom (k := k) (ω := ω) ψ).component 1).FullSubcategory := by
  obtain ⟨n, ψ, hn, hψ⟩ := exists_surjective_zmod_of_isSolvable G
  have : Fact (1 < n) := ⟨hn⟩
  exact ⟨n, ⟨by omega⟩, ψ, card_ker_lt ψ hψ, (gradingOfHom_isFaithful_iff ψ).2 hψ,
    isTensorEquivalent_comap_ker ψ ω⟩

end Cyclic

end VecG

end TensorCat
