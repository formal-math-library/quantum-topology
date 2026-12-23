/-
A category Morita equivalent to the graded vector spaces of a perfect group with trivial
centre is not the vector spaces and has no faithful grading of prime order.
-/
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.VecGModule.Frobenius
import Canon.Lemmas.TensorCat.VecGModule.NotVec
import Canon.TensorCat.Morita
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Categories Morita equivalent to `Vec_G`, for a perfect group `G` with trivial centre

Let `G` be a non-trivial finite group and `k` an algebraically closed field. A category `D`
that is Morita equivalent to `VecG k 1` is the dual category `E` of an exact module category
`M` over `VecG k 1`, with the opposite tensor product.

* `not_isTensorEquivalent_fgModuleCat_of_isMoritaEquivalent_vecG`: `D` is not the category of
  vector spaces. Otherwise every object of `E` would be a sum of copies of the unit, which
  forces `G` to be trivial (`subsingleton_of_forall_iso_unit_biproduct`).
* `not_isFaithful_of_isMoritaEquivalent_vecG_of_perfect`: if `G` is perfect with trivial
  centre and `k` has characteristic zero, `D` has no faithful grading by a group of prime
  order. Such a grading passes to `E`, and a non-trivial character of the grading group gives
  a monoidal natural automorphism `θ` of the identity functor of `E` that is a scalar
  different from `1` on some non-zero object `F`. But `θ` is the identity on `regEnd` because
  the centre of `G` is trivial, on `adEnd` because `G` is perfect, and then on every natural
  transformation from a functor `δ_y ⊙ₗ -` to `F`, one of which is not zero.

Since a solvable fusion category is Morita equivalent to one that is the vector spaces or has
a faithful grading of prime order, `VecG k 1` is not solvable for such a group.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace TensorCat

namespace VecGModule

open groupCohomology VecG

section Transport

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]
  {D : Type u₃} [Category.{v₃} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A grading by a commutative group of the dual category of a module category with the
opposite tensor product is a grading of the dual category itself, with the same homogeneous
objects: the product of the degrees of two objects does not depend on their order. -/
private def gradingUnmop {Z : Type*} [Group Z] (hZ : ∀ a b : Z, a * b = b * a)
    (γ : Grading Z (ModuleEnd k C M)ᴹᵒᵖ) : Grading Z (ModuleEnd k C M) :=
  Grading.ofTensorAdditive
    (component := fun g => fun X => γ.component g (MonoidalOpposite.mop X))
    (tensor_mem := by
      intro g h X Y hX hY
      have h1 := γ.tensor_mem hY hX
      rw [hZ h g] at h1
      exact h1)
    (eq_zero_of_ne := by
      intro g h hgh X Y hX hY f
      exact congrArg Quiver.Hom.unmop (γ.eq_zero_of_ne hgh hX hY f.mop))
    (exists_decomposition := fun X => by
      have : (unmopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
      obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (MonoidalOpposite.mop X)
      exact ⟨n, d, fun i => (Y i).unmop, (unmopFunctor (ModuleEnd k C M)).mapBicone b, hY,
        ⟨isBilimitOfPreserves (unmopFunctor (ModuleEnd k C M)) hb⟩,
        ⟨(unmopFunctor (ModuleEnd k C M)).mapIso e⟩⟩)
    (biproduct_mem := by
      intro g n Y b hb hY
      have : (mopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
      exact γ.biproduct_mem g ((mopFunctor (ModuleEnd k C M)).mapBicone b)
        (isBilimitOfPreserves (mopFunctor (ModuleEnd k C M)) hb) hY)

/-- If a category whose unit object has scalar endomorphisms is tensor equivalent to the dual
category of a module category with the opposite tensor product, then the unit of the dual
category has scalar endomorphisms and is not zero. -/
theorem unit_end_of_isTensorEquivalent_mop
    (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ)
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    (∀ f : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M), ∃ c : k, f = c • 𝟙 _) ∧
      𝟙 (𝟙_ (ModuleEnd k C M)) ≠ 0 := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k D (ModuleEnd k C M)ᴹᵒᵖ).1 h
  have hb : Function.Bijective (algebraMap k (End (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ))) :=
    bijective_algebraMap_end_unit_of_equivalence k e hD
  constructor
  · intro f
    obtain ⟨c, hc⟩ := hb.2 f.mop
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hc
    exact (congrArg Quiver.Hom.unmop hc).symm
  · intro h0
    have h1 : algebraMap k (End (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)) 1 =
        algebraMap k (End (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)) 0 := by
      rw [map_one, map_zero]
      exact Quiver.Hom.unmop_inj h0
    exact one_ne_zero (hb.1 h1)

/-- A faithful grading by a commutative group passes along a tensor equivalence to the dual
category of a module category with the opposite tensor product, and from there to the dual
category itself. -/
theorem exists_grading_of_isTensorEquivalent_mop {Z : Type*} [Group Z]
    (hZ : ∀ a b : Z, a * b = b * a) (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ)
    (γ : Grading Z D) (hγ : γ.IsFaithful) :
    ∃ γ' : Grading Z (ModuleEnd k C M), γ'.IsFaithful := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k D (ModuleEnd k C M)ᴹᵒᵖ).1 h
  refine ⟨gradingUnmop hZ (γ.map e.functor), fun g => ?_⟩
  obtain ⟨X, hX, hX0⟩ := (γ.map_isFaithful_iff e.functor).2 hγ g
  refine ⟨X.unmop, hX, fun h0 => hX0 ?_⟩
  rw [IsZero.iff_id_eq_zero] at h0 ⊢
  exact Quiver.Hom.unmop_inj h0

/-- If a category that is tensor equivalent to the finite-dimensional vector spaces is tensor
equivalent to the dual category of a module category with the opposite tensor product, then
every object of the dual category is a finite direct sum of copies of its unit object. -/
theorem exists_bicone_unit_of_isTensorEquivalent_fgModuleCat
    (h₁ : IsTensorEquivalent k D (FGModuleCat.{w} k))
    (h₂ : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) (F : ModuleEnd k C M) :
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ (ModuleEnd k C M))),
      Nonempty b.IsBilimit ∧ Nonempty (F ≅ b.pt) := by
  obtain ⟨F₁, _, ⟨_, -, _, -, -⟩, _⟩ := h₁
  obtain ⟨F₂, _, ⟨_, -, _, -, -⟩, _⟩ := h₂
  have iF : F₂.asEquivalence.functor.Monoidal := ‹F₂.Monoidal›
  have iG : F₂.asEquivalence.inverse.Monoidal := F₂.asEquivalence.inverseMonoidal
  have : (mopFunctor (ModuleEnd k C M)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv (ModuleEnd k C M)).isEquivalence_functor
  have : F₂.asEquivalence.functor.Additive := ‹F₂.Additive›
  have : (mopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
  -- every object of `D` is a finite direct sum of copies of the unit object
  have hD : ∀ X : D, ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ D)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := fun X =>
    exists_bicone_unit_of_map F₁ (Functor.Monoidal.εIso F₁)
      ⟨_, fgModuleCatBasisBicone (F₁.obj X), ⟨fgModuleCatBasisBiconeIsBilimit _⟩, ⟨Iso.refl _⟩⟩
  -- the fully faithful additive functor `F ↦ F₂⁻¹ (mop F)` reflects this property
  exact exists_bicone_unit_of_map (mopFunctor (ModuleEnd k C M) ⋙ F₂.asEquivalence.inverse)
    (Functor.Monoidal.εIso F₂.asEquivalence.inverse) (hD _)

end Transport

/-- A group of prime order has a non-trivial character with values in an algebraically closed
field of characteristic zero. -/
theorem exists_monoidHom_apply_ne_one_of_prime_card (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] {Z : Type*} [Group Z] [Finite Z] (hp : (Nat.card Z).Prime) :
    ∃ (χ : Z →* kˣ) (a : Z), χ a ≠ 1 := by
  have : Fact (Nat.card Z).Prime := ⟨hp⟩
  have : IsCyclic Z := isCyclic_of_prime_card (p := Nat.card Z) rfl
  let _ : CommGroup Z := IsCyclic.commGroup
  have : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.1 hp.one_lt
  obtain ⟨a, ha⟩ := exists_ne (1 : Z)
  have : NeZero (Monoid.exponent Z) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Z : ℕ) : k) := ⟨by exact_mod_cast NeZero.ne _⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Z k ha
  exact ⟨χ, a, hχ⟩

/-- A category that is Morita equivalent to the graded vector spaces of a non-trivial finite
group, over an algebraically closed field, is not tensor equivalent to the vector spaces. -/
theorem not_isTensorEquivalent_fgModuleCat_of_isMoritaEquivalent_vecG (k : Type w) [Field k]
    [IsAlgClosed k] {G : Type} [Group G] [Finite G] [Nontrivial G]
    {D : Type u₃} [Category.{v₃} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hM : IsMoritaEquivalent k (VecG k (1 : mulCocycles₃ G kˣ)) D) :
    ¬ IsTensorEquivalent k D (FGModuleCat.{w} k) := by
  classical
  intro hvec
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨-, hD, M, _, _, _, _, hMex, hEq⟩ := hM
  obtain ⟨hE, hM⟩ := unit_end_of_isTensorEquivalent_mop hEq hD.unit_end
  have hsub : Subsingleton G := subsingleton_of_forall_iso_unit_biproduct hM
    (fun F => exists_bicone_unit_of_isTensorEquivalent_fgModuleCat hvec hEq F)
  exact not_subsingleton G hsub

/-- **No faithful grading of prime order.** Let `G` be a finite group with trivial centre that
is equal to its commutator subgroup, and `k` an algebraically closed field of characteristic
zero. A category that is Morita equivalent to the graded vector spaces of `G` has no faithful
grading by a group with a prime number of elements. -/
theorem not_isFaithful_of_isMoritaEquivalent_vecG_of_perfect (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] {G : Type} [Group G] [Finite G]
    (hZ : ∀ z : G, (∀ x : G, x * z = z * x) → z = 1) (hP : commutator G = ⊤)
    {D : Type u₃} [Category.{v₃} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hM : IsMoritaEquivalent k (VecG k (1 : mulCocycles₃ G kˣ)) D)
    {Z : Type} [Group Z] [Finite Z] (hp : (Nat.card Z).Prime) (γ : Grading Z D) :
    ¬ γ.IsFaithful := by
  classical
  intro hγ
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨-, hD, M, _, _, _, _, hMex, hEq⟩ := hM
  obtain ⟨hE, hM⟩ := unit_end_of_isTensorEquivalent_mop hEq hD.unit_end
  have hZc : ∀ a b : Z, a * b = b * a := by
    have : Fact (Nat.card Z).Prime := ⟨hp⟩
    have := isCyclic_of_prime_card (α := Z) (p := Nat.card Z) rfl
    intro a b
    exact IsCyclic.commGroup.mul_comm a b
  obtain ⟨γ', hγ'⟩ := exists_grading_of_isTensorEquivalent_mop hZc hEq γ hγ
  obtain ⟨χ, a, hχ⟩ := exists_monoidHom_apply_ne_one_of_prime_card k hp
  obtain ⟨F, hF, hF0⟩ := hγ' a
  have : Fintype Z := Fintype.ofFinite Z
  let θ := γ'.twist χ
  have hR : θ.app (regEnd k G M) = 𝟙 _ := twist_app_regEnd hE hM hZ θ
  have hQ : θ.app (adEnd k G M) = 𝟙 _ := twist_app_adEnd hP θ hR
  obtain ⟨y, ν, hν⟩ := exists_natTrans_single_ne_zero hE F hF0
  have h1 : ν ≫ ModuleEnd.natTrans (θ.app F) = ν := comp_twist_of_adEnd θ hR hQ y ν
  have h2 : θ.app F = (χ a : k) • 𝟙 F := γ'.twist_app_of_mem χ hF
  rw [h2, ModuleEnd.natTrans_smul, ModuleEnd.natTrans_id, Linear.comp_smul,
    Category.comp_id] at h1
  have h3 : ((χ a : k) - 1) • ν = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact hχ (Units.ext (sub_eq_zero.1 h4))
  · exact hν h4

end VecGModule

end TensorCat
