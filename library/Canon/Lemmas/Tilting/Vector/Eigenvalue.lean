/-
The braiding of the square of a simple object of the category of a quantum group on the summand of
the doubled highest weight.
-/
import Canon.Lemmas.Tilting.Modular.Transparent
import Canon.Lemmas.Tilting.Vector.Simples
import Canon.Tilting.QuantumGroupRibbon

/-!
# The braiding on the Cartan square

Let `C` be the Cartan datum of a simple Lie algebra with index `D`, `s` a complex unit and
`q = s ^ D`.  In the category of the quantum group at `q` let `V` be the simple object of highest
weight `x` and `Y` the one of highest weight `x + x`, where `x + x` lies in the Weyl alcove.

* `Tilting.quantumGroupCategory.finrank_hom_tensor_self_of_hasHighestWeight`: the square of `V`
  contains `Y` once.
* `Tilting.quantumGroupCategory.comp_braiding_of_hasHighestWeight`: the braiding of the R-matrix
  acts on this summand by `s ^ (D (x, x))`, that is, by `q ^ (x, x)`.

Both come from the vectors of weight `x + x` in the tensor square of the tilting module of highest
weight `x`: they are the multiples of `m ⊗ m` for a vector `m` of weight `x`, on which only the
diagonal part of the R-matrix acts.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The sum of the highest weights of two Weyl characters occurs once in their product. -/
theorem IsFiniteType.coeff_weylCharacter_mul_add (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) :
    (C.weylCharacter x * C.weylCharacter y).coeff (x + y) = 1 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun μ ν hμ hν h => ?_,
    hC.coeff_weylCharacter_self hx, hC.coeff_weylCharacter_self hy, mul_one]
  obtain ⟨b, hb, rfl⟩ :=
    hC.exists_of_coeff_weylCharacter_ne_zero hx (Finsupp.mem_support_iff.1 hμ)
  obtain ⟨c, hc, rfl⟩ :=
    hC.exists_of_coeff_weylCharacter_ne_zero hy (Finsupp.mem_support_iff.1 hν)
  have h1 : C.toWeight (b + c) = C.toWeight 0 := by
    rw [C.toWeight_add, C.toWeight_zero, ← sub_eq_zero.2 h.symm]
    abel
  have h2 := hC.toWeight_injective h1
  have h3 : b = 0 := le_antisymm ((le_add_of_nonneg_right hc).trans_eq h2) hb
  rw [h3, zero_add] at h2
  rw [h2, h3, C.toWeight_zero, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- If the double of a weight lies in the Weyl alcove, so does the weight. -/
theorem IsSimple.mem_alcove_of_add_self_mem (hC : C.IsSimple) {ℓ : ℕ} {x : I → ℤ}
    (h : x + x ∈ C.alcove ℓ) : x ∈ C.alcove ℓ := by
  have hx : C.IsDominant x := fun i => by
    have h1 : 0 ≤ x i + x i := C.isDominant_of_mem_alcove h i
    omega
  exact hC.mem_alcove_of_add_mem hx hx h

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup

/-- **The braiding on vectors of maximal weight.**  If `m` has weight `x` in `M`, no weight of `M`
lies above `x`, and `u` has weight `y` in `N`, the braiding of the R-matrix takes `m ⊗ u` to
`s ^ (D (x, y))` times `u ⊗ m`. -/
theorem braiding_apply_tmul_of_maximal {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : RestrictedUq.IsTypeOne M.ρ) (hN : RestrictedUq.IsTypeOne N.ρ) {x y : I → ℤ} {m : M.V}
    {u : N.V} (hm : m ∈ RestrictedUq.weightSpace M.ρ x) (hu : u ∈ RestrictedUq.weightSpace N.ρ y)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace M.ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    RestrictedUq.braiding C s M.ρ N.ρ w (m ⊗ₜ[k] u) =
      ((s ^ C.scaledWeightForm x y : kˣ) : k) • (u ⊗ₜ[k] m) := by
  have h := RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC hM hN
    hw.1 (fun r t _ _ hu' => RestrictedUq.braidConjugate_E_apply_mem_weightSpace w r t hu')
    hm hu
  rw [higherPart_eq_bot_of_maximal hC N.V hmax, Submodule.mem_bot, sub_eq_zero] at h
  rw [RestrictedUq.braiding, LinearMap.comp_apply,
    RestrictedUq.rMatrix_eq_rMatrixAlong s M.ρ N.ρ hw, h, map_smul]
  rfl

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple) (s : ℂˣ)
  {x : I → ℤ}
include hC

section Module

variable {T U M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))}

/-- A homomorphism from an indecomposable tilting module of a weight `x` of the alcove is zero if
it kills the vectors of weight `x`. -/
theorem IsIndecomposableTilting.eq_zero_of_forall_weightSpace
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) (f : T ⟶ M)
    (hf : ∀ u ∈ RestrictedUq.weightSpace T.ρ x, f.1 u = 0) : f = 0 := by
  have hxd := C.isDominant_of_mem_alcove hx
  have hW := isIndecomposableTilting_weylObj C s hC.1 hxd (eq_bot_or_eq_top_of_mem_alcove C s hC hx)
  obtain ⟨φ⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC.1 hW hT
  have hv : f.1 (φ.hom.1 (weylObjEquiv C s hC.1 hxd
      (WeylModule.highestWeightVector C ℂ (s ^ C.index) x))) = 0 := by
    refine hf _ (RestrictedUq.map_weightSpace_le φ.hom.2 x (Submodule.mem_map_of_mem ?_))
    rw [← map_weightSpace_weylObjEquiv C s hC.1 hxd x]
    exact Submodule.mem_map_of_mem (WeylModule.highestWeightVector_mem_weightSpace C ℂ _ x)
  rw [← cancel_epi φ.hom, Limits.comp_zero]
  refine Hopf.FDRep.hom_ext (LinearMap.ext fun u => ?_)
  obtain ⟨a, ha⟩ := exists_action_highestWeightVector_eq C (s ^ C.index) x
    ((weylObjEquiv C s hC.1 hxd).symm u)
  have h1 := (isRepHom_weylObjEquiv C s hC.1 hxd).apply a
    (WeylModule.highestWeightVector C ℂ (s ^ C.index) x)
  rw [LinearEquiv.coe_coe] at h1
  change f.1 (φ.hom.1 u) = 0
  rw [← (weylObjEquiv C s hC.1 hxd).apply_symm_apply u, ← ha, h1, φ.hom.2.apply, f.2.apply, hv,
    map_zero]

variable (hx : x + x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
  (hT : IsIndecomposableTilting C (s ^ C.index) x T)
include hx hT

/-- The tensor square of an indecomposable tilting module of highest weight `x` has the weight
`x + x` once. -/
theorem IsIndecomposableTilting.finrank_weightSpace_tensor_self :
    Module.finrank ℂ (RestrictedUq.weightSpace (T ⊗ T).ρ (x + x)) = 1 := by
  have hxa := hC.mem_alcove_of_add_self_mem hx
  have hxd := C.isDominant_of_mem_alcove hxa
  have h1 := RestrictedUq.coeff_character (T ⊗ T).ρ (x + x)
  rw [character_tensorObj C _ T T hT.1.1 hT.1.1,
    character_of_isIndecomposableTilting_of_mem_alcove C hC _ hxa hT,
    hC.1.coeff_weylCharacter_mul_add hxd hxd] at h1
  exact_mod_cast h1.symm

variable (hU : IsIndecomposableTilting C (s ^ C.index) (x + x) U)
include hU

/-- The braiding of the R-matrix on the homomorphisms from the indecomposable tilting module of
highest weight `x + x` to the tensor square of the one of highest weight `x`. -/
theorem IsIndecomposableTilting.comp_braidingIso {w : List I} (hw : C.IsLongestWord w)
    (h h' : RestrictedUq.IsTypeOne T.ρ) (g : U ⟶ T ⊗ T) :
    g ≫ (RestrictedUq.braidingIso C s h h' hw).hom =
      ((s ^ C.scaledWeightForm x x : ℂˣ) : ℂ) • g := by
  refine sub_eq_zero.1 (hU.eq_zero_of_forall_weightSpace hC s hx _ fun u hu => ?_)
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hT.2.2.1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨m ⊗ₜ[ℂ] m, RestrictedUq.tmul_mem_weightSpace hm hm⟩ :
      RestrictedUq.weightSpace (T ⊗ T).ρ (x + x))
    (fun h => TensorCat.tmul_ne_zero_of_ne_zero hm0 hm0 (congrArg Subtype.val h))).1
    (hT.finrank_weightSpace_tensor_self hC s hx)
    ⟨g.1 u, RestrictedUq.map_weightSpace_le g.2 (x + x) (Submodule.mem_map_of_mem hu)⟩
  have hc' : g.1 u = c • (m ⊗ₜ[ℂ] m) := (congrArg Subtype.val hc).symm
  change RestrictedUq.braiding C s T.ρ T.ρ w (g.1 u) -
    ((s ^ C.scaledWeightForm x x : ℂˣ) : ℂ) • g.1 u = 0
  rw [hc', map_smul, braiding_apply_tmul_of_maximal s hC.1 hw h h' hm hm fun y hy hyx =>
    (hC.1.eq_of_sub_mem_closure (hT.2.2.2 y hy) hyx).symm, smul_comm, sub_self]

/-- Every homomorphism from the indecomposable tilting module of highest weight `x + x` to the
tensor square of the one of highest weight `x` is a multiple of any injective one. -/
theorem IsIndecomposableTilting.exists_smul_eq_of_injective {i : U ⟶ T ⊗ T}
    (hi : Function.Injective i.1) (g : U ⟶ T ⊗ T) : ∃ c : ℂ, c • i = g := by
  have hmem : ∀ (f : U ⟶ T ⊗ T), ∀ u ∈ RestrictedUq.weightSpace U.ρ (x + x),
      f.1 u ∈ RestrictedUq.weightSpace (T ⊗ T).ρ (x + x) := fun f u hu =>
    RestrictedUq.map_weightSpace_le f.2 (x + x) (Submodule.mem_map_of_mem hu)
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hU.2.2.1
  have h := (finrank_eq_one_iff_of_nonzero' (⟨i.1 m, hmem i m hm⟩ :
    RestrictedUq.weightSpace (T ⊗ T).ρ (x + x)) fun h => hm0 (hi ((congrArg Subtype.val h).trans
      (map_zero i.1).symm))).1 (hT.finrank_weightSpace_tensor_self hC s hx)
  obtain ⟨c, hc⟩ := h ⟨g.1 m, hmem g m hm⟩
  refine ⟨c, sub_eq_zero.1 (hU.eq_zero_of_forall_weightSpace hC s hx _ fun u hu => ?_)⟩
  obtain ⟨a, ha⟩ := h ⟨i.1 u, hmem i u hu⟩
  obtain rfl : a • m = u := hi ((map_smul i.1 a m).trans (congrArg Subtype.val ha))
  have hc' : c • i.1 m = g.1 m := congrArg Subtype.val hc
  change c • i.1 (a • m) - g.1 (a • m) = 0
  rw [map_smul, map_smul, smul_comm, hc', sub_self]

end Module

variable (hx : x + x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
include hx

section Functor

variable {T U : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
  (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
  (hU : IsIndecomposableTilting C (s ^ C.index) (x + x) U.obj)
include hT hU

/-- The square of the class of the indecomposable tilting module of highest weight `x` contains the
class of the one of highest weight `x + x` once. -/
theorem quantumGroupCategory.finrank_hom_functor_tensor_self :
    Module.finrank ℂ ((quantumGroupCategory.functor C (s ^ C.index)).obj U ⟶
      (quantumGroupCategory.functor C (s ^ C.index)).obj T ⊗
        (quantumGroupCategory.functor C (s ^ C.index)).obj T) = 1 := by
  obtain ⟨R, ⟨e⟩⟩ := exists_iso_prod_of_isIndecomposableTilting_add C (s ^ C.index) hC.1 hT hT hU
  let b := Hopf.FDRep.prodBicone U.obj R
  let i : U ⟶ T ⊗ T := ObjectProperty.homMk (b.inl ≫ e.inv)
  let p : T ⊗ T ⟶ U := ObjectProperty.homMk (e.hom ≫ b.fst)
  have hip : i ≫ p = 𝟙 U := ObjectProperty.hom_ext _
    ((Category.assoc _ _ _).trans ((congrArg (b.inl ≫ ·) (e.inv_hom_id_assoc b.fst)).trans
      b.inl_fst))
  have hi : Function.Injective i.hom.1 := fun u v huv => by
    have h := fun u => LinearMap.congr_fun (congrArg (fun f : U ⟶ U => f.hom.1) hip) u
    exact (h u).symm.trans ((congrArg p.hom.1 huv).trans (h v))
  refine (finrank_eq_one_iff_of_nonzero' ((quantumGroupCategory.functor C (s ^ C.index)).map i)
    fun h => ?_).2 fun f => ?_
  · obtain ⟨h1, h2⟩ := hC.coxeterNumber_le_of_zero_mem_alcove (hC.zero_mem_alcove_of_mem hx)
    have := ((quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2).2.1 _ hx).2 U hU
    refine id_nonzero ((quantumGroupCategory.functor C (s ^ C.index)).obj U) ?_
    rw [← CategoryTheory.Functor.map_id, ← hip, CategoryTheory.Functor.map_comp, h,
      Limits.zero_comp]
  · obtain ⟨g, rfl⟩ : ∃ g : U ⟶ T ⊗ T,
        (quantumGroupCategory.functor C (s ^ C.index)).map g = f :=
      (quantumGroupCategory.negligible C (s ^ C.index)).quotientFunctor_map_surjective _ _ f
    obtain ⟨c, hc⟩ := hT.exists_smul_eq_of_injective hC s hx hU hi g.hom
    exact ⟨c, ((quantumGroupCategory.negligible C (s ^ C.index)).quotientFunctor.map_smul _ _).symm
      |>.trans (congrArg (quantumGroupCategory.functor C (s ^ C.index)).map
        (ObjectProperty.hom_ext _ hc))⟩

/-- The braiding of the square of the class of the indecomposable tilting module of highest weight
`x` on the summand of highest weight `x + x`. -/
theorem quantumGroupCategory.comp_braiding_functor
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    (f : (quantumGroupCategory.functor C (s ^ C.index)).obj U ⟶
      (quantumGroupCategory.functor C (s ^ C.index)).obj T ⊗
        (quantumGroupCategory.functor C (s ^ C.index)).obj T) :
    f ≫ (β_ _ _).hom = ((s ^ C.scaledWeightForm x x : ℂˣ) : ℂ) • f := by
  obtain ⟨w, hw, hβ⟩ := hθ
  obtain ⟨g, rfl⟩ : ∃ g : U ⟶ T ⊗ T, (quantumGroupCategory.functor C (s ^ C.index)).map g = f :=
    (quantumGroupCategory.negligible C (s ^ C.index)).quotientFunctor_map_surjective _ _ f
  have h := quantumGroupCategory.isTypeOne_of_tilting C _ T.property
  have hg : g ≫ ObjectProperty.homMk (RestrictedUq.braidingIso C s h h hw).hom =
      ((s ^ C.scaledWeightForm x x : ℂˣ) : ℂ) • g :=
    ObjectProperty.hom_ext _ (hT.comp_braidingIso hC s hx hU hw h h g.hom)
  rw [(hβ T T).1]
  exact ((quantumGroupCategory.functor C (s ^ C.index)).map_comp _ _).symm.trans
    ((congrArg (quantumGroupCategory.functor C (s ^ C.index)).map hg).trans
      ((quantumGroupCategory.negligible C (s ^ C.index)).quotientFunctor.map_smul _ _))

end Functor

variable {V Y : quantumGroupCategory C (s ^ C.index)}
  (hV : quantumGroupCategory.HasHighestWeight C (s ^ C.index) x V)
  (hY : quantumGroupCategory.HasHighestWeight C (s ^ C.index) (x + x) Y)
include hV hY

/-- **The Cartan square.**  If `x + x` lies in the Weyl alcove, the square of the simple object of
highest weight `x` contains the simple object of highest weight `x + x` once. -/
theorem quantumGroupCategory.finrank_hom_tensor_self_of_hasHighestWeight :
    Module.finrank ℂ (Y ⟶ V ⊗ V) = 1 := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hV
  obtain ⟨Z', hZ', ⟨e'⟩⟩ := hY
  rw [(Linear.homCongr ℂ e' (e ⊗ᵢ e)).finrank_eq]
  exact quantumGroupCategory.finrank_hom_functor_tensor_self hC s hx hZ hZ'

/-- **The braiding on the Cartan square.**  If `x + x` lies in the Weyl alcove, the braiding of the
R-matrix at `q = s ^ D` acts on the summand of highest weight `x + x` of the square of the simple
object of highest weight `x` by `s ^ (D (x, x))`, that is, by `q ^ (x, x)`. -/
theorem quantumGroupCategory.comp_braiding_of_hasHighestWeight
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (f : Y ⟶ V ⊗ V) :
    f ≫ (β_ V V).hom = ((s ^ C.scaledWeightForm x x : ℂˣ) : ℂ) • f := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hV
  obtain ⟨Z', hZ', ⟨e'⟩⟩ := hY
  have h : (e'.inv ≫ f ≫ (e.hom ⊗ₘ e.hom)) ≫ (β_ Z Z).hom =
      ((s ^ C.scaledWeightForm x x : ℂˣ) : ℂ) • e'.inv ≫ f ≫ (e.hom ⊗ₘ e.hom) :=
    quantumGroupCategory.comp_braiding_functor hC s hx hZ hZ' hθ _
  rw [← cancel_epi e'.inv, ← cancel_mono (e.hom ⊗ₘ e.hom), Linear.comp_smul, Linear.smul_comp,
    Category.assoc e'.inv f, ← h]
  simp only [Category.assoc, BraidedCategory.braiding_naturality]

end Tilting
