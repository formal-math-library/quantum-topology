/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction
import Canon.Lemmas.SatakeTheory.CentreAutomorphism.Centre
import Canon.Lemmas.SatakeTheory.Unique.DiagonalisableGroup
import Canon.Lemmas.SatakeTheory.Unique.SimpleScalars

/-!
# Characters of the centre on simple representations

The centre `Z` of a connected reductive group `G` acts on every simple representation by a
character, and every character of `Z` arises.  A function of simple representations that is
multiplicative, that is, whose value at `U` is the product of those at `V` and `W` whenever `U` maps
nontrivially to `V ⊗ W`, is a homomorphism of these characters.

## Main definitions and results

* `SatakeTheory.ActsByCharacter i V g`: a subgroup acts on a comodule by a character.
* `SatakeTheory.exists_point_of_multiplicative`: multiplicative scalars are points of the centre.
* `SatakeTheory.exists_centralCharacters`: multiplicative functions are homomorphisms of characters.

See more: Müger, *On the center of a compact group*.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory MonoidalCategory Limits WithConv FDComod HopfAlgebra LanglandsStatement

namespace SatakeTheory

section Character

variable {k : Type u} [Field k] {A Az : Type u} [CommRing A] [HopfAlgebra k A] [CommRing Az]
  [HopfAlgebra k Az] {i : A →ₐc[k] Az} {V W : FDComod k A} {g h : Az}

/-- A simple comodule is nonzero. -/
theorem nontrivial_of_simple (V : FDComod k A) [Simple V] : Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple V))

variable (i V g) in
/-- The subgroup with functions `Az` acts on the comodule `V` by the character `g`. -/
def ActsByCharacter : Prop :=
  ∀ v : V, (i : A →ₐ[k] Az).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ[k] g

/-- A functional on the subgroup acts by its value at the character. -/
theorem ActsByCharacter.act_apply (hV : ActsByCharacter i V g) (ψ : Az →ₗ[k] k) (v : V) :
    act (ψ ∘ₗ (i : A →ₐ[k] Az).toLinearMap) V v = ψ g • v := by
  rw [FDComod.act_apply, LinearMap.lTensor_comp, LinearMap.comp_apply, hV,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The coefficients of the action are multiples of the character. -/
theorem ActsByCharacter.apply_coeffMap (hV : ActsByCharacter i V g) (ξ : V →ₗ[k] k) (v : V) :
    i (coeffMap V ξ v) = ξ v • g := by
  have e : ∀ t : V ⊗[k] A, i (TensorProduct.lid k A (ξ.rTensor A t)) =
      TensorProduct.lid k Az (ξ.rTensor Az ((i : A →ₐ[k] Az).toLinearMap.lTensor V t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v a => simp
  rw [coeffMap_apply, e, hV, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- Comodules with a nonzero map have the same character. -/
theorem ActsByCharacter.eq_of_hom (hV : ActsByCharacter i V g) (hW : ActsByCharacter i W h)
    {f : V ⟶ W} (hf : f ≠ 0) : g = h := by
  obtain ⟨v, hv⟩ : ∃ v, Hom.toLinearMap f v ≠ 0 := by
    by_contra! h0
    exact hf (hom_ext (LinearMap.ext h0))
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k hv
  have := (hV.apply_coeffMap (ξ ∘ₗ Hom.toLinearMap f) v).symm.trans
    ((congrArg i (coeffMap_hom f ξ v).symm).trans (hW.apply_coeffMap ξ _))
  rwa [LinearMap.comp_apply, hξ, one_smul, one_smul] at this

/-- The character of a tensor product. -/
theorem ActsByCharacter.tensor (hV : ActsByCharacter i V g) (hW : ActsByCharacter i W h) :
    ActsByCharacter i (V ⊗ W) (g * h) := fun (x : V ⊗[k] W) => by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.add_tmul]
  | tmul v w =>
    refine (LinearMap.congr_fun (lTensor_comp_mulTensor (M := V) (N := W) (i : A →ₐ[k] Az))
      (V.coact v ⊗ₜ[k] W.coact w)).trans ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, hV, hW, mulTensor_tmul]

/-- The trivial character. -/
theorem actsByCharacter_unit : ActsByCharacter i (𝟙_ (FDComod k A)) 1 := fun (c : k) => by
  refine (congrArg _ (unitObj_coact_apply c)).trans ?_
  rw [LinearMap.lTensor_tmul]
  exact congrArg _ (map_one i)

/-- Characters are group-like. -/
theorem ActsByCharacter.isGroupLikeElem [Nontrivial V] (hV : ActsByCharacter i V g) :
    IsGroupLikeElem k g := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k hv
  have hg : i (coeffMap V ξ v) = g := by rw [hV.apply_coeffMap, hξ, one_smul]
  have key : ∀ t : V ⊗[k] A, TensorProduct.map (i : A →ₐ[k] Az).toLinearMap
      (i : A →ₐ[k] Az).toLinearMap (TensorProduct.lid k (A ⊗[k] A) (ξ.rTensor (A ⊗[k] A)
        (TensorProduct.assoc k V A A (V.coact.rTensor A t)))) =
      g ⊗ₜ[k] i (TensorProduct.lid k A (ξ.rTensor A t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul w b =>
      have e : ∀ s : V ⊗[k] A, TensorProduct.map (i : A →ₐ[k] Az).toLinearMap
          (i : A →ₐ[k] Az).toLinearMap (TensorProduct.lid k (A ⊗[k] A) (ξ.rTensor (A ⊗[k] A)
            (TensorProduct.assoc k V A A (s ⊗ₜ[k] b)))) =
          i (TensorProduct.lid k A (ξ.rTensor A s)) ⊗ₜ[k] i b := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul u a => simp [TensorProduct.smul_tmul']
      rw [LinearMap.rTensor_tmul, e, ← coeffMap_apply, hV.apply_coeffMap]
      simp [TensorProduct.smul_tmul']
  constructor
  · rw [← hg, CoalgHomClass.counit_comp_apply, counit_coeffMap, hξ]
  · have h := key (V.coact v)
    rw [coassoc_apply, ← comul_lid_rTensor, ← coeffMap_apply, hg] at h
    rw [← h, ← hg]
    exact (CoalgHomClass.map_comp_comul_apply i _).symm

/-- **The centre acts on a simple comodule by a character.** -/
theorem exists_actsByCharacter [IsAlgClosed k] (hi : IsCentreInclusion i) (V : FDComod k A)
    [Simple V] : ∃ g, ActsByCharacter i V g := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! h0
    exact id_nonzero V (hom_ext (LinearMap.ext h0))
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k hv₀
  refine ⟨i (coeffMap V ξ v₀), fun v => sub_eq_zero.1
    (eq_zero_of_forall_rid_lTensor_eq_zero _ fun ψ => ?_)⟩
  have hψ : act (ψ ∘ₗ (i : A →ₐ[k] Az).toLinearMap) V ∈ homSubmodule V V :=
    (commutesWithCoaction_iff _ V).1 ((isCentralPoint_iff_commutesWithCoaction
      (toConv (i : A →ₐ[k] Az))).1 ((hi.2.2 Az (i : A →ₐ[k] Az)).1 fun a ha => ha) V) ψ
  have : FiniteDimensional k (V ⟶ V) := inferInstanceAs (Module.Finite k (homSubmodule V V))
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (ofHom _ hψ)
  have hc' : ∀ w, act (ψ ∘ₗ (i : A →ₐ[k] Az).toLinearMap) V w = c • w := fun w =>
    (LinearMap.congr_fun (congrArg Hom.toLinearMap hc) w).symm
  have hg : ψ (i (coeffMap V ξ v₀)) = c := by
    refine (apply_act V ξ (ψ ∘ₗ (i : A →ₐ[k] Az).toLinearMap) v₀).symm.trans ?_
    rw [hc', map_smul, hξ, smul_eq_mul, mul_one]
  refine (TensorProduct.rid k V).injective ?_
  rw [map_sub, map_sub, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hg, map_zero, sub_eq_zero,
    ← hc', FDComod.act_apply, LinearMap.lTensor_comp, LinearMap.comp_apply]

end Character

section Semisimple

variable {k : Type u} [Field k] [IsAlgClosed k] {A Az : Type u} [CommRing A] [HopfAlgebra k A]
  [CommRing Az] [HopfAlgebra k Az] {i : A →ₐc[k] Az} [TensorCat.IsSemisimple (FDComod k A)]

/-- The functions on the centre are spanned by the characters of simple comodules. -/
theorem span_character_eq_top (hi : IsCentreInclusion i) :
    Submodule.span k {g : Az | ∃ (V : FDComod k A) (_ : Simple V), ActsByCharacter i V g} = ⊤ := by
  refine eq_top_iff.2 fun b _ => ?_
  obtain ⟨a, rfl⟩ := hi.1 b
  obtain ⟨M, ha⟩ := exists_mem_coeffSpan (k := k) a
  obtain ⟨n, S, j, p, hS, hjp⟩ := exists_simple_sum M
  suffices h : coeffSpan M ≤ (Submodule.span k {g : Az | ∃ (V : FDComod k A) (_ : Simple V),
      ActsByCharacter i V g}).comap (i : A →ₐ[k] Az).toLinearMap from h ha
  refine iSup_le fun ξ => ?_
  rintro _ ⟨v, rfl⟩
  have hv : v = ∑ l, Hom.toLinearMap (j l) (Hom.toLinearMap (p l) v) := by
    have h := LinearMap.congr_fun (congrArg Hom.toLinearMap hjp) v
    rw [toLinearMap_sum, LinearMap.sum_apply] at h
    exact h.symm
  rw [hv, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  have := hS l
  obtain ⟨g, hg⟩ := exists_actsByCharacter hi (S l)
  rw [coeffMap_hom]
  refine (Submodule.mem_comap).2 ?_
  refine (hg.apply_coeffMap _ _).symm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨S l, hS l, hg⟩

/-- Every group-like function on the centre is the character of a simple comodule. -/
theorem exists_simple_actsByCharacter (hi : IsCentreInclusion i) {g : Az}
    (hg : IsGroupLikeElem k g) : ∃ (V : FDComod k A) (_ : Simple V), ActsByCharacter i V g := by
  by_contra h
  have hind : LinearIndepOn k id (insert g {g : Az | ∃ (V : FDComod k A) (_ : Simple V),
      ActsByCharacter i V g}) := linearIndepOn_isGroupLikeElem.mono fun x hx => by
    rcases hx with rfl | ⟨V, _, hV⟩
    · exact hg
    · have := nontrivial_of_simple V
      exact hV.isGroupLikeElem
  refine hind.notMem_span_of_insert h ?_
  rw [Set.image_id, span_character_eq_top hi]
  exact Submodule.mem_top

omit [IsAlgClosed k] in
/-- Multiplicative scalars on the simple comodules are the values of a point of the centre. -/
theorem exists_point_of_multiplicative (hi : IsCentreInclusion i) (c : FDComod k A → k)
    (hc₀ : ∀ (S : FDComod k A) [Simple S], c S ≠ 0)
    (hc : ∀ (S T U : FDComod k A) [Simple S] [Simple T] [Simple U] (f : S ⟶ T ⊗ U), f ≠ 0 →
      c S = c T * c U) :
    ∃ z : Az →ₐ[k] k, ∀ (V : FDComod k A) [Simple V] (g : Az), ActsByCharacter i V g →
      z g = c V := by
  obtain ⟨η, hη, hηc⟩ := exists_isMonoidal_endId c hc₀ hc
  obtain ⟨⟨χ, hχ⟩, he⟩ := monoidalEndIdEquiv.surjective ⟨η, hη⟩
  have hact : ∀ M, Hom.toLinearMap (η.app M) = act χ.toLinearMap M := fun M =>
    congrArg (fun e : {η : 𝟭 (FDComod k A) ⟶ 𝟭 (FDComod k A) // NatTrans.IsMonoidal η} =>
      Hom.toLinearMap (e.1.app M)) he.symm
  have hcen : IsCentralPoint (toConv χ) := (isCentralPoint_iff_commutesWithCoaction _).2 fun M =>
    (commutesWithCoaction_iff _ M).2 fun ψ => by
      have e : ψ ∘ₗ χ.toLinearMap = ψ 1 • χ.toLinearMap := LinearMap.ext fun a => by
        change ψ (χ a) = ψ 1 * χ a
        rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      have e' : act (ψ 1 • χ.toLinearMap) M = ψ 1 • Hom.toLinearMap (η.app M) := by
        rw [hact, act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul, act]
      rw [ofConv_toConv, e, e']
      exact Submodule.smul_mem _ _ (η.app M).2
  have hker : RingHom.ker (i : A →ₐ[k] Az).toRingHom ≤ RingHom.ker χ.toRingHom :=
    fun a ha => (hi.2.2 k χ).2 hcen a ha
  obtain ⟨z, hz⟩ : ∃ z : Az →ₐ[k] k, z.comp (i : A →ₐ[k] Az) = χ :=
    ⟨_, AlgHom.liftOfSurjective_comp _ hi.1 _ hker⟩
  refine ⟨z, fun V _ g hV => ?_⟩
  have := nontrivial_of_simple V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine smul_left_injective k hv ((hV.act_apply z.toLinearMap v).symm.trans ?_)
  rw [← AlgHom.comp_toLinearMap, hz, ← hact, hηc]
  rfl

section Multiplicative

variable [CharZero k] {Λ : Type*} [CommMonoid Λ] {l : FDComod k A → Λ}
  (hl : ∀ (V : FDComod k A), Simple V → IsUnit (l V))
  (hmul : ∀ U V W : FDComod k A, Simple U → Simple V → Simple W →
    ∀ f : U ⟶ V ⊗ W, f ≠ 0 → l U = l V * l W)

include hl hmul in
/-- A multiplicative function of simple comodules depends only on their characters. -/
theorem eq_of_actsByCharacter (hi : IsCentreInclusion i) {V W : FDComod k A} [hV : Simple V]
    [hW : Simple W] {g : Az} (hVg : ActsByCharacter i V g) (hWg : ActsByCharacter i W g) :
    l V = l W := by
  classical
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_hom_units_apply_ne_one k (x := (hl V hV).unit / (hl W hW).unit)
    fun h => hne (congrArg Units.val (div_eq_one.1 h))
  let c : FDComod k A → k := fun S => if h : Simple S then φ (hl S h).unit else 1
  have hc : ∀ (S : FDComod k A) [h : Simple S], c S = φ (hl S h).unit := fun S h => dif_pos h
  obtain ⟨z, hz⟩ := exists_point_of_multiplicative hi c (fun S _ => hc S ▸ Units.ne_zero _)
    fun S T U hS hT hU f hf => by
      rw [hc, hc, hc, ← Units.val_mul, ← map_mul]
      exact congrArg (fun x => (φ x : k)) (Units.ext (hmul S T U hS hT hU f hf))
  have h := (hz V g hVg).symm.trans (hz W g hWg)
  rw [hc, hc] at h
  exact hφ (by rw [map_div, div_eq_one, Units.ext h])

include hl hmul in
/-- **A multiplicative function of simple comodules is a character of the group of characters of
the centre.** -/
theorem exists_hom_of_multiplicative (hi : IsCentreInclusion i) :
    ∃ m : GroupLike k Az →* Λ, ∀ (V : FDComod k A) (_ : Simple V) (g : GroupLike k Az),
      ActsByCharacter i V g.val → m g = l V := by
  choose S hS hSg using fun g : GroupLike k Az => exists_simple_actsByCharacter hi g.2
  have key : ∀ (V : FDComod k A) (_ : Simple V) (g : GroupLike k Az),
      ActsByCharacter i V g.val → l (S g) = l V := fun V hV g hVg =>
    eq_of_actsByCharacter hl hmul hi (hV := hS g) (hSg g) hVg
  refine ⟨{ toFun := fun g => l (S g), map_one' := ?_, map_mul' := fun g h => ?_ }, key⟩
  · have h1 : l (𝟙_ _) = l (𝟙_ _) * l (𝟙_ _) :=
      hmul (𝟙_ _) (𝟙_ _) (𝟙_ _) inferInstance inferInstance inferInstance (λ_ (𝟙_ _)).inv
        fun h => id_nonzero (𝟙_ (FDComod k A)) (by
          rw [← (λ_ (𝟙_ (FDComod k A))).inv_hom_id, h, zero_comp])
    refine (key (𝟙_ _) inferInstance 1 actsByCharacter_unit).trans ?_
    exact (hl (𝟙_ _) inferInstance).mul_left_cancel (h1.symm.trans (mul_one _).symm)
  · have := hS g
    have := hS h
    obtain ⟨U, hU, u, hu⟩ := exists_simple_hom_ne_zero (M := S g ⊗ S h) fun h0 => by
      have : Subsingleton (S g ⊗ S h : FDComod k A) := ⟨fun x y => by
        have h1 := LinearMap.congr_fun (congrArg Hom.toLinearMap ((IsZero.iff_id_eq_zero _).1 h0))
        exact (h1 x).trans (h1 y).symm⟩
      have h2 := finrank_tensorObj (S g) (S h)
      rw [Module.finrank_zero_of_subsingleton] at h2
      exact mul_ne_zero (finrank_ne_zero_of_simple (S g)) (finrank_ne_zero_of_simple (S h)) h2.symm
    obtain ⟨x, hx⟩ := exists_actsByCharacter hi U
    obtain rfl := hx.eq_of_hom ((hSg g).tensor (hSg h)) hu
    exact (key U hU (g * h) hx).trans (hmul U (S g) (S h) hU (hS g) (hS h) u hu)

end Multiplicative

end Semisimple

/-- **Central characters.** The characters of the centre of a connected reductive group are those
of a product of cyclic groups, the centre acts on every simple representation by one of them, and
every multiplicative function of simple representations comes from these characters. -/
theorem exists_centralCharacters {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
    {Az : Type u} [CommRing Az] [HopfAlgebra k Az] {i : A →ₐc[k] Az} (hi : IsCentreInclusion i) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (n : ι → ℕ)
      (e : AddMonoidAlgebra k (∀ j, ZMod (n j)) ≃ₐc[k] Az) (χ : FDComod k A → ∀ j, ZMod (n j)),
      (∀ V : FDComod k A, Simple V → ∀ v : V,
        (i : A →ₐ[k] Az).toLinearMap.lTensor V (V.coact v) =
          v ⊗ₜ[k] e (AddMonoidAlgebra.single (χ V) 1)) ∧
      ∀ {Λ : Type (u + 1)} [CommMonoid Λ] (l : FDComod k A → Λ), (∀ V, Simple V → IsUnit (l V)) →
        (∀ U V W : FDComod k A, Simple U → Simple V → Simple W →
          ∀ f : U ⟶ V ⊗ W, f ≠ 0 → l U = l V * l W) →
        ∃ m : Multiplicative (∀ j, ZMod (n j)) →* Λ,
          ∀ V : FDComod k A, Simple V → m (.ofAdd (χ V)) = l V := by
  classical
  have := hA.isSemisimple_comod
  have : Algebra.FiniteType k Az := .of_surjective (i : A →ₐ[k] Az) hi.1
  have hgl : ∀ V : FDComod k A, Simple V → ∃ g : GroupLike k Az, ActsByCharacter i V g.val :=
    fun V hV => by
      have := nontrivial_of_simple V
      obtain ⟨g, hg⟩ := exists_actsByCharacter hi V
      exact ⟨⟨g, hg.isGroupLikeElem⟩, hg⟩
  obtain ⟨ι, _, _, n, e, c, hc⟩ := exists_bialgEquiv_piZMod (k := k) (B := Az)
    (eq_top_iff.2 ((span_character_eq_top hi).ge.trans (Submodule.span_mono fun g ⟨V, hV, hg⟩ => by
      have := nontrivial_of_simple V
      exact hg.isGroupLikeElem)))
  choose! g hg using hgl
  refine ⟨ι, inferInstance, inferInstance, n, e, fun V => (c (g V)).toAdd, fun V hV v => ?_,
    fun l hl hmul => ?_⟩
  · rw [hc, hg V hV v]
  · obtain ⟨m, hm⟩ := exists_hom_of_multiplicative hl hmul hi
    exact ⟨m.comp c.symm.toMonoidHom, fun V hV =>
      (congrArg m (c.symm_apply_apply (g V))).trans (hm V hV (g V) (hg V hV))⟩

end SatakeTheory

end
