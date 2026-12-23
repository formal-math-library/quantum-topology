import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar
import Canon.Lemmas.TensorCat.WittGroup.FermionCondensation
import Canon.Lemmas.TensorCat.WittGroup.FermionFour

/-!
# The classes of dimension four with a fermion are the powers of an Ising class

Products of two categories of dimension four with a fermion are, in the Witt group, of this kind;
the invariants of pointed ones multiply, and the square of an Ising category is pointed with a
primitive eighth root of unity as invariant.

* `TensorCat.NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided`: an Ising class
  has order `16`.
* `TensorCat.NondegenerateBraidedFusionCat.mem_zpowers_iff_exists_isFermionFour`: its powers are
  the classes of the categories of dimension four with a fermion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C D P : NondegenerateBraidedFusionCat.{v, v} k}

/-- A category Witt related to `P` is a member with the class of `P`. -/
private theorem exists_wittClass_eq_of_isWittRelated (L : Type (v + 1)) [Category.{v} L]
    [Preadditive L] [Linear k L] [MonoidalCategory L] [BraidedCategory L] [IsFusion k L]
    (hW : IsWittRelated k P.Obj L) :
    ∃ L₀ : NondegenerateBraidedFusionCat.{v, v} k,
      IsBraidedEquivalent k L L₀.Obj ∧ wittClass L₀ = wittClass P :=
  ⟨⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hW.2.2.2.1⟩, IsBraidedEquivalent.refl k L, (wittClass_eq_iff_isWittRelated.2 hW).symm⟩

/-- A member of dimension four with an odd invertible object has that object's self-braiding as
invariant. -/
private theorem exists_hasPointedInvariant_of_isWittRelated (L : Type (v + 1)) [Category.{v} L]
    [Preadditive L] [Linear k L] [MonoidalCategory L] [BraidedCategory L] [IsFusion k L]
    (hW : IsWittRelated k P.Obj L) (h4 : FPdimCat k L = 4) {F b : L} {ω : kˣ}
    (hF : IsInvertible F) (hFF : (β_ F F).hom = (-1 : k) • 𝟙 (F ⊗ F)) (hb : IsInvertible b)
    (hFb : (β_ F b).hom ≫ (β_ b F).hom = (-1 : k) • 𝟙 (F ⊗ b))
    (hω : (β_ b b).hom = (ω : k) • 𝟙 (b ⊗ b)) :
    ∃ L₀ : NondegenerateBraidedFusionCat.{v, v} k,
      HasPointedInvariant L₀ ω ∧ wittClass L₀ = wittClass P := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := L)
  have := IsMultitensor.monoidalLinear (k := k) (C := L)
  have hne : (-1 : k) ≠ 1 := fun h => two_ne_zero (α := k) (by linear_combination -h)
  refine ⟨⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hW.2.2.2.1⟩, ⟨?_, h4, F, b,
    nonempty_tensor_self_iso_unit_of_FPdimCat_eq_four k hF hFF hb hFb two_ne_zero h4,
    by rw [hFF, neg_one_smul], hb.simple k, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, hω⟩,
    (wittClass_eq_iff_isWittRelated.2 hW).symm⟩
  · intro Y hY
    rcases nonempty_iso_of_FPdimCat_eq_four k hF hFF hb hFb two_ne_zero h4 hY with
      ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact IsInvertible.unit.of_iso i.symm
    · exact hF.of_iso i.symm
    · exact hb.of_iso i.symm
    · exact (hF.tensor hb).of_iso i.symm
  · exact hne (doubleBraiding_scalar_eq_of_iso k hF hb e hFb (doubleBraiding_unit_eq_smul k))
  · exact hne (doubleBraiding_scalar_eq_of_iso k hF hb e hFb (doubleBraiding_fermion_self k hFF))

/-- The other simple objects of a pointed category of dimension four are odd for the fermion. -/
theorem HasPointedInvariant.exists_odd {ω : kˣ} (h : HasPointedInvariant C ω) :
    FPdimCat k C.Obj = 4 ∧ ∃ f a : C.Obj, IsInvertible f ∧
      (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f) ∧ IsInvertible a ∧
      (β_ f a).hom ≫ (β_ a f).hom = (-1 : k) • 𝟙 (f ⊗ a) ∧
      (β_ a a).hom = (ω : k) • 𝟙 (a ⊗ a) := by
  obtain ⟨hP, h4, f, a, hff, hβ, ha, ha1, haf, hω⟩ := h
  obtain ⟨e⟩ := hff
  have hf : IsInvertible f := IsInvertible.of_tensorIso e e
  have hβ' : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f) := by rw [hβ, neg_one_smul]
  refine ⟨h4, f, a, hf, hβ', hP a ha, ?_, hω⟩
  obtain ⟨a₀, ω₀, -, -, -, -, hall, -⟩ :=
    PointedFour.exists_invariant hP (hasTrivialMugerCenter_obj C) h4 ⟨e⟩ hβ
  have := IsLocallyFinite.hasKernels k C.Obj
  have := fun X Y : C.Obj => IsLocallyFinite.finite_hom (k := k) X Y
  have := (hP a ha).simple_tensor_left k a
  have hω₀ : (ω₀ : k) = ω :=
    smul_left_injective k (id_nonzero (a ⊗ a)) ((hall a ha ha1 haf).symm.trans hω)
  have hfs : Simple f := hf.simple k
  have := (hP a ha).simple_tensor_left k f
  obtain ⟨m, hm⟩ := endomorphism_simple_eq_smul_id k ((β_ a f).hom ≫ (β_ f a).hom)
  have hfa : Simple (f ⊗ a) := hf.simple_tensor_left k a
  have h1 : IsEmpty (f ⊗ a ≅ 𝟙_ C.Obj) := ⟨fun j => haf.false
    ((λ_ a).symm ≪≫ whiskerRightIso e.symm a ≪≫ α_ f f a ≪≫ whiskerLeftIso f j ≪≫ ρ_ f)⟩
  have h2 : IsEmpty (f ⊗ a ≅ f) := ⟨fun j => ha1.false
    ((λ_ a).symm ≪≫ whiskerRightIso e.symm a ≪≫ α_ f f a ≪≫ whiskerLeftIso f j ≪≫ e)⟩
  have hs := braiding_tensor_self_of_smul hβ' hω hm.symm
  rw [hall (f ⊗ a) hfa h1 h2, hω₀] at hs
  have := (hP _ hfa).simple_tensor_left k (f ⊗ a)
  have hm1 : m = -1 := by
    have h := smul_left_injective k (id_nonzero ((f ⊗ a) ⊗ (f ⊗ a))) hs
    apply mul_left_cancel₀ ω.ne_zero
    linear_combination h
  exact doubleBraiding_swap_of_smul (by rw [← hm, hm1])

/-- **The invariants of pointed categories multiply.** -/
theorem exists_hasPointedInvariant_mul {ω ω' : kˣ} (hC : HasPointedInvariant C ω)
    (hD : HasPointedInvariant D ω') :
    ∃ L : NondegenerateBraidedFusionCat.{v, v} k,
      HasPointedInvariant L (ω * ω') ∧ wittClass L = wittClass C * wittClass D := by
  obtain ⟨h4, f, a, hf, hff, ha, hfa, hω⟩ := hC.exists_odd
  obtain ⟨h4', f', a', hf', hff', ha', hfa', hω'⟩ := hD.exists_odd
  obtain ⟨P, hP⟩ := exists_isProduct C D
  obtain ⟨T, hTm, hT, hb⟩ := id hP
  obtain ⟨L, _, _, _, _, _, _, hW, hd, F, b, c1, c2, c3, c4, c5⟩ :=
    exists_isWittRelated_of_fermions_of_pointed k hT hb (hasTrivialMugerCenter_obj P) h4 h4' hf
      hff hf' hff' ha hfa hω ha' hfa' hω'
  rw [← wittClass_eq_mul hP]
  exact exists_hasPointedInvariant_of_isWittRelated L hW hd (ω := ω * ω') c1 c2 c3 c4
    (by rw [Units.val_mul]; exact c5)

/-- **Two Ising categories give a pointed one.** -/
theorem exists_hasPointedInvariant_of_isIsingBraided (hC : IsIsingBraided k C.Obj)
    (hD : IsIsingBraided k D.Obj) :
    ∃ (L : NondegenerateBraidedFusionCat.{v, v} k) (ω : kˣ),
      HasPointedInvariant L ω ∧ wittClass L = wittClass C * wittClass D := by
  obtain ⟨P, hP⟩ := exists_isProduct C D
  obtain ⟨T, hTm, hT, hb⟩ := id hP
  obtain ⟨L, _, _, _, _, _, _, hW, hd, F, b, ω, c1, c2, c3, c4, c5⟩ :=
    exists_isWittRelated_of_ising k hT hb (hasTrivialMugerCenter_obj P)
      ((isIsing_iff_FPdimCat_eq_four k).2 hC) ((isIsing_iff_FPdimCat_eq_four k).2 hD)
  have hω : ω ≠ 0 := fun h => by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := L)
    refine c3.id_tensor_ne_zero k c3 ?_
    rw [← (β_ b b).hom_inv_id, c5, h, zero_smul, zero_comp]
  rw [← wittClass_eq_mul hP]
  obtain ⟨L₀, h₀, h₁⟩ := exists_hasPointedInvariant_of_isWittRelated L hW hd
    (ω := Units.mk0 ω hω) c1 c2 c3 c4 c5
  exact ⟨L₀, _, h₀, h₁⟩

/-- **The square of an Ising category has a primitive eighth root of unity as invariant.** -/
theorem exists_hasPointedInvariant_sq_of_isIsingBraided (hC : IsIsingBraided k C.Obj) :
    ∃ (L : NondegenerateBraidedFusionCat.{v, v} k) (ω : kˣ), ω ^ 4 = -1 ∧
      HasPointedInvariant L ω ∧ wittClass L = wittClass C * wittClass C := by
  obtain ⟨P, hP⟩ := exists_isProduct C C
  obtain ⟨T, hTm, hT, hb⟩ := id hP
  obtain ⟨L, _, _, _, _, _, _, hW, hd, F, b, ω, c1, c2, c3, c4, c5, c6⟩ :=
    exists_isWittRelated_self_of_ising k (hasTrivialMugerCenter_obj P) hT hb
      ((isIsing_iff_FPdimCat_eq_four k).2 hC)
  have hω : ω ≠ 0 := fun h => by simp [h] at c6
  rw [← wittClass_eq_mul hP]
  obtain ⟨L₀, h₀, h₁⟩ := exists_hasPointedInvariant_of_isWittRelated L hW hd
    (ω := Units.mk0 ω hω) c1 c2 c3 c4 c5
  exact ⟨L₀, _, Units.ext (by simpa using c6), h₀, h₁⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The free local module on an object of square one centralizing the algebra has square one. -/
private theorem nonempty_free_tensor_self_iso_unit {A : P.Obj} [MonObj A] [IsCommMonObj A]
    [HasCoequalizers P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P.Obj, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {V : P.Obj}
    (hV : Centralize V A) (e : V ⊗ V ≅ 𝟙_ P.Obj) :
    Nonempty (LocalMod.free A V hV ⊗ LocalMod.free A V hV ≅ 𝟙_ (LocalMod A)) :=
  let F := LocalMod.freeFunctor (ObjectProperty.ι (centralizer fun Y : P.Obj => Y = A))
    fun d => ObjectProperty.FullSubcategory.property d A rfl
  let d : (centralizer fun Y : P.Obj => Y = A).FullSubcategory :=
    ⟨V, fun Y hY => (show Y = A from hY).symm ▸ hV⟩
  ⟨Functor.Monoidal.μIso F d d ≪≫ F.mapIso (ObjectProperty.isoMk _ e) ≪≫
    (Functor.Monoidal.εIso F).symm⟩

/-- **Closure under products.** The class of a product of two categories of dimension four with
fermions is that of such a category. -/
theorem exists_isFermionFour_mul (hC : IsFermionFour C) (hD : IsFermionFour D) :
    ∃ L : NondegenerateBraidedFusionCat.{v, v} k,
      IsFermionFour L ∧ wittClass L = wittClass C * wittClass D := by
  obtain ⟨h4, f, ⟨e⟩, hβ⟩ := hC
  obtain ⟨h4', f', ⟨e'⟩, hβ'⟩ := hD
  have hf : IsInvertible f := IsInvertible.of_tensorIso e e
  have hf' : IsInvertible f' := IsInvertible.of_tensorIso e' e'
  have hff : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f) := by rw [hβ, neg_one_smul]
  have hff' : (β_ f' f').hom = (-1 : k) • 𝟙 (f' ⊗ f') := by rw [hβ', neg_one_smul]
  obtain ⟨P, hP⟩ := exists_isProduct C D
  obtain ⟨T, hTm, hT, hb⟩ := id hP
  have hP0 := hasTrivialMugerCenter_obj P
  obtain ⟨A, _, _, hA, hA2, hcent, -⟩ :=
    exists_isCondensable_diagonalBoson k hT hb hf hff hf' hff' e e'
  let _ := IsLocallyFinite.toAbelian k P.Obj
  let _ : RigidCategory P.Obj := IsMultitensor.rigidCategory k P.Obj
  have : ∀ X : P.Obj, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : P.Obj, PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hP0 hA
  have hF : Centralize (T.obj (f, 𝟙_ D.Obj)) A := hcent _ (centralize_map_of_smul k hT hb
    (mul_one 1) (doubleBraiding_fermion_self k hff)
    (doubleBraiding_swap_of_smul (doubleBraiding_unit_eq_smul k)))
  have hd : FPdimCat k (LocalMod A) = 4 := by
    have h := LocalMod.FPdimCat_mul_FPdim_sq k hP0 hA
    rw [hA2, hT.FPdimCat_eq_mul, h4, h4'] at h
    linarith
  obtain ⟨L₀, hE, h₁⟩ :=
    exists_wittClass_eq_of_isWittRelated (LocalMod A) (isWittRelated_localMod k hP0 hA)
  refine ⟨L₀, ?_, h₁.trans (wittClass_eq_mul hP)⟩
  obtain ⟨G, _, hG, _⟩ := hE
  have := hG.additive
  have := hG.linear
  have hV : Nonempty (T.obj (f, 𝟙_ D.Obj) ⊗ T.obj (f, 𝟙_ D.Obj) ≅ 𝟙_ P.Obj) :=
    ⟨Functor.Monoidal.μIso T (f, 𝟙_ D.Obj) (f, 𝟙_ D.Obj) ≪≫
      T.mapIso (Iso.prod e (λ_ (𝟙_ D.Obj))) ≪≫ (Functor.Monoidal.εIso T).symm⟩
  obtain ⟨v⟩ := hV
  refine ⟨(FPdimCat_eq_of_isTensorEquivalent k ⟨G, inferInstance, hG, inferInstance⟩).symm.trans
    hd, G.obj (LocalMod.free A _ hF),
    ⟨Functor.Monoidal.μIso G _ _ ≪≫
      G.mapIso (nonempty_free_tensor_self_iso_unit hF v).some ≪≫
      (Functor.Monoidal.εIso G).symm⟩, ?_⟩
  rw [map_braiding_self_eq_smul G (s := (-1 : k)) (LocalMod.braiding_self_free_of_centralize k hF
    (by rw [hb.braiding_self_obj_eq_smul hT hff
      (show (β_ (𝟙_ D.Obj) (𝟙_ D.Obj)).hom = (1 : k) • 𝟙 _ by
        rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]), mul_one])),
    neg_one_smul]

/-- The powers of the class of an invariant are the classes of the powers of the invariant. -/
theorem exists_hasPointedInvariant_pow {ω : kˣ} (hC : HasPointedInvariant C ω) :
    ∀ n : ℕ, ∃ L : NondegenerateBraidedFusionCat.{v, v} k,
      HasPointedInvariant L (ω ^ n) ∧ wittClass L = wittClass C ^ n
  | 0 => by
    obtain ⟨L, hL⟩ := exists_hasPointedInvariant (k := k) 1 (one_pow 8)
    exact ⟨L, by rwa [pow_zero], by
      rw [pow_zero, wittClass_eq_one_iff_of_hasPointedInvariant hL]⟩
  | n + 1 => by
    obtain ⟨L, hL, h⟩ := exists_hasPointedInvariant_pow hC n
    obtain ⟨L', hL', h'⟩ := exists_hasPointedInvariant_mul hL hC
    exact ⟨L', by rwa [pow_succ], by rw [h', h, pow_succ]⟩

/-- **An Ising class has order sixteen.** -/
theorem orderOf_wittClass_of_isIsingBraided (hC : IsIsingBraided k C.Obj) :
    orderOf (wittClass C) = 16 := by
  obtain ⟨L, ω, h4, hL, hsq⟩ := exists_hasPointedInvariant_sq_of_isIsingBraided hC
  rw [← pow_two] at hsq
  have hp : ∀ n, wittClass C ^ (2 * n) = 1 ↔ ω ^ n = 1 := fun n => by
    obtain ⟨L', hL', h'⟩ := exists_hasPointedInvariant_pow hL n
    rw [pow_mul, ← hsq, ← h', wittClass_eq_one_iff_of_hasPointedInvariant hL']
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow (p := 2) (n := 3) ?_ ?_
  · rw [show 2 ^ 3 = 2 * 4 by rfl, hp, h4]
    intro h
    exact (by norm_num : (-1 : k) ≠ 1) (by simpa using congrArg Units.val h)
  · rw [show 2 ^ (3 + 1) = 2 * 8 by rfl, hp]
    exact hL.pow_eight

/-- **The classes of dimension four with a fermion are the powers of any Ising class.** -/
theorem mem_zpowers_iff_exists_isFermionFour {I₀ : NondegenerateBraidedFusionCat.{v, v} k}
    (hI : IsIsingBraided k I₀.Obj) (x : WittClass k) :
    x ∈ Subgroup.zpowers (wittClass I₀) ↔
      ∃ C : NondegenerateBraidedFusionCat.{v, v} k, IsFermionFour C ∧ wittClass C = x := by
  have hfin : IsOfFinOrder (wittClass I₀) :=
    orderOf_pos_iff.1 (by rw [orderOf_wittClass_of_isIsingBraided hI]; norm_num)
  constructor
  · intro hx
    rw [← hfin.mem_powers_iff_mem_zpowers] at hx
    obtain ⟨n, rfl⟩ := hx
    beta_reduce
    induction n with
    | zero =>
      obtain ⟨L, hL⟩ := exists_hasPointedInvariant (k := k) 1 (one_pow 8)
      exact ⟨L, hL.isFermionFour, by
        rw [pow_zero, wittClass_eq_one_iff_of_hasPointedInvariant hL]⟩
    | succ n ih =>
      obtain ⟨D, hD, h⟩ := ih
      obtain ⟨L, hL, h'⟩ := exists_isFermionFour_mul hD (isFermionFour_of_isIsingBraided hI)
      exact ⟨L, hL, by rw [h', h, pow_succ]⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨L, ζ, h4, hL, hsq⟩ := exists_hasPointedInvariant_sq_of_isIsingBraided hI
    have hP : ∀ (D : NondegenerateBraidedFusionCat.{v, v} k) (ω : kˣ),
        HasPointedInvariant D ω → wittClass D ∈ Subgroup.zpowers (wittClass I₀) := by
      intro D ω hD
      have hζ : IsPrimitiveRoot (ζ : k) 8 := by
        rw [IsPrimitiveRoot.iff_orderOf, orderOf_units]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 2)
          (by rw [show 2 ^ 2 = 4 by rfl, h4]; intro h
              exact (by norm_num : (-1 : k) ≠ 1) (by simpa using congrArg Units.val h))
          hL.pow_eight
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one
        (show ((ω : k)) ^ 8 = 1 by rw [← Units.val_pow_eq_pow_val, hD.pow_eight, Units.val_one])
      have hωi : ω = ζ ^ i := Units.ext (by rw [Units.val_pow_eq_pow_val, hi])
      obtain ⟨L', hL', h'⟩ := exists_hasPointedInvariant_pow hL i
      have hD' : HasPointedInvariant D (ζ ^ i) := hωi ▸ hD
      rw [wittClass_eq_of_hasPointedInvariant hD' hL', h', hsq]
      exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.mem_zpowers _)
        (Subgroup.mem_zpowers _)) i
    rcases hC.isPointed_or_isIsingBraided with h | h
    · obtain ⟨ω, -, hω⟩ := hC.exists_hasPointedInvariant h
      exact hP C ω hω
    · obtain ⟨L', ω, hL', h'⟩ := exists_hasPointedInvariant_of_isIsingBraided h hI
      have := hP L' ω hL'
      rw [h'] at this
      simpa using Subgroup.mul_mem _ this (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))

end NondegenerateBraidedFusionCat

end TensorCat
