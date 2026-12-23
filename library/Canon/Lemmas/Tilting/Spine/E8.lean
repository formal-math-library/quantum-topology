/-
The exception of Andersen's criterion: the tilting modules of `E₈` at `ℓ = 30`.
-/
import Canon.Lemmas.RootSystem.E8Chain
import Canon.Lemmas.Tilting.E8.HighestRootTilting
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.General.SummandNegligible
import Canon.Lemmas.Tilting.General.TraceNegligible
import Canon.Lemmas.Tilting.Linkage.Singular
import Canon.Lemmas.Tilting.Spine.Translation

/-!
# The tilting modules of `E₈` at `ℓ = 30`

Let `C` be the Cartan datum of the simple Lie algebra of type `E₈` and let `ζ = s ^ C.index` be
a unit with `ζ ^ 2` of order `30`, the Coxeter number.  The Weyl alcove is `{0}` and its upper
wall carries no weight, so the walk over the alcoves that proves Andersen's criterion in the
other cases (every regular dominant weight outside the alcove lies above a wall of its alcove
with a dominant weight on it) does not start: the alcove of the highest root `θ = ϖ₈` can only
be entered through that wall.  This file proves the criterion for `E₈` at `ℓ = 30` along a
chain of five alcoves:

* `Tilting.stronglyLinkedAt_highestRoot_of_cartan_eq_E₈`: the Weyl factors of the indecomposable
  tilting module `T(θ)` are `θ` and `0`, both strongly linked to `θ`;
* `Tilting.stronglyLinkedAt_single_of_cartan_eq_E₈`: strong linkage passes along the chain
  `ϖ₈, ϖ₁, ϖ₇, ϖ₂, ϖ₆, ϖ₃, ϖ₅, ϖ₃ + ϖ₈, ϖ₄` of
  `CartanDatum.exists_wall_weight_between_of_cartan_eq_E₈` by the corrected form of Sawin's
  Lemma 11, so that each of `T(ϖ₇), T(ϖ₆), T(ϖ₅), T(ϖ₄)` is a direct summand of `T(x) ⊗ T(γ)`
  with `x` on a wall;
* `Tilting.id_mem_negligible_of_cartan_eq_E₈`: the identity of every indecomposable tilting
  module of nonzero highest weight is negligible.  The modules of `ϖ₁, ϖ₂, ϖ₃` have highest
  weights on walls, the module `T(θ)` has quantum dimension zero
  (`Tilting.trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_cartan_eq_E₈`), the other
  fundamental weights are reached by the chain, and a nonzero dominant weight is the sum of a
  fundamental weight and a dominant weight.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- In `E₈` all Weyl factors of an indecomposable tilting module whose highest weight is the
highest root `θ = ϖ₈` are strongly linked to `θ` at `ℓ = 30`: they are `θ` and `0`, the dot
reflection of `θ` in the wall of `θ` at level `30`. -/
theorem stronglyLinkedAt_highestRoot_of_cartan_eq_E₈ (hC : C.IsSimple) (e : I ≃ Fin 8)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (ζ : kˣ)
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ (Pi.single (e.symm 7) 1) T) {κ : I → ℤ}
    (hκ : C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0) :
    C.StronglyLinkedAt 30 κ (Pi.single (e.symm 7) 1) := by
  have hθ := C.toWeight_highestRoot_of_cartan_eq_E₈ e he
  obtain ⟨hκd, hκle⟩ := (weylMultiplicity_character_of_isIndecomposableTilting C ζ hC.1 hT).2 κ hκ
  rw [← hθ] at hκle ⊢
  rcases C.eq_zero_or_eq_toWeight_highestRoot_of_cartan_eq_E₈ e he hκd hκle with rfl | rfl
  · have hroot : C.highestRoot ∈ C.positiveRoots := by
      rw [C.highestRoot_eq_of_cartan_eq_E₈ e he]
      refine ⟨(CartanDatum.isGreatest_roots_of_cartan_apply_eq_E₈ he).1, fun i => ?_⟩
      change (0 : ℤ) ≤ ![2, 3, 4, 6, 5, 4, 3, 2] (e i)
      generalize e i = j
      revert j
      decide
    have hpair : C.corootPairing C.highestRoot (C.toWeight C.highestRoot + C.rho) = 31 := by
      rw [C.corootPairing_highestRoot_add_rho_of_cartan_eq_E₈ e he, hθ]
      simp
    refine CartanDatum.StronglyLinkedAt.of_wallReflection (β := C.highestRoot) (n := 30)
      ((CartanDatum.isWallAt_thirty_iff_of_cartan_eq_E₈ hC he).2 ⟨hroot, dvd_refl _⟩)
      (by rw [hpair]; norm_num) ?_
    rw [CartanDatum.wallReflection, hpair]
    simp
  · exact CartanDatum.StronglyLinkedAt.refl 30 _

variable (s : kˣ)

/-- The corrected Lemma 11 at `ℓ = 30`. -/
private theorem translation_thirty (hC : C.IsSimple) (h30 : orderOf ((s ^ C.index) ^ 2) = 30)
    (h0 : (0 : I → ℤ) ∈ C.alcove 30) {a x γ : I → ℤ}
    (ha : C.IsDominant a) (hx : C.IsDominant x) (hγ : C.IsDominant γ)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (hxa : w γ = x - a)
    (hax : C.NotSeparatedAt 30 a x)
    (ha1 : ∀ β n β' n', C.IsWallAt 30 β n → C.IsWallAt 30 β' n' →
      C.corootPairing β (a + C.rho) = n → C.corootPairing β' (a + C.rho) = n' → β = β')
    (hreg : C.IsRegularAt 30 a ∨ C.IsRegularAt 30 x)
    (habove : ∀ β n, C.IsWallAt 30 β n →
      C.corootPairing β (a + C.rho) = n → n ≤ C.corootPairing β (x + C.rho))
    {Ta Tγ Tx : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hTa : IsIndecomposableTilting C (s ^ C.index) a Ta)
    (hTγ : IsIndecomposableTilting C (s ^ C.index) γ Tγ)
    (hTx : IsIndecomposableTilting C (s ^ C.index) x Tx)
    (hSL : ∀ κ, C.weylMultiplicity (RestrictedUq.character Ta.ρ) κ ≠ 0 →
      C.StronglyLinkedAt 30 κ a) :
    (∃ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
        Nonempty (Ta ⊗ Tγ ≅ Hopf.FDRep.prod Tx R)) ∧
      ∀ κ, C.weylMultiplicity (RestrictedUq.character Tx.ρ) κ ≠ 0 →
        C.StronglyLinkedAt 30 κ x := by
  have key := exists_iso_prod_tensorObj_of_stronglyLinkedAt C s hC (h30.symm ▸ h0) ha hx hγ hw
    hxa (h30.symm ▸ hax) (h30.symm ▸ ha1) (h30.symm ▸ hreg) (h30.symm ▸ habove) hTa hTγ hTx
    (h30.symm ▸ hSL)
  rwa [h30] at key

omit [Fintype I] in
/-- A fundamental weight is dominant. -/
private theorem isDominant_single (i : I) : C.IsDominant (Pi.single i 1) := fun j => by
  rw [Pi.single_apply]
  split_ifs <;> norm_num

omit [DecidableEq I] in
/-- A dominant conjugate of a weight, with an indecomposable tilting module. -/
private theorem exists_isIndecomposableTilting_conj (hC : C.IsFiniteType) (ζ : kˣ) (y : I → ℤ) :
    ∃ (γ : I → ℤ) (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))
      (Tγ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
      C.IsDominant γ ∧ w ∈ C.weylGroup ∧ w γ = y ∧ IsIndecomposableTilting C ζ γ Tγ := by
  obtain ⟨w, hw, hdom⟩ := hC.exists_weylGroup_apply_nonneg y
  obtain ⟨Tγ, hTγ⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC
    (x := w y) hdom
  exact ⟨w y, w⁻¹, Tγ, hdom, inv_mem hw, w.symm_apply_apply y, hTγ⟩

/-- **Strong linkage along the chain of `E₈` at `ℓ = 30`.**  All Weyl factors of an
indecomposable tilting module whose highest weight is one of the fundamental weights
`ϖ₄, …, ϖ₈` are strongly linked to it; and for `ϖ₄, …, ϖ₇` the module is a direct summand of
`T(x) ⊗ T(γ)` for a dominant weight `x` on a wall and a dominant weight `γ`. -/
theorem stronglyLinkedAt_single_of_cartan_eq_E₈ (hC : C.IsSimple) (e : I ≃ Fin 8)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (h30 : orderOf ((s ^ C.index) ^ 2) = 30) {a : Fin 8} (ha : 3 ≤ a.val)
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) (Pi.single (e.symm a) 1) T) :
    (∀ κ, C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0 →
      C.StronglyLinkedAt 30 κ (Pi.single (e.symm a) 1)) ∧
    (a.val < 7 → ∃ (x γ β : I → ℤ)
      (Tx Tγ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
      C.IsWallAt 30 β 30 ∧ C.corootPairing β (x + C.rho) = 30 ∧
      IsIndecomposableTilting C (s ^ C.index) x Tx ∧
      IsIndecomposableTilting C (s ^ C.index) γ Tγ ∧
      Nonempty (Tx ⊗ Tγ ≅ Hopf.FDRep.prod T R)) := by
  have h0 : (0 : I → ℤ) ∈ C.alcove 30 := by
    rw [C.alcove_eq_of_cartan_eq_E₈ e he]
    exact Set.mem_singleton _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a.val + n = 7 := ⟨7 - a.val, by omega⟩
  induction n generalizing a T with
  | zero =>
    obtain rfl : a = 7 := Fin.ext (by simpa using hn)
    exact ⟨fun κ hκ => stronglyLinkedAt_highestRoot_of_cartan_eq_E₈ C hC e he _ hT hκ,
      fun h => absurd h (by decide)⟩
  | succ n ih =>
    have ha7 : a.val < 7 := by omega
    have hval : (a + 1).val = a.val + 1 := Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using ha7))
    obtain ⟨x, β₀, hxd, hw₀, hp₀, hone, hns1, hns2, habove⟩ :=
      CartanDatum.exists_wall_weight_between_of_cartan_eq_E₈ hC he ha ha7
    have hreg1 := CartanDatum.isRegularAt_single_of_cartan_eq_E₈ hC he (a := a + 1) (by omega)
    have hreg2 := CartanDatum.isRegularAt_single_of_cartan_eq_E₈ hC he ha
    obtain ⟨T', hT'⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C
      (s ^ C.index) hC.1 (isDominant_single C (e.symm (a + 1)))
    obtain ⟨Tx, hTx⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C
      (s ^ C.index) hC.1 hxd
    obtain ⟨γ₁, w₁, Tγ₁, hγ₁, hw₁, hwγ₁, hTγ₁⟩ := exists_isIndecomposableTilting_conj C hC.1
      (s ^ C.index) (x - Pi.single (e.symm (a + 1)) 1)
    obtain ⟨γ₂, w₂, Tγ₂, hγ₂, hw₂, hwγ₂, hTγ₂⟩ := exists_isIndecomposableTilting_conj C hC.1
      (s ^ C.index) (Pi.single (e.symm a) 1 - x)
    have hSL' := (ih (a := a + 1) (by omega) hT' (by omega)).1
    have hSLx := (translation_thirty C s hC h30 h0 (isDominant_single C _) hxd hγ₁ hw₁ hwγ₁ hns1
      (fun β n β' n' hw _ h _ => absurd h (hreg1 β n hw)) (Or.inl hreg1)
      (fun β n hw h => absurd h (hreg1 β n hw)) hT' hTγ₁ hTx hSL').2
    obtain ⟨⟨R, hR⟩, hSL⟩ := translation_thirty C s hC h30 h0 hxd (isDominant_single C _) hγ₂
      hw₂ hwγ₂ hns2 hone (Or.inr hreg2) habove hTx hTγ₂ hT hSLx
    exact ⟨hSL, fun _ => ⟨x, γ₂, β₀, Tx, Tγ₂, R, hw₀, hp₀, hTx, hTγ₂, hR⟩⟩

section Negligible

variable [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
  [(isTilting C (s ^ C.index)).IsMonoidal]
  [IsSpherical (isTilting C (s ^ C.index)).FullSubcategory] [IsAlgClosed k]

/-- In `E₈` at `ℓ = 30` the identity of an indecomposable tilting module whose highest weight is
a fundamental weight is negligible: `ϖ₁, ϖ₂, ϖ₃` lie on walls, the module of `ϖ₈ = θ` has
quantum dimension zero, and the modules of `ϖ₄, …, ϖ₇` are direct summands of tensor products
with a module whose highest weight lies on a wall. -/
private theorem id_mem_negligible_single_of_cartan_eq_E₈ (hC : C.IsSimple) (e : I ≃ Fin 8)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (h30 : orderOf ((s ^ C.index) ^ 2) = 30) (a : Fin 8)
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) (Pi.single (e.symm a) 1) T.obj) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C (s ^ C.index)).FullSubcategory).hom T T := by
  have h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)) := by
    rw [h30, C.alcove_eq_of_cartan_eq_E₈ e he]
    exact Set.mem_singleton _
  have hρ : C.qWeylProduct (s ^ C.index) C.rho ≠ 0 := by
    have h := C.qWeylProduct_add_rho_ne_zero_of_mem_alcove (s ^ C.index) hC h0
    rwa [zero_add] at h
  have hwall : ∀ {x β : I → ℤ}
      {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))},
      C.IsWallAt 30 β 30 → C.corootPairing β (x + C.rho) = 30 →
      ∀ hM : IsIndecomposableTilting C (s ^ C.index) x M,
        𝟙 (⟨M, hM.1⟩ : (isTilting C (s ^ C.index)).FullSubcategory) ∈
          (TensorIdeal.negligible k (isTilting C (s ^ C.index)).FullSubcategory).hom _ _ := by
    intro x β M hw hp hM
    refine id_mem_negligible_of_qWeylProduct_eq_zero C s (T := ⟨M, hM.1⟩) hM ?_ hρ
    by_contra hne
    rw [← ne_eq, C.qWeylProduct_ne_zero_iff (s ^ C.index) hC.1, h30,
      ← C.isRegularAt_iff_forall_not_dvd_form] at hne
    exact hne β 30 hw hp
  by_cases ha3 : a.val < 3
  · obtain ⟨β, hw, hp⟩ := CartanDatum.exists_isWallAt_single_of_cartan_eq_E₈ hC he ha3
    exact hwall hw hp hT
  by_cases ha7 : a.val < 7
  · obtain ⟨x, γ, β, Tx, Tγ, R, hw, hp, hTx, hTγ, ⟨iso⟩⟩ :=
      (stronglyLinkedAt_single_of_cartan_eq_E₈ C s hC e he h30 (not_lt.1 ha3) hT).2 ha7
    exact id_mem_negligible_of_iso_prod C (s ^ C.index) (M := ⟨Tx, hTx.1⟩) (N := ⟨Tγ, hTγ.1⟩)
      iso (hwall hw hp hTx)
  · obtain rfl : a = 7 := Fin.ext (by have := a.isLt; change a.val = 7; omega)
    refine id_mem_negligible_of_trace_K_twoRho_eq_zero C (s ^ C.index) hT ?_
    refine trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_cartan_eq_E₈ C (s ^ C.index) hC
      e he h30 ?_
    rw [C.toWeight_highestRoot_of_cartan_eq_E₈ e he]
    exact hT

/-- **`E₈` at `ℓ = 30`: every indecomposable tilting module of nonzero highest weight is
negligible.**  Let `C` be the Cartan datum of `E₈` and let `ζ = s ^ C.index` have `ζ ^ 2` of
order `30`, the Coxeter number, over an algebraically closed field.  The identity of an
indecomposable tilting module of highest weight `x ≠ 0` is a negligible morphism of the tilting
modules: `x` is the sum of a fundamental weight and a dominant weight, so the module is a
direct summand of a tensor product with the module of a fundamental weight, whose identity is
negligible. -/
theorem id_mem_negligible_of_cartan_eq_E₈ (hC : C.IsSimple) (e : I ≃ Fin 8)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (h30 : orderOf ((s ^ C.index) ^ 2) = 30)
    {T : (isTilting C (s ^ C.index)).FullSubcategory} {x : I → ℤ} (hx : x ≠ 0)
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C (s ^ C.index)).FullSubcategory).hom T T := by
  have hxd := isDominant_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC.1 hT
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have hi0 : 0 < x i := lt_of_le_of_ne (hxd i) (Ne.symm hi)
  have hyd : C.IsDominant (x - Pi.single i 1) := fun j => by
    have := hxd j
    rw [Pi.sub_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      omega
    · omega
  obtain ⟨M, hM⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C
    (s ^ C.index) hC.1 (isDominant_single C i)
  obtain ⟨N, hN⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C
    (s ^ C.index) hC.1 hyd
  have hT' : IsIndecomposableTilting C (s ^ C.index) (Pi.single i 1 + (x - Pi.single i 1))
      T.obj := by
    rwa [add_sub_cancel]
  obtain ⟨R, ⟨iso⟩⟩ := exists_iso_prod_of_isIndecomposableTilting_add C (s ^ C.index) hC.1 hM hN
    hT'
  refine id_mem_negligible_of_iso_prod C (s ^ C.index) (M := ⟨M, hM.1⟩) (N := ⟨N, hN.1⟩) iso ?_
  have hM' : IsIndecomposableTilting C (s ^ C.index) (Pi.single (e.symm (e i)) 1) M := by
    rwa [e.symm_apply_apply]
  exact id_mem_negligible_single_of_cartan_eq_E₈ C s hC e he h30 (e i) (T := ⟨M, hM.1⟩) hM'

end Negligible

end Tilting
