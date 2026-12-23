/-
The clasped web spaces of the B2 spider.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.TopSplitting
import Canon.Lemmas.Skein.Spider.B2.Action
import Canon.Lemmas.Skein.Spider.Clasp
import Canon.FurtherNotions.B2Clasp
import Canon.Skein.Spider.B2Functor

/-!
# Dimensions of the clasped web spaces of the B2 spider

The tensor product `V(s)` along a word has the weight of the word as top weight
(`Skein.B2.hasTopWeight_tensorWord`), so it splits off the irreducible module `V(wt s)`
(`Skein.B2.exists_topSummand`).  For a full and faithful interpretation the clasped web space of a
sequence of clasps then has the dimension of the invariants of the tensor product of these
irreducible modules (`Skein.B2.finrank_claspedWebSpace`).
-/

open CategoryTheory MonoidalCategory FurtherNotions.B2Clasp QuantumGroup

namespace Skein.B2

open PlanarWebCategory PlanarWebSignature

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The module of a strand has the fundamental weight of its label as top weight. -/
theorem hasTopWeight_strandRep :
    ∀ c : signature.Colour, HasTopWeight (strandRep q c) fun i => weight [c] i
  | Strand.single => by
    have e : ∀ j, (fun i => weight [Strand.single] i : Fin 2 → ℤ) - CartanDatum.typeB2.toWeight
        ((![![0, 0], ![1, 0], ![1, 1], ![2, 1]] : Fin 4 → Fin 2 → ℤ) j) =
        (![![1, 0], ![-1, 1], ![1, -1], ![-1, 0]] : Fin 4 → Fin 2 → ℤ) j := by decide
    refine HasTopWeight.of_basis (M := B2Fundamental.V₁ q)
      CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 hq.out (Pi.basisFun K (Fin 4))
      ![![0, 0], ![1, 0], ![1, 1], ![2, 1]] (fun j i => ?_) ⟨0, by decide, by decide⟩ fun j i => ?_
    · revert i j; decide
    · rw [e]
      refine (spin_rho q (.torus i) (Pi.basisFun K (Fin 4) j)).trans
        (?_ : (B2Spin.K q i).mulVec (Pi.basisFun K (Fin 4) j) =
          (_ : K) • (Pi.basisFun K (Fin 4) j : Fin 4 → K))
      rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
      fin_cases i <;> fin_cases j <;> ext b <;> fin_cases b <;>
        simp [B2Spin.K, CartanDatum.typeB2, Matrix.col]
  | Strand.double => by
    have e : ∀ j, (fun i => weight [Strand.double] i : Fin 2 → ℤ) - CartanDatum.typeB2.toWeight
        ((![![0, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2]] : Fin 5 → Fin 2 → ℤ) j) =
        B2Fundamental.weight j := by decide
    refine HasTopWeight.of_basis (M := B2Fundamental.V₂ q)
      CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 hq.out (Pi.basisFun K (Fin 5))
      ![![0, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2]] (fun j i => ?_) ⟨0, by decide, by decide⟩
      fun j i => ?_
    · revert i j; decide
    · rw [e]
      refine (fundamental_rho q (.torus i) (Pi.basisFun K (Fin 5) j)).trans
        (?_ : (weightTorus CartanDatum.typeB2 q B2Fundamental.weight i).mulVec
          (Pi.basisFun K (Fin 5) j) = (_ : K) • (Pi.basisFun K (Fin 5) j : Fin 5 → K))
      rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
      ext b
      by_cases hb : b = j
      · subst hb
        simp [weightTorus, Matrix.col, zpow_mul]
      · simp [weightTorus, Matrix.col, hb, Matrix.diagonal_apply_ne]

theorem weight_cons (c : signature.Colour) (s : List signature.Colour) (i : Fin 2) :
    weight (c :: s) i = weight [c] i + weight s i := by
  fin_cases i <;> cases c <;> simp [weight, add_comm]

/-- The tensor product along a word has the weight of the word as top weight. -/
theorem hasTopWeight_tensorWord (s : List signature.Colour) :
    HasTopWeight (tensorWord (strandRep q) s) fun i => weight s i := by
  induction s with
  | nil =>
    have h : (fun i => (weight [] i : ℤ)) = 0 := by ext i; fin_cases i <;> rfl
    rw [h]
    exact HasTopWeight.trivial
  | cons c s ih =>
    have h : (fun i => (weight (c :: s) i : ℤ)) =
        (fun i => (weight [c] i : ℤ)) + fun i => (weight s i : ℤ) := by
      ext i
      simp [weight_cons c s]
    rw [h]
    exact (hasTopWeight_strandRep q c).tensor
      CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 hq.out ih

/-- A word of a dominant weight. -/
theorem exists_weight_eq {z : Fin 2 → ℤ} (hz : CartanDatum.typeB2.IsDominant z) :
    ∃ s : List signature.Colour, (fun i => (weight s i : ℤ)) = z := by
  refine ⟨List.replicate (z 0).toNat Strand.single ++ List.replicate (z 1).toNat Strand.double, ?_⟩
  have h0 := hz 0
  have h1 := hz 1
  ext i
  fin_cases i <;> simp [weight, List.count_replicate, h0, h1]

/-- The order of the weights of words. -/
theorem weightLE_iff {x y : Fin 2 → ℕ} : WeightLE x y ↔ ∃ ν : Fin 2 → ℤ, 0 ≤ ν ∧
    (fun i => (x i : ℤ)) = (fun i => (y i : ℤ)) - CartanDatum.typeB2.toWeight ν := by
  have h (ν : Fin 2 → ℤ) :
      CartanDatum.typeB2.toWeight ν = ![2 * ν 0 - 2 * ν 1, 2 * ν 1 - ν 0] := by
    have h0 : CartanDatum.typeB2.simpleRoot 0 = ![2, -1] := by decide
    have h1 : CartanDatum.typeB2.simpleRoot 1 = ![-2, 2] := by decide
    ext i
    fin_cases i <;> simp [CartanDatum.toWeight, Fin.sum_univ_two, h0, h1] <;> ring
  simp only [h, funext_iff, Fin.forall_fin_two, Pi.sub_apply, Pi.le_def, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨a, b, h0, h1⟩
    exact ⟨![a, b], ⟨by simp, by simp⟩, by simp; omega, by simp; omega⟩
  · rintro ⟨ν, ⟨h0, h1⟩, h2, h3⟩
    refine ⟨(ν 0).toNat, (ν 1).toNat, by omega, by omega⟩

omit hq in
theorem tensorWord_map {α β : Type*} {C : Type*} [Category C] [MonoidalCategory C] (f : β → C)
    (g : α → β) : ∀ s : List α, tensorWord f (s.map g) = tensorWord (fun a => f (g a)) s
  | [] => rfl
  | a :: s => congrArg (f (g a) ⊗ ·) (tensorWord_map f g s)

/-- The word `t` has a lower weight than `s`. -/
def IsLower (s t : List signature.Colour) : Prop :=
  WeightLE (weight t) (weight s) ∧ weight t ≠ weight s

theorem IsLower.not_weightLE {s t : List signature.Colour} (h : IsLower s t) :
    ¬ WeightLE (weight s) (weight t) := by
  obtain ⟨⟨a, b, h0, h1⟩, h⟩ := h
  rintro ⟨c, d, h2, h3⟩
  refine h (funext fun i => ?_)
  fin_cases i <;> simp <;> omega

variable {q}

omit hq in
theorem lowerEnds_isLower_subset (s : List signature.Colour) :
    lowerEnds (relations q) IsLower s ⊆
      lowerEnds (relations q) (fun s t => ¬ WeightLE (weight s) (weight t)) s := by
  rintro _ ⟨t, u, v, h, rfl⟩
  exact ⟨t, u, v, h.not_weightLE, rfl⟩

/-- The top irreducible summand of the value of a word under a full and faithful interpretation. -/
theorem exists_topSummand (Φ : SpiderFunctor q) [Φ.functor.Full] [Φ.functor.Faithful]
    (h2 : (2 : K) ≠ 0) (s : List signature.Colour) :
    ∃ (π : Φ.functor.obj (ofWord q s) ⟶ simpleRep q (weight s))
      (ι : simpleRep q (weight s) ⟶ Φ.functor.obj (ofWord q s)), ι ≫ π = 𝟙 _ ∧
      (∀ (t : List signature.Colour) (v : ofWord q t ⟶ ofWord q s),
        ¬ WeightLE (weight s) (weight t) → Φ.functor.map v ≫ π = 0) ∧
      (∀ (t : List signature.Colour) (v : ofWord q s ⟶ ofWord q t),
        ¬ WeightLE (weight s) (weight t) → ι ≫ Φ.functor.map v = 0) ∧
      𝟙 (ofWord q s) - Φ.functor.preimage (π ≫ ι) ∈
        Submodule.span K (lowerEnds (relations q) IsLower s) := by
  have hC := CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
  choose! t ht using fun z => exists_weight_eq (z := z)
  obtain ⟨π, ι, h1, hlow⟩ := (hasTopWeight_tensorWord q s).exists_splitting h2 hC hq.out
    (fun z => tensorWord (strandRep q) (t z))
    (fun z hz => Eq.mp (congrArg _ (ht z hz)) (hasTopWeight_tensorWord q (t z)))
    (S := simpleRep q (weight s)) (LinearEquiv.refl _ _)
  let w := wordIso Φ.functor Φ.strandIso
  refine ⟨(w s).hom ≫ π, ι ≫ (w s).inv, by simp [h1], fun t v hst => ?_, fun t v hst => ?_, ?_⟩
  · have h := (hasTopWeight_tensorWord q t).eq_zero_of_hom hC hq.out (S := simpleRep q (weight s))
      (LinearEquiv.refl _ _) (fun h => hst (weightLE_iff.2 h))
      ((w t).inv ≫ Φ.functor.map v ≫ (w s).hom ≫ π)
    rw [← cancel_epi (w t).inv, h, Limits.comp_zero]
  · have h := (hasTopWeight_tensorWord q t).eq_zero_of_simple_hom h2 hC hq.out
      (fun _ => Int.natCast_nonneg _) (S := simpleRep q (weight s)) (LinearEquiv.refl _ _)
      (fun h => hst (weightLE_iff.2 h)) (ι ≫ (w s).inv ≫ Φ.functor.map v ≫ (w t).hom)
    rw [← cancel_mono (w t).hom, Category.assoc, Category.assoc, h, Limits.zero_comp]
  · let L : (tensorWord (strandRep q) s ⟶ tensorWord (strandRep q) s) →ₗ[K]
        (ofWord q s ⟶ ofWord q s) :=
      { toFun := fun f => Φ.functor.preimage ((w s).hom ≫ f ≫ (w s).inv)
        map_add' := fun f g => Φ.functor.map_injective (by simp)
        map_smul' := fun r f => Φ.functor.map_injective (by simp) }
    have hL : L (𝟙 _ - π ≫ ι) =
        𝟙 _ - Φ.functor.preimage (((w s).hom ≫ π) ≫ ι ≫ (w s).inv) :=
      Φ.functor.map_injective (by simp [L, Preadditive.comp_sub, Preadditive.sub_comp])
    rw [← hL]
    refine Submodule.mem_comap.1
      (Submodule.span_le (p := (Submodule.span K _).comap L).2 ?_ hlow)
    rintro _ ⟨z, ν, hz, hν, hν0, hzν, u, v, rfl⟩
    refine Submodule.subset_span ⟨t z, Φ.functor.preimage ((w s).hom ≫ u ≫ (w (t z)).inv),
      Φ.functor.preimage ((w (t z)).hom ≫ v ≫ (w s).inv),
      ⟨weightLE_iff.2 ⟨ν, hν, (ht z hz).trans hzν⟩, fun h => hν0 (hC.toWeight_injective ?_)⟩,
      Φ.functor.map_injective (by simp [L])⟩
    rw [CartanDatum.toWeight_zero, ← sub_eq_self, ← hzν, ← ht z hz, h]

/-- For a full and faithful interpretation the clasped web space of a sequence of clasps has the
dimension of the invariants of the tensor product of the irreducible modules of the clasps. -/
theorem finrank_claspedWebSpace (Φ : SpiderFunctor q) [Φ.functor.Full] [Φ.functor.Faithful]
    (h2 : (2 : K) ≠ 0) (C : List (List signature.Colour)) :
    Module.finrank K (ClaspedWebSpace q C) = Module.finrank K
      (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
        tensorWord (simpleRep q) (C.map weight)) := by
  choose π ι h1 h0 _ hlow using exists_topSummand Φ h2
  rw [tensorWord_map]
  exact finrank_quotient_cutWebs (P := fun s t => ¬ WeightLE (weight s) (weight t))
    (F := Φ.functor) h1 (fun s t hst v => h0 s t v hst)
    (fun s => Submodule.span_mono (lowerEnds_isLower_subset s) (hlow s)) C

end Skein.B2
