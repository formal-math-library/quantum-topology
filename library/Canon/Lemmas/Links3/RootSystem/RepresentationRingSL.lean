/-
The representation ring of `SL_N` as a character ring.
-/
import Canon.AlgebraicGroup.RepresentationRingSL
import Canon.Lemmas.Homfly.TorusPlethysm.SlValue
import Canon.Lemmas.KazhdanWenzl.WordGrothendieck
import Canon.Lemmas.LMOV.Assembly.SchurIntegral
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.RootSystem.TypeAAdams
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Published3.RootSystem.CharacterBasis
import Canon.RootSystem.SlPartition

/-!
# The representation ring of `SL_N` and its characters

The Weyl characters of `sl_N` multiply by the Littlewood–Richardson numbers, as the classes of the
irreducible representations of `SL_N` do.  So the representation ring of `SL_N` is the character
ring of the Cartan datum of `sl_N`.

* `Published3.weylCharacter_slWeight_mul`: the product of two Weyl characters.
* `Published3.exists_ringEquiv_characterRing`: the isomorphism, which maps the class of the
  representation of a Young diagram to the Weyl character of its highest weight.
-/

namespace Published3

open QuantumGroup HeckeAlgebraB.ContentRep KazhdanWenzl SymmetricFunction LMOV
open CategoryTheory MonoidalCategory TensorCat

/-- The Schur functions over `ℤ` multiply by the Littlewood–Richardson numbers. -/
theorem schur_mul_schur_eq_sum {k l : ℕ} {α β : YoungDiagram} (hα : α.card = k)
    (hβ : β.card = l) :
    schur ℤ α * schur ℤ β = ∑ A ∈ diagramsOfSize (k + l), lrNumber α β A • schur ℤ A := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_mul, map_sum, map_nsmul, Assembly.map_schur_intCast]
  rw [Congruence.schur_mul_schur_eq_sum_lrNumber hα hβ]
  exact Finset.sum_congr rfl fun A _ => Nat.cast_smul_eq_nsmul _ _ _

/-- The Weyl characters of `sl_(n + 1)` multiply by the Littlewood–Richardson numbers. -/
theorem weylCharacter_slWeight_mul {n a b : ℕ} (l : YDn (n + 1) a) (μ : YDn (n + 1) b) :
    (slDatum (n + 1)).weylCharacter (l.1.slWeight (n + 1)) *
        (slDatum (n + 1)).weylCharacter (μ.1.slWeight (n + 1)) =
      ∑ ν : YDn (n + 1) (a + b),
        lrNumber l.1 μ.1 ν.1 • (slDatum (n + 1)).weylCharacter (ν.1.slWeight (n + 1)) := by
  classical
  let φ : MvPolynomial ℕ ℤ →+* AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun j =>
      JacobiTrudi.completeHom (CartanDatum.typeAExp n) (j + 1)
  have hφ (ν : YoungDiagram) : φ (schur ℤ ν) = if ν.colLen 0 ≤ n + 1 then
      (slDatum (n + 1)).weylCharacter (ν.slWeight (n + 1)) else 0 := by
    rw [Homfly.TorusPlethysm.slWeight_eq_typeAWeight]
    exact CartanDatum.map_schur_typeAExp φ (fun j => MvPolynomial.eval₂Hom_X' _ _ j) ν
  have h := congrArg φ (schur_mul_schur_eq_sum l.2.1 μ.2.1)
  rw [map_mul, hφ, hφ, if_pos l.2.2, if_pos μ.2.2, map_sum] at h
  simp only [map_nsmul, hφ, smul_ite, smul_zero] at h
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun ν : YoungDiagram =>
    ν.card = a + b ∧ ν.colLen 0 ≤ n + 1) fun ν => by simp [mem_diagramsOfSize]] at h
  exact h

/-- Removing the columns of length `n + 1` does not change the weight of a diagram. -/
theorem slWeight_reduce (n : ℕ) (μ : YoungDiagram) :
    (μ.reduce (n + 1)).slWeight (n + 1) = μ.slWeight (n + 1) := by
  funext i
  have h1 := μ.rowLen_anti (i : ℕ) n (by omega)
  have h2 := μ.rowLen_anti ((i : ℕ) + 1) n (by omega)
  simp only [YoungDiagram.slWeight, YoungDiagram.reduce, YoungDiagram.rowLen_dropColumns,
    Nat.add_sub_cancel]
  omega

/-- The diagrams with at most `n` rows correspond to the dominant weights of `sl_(n + 1)`. -/
theorem bijective_slWeight (n : ℕ) : Function.Bijective fun l : ReducedDiagram (n + 1) =>
    (⟨l.1.slWeight (n + 1), fun i => by
      simpa [YoungDiagram.slWeight] using l.1.rowLen_anti (i : ℕ) _ (Nat.le_succ _)⟩ :
      {x : Fin n → ℤ // (slDatum (n + 1)).IsDominant x}) := by
  constructor
  · intro l l' h
    have h0 : ∀ i, n ≤ i → l.1.rowLen i = l'.1.rowLen i := fun i hi => by
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.lt_succ_iff.1 l.2) hi,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.lt_succ_iff.1 l'.2) hi]
    have h1 : ∀ k i, i + k = n → l.1.rowLen i = l'.1.rowLen i := fun k => by
      induction k with
      | zero => exact fun i hi => h0 i hi.ge
      | succ k ih =>
        intro i hi
        have h2 := congrFun (congrArg Subtype.val h) ⟨i, by omega⟩
        have h3 := ih (i + 1) (by omega)
        simp only [YoungDiagram.slWeight] at h2
        omega
    refine Subtype.ext (YoungDiagram.eq_of_forall_rowLen_eq fun i => ?_)
    rcases le_total n i with hi | hi
    · exact h0 i hi
    · exact h1 (n - i) i (by omega)
  · rintro ⟨x, hx⟩
    obtain ⟨f, rfl, -⟩ := CartanDatum.exists_typeAWeight_eq x
    have hf : Antitone f := Fin.antitone_iff_succ_le.2 fun i => sub_nonneg.1 (hx i)
    obtain ⟨μ, h1, h2⟩ := YoungDiagram.exists_rowSeq_eq (fun j => (f j - f (Fin.last n)).toNat)
      fun i j h => Int.toNat_le_toNat (sub_le_sub_right (hf h) _)
    have h3 : ∀ j : Fin (n + 1), (μ.rowLen j : ℤ) = f j - f (Fin.last n) := fun j => by
      rw [← Int.toNat_of_nonneg (sub_nonneg.2 (hf (Fin.le_last j)))]
      exact congrArg Nat.cast (congrFun h2 j)
    refine ⟨⟨μ, lt_of_le_of_ne h1 fun h => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · have h4 := h3 (Fin.last n)
      have h5 := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2
        (h ▸ Nat.lt_succ_self n : n < μ.colLen 0))
      simp at h4
      omega
    · have h4 := h3 i.castSucc
      have h5 := h3 i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h4 h5
      simp [YoungDiagram.slWeight, CartanDatum.typeAWeight_apply, h4, h5]

/-- An additive map that respects the products of the elements of a basis over `ℤ` respects all
products. -/
theorem map_mul_of_basis {ι A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [AddMonoidHomClass F A B] (b : Module.Basis ι ℤ A) (f : F)
    (h : ∀ i j, f (b i * b j) = f (b i) * f (b j)) (x y : A) : f (x * y) = f x * f y := by
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction b.mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact h i j
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul n y _ hy => rw [mul_smul_comm, map_zsmul, map_zsmul, hy, mul_smul_comm]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z _ _ hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | smul n x _ hx => rw [smul_mul_assoc, map_zsmul, map_zsmul, hx, smul_mul_assoc]

/-- **The representation ring of `SL_(n + 1)` is the character ring** of the Cartan datum of
`sl_(n + 1)`. The isomorphism maps the class of the irreducible representation of a Young diagram to
the Weyl character of its highest weight, and so the set of the classes of the irreducible
representations onto the basis of the irreducible characters. -/
theorem exists_ringEquiv_characterRing (n : ℕ) (hC : (slDatum (n + 1)).IsFiniteType) :
    ∃ e : AlgebraicGroup.SLn.RepresentationRing (n + 1) ≃+* characterRing (slDatum (n + 1)),
      (∀ (m : ℕ) (l : YDn (n + 1) m), (e (GrothendieckRing.mk ((OqSL.wordPieri (1 : ℂˣ) (n + 1)
          (admissible_sq_of_sq_eq_one 1 (one_pow 2))).T m l))).1 =
        (slDatum (n + 1)).weylCharacter (l.1.slWeight (n + 1))) ∧
      e '' AlgebraicGroup.SLn.irreducibleClasses (n + 1) = Set.range (characterBasis hC) := by
  have ht : Admissible ((1 : ℂˣ) ^ 2) := admissible_sq_of_sq_eq_one 1 (one_pow 2)
  have := OqSL.isTensor (k := ℂ) 1 (n + 1)
  have := OqSL.isSemisimple_fdComod (1 : ℂˣ) (n + 1) ht
  let P := OqSL.wordPieri (1 : ℂˣ) (n + 1) ht
  have hiso {m m' : ℕ} {l : YDn (n + 1) m} {l' : YDn (n + 1) m'} :
      Nonempty (P.T m l ≅ P.T m' l') ↔ l.red = l'.red :=
    P.nonempty_iso_iff_red_eq (fun _ l => OqSL.nonempty_iso_wordPieri_addColumn 1 ht l)
      fun l l' f hm => OqSL.wordPieri_hom_eq_zero 1 ht hm l l' f
  have hsurj (Z : FDComod ℂ (OqSL ℂ 1 (n + 1)).1) (hZ : Simple Z) :
      ∃ l : ReducedDiagram (n + 1), Nonempty (Z ≅ P.T _ l.toYDn) := by
    obtain ⟨m, l, ⟨h⟩⟩ := OqSL.exists_iso_wordPieri_of_simple (1 : ℂˣ) (n + 1) ht Z hZ
    obtain ⟨h'⟩ := (hiso (l := l) (l' := l.red.toYDn)).2 (ReducedDiagram.red_toYDn _).symm
    exact ⟨l.red, ⟨h ≪≫ h'⟩⟩
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_of_labelling ℂ
    (fun l : ReducedDiagram (n + 1) => P.T _ l.toYDn) (fun l => P.simple_T _ _)
    (fun l l' h => by simpa using hiso.1 h) hsurj
  obtain ⟨f, hf, himg⟩ : ∃ f : GrothendieckRing (FDComod ℂ (OqSL ℂ 1 (n + 1)).1) ≃ₗ[ℤ]
      characterRing (slDatum (n + 1)),
      (∀ (m : ℕ) (l : YDn (n + 1) m), (f (GrothendieckRing.mk (P.T m l))).1 =
        (slDatum (n + 1)).weylCharacter (l.1.slWeight (n + 1))) ∧
      f '' Set.range b = Set.range (characterBasis hC) := by
    refine ⟨b.equiv (characterBasis hC) (.ofBijective _ (bijective_slWeight n)), fun m l => ?_, ?_⟩
    · obtain ⟨h⟩ := (hiso (l := l) (l' := l.red.toYDn)).2 (ReducedDiagram.red_toYDn _).symm
      rw [GrothendieckRing.mk_eq_of_iso h, ← hb, b.equiv_apply, characterBasis,
        Module.Basis.mk_apply]
      exact congrArg (slDatum (n + 1)).weylCharacter (slWeight_reduce n l.1)
    · rw [← Set.range_comp, ← (Equiv.ofBijective _ (bijective_slWeight n)).surjective.range_comp]
      exact congrArg Set.range (funext fun l => b.equiv_apply _ _ _)
  have hmul := map_mul_of_basis b f fun l l' => Subtype.ext <| by
    rw [Subring.coe_mul, hb, hb, hf, hf, weylCharacter_slWeight_mul, ← GrothendieckRing.mk_tensor,
      OqSL.mk_wordPieri_tensor 1 ht, map_sum, ← Subring.subtype_apply, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_nsmul, map_nsmul, Subring.subtype_apply]
    exact congrArg _ (hf _ ν)
  refine ⟨{ f with map_mul' := hmul }, hf, ?_⟩
  rw [← himg, AlgebraicGroup.SLn.irreducibleClasses,
    GrothendieckRing.simpleClasses_eq_range_of_labelling
      (fun l : ReducedDiagram (n + 1) => P.T _ l.toYDn) (fun l => P.simple_T _ _) hsurj,
    ← funext hb]
  rfl

end Published3
