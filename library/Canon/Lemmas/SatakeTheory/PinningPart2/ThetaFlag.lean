import Canon.Lemmas.LanglandsStatement.Semipurity.MixedExt
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaStep

/-!
# The class of a coordinate flag

In a frame of differential operators with coordinates `z_i` regular modulo each other, the quotient
`Q_C` by the mixed relations of `C`, that is the `z_i` for `i ∈ C` and the other derivations, is
the delta module of the subspace of `C`. Going up a flag, the steps compose to a class in
`Ext^|C| (Q_∅, Q_C)` that composes bijectively into every module on which the `z_i`, `i ∈ C`,
are locally nilpotent; `Q_C` is one of them.

## Main results

* `SatakeTheory.exists_pow_smul_eq_zero`: the coordinates of `C` are nilpotent on `Q_C`.
* `SatakeTheory.exists_flag_class`: the class.
-/

universe t u

open CategoryTheory CategoryTheory.Abelian Semipurity

noncomputable section

namespace SatakeTheory

variable (k : Type t) [Field k] [CharZero k] {R D : Type u} [CommRing R] [Ring D] [Algebra k D]
  [HasExt.{u} (ModuleCat.{u} D)] {n : ℕ} (Φ : DifferentialFrame R D n) (z : Fin n → R)
  (hder : ∀ l i, Φ.der l (z i) = if l = i then 1 else 0)

/-- The left ideal of the mixed relations of a set of directions. -/
abbrev mixedIdeal (C : Finset (Fin n)) : Submodule D D :=
  Submodule.span D (Set.range (mixedOp Φ C z))

include hder

omit [CharZero k] [Algebra k D] [HasExt.{u} (ModuleCat.{u} D)] in
/-- A coordinate and its derivation. -/
theorem op_mul_coeff_self (i : Fin n) :
    Φ.op i * Φ.coeff (z i) = Φ.coeff (z i) * Φ.op i + 1 := by
  rw [Φ.op_coeff, hder, if_pos rfl, map_one]

omit [CharZero k] [Algebra k D] [HasExt.{u} (ModuleCat.{u} D)] in
/-- A derivation commutes with the other coordinates. -/
theorem commute_op_coeff {i l : Fin n} (h : l ≠ i) : Commute (Φ.op l) (Φ.coeff (z i)) := by
  rw [Commute, SemiconjBy, Φ.op_coeff, hder, if_neg h, map_zero, add_zero]

omit [CharZero k] [Algebra k D] [HasExt.{u} (ModuleCat.{u} D)] in
/-- The coordinates of `C` act nilpotently on the quotient by its mixed relations. -/
theorem exists_pow_smul_eq_zero {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C)
    (ℓ : D ⧸ mixedIdeal Φ z C) : ∃ a : ℕ, Φ.coeff (z i) ^ a • ℓ = 0 := by
  classical
  let x := Φ.coeff (z i)
  let T : D → Prop := fun P => ∃ a : ℕ, x ^ a * P ∈ mixedIdeal Φ z C
  have hadd : ∀ P Q, T P → T Q → T (P + Q) := fun P Q ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b + a, by
    rw [mul_add]
    refine add_mem ?_ ?_
    · rw [pow_add, mul_assoc]
      exact Submodule.smul_mem _ _ ha
    · rw [add_comm b a, pow_add, mul_assoc]
      exact Submodule.smul_mem _ _ hb⟩
  have hop : ∀ l P, T P → T (Φ.op l * P) := fun l P ⟨a, ha⟩ => by
    by_cases hl : l = i
    · subst hl
      refine ⟨a + 1, ?_⟩
      have h := mul_pow_succ_of_commutator (op_mul_coeff_self Φ z hder l) a
      rw [← mul_assoc, eq_sub_iff_add_eq.2 h.symm, sub_mul, mul_assoc, mul_assoc, pow_succ',
        mul_assoc]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ha))
        (Submodule.smul_mem _ _ ha)
    · refine ⟨a, ?_⟩
      rw [← mul_assoc, ((commute_op_coeff Φ z hder hl).symm.pow_left a).eq, mul_assoc]
      exact Submodule.smul_mem _ _ ha
  have hop' : ∀ α P, T P → T (Φ.opMonomial α * P) := by
    intro α
    induction α using Finsupp.induction with
    | zero => intro P hP; rwa [Φ.opMonomial_zero, one_mul]
    | single_add l b α _ hb ih =>
      clear hb
      intro P hP
      rw [Φ.opMonomial_add, mul_assoc]
      induction b with
      | zero => rw [Finsupp.single_zero, Φ.opMonomial_zero, one_mul]; exact ih P hP
      | succ b ihb =>
        rw [Finsupp.single_add, add_comm (Finsupp.single l b), Φ.opMonomial_add,
          Φ.opMonomial_single, mul_assoc]
        exact hop l _ ihb
  have hT1 : T 1 := ⟨1, by
    rw [pow_one, mul_one]
    exact Submodule.subset_span ⟨i, if_pos hi⟩⟩
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ ℓ
  suffices h : T P by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, (Submodule.Quotient.mk_eq_zero _).2 ha⟩
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | monomial α r =>
    rw [Φ.nf_monomial]
    obtain ⟨a, ha⟩ := hop' α 1 hT1
    refine ⟨a, ?_⟩
    rw [← mul_assoc, ← map_pow, ((Commute.all (z i ^ a) r).map Φ.coeff).eq, map_pow, mul_assoc]
    exact Submodule.smul_mem _ _ (by simpa using ha)

variable (hreg : ∀ (T : Set (Fin n)) (j : Fin n), j ∉ T →
  IsSMulRegular (R ⧸ Ideal.span (z '' T)) (z j))

include k hreg in
/-- **The class of a flag.** -/
theorem exists_flag_class (C : Finset (Fin n)) :
    ∃ w : Ext (idealQuotient (mixedIdeal Φ z ∅)) (idealQuotient (mixedIdeal Φ z C)) C.card,
      ∀ L : ModuleCat.{u} D, (∀ i ∈ C, ∀ ℓ : L, ∃ a : ℕ, Φ.coeff (z i) ^ a • ℓ = 0) →
        ∀ q r (h : C.card + q = r),
          Function.Bijective fun α : Ext (idealQuotient (mixedIdeal Φ z C)) L q => w.comp α h := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨Ext.mk₀ (𝟙 _), fun L _ q r h => ?_⟩
    obtain rfl : q = r := by simpa using h
    convert Function.bijective_id using 1
    exact funext fun α => Ext.mk₀_id_comp α
  | insert i C hi ih =>
    obtain ⟨w, hw⟩ := ih
    let G := Finset.univ.erase i
    let f := mixedOp Φ C z
    have hz : ∀ C' : Finset (Fin n), ∀ a ∈ C', ∀ l ∉ C', Φ.der l (z a) = 0 := fun C' a ha l hl => by
      rw [hder, if_neg]
      rintro rfl
      exact hl ha
    have hmem : ∀ (C' : Finset (Fin n)) (H : Finset (Fin n)), (∀ l ∈ H, mixedOp Φ C' z l = f l) →
        ∀ j, j ∉ H → ∀ P, P * mixedOp Φ C' z j ∈ Submodule.span D (f '' ↑H) →
          P ∈ Submodule.span D (f '' ↑H) := by
      intro C' H hH j hj P hP
      have hspan : Submodule.span D (f '' ↑H) =
          ⨆ l : {l // l ∈ H}, LinearMap.range (mixedMul Φ (C := C') (z := z) l.1) := by
        simp only [mixedMul, LinearMap.range_toSpanSingleton]
        rw [← Submodule.span_range_eq_iSup]
        refine congrArg (Submodule.span D) (Set.ext fun y => ⟨?_, ?_⟩)
        · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, hH l hl⟩
        · rintro ⟨⟨l, hl⟩, rfl⟩; exact ⟨l, hl, (hH l hl).symm⟩
      rw [hspan] at hP ⊢
      have hσ : j ∉ Set.range (Subtype.val : {l // l ∈ H} → Fin n) := fun ⟨l, hl⟩ => hj (hl ▸ l.2)
      exact mem_of_mixedMul_mem (C := C') (z := z) Φ (hz C')
        (fun T l _ _ hl => hreg T l hl) (Subtype.val : {l // l ∈ H} → Fin n) hσ
        (show mixedMul Φ (C := C') (z := z) j P ∈ _ from hP)
    have hins : ∀ l, l ≠ i → mixedOp Φ (insert i C) z l = f l := fun l hl => by
      simp [f, mixedOp, hl]
    have hGi : ∀ l ∈ G, l ≠ i := fun l hl => Finset.ne_of_mem_erase hl
    have hx : mixedOp Φ (insert i C) z i = Φ.coeff (z i) := if_pos (Finset.mem_insert_self i C)
    have hd : mixedOp Φ C z i = Φ.op i := if_neg hi
    have hGspan : ∀ C' : Finset (Fin n), (∀ l, l ≠ i → mixedOp Φ C' z l = f l) →
        mixedIdeal Φ z C' = Submodule.span D (f '' ↑G) ⊔
          Submodule.span D {mixedOp Φ C' z i} := fun C' hC' => by
      rw [← Submodule.span_union]
      refine congrArg (Submodule.span D) (Set.ext fun y => ⟨?_, ?_⟩)
      · rintro ⟨l, rfl⟩
        by_cases hl : l = i
        · subst hl; exact .inr rfl
        · exact .inl ⟨l, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩),
            (hC' l hl).symm⟩
      · rintro (⟨l, hl, rfl⟩ | rfl)
        · exact ⟨l, hC' l (hGi l hl)⟩
        · exact ⟨i, rfl⟩
    have hJ₁ : mixedIdeal Φ z (insert i C) =
        Submodule.span D (f '' ↑G) ⊔ Submodule.span D {Φ.coeff (z i)} := hx ▸ hGspan _ hins
    have hJ₂ : mixedIdeal Φ z C = Submodule.span D (f '' ↑G) ⊔ Submodule.span D {Φ.op i} :=
      hd ▸ hGspan C fun _ _ => rfl
    obtain ⟨ε, hε⟩ : ∃ ε : Ext (idealQuotient (mixedIdeal Φ z C))
        (idealQuotient (mixedIdeal Φ z (insert i C))) 1,
        ∀ L : ModuleCat.{u} D, (Function.Bijective fun ℓ : L => (Φ.coeff (z i) * Φ.op i) • ℓ) →
          ∀ q r (h : 1 + q = r), Function.Bijective fun α :
            Ext (idealQuotient (mixedIdeal Φ z (insert i C))) L q => ε.comp α h := by
      rw [hJ₁, hJ₂]
      exact exists_class_bijective f G
        (fun a _ b _ => mixedOp_commute Φ (hz C) a b)
        (fun H hH l hl hlH P hP => hmem C H (fun _ _ => rfl) l hlH P hP)
        (Φ.coeff (z i)) (Φ.op i)
        (fun l hl => by
          rw [← hx, ← hins l (hGi l hl)]; exact mixedOp_commute Φ (hz _) l i)
        (fun l hl => by rw [← hd]; exact mixedOp_commute Φ (hz C) l i)
        (fun P hP => hmem (insert i C) G (fun l hl => hins l (hGi l hl)) i
          (Finset.notMem_erase i _) P (hx.symm ▸ hP))
        (fun P hP => hmem C G (fun _ _ => rfl) i (Finset.notMem_erase i _) P (hd.symm ▸ hP))
    refine ⟨w.comp ε (Finset.card_insert_of_notMem hi).symm, fun L hL q r h => ?_⟩
    have h1 : C.card + (1 + q) = r := by
      rw [Finset.card_insert_of_notMem hi] at h
      omega
    have := (hw L (fun l hl => hL l (Finset.mem_insert_of_mem hl)) (1 + q) r h1).comp
      (hε L (bijective_smul_mul k (op_mul_coeff_self Φ z hder i)
        (hL i (Finset.mem_insert_self i C))) q (1 + q) rfl)
    convert this using 1
    funext α
    exact Ext.comp_assoc w ε α _ rfl (by omega)

end SatakeTheory

end
