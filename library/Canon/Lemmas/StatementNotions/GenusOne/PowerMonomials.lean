/-
The l-centre of the quantum group, from its even part and the torus.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.CoveringHom
import Canon.Lemmas.StatementNotions.GenusOne.LoopImage
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The `l`-centre, from its even part and the torus

Let `l` be the order of `q`.  The span of the monomials whose exponents and torus parts are
divisible by `l` contains the `K_(l x)`, and its elements are sums of products of these with
elements of the even part of the quantum group.

## Main results

* `Uq.specE_nsmul`, `Uq.specF_nsmul`: the decreasing products of the central powers of the root
  vectors are monomials.
* `StatementNotions.GenusOne.lowerPower_mem`, `StatementNotions.GenusOne.raisePower_mem`: they lie in
  the even part of the `l`-centre, the positive ones after a shift by the torus.
* `StatementNotions.GenusOne.K_mem_span_monomial`, `StatementNotions.GenusOne.span_monomial_le`
-/

open QuantumGroup

noncomputable section

namespace QuantumGroup.Uq

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ) {w : List I} (hw : C.IsLongestWord w)

/-- The halves of a monomial are the images of one product. -/
private theorem specMonomial_halves (m : Fin w.length → ℕ) :
    specMonomial hC hg hw (0, 0, m) =
        (List.ofFn fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ m r).prod ∧
      specMonomial hC hg hw (m, 0, 0) = chevalleySpec k C ζ
        (List.ofFn fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ m r).prod := by
  have h0 : deConciniKacSpecialization.K k C ζ 0 = 1 := by
    rw [← specHom_K hg, K_zero, map_one]
  have h1 : (List.ofFn fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^
      (0 : Fin w.length → ℕ) r).prod = 1 := List.prod_eq_one (by simp)
  constructor <;> rw [specMonomial_eq_mul hC hg hw, h0, h1] <;> simp

include hl hodd hd hζ

/-- The decreasing and the increasing products of the `E_β ^ l` agree. -/
theorem specE_nsmul (m : Fin w.length → ℕ) :
    specE C ζ w (l • m) = specMonomial hC hg hw (0, 0, l • m) := by
  rw [(specMonomial_halves hC hg hw _).1]
  refine (List.reverse_perm _).prod_eq' (List.pairwise_of_forall_mem_list fun x hx y _ => ?_)
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [Pi.smul_apply, smul_eq_mul, pow_mul]
  refine Commute.pow_left ?_ _
  exact (Subalgebra.mem_center_iff.1 (lCenter_le_center hC hl hodd hd hζ w
    (rootVector_pow_mem_lCenter_self w r).1) y).symm

/-- The images of these products under the Chevalley involution. -/
theorem specF_nsmul (m : Fin w.length → ℕ) :
    specF C ζ w (l • m) = specMonomial hC hg hw (l • m, 0, 0) := by
  rw [specF, specE_nsmul hC hl hodd hd hζ hg hw, (specMonomial_halves hC hg hw _).1,
    (specMonomial_halves hC hg hw _).2]

end QuantumGroup.Uq

namespace StatementNotions.GenusOne

open Uq.latticeSpecialization (K K_mul_K monomial)

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)
  {w : List I} (hw : G.cartan.IsLongestWord w) (n : Fin w.length → ℕ)
include hq hw

/-- The products of the `F_β ^ l` lie in the even part of the `l`-centre. -/
theorem lowerPower_mem : lowerPower G q w n ∈ powerPart G q ⊓ evenPart G q := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have h := (Uq.span_specF_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ G.weightDatum
    (injective_rootSum_weightDatum G)).le (Submodule.subset_span ⟨orderOf q • n, by simp, rfl⟩)
  exact ⟨(le_sup_right.trans le_sup_left : _ ≤ powerPart G q) h,
    Algebra.adjoin_mono (fun _ h => .inl (.inl h)) h.1⟩

/-- The products of the `E_β ^ l K_(-l β)` lie in the even part of the `l`-centre. -/
theorem raisePower_mem : raisePower G q w n ∈ powerPart G q ⊓ evenPart G q := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hg := Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime hζ
  have h := (Uq.span_specE_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ G.weightDatum
    (injective_rootSum_weightDatum G)).le (Submodule.subset_span ⟨orderOf q • n, by simp, rfl⟩)
  refine ⟨mul_mem ((le_sup_left.trans le_sup_left : _ ≤ powerPart G q) h)
    ((le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin
      ⟨-Uq.rootSum G.weightDatum (G.cartan.wordWeight w n), ?_⟩)), ?_⟩
  · simp only [map_nsmul, smul_neg]
  · obtain ⟨ν, hν⟩ : ∃ ν : I →₀ ℕ, G.cartan.wordWeight w (orderOf q • n) =
        ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero := by
      have h0 : 0 ≤ G.cartan.wordWeight w (orderOf q • n) := by
        rw [CartanDatum.wordWeight_apply]
        exact Finset.sum_nonneg fun r _ => nsmul_nonneg (hw.1.wordRoot_nonneg G.cartan r) _
      exact ⟨(G.cartan.wordWeight w (orderOf q • n)).mapRange Int.toNat rfl,
        Finsupp.ext fun i => (Int.toNat_of_nonneg (h0 i)).symm⟩
    have h1 := (Uq.span_specE G.isFiniteType hw hg ν).le (Submodule.subset_span ⟨_, hν, rfl⟩)
    have h2 : Uq.rootSum G.weightDatum (ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) =
        Finsupp.linearCombination ℕ G.root ν := by
      rw [rootSum_weightDatum, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • G.root i) fun i => zero_smul ℤ _]
      simp
    rw [raisePower, hν, h2]
    generalize Uq.specE G.cartan q w (orderOf q • n) = u at h1
    induction h1 using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, rfl, rfl⟩ := hu
      have h3 := K_mul_prod_E_mem_evenPart (q := q) (G := G) v 0
      rw [neg_zero, Uq.latticeSpecialization.K_zero, one_mul, zero_add] at h3
      rw [map_list_prod, List.map_map]
      simpa [Function.comp_def] using h3
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, smul_mul_assoc]; exact Subalgebra.smul_mem _ ha c

omit n hq in
/-- The `K_(l x)` are such monomials, for every lattice of weights. -/
theorem K_mem_span_monomial {M : Type*} [AddCommGroup M] (R : LatticeDatum G.cartan M)
    (hg : Uq.IsGoodValue G.cartan q) (x : M) : K ℂ R q (orderOf q • x) ∈
      Submodule.span ℂ (Set.range fun p => monomial R G.isFiniteType hg hw (orderOf q • p)) := by
  refine Submodule.subset_span ⟨(0, x, 0), ?_⟩
  have h : Uq.specMonomial G.isFiniteType hg hw (0, 0, 0) = 1 := by
    rw [Uq.specMonomial_torus, ← Uq.specHom_K hg, Uq.K_zero, map_one]
  change monomial R G.isFiniteType hg hw (orderOf q • 0, orderOf q • x, orderOf q • 0) = _
  rw [smul_zero, monomial, h, map_one, one_mul, mul_one]

omit n in
/-- **The monomials with exponents and torus parts divisible by `l`** are products of the `K_(l x)`
and elements of the even part of the `l`-centre. -/
theorem span_monomial_le (hg : Uq.IsGoodValue G.cartan q) :
    Submodule.span ℂ (Set.range fun p => monomial G.weightDatum G.isFiniteType hg hw
      (orderOf q • p)) ≤ Submodule.span ℂ {u | ∃ x, ∃ b ∈ powerPart G q ⊓ evenPart G q,
        K ℂ G.weightDatum q (orderOf q • x) * b = u} := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  rw [Submodule.span_le]
  rintro _ ⟨⟨a, y, b⟩, rfl⟩
  refine Submodule.subset_span ⟨y + Uq.rootSum G.weightDatum (G.cartan.wordWeight w b), _,
    mul_mem (lowerPower_mem hq hw a) (raisePower_mem hq hw b), ?_⟩
  change _ = monomial G.weightDatum G.isFiniteType hg hw
    (orderOf q • a, orderOf q • y, orderOf q • b)
  rw [monomial, ← Uq.specF_nsmul G.isFiniteType hq.one_lt hq.odd hq.coprime hζ hg hw,
    ← Uq.specE_nsmul G.isFiniteType hq.one_lt hq.odd hq.coprime hζ hg hw, lowerPower, raisePower,
    ← (commute_K_orderOf_smul y _).eq, map_nsmul, map_nsmul, smul_add, ← K_mul_K, mul_assoc,
    mul_assoc]
  congr 1
  rw [(commute_K_orderOf_smul (Uq.rootSum G.weightDatum (G.cartan.wordWeight w b)) _).eq]
  simp only [mul_assoc, K_mul_K, neg_add_cancel, Uq.latticeSpecialization.K_zero, mul_one]

end StatementNotions.GenusOne

end
