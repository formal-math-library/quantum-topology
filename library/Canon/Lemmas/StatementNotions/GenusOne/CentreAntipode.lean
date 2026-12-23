/-
The antipode and the l-centre of the quantum group of a reductive group at a root of unity.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CentralProducts
import Canon.Lemmas.StatementNotions.GenusOne.EvenCentre

/-!
# The antipode and the `l`-centre

The antipode of a word in the `E_i` is the word in the opposite order and a torus element, up to a
scalar.  The central elements of the positive half are sums of words with weights that are multiples
of the order `l`, so their torus elements are central, too.  The same holds for the `F_i`.

## Main results

* `StatementNotions.GenusOne.antipode_mem_center`: the antipode preserves the centre.
* `StatementNotions.GenusOne.antipode_mem_powerPart`: the antipode preserves the `l`-centre.
-/

open HopfAlgebra QuantumGroup
open Uq.latticeSpecialization

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- The antipode of a central element is central. -/
theorem antipode_mem_center {z : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hz : z ∈ Subalgebra.center ℂ _) : antipode ℂ z ∈ Subalgebra.center ℂ _ :=
  Subalgebra.mem_center_iff.2 fun b => by
    obtain ⟨b, rfl⟩ := (bijective_antipode G (q := q)).2 b
    rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib, Subalgebra.mem_center_iff.1 hz]

section Words

variable {Y : I → Uq.deConciniKacSpecialization ℂ G.cartan q} {s : ℤ}
  (hS : ∀ i, ∃ c : ℂ, antipode ℂ (ofRootLattice G.weightDatum (Y i)) =
    c • (ofRootLattice G.weightDatum (Y i) * K ℂ _ q (-(s • G.root i))))
  (hY : ∀ i x, ∃ c : ℂ, ofRootLattice G.weightDatum (Y i) * K ℂ _ q x =
    c • (K ℂ _ q x * ofRootLattice G.weightDatum (Y i)))
include hS hY

/-- The antipode of a word in generators, up to a torus element. -/
private theorem antipode_mul_K_mem (v : List I) :
    antipode ℂ (ofRootLattice G.weightDatum (v.map Y).prod) *
      K ℂ _ q (v.map fun i => s • G.root i).sum ∈
        Algebra.adjoin ℂ (Set.range fun i => ofRootLattice G.weightDatum (Y i)) := by
  induction v with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.sum_nil, map_one, antipode_one, K_zero,
      one_mul]
    exact one_mem _
  | cons i v ih =>
    obtain ⟨c, hc⟩ := hS i
    obtain ⟨c', hc'⟩ := hY i (v.map fun i => s • G.root i).sum
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      antipode_mul_antidistrib, hc, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc _ (K ..),
      K_mul_K, neg_add_cancel_left, hc', mul_smul_comm, ← mul_assoc]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (mul_mem ih
      (Algebra.subset_adjoin ⟨i, rfl⟩)) _) _

/-- The antipode of the central elements of a half. -/
private theorem antipode_mem_of_span_eq {w : List I} (hw : G.cartan.IsLongestWord w)
    {Z : (Fin w.length → ℕ) → Uq.deConciniKacSpecialization ℂ G.cartan q}
    (hZ : ∀ ν : I →₀ ℕ, Submodule.span ℂ
      (Z '' {n | G.cartan.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
        Submodule.span ℂ {u | ∃ v : List I, (v.map fun i => Finsupp.single i 1).sum = ν ∧
          (v.map Y).prod = u})
    (hZ' : Submodule.span ℂ ((fun n => ofRootLattice G.weightDatum (Z n)) ''
      {n | ∀ r, orderOf q ∣ n r}) = Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range fun i =>
        ofRootLattice G.weightDatum (Y i)) ⊓ Subalgebra.center ℂ _))
    (hle : Algebra.adjoin ℂ (Set.range fun i => ofRootLattice G.weightDatum (Y i)) ⊓
      Subalgebra.center ℂ _ ≤ powerPart G q) {z : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hz : z ∈ Algebra.adjoin ℂ (Set.range fun i => ofRootLattice G.weightDatum (Y i)) ⊓
      Subalgebra.center ℂ _) : antipode ℂ z ∈ powerPart G q := by
  refine (Submodule.span_le (p := (Subalgebra.toSubmodule (powerPart G q)).comap
    (antipode ℂ))).2 ?_ (hZ'.ge hz)
  rintro _ ⟨n, hn, rfl⟩
  have hc := hZ'.le (Submodule.subset_span ⟨n, hn, rfl⟩)
  choose m hm using hn
  obtain rfl : n = orderOf q • m := funext hm
  -- the degree
  obtain ⟨ν, hν⟩ : ∃ ν : I →₀ ℕ, G.cartan.wordWeight w m = ν.mapRange (↑) Nat.cast_zero := by
    have h : 0 ≤ G.cartan.wordWeight w m := by
      rw [CartanDatum.wordWeight_apply]
      exact Finset.sum_nonneg fun r _ => nsmul_nonneg
        (CartanDatum.IsReducedWord.wordRoot_nonneg G.cartan hw.1 r) _
    exact ⟨(G.cartan.wordWeight w m).mapRange Int.toNat rfl, Finsupp.ext fun i =>
      (Int.toNat_of_nonneg (h i)).symm⟩
  set y := s • Uq.rootSum G.weightDatum (G.cartan.wordWeight w m) with hy
  have h1 : antipode ℂ (ofRootLattice G.weightDatum (Z (orderOf q • m))) *
      K ℂ _ q (orderOf q • y) ∈
        Algebra.adjoin ℂ (Set.range fun i => ofRootLattice G.weightDatum (Y i)) := by
    have h2 := (hZ (orderOf q • ν)).le (Submodule.subset_span ⟨orderOf q • m, by
      rw [Set.mem_ofPred, map_nsmul, hν, Finsupp.mapRange_smul _ _ fun n => by simp], rfl⟩)
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℂ _)).comap
      (LinearMap.mulRight ℂ (K ℂ _ q (orderOf q • y)) ∘ₗ antipode ℂ ∘ₗ
        (ofRootLattice G.weightDatum).toLinearMap))).2 ?_ h2
    rintro _ ⟨v, hv, rfl⟩
    have h3 : (v.map G.root).sum = _ := (rootSum_mapRange (R := G.weightDatum) v).symm
    rw [hv, Finsupp.mapRange_smul _ _ fun n => by simp, map_nsmul, ← hν] at h3
    have h4 : (v.map fun i => s • G.root i).sum = orderOf q • y := by
      rw [hy, smul_comm, ← h3, List.smul_sum, List.map_map]
      rfl
    exact h4 ▸ antipode_mul_K_mem hS hY v
  have h2 := mul_mem (hle ⟨h1, mul_mem (antipode_mem_center hc.2) (K_orderOf_smul_mem_center y)⟩)
    ((le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨-y, rfl⟩))
  rwa [mul_assoc, K_mul_K, ← smul_add, add_neg_cancel, smul_zero, K_zero, mul_one] at h2

end Words

/-- **The antipode preserves the `l`-centre.** -/
theorem antipode_mem_powerPart {z : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hz : z ∈ powerPart G q) : antipode ℂ z ∈ powerPart G q := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  have hR := injective_rootSum_weightDatum G
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hg := Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime hζ
  obtain ⟨hE, hF, hK⟩ := (exists_antipode q hR).choose_spec
  have hsE := Uq.span_specE_powers G.isFiniteType hw hq.1.one_lt hq.1.odd hq.1.coprime hζ _ hR
  have hsF := Uq.span_specF_powers G.isFiniteType hw hq.1.one_lt hq.1.odd hq.1.coprime hζ _ hR
  suffices h : powerPart G q ≤ (powerPart G q).op.comap (exists_antipode q hR).choose from h hz
  refine sup_le (sup_le (fun z hz => ?_) fun z hz => ?_) (Algebra.adjoin_le ?_)
  · have h : (fun i => ofRootLattice G.weightDatum (Uq.deConciniKacSpecialization.E ℂ _ q i)) =
        E ℂ G.weightDatum q := funext fun i => ofRootLattice_E i
    refine antipode_mem_of_span_eq (Y := Uq.deConciniKacSpecialization.E ℂ _ q) (s := 1)
      (fun i => ⟨-1, ?_⟩) (fun i x => ?_) hw (Uq.span_specE G.isFiniteType hw hg) (by rwa [h])
      (by rw [h]; exact le_sup_left.trans' le_sup_left) (by rwa [h])
    · rw [ofRootLattice_E, neg_one_smul, one_smul]
      exact congrArg MulOpposite.unop (hE i)
    · rw [ofRootLattice_E]
      exact ⟨_, (eq_inv_smul_iff₀ (Units.ne_zero _)).2 (K_mul_E x i).symm⟩
  · have h : (fun i => ofRootLattice G.weightDatum (Uq.deConciniKacSpecialization.F ℂ _ q i)) =
        F ℂ G.weightDatum q := funext fun i => ofRootLattice_F i
    refine antipode_mem_of_span_eq (Y := Uq.deConciniKacSpecialization.F ℂ _ q) (s := -1)
      (fun i => ⟨-((q ^ (-G.weightDatum.pairing i (G.root i)) : ℂˣ) : ℂ), ?_⟩)
      (fun i x => ?_) hw (Uq.span_specF G.isFiniteType hw hg) (by rwa [h])
      (by rw [h]; exact le_sup_left.trans' le_sup_right) (by rwa [h])
    · rw [ofRootLattice_F, neg_one_smul, neg_neg, neg_smul, ← K_mul_F]
      exact congrArg MulOpposite.unop (hF i)
    · rw [ofRootLattice_F]
      exact ⟨_, (eq_inv_smul_iff₀ (Units.ne_zero _)).2 (K_mul_F x i).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact (le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨-x, (congrArg
      (K ℂ G.weightDatum q) (smul_neg _ x)).trans (congrArg MulOpposite.unop (hK _)).symm⟩)

end StatementNotions.GenusOne

end
