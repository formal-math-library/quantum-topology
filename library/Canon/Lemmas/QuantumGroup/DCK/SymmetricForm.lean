/-
The Frobenius form of the specialised De Concini-Kac form over its l-centre is a trace.
-/
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentral
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.RMatrix.OrthogonalExpansion
import Canon.Lemmas.RingTheory.LeadingExponent.Frobenius

/-!
# The Frobenius form of the De Concini–Kac form is a trace

At a primitive `l`-th root of unity let `τ` be the coordinate over the `l`-centre of the monomial
in which all root vectors have the exponent `l - 1`.  A generator shifts the degree by at most a
simple root, so only the leading terms of its products with the basis matter for `τ`, and these
agree because the sum of the positive roots pairs with `α_i` to `(α_i, α_i)`.

## Main result

* `Uq.latticeSpecialization.coord_mul_comm`: `τ (x y) = τ (y x)`.
-/

noncomputable section

open Finsupp LeadingExponent

namespace QuantumGroup

/-- The antisymmetrised form of the roots of a longest word vanishes at the sum of the roots. -/
theorem CartanDatum.wordSkew_one {I : Type*} [Fintype I] (C : CartanDatum I)
    {w : List I} (hw : C.IsLongestWord w) (r : Fin w.length) : C.wordSkew w r 1 = 0 := by
  have h1 := C.wordSkew_add_latticeForm w r 1
  have h2 := C.simpleCoroot_triangular w C.twoRho r
  have h3 (i : I) : C.simpleCoroot i C.twoRho = 2 := by
    rw [simpleCoroot_eq_sum, ← toWeight_apply,
      (IsLongestWord.isFiniteType C hw).toWeight_twoRho_apply]
  have h4 : C.wordCombination w 1 = C.twoRho := by
    rw [← C.sum_wordRoot_eq_twoRho hw, wordCombination_apply]
    simp
  have h5 : ∑ s, (if s < r then C.latticeForm (C.wordRoot w r) (C.wordRoot w s) * 2 else 0) =
      2 * ∑ s, if s < r then C.latticeForm (C.wordRoot w r) (C.wordRoot w s) * 1 else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  simp only [h3] at h2
  rw [h5] at h2
  rw [h4, ← h2] at h1
  simp only [Pi.one_apply] at h1
  linarith

namespace Uq

universe u v

variable {I : Type u} {C : CartanDatum I}

/-- The antisymmetrised leading exponent at a sum of two indices. -/
theorem dckTwist_add_sub (w : List I)
    (p q : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    dckTwist C w (p + q) p - dckTwist C w p (p + q) = dckTwist C w q p - dckTwist C w p q := by
  obtain ⟨a, μ, b⟩ := p
  obtain ⟨a', μ', b'⟩ := q
  have h := dckTwist_sub_dckTwist (C := C) w a a b b μ μ
  have h1 (x y : Fin w.length → ℕ) : (fun s => ((x + y) s : ℤ)) =
      (fun s => (x s : ℤ)) + fun s => (y s : ℤ) := funext fun s => Nat.cast_add _ _
  rw [sub_self] at h
  rw [Prod.mk_add_mk, Prod.mk_add_mk, dckTwist_sub_dckTwist, dckTwist_sub_dckTwist, h1, h1]
  simp only [map_add, add_sub_add_comm, add_add_add_comm, mul_add, Finset.sum_add_distrib,
    AddMonoidHom.add_apply] at h ⊢
  linarith

/-- Exponents of height zero vanish. -/
theorem eq_zero_of_height_wordWeight {w : List I} (hw : C.IsReducedWord w) {x : Fin w.length → ℕ}
    (h : height (C.wordWeight w x) ≤ 0) : x = 0 := by
  by_contra hx
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hx
  have h1 (s : Fin w.length) : 1 ≤ height (C.wordRoot w s) := CartanDatum.one_le_height_of_nonneg
    (CartanDatum.IsReducedWord.wordRoot_nonneg C hw s) (C.wordRoot_ne_zero w s)
  rw [CartanDatum.wordWeight_apply, map_sum] at h
  refine absurd h (not_le.2 (Finset.sum_pos' (fun s _ => ?_) ⟨r, Finset.mem_univ r, ?_⟩))
  · rw [map_nsmul]
    exact nsmul_nonneg (zero_le_one.trans (h1 s)) _
  · rw [map_nsmul]
    exact nsmul_pos (zero_lt_one.trans_le (h1 r)) hr

/-- Exponents with the degree of a simple root are those of one root vector. -/
theorem exists_eq_single_of_wordWeight_eq {w : List I} (hw : C.IsReducedWord w) {i : I}
    {x : Fin w.length → ℕ} (h : C.wordWeight w x = single i 1) :
    ∃ r, C.wordRoot w r = single i 1 ∧ x = Pi.single r 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact one_ne_zero (single_eq_zero.1 h.symm)
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hx
  have h1 : x - Pi.single s 1 + Pi.single s 1 = x := by
    refine funext fun t => Nat.sub_add_cancel ?_
    obtain rfl | ht := eq_or_ne t s
    · rw [Pi.single_eq_same]
      exact Nat.one_le_iff_ne_zero.2 hs
    · rw [Pi.single_eq_of_ne ht]
      exact Nat.zero_le _
  have h2 : C.wordWeight w (Pi.single s 1) = C.wordRoot w s := by
    rw [CartanDatum.wordWeight_apply, Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht, zero_smul]
    · simp
  have h3 := CartanDatum.one_le_height_of_nonneg
    (CartanDatum.IsReducedWord.wordRoot_nonneg C hw s) (C.wordRoot_ne_zero w s)
  have h4 : x - Pi.single s 1 = 0 := by
    refine eq_zero_of_height_wordWeight hw ?_
    have h5 := congrArg height h
    rw [← h1, map_add, map_add, h2, show height (single i 1) = 1 by simp [height]] at h5
    linarith
  rw [h4, zero_add] at h1
  exact ⟨s, by rw [← h2, h1, h], h1.symm⟩

/-- Exponents with the degree of a simple root are determined by it. -/
theorem eq_of_wordWeight_eq_single {w : List I} (hw : C.IsReducedWord w) {i : I}
    {x y : Fin w.length → ℕ} (hx : C.wordWeight w x = single i 1)
    (hy : C.wordWeight w y = single i 1) : x = y := by
  obtain ⟨r, hr, rfl⟩ := exists_eq_single_of_wordWeight_eq hw hx
  obtain ⟨s, hs, rfl⟩ := exists_eq_single_of_wordWeight_eq hw hy
  rw [CartanDatum.IsReducedWord.wordRoot_injective C hw (hr.trans hs.symm)]

variable [Fintype I]

/-- The leading coefficients are symmetric if the sum of the indices has the class of the top
monomial. -/
theorem dvd_dckTwist_sub {l : ℕ} {w : List I} (hw : C.IsLongestWord w)
    {p q : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)}
    (h : dckClass l w (p + q) = (-1, 0, -1)) :
    (l : ℤ) ∣ dckTwist C w q p - dckTwist C w p q := by
  rw [← dckTwist_add_sub]
  refine (mem_dckRadical_iff w (p + q)).1 ?_ p
  have h1 : CartanDatum.modReduce l w (intIndex w (p + q)) =
      CartanDatum.modReduce l w (-1, 0, -1) := by
    refine h.trans ?_
    ext <;> simp [CartanDatum.modReduce]
  refine (C.mem_dckRadical_iff_of_modReduce_eq h1).2 ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩
  · simp [C.wordSkew_one hw]
  · simp [C.wordSkew_one hw]
  · simp

omit [Fintype I] in
/-- If `p` is the only index of its degree and height, an index below `p + q` of the same degree,
where `q` is reduced, does not have the exponents of the top monomial. -/
theorem not_top_of_isDckLower {l : ℕ} {w : List I}
    {p q r : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)}
    (hp : ∀ x y : Fin w.length → ℕ,
      height (C.wordWeight w x) + height (C.wordWeight w y) ≤ dckHeight C w p →
      C.wordWeight w y - C.wordWeight w x = C.wordWeight w p.2.2 - C.wordWeight w p.1 →
      x = p.1 ∧ y = p.2.2)
    (hq : ∀ s, q.1 s < l ∧ q.2.2 s < l) (h1 : IsDckLower C w r (p + q))
    (h2 : C.wordWeight w r.2.2 - C.wordWeight w r.1 =
      C.wordWeight w (p + q).2.2 - C.wordWeight w (p + q).1) :
    ¬ ∀ s, (r.1 s : ZMod l) = -1 ∧ (r.2.2 s : ZMod l) = -1 := by
  intro h
  have h3 {a c : Fin w.length → ℕ} (ha : ∀ s, (a s : ZMod l) = -1) (hc : ∀ s, c s < l) :
      ∃ x : Fin w.length → ℕ, a = x + c := by
    refine ⟨fun s => a s - c s, funext fun s => (Nat.sub_add_cancel ?_).symm⟩
    have h4 : ((a s + 1 : ℕ) : ZMod l) = 0 := by
      rw [Nat.cast_add, ha s, Nat.cast_one, neg_add_cancel]
    exact Nat.le_of_lt_succ ((hc s).trans_le
      (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 h4)))
  obtain ⟨x, hx⟩ := h3 (fun s => (h s).1) fun s => (hq s).1
  obtain ⟨y, hy⟩ := h3 (fun s => (h s).2) fun s => (hq s).2
  have h4 : dckHeight C w r ≤ dckHeight C w (p + q) := h1.elim le_of_lt fun h => h.1.le
  have h5 : r = (x, r.2.1 - q.2.1, y) + q :=
    Prod.ext hx (Prod.ext (sub_add_cancel _ _).symm hy)
  rw [h5, map_add, map_add, add_le_add_iff_right] at h4
  rw [h5] at h2
  simp only [Prod.fst_add, Prod.snd_add, map_add, add_sub_add_comm, add_left_inj] at h2
  obtain ⟨rfl, rfl⟩ := hp x y h4 h2
  have h6 : dckHeight C w r = dckHeight C w (p + q) := by
    rw [h5, map_add, map_add]
    rfl
  obtain h7 | ⟨-, h7 | h7⟩ := h1
  · exact h7.ne h6
  · exact h7.ne (congrArg toLex hx)
  · exact h7.2.ne (congrArg toLex hy)

variable [DecidableEq I]

section Monomials

variable {k : Type v} [Field k] {ζ : kˣ} {w : List I} (hC : C.IsFiniteType)
  (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)

/-- The straightening of a product of two monomials keeps the degree. -/
theorem specMonomial_mul_sub_mem_degree
    (p q : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    specMonomial hC hg hw p * specMonomial hC hg hw q -
        ((ζ ^ dckTwist C w p q : kˣ) : k) • specMonomial hC hg hw (p + q) ∈
      Submodule.span k (specMonomial hC hg hw '' ({c | IsDckLower C w c (p + q)} ∩
        {c | C.wordWeight w c.2.2 - C.wordWeight w c.1 =
          C.wordWeight w (p + q).2.2 - C.wordWeight w (p + q).1})) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  have h1 := specMonomial_mul_sub_mem hC hg hw p q
  have h2 := dckLocalMk_mem_span_of_mem_gradedPart hC hg hw
    (y := ⟨_, dckMonomial_mem_dckLocalForm hC hg hw p⟩ *
      ⟨_, dckMonomial_mem_dckLocalForm hC hg hw q⟩)
    (SetLike.mul_mem_graded (dckMonomial_mem_gradedPart hC genericParameter_not_root w p)
      (dckMonomial_mem_gradedPart hC genericParameter_not_root w q))
  rw [map_mul, ← add_sub_add_comm, ← map_add, ← map_add] at h2
  have h3 := sub_mem h2 (Submodule.smul_mem _ ((ζ ^ dckTwist C w p q : kˣ) : k)
    (Submodule.subset_span ⟨p + q, rfl, rfl⟩))
  rw [← hb] at h1 ⊢
  rw [b.mem_span_image] at h1 ⊢
  exact Set.subset_inter h1 (b.mem_span_image.1 (hb ▸ h3))

include hC hg hw in
/-- The generator `E_i` is a multiple of the root vector of its simple root. -/
theorem E_mem_span_posRootVector (i : I) : deConciniKacSpecialization.E k C ζ i ∈
    Submodule.span k (deConciniKacSpecialization.posRootVector k C ζ w ''
      {r | C.wordRoot w r = single i 1}) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  have h1 : deConciniKacSpecialization.E k C ζ i ∈ Submodule.span k (b '' Set.range fun a =>
      ((0, 0, a) : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) := by
    rw [hb, ← Set.range_comp]
    exact (adjoin_E_eq_span_specMonomial hC hg hw).le (Algebra.subset_adjoin ⟨i, rfl⟩)
  have h2 := specPart_le_span_specMonomial hC hg hw _ (E_mem_specPart hg i)
  rw [← hb] at h2
  rw [b.mem_span_image] at h1 h2
  refine Submodule.span_le.2 ?_ (b.mem_span_image.2 (Set.subset_inter h1 h2))
  rintro _ ⟨_, ⟨⟨a, rfl⟩, ha⟩, rfl⟩
  rw [Set.mem_ofPred_eq, map_zero, sub_zero] at ha
  obtain ⟨r, hr, rfl⟩ := exists_eq_single_of_wordWeight_eq hw.1 ha
  rw [hb, specMonomial_single_pos, pow_one]
  exact Submodule.subset_span ⟨r, hr, rfl⟩

end Monomials

namespace latticeSpecialization

variable {Λ J : Type*} [AddCommGroup Λ] [Fintype J] {R : LatticeDatum C Λ} {k : Type v} [Field k]
  {ζ : kˣ} {l : ℕ} {w : List I} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
  (hw : C.IsLongestWord w) (β : Module.Basis J ℤ Λ)

/-- **The Frobenius form of the specialised form over its `l`-centre is a trace.** -/
theorem coord_mul_comm [NeZero l] (hζ : IsPrimitiveRoot (ζ : k) l)
    {b : Module.Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k
      (latticeSpecialization k R ζ)} (hb : ⇑b = monomial R hC hg hw)
    (h : IsCentralLattice b l (latticeClass β l w) (latticeRep β l w) (latticeDiv β l w))
    {Z : Type*} [CommRing Z] [Algebra Z (latticeSpecialization k R ζ)]
    (hZ : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔ x ∈ h.latticeHom.range)
    {e : Module.Basis ((Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l)) Z
      (latticeSpecialization k R ζ)} (he : ⇑e = fun g => b (latticeRep β l w g))
    (x y : latticeSpecialization k R ζ) :
    e.coord (-1, 0, -1) (x * y) = e.coord (-1, 0, -1) (y * x) := by
  have hρ (g : (Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l)) (s) :
      (latticeRep β l w g).1 s < l ∧ (latticeRep β l w g).2.2 s < l :=
    ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have hg₀ (p) (hp : latticeClass β l w p = (-1, 0, -1)) :
      (∀ s, (p.1 s : ZMod l) = -1 ∧ (p.2.2 s : ZMod l) = -1) ∧ ∃ y, p.2.1 = l • y := by
    refine ⟨fun s => ⟨congrFun (congrArg Prod.fst hp) s,
      congrFun (congrArg (fun q => q.2.2) hp) s⟩, (latticeDiv β l w p).2.1, ?_⟩
    have h1 := congrArg (fun q => q.2.1) (h.nsmul_div_add p)
    rw [hp] at h1
    have h2 : (latticeRep β l w (-1, 0, -1)).2.1 = 0 := by
      simp [latticeRep]
    have h3 : l • (latticeDiv β l w p).2.1 + (latticeRep β l w (-1, 0, -1)).2.1 = p.2.1 := h1
    rw [← h3, h2, add_zero]
  generalize ((-1, 0, -1) :
    (Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l)) = g₀ at hg₀ ⊢
  have h0 {S : Set _} (hS : ∀ p ∈ S, latticeClass β l w p ≠ g₀) {x}
      (hx : x ∈ Submodule.span k (b '' S)) : e.coord g₀ x = 0 := h.coord_eq_zero hZ he hS hx
  -- scalars
  have hk (a : k) {x x'} (hx : e.coord g₀ x = e.coord g₀ x') :
      e.coord g₀ (a • x) = e.coord g₀ (a • x') := by
    obtain ⟨z, hz⟩ := (hZ (algebraMap k _ a)).2 (Subalgebra.algebraMap_mem _ a)
    rw [Algebra.smul_def, Algebra.smul_def, ← hz, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, hx]
  -- the generators `E_i` and `F_i`
  have h1 {p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)} (hp0 : p.2.1 = 0)
      (hp : ∀ x y : Fin w.length → ℕ,
        height (C.wordWeight w x) + height (C.wordWeight w y) ≤ dckHeight C w p →
        C.wordWeight w y - C.wordWeight w x = C.wordWeight w p.2.2 - C.wordWeight w p.1 →
        x = p.1 ∧ y = p.2.2) (x) :
      e.coord g₀ (ofRootLattice R (specMonomial hC hg hw p) * x) =
        e.coord g₀ (x * ofRootLattice R (specMonomial hC hg hw p)) := by
    refine LinearMap.congr_fun (f := e.coord g₀ ∘ₗ LinearMap.mulLeft Z _)
      (g := e.coord g₀ ∘ₗ LinearMap.mulRight Z _) (e.ext fun g => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, congrFun he g]
    obtain ⟨⟨a, x, c⟩, hg'⟩ : ∃ r, latticeRep β l w g = r := ⟨_, rfl⟩
    have hq (s) : a s < l ∧ c s < l := by simpa [hg'] using hρ g s
    rw [hg']
    let q : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) := (a, 0, c)
    -- the basis vector
    have hm (r : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
        ofRootLattice R (specMonomial hC hg hw r) * K k R ζ x =
          ((ζ ^ (-R.rootForm (C.wordWeight w r.2.2) x) : kˣ) : k) •
            b (r.1, rootSum R r.2.1 + x, r.2.2) := by
      rw [ofRootLattice_specMonomial, monomial_mul_K, hb]
    have hgm : b (a, x, c) = ((ζ ^ R.rootForm (C.wordWeight w c) x : kˣ) : k) •
        (ofRootLattice R (specMonomial hC hg hw q) * K k R ζ x) := by
      rw [hm, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul, map_zero, zero_add]
    rw [hgm, mul_smul_comm, smul_mul_assoc]
    refine hk _ ?_
    -- lower terms do not contribute
    have hlow {y} (hy : y ∈ Submodule.span k (specMonomial hC hg hw ''
        {r | ¬ ∀ s, (r.1 s : ZMod l) = -1 ∧ (r.2.2 s : ZMod l) = -1})) :
        e.coord g₀ (ofRootLattice R y * K k R ζ x) = 0 := by
      refine h0 (S := {r | ¬ ∀ s, (r.1 s : ZMod l) = -1 ∧ (r.2.2 s : ZMod l) = -1})
        (fun r hr hr' => hr (hg₀ r hr').1) ?_
      refine (Submodule.span_le (p := (Submodule.span k _).comap
        (LinearMap.mulRight k (K k R ζ x) ∘ₗ (ofRootLattice R).toLinearMap))).2 ?_ hy
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, hm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hr, rfl⟩)
    have h2 := hlow (Submodule.span_mono (Set.image_mono fun r hr =>
      not_top_of_isDckLower hp hq hr.1 hr.2) (specMonomial_mul_sub_mem_degree hC hg hw p q))
    have h3 := specMonomial_mul_sub_mem_degree hC hg hw q p
    rw [add_comm q p] at h3
    have h4 := hlow (Submodule.span_mono (Set.image_mono fun r hr =>
      not_top_of_isDckLower hp hq hr.1 hr.2) h3)
    rw [map_sub, sub_mul, map_sub, sub_eq_zero, map_mul (ofRootLattice R), map_smul,
      smul_mul_assoc] at h2 h4
    rw [← mul_assoc, h2, mul_assoc, K_mul_ofRootLattice hg (specMonomial_mem_specPart hC hg hw p),
      mul_smul_comm, ← mul_assoc, hk _ h4]
    by_cases h5 : latticeClass β l w ((p + q).1, x, (p + q).2.2) = g₀
    · obtain ⟨h6, y, rfl⟩ := hg₀ _ h5
      have h7 : dckClass l w (p + q) = (-1, 0, -1) := by
        rw [dckClass_apply]
        refine Prod.ext (funext fun s => (h6 s).1) (Prod.ext ?_ (funext fun s => (h6 s).2))
        funext i
        simp [hp0, q]
      have hζ' := IsPrimitiveRoot.coe_units_iff.1 hζ
      have h8 := (hζ'.zpow_eq_one_iff_dvd _).2 (dvd_dckTwist_sub hw h7)
      rw [zpow_sub, mul_inv_eq_one] at h8
      rw [map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, hζ'.pow_eq_one, one_zpow,
        Units.val_one, one_smul, h8]
    · have h6 (a : k) : e.coord g₀ (a • (ofRootLattice R (specMonomial hC hg hw (p + q)) *
          K k R ζ x)) = 0 := by
        refine h0 (S := {((p + q).1, x, (p + q).2.2)}) (fun r hr => hr ▸ h5) ?_
        rw [hm, show (p + q).2.1 = 0 by simp [hp0, q], map_zero, zero_add]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, rfl⟩))
      rw [h6, smul_smul, h6]
  -- the generators `K_μ`
  have h2 (μ : Λ) (x) : e.coord g₀ (K k R ζ μ * x) = e.coord g₀ (x * K k R ζ μ) := by
    refine LinearMap.congr_fun (f := e.coord g₀ ∘ₗ LinearMap.mulLeft Z _)
      (g := e.coord g₀ ∘ₗ LinearMap.mulRight Z _) (e.ext fun g => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, congrFun he g]
    obtain ⟨⟨a, x, c⟩, hg'⟩ : ∃ r, latticeRep β l w g = r := ⟨_, rfl⟩
    have hq (s) : a s < l ∧ c s < l := by simpa [hg'] using hρ g s
    rw [hg', hb, K_mul_monomial, monomial_mul_K, add_comm μ x, ← hb]
    by_cases h3 : latticeClass β l w (a, x + μ, c) = g₀
    · have h4 : a = c := funext fun s => by
        have h5 := (hg₀ _ h3).1 s
        have h6 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (h5.1.trans h5.2.symm)
        rwa [Nat.mod_eq_of_lt (hq s).1, Nat.mod_eq_of_lt (hq s).2] at h6
      rw [h4]
    · have h4 (a' : k) : e.coord g₀ (a' • b (a, x + μ, c)) = 0 :=
        h0 (S := {(a, x + μ, c)}) (fun r hr => hr ▸ h3)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, rfl⟩))
      rw [h4, h4]
  let T : Subalgebra k (latticeSpecialization k R ζ) :=
    { carrier := {x | ∀ y, e.coord g₀ (x * y) = e.coord g₀ (y * x)}
      mul_mem' := fun {x x'} h h' y => by rw [mul_assoc, h, mul_assoc, h', mul_assoc]
      add_mem' := fun {x x'} h h' y => by rw [add_mul, mul_add, map_add, map_add, h, h']
      algebraMap_mem' := fun a y => by rw [Algebra.commutes] }
  suffices h3 : T = ⊤ from (h3.ge (Algebra.mem_top (x := x)) :) y
  rw [eq_top_iff, ← adjoin_eq_top]
  refine Algebra.adjoin_le ?_
  have hpos (x : Fin w.length → ℕ) : 0 ≤ height (C.wordWeight w x) := height_nonneg (by
    rw [CartanDatum.wordWeight_apply]
    exact Finset.sum_nonneg fun r _ => nsmul_nonneg
      (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) _)
  have hroot {i : I} {r : Fin w.length} (hr : C.wordRoot w r = single i 1) :
      C.wordWeight w (Pi.single r 1) = single i 1 := by
    rw [CartanDatum.wordWeight_apply, Finset.sum_eq_single r (fun s _ hs => by
      rw [Pi.single_eq_of_ne hs, zero_smul]) (by simp), Pi.single_eq_same, one_smul, hr]
  have hone (i : I) : height (single i 1) = 1 := by simp [height]
  have hE {i : I} {r : Fin w.length} (hr : C.wordRoot w r = single i 1) :
      ofRootLattice R (deConciniKacSpecialization.posRootVector k C ζ w r) ∈ T := by
    rw [← pow_one (deConciniKacSpecialization.posRootVector k C ζ w r),
      ← specMonomial_single_pos hC hg hw]
    refine h1 rfl fun x y h2 h3 => ?_
    have h4 := hroot hr
    simp only [dckHeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, zero_add, sub_zero, h4,
      hone] at h2 h3 ⊢
    have h5 := congrArg height h3
    rw [map_sub, hone] at h5
    obtain rfl := eq_zero_of_height_wordWeight hw.1 (x := x) (by linarith [hpos x])
    rw [map_zero, sub_zero] at h3
    exact ⟨rfl, eq_of_wordWeight_eq_single hw.1 h3 h4⟩
  have hF {i : I} {r : Fin w.length} (hr : C.wordRoot w r = single i 1) :
      ofRootLattice R (chevalleySpec k C ζ
        (deConciniKacSpecialization.posRootVector k C ζ w r)) ∈ T := by
    rw [← pow_one (chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r)),
      ← specMonomial_single_neg hC hg hw]
    refine h1 rfl fun x y h2 h3 => ?_
    have h4 := hroot hr
    simp only [dckHeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, add_zero, zero_sub, h4,
      hone] at h2 h3 ⊢
    have h5 := congrArg height h3
    rw [map_sub, map_neg, hone] at h5
    obtain rfl := eq_zero_of_height_wordWeight hw.1 (x := y) (by linarith [hpos y])
    rw [map_zero, zero_sub, neg_inj] at h3
    exact ⟨eq_of_wordWeight_eq_single hw.1 h3 h4, rfl⟩
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · rw [← ofRootLattice_E]
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule T).comap
      (ofRootLattice R).toLinearMap)).2 ?_ (E_mem_span_posRootVector hC hg hw i)
    rintro _ ⟨r, hr, rfl⟩
    exact hE hr
  · rw [← ofRootLattice_F, ← chevalleySpec_E]
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule T).comap
      ((ofRootLattice R).comp (chevalleySpec k C ζ : _ →ₐ[k] _)).toLinearMap)).2 ?_
        (E_mem_span_posRootVector hC hg hw i)
    rintro _ ⟨r, hr, rfl⟩
    exact hF hr
  · exact h2 μ

end latticeSpecialization

end Uq

end QuantumGroup
