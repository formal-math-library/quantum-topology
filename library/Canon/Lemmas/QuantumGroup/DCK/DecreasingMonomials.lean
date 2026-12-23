/-
The decreasing monomials in the root vectors: degrees, independence and central elements.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.RootMonomials
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# The decreasing monomials in the root vectors

Let `ζ` be a good value of the parameter and `w` a longest word.  The decreasing monomial `E(n)` in
the root vectors has the leading exponent `n` for the basis of the increasing monomials, so the
decreasing monomials of a degree are another basis of the positive part in this degree.

## Main results

* `Uq.span_specE`, `Uq.span_specF`: the decreasing monomials of a degree span the same as the words
  in the generators.
* `Uq.linearIndependent_specF_mul_K_mul_specE`: the products `F(m) K_x E(n)` are independent, `x` in
  the lattice of a datum.
* `Uq.span_specE_powers`, `Uq.span_specF_powers`: at a root of unity of order `l` the decreasing
  monomials with exponents divisible by `l` span the central elements of each half.
-/

noncomputable section

open Finsupp LeadingExponent

/-- Independent elements of the span of the vectors `e j` can take the place of the `e j` in an
independent family `g i (e j)`, where the `g i` are linear maps. -/
theorem LinearIndependent.of_mem_span {k V M ι κ κ' : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] {g : ι → V →ₗ[k] M} {e : κ → V} (he : LinearIndependent k e)
    (h : LinearIndependent k fun p : ι × κ => g p.1 (e p.2)) {e' : κ' → V}
    (he' : LinearIndependent k e') (hmem : ∀ j, e' j ∈ Submodule.span k (Set.range e)) :
    LinearIndependent k fun p : ι × κ' => g p.1 (e' p.2) := by
  let B := Finsupp.basis fun _ : ι => Module.Basis.span he
  let Φ : (ι →₀ Submodule.span k (Set.range e)) →ₗ[k] M :=
    Finsupp.lsum k fun i => g i ∘ₗ Submodule.subtype _
  have hB : Φ ∘ B = (fun p : ι × κ => g p.1 (e p.2)) ∘ Equiv.sigmaEquivProd ι κ :=
    funext fun p => by simp [B, Φ, Module.Basis.span_apply]
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => B.repr.map_eq_zero_iff.1 ?_
    rw [← B.linearCombination_repr x, Finsupp.apply_linearCombination, hB] at hx
    exact linearIndependent_iff.1 (h.comp _ (Equiv.injective _)) _ hx
  have h1 := (Finsupp.linearIndependent_single (fun (_ : ι) (j : κ') =>
    (⟨e' j, hmem j⟩ : Submodule.span k (Set.range e))) fun _ =>
      he'.of_comp (Submodule.subtype _)).map' Φ hΦ
  refine (linearIndependent_equiv' (Equiv.sigmaEquivProd ι κ') (funext fun p => ?_)).1 h1
  simp [Φ]

namespace LeadingExponent

variable {k A P Γ : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup Γ]
  [LinearOrder Γ] {b : Module.Basis P k A} {ord : P →+ Γ}

/-- Elements with distinct leading exponents are linearly independent. -/
theorem linearIndependent_of_hasLead {ι : Type*} (hinj : Function.Injective ord) {f : ι → A}
    {p : ι → P} (hf : ∀ i, HasLead b ord (f i) (p i)) (hp : Function.Injective p) :
    LinearIndependent k f := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  refine sum_ne_zero_of_hasLead (b := b) hinj (s := s.filter fun j => c j ≠ 0)
    ⟨i, Finset.mem_filter.2 ⟨hi, hci⟩⟩ (f := fun j => c j • f j) (p := p) (fun j hj => ?_)
    (fun j _ j' _ h => hp h) ?_
  · exact hasLead_of_mem_atMost hinj (Submodule.smul_mem _ _ (hf j).mem_atMost) (by
      rw [map_smul, Finsupp.smul_apply]
      exact mul_ne_zero (Finset.mem_filter.1 hj).2 (hf j).repr_ne_zero)
  · rw [← hc]
    exact Finset.sum_filter_of_ne fun j _ h h0 => h (by rw [h0, zero_smul])

/-- The leading exponent of a product of basis vectors. -/
theorem IsLeadingBasis.hasLead_prod [IsOrderedAddMonoid Γ] {c : P → P → k}
    (h : IsLeadingBasis b ord c) (h0 : b 0 = 1) (L : List P) :
    HasLead b ord (L.map b).prod L.sum := by
  have hb (p) : HasLead b ord (b p) p :=
    hasLead_of_mem_atMost h.ord_injective (basis_mem_atMost le_rfl) (by simp)
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.sum_nil, ← h0]
    exact hb 0
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb p).mul h ih

end LeadingExponent

namespace QuantumGroup

namespace Uq

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {w : List I}

section Degree

variable (hg : IsGoodValue C ζ)

/-- The degree of a word in the `E_i`. -/
theorem prod_E_mem_specPart (l : List I) :
    (l.map (deConciniKacSpecialization.E k C ζ)).prod ∈ specPart hg
      ((l.map fun i => Finsupp.single i 1).sum.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) := by
  have : SetLike.GradedMonoid (specPart hg) :=
    { one_mem := one_mem_specPart hg, mul_mem := fun _ _ _ _ => mul_mem_specPart hg }
  change _ ∈ specPart hg (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) _)
  rw [map_list_sum, List.map_map]
  exact SetLike.list_prod_map_mem_graded _ _ _ fun i _ => by simpa using E_mem_specPart hg i

/-- The words in the `E_i` are in the subalgebra that these generate. -/
theorem prod_E_mem_adjoin (l : List I) : (l.map (deConciniKacSpecialization.E k C ζ)).prod ∈
    Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ)) := by
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Algebra.subset_adjoin ⟨i, rfl⟩

/-- The Chevalley involution of `U_ζ` is injective. -/
theorem chevalleySpec_injective : Function.Injective (chevalleySpec k C ζ) :=
  Function.LeftInverse.injective (g := chevalleySpec k C ζ) fun x =>
    DFunLike.congr_fun chevalleySpec_comp_self x

/-- The Chevalley involution of `U_ζ` changes the sign of the degree. -/
theorem chevalleySpec_mem_specPart {γ : I →₀ ℤ} {x : deConciniKacSpecialization k C ζ}
    (hx : x ∈ specPart hg γ) : chevalleySpec k C ζ x ∈ specPart hg (-γ) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h : (chevalleySpec k C ζ).comp (specHom hg) = (specHom hg).comp (chevalleyHom k ζ _) :=
    hom_ext (fun i => by simp [specHom_E, specHom_F, chevalleySpec_E])
      (fun i => by simp [specHom_E, specHom_F, chevalleySpec_F])
      fun μ => by simp [specHom_K, chevalleySpec_K]
  exact ⟨_, chevalleyHom_mem_gradedPart hy, (DFunLike.congr_fun h y).symm⟩

end Degree

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)

/-- The decreasing monomials are in the subalgebra that the `E_i` generate. -/
theorem specE_mem_adjoin (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hw : C.IsReducedWord w)
    (n : Fin w.length → ℕ) :
    specE C ζ w n ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ)) := by
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
  exact pow_mem (posRootVector_mem_adjoin_E hC hg hw r) _

include hC hw

section Span

variable (hg : IsGoodValue C ζ)

/-- The leading exponent of a decreasing monomial. -/
theorem hasLead_specE {b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (deConciniKacSpecialization k C ζ)} (hb : ⇑b = specMonomial hC hg hw)
    (n : Fin w.length → ℕ) : HasLead b (dckOrd C w) (specE C ζ w n) (0, 0, n) := by
  have h := (isLeadingBasis_specMonomial hC hg hw b hb).hasLead_prod (by
    rw [hb, show (0 : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) = (0, 0, 0) from rfl,
      specMonomial_torus hC hg hw, ← specHom_K hg, K_zero, map_one])
    (List.ofFn fun r => ((0, 0, Pi.single r (n r)) :
      (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))).reverse
  rw [List.map_reverse, List.map_ofFn, List.sum_reverse, List.sum_ofFn] at h
  convert h using 1
  · simp only [specE, hb, Function.comp_def, specMonomial_single_pos hC hg hw]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Prod.fst_sum]
    · rw [Prod.snd_sum, Prod.snd_sum]
      exact (Finset.univ_sum_single n).symm

include hg in
/-- The decreasing monomials are linearly independent. -/
theorem linearIndependent_specE : LinearIndependent k (specE C ζ w) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  exact linearIndependent_of_hasLead (dckOrd_injective w) (hasLead_specE hC hw hg hb) fun _ _ h =>
    congrArg (fun p => p.2.2) h

/-- The degree of a decreasing monomial. -/
theorem specE_mem_specPart (n : Fin w.length → ℕ) :
    specE C ζ w n ∈ specPart hg (C.wordWeight w n) := by
  have : SetLike.GradedMonoid (specPart hg) :=
    { one_mem := one_mem_specPart hg, mul_mem := fun _ _ _ _ => mul_mem_specPart hg }
  have h := SetLike.list_prod_map_mem_graded (A := specPart hg) (List.finRange w.length).reverse
    (fun r => C.wordWeight w (Pi.single r (n r)))
    (fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ n r) fun r _ => by
      simpa [specMonomial_single_pos hC hg hw] using
        specMonomial_mem_specPart hC hg hw (0, 0, Pi.single r (n r))
  rw [List.map_reverse, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    List.sum_ofFn, ← map_sum, Finset.univ_sum_single] at h
  exact h

/-- The positive monomials are linearly independent. -/
theorem linearIndependent_specMonomial_pos :
    LinearIndependent k fun n => specMonomial hC hg hw (0, 0, n) :=
  (linearIndependent_specMonomial hC hg hw).comp _ fun _ _ h => congrArg (fun p => p.2.2) h

/-- The Chevalley involution of a positive monomial. -/
theorem chevalleySpec_specMonomial_pos (n : Fin w.length → ℕ) :
    chevalleySpec k C ζ (specMonomial hC hg hw (0, 0, n)) = specMonomial hC hg hw (n, 0, 0) := by
  rw [specMonomial_eq_mul hC hg hw, specMonomial_eq_mul hC hg hw, ← specHom_K hg, K_zero, map_one]
  simp [List.prod_eq_one]

/-- A homogeneous element of the positive part is a combination of the positive monomials of its
degree. -/
theorem mem_span_specMonomial_pos {γ : I →₀ ℤ} {x : deConciniKacSpecialization k C ζ}
    (hx : x ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ)))
    (hx' : x ∈ specPart hg γ) :
    x ∈ Submodule.span k ((fun n => specMonomial hC hg hw (0, 0, n)) ''
      {n | C.wordWeight w n = γ}) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  let e (n : Fin w.length → ℕ) : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) := (0, 0, n)
  have h1 := (adjoin_E_eq_span_specMonomial hC hg hw).le hx
  have h2 := specPart_le_span_specMonomial hC hg hw _ hx'
  rw [← hb] at h1 h2 ⊢
  change x ∈ Submodule.span k (Set.range (b ∘ e)) at h1
  change x ∈ Submodule.span k ((b ∘ e) '' _)
  rw [Set.range_comp] at h1
  rw [Set.image_comp]
  rw [b.mem_span_image] at h1 h2 ⊢
  intro p hp
  obtain ⟨n, rfl⟩ := h1 hp
  exact ⟨n, by simpa [e] using h2 hp, rfl⟩

/-- The positive monomials of a degree span the same as the words in the `E_i`. -/
theorem span_specMonomial_pos (ν : I →₀ ℕ) :
    Submodule.span k ((fun n => specMonomial hC hg hw (0, 0, n)) ''
        {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
      Submodule.span k {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
        (l.map (deConciniKacSpecialization.E k C ζ)).prod = u} := by
  have hle (l : List I) := mem_span_specMonomial_pos hC hw hg (prod_E_mem_adjoin l)
    (prod_E_mem_specPart hg l)
  have hge : Submodule.span k {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
      (l.map (deConciniKacSpecialization.E k C ζ)).prod = u} ≤ Submodule.span k
        ((fun n => specMonomial hC hg hw (0, 0, n)) ''
          {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl, rfl⟩
    exact hle l
  refine le_antisymm (fun x hx => ?_) hge
  -- the words of other degrees are combinations of the monomials of other degrees
  have h1 : x ∈ Submodule.span k {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
      (l.map (deConciniKacSpecialization.E k C ζ)).prod = u} ⊔ Submodule.span k
        ((fun n => specMonomial hC hg hw (0, 0, n)) ''
          {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}ᶜ) := by
    have h2 := Submodule.span_mono (Set.image_subset_range _ _) hx
    rw [← adjoin_E_eq_span_specMonomial hC hg hw, Algebra.adjoin_eq_span] at h2
    refine Submodule.span_le.2 (fun y hy => ?_) h2
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map (deConciniKacSpecialization.E k C ζ)) := by
      rw [Set.range_list_map]
      exact hl
    by_cases h : (l.map fun i => Finsupp.single i 1).sum = ν
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨l, h, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.span_mono ?_ (hle l))
      refine Set.image_mono fun n hn hn' => h ?_
      exact Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective (hn.symm.trans hn')
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h1
  have hd := (linearIndependent_specMonomial_pos hC hw hg).disjoint_span_image
    (s := {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) disjoint_compl_right
  have hz' := Submodule.disjoint_def.1 hd z ((Submodule.add_mem_iff_right _ (hge hy)).1 hx) hz
  rwa [hz', add_zero]

include hg

/-- **The decreasing monomials of a degree** span the same as the words in the `E_i`. -/
theorem span_specE (ν : I →₀ ℕ) :
    Submodule.span k (specE C ζ w '' {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
      Submodule.span k {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
        (l.map (deConciniKacSpecialization.E k C ζ)).prod = u} := by
  have hfin : {n | C.wordWeight w n = ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero}.Finite :=
    hw.1.finite_setOf_sum_smul_wordRoot_eq C _
  have := hfin.to_subtype
  have := Fintype.ofFinite {n | C.wordWeight w n = ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero}
  have := FiniteDimensional.span_of_finite k
    (hfin.image fun n => specMonomial hC hg hw (0, 0, n))
  rw [← span_specMonomial_pos hC hw hg]
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    exact hn ▸ mem_span_specMonomial_pos hC hw hg (specE_mem_adjoin hC hg hw.1 n)
      (specE_mem_specPart hC hw hg n)
  · rw [Set.image_eq_range, Set.image_eq_range, finrank_span_eq_card, finrank_span_eq_card]
    · exact (linearIndependent_specMonomial_pos hC hw hg).comp _ Subtype.val_injective
    · exact (linearIndependent_specE hC hw hg).comp _ Subtype.val_injective

/-- **Their images under the Chevalley involution** span the same as the words in the `F_i`. -/
theorem span_specF (ν : I →₀ ℕ) :
    Submodule.span k (specF C ζ w '' {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
      Submodule.span k {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
        (l.map (deConciniKacSpecialization.F k C ζ)).prod = u} := by
  have h := congrArg (Submodule.map (chevalleySpec k C ζ).toLinearMap) (span_specE hC hw hg ν)
  rw [Submodule.map_span, Submodule.map_span, Set.image_image] at h
  refine h.trans (congrArg _ (Set.ext fun u => ?_))
  have hF (l : List I) : chevalleySpec k C ζ (l.map (deConciniKacSpecialization.E k C ζ)).prod =
      (l.map (deConciniKacSpecialization.F k C ζ)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => chevalleySpec_E i)
  simp [hF]

/-- **The products `F(m) K_x E(n)` of decreasing monomials** are independent, `x` in the lattice of
the datum. -/
theorem linearIndependent_specF_mul_K_mul_specE (R : LatticeDatum C Λ)
    (hR : Function.Injective (rootSum R)) :
    LinearIndependent k fun p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) =>
      latticeSpecialization.ofRootLattice R (specF C ζ w p.1) *
        latticeSpecialization.K k R ζ p.2.1 *
        latticeSpecialization.ofRootLattice R (specE C ζ w p.2.2) := by
  obtain ⟨b, hb⟩ := latticeSpecialization.exists_basis_monomial hC hg hw hR
  have hb := hb ▸ b.linearIndependent
  have hE (n) : specE C ζ w n ∈ Submodule.span k
      (Set.range fun n => specMonomial hC hg hw (0, 0, n)) :=
    (adjoin_E_eq_span_specMonomial hC hg hw).le (specE_mem_adjoin hC hg hw.1 n)
  have hω : LinearMap.ker (chevalleySpec k C ζ).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.2 chevalleySpec_injective
  have hpos := linearIndependent_specMonomial_pos hC hw hg
  have h1 := hpos.of_mem_span (g := fun q : (Fin w.length → ℕ) × Λ =>
    LinearMap.mulLeft k (latticeSpecialization.ofRootLattice R (specMonomial hC hg hw (q.1, 0, 0)) *
      latticeSpecialization.K k R ζ q.2) ∘ₗ (latticeSpecialization.ofRootLattice R).toLinearMap)
    (hb.comp (Equiv.prodAssoc _ _ _) (Equiv.injective _)) (linearIndependent_specE hC hw hg) hE
  have h2 := (hpos.map' (chevalleySpec k C ζ).toLinearMap hω).of_mem_span
    (g := fun q : Λ × (Fin w.length → ℕ) =>
      LinearMap.mulRight k (latticeSpecialization.K k R ζ q.1 *
        latticeSpecialization.ofRootLattice R (specE C ζ w q.2)) ∘ₗ
          (latticeSpecialization.ofRootLattice R).toLinearMap)
    (e' := specF C ζ w)
    ((linearIndependent_equiv' ((Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _)) (funext fun p =>
      by simp [chevalleySpec_specMonomial_pos hC hw hg, mul_assoc])).1 h1)
    ((linearIndependent_specE hC hw hg).map' (chevalleySpec k C ζ).toLinearMap hω) fun n => by
      rw [Set.range_comp, ← Submodule.map_span]
      exact ⟨_, hE n, rfl⟩
  exact (linearIndependent_equiv' (Equiv.prodComm _ _) (funext fun p => by simp [mul_assoc])).1 h2

end Span

section Central

variable {l : ℕ}

omit [DecidableEq I] [Fintype I] hC hw in
/-- A central element whose degree is divisible by `l` is central in the form of a lattice datum. -/
theorem ofRootLattice_mem_center (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ)
    (R : LatticeDatum C Λ) {x : deConciniKacSpecialization k C ζ}
    (hx : x ∈ Subalgebra.center k _) {γ : I →₀ ℤ} (hx' : x ∈ specPart hg (l • γ)) :
    latticeSpecialization.ofRootLattice R x ∈ Subalgebra.center k _ := by
  have h : Subalgebra.centralizer k {latticeSpecialization.ofRootLattice R x} = ⊤ := by
    rw [eq_top_iff, ← latticeSpecialization.adjoin_eq_top, Algebra.adjoin_le_iff]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩) <;>
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · rw [← latticeSpecialization.ofRootLattice_E, ← map_mul, ← map_mul,
        Subalgebra.mem_center_iff.1 hx]
    · rw [← latticeSpecialization.ofRootLattice_F, ← map_mul, ← map_mul,
        Subalgebra.mem_center_iff.1 hx]
    · have h0 : ζ ^ l = 1 := Units.ext (by simpa using hζ.pow_eq_one)
      have h1 : ζ ^ R.rootForm (l • γ) y = 1 := by
        rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, h0, one_zpow]
      rw [latticeSpecialization.K_mul_ofRootLattice hg hx', h1, Units.val_one, one_smul]
  exact Subalgebra.mem_center_iff.2 fun y =>
    ((Subalgebra.mem_centralizer_iff k).1 (h.ge (Algebra.mem_top (x := y))) _ rfl).symm

omit [DecidableEq I] [Fintype I] hC hw in
/-- If elements of degrees divisible by `l` span the central elements of a subalgebra, they span
those of its image in the form of a lattice datum. -/
theorem span_image_ofRootLattice (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ)
    {R : LatticeDatum C Λ} (hR : Function.Injective (rootSum R))
    {A : Subalgebra k (deConciniKacSpecialization k C ζ)}
    {s : Set (deConciniKacSpecialization k C ζ)}
    (hs : Submodule.span k s = Subalgebra.toSubmodule (A ⊓ Subalgebra.center k _))
    (hdeg : ∀ x ∈ s, ∃ γ : I →₀ ℤ, x ∈ specPart hg (l • γ)) :
    Submodule.span k (latticeSpecialization.ofRootLattice R '' s) = Subalgebra.toSubmodule
      (A.map (latticeSpecialization.ofRootLattice R) ⊓ Subalgebra.center k _) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hs.le (Submodule.subset_span hx)
    obtain ⟨γ, hγ⟩ := hdeg x hx
    exact ⟨⟨x, h1, rfl⟩, ofRootLattice_mem_center hζ hg R h2 hγ⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    have h1 : x ∈ Subalgebra.center k _ := Subalgebra.mem_center_iff.2 fun y =>
      latticeSpecialization.map_injective _ _ _ hR (by
        have h2 := Subalgebra.mem_center_iff.1 hx' (latticeSpecialization.ofRootLattice R y)
        exact (map_mul (latticeSpecialization.ofRootLattice R) y x).trans
          (h2.trans (map_mul (latticeSpecialization.ofRootLattice R) x y).symm))
    have h3 := Submodule.mem_map_of_mem
      (f := (latticeSpecialization.ofRootLattice R).toLinearMap) (hs.ge ⟨hx, h1⟩)
    rw [Submodule.map_span] at h3
    exact h3

variable (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l)
include hl hodd hd hζ

/-- The decreasing monomials in the `E_β` with exponents divisible by `l` span the central elements
of the positive part. -/
theorem span_specE_dvd : Submodule.span k (specE C ζ w '' {n | ∀ r, l ∣ n r}) =
    Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ)) ⊓
      Subalgebra.center k _) := by
  let z (r : Fin w.length) : Subalgebra.center k (deConciniKacSpecialization k C ζ) :=
    ⟨_, lCenter_le_center hC hl hodd hd hζ w (rootVector_pow_mem_lCenter_self w r).1⟩
  have hz (m : Fin w.length → ℕ) : ((∏ r, z r ^ m r : Subalgebra.center k _) :
      deConciniKacSpecialization k C ζ) = specE C ζ w (l • m) := by
    rw [← List.prod_ofFn, ← List.prod_reverse, specE]
    refine (map_list_prod (Subalgebra.center k (deConciniKacSpecialization k C ζ)).val _).trans ?_
    rw [List.map_reverse, List.map_ofFn]
    simp [z, Function.comp_def, pow_mul]
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨n, hn, rfl⟩
    choose m hm using hn
    obtain rfl : n = l • m := funext hm
    exact ⟨specE_mem_adjoin hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw.1 _,
      hz m ▸ Subtype.prop _⟩
  · have h1 := mem_adjoin_posRootVector_pow hC hl hodd hd hζ hw hx.2 hx.1
    have h2 : (Set.range fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ l) =
        (Subalgebra.center k (deConciniKacSpecialization k C ζ)).val '' Set.range z := by
      rw [← Set.range_comp]
      rfl
    rw [h2, ← AlgHom.map_adjoin] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    have h3 := Submodule.mem_map_of_mem
      (f := (Subalgebra.center k (deConciniKacSpecialization k C ζ)).val.toLinearMap)
      ((Algebra.adjoin_eq_span k (Set.range z)).le hy)
    rw [Submodule.map_span] at h3
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := Submonoid.exists_of_mem_closure_range z _ hy
    exact ⟨l • m, fun r => ⟨m r, rfl⟩, (hz m).symm⟩

/-- The decreasing monomials in the `F_β` with exponents divisible by `l` span the central elements
of the negative part. -/
theorem span_specF_dvd : Submodule.span k (specF C ζ w '' {n | ∀ r, l ∣ n r}) =
    Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (deConciniKacSpecialization.F k C ζ)) ⊓
      Subalgebra.center k _) := by
  have h := congrArg (Submodule.map (chevalleySpec k C ζ).toLinearMap)
    (span_specE_dvd hC hw hl hodd hd hζ)
  rw [Submodule.map_span, Set.image_image] at h
  refine h.trans (Submodule.ext fun x => ?_)
  have hF : (Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ))).map
      (chevalleySpec k C ζ) =
        Algebra.adjoin k (Set.range (deConciniKacSpecialization.F k C ζ)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext fun i => chevalleySpec_E i))
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨hF.le ⟨x, h1, rfl⟩, chevalleySpec_mem_center h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, h3, rfl⟩ := hF.ge h1
    have hω : chevalleySpec k C ζ (chevalleySpec k C ζ y) = y :=
      DFunLike.congr_fun chevalleySpec_comp_self y
    exact ⟨y, ⟨h3, hω ▸ chevalleySpec_mem_center h2⟩, rfl⟩

variable (R : LatticeDatum C Λ) (hR : Function.Injective (rootSum R))
include hR

/-- **The decreasing monomials in the `E_β ^ l`** span the central elements in the subalgebra of the
`E_i`. -/
theorem span_specE_powers :
    Submodule.span k ((fun n => latticeSpecialization.ofRootLattice R (specE C ζ w n)) ''
        {n | ∀ r, l ∣ n r}) =
      Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (latticeSpecialization.E k R ζ)) ⊓
        Subalgebra.center k _) := by
  have hg := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have h := span_image_ofRootLattice hζ hg hR (span_specE_dvd hC hw hl hodd hd hζ) (by
    rintro _ ⟨n, hn, rfl⟩
    choose m hm using hn
    obtain rfl : n = l • m := funext hm
    exact ⟨C.wordWeight w m, map_nsmul (C.wordWeight w) l m ▸ specE_mem_specPart hC hw hg (l • m)⟩)
  rw [Set.image_image, AlgHom.map_adjoin, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

/-- **The decreasing monomials in the `F_β ^ l`** span the central elements in the subalgebra of the
`F_i`. -/
theorem span_specF_powers :
    Submodule.span k ((fun n => latticeSpecialization.ofRootLattice R (specF C ζ w n)) ''
        {n | ∀ r, l ∣ n r}) =
      Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (latticeSpecialization.F k R ζ)) ⊓
        Subalgebra.center k _) := by
  have hg := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have h := span_image_ofRootLattice hζ hg hR (span_specF_dvd hC hw hl hodd hd hζ) (by
    rintro _ ⟨n, hn, rfl⟩
    choose m hm using hn
    obtain rfl : n = l • m := funext hm
    have h1 := chevalleySpec_mem_specPart hg (specE_mem_specPart hC hw hg (l • m))
    exact ⟨-C.wordWeight w m, by rwa [map_nsmul, ← smul_neg] at h1⟩)
  rw [Set.image_image, AlgHom.map_adjoin, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

end Central

end Uq

end QuantumGroup

end
