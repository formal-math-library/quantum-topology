/-
Elements of the generic quantum group over `ℚ(v)` and their specialisations.
-/
import Canon.Lemmas.QuantumGroup.DCK.RootMonomials
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Hexagon
import Canon.Lemmas.QuantumGroup.SpecialisationToRestricted
import Canon.Lemmas.RingTheory.TensorRelation

/-!
# Elements of the generic quantum group and their specialisations

Let `ζ` be a unit of a field `k` of characteristic zero.  The rational functions over `ℚ` that are
regular at `ζ` and their values form a relation between `ℚ(v)` and `k`, and the elements of the
De Concini–Kac form and their classes form one between the generic quantum group and `U_ζ`.

* `scalarRel`: the relation of the scalars.
* `Uq.formRel`: the relation of the elements of the form, which has a basis
  (`Uq.isLattice_formRel`).
* `Uq.genericE`: the decreasing monomials in the root vectors, which specialise to `Uq.specE`.
-/

noncomputable section

namespace QuantumGroup

open Subring

section Scalars

variable (k : Type*) [Field k] [CharZero k] (ζ : kˣ)

/-- The inclusion `ℚ(v) → k(v)`. -/
def ratFuncHom : RatFunc ℚ →+* RatFunc k :=
  (Uq.exists_ratFuncHom k).choose

/-- The inclusion sends `v` to `v`. -/
theorem map_ratFuncHom_genericParameter :
    Units.map (ratFuncHom k : RatFunc ℚ →* RatFunc k) (genericParameter ℚ) = genericParameter k :=
  Units.ext (Uq.exists_ratFuncHom k).choose_spec.1

/-- The pairs of a rational function over `ℚ` regular at `ζ` and its value. -/
def scalarRel : Subring (RatFunc ℚ × k) :=
  ((algebraMap (regularAt k (ζ : k)) (RatFunc k)).prod
    (evalAt k (ζ : k) : regularAt k (ζ : k) →+* k)).range.comap
      ((ratFuncHom k).prodMap (RingHom.id k))

variable {k ζ}

/-- Membership in the relation of the scalars. -/
theorem mem_scalarRel {c : RatFunc ℚ × k} : c ∈ scalarRel k ζ ↔
    ∃ s : regularAt k (ζ : k), (s : RatFunc k) = ratFuncHom k c.1 ∧ evalAt k (ζ : k) s = c.2 :=
  exists_congr fun _ => Prod.ext_iff

/-- The value of a rational function is determined. -/
theorem isSingleValued_scalarRel : (scalarRel k ζ).IsSingleValued := by
  intro c hc h
  obtain ⟨s, hs, h'⟩ := mem_scalarRel.1 hc
  rw [h, map_zero] at hs
  rw [← h', show s = 0 from Subtype.ext hs, map_zero]

/-- The inverse of a function that does not vanish at `ζ`. -/
theorem inv_mem_scalarRel {c : RatFunc ℚ × k} (hc : c ∈ scalarRel k ζ) (h : c.2 ≠ 0) :
    (c.1⁻¹, c.2⁻¹) ∈ scalarRel k ζ := by
  obtain ⟨s, hs, h'⟩ := mem_scalarRel.1 hc
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_inv s (h'.symm ▸ h)
  exact mem_scalarRel.2 ⟨t, by rw [ht, hs, map_inv₀], by rw [ht', h']⟩

/-- The powers of the parameter. -/
theorem zpow_mem_scalarRel (n : ℤ) :
    (((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ), ((ζ ^ n : kˣ) : k)) ∈
      scalarRel k ζ := by
  obtain ⟨t, ht, ht'⟩ := Uq.exists_regularAt_zpow ζ n
  refine mem_scalarRel.2 ⟨t, ?_, ht'⟩
  rw [ht, ← map_ratFuncHom_genericParameter, ← map_zpow]
  rfl

/-- The Laurent polynomials with integral coefficients. -/
theorem specializationHom_mem_scalarRel (a : laurentSubalgebra ℤ ℚ) :
    ((a : RatFunc ℚ), RestrictedUq.specializationHom k ζ a) ∈ scalarRel k ζ := by
  let g : laurentSubalgebra ℤ ℚ →+* RatFunc ℚ × k :=
    (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).prod (RestrictedUq.specializationHom k ζ)
  let T : Subalgebra ℤ (laurentSubalgebra ℤ ℚ) :=
    { ((scalarRel k ζ).comap g).toSubsemiring with
      algebraMap_mem' := fun r => by
        rw [eq_intCast]
        exact intCast_mem ((scalarRel k ζ).comap g) r }
  suffices h : ⊤ ≤ T from h (Algebra.mem_top (x := a))
  refine (Algebra.adjoin_adjoin_coe_preimage (R := ℤ) (s := {(genericParameter ℚ : RatFunc ℚ),
    (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)})).symm.le.trans (Algebra.adjoin_le ?_)
  rintro ⟨x, hx⟩ (rfl | rfl)
  · have h := zpow_mem_scalarRel (ζ := ζ) 1
    rw [zpow_one, zpow_one,
      ← adjoinUnitEval_unit (genericParameter ℚ) transcendental_int_ratFunc_X ζ] at h
    exact h
  · have h := zpow_mem_scalarRel (ζ := ζ) (-1)
    rw [zpow_neg_one, zpow_neg_one,
      ← adjoinUnitEval_unit_inv (genericParameter ℚ) transcendental_int_ratFunc_X ζ] at h
    exact h

/-- The quantum factorials. -/
theorem qFactorial_mem_scalarRel (d n : ℕ) :
    (qFactorial (genericParameter ℚ ^ d) n, qFactorial (ζ ^ d) n) ∈ scalarRel k ζ := by
  have h := specializationHom_mem_scalarRel (ζ := ζ) (qFactorial (laurentUnit ℤ ℚ ^ d) n)
  have hu : Units.map (RestrictedUq.specializationHom k ζ : laurentSubalgebra ℤ ℚ →* k)
      (laurentUnit ℤ ℚ) = ζ :=
    Units.ext (adjoinUnitEval_unit (genericParameter ℚ) transcendental_int_ratFunc_X ζ)
  rw [map_qFactorial, map_pow, hu] at h
  have hc : (qFactorial (laurentUnit ℤ ℚ ^ d) n : laurentSubalgebra ℤ ℚ) =
      qFactorial (genericParameter ℚ ^ d) n := by
    change algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) _ = _
    rw [map_qFactorial, map_pow, map_laurentUnit]
  rwa [hc] at h

variable (k ζ) in
/-- The rational functions over `ℚ` that are regular at `ζ`. -/
abbrev scalarRange : Subring (RatFunc ℚ) :=
  (scalarRel k ζ).map (RingHom.fst _ _)

/-- **The functions over `ℚ` that are regular at a good value are a coefficient ring for the
De Concini–Kac form.** -/
theorem isFormRing_scalarRange {I : Type*} {C : CartanDatum I} (hζ : Uq.IsGoodValue C ζ) :
    Uq.IsFormRing (scalarRange k ζ) (genericParameter ℚ) C := by
  have key {c : RatFunc ℚ × k} (hc : c ∈ scalarRel k ζ) :
      c.1 ∈ (algebraMap (scalarRange k ζ) (RatFunc ℚ)).range := ⟨⟨c.1, c, hc, rfl⟩, rfl⟩
  have hp (d : ℕ) (n : ℤ) := zpow_mem_scalarRel (ζ := ζ) (d * n)
  simp only [zpow_mul, zpow_natCast] at hp
  refine ⟨?_, ?_, fun i => ?_, fun i j hij m hm => ?_⟩
  · simpa using key (zpow_mem_scalarRel (ζ := ζ) 1)
  · simpa using key (zpow_mem_scalarRel (ζ := ζ) (-1))
  · have h := sub_mem (hp (C.d i) 1) (hp (C.d i) (-1))
    simp only [zpow_one, zpow_neg_one] at h
    exact key (inv_mem_scalarRel h (hζ.sub_inv_ne_zero i))
  · exact key (inv_mem_scalarRel (qFactorial_mem_scalarRel (C.d i) m)
      (hζ.qFactorial_ne_zero i j hij m hm))

end Scalars

namespace Uq

variable {I : Type*} {k : Type*} [Field k] [CharZero k] (C : CartanDatum I) (ζ : kˣ)

/-- The pairs of an element of the generic quantum group over `ℚ(v)` that lies in the form over the
functions regular at `ζ` and of its class in `U_ζ`. -/
def specRel : Subring (RootLatticeUq C × deConciniKacSpecialization k C ζ) :=
  ((dckLocalForm k C ζ).val.toRingHom.prod
    (dckLocalMk k C ζ : dckLocalForm k C ζ →+* deConciniKacSpecialization k C ζ)).range.comap
      ((fieldChange (ratFuncHom k) (genericParameter ℚ) (genericParameter k)
        (RootDatum.rootLattice C) (map_ratFuncHom_genericParameter k)).prodMap (RingHom.id _))

/-- The subring of `specRel` that the generators and the scalars generate. -/
def formRel : Subring (RootLatticeUq C × deConciniKacSpecialization k C ζ) :=
  closure (Set.range (fun i => (E _ _ _ i, deConciniKacSpecialization.E k C ζ i)) ∪
    Set.range (fun i => (F _ _ _ i, deConciniKacSpecialization.F k C ζ i)) ∪
    Set.range (fun μ => (K _ _ _ μ, deConciniKacSpecialization.K k C ζ μ)) ∪
    (fun c : RatFunc ℚ × k => (algebraMap _ _ c.1, algebraMap _ _ c.2)) '' scalarRel k ζ)

variable {C ζ}

/-- Membership in `specRel`. -/
theorem mem_specRel {x : RootLatticeUq C} {u : deConciniKacSpecialization k C ζ} :
    (x, u) ∈ specRel C ζ ↔ ∃ y : dckLocalForm k C ζ,
      (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        fieldChange (ratFuncHom k) (genericParameter ℚ) (genericParameter k)
          (RootDatum.rootLattice C) (map_ratFuncHom_genericParameter k) x ∧
      dckLocalMk k C ζ y = u :=
  exists_congr fun _ => Prod.ext_iff

/-- The class of a member of the form is determined. -/
theorem isSingleValued_specRel : (specRel C ζ).IsSingleValued := by
  rintro ⟨x, u⟩ hx (rfl : x = 0)
  obtain ⟨y, hy, rfl⟩ := mem_specRel.1 hx
  rw [map_zero] at hy
  exact (congrArg _ (Subtype.ext hy)).trans (map_zero (dckLocalMk k C ζ))

/-- The `E_i`. -/
theorem E_mem_formRel (i : I) : (E _ _ _ i, deConciniKacSpecialization.E k C ζ i) ∈ formRel C ζ :=
  subset_closure (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))

/-- The `F_i`. -/
theorem F_mem_formRel (i : I) : (F _ _ _ i, deConciniKacSpecialization.F k C ζ i) ∈ formRel C ζ :=
  subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

/-- The `K_μ`. -/
theorem K_mem_formRel (μ : I →₀ ℤ) :
    (K _ _ _ μ, deConciniKacSpecialization.K k C ζ μ) ∈ formRel C ζ :=
  subset_closure (Or.inl (Or.inr ⟨μ, rfl⟩))

/-- The pairs in `formRel` are members of the form and their classes. -/
theorem formRel_le_specRel : formRel C ζ ≤ specRel C ζ := by
  refine closure_le.2 ?_
  rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) | ⟨c, hc, rfl⟩)
  · exact mem_specRel.2 ⟨localE C ζ i, by rw [fieldChange_E, coe_localE], dckLocalMk_localE i⟩
  · exact mem_specRel.2 ⟨localF C ζ i, by rw [fieldChange_F, coe_localF], dckLocalMk_localF i⟩
  · exact mem_specRel.2 ⟨localK C ζ μ, by rw [fieldChange_K, coe_localK], dckLocalMk_localK μ⟩
  · obtain ⟨s, hs, hc'⟩ := mem_scalarRel.1 hc
    refine mem_specRel.2 ⟨localSMul s 1, ?_, ?_⟩
    · rw [coe_localSMul, hs, OneMemClass.coe_one, Algebra.algebraMap_eq_smul_one, fieldChange_smul,
        map_one]
    · rw [dckLocalMk_localSMul, hc', map_one, Algebra.algebraMap_eq_smul_one]

/-- The pairs in `formRel` have multiples by regular functions and their values. -/
theorem isStable_formRel : IsStable (scalarRel k ζ) (formRel C ζ) := fun c hc p hp => by
  have h := mul_mem (subset_closure (Or.inr ⟨c, hc, rfl⟩) :
    ((algebraMap _ _ c.1, algebraMap _ _ c.2) : _ × _) ∈ formRel C ζ) hp
  rwa [Prod.mk_mul_mk, ← Algebra.smul_def, ← Algebra.smul_def] at h

/-- Every element of the form over the regular functions has a class. -/
theorem exists_mem_formRel {x : RootLatticeUq C}
    (hx : x ∈ dckForm (scalarRange k ζ) (genericParameter ℚ) C) :
    ∃ u : deConciniKacSpecialization k C ζ, (x, u) ∈ formRel C ζ := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, F_mem_formRel i⟩
    · exact ⟨_, K_mem_formRel μ⟩
    · exact ⟨_, E_mem_formRel i⟩
  | algebraMap r =>
    obtain ⟨_, c, hc, rfl⟩ := r
    exact ⟨_, subset_closure (Or.inr ⟨c, hc, rfl⟩)⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hz
    exact ⟨u + v, add_mem hu hv⟩
  | mul y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hz
    exact ⟨u * v, mul_mem hu hv⟩

/-- A member of the form with its class is in `formRel`. -/
theorem mem_formRel {x : RootLatticeUq C} {u : deConciniKacSpecialization k C ζ}
    (hx : x ∈ dckForm (scalarRange k ζ) (genericParameter ℚ) C) (h : (x, u) ∈ specRel C ζ) :
    (x, u) ∈ formRel C ζ := by
  obtain ⟨v, hv⟩ := exists_mem_formRel hx
  rwa [isSingleValued_specRel.eq h (formRel_le_specRel hv)]

/-- The first members of the pairs in `formRel` lie in the form. -/
theorem fst_mem_dckForm {p} (hp : p ∈ formRel C ζ) :
    p.1 ∈ dckForm (scalarRange k ζ) (genericParameter ℚ) C := by
  suffices h : formRel C ζ ≤ (dckForm (scalarRange k ζ) (genericParameter ℚ) C).toSubring.comap
      (RingHom.fst _ _) from h hp
  refine closure_le.2 ?_
  rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) | ⟨c, hc, rfl⟩)
  · exact E_mem_dckForm i
  · exact F_mem_dckForm i
  · exact K_mem_dckForm μ
  · exact (dckForm (scalarRange k ζ) (genericParameter ℚ) C).algebraMap_mem ⟨c.1, c, hc, rfl⟩

/-- **The form has a basis**: its members are combinations of the monomials in the root vectors with
regular coefficients. -/
theorem isLattice_formRel {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ) : IsLattice (scalarRel k ζ) (formRel C ζ) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hS := isFormRing_scalarRange hζ
  obtain ⟨b, hb⟩ := exists_basis_dckMonomial hC genericParameter_pow_ne_one hw
  have hmem (g) : b g ∈ dckForm (scalarRange k ζ) (genericParameter ℚ) C := by
    rw [← Subalgebra.mem_toSubmodule,
      ← span_dckMonomial_eq_dckForm hC genericParameter_pow_ne_one hS hw, hb]
    exact Submodule.subset_span ⟨g, rfl⟩
  choose b' hb' using fun g => exists_mem_formRel (hmem g)
  refine ⟨_, b, b', b.linearIndependent, fun p hp => ?_⟩
  have hc (g) : ∃ c ∈ scalarRel k ζ, c.1 = b.repr p.1 g := by
    obtain ⟨⟨_, c, hc, rfl⟩, h⟩ := dckMonomial_repr_mem_range hC genericParameter_pow_ne_one hS hw b
      hb (fst_mem_dckForm hp) g
    exact ⟨c, hc, h⟩
  choose c hc hc' using hc
  let c₀ := Finsupp.onFinset (b.repr p.1).support c fun g hg => Finsupp.mem_support_iff.2 fun h =>
    hg (Prod.ext ((hc' g).trans h) (isSingleValued_scalarRel _ (hc g) ((hc' g).trans h)))
  have h1 : p.1 = c₀.sum fun g x => x.1 • b g := by
    refine Eq.trans ?_ (Finsupp.onFinset_sum _ fun g => zero_smul _ (b g)).symm
    conv_lhs => rw [← b.linearCombination_repr p.1]
    exact Finset.sum_congr rfl fun g _ => by rw [hc']; rfl
  refine ⟨c₀, hc, Prod.ext h1 (isSingleValued_specRel.eq (x := p.1) (formRel_le_specRel hp) ?_)⟩
  rw [h1]
  exact formRel_le_specRel (sum_mk_mem fun g _ => isStable_formRel _ (hc g) _ (hb' g))

section RootVectors

variable [Fintype I] [DecidableEq I]

variable (C) in
/-- The product of the powers of the root vectors `E_β` of a word, in decreasing order, in the
generic quantum group. -/
def genericE (w : List I) (n : Fin w.length → ℕ) : RootLatticeUq C :=
  (List.ofFn fun r => posRootVector (RatFunc ℚ) (genericParameter ℚ) C w r ^ n r).reverse.prod

variable (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hC hζ

/-- The root vectors specialise to the root vectors. -/
theorem posRootVector_mem_formRel (w : List I) (r : Fin w.length) :
    (posRootVector (RatFunc ℚ) (genericParameter ℚ) C w r,
      deConciniKacSpecialization.posRootVector k C ζ w r) ∈ formRel C ζ := by
  refine mem_formRel ?_ (mem_specRel.2 ?_)
  · rw [(rootVector_eq_foldr_braid hC genericParameter_pow_ne_one w r).1]
    induction w.take r with
    | nil => exact E_mem_dckForm _
    | cons i l ih => exact braid_mem_dckForm (isFormRing_scalarRange hζ) hC _ i ih
  · obtain ⟨⟨y, hy, h⟩, -⟩ := specRootVector_eq hζ hC w r
    refine ⟨y, hy.trans ?_, h⟩
    have hf (i : I) (n : ℕ) : IsUnit (qFactorial (genericParameter ℚ ^ C.d i) n) :=
      (KBinomial.qFactorial_ne_zero (fun m hm => by
        rw [← pow_mul]
        exact genericParameter_pow_ne_one _ (mul_ne_zero (C.d_pos i).ne' hm)) n).isUnit
    have h := map_rootVectorE_of_semilinear (ratFuncHom k)
      (fieldChange (ratFuncHom k) (genericParameter ℚ) (genericParameter k)
        (RootDatum.rootLattice C) (map_ratFuncHom_genericParameter k))
      (fieldChange_smul _) (genericParameter ℚ) C hf
      (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (fun i => K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single i (-1))) w r
    simp only [fieldChange_E, fieldChange_F, fieldChange_K, map_ratFuncHom_genericParameter] at h
    exact h.symm

/-- The monomials in the root vectors `E_β` and their specialisations. -/
theorem genericE_mem_formRel (w : List I) (n : Fin w.length → ℕ) :
    (genericE C w n, specE C ζ w n) ∈ formRel C ζ := by
  have h := list_prod_mem (S := formRel C ζ) (l := (List.ofFn fun r =>
    (posRootVector (RatFunc ℚ) (genericParameter ℚ) C w r,
      deConciniKacSpecialization.posRootVector k C ζ w r) ^ n r).reverse) fun p hp => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hp)
    exact pow_mem (posRootVector_mem_formRel hC hζ w r) _
  convert h
  · refine Eq.trans ?_ (map_list_prod (RingHom.fst _ _) _).symm
    rw [List.map_reverse, List.map_ofFn]
    rfl
  · refine Eq.trans ?_ (map_list_prod (RingHom.snd _ _) _).symm
    rw [List.map_reverse, List.map_ofFn]
    rfl

end RootVectors

end Uq

end QuantumGroup
