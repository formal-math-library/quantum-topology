/-
A graded module over the quantum group of `SL₂` that is not locally finite: the germs at
infinity of the sequences of vectors of its Weyl modules.
-/
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# Germs of sequences in the Weyl modules of `SL₂`

Let `U` be the restricted quantum group of `SL₂` over `ℚ` at `q = 2` and `V(2 m)` its Weyl
module of highest weight `2 m`, for `m = 0, 1, 2, …`.  The product of the `V(2 m)` is a module
over `U`.  A sequence `(v_m)` has the degree `x` when every `v_m` has the degree `x`; the finite
sums of sequences with a degree form a submodule, and so do the sequences with finitely many
nonzero terms.  The quotient, the module of germs at infinity, is graded by the degrees, with
`K_μ` and the binomial elements acting on the degree `x` through `x` and the divided powers
shifting the degrees; but it is not locally finite: `E` is injective on the germs of each
degree, although the module is not zero.

* `QuantumGroup.WeylGerms.Carrier`: the module of germs, and `QuantumGroup.WeylGerms.germRep`:
  the action of `U` on it.
* `QuantumGroup.WeylGerms.degree x`: the germs of degree `x`; `iSupIndep_degree`,
  `iSup_degree`: the module is their direct sum.
* `germRep_K_apply`, `germRep_kBinomial_apply`, `germRep_E_mem`, `germRep_F_mem`: the action is
  compatible with the grading.
* `eq_zero_of_germRep_E_apply_eq_zero`: `E` kills no nonzero germ with a degree;
  `germ_middle_ne_zero`: the module is not zero.
-/

namespace QuantumGroup

namespace WeylGerms

open RestrictedUq ReductiveDatum

noncomputable section

/-- The unit `2` of `ℚ`. -/
abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The underlying space of the Weyl module of highest weight `2 m` of `SL₂`, with basis
`e_0, …, e_(2 m)`. -/
def Entry (m : ℕ) : Type :=
  Fin (2 * m + 1) → ℚ

instance (m : ℕ) : AddCommGroup (Entry m) :=
  inferInstanceAs (AddCommGroup (Fin (2 * m + 1) → ℚ))

instance (m : ℕ) : Module ℚ (Entry m) :=
  inferInstanceAs (Module ℚ (Fin (2 * m + 1) → ℚ))

/-- The weight `2 m` of `SL₂` pairs to `2 m` with the coroot. -/
theorem coroot_two_mul (m : ℕ) : sl2.coroot default ((2 * m : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) :=
  rfl

/-- The action of the quantum group of `SL₂` at `q = 2` on the Weyl module of highest weight
`2 m`. -/
def entryRep (m : ℕ) :
    RestrictedUq sl2.latticeDatum ℚ two →ₐ[ℚ] Module.End ℚ (Entry m) :=
  sl2.weylRep ℚ two ((2 * m : ℕ) : ℤ) (2 * m) (coroot_two_mul m)

instance (m : ℕ) : Module (RestrictedUq sl2.latticeDatum ℚ two) (Entry m) :=
  Module.compHom (Entry m) (entryRep m).toRingHom

/-- The quantum group acts on the Weyl module through `entryRep`. -/
theorem smul_entry (m : ℕ) (a : RestrictedUq sl2.latticeDatum ℚ two) (v : Entry m) :
    a • v = entryRep m a v :=
  rfl

instance (m : ℕ) : IsScalarTower ℚ (RestrictedUq sl2.latticeDatum ℚ two) (Entry m) :=
  ⟨fun c a v => by rw [smul_entry, smul_entry, map_smul, LinearMap.smul_apply]⟩

/-- The sequences `(v_m)` of vectors `v_m` of the Weyl modules of highest weights `2 m`: the
product of these modules. -/
abbrev Seq : Type :=
  ∀ m : ℕ, Entry m

/-- The sequences of degree `x`: those all of whose terms have the degree `x`. -/
def seqDegree (x : ℤ) : Submodule ℚ Seq where
  carrier := {v | ∀ m, v m ∈ sl2.weylDegree ℚ ((2 * m : ℕ) : ℤ) (2 * m) x}
  add_mem' ha hb m := Submodule.add_mem _ (ha m) (hb m)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hv m := Submodule.smul_mem _ c (hv m)

/-- The finite sums of sequences with a degree. -/
def finiteDegree : Submodule ℚ Seq :=
  ⨆ x, seqDegree x

/-- The sequences of a degree are finite sums of sequences with a degree. -/
theorem seqDegree_le (x : ℤ) : seqDegree x ≤ finiteDegree :=
  le_iSup seqDegree x

/-- `E^(r)` sends the sequences of degree `x` to sequences of degree `x + r α`. -/
theorem E_smul_mem (r : ℕ) {x : ℤ} {v : Seq} (hv : v ∈ seqDegree x) :
    E sl2.latticeDatum ℚ two 0 r • v ∈ seqDegree (x + r • sl2.root 0) :=
  fun m => sl2.weylRep_E_mem ℚ two _ _ (coroot_two_mul m) 0 r x (v m) (hv m)

/-- `F^(r)` sends the sequences of degree `x` to sequences of degree `x - r α`. -/
theorem F_smul_mem (r : ℕ) {x : ℤ} {v : Seq} (hv : v ∈ seqDegree x) :
    F sl2.latticeDatum ℚ two 0 r • v ∈ seqDegree (x - r • sl2.root 0) :=
  fun m => sl2.weylRep_F_mem ℚ two _ _ (coroot_two_mul m) 0 r x (v m) (hv m)

/-- `K_μ` multiplies the sequences of degree `x` by `2 ^ ⟨x, μ⟩`. -/
theorem K_smul (μ : ℤ →+ ℤ) {x : ℤ} {v : Seq} (hv : v ∈ seqDegree x) :
    K sl2.latticeDatum ℚ two μ • v = ((two ^ μ x : ℚˣ) : ℚ) • v :=
  funext fun m => sl2.weylRep_K_apply ℚ two _ _ (coroot_two_mul m) μ x (v m) (hv m)

/-- `[K; c choose t]` multiplies the sequences of degree `x` by the Gaussian binomial
coefficient `[x + c choose t]`. -/
theorem kBinomial_smul (c : ℤ) (t : ℕ) {x : ℤ} {v : Seq} (hv : v ∈ seqDegree x) :
    kBinomial sl2.latticeDatum ℚ two 0 c t • v =
      qBinomialInt (two ^ sl2.cartan.d 0) (sl2.coroot 0 x + c) t • v :=
  funext fun m =>
    sl2.weylRep_kBinomial_apply ℚ two _ _ (coroot_two_mul m) 0 c t x (v m) (hv m)

/-- The quantum group preserves the finite sums of sequences with a degree. -/
theorem smul_mem_finiteDegree (a : RestrictedUq sl2.latticeDatum ℚ two) {v : Seq}
    (hv : v ∈ finiteDegree) : a • v ∈ finiteDegree := by
  have key : ∀ a : RestrictedUq sl2.latticeDatum ℚ two, a ∈ Algebra.adjoin ℚ
      (Set.range (fun p : Fin 1 × ℕ => E sl2.latticeDatum ℚ two p.1 p.2) ∪
        Set.range (fun p : Fin 1 × ℕ => F sl2.latticeDatum ℚ two p.1 p.2) ∪
        Set.range (K sl2.latticeDatum ℚ two)) → ∀ v ∈ finiteDegree, a • v ∈ finiteDegree := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      intro v hv
      refine Submodule.iSup_induction (motive := fun v => a • v ∈ finiteDegree) seqDegree hv
        (fun x w hw => ?_) (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun w w' hw hw' => by rw [smul_add]; exact Submodule.add_mem _ hw hw')
      rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨μ, rfl⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Submodule.mem_iSup_of_mem _ (E_smul_mem r hw)
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Submodule.mem_iSup_of_mem _ (F_smul_mem r hw)
      · rw [K_smul μ hw]
        exact Submodule.mem_iSup_of_mem x (Submodule.smul_mem _ _ hw)
    | algebraMap c =>
      intro v hv
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ c hv
    | add a b _ _ ha hb =>
      intro v hv
      rw [add_smul]
      exact Submodule.add_mem _ (ha v hv) (hb v hv)
    | mul a b _ _ ha hb =>
      intro v hv
      rw [show (a * b) • v = a • b • v from funext fun m => by
        rw [Pi.smul_apply, smul_entry, map_mul, Module.End.mul_apply]
        rfl]
      exact ha _ (hb v hv)
  exact key a (by rw [adjoin_generators]; exact Algebra.mem_top) v hv

/-- The finite sums of sequences with a degree, as a submodule for the action of the quantum
group. -/
def weightPart : Submodule (RestrictedUq sl2.latticeDatum ℚ two) Seq where
  carrier := finiteDegree
  add_mem' := finiteDegree.add_mem
  zero_mem' := finiteDegree.zero_mem
  smul_mem' a _ hv := smul_mem_finiteDegree a hv

/-- The sequences with finitely many nonzero terms, a submodule for the action of the quantum
group. -/
def finiteSupport : Submodule (RestrictedUq sl2.latticeDatum ℚ two) Seq where
  carrier := {v | {m | v m ≠ 0}.Finite}
  add_mem' {v w} hv hw := (hv.union hw).subset fun m hm => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    have h1 : v m = 0 := not_not.mp h.1
    have h2 : w m = 0 := not_not.mp h.2
    exact hm (by rw [Pi.add_apply, h1, h2, add_zero])
  zero_mem' := Set.finite_empty.subset fun m hm => hm rfl
  smul_mem' a v hv := hv.subset fun m hm h => hm (by rw [Pi.smul_apply, h, smul_zero])

/-- The module of the germs at infinity of the sequences of vectors of the Weyl modules of
highest weights `0, 2, 4, …` of `SL₂`: the finite sums of sequences with a degree, up to the
sequences with finitely many nonzero terms. -/
abbrev Carrier : Type :=
  ↥weightPart ⧸ finiteSupport.comap weightPart.subtype

/-- The action of the quantum group of `SL₂` at `q = 2` on the germs. -/
def germRep : RestrictedUq sl2.latticeDatum ℚ two →ₐ[ℚ] Module.End ℚ Carrier :=
  Algebra.lsmul ℚ ℚ Carrier

/-- The germ of a finite sum of sequences with a degree. -/
def germ (w : Seq) (hw : w ∈ finiteDegree) : Carrier :=
  Submodule.Quotient.mk ⟨w, hw⟩

/-- The quantum group acts on a germ through its action on the sequence. -/
theorem germRep_germ (a : RestrictedUq sl2.latticeDatum ℚ two) (w : Seq)
    (hw : w ∈ finiteDegree) :
    germRep a (germ w hw) = germ (a • w) (smul_mem_finiteDegree a hw) :=
  rfl

/-- The germ of a multiple of a sequence. -/
theorem germ_smul (c : ℚ) (w : Seq) (hw : w ∈ finiteDegree) :
    germ (c • w) (finiteDegree.smul_mem c hw) = c • germ w hw :=
  rfl

/-- A germ is zero when the sequence has finitely many nonzero terms. -/
theorem germ_eq_zero_iff (w : Seq) (hw : w ∈ finiteDegree) :
    germ w hw = 0 ↔ {m | w m ≠ 0}.Finite :=
  Submodule.Quotient.mk_eq_zero _

/-- Every element of the module is the germ of a sequence. -/
theorem exists_germ_eq (v : Carrier) : ∃ (w : Seq) (hw : w ∈ finiteDegree), germ w hw = v := by
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨w, hw, rfl⟩

/-- The germs of degree `x`: the germs of the sequences of degree `x`. -/
def degree (x : ℤ) : Submodule ℚ Carrier where
  carrier := {v | ∃ (w : Seq) (hw : w ∈ seqDegree x), germ w (seqDegree_le x hw) = v}
  add_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', Submodule.add_mem _ hw hw', rfl⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, rfl⟩
  smul_mem' := by
    rintro c _ ⟨w, hw, rfl⟩
    exact ⟨c • w, Submodule.smul_mem _ c hw, rfl⟩

/-- The germs with a degree span the module of germs. -/
theorem iSup_degree : ⨆ x, degree x = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨w, hw, rfl⟩ := exists_germ_eq v
  refine Submodule.iSup_induction' (motive := fun w hw => germ w hw ∈ ⨆ x, degree x) seqDegree
    (fun x w hw => Submodule.mem_iSup_of_mem x ⟨w, hw, rfl⟩) (Submodule.zero_mem _)
    (fun w w' hw hw' h h' => ?_) hw
  exact Submodule.add_mem _ h h'

/-- The `m`-th term of a sequence, as a linear map. -/
def entry (m : ℕ) : Seq →ₗ[ℚ] (Fin (2 * m + 1) → ℚ) where
  toFun v := v m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The germs of the different degrees are independent. -/
theorem iSupIndep_degree : iSupIndep degree := by
  intro x
  rw [Submodule.disjoint_def]
  rintro _ ⟨w, hw, rfl⟩ h2
  have h3 : (⨆ y, ⨆ (_ : y ≠ x), degree y) ≤
      Submodule.map ((finiteSupport.comap weightPart.subtype).mkQ.restrictScalars ℚ)
        (Submodule.comap (weightPart.subtype.restrictScalars ℚ)
          (⨆ y, ⨆ (_ : y ≠ x), seqDegree y)) := by
    refine iSup₂_le fun y hy => ?_
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨⟨w', seqDegree_le y hw'⟩,
      Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy hw'), rfl⟩
  obtain ⟨⟨w', hw'⟩, h4, h5⟩ := h3 h2
  have h4' : w' ∈ ⨆ y, ⨆ (_ : y ≠ x), seqDegree y := h4
  have h6 : {m | (w' - w) m ≠ 0}.Finite :=
    (Submodule.Quotient.eq (finiteSupport.comap weightPart.subtype)).mp h5
  rw [germ_eq_zero_iff]
  refine h6.subset fun m hm h7 => hm ?_
  have h8 : w' m = w m := sub_eq_zero.mp h7
  have h9 : (⨆ y, ⨆ (_ : y ≠ x), seqDegree y) ≤
      Submodule.comap (entry m)
        (⨆ y, ⨆ (_ : y ≠ x), sl2.weylDegree ℚ ((2 * m : ℕ) : ℤ) (2 * m) y) :=
    iSup₂_le fun y hy v hv => Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy (hv m))
  have h10 : w' m ∈ ⨆ y, ⨆ (_ : y ≠ x), sl2.weylDegree ℚ ((2 * m : ℕ) : ℤ) (2 * m) y :=
    h9 h4'
  exact Submodule.disjoint_def.mp (iSupIndep_coordDegree ℚ _ x) (w m) (hw m) (h8 ▸ h10)

/-- `K_μ` multiplies the germs of degree `x` by `2 ^ ⟨x, μ⟩`. -/
theorem germRep_K_apply (μ : ℤ →+ ℤ) (x : ℤ) (v : Carrier) (hv : v ∈ degree x) :
    germRep (K sl2.latticeDatum ℚ two μ) v = ((two ^ μ x : ℚˣ) : ℚ) • v := by
  obtain ⟨w, hw, rfl⟩ := hv
  rw [germRep_germ, ← germ_smul]
  congr 1
  exact K_smul μ hw

/-- `[K; c choose t]` multiplies the germs of degree `x` by the Gaussian binomial coefficient
`[x + c choose t]`. -/
theorem germRep_kBinomial_apply (i : Fin 1) (c : ℤ) (t : ℕ) (x : ℤ) (v : Carrier)
    (hv : v ∈ degree x) :
    germRep (kBinomial sl2.latticeDatum ℚ two i c t) v =
      qBinomialInt (two ^ sl2.cartan.d i) (sl2.coroot i x + c) t • v := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨w, hw, rfl⟩ := hv
  rw [germRep_germ, ← germ_smul]
  congr 1
  exact kBinomial_smul c t hw

/-- `E^(r)` sends the germs of degree `x` to germs of degree `x + r α`. -/
theorem germRep_E_mem (i : Fin 1) (r : ℕ) (x : ℤ) (v : Carrier) (hv : v ∈ degree x) :
    germRep (E sl2.latticeDatum ℚ two i r) v ∈ degree (x + r • sl2.root i) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨_, E_smul_mem r hw, rfl⟩

/-- `F^(r)` sends the germs of degree `x` to germs of degree `x - r α`. -/
theorem germRep_F_mem (i : Fin 1) (r : ℕ) (x : ℤ) (v : Carrier) (hv : v ∈ degree x) :
    germRep (F sl2.latticeDatum ℚ two i r) v ∈ degree (x - r • sl2.root i) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨_, F_smul_mem r hw, rfl⟩

/-- The unit `2` of `ℚ` is not a root of unity. -/
theorem two_pow_ne_one (m : ℕ) (hm : m ≠ 0) : two ^ m ≠ 1 := by
  intro h
  have h2 : ((two ^ m : ℚˣ) : ℚ) = 1 := by rw [h]; rfl
  rw [Units.val_pow_eq_pow_val] at h2
  have h3 : (1 : ℚ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm
  exact absurd h2 (ne_of_gt h3)

/-- In the Weyl module of highest weight `2 m` at `q = 2`, the element `E` kills no nonzero
vector of a degree other than `2 m`: `E e_j = [2 m - j + 1] e_(j - 1)` and the quantum integers
`[1], [2], …` at `2` do not vanish. -/
theorem entryRep_E_apply_ne_zero (m : ℕ) {x : ℤ} {v : Entry m}
    (hv : v ∈ sl2.weylDegree ℚ ((2 * m : ℕ) : ℤ) (2 * m) x) (hx : ((2 * m : ℕ) : ℤ) ≠ x)
    (hv0 : v ≠ 0) : entryRep m (E sl2.latticeDatum ℚ two 0 1) v ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv0 (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have hjx : ((2 * m : ℕ) : ℤ) - (j : ℕ) • sl2.root default = x := by
    by_contra h
    exact hj (hv j h)
  have hj0 : (j : ℕ) ≠ 0 := by
    intro h
    apply hx
    rw [← hjx, h, zero_smul, sub_zero]
  intro h
  have ha : (j : ℕ) - 1 < 2 * m + 1 := by omega
  have h2 : ((sl2.weylMatrixRep ℚ two ((2 * m : ℕ) : ℤ) (2 * m) (coroot_two_mul m))
      (E sl2.latticeDatum ℚ two 0 1)).mulVec v ⟨(j : ℕ) - 1, ha⟩ = 0 :=
    congrFun h ⟨(j : ℕ) - 1, ha⟩
  rw [weylMatrixRep_E] at h2
  change ∑ b, Sl2Weyl.EDiv (two ^ sl2.cartan.d default) (2 * m) 1 ⟨(j : ℕ) - 1, ha⟩ b * v b = 0
    at h2
  rw [Finset.sum_eq_single j] at h2
  · rw [Sl2Weyl.EDiv_apply, if_pos (by change (j : ℕ) - 1 + 1 = (j : ℕ); omega),
      qBinomial_one_right] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · refine qInt_pow_ne_zero two_pow_ne_one (sl2.cartan.d_pos default) ?_ h3
      have : (j : ℕ) < 2 * m + 1 := j.isLt
      change ((2 * m - ((j : ℕ) - 1) : ℕ) : ℤ) ≠ 0
      omega
    · exact hj h3
  · intro b _ hb
    rw [Sl2Weyl.EDiv_apply, if_neg, zero_mul]
    intro h4
    apply hb
    ext
    change (j : ℕ) - 1 + 1 = (b : ℕ) at h4
    omega
  · intro h4
    exact absurd (Finset.mem_univ j) h4

/-- On the germs of a degree the element `E` is injective: a sequence of degree `x` that `E`
sends to a sequence with finitely many nonzero terms has itself finitely many nonzero terms,
since `E` is injective on the vectors of degree `x` of the Weyl modules of highest weights
other than `x`. -/
theorem eq_zero_of_germRep_E_apply_eq_zero {x : ℤ} {v : Carrier} (hv : v ∈ degree x)
    (h : germRep (E sl2.latticeDatum ℚ two 0 1) v = 0) : v = 0 := by
  obtain ⟨w, hw, rfl⟩ := hv
  rw [germRep_germ, germ_eq_zero_iff] at h
  rw [germ_eq_zero_iff]
  refine (h.union (Set.finite_singleton (x.toNat / 2))).subset fun m hm => ?_
  by_cases hx : ((2 * m : ℕ) : ℤ) = x
  · right
    rw [Set.mem_singleton_iff]
    omega
  · left
    exact entryRep_E_apply_ne_zero m (hw m) hx hm

/-- The sequence of the middle vectors `e_m` of the Weyl modules of highest weights `2 m`. -/
def middle : Seq :=
  fun m => Pi.single (⟨m, by omega⟩ : Fin (2 * m + 1)) (1 : ℚ)

/-- The sequence of the middle vectors has the degree `0`. -/
theorem middle_mem : middle ∈ seqDegree 0 := fun m => by
  have h := sl2.single_mem_weylDegree ℚ ((2 * m : ℕ) : ℤ) (2 * m) ⟨m, by omega⟩ (1 : ℚ)
  have h0 : ((2 * m : ℕ) : ℤ) - m • sl2.root default = 0 := by
    change ((2 * m : ℕ) : ℤ) - m • (2 : ℤ) = 0
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [← h0]
  exact h

/-- The germ of the sequence of the middle vectors is not zero. -/
theorem germ_middle_ne_zero : germ middle (seqDegree_le 0 middle_mem) ≠ 0 := by
  rw [Ne, germ_eq_zero_iff]
  intro h
  refine Set.infinite_univ (α := ℕ) (h.subset fun m _ h0 => ?_)
  have h1 : middle m ⟨m, by omega⟩ = 0 := by rw [h0]; rfl
  rw [middle, Pi.single_eq_same] at h1
  exact one_ne_zero h1

end

end WeylGerms

end QuantumGroup
