/-
Verma modules as induced modules of a character.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.InducedLift

/-!
# The induced module of a character

Let `D` be a Serre datum and `χ₀` a character of the lattice `L` with values in `k`.  The line
`k` on which the raising operators act by zero and `L` through `χ₀` is a Borel module
(`Datum.charBorel`); its induced module modulo the Serre relations, `IndMod D k` with the
operators `indE`, `indF`, `indK`, is the Verma module of `χ₀` in abstract form:

* it is spanned by the vectors `F_w v₀`, where `v₀ = vac D` is the class of the empty word
  (`span_range_wordVec`), and `K μ` acts on `F_w v₀` by the scalar `wt w (-μ) * χ₀ μ`
  (`indK_wordVec`);
* `E i v₀ = 0` and `K μ v₀ = χ₀ μ • v₀` (`indE_vac`, `indK_vac`);
* it maps to every module with a vector satisfying these two properties (`vermaLift`);
* if no nonempty word has trivial character, a subspace stable under the `K μ` and the `F j`
  is the whole module as soon as it contains a vector with nonzero coefficient at the empty
  word (`eq_top_of_vacCoeff_ne_zero`); so every proper stable subspace lies in the kernel of
  `vacCoeff`.
-/

noncomputable section

namespace QuantumGroup.Triangular

variable {k I L : Type*} [CommRing k] [AddCommGroup L]

/-- The one-dimensional Borel module of a character `χ₀` of the lattice: the raising operators
act by zero and `μ` acts as the scalar `χ₀ μ`. -/
def Datum.charBorel (D : Datum k I L) (χ₀ : Multiplicative L →* k) : D.BorelModule k where
  e _ := 0
  g μ := χ₀ (Multiplicative.ofAdd μ) • LinearMap.id
  g_zero := by
    rw [ofAdd_zero, map_one, one_smul]
  g_add μ ν := by
    rw [ofAdd_add, map_mul]
    refine LinearMap.ext fun x => ?_
    simp [mul_assoc]
  g_e μ i := by
    simp

section Vac

variable (D : SerreDatum k I L)

/-- The class of the empty word in the induced module of a character. -/
def vac : IndMod D k := Submodule.Quotient.mk (Finsupp.single [] 1)

/-- The vector `F_w v₀` of the induced module of a character. -/
def wordVec (w : List I) : IndMod D k := Submodule.Quotient.mk (Finsupp.single w 1)

/-- The vector of the empty word is the vacuum. -/
theorem wordVec_nil : wordVec D ([] : List I) = vac D := rfl

/-- `F j (F_w v₀) = F_(j :: w) v₀`. -/
theorem indF_wordVec (j : I) (w : List I) : indF D k j (wordVec D w) = wordVec D (j :: w) := by
  rw [wordVec, indF_mk, fOp_single]
  rfl

/-- `F_w v₀` is the product of the lowering operators of the letters of `w` applied to the
vacuum. -/
theorem wordVec_eq_prod (w : List I) : wordVec D w = (w.map (indF D k)).prod (vac D) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih, indF_wordVec]

/-- The class of a word with a coefficient is a multiple of `F_w v₀`. -/
theorem mk_single_eq_smul (w : List I) (c : k) :
    (Submodule.Quotient.mk (Finsupp.single w c) : IndMod D k) = c • wordVec D w := by
  rw [wordVec, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The vectors `F_w v₀` span the induced module of a character. -/
theorem span_range_wordVec : Submodule.span k (Set.range (wordVec D (I := I))) = ⊤ := by
  have key : ∀ x : List I →₀ k, (Submodule.Quotient.mk x : IndMod D k)
      ∈ Submodule.span k (Set.range (wordVec D (I := I))) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy =>
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hx hy
    | single w c =>
      rw [mk_single_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  refine eq_top_iff.mpr fun m _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact key x

/-- The coefficient of the empty word of the vacuum is `1`. -/
@[simp] theorem vacCoeff_vac : vacCoeff D k (vac D) = 1 := by
  simp [vac]

/-- The coefficient of the empty word of `F_w v₀` vanishes for a nonempty word `w`. -/
theorem vacCoeff_wordVec_cons (j : I) (w : List I) : vacCoeff D k (wordVec D (j :: w)) = 0 := by
  rw [wordVec, vacCoeff_mk, Finsupp.single_apply, if_neg (List.cons_ne_nil j w)]

variable [DecidableEq I] (χ₀ : Multiplicative L →* k)

/-- The raising operators kill the vacuum. -/
@[simp] theorem indE_vac (i : I) : indE D (D.charBorel χ₀) i (vac D) = 0 := by
  rw [vac, indE_mk, eOp_single_nil]
  simp [Datum.charBorel]

/-- `K μ` acts on `F_w v₀` by the scalar `wt w (-μ) * χ₀ μ`. -/
theorem indK_wordVec (μ : L) (w : List I) :
    indK D (D.charBorel χ₀) μ (wordVec D w)
      = (D.wt w (-μ) * χ₀ (Multiplicative.ofAdd μ)) • wordVec D w := by
  rw [wordVec, indK_mk, gOp_single, ← Submodule.Quotient.mk_smul, Finsupp.smul_single]
  simp [Datum.charBorel]

/-- `K μ` acts on the vacuum by the scalar `χ₀ μ`. -/
theorem indK_vac (μ : L) :
    indK D (D.charBorel χ₀) μ (vac D) = χ₀ (Multiplicative.ofAdd μ) • vac D := by
  have h := indK_wordVec D χ₀ μ ([] : List I)
  rwa [Datum.wt_nil, one_mul] at h

end Vac

section Lift

variable (D : SerreDatum k I L)
  {V : Type*} [AddCommGroup V] [Module k V] {e f : I → Module.End k V} {g : L → Module.End k V}

/-- The map from the induced module of a character to a module `V` with a vector `v`: it sends
`F_w v₀` to `f_w v`. -/
def vermaLift (hf : ∀ i j, i ≠ j → D.serre i j (f i) (f j) = 0) (v : V) : IndMod D k →ₗ[k] V :=
  indLift D (LinearMap.toSpanSingleton k V v) hf

variable (hf : ∀ i j, i ≠ j → D.serre i j (f i) (f j) = 0) (v : V)

/-- `vermaLift` sends `F_w v₀` to `f_w v`. -/
theorem vermaLift_wordVec (w : List I) :
    vermaLift D hf v (wordVec D w) = (w.map f).prod v := by
  simp [vermaLift, wordVec]

/-- `vermaLift` sends the vacuum to the chosen vector. -/
@[simp] theorem vermaLift_vac : vermaLift D hf v (vac D) = v := by
  rw [← wordVec_nil, vermaLift_wordVec, List.map_nil, List.prod_nil, Module.End.one_apply]

/-- `vermaLift` intertwines the lowering operators. -/
theorem vermaLift_indF (j : I) (m : IndMod D k) :
    vermaLift D hf v (indF D k j m) = f j (vermaLift D hf v m) :=
  indLift_indF D _ hf j m

variable [DecidableEq I] (χ₀ : Multiplicative L →* k) (hV : IsPreRep D.toDatum e f g)
  (hgv : ∀ μ, g μ v = χ₀ (Multiplicative.ofAdd μ) • v)

include hV hgv in
/-- `vermaLift` intertwines the group-like operators when `v` has character `χ₀`. -/
theorem vermaLift_indK (μ : L) (m : IndMod D k) :
    vermaLift D hf v (indK D (D.charBorel χ₀) μ m) = g μ (vermaLift D hf v m) :=
  indLift_indK D _ hf (D.charBorel χ₀) hV
    (fun μ n => by simp [Datum.charBorel, hgv, smul_smul, mul_comm]) μ m

include hV hgv in
/-- `vermaLift` intertwines the raising operators when `v` has character `χ₀` and is killed
by the `e i`. -/
theorem vermaLift_indE (hev : ∀ i, e i v = 0) (i : I) (m : IndMod D k) :
    vermaLift D hf v (indE D (D.charBorel χ₀) i m) = e i (vermaLift D hf v m) :=
  indLift_indE D _ hf (D.charBorel χ₀) hV
    (fun μ n => by simp [Datum.charBorel, hgv, smul_smul, mul_comm])
    (fun i n => by simp [Datum.charBorel, hev]) i m

end Lift

section Stable

variable {k I L : Type*} [Field k] [AddCommGroup L] (D : SerreDatum k I L) [DecidableEq I]
  (χ₀ : Multiplicative L →* k)

/-- The group-like operators of the induced module of a character act diagonally on words. -/
theorem gOp_charBorel_apply (μ : L) (x : List I →₀ k) (w : List I) :
    gOp D.toDatum (D.charBorel χ₀) μ x w
      = D.wt w (-μ) * χ₀ (Multiplicative.ofAdd μ) * x w := by
  have : Finsupp.lapply w ∘ₗ gOp D.toDatum (D.charBorel χ₀) μ
      = (D.wt w (-μ) * χ₀ (Multiplicative.ofAdd μ)) • Finsupp.lapply w := by
    refine Finsupp.lhom_ext' fun w' => LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, gOp_single, Finsupp.lapply_apply,
      LinearMap.smul_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      simp [Datum.charBorel, mul_assoc]
    · simp
  exact LinearMap.congr_fun this x

variable (hsep : ∀ w : List I, w ≠ [] → ∃ μ, D.wt w μ ≠ 1) (S : Submodule k (IndMod D k))
  (hK : ∀ μ, ∀ m ∈ S, indK D (D.charBorel χ₀) μ m ∈ S)

include hsep hK in
/-- If no nonempty word has trivial character, a subspace stable under the group-like
operators contains, with each vector, its component on the vacuum. -/
theorem vacCoeff_smul_vac_mem {m : IndMod D k} (hm : m ∈ S) : vacCoeff D k m • vac D ∈ S := by
  have key : ∀ (T : Finset (List I)), [] ∉ T → ∀ x : List I →₀ k, x.support ⊆ insert [] T →
      (Submodule.Quotient.mk x : IndMod D k) ∈ S → x [] • vac D ∈ S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ x hx hxS
      have hx' : x = Finsupp.single [] (x []) := by
        ext w
        by_cases hw : w = []
        · subst hw
          simp
        · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
          by_contra h
          have := hx (Finsupp.mem_support_iff.mpr h)
          simp only [insert_empty_eq, Finset.mem_singleton] at this
          exact hw this
      rw [hx', mk_single_eq_smul, wordVec_nil] at hxS
      exact hxS
    | insert w T hwT ih =>
      intro hnil x hx hxS
      have hw : w ≠ [] := fun h => hnil (h ▸ Finset.mem_insert_self w T)
      have hnil' : [] ∉ T := fun h => hnil (Finset.mem_insert_of_mem h)
      obtain ⟨μ, hμ⟩ := hsep w hw
      set a : k := D.wt w μ * χ₀ (Multiplicative.ofAdd (-μ)) with ha
      set y : List I →₀ k := gOp D.toDatum (D.charBorel χ₀) (-μ) x - a • x with hy
      have hyw : ∀ w', y w' = (D.wt w' μ * χ₀ (Multiplicative.ofAdd (-μ)) - a) * x w' := by
        intro w'
        rw [hy, Finsupp.sub_apply, Finsupp.smul_apply, gOp_charBorel_apply, neg_neg, smul_eq_mul,
          sub_mul]
      have hysupp : y.support ⊆ insert [] T := by
        intro w' hw'
        rw [Finsupp.mem_support_iff, hyw] at hw'
        have h1 : x w' ≠ 0 := right_ne_zero_of_mul hw'
        have h2 := hx (Finsupp.mem_support_iff.mpr h1)
        rcases Finset.mem_insert.mp h2 with h | h
        · exact h ▸ Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h with h' | h'
          · exfalso
            subst h'
            rw [ha, sub_self, zero_mul] at hw'
            exact hw' rfl
          · exact Finset.mem_insert_of_mem h'
      have hyS : (Submodule.Quotient.mk y : IndMod D k) ∈ S := by
        rw [hy, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← indK_mk]
        exact S.sub_mem (hK _ _ hxS) (S.smul_mem _ hxS)
      have h3 := ih hnil' y hysupp hyS
      rw [hyw, Datum.wt_nil, one_mul, ha, mul_smul] at h3
      have hχ : χ₀ (Multiplicative.ofAdd (-μ)) ≠ 0 := by
        intro h0
        have h1 : χ₀ (Multiplicative.ofAdd (-μ)) * χ₀ (Multiplicative.ofAdd μ) = 1 := by
          rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      have hne : χ₀ (Multiplicative.ofAdd (-μ)) - D.wt w μ * χ₀ (Multiplicative.ofAdd (-μ)) ≠ 0 := by
        have : χ₀ (Multiplicative.ofAdd (-μ)) - D.wt w μ * χ₀ (Multiplicative.ofAdd (-μ))
            = (1 - D.wt w μ) * χ₀ (Multiplicative.ofAdd (-μ)) := by ring
        rw [this]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hμ)) hχ
      have h4 := S.smul_mem
        (χ₀ (Multiplicative.ofAdd (-μ)) - D.wt w μ * χ₀ (Multiplicative.ofAdd (-μ)))⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h4
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hx : x.support ⊆ insert [] (x.support.erase []) := by
    intro w hw
    by_cases h : w = []
    · exact h ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hw⟩)
  exact key (x.support.erase []) (Finset.notMem_erase _ _) x hx hm

include hsep hK in
/-- If no nonempty word has trivial character, a subspace stable under the group-like and the
lowering operators which contains a vector with nonzero coefficient at the empty word is the
whole induced module. -/
theorem eq_top_of_vacCoeff_ne_zero (hF : ∀ j, ∀ m ∈ S, indF D k j m ∈ S) {m : IndMod D k}
    (hm : m ∈ S) (h : vacCoeff D k m ≠ 0) : S = ⊤ := by
  have h1 := S.smul_mem (vacCoeff D k m)⁻¹ (vacCoeff_smul_vac_mem D χ₀ hsep S hK hm)
  rw [smul_smul, inv_mul_cancel₀ h, one_smul] at h1
  have h2 : ∀ w : List I, wordVec D w ∈ S := by
    intro w
    induction w with
    | nil => exact h1
    | cons j w ih =>
      rw [← indF_wordVec]
      exact hF j _ ih
  refine eq_top_iff.mpr ?_
  rw [← span_range_wordVec D]
  exact Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact h2 w)

include hsep hK in
/-- If no nonempty word has trivial character, a proper subspace stable under the group-like
and the lowering operators lies in the kernel of the coefficient of the empty word. -/
theorem le_ker_vacCoeff_of_ne_top (hF : ∀ j, ∀ m ∈ S, indF D k j m ∈ S) (hS : S ≠ ⊤) :
    S ≤ LinearMap.ker (vacCoeff D k) := by
  intro m hm
  by_contra h
  exact hS (eq_top_of_vacCoeff_ne_zero D χ₀ hsep S hK hF hm h)

end Stable

end QuantumGroup.Triangular

end
