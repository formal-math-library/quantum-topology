/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.Lemmas.OblomkovRozansky.WeightedCechColumns

/-!
# The degree of forms in a set of roots as a splitting of the total operator

Let the set `R` of roots meet each bracket as often as its result, and let the corrections of a
factorisation vanish at the sets of roots meeting `R`.  Then the number of roots of `R` in a form
grades the cochains, the part `∑_{a ∈ R} ξ_a X_a` of the total operator raises it by one and the
rest keeps it.  For a space fibred over one rank less `R` is the set of roots of the first row and
the leading part is the complex of the translations.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.BorelSpace.rootPiece`, `MatrixFactorization.BorelSpace.rootDifferential`:
  the grading and the part of degree one.
* `MatrixFactorization.EquivariantFactorization.rootLevels`: the splitting.

## Main results

* `MatrixFactorization.BorelSpace.isBracketGraded_firstRow`: the roots of the first row.
-/

noncomputable section

open LocalizedCech MvPolynomial

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The number, `0` or `1`, of times a root occurs in a set. -/
def rootCount (R : Finset (Root n ℓ)) (a : Root n ℓ) : ℤ :=
  if a ∈ R then 1 else 0

/-- A set of roots that meets each bracket as often as its result. -/
def IsBracketGraded (R : Finset (Root n ℓ)) : Prop :=
  ∀ (a : Root n ℓ) (j : Fin n) (h₁ : a.row < j) (h₂ : j < a.col),
    rootCount R ⟨a.copy, a.row, j, h₁⟩ + rootCount R ⟨a.copy, j, a.col, h₂⟩ = rootCount R a

namespace BorelSpace

/-- The roots of the first row are graded. -/
theorem isBracketGraded_firstRow (m : ℕ) :
    IsBracketGraded (Finset.univ.filter fun a : Root (m + 1) ℓ => a.row = 0) := fun a j h₁ h₂ => by
  have hj : j ≠ 0 := Fin.ne_zero_of_lt h₁
  simp [rootCount, hj]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} (R : Finset (Root n ℓ))

/-- The part of a form with `q` roots in `R`. -/
def rootPiece (q : ℤ) :
    (Finset (Root n ℓ) → S.Point → W) →ₗ[ℂ] Finset (Root n ℓ) → S.Point → W where
  toFun m T := if ((T ∩ R).card : ℤ) = q then m T else 0
  map_add' m m' := funext fun T => by
    show (if ((T ∩ R).card : ℤ) = q then m T + m' T else 0) = _ + _
    split_ifs <;> simp [*]
  map_smul' c m := funext fun T => by
    show (if ((T ∩ R).card : ℤ) = q then c • m T else 0) = c • _
    split_ifs <;> simp [*]

theorem rootPiece_apply (q : ℤ) (m : Finset (Root n ℓ) → S.Point → W) (T : Finset (Root n ℓ)) :
    rootPiece R q m T = if ((T ∩ R).card : ℤ) = q then m T else 0 :=
  rfl

theorem card_inter_insert {a : Root n ℓ} {T : Finset (Root n ℓ)} (h : a ∉ T) :
    (((insert a T) ∩ R).card : ℤ) = (T ∩ R).card + rootCount R a := by
  by_cases ha : a ∈ R
  · rw [Finset.insert_inter_of_mem ha,
      Finset.card_insert_of_notMem fun h' => h (Finset.mem_inter.1 h').1, rootCount, if_pos ha]
    push_cast
    rfl
  · rw [Finset.insert_inter_of_notMem ha, rootCount, if_neg ha, add_zero]

theorem rootPiece_ext (q : ℤ) (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    rootPiece R q (Forms.ext a m) = Forms.ext a (rootPiece R (q - rootCount R a) m) := by
  funext T z
  simp only [rootPiece_apply, Forms.ext_apply]
  by_cases ha : a ∈ T
  · have h := card_inter_insert R (Finset.notMem_erase a T)
    rw [Finset.insert_erase ha] at h
    by_cases hq : ((T ∩ R).card : ℤ) = q
    · rw [if_pos hq, Forms.ext_apply, if_pos ha, if_pos ha, if_pos (by omega)]
    · rw [if_neg hq, if_pos ha, if_neg (by omega)]
      simp
  · rw [if_neg ha]
    split_ifs <;> simp [Forms.ext_apply, ha]

theorem rootPiece_int (q : ℤ) (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    rootPiece R q (Forms.int a m) = Forms.int a (rootPiece R (q + rootCount R a) m) := by
  funext T z
  simp only [rootPiece_apply, Forms.int]
  by_cases ha : a ∈ T
  · rw [if_pos ha]
    split_ifs <;> simp [Forms.int, ha]
  · have h := card_inter_insert R ha
    by_cases hq : ((T ∩ R).card : ℤ) = q
    · rw [if_pos hq, if_neg ha, if_pos (by omega)]
      simp [Forms.int, ha]
    · rw [if_neg hq, if_neg ha, if_neg (by omega)]
      simp

theorem rootPiece_bracketForm (hR : IsBracketGraded R) (q : ℤ) (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    rootPiece R q (S.bracketForm a m) = S.bracketForm a (rootPiece R q m) := by
  rw [bracketForm, bracketForm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rootPiece_ext, rootPiece_ext, rootPiece_int]
  have h := hR a j.1 j.2.1 j.2.2
  rw [show q - rootCount R ⟨a.copy, a.row, j.1, j.2.1⟩ - rootCount R ⟨a.copy, j.1, a.col, j.2.2⟩ +
    rootCount R a = q by omega]

theorem rootPiece_lieForm (q : ℤ) (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    rootPiece R q (S.lieForm ρ a m) = S.lieForm ρ a (rootPiece R q m) := by
  funext T
  simp only [rootPiece_apply, lieForm]
  split_ifs <;> simp

theorem rootPiece_act {σ : W →ₗ[ℂ] W} {f : S.Field W W}
    (hf : ∀ U : Finset (Root n ℓ), (∃ a ∈ U, a ∈ R) → f U = 0) (q : ℤ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    rootPiece R q (S.act σ σ f m) = S.act σ σ f (rootPiece R q m) := by
  funext T z
  by_cases hq : ((T ∩ R).card : ℤ) = q
  all_goals
    rw [rootPiece_apply]
    simp only [hq, if_true, if_false, act, Forms.mul, Pi.zero_apply]
  · refine Finset.sum_congr rfl fun U hU => ?_
    by_cases h : ∃ a ∈ U, a ∈ R
    · simp [hf U h]
    · push Not at h
      have e : (T \ U) ∩ R = T ∩ R := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_sdiff, and_congr_left_iff, and_iff_left_iff_imp]
        exact fun ha _ ha' => h a ha' ha
      rw [rootPiece_apply, e, if_pos hq]
  · refine (Finset.sum_eq_zero fun U hU => ?_).symm
    by_cases h : ∃ a ∈ U, a ∈ R
    · simp [hf U h]
    · push Not at h
      have e : (T \ U) ∩ R = T ∩ R := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_sdiff, and_congr_left_iff, and_iff_left_iff_imp]
        exact fun ha _ ha' => h a ha' ha
      rw [rootPiece_apply, e, if_neg hq]
      simp

variable (ρ) in
/-- The part `∑_{a ∈ R} ξ_a X_a` of the Chevalley–Eilenberg differential. -/
def rootDifferential (m : Finset (Root n ℓ) → S.Point → W) :
    Finset (Root n ℓ) → S.Point → W :=
  ∑ a ∈ R, Forms.ext a (S.lieForm ρ a m)

theorem ce_sub_rootDifferential (m : Finset (Root n ℓ) → S.Point → W) :
    S.ce ρ m - rootDifferential ρ R m =
      ∑ a ∈ Rᶜ, Forms.ext a (S.lieForm ρ a m) - ∑ a : Root n ℓ, S.bracketForm a m := by
  rw [ce, ceOn, rootDifferential,
    show Finset.univ.filter (fun a : Root n ℓ => a.copy ∈ (Finset.univ : Finset (Fin ℓ))) =
      Finset.univ by simp, Finset.sum_sub_distrib,
    ← Finset.sum_add_sum_compl R fun a => Forms.ext a (S.lieForm ρ a m)]
  abel

theorem rootPiece_rootDifferential (q : ℤ) (m : Finset (Root n ℓ) → S.Point → W) :
    rootPiece R (q + 1) (rootDifferential ρ R m) = rootDifferential ρ R (rootPiece R q m) := by
  rw [rootDifferential, rootDifferential, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [rootPiece_ext, rootPiece_lieForm, rootCount, if_pos ha, add_sub_cancel_right]

theorem rootDifferential_mem_cochains (hρ : IsRationalRep R₀ ρ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    rootDifferential ρ R m ∈ S.cochains W :=
  Submodule.sum_mem _ fun a _ => ext_mem_cochains a (lieForm_mem_cochains hρ a hm)

theorem rootDifferential_formRep (hρ : IsRationalRep R₀ ρ) (s : StrongGroup G n ℓ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    rootDifferential ρ R (S.formRep ρ s m) =
      (s.2.2.2 : ℂ) • S.formRep ρ s (rootDifferential ρ R m) := by
  rw [rootDifferential, rootDifferential, formRep_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [formRep_ext, formRep_lieForm s hρ a hm, Forms.ext_smul, smul_smul, smul_smul, mul_assoc,
    rootWeight_mul_root, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

theorem rootDifferential_add (hρ : IsRationalRep R₀ ρ)
    {m m' : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) (hm' : m' ∈ S.cochains W) :
    rootDifferential ρ R (m + m') = rootDifferential ρ R m + rootDifferential ρ R m' := by
  rw [rootDifferential, rootDifferential, rootDifferential, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show S.lieForm ρ a (m + m') = S.lieForm ρ a m + S.lieForm ρ a m' from
    funext fun T => lie_add hρ a (hm T) (hm' T), Forms.ext_add]

/-- Functions fixed by the roots pass through the action of a root. -/
theorem lie_smul_rootInvariant (hρ : IsRationalRep R₀ ρ) {f : S.Point → ℂ}
    (hf : f ∈ S.rootInvariants) (a : Root n ℓ) {x : S.Point → W}
    (hx : x ∈ regularMaps S.ring W) :
    S.lie ρ a (fun z => f z • x z) = fun z => f z • S.lie ρ a x z := by
  let L : (S.Point → W) →ₗ[ℂ] S.Point → W :=
    { toFun := fun y z => f z • y z
      map_add' := fun y y' => funext fun z => smul_add _ _ _
      map_smul' := fun c y => funext fun z => smul_comm _ c _ }
  show _ = L (S.lie ρ a x)
  rw [lie, lie, ← curveDeriv_linearMap L (curve_mem hρ a hx)]
  congr 1
  funext t z
  show ρ _ (f _ • x _) = f z • _
  rw [map_smul, rootSubgroup_inv, hf.2 a (-t) z, mapRep_apply, rootSubgroup_inv]

theorem rootDifferential_potentialMul (hρ : IsRationalRep R₀ ρ) {f : S.Point → ℂ}
    (hf : f ∈ S.rootInvariants) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    rootDifferential ρ R (S.potentialMul f m) =
      S.potentialMul f (rootDifferential ρ R m) := by
  funext T z
  simp only [rootDifferential, potentialMul, Finset.sum_apply, Finset.smul_sum, Forms.ext_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [smul_comm (f z)]
    congr 1
    exact congrFun (lie_smul_rootInvariant hρ hf a (hm (T.erase a))) z
  · rw [smul_zero]

theorem totalSign_rootDifferential (hρ : IsRationalRep R₀ ρ) {σ : W →ₗ[ℂ] W}
    (hσρ : ∀ h v, σ (ρ h v) = ρ h (σ v)) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) :
    Forms.totalSign σ (rootDifferential ρ R m) =
      -rootDifferential ρ R (Forms.totalSign σ m) := by
  funext T z
  simp only [rootDifferential, Forms.totalSign, Finset.sum_apply, Pi.neg_apply, Forms.ext_apply,
    map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have e : S.lie ρ a (fun z => σ (m (T.erase a) z)) =
        fun z => σ (S.lie ρ a (m (T.erase a)) z) := lie_linearMap hρ σ hσρ a (hm _)
    simp only [lieForm]
    rw [show Forms.totalSign σ m (T.erase a) =
        fun z => (-1 : ℂ) ^ (T.erase a).card • σ (m (T.erase a) z) from rfl]
    rw [show (fun z => (-1 : ℂ) ^ (T.erase a).card • σ (m (T.erase a) z)) =
      (-1 : ℂ) ^ (T.erase a).card • fun z => σ (m (T.erase a) z) from rfl,
      lie_smul hρ a _ (linearMap_comp_mem_regularMaps σ (hm _)), e, Pi.smul_apply,
      ← Finset.card_erase_add_one h, pow_succ]
    simp only [map_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  · simp

theorem rootPiece_mem_fixedCochains (q : ℤ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.fixedCochains ρ) : rootPiece R q m ∈ S.fixedCochains ρ := by
  refine ⟨fun T => ?_, fun g => funext fun T => ?_⟩
  · rw [rootPiece_apply]
    split_ifs
    exacts [hm.1 T, Submodule.zero_mem _]
  · have h := congrFun (hm.2 g) T
    simp only [formRep, rootPiece_apply] at h ⊢
    split_ifs with hq
    · exact h
    · simp

theorem rootDifferential_mem_fixedCochains (hρ : IsRationalRep R₀ ρ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.fixedCochains ρ) :
    rootDifferential ρ R m ∈ S.fixedCochains ρ := by
  refine ⟨rootDifferential_mem_cochains R hρ hm.1, fun g => ?_⟩
  have h := rootDifferential_formRep R hρ ((g, 1, 1) : StrongGroup G n ℓ) hm.1
  rw [hm.2 g] at h
  simpa using h.symm

end BorelSpace

namespace EquivariantFactorization

open BorelSpace

variable {F : S.Point → ℂ} (P : MixedFactorization S F) {ι : Type}
  (φ : S.CoverFamily ι)

/-- The total operator less its part along `R` keeps the degree in `R`. -/
theorem rootPiece_total_sub {R : Finset (Root n ℓ)} (hR : IsBracketGraded R)
    (hdiff : ∀ U : Finset (Root n ℓ), (∃ a ∈ U, a ∈ R) → P.diff U = 0) (q : ℤ)
    (m : Finset (Root n ℓ) → S.Point → P.carrier) :
    rootPiece R q (P.total m - rootDifferential P.rep R m) =
      P.total (rootPiece R q m) - rootDifferential P.rep R (rootPiece R q m) := by
  simp only [EquivariantFactorization.total, totalOp, add_sub_right_comm, ce_sub_rootDifferential,
    map_add, map_sub, map_sum, rootPiece_act R hdiff, rootPiece_bracketForm R hR]
  congr 2
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [rootPiece_ext, rootPiece_lieForm, rootCount, if_neg (Finset.mem_compl.1 ha), sub_zero]

/-- **The degree in a graded set of roots as a level split of the total operator.** -/
def rootLevels (R : Finset (Root n ℓ)) (hR : IsBracketGraded R)
    (hdiff : ∀ U : Finset (Root n ℓ), (∃ a ∈ U, a ∈ R) → P.diff U = 0) :
    (P.cechModule φ).LevelSplit where
  top := R.card + 1
  π q :=
    { toFun := fun m => ⟨rootPiece R q m.1, rootPiece_mem_fixedCochains R q m.2⟩
      map_add' := fun m m' => Subtype.ext (map_add (rootPiece R q) m.1 m'.1)
      map_smul' := fun p m => Subtype.ext (funext fun T => by
        show rootPiece R q (S.potentialMul (φ.eval p : S.Point → ℂ) m.1) T =
          fun z => (φ.eval p : S.Point → ℂ) z • rootPiece R q m.1 T z
        simp only [rootPiece_apply]
        split_ifs <;> funext z <;> simp [potentialMul]) }
  d₀ :=
    { toFun := fun m => ⟨rootDifferential P.rep R m.1,
        rootDifferential_mem_fixedCochains R P.rational m.2⟩
      map_add' := fun m m' => Subtype.ext (rootDifferential_add R P.rational m.2.1 m'.2.1)
      map_smul' := fun p m => Subtype.ext
        (rootDifferential_potentialMul R P.rational (φ.eval p).2 m.2.1) }
  π_self q := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    show rootPiece R q (rootPiece R q m.1) T = rootPiece R q m.1 T
    simp only [rootPiece_apply]
    split_ifs <;> rfl)
  π_of_ne {p q} h := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    show rootPiece R p (rootPiece R q m.1) T = 0
    simp only [rootPiece_apply]
    split_ifs with h₁ h₂
    exacts [absurd (h₁.symm.trans h₂) h, rfl, rfl])
  π_eq_zero {q} hq := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    show rootPiece R q m.1 T = 0
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := R))
    rw [rootPiece_apply, if_neg (by omega)])
  sum_π := LinearMap.ext fun m => Subtype.ext (funext fun T => by
    have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := R))
    rw [LinearMap.sum_apply]
    refine (congrFun (map_sum (S.fixedCochains P.rep).subtype _ _) T).trans ?_
    rw [Finset.sum_apply]
    show ∑ q ∈ Finset.Ico (0 : ℤ) (R.card + 1 : ℕ), rootPiece R q m.1 T = m.1 T
    simp only [rootPiece_apply]
    rw [Finset.sum_eq_single ((T ∩ R).card : ℤ) (fun q _ hq => if_neg (Ne.symm hq))
      (fun h => absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h), if_pos rfl])
  π_d₀ q := LinearMap.ext fun m => Subtype.ext (rootPiece_rootDifferential R q m.1)
  π_rest q := LinearMap.ext fun m => Subtype.ext (P.rootPiece_total_sub hR hdiff q m.1)
  π_action := by
    rintro q ⟨s, u⟩ (m : S.fixedCochains P.rep)
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    show rootPiece R q (P.fixedAction (s, u) m).1 T z =
      (P.fixedAction (s, u) ⟨rootPiece R q m.1, rootPiece_mem_fixedCochains R q m.2⟩).1 T z
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [fixedAction_one_right, fixedAction_one_right]
      simp only [rootPiece_apply, formsAction_apply]
      split_ifs <;> simp
    · rw [fixedAction_neg_one, fixedAction_neg_one]
      simp only [rootPiece_apply, formsAction_apply]
      split_ifs <;> simp [Forms.totalSign, rootPiece_apply, *]
  d₀_action := by
    rintro ⟨s, u⟩ (m : S.fixedCochains P.rep)
    refine Subtype.ext ?_
    show rootDifferential P.rep R (P.fixedAction (s, u) m).1 =
      (((degreeCharacter n ℓ (-1) (s, u) : ℂˣ) : ℂ) • P.fixedAction (s, u)
        ⟨rootDifferential P.rep R m.1, rootDifferential_mem_fixedCochains R P.rational m.2⟩ :
        S.fixedCochains P.rep).1
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [fixedAction_one_right, SetLike.val_smul, fixedAction_one_right]
      refine (rootDifferential_formRep R P.rational _ m.2.1).trans ?_
      simp [degreeCharacter]
      rfl
    · rw [fixedAction_neg_one, SetLike.val_smul, fixedAction_neg_one]
      refine (rootDifferential_formRep R P.rational _
        (totalSign_mem_cochains _ m.2.1)).trans ?_
      show _ = _ • formsAction S P.rep s
        (Forms.totalSign P.sign (rootDifferential P.rep R m.1))
      rw [totalSign_rootDifferential R P.rational P.sign_rep m.2.1, map_neg, smul_neg, ← neg_smul]
      simp [degreeCharacter]
      rfl

theorem rootLevels_d₀_apply {R : Finset (Root n ℓ)} (hR : IsBracketGraded R)
    (hdiff : ∀ U : Finset (Root n ℓ), (∃ a ∈ U, a ∈ R) → P.diff U = 0)
    (m : (P.cechModule φ).carrier) :
    ((P.rootLevels φ R hR hdiff).d₀ m).1 = ∑ a ∈ R, Forms.ext a (S.lieForm P.rep a m.1) :=
  rfl

theorem rootLevels_π_apply {R : Finset (Root n ℓ)} (hR : IsBracketGraded R)
    (hdiff : ∀ U : Finset (Root n ℓ), (∃ a ∈ U, a ∈ R) → P.diff U = 0) (q : ℤ)
    (m : (P.cechModule φ).carrier) (T : Finset (Root n ℓ)) :
    ((P.rootLevels φ R hR hdiff).π q m).1 T = if ((T ∩ R).card : ℤ) = q then m.1 T else 0 :=
  rfl

end EquivariantFactorization

end MatrixFactorization
