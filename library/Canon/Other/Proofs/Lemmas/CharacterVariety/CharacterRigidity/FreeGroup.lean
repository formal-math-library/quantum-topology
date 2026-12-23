import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Bending
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.IntegralPair
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Endomorphisms of a free group that fix every character

An endomorphism of a free group of finite rank at least two that keeps the trace of every
representation in `SL(2, ℂ)` is a conjugation, followed in rank two possibly by the inversion of
both generators. The proof bends a generic representation along the splittings that single out
one generator.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.exists_conj_freeGroup`
-/

open Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups

namespace Canon.CharacterVariety.CharacterRigidity

variable {G : Type*} [Group G]

/-- The endomorphism keeps the trace of every representation in `SL(2, ℂ)`. -/
def FixesCharacters (θ : G →* G) : Prop :=
  ∀ (σ : G →* SL(2, ℂ)) (w : G), sTr (σ (θ w)) = sTr (σ w)

lemma FixesCharacters.conj {θ : G →* G} (h : FixesCharacters θ) (v : G) :
    FixesCharacters ((MulAut.conj v).toMonoidHom.comp θ) := fun σ w => by
  simp [sTr_conj, h σ w]

lemma FixesCharacters.hasDegreeLE {θ : G →* G} (h : FixesCharacters θ) {B : Bending G} {w : G}
    {d : ℕ} (hw : B.HasDegreeLE w d) : B.HasDegreeLE (θ w) d :=
  hw.congr fun u => (h (B.fam u) w).symm

/-- The unit `2`. -/
noncomputable abbrev twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

/-- Powers of two in `ℂ` have one exponent. -/
lemma two_zpow_injective {m k : ℤ} (h : (2 : ℂ) ^ m = 2 ^ k) : m = k :=
  zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
    (by simpa [norm_zpow] using congrArg norm h)

/-- A power of two with the trace of `diag 2` is `2` or `1/2`. -/
lemma eq_one_or_neg_one_of_sTr {m : ℤ}
    (h : sTr (diag (twoUnit ^ m)) = sTr (diag twoUnit)) : m = 1 ∨ m = -1 := by
  rw [sTr_diag, sTr_diag] at h
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h
  have hne : (2 : ℂ) ^ m ≠ 0 := zpow_ne_zero _ two_ne_zero
  field_simp at h
  have e : ((2 : ℂ) ^ m - 2) * (2 * (2 : ℂ) ^ m - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with e | e
  · exact .inl (two_zpow_injective (by rw [zpow_one]; linear_combination e))
  · exact .inr (two_zpow_injective (by rw [zpow_neg, zpow_one]; linear_combination e / 2))

variable {n : ℕ}

/-- The generators of the free group other than the pivot. -/
def others (k : Fin n) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.closure (FreeGroup.of '' {i | i ≠ k})

lemma of_mem_others {i k : Fin n} (h : i ≠ k) : FreeGroup.of i ∈ others k :=
  Subgroup.subset_closure ⟨i, h, rfl⟩

/-- The exponent of one generator. -/
def exponent (k : Fin n) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = k then Multiplicative.ofAdd 1 else 1

lemma exponent_conj (k : Fin n) (v w : FreeGroup (Fin n)) :
    exponent k (v * w * v⁻¹) = exponent k w := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

lemma exponent_zpow (k : Fin n) (m : ℤ) :
    exponent k (.of k ^ m) = Multiplicative.ofAdd m := by
  simp [exponent, ← ofAdd_zsmul]

/-- The homomorphism killing the pivot. -/
def killPivot (k : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if i = k then 1 else FreeGroup.of i

lemma killPivot_of_mem_others {k : Fin n} {w : FreeGroup (Fin n)} (hw : w ∈ others k) :
    killPivot k w = w :=
  MonoidHom.eqOn_closure (g := MonoidHom.id _) (by
    rintro _ ⟨i, hi, rfl⟩; simp [killPivot, if_neg (Set.mem_ofPred_eq ▸ hi)]) hw

/-- An element missed by no set of generators but one is trivial. -/
lemma eq_one_of_forall_mem_others {w : FreeGroup (Fin n)} (hw : ∀ k, w ∈ others k) : w = 1 := by
  suffices h : ∀ S : Finset (Fin n), w ∈ Subgroup.closure (FreeGroup.of '' {i | i ∉ S}) by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [show {i : Fin n | i ∉ (∅ : Finset (Fin n))} = Set.univ by simp, Set.image_univ]
    simp [FreeGroup.closure_range_of]
  | insert k S _ ih =>
    have hmap : (Subgroup.closure (FreeGroup.of '' {i | i ∉ S})).map (killPivot k) ≤
        Subgroup.closure (FreeGroup.of '' {i | i ∉ insert k S}) := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      by_cases hik : i = k
      · simp [killPivot, hik]
      · simp only [killPivot, FreeGroup.lift_apply_of, if_neg hik]
        exact Subgroup.subset_closure ⟨i, by simpa [hik] using hi, rfl⟩
    exact killPivot_of_mem_others (hw k) ▸ hmap ⟨w, ih, rfl⟩

/-- A representation of the free group in general position. -/
lemma exists_generic_freeGroup (hn : 2 ≤ n) : ∃ ρ : FreeGroup (Fin n) →* SL(2, ℂ),
    ∀ w, (ρ w).1 0 1 = 0 ∨ (ρ w).1 1 0 = 0 → w = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_genericPoint hn
  let inc : FreeGroup (Fin n) →* SurfaceGroup n :=
    FreeGroup.lift fun i => PresentedGroup.of (i, (0 : Fin 2))
  let ret : SurfaceGroup n →* FreeGroup (Fin n) :=
    PresentedGroup.toGroup (f := fun x => if x.2 = 0 then FreeGroup.of x.1 else 1) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, orientableWord, map_list_prod, List.map_ofFn]
      exact List.prod_eq_one fun z hz => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
        simp
  have hret : ∀ w, ret (inc w) = w := fun w =>
    DFunLike.congr_fun (f := ret.comp inc) (g := MonoidHom.id _)
      (FreeGroup.ext_hom _ _ fun i => by simp [inc, ret]) w
  obtain ⟨σ, hσ⟩ := exists_injective_freeGroup (Fin n)
  let σ' : FreeGroup (Fin n) →* SL(2, ℂ) :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).comp σ
  refine ⟨ρ.comp inc, fun w hw => ?_⟩
  -- one entry of every conjugate vanishes, so the matrix is a scalar
  let W : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  let U : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hspec : ∀ (h : SL(2, ℂ)) {i j : Fin 2}, (ρ.comp inc w).1 i j = 0 →
      (h * σ' w * h⁻¹).1 i j = 0 := fun h i j hij => by
    have := hρ.entry_eq_zero (((MulAut.conj h).toMonoidHom.comp σ').comp ret) hij
    simpa [hret] using this
  have hzero : ∀ h : SL(2, ℂ), (h * σ' w * h⁻¹).1 0 1 = 0 := fun h => by
    rcases hw with hw | hw
    · exact hspec h hw
    · have := hspec (W * h) hw
      rw [show W * h * σ' w * (W * h)⁻¹ = W * (h * σ' w * h⁻¹) * W⁻¹ by group] at this
      generalize h * σ' w * h⁻¹ = X at this ⊢
      rw [mul_entry, mul_entry, mul_entry, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two] at this
      simpa [W] using this
  obtain ⟨h01, h10, hdiag⟩ : (σ' w).1 0 1 = 0 ∧ (σ' w).1 1 0 = 0 ∧
      (σ' w).1 0 0 = (σ' w).1 1 1 := by
    have h1 := hzero 1
    have hW := hzero W
    have hU := hzero U
    generalize σ' w = X at h1 hW hU ⊢
    rw [mul_entry, mul_entry, mul_entry, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two] at hW hU
    simp [W, U] at h1 hW hU
    exact ⟨h1, hW, by linear_combination -hU + h1 - hW⟩
  have hsq : σ (w * w) = 1 := by
    have hd := det_eq (σ' w)
    rw [h01, ← hdiag, zero_mul, sub_zero] at hd
    have : σ' (w * w) = σ' 1 := by
      rw [map_mul, map_one]
      ext a b
      rw [mul_entry]
      fin_cases a <;> fin_cases b <;> simp [h01, h10, ← hdiag, hd]
    refine ((Function.Injective.eq_iff (f := Matrix.SpecialLinearGroup.map (n := Fin 2)
      (Int.castRingHom ℂ)) fun A B hAB => Matrix.SpecialLinearGroup.ext _ _
      fun a b => Int.cast_injective (α := ℂ) ?_).1 this).trans (map_one σ)
    exact congrFun (congrFun (congrArg Subtype.val hAB) a) b
  have : w * w = 1 := hσ (hsq.trans (map_one σ).symm)
  exact (pow_left_injective two_ne_zero) (by simpa [pow_two] using this : w ^ 2 = 1 ^ 2)

/-- The bending of a free group at a pivot. -/
noncomputable def freeBending (ρ : FreeGroup (Fin n) →* SL(2, ℂ))
    (hρ : ∀ w, (ρ w).1 0 1 = 0 ∨ (ρ w).1 1 0 = 0 → w = 1) (k : Fin n) :
    Bending (FreeGroup (Fin n)) where
  side e := bif e then others k else Subgroup.zpowers (FreeGroup.of k)
  sup_eq_top := by
    rw [← top_le_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne i k with rfl | h
    · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_right (of_mem_others h)
  fam u := FreeGroup.lift fun i =>
    if i = k then ρ (.of i) else diag u * ρ (.of i) * (diag u)⁻¹
  fam_fixed u a := by
    rintro ⟨m, rfl⟩
    simp
  fam_bent u b hb := by
    refine MonoidHom.eqOn_closure
      (g := (MulAut.conj (diag u)).toMonoidHom.comp (FreeGroup.lift _)) ?_ hb
    rintro _ ⟨i, hi, rfl⟩
    simp [if_neg (Set.mem_ofPred_eq ▸ hi)]
  nondegenerate e a _ ha := by
    have h1 : (FreeGroup.lift fun i => if i = k then ρ (.of i) else
        diag (1 : ℂˣ) * ρ (.of i) * (diag (1 : ℂˣ))⁻¹) = ρ := FreeGroup.ext_hom _ _ fun i => by
      simp
    rw [h1] at ha
    rw [hρ a ha]
    exact one_mem _

variable {ρ : FreeGroup (Fin n) →* SL(2, ℂ)}
  {hρ : ∀ w, (ρ w).1 0 1 = 0 ∨ (ρ w).1 1 0 = 0 → w = 1} {k : Fin n}

/-- The two sides of the splitting at a pivot meet trivially. -/
lemma freeBending_core : (freeBending ρ hρ k).core = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun a ha => ?_
  obtain ⟨⟨m, rfl⟩, h2⟩ := ha
  rw [← killPivot_of_mem_others (k := k) h2]
  simp [killPivot]

lemma freeBending_avoidsCore {e : Bool} {a : FreeGroup (Fin n)}
    (ha : a ∈ (freeBending ρ hρ k).side e) (ha1 : a ≠ 1) :
    (freeBending ρ hρ k).AvoidsCore e a :=
  ⟨ha, fun c _ hc => ha1 (conj_eq_one_iff.1 (by rwa [freeBending_core, Subgroup.mem_bot] at hc))⟩

/-- The representation with one generator `diag 2` and the others `1`. -/
noncomputable def markRepresentation (S : Finset (Fin n)) : FreeGroup (Fin n) →* SL(2, ℂ) :=
  diag.comp (FreeGroup.lift fun i => if i ∈ S then twoUnit else 1)

lemma sTr_markRepresentation_conj (S : Finset (Fin n)) (v w : FreeGroup (Fin n)) :
    sTr (markRepresentation S (v * w * v⁻¹)) = sTr (markRepresentation S w) := by
  rw [map_mul, map_mul, map_inv, sTr_conj]

/-- Up to conjugation a generator goes to itself or to its inverse, with one sign for all. -/
lemma exists_sign {θ : FreeGroup (Fin n) →* FreeGroup (Fin n)} (hθ : FixesCharacters θ)
    (hn : 2 ≤ n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, ∃ v, θ (.of i) = v * .of i ^ ε * v⁻¹ := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_generic_freeGroup hn
  have hone : ∀ k, ∃ (m : ℤ) (v : FreeGroup (Fin n)), (m = 1 ∨ m = -1) ∧
      θ (.of k) = v * .of k ^ m * v⁻¹ := by
    intro k
    have hdeg : (freeBending ρ hρ k).HasDegreeLE (θ (.of k)) 0 :=
      hθ.hasDegreeLE (Bending.hasDegreeLE_zero (e := false) (Subgroup.mem_zpowers _))
    obtain ⟨v, e, a, ha, hv⟩ := Bending.exists_conj_mem hdeg
    have htr := hθ (markRepresentation {k}) (.of k)
    rw [hv, sTr_markRepresentation_conj] at htr
    cases e with
    | true =>
      have : markRepresentation {k} a = 1 := MonoidHom.eqOn_closure (g := 1) (by
        rintro _ ⟨i, hi, rfl⟩
        simp [markRepresentation, Set.mem_ofPred_eq ▸ hi]) ha
      rw [this] at htr
      simp [markRepresentation, sTr_eq, coe_diag] at htr
      norm_num at htr
    | false =>
      obtain ⟨m, rfl⟩ := ha
      exact ⟨m, v, eq_one_or_neg_one_of_sTr (by simpa [markRepresentation] using htr), hv⟩
  choose m v hm hv using hone
  have hsame : ∀ i j, m i = m j := fun i j => by
    by_contra hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have h := hθ (markRepresentation {i, j}) (.of i * .of j)
    have key : ∀ k ∈ ({i, j} : Finset (Fin n)),
        markRepresentation {i, j} (θ (.of k)) = diag (twoUnit ^ m k) := fun k hk => by
      rw [hv, markRepresentation, MonoidHom.comp_apply]
      congr 1
      simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, if_pos hk]
      exact mul_inv_cancel_comm _ _
    rw [map_mul, map_mul, key i (by simp), key j (by simp), ← map_mul, sTr_diag,
      map_mul] at h
    rcases hm i with h1 | h1 <;> rcases hm j with h2 | h2 <;>
      simp [h1, h2, markRepresentation, sTr_eq, coe_diag] at h hne <;> norm_num at h
  exact ⟨m ⟨0, by omega⟩, hm _, fun i => ⟨v i, by rw [hsame ⟨0, by omega⟩ i]; exact hv i⟩⟩

/-- After a conjugation the pivot goes to a power and the others stay among themselves. -/
lemma exists_conj_pivot {θ : FreeGroup (Fin n) →* FreeGroup (Fin n)} (hθ : FixesCharacters θ)
    (hn : 2 ≤ n) (k : Fin n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hsign : ∀ i, ∃ v, θ (.of i) = v * .of i ^ ε * v⁻¹) :
    ∃ v : FreeGroup (Fin n), v⁻¹ * θ (.of k) * v = .of k ^ ε ∧
      ∀ i, i ≠ k → v⁻¹ * θ (.of i) * v ∈ others k := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_generic_freeGroup hn
  set B := freeBending ρ hρ k
  choose c hc using hsign
  have hne : ∀ i, (FreeGroup.of i : FreeGroup (Fin n)) ^ ε ≠ 1 := fun i h => by
    rcases hε with rfl | rfl <;> simp at h
  have hx : B.AvoidsCore false (.of k ^ ε) :=
    freeBending_avoidsCore (zpow_mem (Subgroup.mem_zpowers _) _) (hne k)
  have hy : ∀ i, i ≠ k → B.AvoidsCore true (.of i ^ ε) := fun i hi =>
    freeBending_avoidsCore (zpow_mem (of_mem_others hi) _) (hne i)
  have hsplit : ∀ i, i ≠ k → ∃ a ∈ B.side false, ∃ b ∈ B.side true, (c k)⁻¹ * c i = a * b := by
    intro i hi
    refine Bending.exists_eq_mul hx (hy i hi) ?_
    have := (hθ.hasDegreeLE (Bending.hasDegreeLE_one (B := B) (e := false) (e' := true)
      (Subgroup.mem_zpowers _) (of_mem_others hi))).conj (c k)⁻¹
    simpa [map_mul, hc, mul_assoc] using this
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ≠ k := Fintype.exists_ne_of_one_lt_card (by simp; omega) k
  obtain ⟨a, ha, b₀, hb₀, hab₀⟩ := hsplit i₀ hi₀
  refine ⟨c k * a, ?_, fun i hi => ?_⟩
  · obtain ⟨m, rfl⟩ := ha
    simp only [hc k]
    group
  · obtain ⟨a', ha', b, hb, hab⟩ := hsplit i hi
    have hdeg : B.HasDegreeLE ((b₀ * .of i₀ ^ ε * b₀⁻¹) *
        (a⁻¹ * a' * (b * .of i ^ ε * b⁻¹) * (a⁻¹ * a')⁻¹)) 0 := by
      have := (hθ.hasDegreeLE (Bending.hasDegreeLE_zero (B := B) (e := true)
        (mul_mem (of_mem_others hi₀) (of_mem_others hi)))).conj (c k * a)⁻¹
      rw [map_mul, hc, hc, show c i₀ = c k * (a * b₀) by rw [← hab₀, mul_inv_cancel_left],
        show c i = c k * (a' * b) by rw [← hab, mul_inv_cancel_left]] at this
      simpa [mul_assoc] using this
    obtain ⟨p, hp, q, hq, hpq⟩ := Bending.exists_eq_mul ((hy i₀ hi₀).conj hb₀)
      ((hy i hi).conj hb) hdeg.succ
    have hcore : a⁻¹ * a' ∈ B.core :=
      B.mem_core (by simp : (false : Bool) ≠ true) (mul_mem (inv_mem ha) ha')
        (hpq ▸ mul_mem hp hq)
    rw [freeBending_core, Subgroup.mem_bot, inv_mul_eq_one] at hcore
    subst hcore
    rw [hc i, show c i = c k * (a * b) by rw [← hab, mul_inv_cancel_left]]
    have : b * .of i ^ ε * b⁻¹ ∈ others k :=
      mul_mem (mul_mem hb (zpow_mem (of_mem_others hi) ε)) (inv_mem hb)
    simpa [mul_assoc] using this

/-- An endomorphism of a free group of rank at least two that fixes every character is a
conjugation, composed in rank two possibly with the inversion of the generators. -/
theorem exists_conj_freeGroup : ∀ {n : ℕ}, 2 ≤ n →
    ∀ {θ : FreeGroup (Fin n) →* FreeGroup (Fin n)}, FixesCharacters θ →
    ∃ (w : FreeGroup (Fin n)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ (3 ≤ n → ε = 1) ∧
      ∀ i, θ (.of i) = w * .of i ^ ε * w⁻¹
  | n + 1, hn, θ, hθ => by
    classical
    obtain ⟨ε, hε, hsign⟩ := exists_sign hθ hn
    obtain ⟨v, hv0, hv⟩ := exists_conj_pivot hθ hn 0 hε hsign
    let θ₂ := (MulAut.conj v⁻¹).toMonoidHom.comp θ
    have hθ₂ : FixesCharacters θ₂ := hθ.conj _
    have h0 : θ₂ (.of 0) = .of 0 ^ ε := by simpa [θ₂] using hv0
    suffices hall : ∀ i, θ₂ (.of i) = .of i ^ ε by
      refine ⟨v, ε, hε, fun h3 => hε.resolve_right ?_, fun i => ?_⟩
      · rintro rfl
        let A : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
        let B : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
        let C : SL(2, ℂ) := ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two]; norm_num⟩
        obtain ⟨a, b, c, hba, hca, hcb⟩ : ∃ a b c : Fin (n + 1), b ≠ a ∧ c ≠ a ∧ c ≠ b :=
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff],
            by simp [Fin.ext_iff],
            by simp [Fin.ext_iff]⟩
        obtain ⟨σ, hA, hB, hC⟩ : ∃ σ : FreeGroup (Fin (n + 1)) →* SL(2, ℂ),
            σ (.of a) = A ∧ σ (.of b) = B ∧ σ (.of c) = C :=
          ⟨FreeGroup.lift fun i => if i = a then A else if i = b then B else C, by simp,
            by simp [hba], by simp [hca, hcb]⟩
        have h := hθ₂ σ (.of a * .of b * .of c)
        simp only [map_mul θ₂, hall, zpow_neg, zpow_one] at h
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, hA, hB, hC, sTr_eq,
          sTr_eq] at h
        simp only [mul_entry, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h
        simp [A, B, C] at h
        norm_num at h
      · rw [← hall i]
        simp [θ₂, mul_assoc]
    rcases eq_or_ne n 1 with rfl | hn1
    · intro i
      fin_cases i
      · exact h0
      · obtain ⟨c, hc⟩ := hsign 1
        have hmem := hv 1 (by decide)
        -- the side of `1` is cyclic
        have hcyc : others (0 : Fin 2) = Subgroup.zpowers (FreeGroup.of 1) := by
          rw [others, Subgroup.zpowers_eq_closure,
            show {i : Fin 2 | i ≠ 0} = {1} by ext i; fin_cases i <;> simp, Set.image_singleton]
        rw [hcyc] at hmem
        obtain ⟨m, hm⟩ := hmem
        simp only at hm
        have h1 := congrArg (exponent (1 : Fin 2)) hm
        rw [hc, exponent_zpow, show v⁻¹ * (c * .of 1 ^ ε * c⁻¹) * v =
          v⁻¹ * c * .of 1 ^ ε * (v⁻¹ * c)⁻¹ by group, exponent_conj, exponent_zpow] at h1
        have hm' : m = ε := Multiplicative.ofAdd.injective h1
        simp [θ₂, ← hm', hm]
    · have hn2 : 2 ≤ n := by omega
      let inc : FreeGroup (Fin n) →* FreeGroup (Fin (n + 1)) := FreeGroup.map Fin.succ
      let drop : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
        FreeGroup.lift (Fin.cases 1 FreeGroup.of)
      have hdi : ∀ w, drop (inc w) = w := fun w =>
        DFunLike.congr_fun (f := drop.comp inc) (g := MonoidHom.id _)
          (FreeGroup.ext_hom _ _ fun i => by simp [drop, inc]) w
      have hid : ∀ w ∈ others (0 : Fin (n + 1)), inc (drop w) = w := fun w hw =>
        MonoidHom.eqOn_closure (f := inc.comp drop) (g := MonoidHom.id _) (by
          rintro _ ⟨i, hi, rfl⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Set.mem_ofPred_eq ▸ hi)
          simp [drop, inc]) hw
      have hφ : FixesCharacters ((drop.comp θ₂).comp inc) := fun σ w => by
        simpa [hdi] using hθ₂ (σ.comp drop) (inc w)
      obtain ⟨w₀, ε', hε', -, hw₀⟩ := exists_conj_freeGroup hn2 hφ
      set w := inc w₀
      have hw : ∀ j : Fin n, θ₂ (.of j.succ) = w * .of j.succ ^ ε' * w⁻¹ := fun j => by
        have hj : θ₂ (.of j.succ) ∈ others 0 := by
          simpa [θ₂] using hv j.succ (Fin.succ_ne_zero j)
        have h := congrArg inc (hw₀ j)
        simpa [hid _ hj, inc, w] using h
      obtain rfl : ε' = ε := by
        let j : Fin n := ⟨0, by omega⟩
        obtain ⟨c, hc⟩ := hsign j.succ
        have h : v⁻¹ * c * .of j.succ ^ ε * (v⁻¹ * c)⁻¹ = w * .of j.succ ^ ε' * w⁻¹ := by
          rw [← hw j]
          simp [θ₂, hc, mul_assoc]
        have h1 := congrArg (exponent j.succ) h
        rw [exponent_conj, exponent_conj, exponent_zpow, exponent_zpow] at h1
        exact (Multiplicative.ofAdd.injective h1).symm
      obtain ⟨ρ, hρ⟩ := exists_generic_freeGroup hn
      have hne : ∀ i, (FreeGroup.of i : FreeGroup (Fin (n + 1))) ^ ε' ≠ 1 := fun i h => by
        rcases hε' with rfl | rfl <;> simp at h
      have hw1 : w = 1 := eq_one_of_forall_mem_others fun i => by
        rcases eq_or_ne i 0 with rfl | hi
        · suffices ∀ u, inc u ∈ others (0 : Fin (n + 1)) from this w₀
          intro u
          induction u using FreeGroup.induction_on with
          | C1 => simp
          | of u => exact FreeGroup.map.of ▸ of_mem_others (Fin.succ_ne_zero u)
          | inv_of u hu => rw [map_inv]; exact inv_mem hu
          | mul u u' hu hu' => rw [map_mul]; exact mul_mem hu hu'
        · obtain ⟨j, hj⟩ : ∃ j : Fin n, j.succ ≠ i := by
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
            obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin n) (by simp; omega) i
            exact ⟨j, fun h => hj (Fin.succ_injective _ h)⟩
          set B := freeBending ρ hρ i
          have hmem0 : FreeGroup.of (0 : Fin (n + 1)) ∈ others i := of_mem_others (Ne.symm hi)
          have hdeg := hθ₂.hasDegreeLE (Bending.hasDegreeLE_zero (B := B) (e := true)
            (mul_mem hmem0 (of_mem_others hj)))
          rw [map_mul, h0, hw j] at hdeg
          obtain ⟨a, ha, b, hb, hab⟩ := Bending.exists_eq_mul (B := B) (e := true) (e' := true)
            (freeBending_avoidsCore (zpow_mem hmem0 _) (hne _))
            (freeBending_avoidsCore (zpow_mem (of_mem_others hj) _) (hne _)) hdeg.succ
          exact hab ▸ mul_mem ha hb
      intro i
      refine Fin.cases h0 (fun j => ?_) i
      rw [hw j, hw1, one_mul, inv_one, mul_one]

end Canon.CharacterVariety.CharacterRigidity
