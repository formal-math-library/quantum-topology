import Canon.Lemmas.BraidRep.CablePlace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.HookIdentity
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.InternalHom
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RepresentationTheory.Basic

/-!
# Products of symmetric and exterior powers

In a closed symmetric monoidal category that is linear over the rational numbers, let there be no
internal homomorphisms to `Y` from the exterior power of order `r + 1` and the symmetric power of
order `s + 1` of `C`.  Then there are none from the product of those of orders `r` and `s`, if these
orders are not both zero.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.permRep`: permutations act on the maps from a tensor power.
* `SatakeTheory.CoarseFunctor.isZero_ihom_altPow_symPow`: the hook identity.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] [Preadditive D]
  [Linear ℚ D]

/-- Permutations act on the maps from a tensor power. -/
def permRep (C W : D) (N : ℕ) : Representation ℚ (Perm (Fin N)) (tensorPow C N ⟶ W) where
  toFun σ := Linear.leftComp ℚ W (permPow C N σ⁻¹).hom
  map_one' := LinearMap.ext fun f => by
    rw [inv_one, map_one]
    exact Category.id_comp f
  map_mul' σ τ := LinearMap.ext fun f => by
    rw [mul_inv_rev, map_mul]
    exact Category.assoc _ _ _

variable {C W : D} {N : ℕ}

/-- The permutations of a set of letters act by a character if the transpositions do. -/
theorem permRep_ofSubtype {A : Finset (Fin N)} {f : tensorPow C N ⟶ W} (χ : ℤˣ →* ℤˣ)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → permRep C W N (swap i j) f = ((χ (-1) : ℤˣ) : ℤ) • f)
    (σ : Perm A) :
    permRep C W N (Perm.ofSubtype σ) f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul σ i j hij hσ =>
    rw [map_mul Perm.ofSubtype, map_mul, Module.End.mul_apply, hσ, map_zsmul,
      Perm.ofSubtype_swap_eq, h _ i.2 _ j.2 fun h => hij (Subtype.ext h), smul_smul, map_mul,
      Perm.sign_swap hij, map_mul, Units.val_mul, mul_comm]

/-- Transpositions of neighbours are braidings. -/
theorem permRep_swap_succ {i : ℕ} (hi : i + 1 < N) (f : tensorPow C N ⟶ W) :
    permRep C W N (swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) f = genNat C N i ≫ f := by
  obtain _ | n := N
  · exact absurd hi (Nat.not_lt_zero _)
  · refine (congrArg (fun σ => (permPow C (n + 1) σ).hom ≫ f) (swap_inv _ _)).trans ?_
    rw [genNat_eq_gen C n ⟨i, Nat.lt_of_succ_lt_succ hi⟩]
    exact congrArg (fun g : Aut _ => g.hom ≫ f)
      (permPow_swap_castSucc C n ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- The letters from `a` to `b` are permuted by a sign if neighbours are. -/
theorem permRep_swap_of_lt {f : tensorPow C N ⟶ W} {a b : ℕ} (ε : ℤˣ)
    (h : ∀ i, i + 1 < N → a ≤ i → i + 1 < b → genNat C N i ≫ f = (ε : ℤ) • f) {i j : Fin N}
    (hi : a ≤ i) (hij : i < j) (hj : j < b) : permRep C W N (swap i j) f = (ε : ℤ) • f := by
  obtain ⟨j, hj'⟩ := j
  induction j with
  | zero => exact absurd (Fin.lt_def.1 hij) (Nat.not_lt_zero _)
  | succ j ih =>
    have hj₀ : j < N := Nat.lt_of_succ_lt hj'
    have hs : permRep C W N (swap ⟨j, hj₀⟩ ⟨j + 1, hj'⟩) f = (ε : ℤ) • f :=
      (permRep_swap_succ hj' f).trans (h j hj' (hi.trans (Nat.le_of_lt_succ hij)) hj)
    obtain h₀ | h₀ := (Nat.le_of_lt_succ (Fin.lt_def.1 hij)).eq_or_lt
    · rwa [show i = ⟨j, hj₀⟩ from Fin.ext h₀]
    · have h₂ : i < ⟨j, hj₀⟩ := h₀
      rw [swap_comm i, ← swap_mul_swap_mul_swap h₂.ne hij.ne, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, hs, map_zsmul, ih hj₀ h₂ (Nat.lt_of_succ_lt hj),
        map_zsmul, map_zsmul, hs, smul_smul, smul_smul]
      obtain rfl | rfl := Int.units_eq_one_or ε <;> simp

/-- The same for letters in any order. -/
theorem permRep_swap_of_ne {f : tensorPow C N ⟶ W} {a b : ℕ} (ε : ℤˣ)
    (h : ∀ i, i + 1 < N → a ≤ i → i + 1 < b → genNat C N i ≫ f = (ε : ℤ) • f) {i j : Fin N}
    (hij : i ≠ j) (hi : a ≤ i) (hi' : i < b) (hj : a ≤ j) (hj' : j < b) :
    permRep C W N (swap i j) f = (ε : ℤ) • f := by
  obtain h₀ | h₀ := hij.lt_or_gt
  · exact permRep_swap_of_lt ε h hi h₀ hj'
  · exact swap_comm i j ▸ permRep_swap_of_lt ε h hj h₀ hi'

variable [IsIdempotentComplete D] [MonoidalPreadditive D] [MonoidalClosed D] [HasZeroObject D]

/-- If there are no internal homomorphisms to `W` from a symmetric or exterior power, then maps from
the tensor power on which the permutations act by the character vanish. -/
theorem eq_zero_of_isZero_charPow {χ : ℤˣ →* ℤˣ} (hW : IsZero ((ihom (charPow χ C N)).obj W))
    {f : tensorPow C N ⟶ W}
    (hf : ∀ σ, permRep C W N σ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f) : f = 0 := by
  refine (cancel_epi (ρ_ (tensorPow C N)).hom).1 (((isZero_ihom_charPow_iff χ C W N).1 hW (𝟙_ D)
    ((ρ_ _).hom ≫ f) fun σ => ?_).trans comp_zero.symm)
  rw [rightUnitor_naturality_assoc, ← Preadditive.comp_zsmul, ← Perm.sign_inv, ← hf σ⁻¹]
  exact congrArg (fun σ => (ρ_ _).hom ≫ (permPow C N σ).hom ≫ f) (inv_inv σ).symm

omit [IsIdempotentComplete D] [HasZeroObject D] in
variable (C W N) in
/-- The first letter of a tensor power becomes a parameter. -/
def curryLetter : (tensorPow C (N + 1) ⟶ W) ≃+ (tensorPow C N ⟶ (ihom C).obj W) :=
  (ihom.adjunction C).homAddEquiv (tensorPow C N) W

omit [IsIdempotentComplete D] [HasZeroObject D] in
/-- Permutations that fix the first letter act on maps with this letter as a parameter. -/
theorem permRep_curryLetter (σ : Perm (Fin N)) (f : tensorPow C (N + 1) ⟶ W) :
    permRep C ((ihom C).obj W) N σ (curryLetter C W N f) =
      curryLetter C W N (permRep C W (N + 1) (Perm.decomposeFin.symm (0, σ)) f) := by
  have h : (Perm.decomposeFin.symm (0, σ))⁻¹ = Perm.decomposeFin.symm (0, σ⁻¹) := by
    rw [inv_eq_iff_mul_eq_one, ← decomposeFin_symm_zero_mul, mul_inv_cancel,
      Perm.decomposeFin_symm_of_one, swap_self]
    rfl
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg (curryLetter C W N) ?_)
  exact (congrArg (fun g : Aut _ => g.hom ≫ f) (permPow_decomposeFin C N σ⁻¹)).symm.trans
    (congrArg (fun σ => (permPow C (N + 1) σ).hom ≫ f) h.symm)

/-- If there are no internal homomorphisms to `W` from a symmetric or exterior power, then maps from
larger tensor powers on which the permutations of as many letters act by the character vanish. -/
theorem eq_zero_of_card_eq {χ : ℤˣ →* ℤˣ} {m : ℕ}
    (hW : IsZero ((ihom (charPow χ C m)).obj W)) {A : Finset (Fin N)} (hA : A.card = m)
    {f : tensorPow C N ⟶ W} (hf : ∀ σ : Perm (Fin N), (∀ i ∉ A, σ i = i) →
      permRep C W N σ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f) : f = 0 := by
  induction N generalizing W with
  | zero =>
    obtain rfl : 0 = m := by simpa [Subsingleton.elim A ∅] using hA
    exact eq_zero_of_isZero_charPow hW fun σ => hf σ nofun
  | succ N ih =>
    by_cases hA' : A = Finset.univ
    · obtain rfl : N + 1 = m := by simpa [hA'] using hA
      exact eq_zero_of_isZero_charPow hW fun σ => hf σ (by simp [hA'])
    obtain ⟨p, hp⟩ : ∃ p, p ∉ A := by
      by_contra! h
      exact hA' (Finset.eq_univ_of_forall h)
    let τ : Perm (Fin (N + 1)) := swap 0 p
    have hτ : τ * τ = 1 := swap_mul_self 0 p
    obtain ⟨A₁, -, hA₁⟩ := Finset.subset_map_iff.1 (show A.map τ.toEmbedding ⊆
        Finset.univ.map (Fin.succEmb N) from fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (show τ j ≠ 0 from fun h => hp (by
        rwa [(swap_apply_eq_iff.1 h).trans (swap_apply_left 0 p)] at hj))
      exact Finset.mem_map.2 ⟨l, Finset.mem_univ l, hl⟩)
    have h₀ : curryLetter C W N (permRep C W (N + 1) τ f) = 0 := by
      refine ih (A := A₁) (((ihom C).map_isZero hW).of_iso ((ihomComm _ _).app W)) ?_ fun σ hσ => ?_
      · rw [← hA, ← A.card_map τ.toEmbedding, hA₁, Finset.card_map]
      · let σ₁ : Perm (Fin (N + 1)) := Perm.decomposeFin.symm (0, σ)
        have hs : Perm.sign (τ * σ₁ * τ) = Perm.sign σ := by
          rw [map_mul, map_mul, mul_right_comm, ← map_mul, hτ, map_one, one_mul]
          simp [σ₁]
        have h₁ : permRep C W (N + 1) (τ * σ₁ * τ) f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f := by
          rw [← hs]
          refine hf _ fun i hi => ?_
          have h := (Finset.mem_map' τ.toEmbedding).not.2 hi
          rw [hA₁] at h
          suffices h₂ : σ₁ (τ i) = τ i from (congrArg τ h₂).trans (swap_apply_self 0 p i)
          obtain h₀ | ⟨j, hj⟩ := Fin.eq_zero_or_eq_succ (τ i)
          · simp [h₀, σ₁]
          · rw [hj]
            have := hσ j fun hj' => h (Finset.mem_map.2 ⟨j, hj', hj.symm⟩)
            simp [σ₁, this]
        rw [permRep_curryLetter, ← map_zsmul, ← map_zsmul, ← h₁, ← Module.End.mul_apply,
          ← Module.End.mul_apply, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, hτ, one_mul]
    calc f = permRep C W (N + 1) (τ * τ) f := by rw [hτ, map_one, Module.End.one_apply]
      _ = 0 := by
        rw [map_mul, Module.End.mul_apply, (map_eq_zero_iff _ (curryLetter C W N).injective).1 h₀,
          map_zero]

/-- If there are no internal homomorphisms to `W` from a symmetric or exterior power, then the sum
of the permutations of as many letters, twisted by the character, acts by zero on maps to `W`. -/
theorem sum_permRep_eq_zero {χ : ℤˣ →* ℤˣ} (A : Finset (Fin N))
    (hW : IsZero ((ihom (charPow χ C A.card)).obj W)) :
    ∑ σ : Perm A, ((χ (Perm.sign σ) : ℤˣ) : ℤ) • permRep C W N (Perm.ofSubtype σ) = 0 := by
  refine LinearMap.ext fun f => eq_zero_of_card_eq hW rfl fun σ hσ => ?_
  obtain ⟨σ, rfl⟩ : ∃ σ₁ : Perm A, Perm.ofSubtype σ₁ = σ := by
    have h i : σ i ∈ A ↔ i ∈ A := by
      by_cases hi : i ∈ A
      · refine iff_of_true (by_contra fun h => h ?_) hi
        rwa [σ.injective (hσ _ h)]
      · rw [hσ i hi]
    exact ⟨σ.subtypePerm h, Perm.ofSubtype_subtypePerm h fun i hi => by_contra fun h => hi (hσ i h)⟩
  rw [Perm.sign_ofSubtype, ← Module.End.mul_apply, ← LinearMap.smul_apply]
  refine LinearMap.congr_fun ?_ f
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  rw [mul_smul_comm, smul_smul, ← Units.val_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    coe_mulLeft, ← mul_assoc, map_mul Perm.sign, map_mul Perm.sign, Int.units_mul_self, one_mul]

/-- **The hook identity** for maps from tensor powers that are alternating in some letters and
symmetric in others. -/
theorem eq_zero_of_alternating_of_symmetric {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (h₀ : 0 < A.card + B.card) (hA : IsZero ((ihom (altPow C (A.card + 1))).obj W))
    (hB : IsZero ((ihom (symPow C (B.card + 1))).obj W)) {f : tensorPow C N ⟶ W}
    (hfA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → permRep C W N (swap i j) f = -f)
    (hfB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → permRep C W N (swap i j) f = f) : f = 0 := by
  have hS : symSum (permRep C W N) B f = (Fintype.card (Perm B)) • f := by
    rw [symSum, LinearMap.sum_apply, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ _ => by simpa using permRep_ofSubtype 1 (by simpa using hfB) σ
  have hT : altSum (permRep C W N) A f = (Fintype.card (Perm A)) • f := by
    rw [altSum, LinearMap.sum_apply, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [LinearMap.smul_apply, permRep_ofSubtype (MonoidHom.id _) (by simpa using hfA) σ]
    simp [smul_smul]
  have h := LinearMap.congr_fun (altSum_mul_symSum_eq_zero (permRep C W N) hAB h₀ (fun j hj => ?_)
    fun i hi => ?_) f
  · have : IsAddTorsionFree (tensorPow C N ⟶ W) := .of_module_rat _
    rw [Module.End.mul_apply, hS, map_nsmul, hT, smul_smul, LinearMap.zero_apply] at h
    exact (smul_eq_zero_iff_right (mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero)).1 h
  · refine sum_permRep_eq_zero (χ := MonoidHom.id _) _ ?_
    rwa [Finset.card_insert_of_notMem (Finset.disjoint_right.1 hAB hj)]
  · have := sum_permRep_eq_zero (χ := 1) (C := C) (W := W) (insert i B) (by
      rwa [Finset.card_insert_of_notMem (Finset.disjoint_left.1 hAB hi)])
    simpa [symSum] using this

/-- **The hook identity** for maps from two tensor powers. -/
theorem eq_zero_of_hook {r s : ℕ} (h₀ : 0 < r + s) (hr : IsZero ((ihom (altPow C (r + 1))).obj W))
    (hs : IsZero ((ihom (symPow C (s + 1))).obj W)) {w : tensorPow C s ⊗ tensorPow C r ⟶ W}
    (hwr : ∀ i, i + 1 < r → tensorPow C s ◁ genNat C r i ≫ w = -w)
    (hws : ∀ i, i + 1 < s → genNat C s i ▷ tensorPow C r ≫ w = w) : w = 0 := by
  let e := tensorPowMul C s r
  let f : tensorPow C (r + s) ⟶ W := e.inv ≫ w
  have hf₁ i (hi : i + 1 < s) : genNat C (r + s) i ≫ f = f := by
    have h := tensorPowMul_conj_whiskerRight_placeNat C (β_ C C).hom r s i hi
    rw [← genNat_eq_placeNat, ← genNat_eq_placeNat] at h
    simp [f, ← h, e, hws i hi]
  have hf₂ i (hi : i + 1 < r) : genNat C (r + s) (i + s) ≫ f = -f := by
    have h := tensorPowMul_conj_whiskerLeft_placeNat C (β_ C C).hom r i s
    rw [← genNat_eq_placeNat, ← genNat_eq_placeNat] at h
    simp [f, ← h, e, hwr i hi]
  let B : Finset (Fin (r + s)) := Finset.univ.map (Fin.castLEEmb (Nat.le_add_left s r))
  have hB (i) : i ∈ B ↔ i < s := by
    simp only [B, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨j, rfl⟩; exact j.2, fun h => ⟨⟨i, h⟩, rfl⟩⟩
  have hB₁ : B.card = s := by simp [B]
  have hB₂ : Bᶜ.card = r := by simp [Finset.card_compl, hB₁]
  refine (cancel_epi e.inv).1 ((?_ : f = 0).trans comp_zero.symm)
  refine eq_zero_of_alternating_of_symmetric disjoint_compl_left (by rwa [hB₁, hB₂]) (by rwa [hB₂])
    (by rwa [hB₁]) (fun i hi j hj hij => ?_) fun i hi j hj hij => ?_
  · rw [Finset.mem_compl, hB, not_lt] at hi hj
    refine (permRep_swap_of_ne (-1) (fun l hl hl' _ => ?_) hij hi i.2 hj j.2).trans (by simp)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl'
    simpa using hf₂ l (by omega)
  · refine (permRep_swap_of_ne 1 (fun l hl _ hl' => ?_) hij i.1.zero_le ((hB i).1 hi)
      j.1.zero_le ((hB j).1 hj)).trans (by simp)
    simpa using hf₁ l hl'

omit [MonoidalPreadditive D] [MonoidalClosed D] [HasZeroObject D] in
/-- Braidings act on a symmetric or exterior power by the character. -/
theorem genNat_comp_π (χ : ℤˣ →* ℤˣ) {i : ℕ} (hi : i + 1 < N) :
    genNat C N i ≫ charPow.π χ C N = ((χ (-1) : ℤˣ) : ℤ) • charPow.π χ C N := by
  rw [← permRep_swap_succ hi]
  refine (permPow_comp_π χ C N _).trans ?_
  rw [Perm.sign_inv, Perm.sign_swap (by simp)]

/-- **The hook identity**: if the powers of orders `r + 1` and `s + 1` vanish, then so does the
product of those of orders `r` and `s`. -/
theorem isZero_ihom_altPow_symPow {Y : D} {r s : ℕ} (hrs : 0 < r + s)
    (hr : IsZero ((ihom (altPow C (r + 1))).obj Y))
    (hs : IsZero ((ihom (symPow C (s + 1))).obj Y)) :
    IsZero ((ihom (altPow C r)).obj ((ihom (symPow C s)).obj Y)) := by
  have h (Z : D) (u : symPow C s ⊗ altPow C r ⟶ (ihom Z).obj Y) : u = 0 := by
    have hw := eq_zero_of_hook (w := (charPow.π 1 C s ⊗ₘ charPow.π (MonoidHom.id _) C r) ≫ u) hrs
      (((ihom Z).map_isZero hr).of_iso ((ihomComm _ _).app Y))
      (((ihom Z).map_isZero hs).of_iso ((ihomComm _ _).app Y)) (fun i hi => ?_) fun i hi => ?_
    · rw [← Category.id_comp u, ← id_tensorHom_id, ← charPow.ι_π, ← charPow.ι_π,
        ← tensorHom_comp_tensorHom, Category.assoc, hw, comp_zero]
    · rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, genNat_comp_π _ hi, Category.id_comp]
      simp [tensorHom_def, show _ ◁ (-charPow.π (.id _) C r) = _ from (tensorLeft _).map_neg]
    · rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, genNat_comp_π _ hi, Category.id_comp]
      simp
  refine IsZero.of_iso (isZero_ihom_iff.2 fun Z f g => ?_)
    ((ihomTensor (symPow C s) (altPow C r)).app Y).symm
  exact (cancel_epi (β_ Z _).hom).1 (MonoidalClosed.curry_injective ((h Z _).trans (h Z _).symm))

end SatakeTheory.CoarseFunctor

end
