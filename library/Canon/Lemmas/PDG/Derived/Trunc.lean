import Canon.Algebra.PDG.Cone
import Canon.Lemmas.PDG.Derived.ModCategory

/-!
# Tensoring a p-DG module with the truncations of `H`

`PDG.Mod.trunc M j` is the tensor product of `M` with `k[∂]/(∂ʲ)`, written on `Fin j → M`, for
`j ≤ p`. It has `M` shifted as a submodule with quotient `PDG.Mod.trunc M (j - 1)`, split over the
algebra; for `j = p - 1` it is the cone of the map to zero, so it links `M` and its translate
through a chain of split short exact sequences.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable (M : Mod A) (j : ℕ)

/-- The step `∂ⁱ ⊗ m ↦ ∂ⁱ⁺¹ ⊗ m`. -/
def truncStep : Module.End k (Fin j → M.carrier) :=
  LinearMap.pi fun i => if (i : ℕ) = 0 then 0 else LinearMap.proj ⟨i - 1, by omega⟩

/-- The differentials of the components. -/
def truncDiag : Module.End k (Fin j → M.carrier) :=
  LinearMap.pi fun i => M.d.comp (LinearMap.proj i)

/-- The step commutes with the differentials of the components. -/
theorem commute_truncDiag_truncStep : Commute (truncDiag M j) (truncStep M j) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  simp only [Module.End.mul_apply, truncDiag, truncStep, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  split_ifs <;> simp

/-- An iterate of the step, componentwise. -/
theorem truncStep_pow_apply (n : ℕ) (x : Fin j → M.carrier) (i : Fin j) :
    (truncStep M j ^ n) x i = if h : n ≤ i then x ⟨i - n, by omega⟩ else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    generalize hy : (truncStep M j ^ n) x = y
    simp only [truncStep, LinearMap.pi_apply]
    subst hy
    split_ifs with h₀ h₁ h₁
    · omega
    · rfl
    · simp only [LinearMap.proj_apply]
      rw [ih, dif_pos (by simp only; omega)]
      exact congrArg x (Fin.ext (by simp only; omega))
    · simp only [LinearMap.proj_apply]
      rw [ih, dif_neg (by simp only; omega)]

/-- An iterate of the diagonal differential. -/
theorem truncDiag_pow_apply (n : ℕ) (x : Fin j → M.carrier) (i : Fin j) :
    (truncDiag M j ^ n) x i = (M.d ^ n) (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

/-- Forgetting the last component commutes with the differential. -/
theorem truncInit_comm (x : Fin (j + 1) → M.carrier) :
    (fun l : Fin j => (truncDiag M (j + 1) + truncStep M (j + 1)) x l.castSucc) =
      (truncDiag M j + truncStep M j) fun i => x i.castSucc := by
  funext l
  simp only [LinearMap.add_apply, Pi.add_apply, truncDiag, truncStep, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Fin.val_castSucc]
  congr 1
  split_ifs <;> rfl

/-- The pieces: the component `i` has its degrees lowered by `(p - 1 - i) δ`. -/
def truncGrading (e : ℤ) : Submodule k (Fin j → M.carrier) :=
  Submodule.pi Set.univ fun i : Fin j => M.grading (e + ((p : ℤ) - 1 - i) * δ)

/-- The truncated tensor product is the direct sum of its pieces. -/
theorem isInternal_truncGrading : DirectSum.IsInternal (truncGrading M j) := by
  classical
  obtain ⟨hi, ht⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun e => Submodule.disjoint_def.2 fun x hx hx' => funext fun i => ?_)
    (Submodule.eq_top_iff'.2 fun x => ?_)
  · refine Submodule.disjoint_def.1 (hi (e + ((p : ℤ) - 1 - i) * δ)) _
      (Submodule.mem_pi.1 hx i (Set.mem_univ i)) ?_
    have hle : (⨆ (l) (_ : l ≠ e), truncGrading M j l) ≤
        (⨆ (l) (_ : l ≠ e + ((p : ℤ) - 1 - i) * δ), M.grading l).comap (LinearMap.proj i) :=
      iSup₂_le fun l hl y hy =>
        le_iSup₂ (f := fun l (_ : l ≠ e + ((p : ℤ) - 1 - i) * δ) => M.grading l)
          (l + ((p : ℤ) - 1 - i) * δ) (by omega) (Submodule.mem_pi.1 hy i (Set.mem_univ i))
    exact hle hx'
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.iSup_induction _ (motive := fun m => Pi.single i m ∈ _)
      (ht ▸ Submodule.mem_top : x i ∈ ⨆ e, M.grading e)
      (fun e m hm => Submodule.mem_iSup_of_mem (e - ((p : ℤ) - 1 - i) * δ) ?_)
      (by simp only [Pi.single_zero, zero_mem])
      fun a b ha hb => by rw [Pi.single_add]; exact add_mem ha hb
    refine Submodule.mem_pi.2 fun l _ => ?_
    rcases eq_or_ne l i with rfl | hl
    · simpa using hm
    · simp [hl]

variable [Fact p.Prime] [CharP k p]

/-- The tensor product of `M` with `k[∂]/(∂ʲ)`. -/
def trunc (hj : j ≤ p) : Mod A where
  carrier := Fin j → M.carrier
  grading := truncGrading M j
  d := truncDiag M j + truncStep M j
  isInternal := isInternal_truncGrading M j
  smul_mem i l a x ha hx := Submodule.mem_pi.2 fun t _ => by
    have := M.smul_mem ha (Submodule.mem_pi.1 hx t (Set.mem_univ t))
    rwa [← add_assoc] at this
  map_mem e x hx := by
    have hm := fun l => Submodule.mem_pi.1 hx l (Set.mem_univ l)
    refine add_mem (Submodule.mem_pi.2 fun l _ => ?_) (Submodule.mem_pi.2 fun l _ => ?_)
    · have := M.map_mem _ _ (hm l)
      rwa [add_right_comm] at this
    · simp only [truncStep, LinearMap.pi_apply]
      split_ifs with h
      · exact zero_mem _
      · have := hm ⟨l - 1, by omega⟩
        rwa [show e + ((p : ℤ) - 1 - ((l - 1 : ℕ) : ℤ)) * δ = e + δ + ((p : ℤ) - 1 - l) * δ by
          rw [Nat.cast_sub (by omega : 1 ≤ (l : ℕ))]; push_cast; ring] at this
  leibniz a x := funext fun i => by
    simp only [LinearMap.add_apply, truncDiag, truncStep, LinearMap.pi_apply, Pi.add_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Pi.smul_apply, M.leibniz, smul_add]
    split_ifs
    all_goals simp <;> abel
  pow_eq_zero := by
    obtain ⟨r, hr⟩ := (commute_truncDiag_truncStep M j).exists_add_pow_prime_eq
      (Fact.out : p.Prime)
    rw [hr, show (p : Module.End k (Fin j → M.carrier)) = 0 by
        rw [← map_natCast (algebraMap k (Module.End k (Fin j → M.carrier))), CharP.cast_eq_zero,
          map_zero], zero_mul, zero_mul, zero_mul, add_zero]
    refine LinearMap.ext fun x => funext fun i => ?_
    simp only [LinearMap.add_apply, Pi.add_apply, truncDiag_pow_apply, truncStep_pow_apply,
      M.pow_eq_zero]
    rw [dif_neg (by omega)]
    simp

/-- The submodule `∂ʲ ⊗ M` of the truncation at `j + 1`. -/
def truncLast (hj : j + 1 ≤ p) (t : ℤ) (ht : t = -(((p : ℤ) - 1 - j) * δ)) :
    M.shift t ⟶ trunc M (j + 1) hj where
  toLinearMap := LinearMap.single A.carrier (fun _ : Fin (j + 1) => M.carrier) (Fin.last j)
  map_mem e m hm := Submodule.mem_pi.2 fun l _ => by
    change (Pi.single (Fin.last j) m : Fin (j + 1) → M.carrier) l ∈ _
    rcases eq_or_ne l (Fin.last j) with rfl | hl
    · erw [Pi.single_eq_same]
      subst ht
      rw [Fin.val_last]
      change m ∈ M.grading (e - -(((p : ℤ) - 1 - j) * δ)) at hm
      rwa [sub_neg_eq_add] at hm
    · erw [Pi.single_eq_of_ne hl]
      exact zero_mem _
  map_d m := funext fun l => by
    change (Pi.single (Fin.last j) (M.d m) : Fin (j + 1) → M.carrier) l =
      (truncDiag M (j + 1) + truncStep M (j + 1)) (Pi.single (Fin.last j) m) l
    simp only [LinearMap.add_apply, Pi.add_apply, truncDiag, truncStep, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    rcases eq_or_ne l (Fin.last j) with rfl | hl
    · erw [Pi.single_eq_same, Pi.single_eq_same]
      split_ifs with h
      · simp
      · simp only [LinearMap.proj_apply]
        erw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_last] at h ⊢; omega)),
          add_zero]
    · erw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
      split_ifs with h
      · simp
      · simp only [LinearMap.proj_apply, map_zero, zero_add]
        erw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega))]

/-- The projection of the truncation at `j + 1` onto the one at `j`. -/
def truncInit (hj : j + 1 ≤ p) : trunc M (j + 1) hj ⟶ trunc M j (Nat.le_of_succ_le hj) where
  toLinearMap := LinearMap.funLeft A.carrier M.carrier Fin.castSucc
  map_mem _ _ hx := Submodule.mem_pi.2 fun l _ =>
    Submodule.mem_pi.1 hx l.castSucc (Set.mem_univ _)
  map_d x := truncInit_comm M j x

/-- The section of `PDG.Mod.truncInit` over the algebra: extension by zero. -/
def truncExtend : (Fin j → M.carrier) →ₗ[A.carrier] Fin (j + 1) → M.carrier :=
  LinearMap.pi fun i => if h : (i : ℕ) < j then LinearMap.proj ⟨i, h⟩ else 0

omit [Fact p.Prime] [CharP k p] in
/-- Extension by zero has degree zero. -/
theorem truncExtend_mem (e : ℤ) {x : Fin j → M.carrier} (hx : x ∈ truncGrading M j e) :
    truncExtend M j x ∈ truncGrading M (j + 1) e := Submodule.mem_pi.2 fun l _ => by
  simp only [truncExtend, LinearMap.pi_apply]
  split_ifs with h
  · exact Submodule.mem_pi.1 hx ⟨l, h⟩ (Set.mem_univ _)
  · exact zero_mem _

omit [Fact p.Prime] [CharP k p] in
/-- Extension by zero is a section of forgetting the last component. -/
theorem truncExtend_castSucc (x : Fin j → M.carrier) (i : Fin j) :
    truncExtend M j x i.castSucc = x i := by
  simp [truncExtend]

end Mod

end PDG
