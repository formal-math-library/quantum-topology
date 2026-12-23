import Canon.Published3.Soergel.TwoStrandPower
import Canon.Lemmas.Soergel.TwoStrandTower
import Canon.Lemmas.Soergel.DotSliding
import Canon.Lemmas.Soergel.MinimalEquiv

/-!
# Presentations of the minimal complex of a power of the crossing

A complex on two strands with inclusions and projections of its terms as in
`Soergel.TwoStrand.Slices` is isomorphic to the minimal complex `Published3.twoStrandPower`. As the
Rouquier complex of `σ^m` is homotopy equivalent to such a complex, it is homotopy equivalent to the
minimal complex.
-/

noncomputable section

namespace Published3.TwoStrandPower

open Soergel Soergel.BimoduleComplex Soergel.TwoStrand

variable {k : Type} [CommRing k]

/-- The term number `l` of the minimal complex sits in homological degree `-l`. -/
theorem powerTerm_piece_of_ne {l : ℕ} {p b : ℤ} (hb : b ≠ -l) : (powerTerm k l).piece p b = ⊥ := by
  cases l with
  | zero => exact if_neg (by simpa using hb)
  | succ l => exact if_neg (by push_cast at hb; omega)

variable {M : BimoduleComplex k 2} {m : ℕ} (S : Slices k M m)

/-- The projection onto the term number `l`. -/
def slicesProj : (l : ℕ) → M.carrier →ₗ[k] (powerTerm k l).carrier
  | 0 => S.prR
  | l + 1 => (unshift (soergel k 2 0) _ _).symm.toLinearMap ∘ₗ S.pr l

/-- The inclusion of the term number `l`. -/
def slicesIncl : (l : ℕ) → (powerTerm k l).carrier →ₗ[k] M.carrier
  | 0 => S.incR
  | l + 1 => S.inc l ∘ₗ (unshift (soergel k 2 0) _ _).toLinearMap

/-- The projection onto a term is a map of bimodules that preserves both degrees. -/
theorem isBimodHom_slicesProj {l : ℕ} (hl : l ≤ m) :
    IsBimodHom M (powerTerm k l) 0 0 (slicesProj S l) := by
  cases l with
  | zero => exact S.isBimodHom_prR.congr_deg (by norm_num) (by norm_num)
  | succ l =>
    exact ((isBimodHom_unshift_symm _ _ _).comp (S.isBimodHom_pr l hl)).congr_deg (by ring)
      (by ring)

/-- The inclusion of a term is a map of bimodules that preserves both degrees. -/
theorem isBimodHom_slicesIncl {l : ℕ} (hl : l ≤ m) :
    IsBimodHom (powerTerm k l) M 0 0 (slicesIncl S l) := by
  cases l with
  | zero => exact S.isBimodHom_incR
  | succ l =>
    exact ((S.isBimodHom_inc l hl).comp (isBimodHom_unshift _ _ _)).congr_deg (by ring) (by ring)

/-- The inclusion of a term followed by the projection to it is the identity. -/
theorem slicesProj_slicesIncl {l : ℕ} (hl : l ≤ m) (t : (powerTerm k l).carrier) :
    slicesProj S l (slicesIncl S l t) = t := by
  cases l with
  | zero => exact S.prR_incR t
  | succ l => exact S.pr_inc l hl t

/-- The inclusion of a term followed by the projection to another one is zero. -/
theorem slicesProj_slicesIncl_of_ne {l l' : ℕ} (hl : l ≤ m) (hl' : l' ≤ m) (hll' : l ≠ l')
    (t : (powerTerm k l').carrier) : slicesProj S l (slicesIncl S l' t) = 0 := by
  have h : slicesProj S l ∘ₗ slicesIncl S l' = 0 := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (powerTerm k l').piece p.1 p.2)
      (powerTerm k l').isInternal ?_
    rintro ⟨p, b⟩ t ht
    have h1 := (isBimodHom_slicesProj S hl).mem _ _ _ ((isBimodHom_slicesIncl S hl').mem _ _ _ ht)
    by_cases hb : b = -(l' : ℤ)
    · rw [powerTerm_piece_of_ne (by omega), Submodule.mem_bot] at h1
      exact h1
    · rw [powerTerm_piece_of_ne hb, Submodule.mem_bot] at ht
      rw [ht, map_zero, map_zero]
  exact LinearMap.congr_fun h t

/-- The inclusion of the term in homological degree `b` undoes the projection to it. -/
theorem slicesIncl_slicesProj {l : ℕ} (hl : l ≤ m) {p b : ℤ} (hb : b = -l) {v : M.carrier}
    (hv : v ∈ M.piece p b) : slicesIncl S l (slicesProj S l v) = v := by
  subst hb
  cases l with
  | zero => exact S.incR_prR p v (by simpa using hv)
  | succ l =>
    exact S.inc_pr l hl p v (by rwa [show -((l + 1 : ℕ) : ℤ) = -1 - l by push_cast; ring] at hv)

/-- The differential on the inclusion of a term. -/
theorem d_slicesIncl_succ {l : ℕ} (hl : l < m) (t : (powerTerm k (l + 1)).carrier) :
    M.d (slicesIncl S (l + 1) t) = slicesIncl S l (powerMap k l t) := by
  cases l with
  | zero => exact S.d_inc_zero hl t
  | succ l =>
    rcases Nat.even_or_odd l with h | h
    · refine (S.d_inc_succ_of_even l hl h t).trans (congrArg (S.inc l) ?_)
      change (soergel k 2 0).theta 0 t =
        ((soergel k 2 0).xl 0 - (soergel k 2 0).xr (if Even l then 0 else 1)) t
      rw [if_pos h]
      rfl
    · refine (S.d_inc_succ_of_odd l hl h t).trans (congrArg (S.inc l) ?_)
      change unitMap k 2 0 (mulMap k 2 0 t) =
        ((soergel k 2 0).xl 0 - (soergel k 2 0).xr (if Even l then 0 else 1)) t
      rw [if_neg (Nat.not_even_iff_odd.2 h)]
      exact (unitMap_mulMap k 2 0 t).trans ((mul_comm _ _).trans (sub_mul _ _ _))

/-- The differential vanishes on the polynomial ring. -/
theorem d_slicesIncl_zero (t : (powerTerm k 0).carrier) : M.d (slicesIncl S 0 t) = 0 := by
  have h : M.d ∘ₗ slicesIncl S 0 = 0 := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (powerTerm k 0).piece p.1 p.2)
      (powerTerm k 0).isInternal ?_
    rintro ⟨p, b⟩ t ht
    by_cases hb : b = -((0 : ℕ) : ℤ)
    · have h1 := M.d_mem _ _ _ ((isBimodHom_slicesIncl S (Nat.zero_le m)).mem _ _ _ ht)
      rw [S.piece_eq_bot _ _ (Or.inl (by omega)), Submodule.mem_bot] at h1
      exact h1
    · rw [powerTerm_piece_of_ne hb, Submodule.mem_bot] at ht
      rw [ht, map_zero, map_zero]
  exact LinearMap.congr_fun h t

/-- An element of a complex with a presentation is the sum of its components. -/
theorem sum_slicesIncl_slicesProj (v : M.carrier) :
    ∑ l : Fin (m + 1), slicesIncl S l (slicesProj S l v) = v := by
  have h : ∑ l : Fin (m + 1), slicesIncl S l ∘ₗ slicesProj S l = LinearMap.id := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
    rintro ⟨p, b⟩ v hv
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    by_cases hb : 0 < b ∨ b < -(m : ℤ)
    · rw [S.piece_eq_bot p b hb, Submodule.mem_bot] at hv
      simp [hv]
    · obtain ⟨l, hl⟩ : ∃ l : Fin (m + 1), b = -((l : ℕ) : ℤ) :=
        ⟨⟨(-b).toNat, by omega⟩, by simp; omega⟩
      rw [Finset.sum_eq_single l]
      · exact slicesIncl_slicesProj S (Nat.le_of_lt_succ l.2) hl hv
      · intro l' _ hl'
        have h1 := (isBimodHom_slicesProj S (Nat.le_of_lt_succ l'.2)).mem _ _ _ hv
        rw [powerTerm_piece_of_ne (fun h => hl' (Fin.ext (by omega))), Submodule.mem_bot] at h1
        rw [LinearMap.comp_apply, h1, map_zero]
      · exact fun h => absurd (Finset.mem_univ l) h
  simpa using LinearMap.congr_fun h v

/-- A complex with a presentation as the minimal complex is the sum of its terms. -/
def slicesEquiv : M.carrier ≃ₗ[k] ((l : Fin (m + 1)) → (powerTerm k l).carrier) :=
  LinearEquiv.ofLinearMap (LinearMap.pi fun l : Fin (m + 1) => slicesProj S l)
    (∑ l : Fin (m + 1), slicesIncl S l ∘ₗ LinearMap.proj l) (by
      refine LinearMap.ext fun v => funext fun l => ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply, map_sum,
        LinearMap.proj_apply, LinearMap.id_apply]
      rw [Finset.sum_eq_single l]
      · exact slicesProj_slicesIncl S (Nat.le_of_lt_succ l.2) _
      · exact fun l' _ hl' => slicesProj_slicesIncl_of_ne S (Nat.le_of_lt_succ l.2)
          (Nat.le_of_lt_succ l'.2) (fun h => hl' (Fin.ext h.symm)) _
      · exact fun h => absurd (Finset.mem_univ l) h)
    (LinearMap.ext fun v => by simpa using sum_slicesIncl_slicesProj S v)

/-- The components of the differential of a complex with a presentation. -/
theorem slicesProj_d (v : M.carrier) (l : ℕ) (hl : l ≤ m) : slicesProj S l (M.d v) =
    if l < m then powerMap k l (slicesProj S (l + 1) v) else 0 := by
  have h0 : slicesProj S l (M.d v) = ∑ j : Fin m,
      slicesProj S l (slicesIncl S j (powerMap k j (slicesProj S (j + 1) v))) := by
    conv_lhs => rw [← sum_slicesIncl_slicesProj S v, map_sum, map_sum, Fin.sum_univ_succ]
    refine (congrArg₂ (· + ·) ((congrArg _ (d_slicesIncl_zero S _)).trans (map_zero _))
      (Finset.sum_congr rfl fun j _ => congrArg _ (d_slicesIncl_succ S j.2 _))).trans (zero_add _)
  rw [h0]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨l, h⟩ : Fin m)]
    · exact slicesProj_slicesIncl S hl _
    · exact fun j _ hj => slicesProj_slicesIncl_of_ne S hl j.2.le
        (fun h' => hj (Fin.ext h'.symm)) _
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · exact Finset.sum_eq_zero fun j _ => slicesProj_slicesIncl_of_ne S hl j.2.le (by omega) _

/-- A complex with a presentation as the minimal complex is isomorphic to it, by an isomorphism of
complexes of graded bimodules. -/
def slicesHtpyData : HtpyData M (twoStrandPower k m) :=
  HtpyData.ofEquiv' (slicesEquiv S)
    { xl := fun i v => funext fun l =>
        (isBimodHom_slicesProj S (Nat.le_of_lt_succ l.2)).xl i v
      xr := fun i v => funext fun l =>
        (isBimodHom_slicesProj S (Nat.le_of_lt_succ l.2)).xr i v
      mem := fun p q v hv l _ =>
        (isBimodHom_slicesProj S (Nat.le_of_lt_succ l.2)).mem p q v hv } fun v =>
    funext fun l => (slicesProj_d S v l (Nat.le_of_lt_succ l.2)).trans
      (sequenceComplex_d_apply (powerTerm k) (powerMap k) (isHom_powerMap k)
        (powerMap_comp_powerMap k) m (slicesEquiv S v) l).symm

/-- The Rouquier complex of the braid `σ^m` on two strands is homotopy equivalent to the minimal
complex. -/
theorem htpyEquiv_twoStrandPower (m : ℕ) :
    HtpyEquiv (rouquierHM k 2 (List.replicate m (0, true))) (twoStrandPower k m) := by
  cases m with
  | zero => exact ⟨slicesHtpyData Slices.regular⟩
  | succ m =>
    exact (rouquierHM_replicate_htpyEquiv k 2 0 m).trans ⟨slicesHtpyData (towerSlices k m).slices⟩

end Published3.TwoStrandPower
