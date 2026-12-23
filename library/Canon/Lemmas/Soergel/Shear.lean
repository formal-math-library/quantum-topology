import Canon.Lemmas.Soergel.KoszulLast
import Canon.Lemmas.Soergel.KoszulRetract

/-!
# A change of basis in the Koszul complex

The Koszul complex of a complex `M` of graded bimodules over the polynomial ring is built from
the operators `θ_i : m ↦ x_i m - m x_i`, and up to isomorphism it only depends on their linear
span. This file carries this out for the last two variables `x`, `y`: the complex
`M.shear`, in which the left multiplication by `x` is replaced by `m ↦ x m + (y m - m y)`, has
the operators `θ_x + θ_y` and `θ_y` in place of `θ_x` and `θ_y`, and its triply graded
homology is that of `M` (`Soergel.HHH.nonempty_linearEquiv_shear`).

The isomorphism of the Koszul complexes is `Soergel.BimoduleComplex.shearFamily`: in terms of
alternating forms, the substitution `e_y ↦ e_y + e_x` of the basis vectors.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

section Families

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The substitution `e_y ↦ e_y + e_x` on the families indexed by the sets of `n + 2` variables,
where `x`, `y` are the last two variables: the value at a set that contains `x` and not `y` is
increased by the value at the set with `y` in place of `x`. -/
def shearFamily (k : Type) [CommRing k] {n : ℕ} (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin (n + 2)) → V) →ₗ[k] (Finset (Fin (n + 2)) → V) :=
  LinearMap.id + inRest k V ∘ₗ inLast k V ∘ₗ restrictFamily k V (Fin.last n) ∘ₗ restrictLast k V

/-- The substitution `e_y ↦ e_y - e_x` on the families indexed by the sets of `n + 2` variables,
inverse to `shearFamily`. -/
def unshearFamily (k : Type) [CommRing k] {n : ℕ} (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin (n + 2)) → V) →ₗ[k] (Finset (Fin (n + 2)) → V) :=
  LinearMap.id - inRest k V ∘ₗ inLast k V ∘ₗ restrictFamily k V (Fin.last n) ∘ₗ restrictLast k V

/-- The values of `shearFamily φ` on the sets that do not contain the last variable. -/
theorem restrictFamily_shearFamily (φ : Finset (Fin (n + 2)) → V) :
    restrictFamily k V (Fin.last (n + 1)) (shearFamily k V φ) =
      restrictFamily k V (Fin.last (n + 1)) φ +
        inLast k V (restrictFamily k V (Fin.last n) (restrictLast k V φ)) := by
  rw [shearFamily, LinearMap.add_apply, map_add, LinearMap.id_apply, LinearMap.comp_apply,
    restrictFamily_inRest]
  rfl

/-- The values of `shearFamily φ` on the sets that contain the last variable are those
of `φ`. -/
theorem restrictLast_shearFamily (φ : Finset (Fin (n + 2)) → V) :
    restrictLast k V (shearFamily k V φ) = restrictLast k V φ := by
  rw [shearFamily, LinearMap.add_apply, map_add, LinearMap.id_apply, LinearMap.comp_apply,
    restrictLast_inRest, add_zero]

/-- The values of `unshearFamily φ` on the sets that do not contain the last variable. -/
theorem restrictFamily_unshearFamily (φ : Finset (Fin (n + 2)) → V) :
    restrictFamily k V (Fin.last (n + 1)) (unshearFamily k V φ) =
      restrictFamily k V (Fin.last (n + 1)) φ -
        inLast k V (restrictFamily k V (Fin.last n) (restrictLast k V φ)) := by
  rw [unshearFamily, LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.comp_apply,
    restrictFamily_inRest]
  rfl

/-- The values of `unshearFamily φ` on the sets that contain the last variable are those
of `φ`. -/
theorem restrictLast_unshearFamily (φ : Finset (Fin (n + 2)) → V) :
    restrictLast k V (unshearFamily k V φ) = restrictLast k V φ := by
  rw [unshearFamily, LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.comp_apply,
    restrictLast_inRest, sub_zero]

/-- `shearFamily` is a left inverse of `unshearFamily`. -/
theorem shearFamily_unshearFamily (φ : Finset (Fin (n + 2)) → V) :
    shearFamily k V (unshearFamily k V φ) = φ := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_shearFamily, restrictFamily_unshearFamily, restrictLast_unshearFamily,
      sub_add_cancel]
  · rw [restrictLast_shearFamily, restrictLast_unshearFamily]

/-- `unshearFamily` is a left inverse of `shearFamily`. -/
theorem unshearFamily_shearFamily (φ : Finset (Fin (n + 2)) → V) :
    unshearFamily k V (shearFamily k V φ) = φ := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_unshearFamily, restrictFamily_shearFamily, restrictLast_shearFamily,
      add_sub_cancel_right]
  · rw [restrictLast_unshearFamily, restrictLast_shearFamily]

/-- `shearFamily` commutes with the maps applied to the values of the families. -/
theorem shearFamily_compLeft (g : V →ₗ[k] W) (φ : Finset (Fin (n + 2)) → V) :
    shearFamily k W (LinearMap.compLeft g (Finset (Fin (n + 2))) φ) =
      LinearMap.compLeft g (Finset (Fin (n + 2))) (shearFamily k V φ) := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_shearFamily, restrictFamily_compLeft, restrictFamily_compLeft,
      restrictFamily_shearFamily, map_add, restrictLast_compLeft, restrictFamily_compLeft,
      inLast_compLeft]
  · rw [restrictLast_shearFamily, restrictLast_compLeft, restrictLast_compLeft,
      restrictLast_shearFamily]

/-- `unshearFamily` commutes with the maps applied to the values of the families. -/
theorem unshearFamily_compLeft (g : V →ₗ[k] W) (φ : Finset (Fin (n + 2)) → V) :
    unshearFamily k W (LinearMap.compLeft g (Finset (Fin (n + 2))) φ) =
      LinearMap.compLeft g (Finset (Fin (n + 2))) (unshearFamily k V φ) := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_unshearFamily, restrictFamily_compLeft, restrictFamily_compLeft,
      restrictFamily_unshearFamily, map_sub, restrictLast_compLeft, restrictFamily_compLeft,
      inLast_compLeft]
  · rw [restrictLast_unshearFamily, restrictLast_compLeft, restrictLast_compLeft,
      restrictLast_unshearFamily]

end Families

variable (M : BimoduleComplex k (n + 2))

/-- The operator `m ↦ x_i m - m x_i` commutes with the left multiplications. -/
theorem theta_commute_xl (i j : Fin n) (M : BimoduleComplex k n) :
    Commute (M.theta i) (M.xl j) :=
  Commute.sub_left (M.xl_comm i j) (M.xl_xr_comm j i).symm

/-- The operator `m ↦ x_i m - m x_i` commutes with the right multiplications. -/
theorem theta_commute_xr (i j : Fin n) (M : BimoduleComplex k n) :
    Commute (M.theta i) (M.xr j) :=
  Commute.sub_left (M.xl_xr_comm i j) (M.xr_comm i j)

/-- The complex `M` over `n + 2` variables, with the left multiplication by the second to last
variable `x` replaced by `m ↦ x m + (y m - m y)`, where `y` is the last variable. Its operators
`m ↦ x_i m - m x_i` are those of `M`, except that of `x`, to which that of `y` is added. -/
abbrev shear : BimoduleComplex k (n + 2) where
  carrier := M.carrier
  xl p := M.xl p + (if p = (Fin.last n).castSucc then (1 : k) else 0) • M.theta (Fin.last (n + 1))
  xr := M.xr
  xl_comm p q := by
    have h : Commute
        (M.xl p + (if p = (Fin.last n).castSucc then (1 : k) else 0) • M.theta (Fin.last (n + 1)))
        (M.xl q + (if q = (Fin.last n).castSucc then (1 : k) else 0) •
          M.theta (Fin.last (n + 1))) := by
      refine Commute.add_left (Commute.add_right (M.xl_comm p q) ?_) (Commute.add_right ?_ ?_)
      · exact ((theta_commute_xl _ p M).symm).smul_right _
      · exact (theta_commute_xl _ q M).smul_left _
      · exact ((Commute.refl _).smul_right _).smul_left _
    exact h
  xr_comm := M.xr_comm
  xl_xr_comm p q := by
    have h : Commute
        (M.xl p + (if p = (Fin.last n).castSucc then (1 : k) else 0) • M.theta (Fin.last (n + 1)))
        (M.xr q) :=
      Commute.add_left (M.xl_xr_comm p q) ((theta_commute_xr _ q M).smul_left _)
    exact h
  piece := M.piece
  isInternal := M.isInternal
  xl_mem p a b m hm := by
    rw [LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (M.xl_mem p a b m hm) (Submodule.smul_mem _ _ (M.theta_mem _ hm))
  xr_mem := M.xr_mem
  d := M.d
  d_xl p := by
    ext m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, M.d_xl_apply, theta_apply,
      theta_apply, map_sub, M.d_xl_apply, M.d_xr_apply]
  d_xr := M.d_xr
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d


/-- The operators `m ↦ x_i m - m x_i` of `M.shear`. -/
theorem shear_theta (p : Fin (n + 2)) :
    M.shear.theta p = M.theta p +
      (if p = (Fin.last n).castSucc then (1 : k) else 0) • M.theta (Fin.last (n + 1)) :=
  add_sub_right_comm _ _ _

/-- The operator `m ↦ y m - m y` of the last variable is the same on `M.shear` and on `M`. -/
theorem shear_theta_last : M.shear.theta (Fin.last (n + 1)) = M.theta (Fin.last (n + 1)) := by
  rw [shear_theta, if_neg (Fin.castSucc_lt_last _).ne', zero_smul, add_zero]

/-- The first variables of a set of `n + 1` variables, as a set of `n + 1` variables: the set
without the last variable. -/
theorem map_filter_succAbove_last (J : Finset (Fin (n + 1))) :
    (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ J).map (Fin.last n).succAboveEmb =
      J.erase (Fin.last n) := by
  have h1 := map_filter_succAbove (Fin.last n) (Finset.notMem_erase (Fin.last n) J)
  have h2 : (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ J.erase (Fin.last n)) =
      Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ J := by
    ext i
    simp
  rw [h2] at h1
  exact h1

/-- The Koszul differential of the first `n + 1` variables of `M.shear`: that of `M`, plus the
operator `m ↦ y m - m y` of the last variable `y` from the sets that do not contain the second
to last variable `x` to the sets that contain it, with the sign `(-1) ^ |J|`. -/
theorem shear_koszulDInit (c : Finset (Fin (n + 1)) → M.carrier) :
    M.shear.koszulDInit c = M.koszulDInit c +
      inLast k M.carrier (signFamily k M.carrier
        (LinearMap.compLeft (M.theta (Fin.last (n + 1))) (Finset (Fin n))
          (restrictFamily k M.carrier (Fin.last n) c))) := by
  funext J
  have h1 : M.shear.koszulDInit c J = ∑ i ∈ J, koszulSign J i •
      M.shear.theta ((Fin.last (n + 1)).succAbove i) (c (J.erase i)) :=
    koszulD_apply (M.shear.restrictVariables (Fin.last (n + 1)).succAbove) c J
  have h2 : M.koszulDInit c J = ∑ i ∈ J, koszulSign J i •
      M.theta ((Fin.last (n + 1)).succAbove i) (c (J.erase i)) :=
    koszulD_apply (M.restrictVariables (Fin.last (n + 1)).succAbove) c J
  have h3 : ∀ i ∈ J, koszulSign J i •
      M.shear.theta ((Fin.last (n + 1)).succAbove i) (c (J.erase i)) =
      koszulSign J i • M.theta ((Fin.last (n + 1)).succAbove i) (c (J.erase i)) +
        if i = Fin.last n then
          koszulSign J (Fin.last n) • M.theta (Fin.last (n + 1)) (c (J.erase (Fin.last n)))
        else 0 := by
    intro i _
    rw [shear_theta, LinearMap.add_apply, smul_add, LinearMap.smul_apply, Fin.succAbove_last]
    congr 1
    by_cases hi : i = Fin.last n
    · subst hi
      rw [if_pos rfl, if_pos rfl, one_smul]
    · rw [if_neg hi, if_neg (fun h => hi (Fin.castSucc_injective _ h)), zero_smul, smul_zero]
  rw [h1, Finset.sum_congr rfl h3, Finset.sum_add_distrib, ← h2, Pi.add_apply,
    Finset.sum_ite_eq' J (Fin.last n)]
  congr 1
  by_cases hJ : Fin.last n ∈ J
  · rw [if_pos hJ, inLast_apply_of_mem hJ, signFamily_apply, LinearMap.compLeft_apply,
      Function.comp_apply, restrictFamily_apply, map_filter_succAbove_last, koszulSign_last,
      ← map_filter_succAbove_last, Finset.card_map]
  · rw [if_neg hJ, inLast_apply_of_notMem hJ]


/-- The substitution `e_y ↦ e_y + e_x` intertwines the Koszul differential of `M` with that of
`M.shear`. -/
theorem shear_koszulD_shearFamily (φ : Finset (Fin (n + 2)) → M.carrier) :
    M.shear.koszulD (shearFamily k M.carrier φ) = shearFamily k M.carrier (M.koszulD φ) := by
  have hin : ∀ c : Finset (Fin n) → M.carrier, M.koszulDInit (inLast k M.carrier c) =
      inLast k M.carrier ((M.restrictVariables (Fin.last (n + 1)).succAbove).koszulDInit c) :=
    fun c => koszulD_inLast (M.restrictVariables (Fin.last (n + 1)).succAbove) c
  have hres : ∀ c : Finset (Fin (n + 1)) → M.carrier,
      restrictFamily k M.carrier (Fin.last n) (M.koszulDInit c) =
        (M.restrictVariables (Fin.last (n + 1)).succAbove).koszulDInit
          (restrictFamily k M.carrier (Fin.last n) c) :=
    fun c => restrictFamily_last_koszulD (M.restrictVariables (Fin.last (n + 1)).succAbove) c
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_last_koszulD M.shear, restrictFamily_shearFamily,
      restrictFamily_shearFamily, shear_koszulDInit, restrictFamily_last_koszulD M,
      restrictLast_koszulD M]
    simp only [map_add, restrictFamily_inLast, add_zero, hin, hres,
      restrictFamily_signFamily, restrictFamily_compLeft, add_assoc]
    exact congrArg _ (map_add (inLast k M.carrier) _ _).symm
  · rw [restrictLast_koszulD M.shear, restrictLast_shearFamily, restrictLast_shearFamily,
      restrictFamily_shearFamily, shear_koszulDInit, shear_theta_last, restrictLast_koszulD M]
    simp only [map_add, ← inLast_compLeft, signFamily_inLast]
    abel

/-- The substitution `e_y ↦ e_y - e_x` intertwines the Koszul differential of `M.shear` with
that of `M`. -/
theorem koszulD_unshearFamily (φ : Finset (Fin (n + 2)) → M.carrier) :
    M.koszulD (unshearFamily k M.carrier φ) = unshearFamily k M.carrier (M.shear.koszulD φ) := by
  have h := shear_koszulD_shearFamily M (unshearFamily k M.carrier φ)
  rw [shearFamily_unshearFamily] at h
  rw [h, unshearFamily_shearFamily]

/-- The family `φ ↦ φ(J ∖ x ∪ y)` on the sets `J` that contain `x` and not `y` maps the Koszul
cochains of a tridegree to Koszul cochains of the same tridegree. -/
theorem inRest_inLast_mem_hochschildCochain {a j b : ℤ} {φ : Finset (Fin (n + 2)) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a j b) :
    inRest k M.carrier (inLast k M.carrier (restrictFamily k M.carrier (Fin.last n)
      (restrictLast k M.carrier φ))) ∈ M.hochschildCochain a j b :=
  inRest_mem_hochschildCochain M
    (inLast_mem_hochschildCochain (M.restrictVariables (Fin.last (n + 1)).succAbove)
      (restrictFamily_mem_hochschildCochain (M.restrictVariables (Fin.last (n + 1)).succAbove)
        (Fin.last n) (a + 2) (j - 1) b _ (restrictLast_mem_hochschildCochain M hφ)))

/-- The substitution `e_y ↦ e_y + e_x` preserves the tridegree of the Koszul cochains. -/
theorem shearFamily_mem_hochschildCochain {a j b : ℤ} {φ : Finset (Fin (n + 2)) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a j b) :
    shearFamily k M.carrier φ ∈ M.shear.hochschildCochain a j b :=
  add_mem hφ (inRest_inLast_mem_hochschildCochain M hφ)

/-- The substitution `e_y ↦ e_y - e_x` preserves the tridegree of the Koszul cochains. -/
theorem unshearFamily_mem_hochschildCochain {a j b : ℤ} {φ : Finset (Fin (n + 2)) → M.carrier}
    (hφ : φ ∈ M.shear.hochschildCochain a j b) :
    unshearFamily k M.carrier φ ∈ M.hochschildCochain a j b :=
  sub_mem hφ (inRest_inLast_mem_hochschildCochain M hφ)

end BimoduleComplex

/-- The triply graded homology does not change when the operator `m ↦ y m - m y` of the last
variable is added to that of the second to last variable. -/
theorem HHH.nonempty_linearEquiv_shear (M : BimoduleComplex k (n + 2)) (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] HHH M.shear a j b) := by
  refine HHH.nonempty_linearEquiv_of_retract M M.shear a a j j (shearFamily k M.carrier)
    (unshearFamily k M.carrier) 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b
  · exact fun b φ hφ => shearFamily_mem_hochschildCochain M hφ
  · exact fun b φ hφ => shearFamily_mem_hochschildCochain M hφ
  · exact fun b φ hφ => unshearFamily_mem_hochschildCochain M hφ
  · exact fun b φ hφ => unshearFamily_mem_hochschildCochain M hφ
  · exact fun b φ _ => zero_mem _
  · exact fun b φ _ => zero_mem _
  · exact fun φ => (shear_koszulD_shearFamily M φ).symm
  · exact fun φ => (koszulD_unshearFamily M φ).symm
  · intro φ
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · intro b φ _
    have h0 : shearFamily k M.carrier (LinearMap.compLeft M.d (Finset (Fin (n + 2))) φ) -
        LinearMap.compLeft M.shear.d (Finset (Fin (n + 2))) (shearFamily k M.carrier φ) = 0 :=
      sub_eq_zero.mpr (shearFamily_compLeft M.d φ)
    rw [h0]
    exact zero_mem _
  · intro b φ _
    have h0 : unshearFamily k M.carrier
          (LinearMap.compLeft M.shear.d (Finset (Fin (n + 2))) φ) -
        LinearMap.compLeft M.d (Finset (Fin (n + 2))) (unshearFamily k M.carrier φ) = 0 :=
      sub_eq_zero.mpr (unshearFamily_compLeft M.d φ)
    rw [h0]
    exact zero_mem _
  · intro b φ _
    have h0 : shearFamily k M.carrier (unshearFamily k M.carrier φ) - φ = 0 :=
      sub_eq_zero.mpr (shearFamily_unshearFamily φ)
    rw [h0]
    exact zero_mem _
  · intro b φ _
    have h0 : φ - unshearFamily k M.carrier (shearFamily k M.carrier φ) -
        (LinearMap.compLeft M.d (Finset (Fin (n + 2)))
            ((0 : (Finset (Fin (n + 2)) → M.carrier) →ₗ[k] Finset (Fin (n + 2)) → M.carrier) φ) +
          (0 : (Finset (Fin (n + 2)) → M.carrier) →ₗ[k] Finset (Fin (n + 2)) → M.carrier)
            (LinearMap.compLeft M.d (Finset (Fin (n + 2))) φ)) = 0 := by
      rw [unshearFamily_shearFamily, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
        add_zero, sub_self, sub_zero]
    rw [h0]
    exact zero_mem _

end Soergel
