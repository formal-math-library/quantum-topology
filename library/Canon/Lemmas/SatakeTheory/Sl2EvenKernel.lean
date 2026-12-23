import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The kernel of the raising operator in an even representation

For an `sl₂`-triple `(h, e, f)` acting on a finite-dimensional space in characteristic zero, the
operator `e` maps the eigenspace `a` of `h` onto the eigenspace `a + 2` for a natural number `a`:
`e ∘ f` is injective there, by the value of the Casimir on a highest vector.  So when the
eigenvalues of `h` are even, the kernel of `e` lies in the non-negative eigenspaces and has the
dimension of the zero eigenspace.

## Main results

* `SatakeTheory.Sl2.exists_lie_e_eq`: the surjectivity.
* `SatakeTheory.Sl2.ker_toEnd_e_le`: the kernel has no negative eigenvalue.
* `SatakeTheory.Sl2.finrank_ker_toEnd_e`: its dimension.
-/

open LieModule Module Module.End

namespace SatakeTheory.Sl2

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {h e f : L}

omit [CharZero K] [FiniteDimensional K M] in
/-- The vector `e` shifts an eigenvalue of `h` up by two. -/
theorem lie_e_mem_eigenspace (t : IsSl2Triple h e f) {μ : K} {m : M}
    (hm : m ∈ (toEnd K L M h).eigenspace μ) : ⁅e, m⁆ ∈ (toEnd K L M h).eigenspace (μ + 2) := by
  rw [mem_eigenspace_iff, toEnd_apply_apply] at hm ⊢
  rw [leibniz_lie, t.lie_h_e_smul K, smul_lie, hm, lie_smul, ← add_smul, add_comm]

omit [CharZero K] [FiniteDimensional K M] in
/-- The vector `f` shifts an eigenvalue of `h` down by two. -/
theorem lie_f_mem_eigenspace (t : IsSl2Triple h e f) {μ : K} {m : M}
    (hm : m ∈ (toEnd K L M h).eigenspace (μ + 2)) : ⁅f, m⁆ ∈ (toEnd K L M h).eigenspace μ := by
  rw [mem_eigenspace_iff, toEnd_apply_apply] at hm ⊢
  rw [leibniz_lie, t.lie_lie_smul_f K, neg_lie, smul_lie, hm, lie_smul, ← sub_eq_neg_add,
    ← sub_smul, add_sub_cancel_right]

/-- `e ∘ f` does not kill a non-zero eigenvector of `h` with eigenvalue `a + 2`, `a` natural. -/
theorem lie_e_lie_f_ne_zero (t : IsSl2Triple h e f) {m : M} (hm0 : m ≠ 0) {a : ℕ}
    (hm : ⁅h, m⁆ = ((a : K) + 2) • m) : ⁅e, ⁅f, m⁆⁆ ≠ 0 := by
  intro h0
  obtain ⟨p, hp⟩ := t.exists_hasPrimitiveVectorWith_of_lie_h (R := K) hm0 hm
  have hcomm : ∀ q : ℕ, ⁅e, ⁅f, (toEnd K L M e ^ q) m⁆⁆ =
      (-((q : K) * ((a : K) + 2) + q * (q - 1))) • (toEnd K L M e ^ q) m := by
    intro q
    induction q with
    | zero => simp [h0]
    | succ q ih =>
      have hq := t.lie_h_pow_toEnd_e (R := K) hm q
      rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
      have hfe : ⁅f, ⁅e, (toEnd K L M e ^ q) m⁆⁆ =
          ⁅e, ⁅f, (toEnd K L M e ^ q) m⁆⁆ - ((a : K) + 2 + 2 * q) • (toEnd K L M e ^ q) m := by
        rw [eq_sub_iff_add_eq, ← hq, ← t.lie_e_f, lie_lie, add_sub_cancel]
      rw [hfe, ih, lie_sub, lie_smul, lie_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  have hq := hcomm p
  rw [leibniz_lie, t.lie_e_f, hp.lie_h, hp.lie_e, lie_zero, add_zero] at hq
  have h1 : ((a : K) + 2 + 2 * p) = -(p * ((a : K) + 2) + p * (p - 1)) :=
    smul_left_injective K hp.ne_zero hq
  have h2 : (((p + 1) * (a + 2 + p) : ℕ) : K) = ((0 : ℕ) : K) := by
    push_cast
    linear_combination h1
  exact absurd (Nat.cast_injective h2) (Nat.mul_ne_zero (by omega) (by omega))

/-- **`e` maps the eigenspace `a` onto the eigenspace `a + 2`**, `a` natural. -/
theorem exists_lie_e_eq (t : IsSl2Triple h e f) {a : ℕ} {w : M}
    (hw : w ∈ (toEnd K L M h).eigenspace ((a : K) + 2)) :
    ∃ v ∈ (toEnd K L M h).eigenspace (a : K), ⁅e, v⁆ = w := by
  let W := (toEnd K L M h).eigenspace ((a : K) + 2)
  have hmaps : ∀ x ∈ W, (toEnd K L M e * toEnd K L M f) x ∈ W := fun x hx => by
    rw [Module.End.mul_apply, toEnd_apply_apply, toEnd_apply_apply]
    exact lie_e_mem_eigenspace t (lie_f_mem_eigenspace t hx)
  have hinj : Function.Injective ((toEnd K L M e * toEnd K L M f).restrict hmaps) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by
      by_contra hx0
      exact lie_e_lie_f_ne_zero t (fun h => hx0 (Subtype.ext h))
        (mem_eigenspace_iff.1 x.2) (congrArg Subtype.val hx)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨w, hw⟩
  exact ⟨⁅f, (x : M)⁆, lie_f_mem_eigenspace t x.2, congrArg Subtype.val hx⟩

variable (t : IsSl2Triple h e f)
  (htop : ⨆ m : ℤ, (toEnd K L M h).eigenspace (((2 * m : ℤ) : K)) = ⊤)

include t htop in
/-- **The kernel of `e` lies in the non-negative eigenspaces.** -/
theorem ker_toEnd_e_le : LinearMap.ker (toEnd K L M e) ≤
    ⨆ m : ℕ, (toEnd K L M h).eigenspace (((2 * m : ℕ) : K)) := by
  set H := toEnd K L M h with hH
  have hinv : ∀ x ∈ LinearMap.ker (toEnd K L M e), H x ∈ LinearMap.ker (toEnd K L M e) := by
    intro x hx
    rw [LinearMap.mem_ker, toEnd_apply_apply] at hx ⊢
    rw [hH, toEnd_apply_apply, leibniz_lie, ← lie_skew, t.lie_h_e_smul K, hx, lie_zero, add_zero,
      neg_lie, smul_lie, hx, smul_zero, neg_zero]
  have htop' : ⨆ μ, H.genEigenspace μ 1 = ⊤ :=
    top_le_iff.1 (htop.ge.trans (iSup_le fun m => le_iSup (fun μ => H.eigenspace μ) _))
  rw [Submodule.eq_iSup_inf_genEigenspace 1 hinv htop']
  refine iSup_le fun μ x hx => ?_
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem _
  obtain ⟨hxe, hxh⟩ := hx
  have hxe' : ⁅e, x⁆ = 0 := LinearMap.mem_ker.1 hxe
  have hxh' : ⁅h, x⁆ = μ • x := mem_eigenspace_iff.1 hxh
  obtain ⟨b, hb⟩ := (⟨hx0, hxh', hxe'⟩ : t.HasPrimitiveVectorWith x μ).exists_nat
  by_cases hev : ∃ m : ℕ, b = 2 * m
  · obtain ⟨m, rfl⟩ := hev
    exact Submodule.mem_iSup_of_mem m (hb ▸ hxh)
  · exfalso
    have hne : ∀ m : ℤ, ((2 * m : ℤ) : K) ≠ μ := fun m heq => hev ⟨m.toNat, by
      have h1 : ((2 * m : ℤ) : K) = ((b : ℤ) : K) := by rw [heq, hb, Int.cast_natCast]
      have h2 : 2 * m = (b : ℤ) := Int.cast_injective h1
      omega⟩
    have hle : ⨆ m : ℤ, H.eigenspace (((2 * m : ℤ) : K)) ≤ ⨆ ν ≠ μ, H.eigenspace ν :=
      iSup_le fun m => le_biSup (fun ν => H.eigenspace ν) (hne m)
    have hdis := (H.eigenspaces_iSupIndep μ).mono_right hle
    rw [htop, disjoint_top] at hdis
    exact hx0 ((Submodule.mem_bot K).1 (hdis ▸ hxh))

include t htop in
/-- **The kernel of `e` has the dimension of the zero eigenspace of `h`.** -/
theorem finrank_ker_toEnd_e :
    finrank K (LinearMap.ker (toEnd K L M e)) = finrank K ((toEnd K L M h).eigenspace (0 : K)) := by
  set H := toEnd K L M h with hH
  set E := toEnd K L M e with hE
  let W : ℕ → Submodule K M := fun m => H.eigenspace (((2 * m : ℕ) : K))
  have hcast : ∀ m : ℕ, (((2 * m : ℕ) : K)) + 2 = (((2 * (m + 1) : ℕ) : K)) := fun m => by
    push_cast; ring
  have hstep : ∀ m, (W m).map E = W (m + 1) := fun m => by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => ?_) fun x hx => ?_
    · show ⁅e, x⁆ ∈ H.eigenspace _
      rw [← hcast]
      exact lie_e_mem_eigenspace t hx
    · obtain ⟨v, hv, hev⟩ := exists_lie_e_eq t (a := 2 * m) (w := x) (by rw [hcast]; exact hx)
      exact ⟨v, hv, hev⟩
  have hmap : (⨆ m, W m).map E = ⨆ m, W (m + 1) := by
    rw [Submodule.map_iSup]; exact iSup_congr hstep
  have hsplit : (⨆ m, W m) = W 0 ⊔ ⨆ m, W (m + 1) := (sup_iSup_nat_succ W).symm
  have hdis : Disjoint (W 0) (⨆ m, W (m + 1)) := by
    have hne : ∀ m : ℕ, ((2 * (m + 1) : ℕ) : K) ≠ ((2 * 0 : ℕ) : K) := fun m heq =>
      absurd (Nat.cast_injective heq) (by omega)
    exact (H.eigenspaces_iSupIndep _).mono_right
      (iSup_le fun m => le_biSup (fun ν => H.eigenspace ν) (hne m))
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.domRestrict (⨆ m, W m))
  rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict] at h1
  have h3 : finrank K (Submodule.comap (⨆ m, W m).subtype (LinearMap.ker E)) =
      finrank K (LinearMap.ker E) :=
    (Submodule.comapSubtypeEquivOfLe (ker_toEnd_e_le t htop)).finrank_eq
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (W 0) (⨆ m, W (m + 1))
  rw [hdis.eq_bot, finrank_bot, add_zero, ← hsplit] at h2
  have h0 : W 0 = H.eigenspace 0 := by simp [W]
  rw [← h0]
  omega

end SatakeTheory.Sl2
