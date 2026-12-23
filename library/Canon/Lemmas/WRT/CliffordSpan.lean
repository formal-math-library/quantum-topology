/-
The operators of links on the space of the torus give all endomorphisms at every level of SU(2).
-/
import Canon.Lemmas.Export.TQFT.CliffordTorus
import Canon.Lemmas.WRT.EmptyVector

/-!
# All endomorphisms of the space of the Clifford torus

Let `K` be a field and `A` a primitive `4r`-th root of unity, `r ≥ 2`.  On the space of a splitting
along the Clifford torus the meridian separates the colours `0, …, r - 2` by its eigenvalues and
the longitude moves each colour to its neighbours, so the operators of framed links of the
thickened torus span the endomorphisms of the space.

## Main results

* `WRT.Clifford.exists_splitting`: the splitting along the Clifford torus.
* `WRT.Clifford.span_range_skeinOperator_eq_top`: the operators of links span all endomorphisms.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial Skein Set

namespace WRT.Clifford

open Export.CliffordTorus

/-- There is a splitting with the first solid torus and the collar of the Clifford torus. -/
theorem exists_splitting :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = lower ∧ s.bicollar = bicollar := by
  obtain ⟨oN, hoN⟩ := exists_preserves_bicollar Surface.torusOrientation
  exact ⟨HeegaardSplitting.ofIsHeegaardSplitting oN lower upper bicollar isHeegaardSplitting
    isLocalDiffeomorph_bicollar injective_bicollar hoN image_bicollar_zero
    (fun p t ht => (bicollar_mem_lower_iff (p, t)).2 ht)
    (fun p t ht => (bicollar_mem_upper_iff (p, t)).2 ht), rfl, rfl⟩

/-- A subalgebra of the endomorphisms of a space spanned by eigenvectors `c i` of its member `M` with
distinct eigenvalues, which also holds an `N` moving each `c k` to the sum of its neighbours, is
the whole algebra. -/
theorem forall_mem_of_path {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (S : Subalgebra K (Module.End K V)) (c : Fin n → V) (hc : Submodule.span K (range c) = ⊤)
    {M N : Module.End K V} (hM : M ∈ S) (hN : N ∈ S) {ev : Fin n → K}
    (hev : Function.Injective ev) (hMc : ∀ i, M (c i) = ev i • c i)
    (hNc : ∀ k : Fin n, ∃ u : Fin n → K, (∀ l : Fin n, ((l : ℕ) = (k : ℕ) + 1 ∨ (l : ℕ) + 1 = (k : ℕ)) → u l = 1) ∧
      N (c k) = ∑ l, u l • c l)
    (T : Module.End K V) : T ∈ S := by
  set E : Fin n → Module.End K V := fun i => aeval M (Lagrange.basis Finset.univ ev i) with hE
  have hEc : ∀ i j, E i (c j) = if i = j then c j else 0 := fun i j => by
    rw [hE, Module.End.aeval_apply_of_mem_apply_eq_smul (hMc j)]
    split_ifs with h
    · rw [h, Lagrange.eval_basis_self hev.injOn (Finset.mem_univ _), one_smul]
    · rw [Lagrange.eval_basis_of_ne h (Finset.mem_univ _), zero_smul]
  have hES : ∀ i, E i ∈ S := fun i =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hM) (Polynomial.aeval_mem_adjoin_singleton K M)
  have hnext : ∀ k l : Fin n, ((l : ℕ) = k + 1 ∨ (l : ℕ) + 1 = k) → E l (N (c k)) = c l := by
    intro k l h
    obtain ⟨u, hu, hNk⟩ := hNc k
    rw [hNk, map_sum, Finset.sum_eq_single l]
    · rw [map_smul, hEc, if_pos rfl, hu l h, one_smul]
    · intro j _ hj
      rw [map_smul, hEc, if_neg hj.symm, smul_zero]
    · intro hl
      exact absurd (Finset.mem_univ _) hl
  have hmove : ∀ i j, ∃ X ∈ S, X (c j) = c i := by
    intro i j
    induction hd : Nat.dist i j generalizing j with
    | zero =>
      exact ⟨1, S.one_mem, by rw [show i = j from Fin.ext (Nat.eq_of_dist_eq_zero hd)]; rfl⟩
    | succ d ih =>
      obtain ⟨j', hj', hd'⟩ : ∃ j' : Fin n, ((j' : ℕ) = j + 1 ∨ (j' : ℕ) + 1 = j) ∧
          Nat.dist i j' = d := by
        simp only [Nat.dist] at hd ⊢
        by_cases h : (j : ℕ) < i
        · exact ⟨⟨(j : ℕ) + 1, by omega⟩, Or.inl rfl, by simp only; omega⟩
        · exact ⟨⟨(j : ℕ) - 1, by omega⟩, Or.inr (by simp only; omega), by simp only; omega⟩
      obtain ⟨X, hX, hXc⟩ := ih j' hd'
      exact ⟨X * (E j' * N), S.mul_mem hX (S.mul_mem (hES _) hN), by
        rw [Module.End.mul_apply, Module.End.mul_apply, hnext j j' hj', hXc]⟩
  choose X hXS hXc using hmove
  have hT : ∀ j, ∃ a : Fin n → K, T (c j) = ∑ i, a i • c i := fun j => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hc ▸ Submodule.mem_top : T (c j) ∈ Submodule.span K (range c))
    exact ⟨a, ha.symm⟩
  choose a ha using hT
  rw [show T = ∑ j, (∑ i, a j i • X i j) * E j from LinearMap.ext_on_range hc fun k => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single k]
    · rw [Module.End.mul_apply, hEc, if_pos rfl, LinearMap.sum_apply, ha]
      simp [hXc]
    · intro j _ h
      rw [Module.End.mul_apply, hEc, if_neg h, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h]
  exact S.sum_mem fun j _ =>
    S.mul_mem (S.sum_mem fun i _ => S.smul_mem (hXS i j) _) (hES j)

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}
  (s : HeegaardSplitting Surface.torusOrientation 1)
  (hl : s.lower = lower) (hb : s.bicollar = bicollar)
  (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : K) (4 * r))

include hA in
/-- The eigenvalues of the meridian on the colours below `r - 1` differ. -/
theorem meridianValue_injective {i j : ℕ} (hi : i + 1 < r) (hj : j + 1 < r)
    (h : ((A ^ (2 * ((i : ℤ) + 1)) : Kˣ) : K) + ((A ^ (-(2 * ((i : ℤ) + 1))) : Kˣ) : K) =
      ((A ^ (2 * ((j : ℤ) + 1)) : Kˣ) : K) + ((A ^ (-(2 * ((j : ℤ) + 1))) : Kˣ) : K)) :
    i = j := by
  set x := A ^ (2 * ((i : ℤ) + 1)) with hx
  set y := A ^ (2 * ((j : ℤ) + 1)) with hy
  rw [zpow_neg, zpow_neg, ← hx, ← hy] at h
  have hx1 : (x : K) * ((x⁻¹ : Kˣ) : K) = 1 := Units.mul_inv x
  have hy1 : (y : K) * ((y⁻¹ : Kˣ) : K) = 1 := Units.mul_inv y
  have h0 : ((x : K) - y) * ((x : K) * y - 1) = 0 := by
    linear_combination ((x : K) * y) * h - (y : K) * hx1 + (x : K) * hy1
  have hU := IsPrimitiveRoot.coe_units_iff.1 hA
  rcases mul_eq_zero.1 h0 with e | e <;>
    [have hd := (Units.ext (sub_eq_zero.1 e) : x = y);
     have hd := (Units.ext (by simpa using sub_eq_zero.1 e) : x * y = 1)]
  · rw [hx, hy, ← mul_inv_eq_one, ← zpow_neg, ← zpow_add, hU.zpow_eq_one_iff_dvd] at hd
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  · rw [hx, hy, ← zpow_add, hU.zpow_eq_one_iff_dvd] at hd
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega

include hl hb hr hA in
/-- **The operators of framed links span all endomorphisms** of the space of the Clifford torus at
a primitive `4r`-th root of unity, `r ≥ 2`. -/
theorem span_range_skeinOperator_eq_top :
    Submodule.span K (range fun L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((Circle × Circle) × ℝ) =>
      skeinOperator s K A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) K A L)) =
      ⊤ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  have hsum : ∀ n : ℤ, -1 ≤ n → n ≤ (r : ℤ) - 1 →
      ∑ l : Fin (r - 1), (if ((l : ℕ) : ℤ) = n then (1 : K) else 0) • colour s A ((l : ℕ) : ℤ) =
        colour s A n := by
    intro n h1 h2
    by_cases h : ∃ l : Fin (r - 1), ((l : ℕ) : ℤ) = n
    · obtain ⟨l, rfl⟩ := h
      simp [Fin.val_inj]
    · rw [Finset.sum_eq_zero fun l _ => by rw [if_neg fun e => h ⟨l, e⟩, zero_smul]]
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact (colour_neg_one s).symm
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact (colour_eq_zero s hl hb hr hA).symm
      · exact absurd ⟨⟨n.toNat, by omega⟩, by simp only; omega⟩ h
  refine eq_top_iff.2 fun T _ => ?_
  obtain ⟨x, rfl⟩ := forall_mem_of_path ρ.range _ (span_colour_eq_top s hl hb hr hA)
    (M := ρ (curveClass Surface.torusOrientation K A (torusCurve 0 1)))
    (N := ρ (curveClass Surface.torusOrientation K A (torusCurve 1 0)))
    ⟨_, rfl⟩ ⟨_, rfl⟩
    (ev := fun i => -(((A ^ (2 * (((i : ℕ) : ℤ) + 1)) : Kˣ) : K) +
      ((A ^ (-(2 * (((i : ℕ) : ℤ) + 1))) : Kˣ) : K)))
    (fun i j h => Fin.ext (meridianValue_injective hA (by omega) (by omega) (neg_injective h)))
    (fun i => by rw [hρ]; exact meridian_colour s hl hb _)
    (fun k => ⟨fun l => (if ((l : ℕ) : ℤ) = (k : ℕ) + 1 then 1 else 0) +
        if ((l : ℕ) : ℤ) = ((k : ℕ) : ℤ) - 1 then 1 else 0, fun l hlk => by
      have := k.isLt
      beta_reduce
      rcases hlk with h | h
      · rw [if_pos (by omega), if_neg (by omega), add_zero]
      · rw [if_neg (by omega), if_pos (by omega), zero_add], by
      have := k.isLt
      rw [hρ, longitude_colour]
      simp only [add_smul, Finset.sum_add_distrib]
      rw [hsum _ (by omega) (by omega), hsum _ (by omega) (by omega)]⟩) T
  clear * - x ρ hρ
  show ρ x ∈ _
  induction x using SkeinModule.induction_on with
  | hmk L => exact Submodule.subset_span ⟨L, (hρ _).symm⟩
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul a x hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

end WRT.Clifford

end
