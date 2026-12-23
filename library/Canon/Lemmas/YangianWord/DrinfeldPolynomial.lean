/-
The polynomial of a finite-dimensional simple module.
-/
import Canon.Lemmas.YangianWord.FiniteDimensional
import Canon.Lemmas.YangianWord.Relabel
import Canon.Lemmas.YangianWord.Symmetric
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The polynomial of a finite-dimensional simple module

Let `N` be the last exponent with `qlower i 0 ^ N` nonzero on the highest vector.  The classes of
the words of `N` letters of colour `i` then form a line, on which the symmetric polynomials in the
labels act by a character `γ`.  The monic polynomial with the images of the elementary symmetric
functions as coefficients has the series of colour `i` of the highest weight as its ratio: this is
what one raising mode says about the vanishing `N + 1`-st power.

## Main declarations

* `YangianWord.exists_monic_ratio`: the existence of the polynomial.
-/

noncomputable section

open PowerSeries (coeff)
open MvPolynomial

namespace YangianWord

section Residue

variable {A : Type*} [CommRing A]

/-- The series `D` times `∏ (1 - z t) / (1 - (z - d) t)`. -/
def shiftSeries (D : PowerSeries A) (d : A) (zs : List A) : PowerSeries A :=
  D * (zs.map fun z => (1 - PowerSeries.C z * PowerSeries.X) * geom (z - d)).prod

/-- A ring homomorphism carries these series to their images. -/
theorem map_shiftSeries {A' : Type*} [CommRing A'] (f : A →+* A') (D : PowerSeries A) (d : A)
    (zs : List A) :
    PowerSeries.map f (shiftSeries D d zs) = shiftSeries (PowerSeries.map f D) (f d) (zs.map f) := by
  simp [shiftSeries, map_list_prod, List.map_map, Function.comp_def, map_geom]

/-- Rearranged arguments give the same series. -/
theorem shiftSeries_perm (D : PowerSeries A) (d : A) {zs zs' : List A} (h : zs.Perm zs') :
    shiftSeries D d zs = shiftSeries D d zs' := by
  rw [shiftSeries, shiftSeries, (h.map _).prod_eq]

/-- The residue of a product of linear factors against block series. -/
theorem res_prod_sub (U : PowerSeries (MvPolynomial ℕ A)) (d : A) (x : ℕ) (l : List ℕ)
    (hx : x ∉ l) (g : MvPolynomial ℕ A) :
    res x (U * (l.map fun y => PowerSeries.X * geom (X y - C d)).prod)
        (g * (l.map fun y => X x - X y).prod)
      = res x (shiftSeries U (C d) (l.map X)) g := by
  induction l generalizing U g with
  | nil => simp [shiftSeries]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      show g * ((X x - X y) * (l.map fun y => X x - X y).prod)
        = (X x - X y) * (g * (l.map fun y => X x - X y).prod) by ring,
      show U * (PowerSeries.X * geom (X y - C d)
          * (l.map fun y => PowerSeries.X * geom (X y - C d)).prod)
        = PowerSeries.X * (U * geom (X y - C d)
          * (l.map fun y => PowerSeries.X * geom (X y - C d)).prod) by ring,
      res_X_mul_series (Algebra.subset_adjoin (Set.mem_image_of_mem _
        (Set.mem_compl_singleton_iff.2 (Ne.symm hx.1)))),
      ← mul_assoc (1 - _), ih _ hx.2]
    congr 2
    simp only [shiftSeries, List.map_cons, List.prod_cons]
    ring

/-- The series of a set of labels involves only their variables. -/
theorem coeff_shiftSeries_mem {K : Type*} [CommRing K] (D : PowerSeries K) (d : K) (l : List ℕ)
    (n : ℕ) : coeff n (shiftSeries (PowerSeries.map C D) (C d) (l.map X))
      ∈ supported K {a | a ∈ l} := by
  set T := supported K {a | a ∈ l}
  refine coeff_mul_mem (fun m => ?_) (fun m => ?_) n
  · rw [PowerSeries.coeff_map]; exact T.algebraMap_mem _
  · rw [List.map_map]
    suffices H : ∀ l' : List ℕ, l' ⊆ l → ∀ m, PowerSeries.coeff m (l'.map ((fun z =>
        (1 - PowerSeries.C z * PowerSeries.X) * geom (z - C d)) ∘ X)).prod ∈ T from
      H l (List.Subset.refl l) m
    intro l'
    induction l' with
    | nil =>
      intro _ m
      rw [List.map_nil, List.prod_nil, PowerSeries.coeff_one]
      split <;> simp
    | cons y l' ih =>
      intro hsub m
      rw [List.cons_subset] at hsub
      have hy : (X y : MvPolynomial ℕ K) ∈ T :=
        Algebra.subset_adjoin (Set.mem_image_of_mem _ hsub.1)
      rw [List.map_cons, List.prod_cons]
      exact coeff_mul_mem (fun k => coeff_mul_mem (coeff_one_sub_mem hy)
        (coeff_geom_mem (sub_mem hy (T.algebraMap_mem _))) k) (ih hsub.2) m

end Residue

/-- The series of a highest weight starts with `1` over every algebra. -/
theorem constantCoeff_map_series {K S : Type*} [CommRing K] [CommRing S] {ι : Type*}
    (δ : ι → ℕ → K) (i : ι) (f : K →+* S) :
    PowerSeries.constantCoeff (PowerSeries.map f (series δ i)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_series,
    map_one]

section Eigen

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- In finite dimension a lowering operator is nilpotent on a weight vector. -/
theorem exists_pow_lower_apply_eq_zero {F H : Module.End K V} {c : K} (hc : c ≠ 0)
    (hHF : H * F = F * H - c • F) {v : V} {l : K} (hv : H v = l • v) : ∃ p, (F ^ p) v = 0 := by
  by_contra hne
  push Not at hne
  have hH : ∀ p : ℕ, H ((F ^ p) v) = (l - p * c) • (F ^ p) v := by
    intro p
    induction p with
    | zero => simpa using hv
    | succ p ih =>
      have h := LinearMap.congr_fun hHF ((F ^ p) v)
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, ih, map_smul] at h
      rw [pow_succ', Module.End.mul_apply, h]
      push_cast
      module
  refine (Set.infinite_range_of_injective (f := fun p : ℕ => l - p * c) fun p q hpq => ?_)
    ((Module.End.finite_hasEigenvalue H).subset ?_)
  · simpa [hc] using hpq
  · rintro _ ⟨p, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hH p), hne p⟩

end Eigen

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K)
  (δ : ι → ℕ → K)

omit [CharZero K] in
/-- A power of a zero lowering mode on the highest vector. -/
theorem pow_qlower_highest (i : ι) (n : ℕ) :
    (qlower B δ i 0 ^ n) (highest B δ) = mk B δ (Finsupp.single (List.replicate n (i, 0)) 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, qlower_mk, lower_single, List.replicate_succ]

omit [CharZero K] in
/-- The empty colour part is the line of the highest vector. -/
theorem weightSpace_zero : weightSpace B δ (0 : Multiset ι) ≤ Submodule.span K {highest B δ} := by
  rintro _ ⟨y, hy, rfl⟩
  refine graded_induction (P := fun z => mk B δ z ∈ Submodule.span K {highest B δ}) hy (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) fun w hw c => ?_
  rw [Multiset.coe_eq_zero, List.map_eq_nil_iff] at hw
  rw [hw, ← Finsupp.smul_single_one, map_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

omit [CharZero K] [DecidableEq ι] in
/-- A labelled word of one colour has that colour. -/
theorem word_mem_graded (i : ι) (ls : List ℕ) (g : MvPolynomial ℕ K) :
    word (ls.map (Prod.mk i)) g ∈ graded K (Multiset.replicate ls.length i) := by
  induction g using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [word_monomial]
    convert single_mem_graded (exponents (ls.map (Prod.mk i)) e) c using 2
    simp [exponents, List.map_map, Function.comp_def, ← Multiset.coe_replicate]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

omit [CharZero K] [DecidableEq ι] in
/-- A labelled word of one colour with constant coefficient. -/
theorem word_C_eq_replicate (i : ι) {l : List (ι × ℕ)} (hl : ∀ x ∈ l, x.1 = i) (c : K) :
    word l (C c) = c • Finsupp.single (List.replicate l.length (i, 0)) 1 := by
  rw [show (C c : MvPolynomial ℕ K) = monomial 0 c from rfl, word_monomial,
    Finsupp.smul_single_one]
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp [exponents], fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  simp [hl y hy]

variable [FiniteDimensional K (Irreducible B δ)]

/-- The classes of the words of `N` letters of one colour form a line. -/
theorem weightSpace_replicate_le (i : ι) (hd : B i i ≠ 0) {N : ℕ}
    (hN : δ i 0 = N * B i i) (hne : (qlower B δ i 0 ^ N) (highest B δ) ≠ 0) :
    weightSpace B δ (Multiset.replicate N i)
      ≤ Submodule.span K {(qlower B δ i 0 ^ N) (highest B δ)} := by
  intro x hx
  set u := (qlower B δ i 0 ^ N) (highest B δ)
  have hu : u ∈ weightSpace B δ (Multiset.replicate N i) := by
    refine ⟨_, ?_, (pow_qlower_highest B δ i N).symm⟩
    convert single_mem_graded (List.replicate N (i, 0)) (1 : K) using 2
    simp [← Multiset.coe_replicate]
  have hT := isTriangular_irreducible B δ
  have hweight : ∀ y ∈ weightSpace B δ (Multiset.replicate N i),
      qcartan B δ i 0 y = (-(N : K) * B i i) • y := fun y hy => by
    rw [qcartan_zero_apply B δ i hy, hN, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul]
    congr 1
    ring
  have hinj : ∀ y ∈ weightSpace B δ (Multiset.replicate N i),
      (qraise B δ i 0 ^ N) y = 0 → y = 0 := fun y hy h => by
    obtain ⟨p, hp⟩ := exists_pow_lower_apply_eq_zero (mul_ne_zero two_ne_zero hd)
      (hT.cartan_zero_mul_lower B i i 0) (hweight y hy)
    exact eq_zero_of_pow_apply_eq_zero hd (by simpa using hT.raise_lower i i 0 0)
      (hT.cartan_zero_mul_raise B i i 0) (hT.cartan_zero_mul_lower B i i 0) p hp (hweight y hy)
      le_rfl h
  have hline : ∀ y ∈ weightSpace B δ (Multiset.replicate N i),
      ∃ c : K, (qraise B δ i 0 ^ N) y = c • highest B δ := fun y hy => by
    rcases pow_qraise_mem_weightSpace B δ i 0 N hy with h | ⟨μ, hμ, h⟩
    · exact ⟨0, by rw [h, zero_smul]⟩
    · obtain rfl : μ = 0 := by simpa using hμ
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (weightSpace_zero B δ h)
      exact ⟨c, hc.symm⟩
  obtain ⟨a, ha⟩ := hline u hu
  obtain ⟨b, hb⟩ := hline x hx
  have ha0 : a ≠ 0 := fun h => hne (hinj u hu (by rw [ha, h, zero_smul]))
  refine Submodule.mem_span_singleton.2 ⟨b / a, (sub_eq_zero.1
    (hinj (x - (b / a) • u) (sub_mem hx (Submodule.smul_mem _ _ hu)) ?_)).symm⟩
  rw [map_sub, map_smul, ha, hb, smul_smul, div_mul_cancel₀ _ ha0, sub_self]

omit [FiniteDimensional K (Irreducible B δ)] [DecidableEq ι] [CharZero K] in
/-- The symmetric series of a block of one colour does not depend on the labels. -/
theorem word_shiftSeries_eq_range (D : PowerSeries K) (d : K) (i : ι) {ls : List ℕ} (h : ls.Nodup)
    (n : ℕ) :
    word (ls.map (Prod.mk i)) (PowerSeries.coeff n
        (shiftSeries (PowerSeries.map C D) (C d) (ls.map X)))
      = word ((List.range ls.length).map (Prod.mk i)) (PowerSeries.coeff n
        (shiftSeries (PowerSeries.map C D) (C d) ((List.range ls.length).map X))) := by
  have hmem : {a | a ∈ (ls.map (Prod.mk i)).map Prod.snd} = {a | a ∈ ls} := by
    ext a; simp
  rw [← word_relabel (w := ls.map (Prod.mk i)) ls.idxOf
    (fun p hp q _ he => (List.idxOf_inj (by simpa using hp)).1 he)
    (by rw [hmem]; exact coeff_shiftSeries_mem D d ls n)]
  refine congrArg₂ (fun w g => word w g) ?_ ?_
  · rw [← map_idxOf_self h]
    simp [List.map_map, Function.comp_def]
  · rw [← AlgHom.coe_toRingHom, ← PowerSeries.coeff_map, map_shiftSeries, ← map_idxOf_self h]
    congr 2
    · ext m : 1; simp
    · simp
    · simp [List.map_map, Function.comp_def]

omit [FiniteDimensional K (Irreducible B δ)] [CharZero K] in
/-- The pair products left by removing one letter from a symmetrised block of one colour. -/
theorem sum_res_erase_eq (hB : ∀ i j, B i j = B j i) (i : ι) (s : Finset ℕ)
    (F : List (ι × ℕ) →₀ K) (c : MvPolynomial ℕ K) (hc : c ∈ supported K (∅ : Set ℕ))
    (hperm : ∀ l ∈ F.support, l.Perm (s.toList.map (Prod.mk i)))
    (hsum : Finsupp.linearCombination K (pairProd B) F = c * vdm K i s) {a : ℕ} (ha : a ∈ s)
    (r : ℕ) :
    ∑ l ∈ F.support, res a (cartanSeries B δ i (after (i, a) l)) (X a ^ r * C (F l))
        * pairProd B (l.erase (i, a))
      = c * PowerSeries.coeff (r + 1) (shiftSeries (PowerSeries.map C (series δ i)) (C (B i i))
          ((s.erase a).toList.map X)) * vdm K i (s.erase a) := by
  set rest := (s.erase a).toList
  set sgn := ((rest.map (Prod.mk i)).map (pairSign (K := K) (i, a))).prod
  have hnd : ∀ l ∈ F.support, (l.map Prod.snd).Nodup := fun l hl =>
    ((hperm l hl).map Prod.snd).nodup_iff.2
      (by simpa [List.map_map, Function.comp_def] using s.nodup_toList)
  have hl : ∀ l ∈ F.support, (l.erase (i, a)).Perm (rest.map (Prod.mk i)) := fun l hl => by
    refine ((hperm l hl).erase _).trans ?_
    refine (List.perm_ext_iff_of_nodup ((s.nodup_toList.map (Prod.mk_right_injective i)).erase _)
      (Finset.nodup_toList _ |>.map (Prod.mk_right_injective i))).2 fun ⟨j, b⟩ => ?_
    rw [(s.nodup_toList.map (Prod.mk_right_injective i)).mem_erase_iff]
    simp
    aesop
  have hblock : ∀ l ∈ F.support, res a (cartanSeries B δ i (after (i, a) l)) (X a ^ r * C (F l))
        * pairProd B (l.erase (i, a)) * sgn
      = res a (PowerSeries.map C (series δ i) * (rest.map fun y => PowerSeries.X
          * geom (X y - C (B i i))).prod) (X a ^ r * (C (F l) * pairProd B l)) := fun l hlF => by
    have h := res_block B hB (hnd l hlF) (x := (i, a))
      ((hperm l hlF).symm.subset (List.mem_map_of_mem (Finset.mem_toList.2 ha)))
      (PowerSeries.map C (series δ i)) (X a ^ r * C (F l))
    rw [((hl l hlF).map (blockSeries B (i, a))).prod_eq,
      ((hl l hlF).map (pairSign (i, a))).prod_eq, mul_assoc (X a ^ r),
      show (rest.map (Prod.mk i)).map (blockSeries B (i, a))
        = rest.map fun y => PowerSeries.X * geom (X y - C (B i i)) by rw [List.map_map]; rfl] at h
    rw [cartanSeries]
    exact h
  have hprod : (∏ z ∈ s.erase a, pairSign (i, a) (i, z) * (X a - X z))
      = sgn * (rest.map fun y => (X a - X y : MvPolynomial ℕ K)).prod := by
    rw [Finset.prod_mul_distrib, ← Finset.prod_map_toList, ← Finset.prod_map_toList]
    simp only [sgn, rest, List.map_map, Function.comp_def]
  have hfree : c * sgn * vdm K i (s.erase a) ∈ supported K ({a}ᶜ : Set ℕ) := by
    refine mul_mem (mul_mem (supported_mono (Set.empty_subset _) hc) ?_) ?_
    · refine list_prod_mem fun q hq => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
      unfold pairSign; split
      · exact one_mem _
      · exact neg_mem (one_mem _)
    · refine pairProd_mem_supported _ fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      simpa using Finset.ne_of_mem_erase (Finset.mem_toList.1 hb)
  have hunit : sgn * sgn = 1 := by
    rw [← List.prod_map_mul]
    exact List.prod_eq_one (by simp)
  have hA : ∑ l ∈ F.support, C (F l) * pairProd B l = c * vdm K i s := by
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [smul_eq_C_mul]
  refine (mul_one _).symm.trans ?_
  rw [← hunit, ← mul_assoc, Finset.sum_mul, Finset.sum_congr rfl hblock, ← map_sum,
    ← Finset.mul_sum, hA, vdm_eq_mul_erase i ha, hprod,
    show X a ^ r * (c * (sgn * (rest.map fun y => X a - X y).prod * vdm K i (s.erase a)))
      = (c * sgn * vdm K i (s.erase a)) * (X a ^ r * (rest.map fun y => X a - X y).prod) by ring,
    res_mul_of_free hfree, res_prod_sub _ _ _ _ (by simp [rest]), res_X_pow,
    show ∀ u v w z : MvPolynomial ℕ K, u * v * w * z * v = u * z * w * (v * v) from
      fun u v w z => by ring, hunit, mul_one]

omit [FiniteDimensional K (Irreducible B δ)] in
/-- A raising mode applied to the vanishing power: the symmetrised residue. -/
theorem mk_word_shiftSeries_eq_zero (hB : ∀ i j, B i j = B j i) (i : ι) (hd : B i i ≠ 0) {N : ℕ}
    (hN : (qlower B δ i 0 ^ (N + 1)) (highest B δ) = 0) (r : ℕ) :
    mk B δ (word ((List.range N).map (Prod.mk i))
      (PowerSeries.coeff (r + 1) (shiftSeries (PowerSeries.map C (series δ i)) (C (B i i))
        ((List.range N).map X)))) = 0 := by
  set v := mk B δ (word ((List.range N).map (Prod.mk i))
    (PowerSeries.coeff (r + 1) (shiftSeries (PowerSeries.map C (series δ i)) (C (B i i))
      ((List.range N).map X))))
  set s := Finset.range (N + 1)
  obtain ⟨F, hperm, hsum, -⟩ := exists_first_family B i hd (N + 1) s (Finset.card_range _)
  set β := s.toList.map (Prod.mk i)
  have hnd : (β.map Prod.snd).Nodup := by simpa [β, Function.comp_def] using s.nodup_toList
  have hrad : ∑ l ∈ F.support, word l (C (F l)) ∈ radical B δ := by
    refine sum_mem fun l hl => ?_
    rw [word_C_eq_replicate i (fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ((hperm l hl).subset hx); rfl),
      (hperm l hl).length_eq]
    refine Submodule.smul_mem _ _ ((mk_eq_zero B δ).1 ?_)
    rw [List.length_map, Finset.length_toList, Finset.card_range, ← pow_qlower_highest, hN]
  have hr := (mk_eq_zero B δ).2 (raise_mem_radical B δ i r hrad)
  rw [map_sum, Finset.sum_congr rfl fun l hl => by
      rw [raise_word B δ i r (((hperm l hl).map Prod.snd).nodup_iff.2 hnd),
        List.toFinset_eq_of_perm _ _ (hperm l hl)],
    Finset.sum_comm, map_sum] at hr
  have hfilter : β.toFinset.filter (fun x => x.1 = i)
      = s.map ⟨Prod.mk i, Prod.mk_right_injective i⟩ := by
    ext ⟨j, b⟩
    simp [β]
    aesop
  rw [hfilter, Finset.sum_map] at hr
  have hterm : ∀ a ∈ s, mk B δ (∑ l ∈ F.support, word (l.erase (i, a))
      (res a (cartanSeries B δ i (after (i, a) l)) (X a ^ r * C (F l))))
        = ((N + 1).factorial : K) • v := by
    intro a ha
    set rest := (s.erase a).toList
    have hcard : (s.erase a).card = N := by simp [Finset.card_erase_of_mem ha, s]
    set coef := PowerSeries.coeff (r + 1)
      (shiftSeries (PowerSeries.map C (series δ i)) (C (B i i)) (rest.map X))
    obtain ⟨F', hperm', hsum', hone'⟩ := exists_first_family B i hd N (s.erase a) hcard
    have hA1 := sum_res_erase_eq B δ hB i s F _ ((supported K _).natCast_mem _) hperm hsum ha r
    have herase : ∀ l ∈ F.support, (l.erase (i, a)).Perm (rest.map (Prod.mk i)) := fun l hl => by
      refine ((hperm l hl).erase _).trans ?_
      refine (List.perm_ext_iff_of_nodup ((s.nodup_toList.map (Prod.mk_right_injective i)).erase _)
        (Finset.nodup_toList _ |>.map (Prod.mk_right_injective i))).2 fun ⟨j, b⟩ => ?_
      rw [(s.nodup_toList.map (Prod.mk_right_injective i)).mem_erase_iff]
      simp
      aesop
    have hcrit := sum_word_mem_radical B δ hB (F.support.disjSum F'.support) []
      (rest.map (Prod.mk i)) [] (Sum.elim (fun l => l.erase (i, a)) id)
      (Sum.elim (fun l => res a (cartanSeries B δ i (after (i, a) l)) (X a ^ r * C (F l)))
        (fun l => -((N + 1 : ℕ) : MvPolynomial ℕ K) * coef * C (F' l)))
      (fun b hb => by
        rcases b with l | l <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hb
        · exact herase l hb
        · exact hperm' l hb)
      (by simpa [rest, Function.comp_def] using (s.erase a).nodup_toList)
      (by
        rw [Finset.sum_disjSum]
        simp only [Sum.elim_inl, Sum.elim_inr, id]
        rw [hA1, Finset.sum_congr rfl fun l _ => mul_assoc _ _ _, ← Finset.mul_sum]
        have h : ∑ l ∈ F'.support, C (F' l) * pairProd B l
            = (N.factorial : MvPolynomial ℕ K) * vdm K i (s.erase a) := by
          rw [← hsum', Finsupp.linearCombination_apply, Finsupp.sum]
          simp only [smul_eq_C_mul]
        rw [h, Nat.factorial_succ, Nat.cast_mul]
        ring)
    rw [Finset.sum_disjSum] at hcrit
    simp only [Sum.elim_inl, Sum.elim_inr, id, List.nil_append, List.append_nil] at hcrit
    have heach : ∀ l ∈ F'.support,
        mk B δ (word l (-((N + 1 : ℕ) : MvPolynomial ℕ K) * coef * C (F' l)))
          = (-((N + 1 : ℕ) : K) * F' l) • v := by
      intro l hl
      have hls : (l.map Prod.snd).Perm rest := by
        have := (hperm' l hl).map Prod.snd
        simpa [rest, Function.comp_def] using this
      have hcol : l = (l.map Prod.snd).map (Prod.mk i) := by
        rw [List.map_map]
        refine (List.map_id l).symm.trans (List.map_congr_left fun y hy => ?_)
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ((hperm' l hl).subset hy)
        rfl
      rw [show -((N + 1 : ℕ) : MvPolynomial ℕ K) * coef * C (F' l)
          = (-((N + 1 : ℕ) : K) * F' l) • coef by
        rw [smul_eq_C_mul, map_mul, map_neg, map_natCast]; ring, map_smul, map_smul]
      congr 1
      rw [hcol, show coef = PowerSeries.coeff (r + 1) (shiftSeries (PowerSeries.map C (series δ i))
          (C (B i i)) ((l.map Prod.snd).map X)) by rw [shiftSeries_perm _ _ (hls.map X)],
        word_shiftSeries_eq_range _ _ _ (hls.nodup_iff.2 (Finset.nodup_toList _)),
        hls.length_eq, Finset.length_toList, hcard]
    have hz := (mk_eq_zero B δ).2 hcrit
    rw [map_add, map_sum (mk B δ) _ F'.support, Finset.sum_congr rfl heach, ← Finset.sum_smul,
      ← Finset.mul_sum] at hz
    have hone : ∑ l ∈ F'.support, F' l = (N.factorial : K) := by
      rw [← hone', Finsupp.linearCombination_apply, Finsupp.sum]; simp
    rw [hone, neg_mul, neg_smul, add_neg_eq_zero] at hz
    rw [hz, Nat.factorial_succ, Nat.cast_mul]
  have hr' : ∑ a ∈ s, mk B δ (∑ l ∈ F.support, word (l.erase (i, a))
      (res a (cartanSeries B δ i (after (i, a) l)) (X a ^ r * C (F l)))) = 0 := hr
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    Finset.card_range] at hr'
  exact (smul_eq_zero.1 hr').resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.2 N.succ_ne_zero) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))

/-- **The polynomial of a finite-dimensional simple module.** -/
theorem exists_monic_ratio (hB : ∀ i j, B i j = B j i) (i : ι) (hd : B i i ≠ 0) :
    ∃ P : Polynomial K, P.Monic ∧ series δ i * (P.reverse : PowerSeries K)
      = ((P.comp (Polynomial.X + Polynomial.C (B i i))).reverse : PowerSeries K) := by
  classical
  have hT := isTriangular_irreducible B δ
  have h0 : highest B δ ≠ 0 := fun h => single_nil_notMem_radical B δ ((mk_eq_zero B δ).1 h)
  have hex : ∃ p, (qlower B δ i 0 ^ p) (highest B δ) = 0 :=
    exists_pow_lower_apply_eq_zero (mul_ne_zero two_ne_zero hd)
      (hT.cartan_zero_mul_lower B i i 0) (qcartan_highest B δ i 0)
  obtain ⟨N, hN⟩ : ∃ N, Nat.find hex = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => h0 (by simpa [h] using Nat.find_spec hex)
  have hzero : (qlower B δ i 0 ^ (N + 1)) (highest B δ) = 0 := hN ▸ Nat.find_spec hex
  have hne : (qlower B δ i 0 ^ N) (highest B δ) ≠ 0 := Nat.find_min hex (by omega)
  have hcomm : ∀ n, qraise B δ i 0 ((qlower B δ i 0 ^ (n + 1)) (highest B δ))
      = ((n + 1 : ℕ) * (δ i 0 - n * B i i)) • (qlower B δ i 0 ^ n) (highest B δ) := by
    intro n
    induction n with
    | zero =>
      have h := LinearMap.congr_fun (hT.raise_lower i i 0 0) (highest B δ)
      simp only [Module.End.mul_apply, LinearMap.add_apply, qraise_highest, map_zero, zero_add,
        ↓reduceIte, qcartan_highest] at h
      simpa using h
    | succ n ih =>
      have h := LinearMap.congr_fun (hT.raise_lower i i 0 0)
        ((qlower B δ i 0 ^ (n + 1)) (highest B δ))
      have hw : qcartan B δ i 0 ((qlower B δ i 0 ^ (n + 1)) (highest B δ))
          = (δ i 0 - (n + 1 : ℕ) * (2 * B i i)) • (qlower B δ i 0 ^ (n + 1)) (highest B δ) := by
        rw [pow_qlower_highest, qcartan_zero_apply B δ i
          (Submodule.mem_map_of_mem (single_mem_graded _ 1)), List.map_replicate,
          Multiset.coe_replicate, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
      simp only [Module.End.mul_apply, LinearMap.add_apply, ↓reduceIte, hw, ih, map_smul,
        ← Module.End.mul_apply (qlower B δ i 0), ← pow_succ'] at h
      rw [h]
      push_cast
      module
  have hδ0 : δ i 0 = N * B i i := by
    have h := hcomm N
    rw [hzero, map_zero, eq_comm, smul_eq_zero] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 (h.resolve_right hne)).resolve_left
      (Nat.cast_ne_zero.2 N.succ_ne_zero))
  set u := (qlower B δ i 0 ^ N) (highest B δ)
  set w := (List.range N).map (Prod.mk i)
  set zs : List (MvPolynomial ℕ K) := (List.range N).map X
  have hw : (w.map Prod.snd).Nodup := by
    simpa [w, Function.comp_def] using List.nodup_range
  set μ : MvPolynomial ℕ K →ₗ[K] Irreducible B δ := mk B δ ∘ₗ word w
  have hμmem : ∀ g, μ g ∈ weightSpace B δ (Multiset.replicate N i) := fun g => by
    refine Submodule.mem_map_of_mem ?_
    simpa using word_mem_graded i (List.range N) g
  have hμone : μ 1 = u := by
    rw [← C_1, LinearMap.comp_apply, word_C_eq_replicate i (by simp [w]), one_smul]
    simpa [w] using (pow_qlower_highest B δ i N).symm
  choose φ hφ using fun g => Submodule.mem_span_singleton.1
    (weightSpace_replicate_le B δ i hd hδ0 hne (hμmem g))
  have huniq : ∀ g c, μ g = c • u → φ g = c := fun g c h =>
    smul_left_injective K hne ((hφ g).trans h)
  let T : Subalgebra K (MvPolynomial ℕ K) :=
    { carrier := {x | ∀ g, μ (x * g) = φ x • μ g}
      zero_mem' := fun g => by rw [zero_mul, map_zero, huniq 0 0 (by simp), zero_smul]
      one_mem' := fun g => by rw [one_mul, huniq 1 1 (by rw [hμone, one_smul]), one_smul]
      add_mem' := fun {x y} hx hy g => by
        rw [add_mul, map_add, hx g, hy g, huniq (x + y) (φ x + φ y)
          (by rw [map_add, ← hφ x, ← hφ y, add_smul]), add_smul]
      mul_mem' := fun {x y} hx hy g => by
        rw [mul_assoc, hx (y * g), hy g, huniq (x * y) (φ x * φ y)
          (by rw [hx y, ← hφ y, smul_smul]), smul_smul]
      algebraMap_mem' := fun c g => by
        rw [MvPolynomial.algebraMap_eq, ← smul_eq_C_mul, map_smul, huniq (C c) c
          (by rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, hμone])] }
  let γ : T →ₐ[K] K :=
    { toFun := fun x => φ x.1
      map_zero' := huniq 0 0 (by simp)
      map_one' := huniq 1 1 (by rw [hμone, one_smul])
      map_add' := fun x y => huniq _ _
        (by rw [Subalgebra.coe_add, map_add, ← hφ x.1, ← hφ y.1, add_smul])
      map_mul' := fun x y => huniq _ _
        (by rw [Subalgebra.coe_mul, x.2 y.1, ← hφ y.1, smul_smul])
      commutes' := fun c => huniq _ c
        (by
          rw [Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, ← mul_one (C c),
            ← smul_eq_C_mul, map_smul, hμone]) }
  have hcartan : ∀ n, PowerSeries.coeff n (cartanSeries B δ i w) ∈ T := by
    intro n g
    rcases n with _ | n
    · have : PowerSeries.coeff 0 (cartanSeries B δ i w) = 1 := by
        simp [cartanSeries, passLabel, transfer, geom, constantCoeff_map_series, map_list_prod,
          List.map_map, Function.comp_def]
      rw [this, one_mul, huniq 1 1 (by rw [hμone, one_smul]), one_smul]
    · set c := PowerSeries.coeff (n + 1) (cartanSeries B δ i w)
      have hop : ∀ g, μ (c * g) = qcartan B δ i n (μ g) := fun g => by
        simp only [μ, LinearMap.comp_apply, qcartan_mk, cartan_word B δ i _ hw, c, mul_comm g]
      have hu : qcartan B δ i n u = φ c • u := by
        rw [← hμone, ← hop, mul_one, ← hφ c, hμone]
      rw [hop, ← hφ g, map_smul, hu, smul_comm, hφ g]
  have hprod : ∀ n, PowerSeries.coeff n
      (zs.map (transfer (algebraMap K (MvPolynomial ℕ K) (B i i)))).prod ∈ T := by
    have heq : (zs.map (transfer (algebraMap K (MvPolynomial ℕ K) (B i i)))).prod
        = PowerSeries.map C (series δ i)⁻¹ * cartanSeries B δ i w := by
      rw [cartanSeries, ← mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp [series]), map_one, one_mul]
      simp [zs, w, passLabel, List.map_map, Function.comp_def, MvPolynomial.algebraMap_eq]
    intro n
    rw [heq]
    exact coeff_mul_mem (fun m => by rw [PowerSeries.coeff_map]; exact T.algebraMap_mem _) hcartan n
  have hroot := coeff_rootPolynomial_mem zs (B i i) hd hprod
  obtain ⟨Q, hQmap, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := T.val.toRingHom) (p := rootPolynomial zs)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, hroot j⟩, rfl⟩)
    (monic_rootPolynomial zs)
  set val := T.val.toRingHom
  set b := algebraMap K T (B i i)
  set D : PowerSeries T := ((Q.comp (Polynomial.X + Polynomial.C b)).reverse : PowerSeries T)
  have hD : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.2 <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_reverse, (hQ.comp_X_add_C b).leadingCoeff]
    exact isUnit_one
  set Y : PowerSeries T := (Q.reverse : PowerSeries T) * ↑(hD.unit⁻¹)
  have hY : Y * D = (Q.reverse : PowerSeries T) := by
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hvalb : val b = C (B i i) := rfl
  have hmapY : PowerSeries.map val Y = (zs.map fun z =>
      (1 - PowerSeries.C z * PowerSeries.X) * geom (z - C (B i i))).prod := by
    refine (hD.map (PowerSeries.map val)).mul_right_cancel ?_
    rw [← map_mul, hY, map_coe_reverse val hQ, map_coe_reverse val (hQ.comp_X_add_C b), hQmap,
      Polynomial.map_comp, hQmap, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      coe_reverse_rootPolynomial_comp, hvalb, rootPolynomial, coe_reverse_prod_X_sub_C,
      ← List.prod_map_mul]
    refine congrArg _ (List.map_congr_left fun z _ => ?_)
    rw [mul_assoc, geom_mul, mul_one]
  set W : PowerSeries T := PowerSeries.map (algebraMap K T) (series δ i) * Y
  have hmapW : PowerSeries.map val W
      = shiftSeries (PowerSeries.map C (series δ i)) (C (B i i)) zs := by
    rw [map_mul, hmapY, shiftSeries, ← RingHom.comp_apply, ← PowerSeries.map_comp]
    rfl
  have hone : PowerSeries.map γ.toRingHom W = 1 := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_one]
    rcases n with _ | n
    · have h : PowerSeries.coeff 0 W = 1 := by
        refine Subtype.ext ?_
        show val (PowerSeries.coeff 0 W) = 1
        rw [← PowerSeries.coeff_map, hmapW]
        simp [shiftSeries, geom, constantCoeff_map_series, map_list_prod, List.map_map,
          Function.comp_def]
      rw [h, map_one]; simp
    · rw [if_neg (Nat.succ_ne_zero n)]
      refine huniq _ 0 ?_
      rw [zero_smul]
      show μ (val (PowerSeries.coeff (n + 1) W)) = 0
      rw [← PowerSeries.coeff_map, hmapW]
      exact mk_word_shiftSeries_eq_zero B δ hB i hd hzero n
  set γr := γ.toRingHom
  refine ⟨Q.map γr, hQ.map γr, ?_⟩
  have hgb : γr b = B i i := γ.commutes _
  have h1 := congrArg (PowerSeries.map γr) hY
  rw [map_mul, map_coe_reverse γr hQ, map_coe_reverse γr (hQ.comp_X_add_C b), Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hgb] at h1
  have hS : PowerSeries.map γr (PowerSeries.map (algebraMap K T) (series δ i)) = series δ i := by
    ext n
    simp only [PowerSeries.coeff_map]
    exact γ.commutes _
  rw [← h1, ← mul_assoc, ← hS, ← map_mul, hone, one_mul]

end YangianWord
