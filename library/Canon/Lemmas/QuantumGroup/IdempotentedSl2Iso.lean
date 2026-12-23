/-
The idempotented quantum group in rank one is the idempotented form of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedSl2
import Canon.Lemmas.QuantumGroup.Sl2Dot.Span
import Canon.QuantumGroup.IdempotentedAlgebra

/-!
# The rank one idempotented quantum group and `U̇(sl₂)`

For a Cartan datum with one simple root and symmetrizer `1`, weights `ℤ`, simple root `2` and
simple coroot the identity, the maps `QuantumGroup.UdotSl2.toUdot` from the weight spaces
`1_mu U̇ 1_lam` to `QuantumGroup.Sl2Dot.Udot` assemble to a map `totalMap` on the algebra
`QuantumGroup.Udot.Total`.  The space `U̇ 1_n` is spanned by the classes of the monomials
`F^b E^a`, whose images `F^b E^a 1_n` are linearly independent, so the map is injective; its image
contains the monomials `F^b E^a 1_n`, which span `U̇(sl₂)`.  Hence `totalEquiv`: the algebra
assembled from the weight spaces is isomorphic to the idempotented form cut out of `U_q(sl₂)`
with idempotents adjoined.
-/

namespace QuantumGroup

namespace UdotSl2

open Sl2Dot UdotOver

variable (C : CartanDatum (Fin 1))

/-- The monomial `F^b E^a` in the free algebra on the letters `E = (1, 0)` and `F = (-1, 0)`. -/
noncomputable def pbwFree (b a : ℕ) : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1) :=
  FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1)) ^ b *
    FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1)) ^ a

/-- The word map sends the monomial `F^b E^a` of the free algebra to `F^b E^a`. -/
theorem wordHom_pbwFree (b a : ℕ) : wordHom (pbwFree b a) = F ^ b * E ^ a := by
  rw [pbwFree, map_mul, map_pow, map_pow, wordHom_ι, wordHom_ι, letter_one, letter_neg_one]

/-- The word `F ⋯ F E ⋯ E` with `b` letters `F` and `a` letters `E`. -/
def pbwList (b a : ℕ) : List (ℤˣ × Fin 1) :=
  List.replicate b ((-1 : ℤˣ), (0 : Fin 1)) ++ List.replicate a ((1 : ℤˣ), (0 : Fin 1))

/-- The monomial of the word `F ⋯ F E ⋯ E`. -/
theorem word_pbwList (b a : ℕ) : word (RatFunc ℚ) (pbwList b a) = pbwFree b a := by
  simp [pbwList, pbwFree, word, List.prod_replicate]

/-- The span of the classes of the monomials `F^b E^a` in `U̇ 1_n`. -/
noncomputable def pbwFrom (n : ℤ) :
    Submodule (RatFunc ℚ) (From C root coroot (RatFunc ℚ) Udot.indeterminate n) :=
  Submodule.span (RatFunc ℚ) (Set.range fun p : ℕ × ℕ =>
    mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (pbwFree p.1 p.2))

/-- The commutator relation in `U̇ 1_n`, on the class of a word `v`:
`E F v = F E v + [n + wt v] v`. -/
theorem E_smul_F_smul_word (n : ℤ) (v : List (ℤˣ × Fin 1)) :
    FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1)) •
        FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1)) •
          mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (word (RatFunc ℚ) v) =
      FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1)) •
          FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1)) •
            mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (word (RatFunc ℚ) v) +
        (qInt (Udot.indeterminate ^ C.d 0) (coroot 0 (n + wt root v)) : RatFunc ℚ) •
          mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (word (RatFunc ℚ) v) := by
  have h := (mkFrom_eq_zero_iff C root coroot (RatFunc ℚ) Udot.indeterminate n _).2
    (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(0 : Fin 1), v, rfl⟩))))
  rw [sub_mul, sub_mul, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [smul_mkFrom, smul_mkFrom, smul_mkFrom, smul_mkFrom, ← mul_assoc, ← mul_assoc, h,
    ← mkFrom_smul, Algebra.smul_def, add_comm]

/-- The span of the classes of the monomials `F^b E^a` is stable under `F`. -/
theorem F_smul_mem_pbwFrom (n : ℤ)
    {x : From C root coroot (RatFunc ℚ) Udot.indeterminate n} (hx : x ∈ pbwFrom C n) :
    FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1)) • x ∈ pbwFrom C n := by
  refine Submodule.span_induction (p := fun x _ =>
    FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1)) • x ∈ pbwFrom C n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨(p.1 + 1, p.2), ?_⟩
    change _ = _ • mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (pbwFree p.1 p.2)
    rw [smul_mkFrom]
    simp only [pbwFree, pow_succ', mul_assoc]
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [smul_algebra_smul_comm]
    exact Submodule.smul_mem _ c ha

/-- `E` maps the class of a monomial `F^b E^a` into the span of such classes. -/
theorem E_smul_pbw_mem_pbwFrom (n : ℤ) (b a : ℕ) :
    FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1)) •
      mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (pbwFree b a) ∈ pbwFrom C n := by
  induction b with
  | zero =>
    refine Submodule.subset_span ⟨(0, a + 1), ?_⟩
    rw [smul_mkFrom]
    simp only [pbwFree, pow_zero, one_mul, pow_succ']
  | succ b ih =>
    have h1 : mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (pbwFree (b + 1) a) =
        FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), (0 : Fin 1)) •
          mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (word (RatFunc ℚ) (pbwList b a)) := by
      rw [smul_mkFrom, word_pbwList]
      simp only [pbwFree, pow_succ', mul_assoc]
    rw [h1, E_smul_F_smul_word]
    refine Submodule.add_mem _ (F_smul_mem_pbwFrom C n ?_) (Submodule.smul_mem _ _ ?_)
    · rw [word_pbwList]
      exact ih
    · rw [word_pbwList]
      exact Submodule.subset_span ⟨(b, a), rfl⟩

/-- The span of the classes of the monomials `F^b E^a` is stable under `E`. -/
theorem E_smul_mem_pbwFrom (n : ℤ)
    {x : From C root coroot (RatFunc ℚ) Udot.indeterminate n} (hx : x ∈ pbwFrom C n) :
    FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1)) • x ∈ pbwFrom C n := by
  refine Submodule.span_induction (p := fun x _ =>
    FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), (0 : Fin 1)) • x ∈ pbwFrom C n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, rfl⟩
    exact E_smul_pbw_mem_pbwFrom C n p.1 p.2
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [smul_algebra_smul_comm]
    exact Submodule.smul_mem _ c ha

/-- The span of the classes of the monomials `F^b E^a` is stable under the free algebra. -/
theorem smul_mem_pbwFrom (n : ℤ) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1)) :
    ∀ x ∈ pbwFrom C n, a • x ∈ pbwFrom C n := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro x hx
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ r hx
  | grade1 s =>
    intro x hx
    obtain ⟨e, i⟩ := s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact E_smul_mem_pbwFrom C n hx
    · exact F_smul_mem_pbwFrom C n hx
  | mul a b ha hb =>
    intro x hx
    rw [mul_smul]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [add_smul]
    exact Submodule.add_mem _ (ha x hx) (hb x hx)

/-- The classes of the monomials `F^b E^a` span `U̇ 1_n`. -/
theorem pbwFrom_eq_top (n : ℤ) : pbwFrom C n = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, rfl⟩ := mkFrom_surjective C root coroot (RatFunc ℚ) Udot.indeterminate n y
  have h1 : mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (1 : FreeAlgebra _ _) ∈
      pbwFrom C n :=
    Submodule.subset_span ⟨(0, 0), by simp [pbwFree]⟩
  have h2 := smul_mem_pbwFrom C n a _ h1
  rwa [smul_mkFrom, mul_one] at h2

variable (hd : C.d 0 = 1)

/-- The map from `U̇ 1_n` to `Uext` is injective: a basis of monomials `F^b E^a` goes to the
linearly independent family `F^b E^a 1_n`. -/
theorem fromMap_injective (n : ℤ) : Function.Injective (fromMap C hd n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : x ∈ pbwFrom C n := by
    rw [pbwFrom_eq_top]
    exact Submodule.mem_top
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx'
  have hli : LinearIndependent (RatFunc ℚ) fun p : ℕ × ℕ => F ^ p.1 * E ^ p.2 * idem n :=
    linearIndependent_pbw.comp (fun p : ℕ × ℕ => (p.1, p.2, n))
      (fun p p' h => by simpa [Prod.ext_iff] using h)
  have hl : l = 0 := by
    refine linearIndependent_iff.1 hli l ?_
    rw [Finsupp.linearCombination_apply]
    rw [map_finsuppSum] at hx
    refine Eq.trans (Finsupp.sum_congr fun p _ => ?_) hx
    rw [map_smul, fromMap_mkFrom, wordHom_pbwFree]
  rw [hl, Finsupp.sum_zero_index]

/-- The bridge `1_mu U̇ 1_lam → U̇(sl₂)` is injective. -/
theorem toUdot_injective (lam mu : ℤ) : Function.Injective (toUdot C hd lam mu) := by
  intro x y hxy
  exact Subtype.ext (fromMap_injective C hd lam (congrArg Sl2Dot.Udot.incl hxy))

/-- The values of the bridge on `1_mu' U̇ 1_lam'`, cut by the idempotents `1_mu` on the left and
`1_lam` on the right: unchanged for `(lam', mu') = (lam, mu)`, zero otherwise. -/
theorem idem_mul_incl_toUdot_mul_idem (lam mu lam' mu' : ℤ)
    (y : Udot.Hom C root coroot lam' mu') :
    idem mu * Sl2Dot.Udot.incl (toUdot C hd lam' mu' y) * idem lam =
      if (lam', mu') = (lam, mu) then Sl2Dot.Udot.incl (toUdot C hd lam' mu' y) else 0 := by
  change idem mu * fromMap C hd lam' y.1 * idem lam =
    if (lam', mu') = (lam, mu) then fromMap C hd lam' y.1 else 0
  have h1 : idem mu' * fromMap C hd lam' y.1 = fromMap C hd lam' y.1 :=
    idem_mul_fromMap C hd lam' mu' y.2
  have h2 : fromMap C hd lam' y.1 * idem lam' = fromMap C hd lam' y.1 := by
    obtain ⟨r, hr⟩ := mkFrom_surjective C root coroot (RatFunc ℚ) Udot.indeterminate lam' y.1
    rw [← hr, fromMap_mkFrom, mul_assoc, rels.p_mul_self]
  by_cases hmu : mu = mu'
  · by_cases hlam : lam' = lam
    · subst hmu hlam
      rw [if_pos rfl, h1, h2]
    · rw [if_neg (fun e => hlam (congrArg Prod.fst e)), ← h2, mul_assoc, mul_assoc,
        rels.p_mul_p_of_ne hlam, mul_zero, mul_zero]
  · rw [if_neg (fun e => hmu (congrArg Prod.snd e).symm), ← h1, ← mul_assoc,
      rels.p_mul_p_of_ne hmu, zero_mul, zero_mul]

/-- The map from the algebra assembled from the weight spaces of the rank one idempotented
quantum group to the idempotented form of quantum `sl₂`: the sum of the bridges `toUdot`. -/
noncomputable def totalMap : Udot.Total C root coroot →ₗ[RatFunc ℚ] Sl2Dot.Udot :=
  DirectSum.toModule (RatFunc ℚ) (ℤ × ℤ) Sl2Dot.Udot fun p => toUdot C hd p.1 p.2

/-- The value of `totalMap` on a weight space. -/
theorem totalMap_of (lam mu : ℤ) (x : Udot.Hom C root coroot lam mu) :
    totalMap C hd (DirectSum.of (fun p : ℤ × ℤ => Udot.Hom C root coroot p.1 p.2) (lam, mu) x) =
      toUdot C hd lam mu x :=
  DirectSum.toModule_lof (M := fun p : ℤ × ℤ => Udot.Hom C root coroot p.1 p.2) (RatFunc ℚ)
    (φ := fun p : ℤ × ℤ => toUdot C hd p.1 p.2) (lam, mu) x

/-- Cutting the value of `totalMap` by `1_mu` on the left and `1_lam` on the right gives the
value of the bridge on the component in `1_mu U̇ 1_lam`. -/
theorem idem_mul_incl_totalMap_mul_idem (lam mu : ℤ) (t : Udot.Total C root coroot) :
    idem mu * Sl2Dot.Udot.incl (totalMap C hd t) * idem lam =
      Sl2Dot.Udot.incl (toUdot C hd lam mu (t (lam, mu))) := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, mul_add, add_mul, hx, hy, DirectSum.add_apply, map_add, map_add]
  | of p y =>
    obtain ⟨lam', mu'⟩ := p
    rw [totalMap_of, idem_mul_incl_toUdot_mul_idem]
    by_cases hp : (lam', mu') = (lam, mu)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [if_pos rfl, DirectSum.of_eq_same]
    · rw [if_neg hp, DirectSum.of_eq_of_ne _ _ _ (fun e => hp e.symm), map_zero, map_zero]

/-- The map to `U̇(sl₂)` is injective. -/
theorem totalMap_injective : Function.Injective (totalMap C hd) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine DFinsupp.ext fun p => ?_
  obtain ⟨lam, mu⟩ := p
  have h := idem_mul_incl_totalMap_mul_idem C hd lam mu t
  rw [ht, map_zero, mul_zero, zero_mul] at h
  exact toUdot_injective C hd lam mu
    ((Sl2Dot.Udot.incl_injective (h.symm.trans (map_zero _).symm)).trans (map_zero _).symm)

/-- The map to `U̇(sl₂)` is surjective: its image contains the monomials `F^b E^a 1_n`. -/
theorem totalMap_surjective : Function.Surjective (totalMap C hd) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← Udot.span_pbw, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨b, a, n⟩ := i
  have hmem : mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (pbwFree b a) ∈
      homSubmodule C root coroot (RatFunc ℚ) Udot.indeterminate n (n + wt root (pbwList b a)) :=
    Submodule.subset_span ⟨pbwList b a, rfl, by rw [word_pbwList]⟩
  obtain ⟨y, hy⟩ : ∃ y : Udot.Hom C root coroot n (n + wt root (pbwList b a)),
      y.1 = mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate n (pbwFree b a) :=
    ⟨⟨_, hmem⟩, rfl⟩
  refine ⟨DirectSum.of (fun p : ℤ × ℤ => Udot.Hom C root coroot p.1 p.2)
    (n, n + wt root (pbwList b a)) y, ?_⟩
  rw [totalMap_of]
  refine Sl2Dot.Udot.ext ?_
  change fromMap C hd n y.1 = _
  rw [hy, fromMap_mkFrom, wordHom_pbwFree, Sl2Dot.Udot.incl_of, mul_one]

/-- The bridges of two weight spaces with different middle weights multiply to zero. -/
theorem toUdot_mul_toUdot_of_ne (lam mu mu' nu : ℤ) (hmu : mu' ≠ mu)
    (x : Udot.Hom C root coroot mu nu) (y : Udot.Hom C root coroot lam mu') :
    toUdot C hd mu nu x * toUdot C hd lam mu' y = 0 := by
  refine Sl2Dot.Udot.ext ?_
  rw [map_mul, map_zero]
  have h1 := idem_mul_incl_toUdot_mul_idem C hd mu nu mu nu x
  have h2 := idem_mul_incl_toUdot_mul_idem C hd lam mu' lam mu' y
  rw [if_pos rfl] at h1 h2
  rw [← h1, ← h2, mul_assoc, mul_assoc, ← mul_assoc (idem mu), ← mul_assoc (idem mu),
    rels.p_mul_p_of_ne (fun e => hmu e.symm), zero_mul, zero_mul, mul_zero, mul_zero]

/-- The map to `U̇(sl₂)` is multiplicative. -/
theorem totalMap_mul (x y : Udot.Total C root coroot) :
    totalMap C hd (x * y) = totalMap C hd x * totalMap C hd y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | of p' b =>
      obtain ⟨mu, nu⟩ := p
      obtain ⟨lam, mu'⟩ := p'
      by_cases hm : mu' = mu
      · subst hm
        have h := HomSum.mul_of_of_same (RatFunc ℚ) (Udot.comp C root coroot) lam mu' nu a b
        change totalMap C hd (HomSum.mul (RatFunc ℚ) (Udot.comp C root coroot) _ _) = _
        rw [h, totalMap_of, totalMap_of, totalMap_of]
        exact toUdot_comp C hd lam mu' nu a b
      · have h := HomSum.mul_of_of_ne (RatFunc ℚ) (Udot.comp C root coroot) lam mu mu' nu hm a b
        change totalMap C hd (HomSum.mul (RatFunc ℚ) (Udot.comp C root coroot) _ _) = _
        rw [h, map_zero, totalMap_of, totalMap_of, toUdot_mul_toUdot_of_ne C hd lam mu mu' nu hm]

/-- The algebra assembled from the weight spaces of the rank one idempotented quantum group
(weights `ℤ`, simple root `2`, simple coroot the identity, symmetrizer `1`) is isomorphic, as a
ring without unit, to the idempotented form of quantum `sl₂` cut out of `U_q(sl₂)` with
idempotents adjoined. -/
noncomputable def totalEquiv : Udot.Total C root coroot ≃+* Sl2Dot.Udot :=
  RingEquiv.ofBijective
    ({ toFun := totalMap C hd
       map_mul' := totalMap_mul C hd
       map_zero' := map_zero _
       map_add' := map_add _ } : Udot.Total C root coroot →ₙ+* Sl2Dot.Udot)
    ⟨totalMap_injective C hd, totalMap_surjective C hd⟩

/-- The isomorphism is the map `totalMap`. -/
theorem totalEquiv_apply (t : Udot.Total C root coroot) :
    totalEquiv C hd t = totalMap C hd t :=
  rfl

end UdotSl2

end QuantumGroup
