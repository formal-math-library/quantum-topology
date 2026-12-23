/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorSequences
import Canon.Lemmas.OblomkovRozansky.LinearVanishing
import Canon.Lemmas.OblomkovRozansky.RelativeAugmentation

/-!
# Relative presentations in coordinates

Polynomials cut out their ideal off `D = 0` if a polynomial vanishing on their zeros outside
`D = 0` is brought into their ideal by a power of `D`. Variables do so, and so do they after
adding a product of two further variables, or a polynomial linear in variables free of the others
whose coefficients have `D` in their radical. When the invariant functions of a space are such
polynomials localised at `D`, sequences of this kind give relative presentations.

## Main definitions

* `OblomkovRozansky.CutsOutIdeal`, `OblomkovRozansky.CutsOutRegularly`,
  `OblomkovRozansky.IsInvariantCoordinates`.

## Main results

* `OblomkovRozansky.CutsOutIdeal.insert_linear`, `OblomkovRozansky.cutsOutIdeal_insert_mul`.
* `OblomkovRozansky.CutsOutRegularly.append_linear`, `OblomkovRozansky.CutsOutRegularly.append_mul`.
* `OblomkovRozansky.IsInvariantCoordinates.isRelativePresentation_of_cutsOutRegularly`.
-/

noncomputable section

open MvPolynomial MatrixFactorization RingTheory.Sequence

namespace OblomkovRozansky

section Polynomials

variable {σ : Type*} {B : Type*} [Field B] {D : MvPolynomial σ B}

/-- The polynomials in `s` generate, up to powers of `D`, the polynomials that vanish at their
common zeros outside `D = 0`. -/
def CutsOutIdeal (D : MvPolynomial σ B) (s : Set (MvPolynomial σ B)) : Prop :=
  ∀ p, (∀ x : σ → B, (∀ q ∈ s, eval x q = 0) → eval x D ≠ 0 → eval x p = 0) →
    ∃ m, D ^ m * p ∈ Ideal.span s

/-- Adding a polynomial linear in variables free of the others, whose coefficients have `D` in
their radical with the others. -/
theorem CutsOutIdeal.insert_linear {s : Set (MvPolynomial σ B)} (hs : CutsOutIdeal D s)
    {κ : Type*} (v : κ → σ) (c : κ → MvPolynomial σ B) {g : MvPolynomial σ B}
    (hsv : ∀ k, s ⊆ (freeOf B (v k) : Set (MvPolynomial σ B))) (hc : ∀ k, c k ∈ freeOf B (v k))
    (hr : ∀ k, g - c k * X (v k) ∈ freeOf B (v k)) (hDv : ∀ k, D ∈ freeOf B (v k))
    (hrad : D ∈ (Ideal.span s ⊔ Ideal.span (Set.range c)).radical) :
    CutsOutIdeal D (insert g s) := by
  classical
  intro p hp
  have hsat : ∀ k, ∃ m m', D ^ m' * (c k ^ m * p) ∈ Ideal.span (insert g s) := fun k => by
    obtain ⟨m, p₁, hp₁, hmem⟩ :=
      exists_pow_mul_sub_mem_freeOf (hc k) (hr k) (add_sub_cancel _ _).symm p
    obtain ⟨m', hm'⟩ := hs (c k * p₁) fun x hx hD => by
      rw [map_mul]
      by_cases hcx : eval x (c k) = 0
      · rw [hcx, zero_mul]
      set r := g - c k * X (v k)
      let y := Function.update x (v k) (-(eval x r) / eval x (c k))
      have hy : ∀ q ∈ freeOf B (v k), eval y q = eval x q := fun q hq =>
        eval_update_of_mem_freeOf hq x _
      have hgy : eval y g = 0 := by
        rw [show g = c k * X (v k) + r by simp [r], map_add, map_mul, eval_X, hy _ (hc k),
          hy _ (hr k), show y (v k) = -(eval x r) / eval x (c k) from Function.update_self ..,
          mul_div_cancel₀ _ hcx, neg_add_cancel]
      have hpy : eval y p = 0 := hp y
        (Set.forall_mem_insert.2 ⟨hgy, fun q hq => by rw [hy _ (hsv k hq)]; exact hx q hq⟩)
        (by rwa [hy _ (hDv k)])
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hmem
      have := congrArg (eval y) hq
      rw [map_mul, hgy, mul_zero, map_sub, map_mul, hpy, mul_zero, zero_sub, hy _ hp₁, eq_comm,
        neg_eq_zero] at this
      rw [this, mul_zero]
    refine ⟨m + 1, m', ?_⟩
    rw [show D ^ m' * (c k ^ (m + 1) * p) =
      D ^ m' * c k * (c k ^ m * p - p₁) + D ^ m' * (c k * p₁) by ring]
    exact add_mem (Ideal.mul_mem_left _ _
      (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert g s)) hmem))
      (Ideal.span_mono (Set.subset_insert g s) hm')
  let J : Ideal (MvPolynomial σ B) :=
    { carrier := {a | ∃ m, D ^ m * (a * p) ∈ Ideal.span (insert g s)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m + m', by
        rw [show D ^ (m + m') * ((a + b) * p) = D ^ m' * (D ^ m * (a * p)) +
          D ^ m * (D ^ m' * (b * p)) by ring]
        exact add_mem (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hm')⟩
      smul_mem' := fun r a ⟨m, hm⟩ => ⟨m, by
        rw [show D ^ m * (r • a * p) = r * (D ^ m * (a * p)) by rw [smul_eq_mul]; ring]
        exact Ideal.mul_mem_left _ _ hm⟩ }
  have hle : Ideal.span s ⊔ Ideal.span (Set.range c) ≤ J.radical := by
    refine sup_le ((Ideal.span_le.2 fun q hq => ?_).trans Ideal.le_radical) (Ideal.span_le.2 ?_)
    · exact ⟨0, Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem g hq)))⟩
    · rintro _ ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := hsat k
      exact ⟨m, hm⟩
  obtain ⟨N, M, hM⟩ : D ∈ J.radical := by
    have h := Ideal.radical_mono hle hrad
    rwa [Ideal.radical_idem] at h
  exact ⟨M + N, by rwa [pow_add, mul_assoc]⟩

variable [Infinite B]

/-- Variables cut out their ideal where `D` does not vanish identically. -/
theorem cutsOutIdeal_variables {K : Set σ} (hD : killVars K D ≠ 0) :
    CutsOutIdeal D (X '' K) := fun p hp =>
  ⟨0, by
    rw [pow_zero, one_mul]
    exact mem_span_of_vanishing hD fun x hx =>
      hp x (Set.forall_mem_image.2 fun v hv => by rw [eval_X]; exact hx v hv)⟩

/-- Variables and the product of two others cut out their ideal. -/
theorem cutsOutIdeal_insert_mul {K : Set σ} {v w : σ} (hvw : v ≠ w) (hv : v ∉ K)
    (hDv : killVars (insert v K) D ≠ 0) (hDw : killVars (insert w K) D ≠ 0) :
    CutsOutIdeal D (insert (X v * X w) (X '' K)) := by
  intro p hp
  refine ⟨0, ?_⟩
  rw [pow_zero, one_mul]
  have key : ∀ u, (u = v ∨ u = w) → killVars (insert u K) D ≠ 0 →
      p ∈ Ideal.span (X '' insert u K) := fun u hu hD =>
    mem_span_of_vanishing hD fun x hx => hp x (Set.forall_mem_insert.2 ⟨by
      rcases hu with rfl | rfl <;> simp [hx _ (Set.mem_insert _ _)],
      Set.forall_mem_image.2 fun q hq => by rw [eval_X]; exact hx q (Set.mem_insert_of_mem _ hq)⟩)
  have hpv := key v (Or.inl rfl) hDv
  rw [Set.image_insert_eq, Ideal.mem_span_insert] at hpv
  obtain ⟨a, q, hq, rfl⟩ := hpv
  have hav : a * X v ∈ Ideal.span (X '' insert w K) := by
    simpa using Ideal.sub_mem _ (key w (Or.inr rfl) hDw)
      (Ideal.span_mono (Set.image_mono (Set.subset_insert w K)) hq)
  have hker : Ideal.span (X '' insert w K) ≤
      RingHom.ker (killVars (B := B) (insert w K)).toRingHom := by
    refine Ideal.span_le.2 (Set.forall_mem_image.2 fun u hu => ?_)
    have hu' : u ∉ (insert w K)ᶜ := fun h => h hu
    show killVars (insert w K) (X u) = 0
    rw [killVars, aeval_X, Set.indicator_of_notMem hu']
  have ha : killVars (insert w K) a = 0 := by
    have h : killVars (insert w K) (a * X v) = 0 := hker hav
    rw [map_mul, killVars_X_of_notMem (by simp [hvw, hv])] at h
    exact (mul_eq_zero.1 h).resolve_right (X_ne_zero v)
  obtain ⟨a', q', hq', e⟩ : ∃ a' q', q' ∈ Ideal.span (X '' K) ∧ a = a' * X w + q' := by
    have h := sub_killVars_mem (insert w K) a
    rw [ha, sub_zero, Set.image_insert_eq, Ideal.mem_span_insert] at h
    exact h
  rw [Ideal.span_insert, e, show (a' * X w + q') * X v + q =
    a' * (X v * X w) + (X v * q' + q) by ring]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    (add_mem (Ideal.mul_mem_left _ _ hq') hq)

/-- The list cuts out its ideal off `D = 0` and is a regular sequence up to powers of `D`. -/
structure CutsOutRegularly (D : MvPolynomial σ B) (L : List (MvPolynomial σ B)) : Prop where
  cutsOut : CutsOutIdeal D {q | q ∈ L}
  regular : ∀ (i : ℕ) (hi : i < L.length) (h : MvPolynomial σ B),
    L[i] * h ∈ Ideal.ofList (L.take i) → ∃ n, D ^ n * h ∈ Ideal.ofList (L.take i)

omit [Infinite B] in
/-- Regularity up to powers of a list with one more member. -/
theorem regular_append_singleton {L : List (MvPolynomial σ B)} {g : MvPolynomial σ B}
    (hL : ∀ (i : ℕ) (hi : i < L.length) (h : MvPolynomial σ B),
      L[i] * h ∈ Ideal.ofList (L.take i) → ∃ n, D ^ n * h ∈ Ideal.ofList (L.take i))
    (hg : ∀ h, g * h ∈ Ideal.ofList L → ∃ n, D ^ n * h ∈ Ideal.ofList L) (i : ℕ)
    (hi : i < (L ++ [g]).length) (h : MvPolynomial σ B)
    (hmem : (L ++ [g])[i] * h ∈ Ideal.ofList ((L ++ [g]).take i)) :
    ∃ n, D ^ n * h ∈ Ideal.ofList ((L ++ [g]).take i) := by
  rw [List.length_append, List.length_singleton] at hi
  rcases (show i < L.length ∨ i = L.length by omega) with hi' | rfl
  · rw [List.getElem_append_left hi', List.take_append_of_le_length hi'.le] at hmem
    rw [List.take_append_of_le_length hi'.le]
    exact hL i hi' h hmem
  · rw [List.getElem_append_right le_rfl, List.take_left] at hmem
    rw [List.take_left]
    exact hg h (by simpa using hmem)

omit [Infinite B] in
theorem setOf_mem_append_singleton {α : Type*} (L : List α) (g : α) :
    {q | q ∈ L ++ [g]} = insert g {q | q ∈ L} := by
  ext q
  simp [or_comm]

/-- Variables cut out their ideal regularly. -/
theorem cutsOutRegularly_variables {L : List σ} (hL : L.Nodup)
    (hD : killVars {v | v ∈ L} D ≠ 0) : CutsOutRegularly D (L.map X) where
  cutsOut := by
    rw [show {q | q ∈ L.map (X (R := B))} = X '' {v | v ∈ L} by ext; simp]
    exact cutsOutIdeal_variables hD
  regular i hi h hmem := by
    have key := exists_pow_mul_mem_of_variables (D := D) hL (tail := []) (by simp)
    simp only [List.append_nil] at key
    exact key i hi h hmem

omit [Infinite B] in
/-- Appending a polynomial linear in variables free of the others, whose coefficients have `D` in
their radical with the others. -/
theorem CutsOutRegularly.append_linear {L : List (MvPolynomial σ B)} (hL : CutsOutRegularly D L)
    {κ : Type*} (v : κ → σ) (c : κ → MvPolynomial σ B) {g : MvPolynomial σ B}
    (hLv : ∀ k, ∀ q ∈ L, q ∈ freeOf B (v k)) (hc : ∀ k, c k ∈ freeOf B (v k))
    (hr : ∀ k, g - c k * X (v k) ∈ freeOf B (v k)) (hDv : ∀ k, D ∈ freeOf B (v k))
    (hrad : D ∈ (Ideal.ofList L ⊔ Ideal.span (Set.range c)).radical) :
    CutsOutRegularly D (L ++ [g]) where
  cutsOut := by
    rw [setOf_mem_append_singleton]
    exact hL.cutsOut.insert_linear v c hLv hc hr hDv hrad
  regular := regular_append_singleton hL.regular fun _ hmem =>
    exists_pow_mul_mem_of_linear_family v c hLv hc hr hrad hmem

omit [Infinite B] in
/-- Appending polynomials each linear, with coefficient a divisor of `D`, in a variable of its
own free of the others. -/
theorem CutsOutRegularly.append_translations {L : List (MvPolynomial σ B)}
    (hL : CutsOutRegularly D L) {α : Type*} {l : List α} (hl : l.Nodup) (v : α → σ)
    (c g : α → MvPolynomial σ B) (hc : ∀ a ∈ l, c a ∣ D)
    (hcv : ∀ a ∈ l, c a ∈ freeOf B (v a)) (hLv : ∀ a ∈ l, ∀ q ∈ L, q ∈ freeOf B (v a))
    (hgv : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → g b ∈ freeOf B (v a))
    (hr : ∀ a ∈ l, g a - c a * X (v a) ∈ freeOf B (v a)) (hDv : ∀ a ∈ l, D ∈ freeOf B (v a)) :
    CutsOutRegularly D (L ++ l.map g) := by
  induction l using List.reverseRecOn with
  | nil => simpa using hL
  | append_singleton l a ih =>
    obtain ⟨hl', -, hal⟩ := List.nodup_append.1 hl
    have hsub : ∀ b ∈ l, b ∈ l ++ [a] := fun b hb => List.mem_append_left _ hb
    have ha : a ∈ l ++ [a] := by simp
    have h := ih hl' (fun b hb => hc b (hsub b hb)) (fun b hb => hcv b (hsub b hb))
      (fun b hb => hLv b (hsub b hb)) (fun b hb b' hb' => hgv b (hsub b hb) b' (hsub b' hb'))
      (fun b hb => hr b (hsub b hb)) fun b hb => hDv b (hsub b hb)
    rw [List.map_append, List.map_singleton, ← List.append_assoc]
    refine h.append_linear (κ := Unit) (fun _ => v a) (fun _ => c a) (fun _ q hq => ?_)
      (fun _ => hcv a ha) (fun _ => hr a ha) (fun _ => hDv a ha)
      (Ideal.le_radical (Ideal.mem_sup_right (Ideal.mem_of_dvd _ (hc a ha)
        (Ideal.subset_span ⟨(), rfl⟩))))
    rcases List.mem_append.1 hq with hq | hq
    · exact hLv a ha q hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      exact hgv a ha b (hsub b hb) (hal b hb a (by simp)).symm

/-- Variables followed by the product of two others. -/
theorem CutsOutRegularly.append_mul {L : List σ} (hL : CutsOutRegularly D (L.map X)) {v w : σ}
    (hvw : v ≠ w) (hv : v ∉ L) (hw : w ∉ L) (hDv : killVars (insert v {u | u ∈ L}) D ≠ 0)
    (hDw : killVars (insert w {u | u ∈ L}) D ≠ 0) :
    CutsOutRegularly D (L.map X ++ [X v * X w]) where
  cutsOut := by
    rw [setOf_mem_append_singleton,
      show {q | q ∈ L.map (X (R := B))} = X '' {u | u ∈ L} by ext; simp]
    exact cutsOutIdeal_insert_mul hvw hv hDv hDw
  regular := regular_append_singleton hL.regular fun h hmem => ⟨0, by
    have he : Ideal.ofList (L.map (X (R := B))) = Ideal.span (X '' {u | u ∈ L}) :=
      congrArg Ideal.span (by ext; simp)
    rw [he] at hmem ⊢
    rw [pow_zero, one_mul]
    refine mem_span_of_vanishing (D := X v * X w) ?_ fun x hx hne => ?_
    · rw [map_mul, killVars_X_of_notMem (by exact hv), killVars_X_of_notMem (by exact hw)]
      exact mul_ne_zero (X_ne_zero v) (X_ne_zero w)
    · refine (mul_eq_zero.1 ?_).resolve_left hne
      rw [← map_mul]
      have hle : Ideal.span (X '' {u | u ∈ L}) ≤ RingHom.ker (eval x) :=
        Ideal.span_le.2 (Set.forall_mem_image.2 fun u hu => by simpa using hx u hu)
      exact hle hmem⟩

end Polynomials

/-- Along a weakly regular sequence, a chain that is a cycle modulo the ideal of a prefix, in
degree zero lying in the ideal of the whole, is a boundary modulo the ideal of the prefix. -/
theorem exists_contraction_sub_mem {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {U : List R} {l : List ι} (hl : l.Nodup) (hall : ∀ a, a ∈ l) {row : ι → R}
    (hreg : IsWeaklyRegular R (U ++ l.map row)) {j : ℕ} {c : Finset ι → R}
    (hsupp : ∀ A, A.card ≠ j → c A = 0)
    (hzero : j = 0 → c ∅ ∈ Ideal.ofList (U ++ l.map row))
    (hcycle : j ≠ 0 → ∀ B, B.card + 1 = j →
      KoszulForms.contraction row Finset.univ c B ∈ Ideal.ofList U) :
    ∃ y : Finset ι → R, (∀ A, A.card ≠ j + 1 → y A = 0) ∧
      ∀ B, KoszulForms.contraction row Finset.univ y B - c B ∈ Ideal.ofList U := by
  classical
  set N : Submodule R R := Ideal.ofList U • ⊤ with hN
  have hN' : ∀ x, x ∈ N ↔ x ∈ Ideal.ofList U := fun x => by rw [hN, smul_eq_mul, Ideal.mul_top]
  have hregM : IsWeaklyRegular (R ⧸ N) (l.map row) :=
    ((isWeaklyRegular_append_iff R U (l.map row)).1 hreg).2
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a => by simp [hall a]
  have hmk : ∀ (Y : Finset ι → R) B, KoszulForms.contraction row Finset.univ (fun A => N.mkQ (Y A))
      B = N.mkQ (KoszulForms.contraction row Finset.univ Y B) := fun Y B => by
    rw [KoszulForms.contraction_apply, KoszulForms.contraction_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul, map_smul]
  let C : Finset ι → R ⧸ N := fun A => N.mkQ (c A)
  have hC : KoszulForms.IsSupported l.toFinset j C := fun A hA => by
    simp only [C]
    rw [hsupp A fun e => hA ⟨by simp [huniv], e⟩, map_zero]
  obtain ⟨Y, hY, hYC⟩ : ∃ Y, KoszulForms.IsSupported l.toFinset (j + 1) Y ∧
      KoszulForms.contraction row l.toFinset Y = C := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hc := hzero rfl
      rw [Ideal.ofList_append, Submodule.mem_sup] at hc
      obtain ⟨u, hu, q, hq, e⟩ := hc
      have hmem : C ∅ ∈ Ideal.ofList (l.map row) • (⊤ : Submodule R (R ⧸ N)) := by
        have e' : C ∅ = q • N.mkQ 1 := by
          show N.mkQ (c ∅) = _
          rw [← e, map_add, ← map_smul, smul_eq_mul, mul_one, add_eq_right, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, hN']
          exact hu
        rw [e']
        exact Submodule.smul_mem_smul hq Submodule.mem_top
      obtain ⟨Y, hY, e'⟩ := KoszulForms.exists_eq_contraction_empty row l hmem
      refine ⟨Y, hY, funext fun B => ?_⟩
      rcases Finset.eq_empty_or_nonempty B with rfl | hB
      · exact e'
      · rw [(hY.contraction row).eq_zero fun _ h => hB.card_pos.ne' h,
          hC.eq_zero fun _ h => hB.card_pos.ne' h]
    · refine KoszulForms.exists_contraction_eq row hl hregM hj.ne' hC (funext fun B => ?_)
      rw [huniv, hmk, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hN']
      by_cases hB : B.card + 1 = j
      · exact hcycle hj.ne' B hB
      · rw [show KoszulForms.contraction row Finset.univ c B = 0 from
          Finset.sum_eq_zero fun a ha => by
            rw [hsupp _ fun e => hB ?_, smul_zero, smul_zero]
            rw [← e, Finset.card_insert_of_notMem (Finset.mem_sdiff.1 ha).2]]
        exact zero_mem _
  choose y hy using fun A => Submodule.mkQ_surjective N (Y A)
  refine ⟨fun A => if A.card = j + 1 then y A else 0, fun A hA => if_neg hA, fun B => ?_⟩
  rw [← hN', ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ← hmk, sub_eq_zero]
  refine Eq.trans ?_ (congrFun hYC B)
  rw [huniv]
  refine congrFun (congrArg _ (_root_.funext fun A => ?_)) B
  by_cases hA : A.card = j + 1
  · rw [if_pos hA, hy]
  · rw [if_neg hA, map_zero, hY.eq_zero fun _ h => hA h]

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {σ : Type}

/-- The invariant functions are the polynomials `φ` localised at `D`, and every tuple outside
`D = 0` is the coordinates of a point. -/
structure IsInvariantCoordinates (φ : MvPolynomial σ ℂ →ₐ[ℂ] S.leftInvariants)
    (D : MvPolynomial σ ℂ) : Prop where
  localization : @IsLocalization.Away _ _ D S.leftInvariants _ φ.toRingHom.toAlgebra
  exists_point : ∀ x : σ → ℂ, eval x D ≠ 0 → ∃ z, ∀ p, (φ p : S.Point → ℂ) z = eval x p

namespace IsInvariantCoordinates

variable {φ : MvPolynomial σ ℂ →ₐ[ℂ] S.leftInvariants} {D : MvPolynomial σ ℂ}
  (hφ : IsInvariantCoordinates φ D)
include hφ

theorem isUnit_det : IsUnit (φ D) := by
  let := φ.toRingHom.toAlgebra
  have := hφ.localization
  exact IsLocalization.Away.algebraMap_isUnit (S := S.leftInvariants) D

/-- The invariant functions vanishing on the common zeros of polynomials that cut out their ideal
are in the ideal of their functions. -/
theorem mem_ofList {U : List (MvPolynomial σ ℂ)} (hU : CutsOutIdeal D {q | q ∈ U})
    {a : S.leftInvariants}
    (ha : ∀ z, (∀ q ∈ U, (φ q : S.Point → ℂ) z = 0) → (a : S.Point → ℂ) z = 0) :
    a ∈ Ideal.ofList (U.map φ) := by
  let := φ.toRingHom.toAlgebra
  have := hφ.localization
  obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj D a
  change a * φ D ^ k = φ p at hp
  obtain ⟨m, hm⟩ := hU p fun x hx hD => by
    obtain ⟨z, hz⟩ := hφ.exists_point x hD
    have h := congrFun (congrArg Subtype.val hp) z
    rw [← hz p, ← h]
    show (a : S.Point → ℂ) z * _ = 0
    rw [ha z fun q hq => (hz q).trans (hx q hq), zero_mul]
  have hmap := Ideal.mem_map_of_mem φ hm
  rw [Ideal.map_span, map_mul, map_pow, ← hp, mul_left_comm, ← pow_add] at hmap
  refine (Ideal.mul_unit_mem_iff_mem _ (hφ.isUnit_det.pow (m + k))).1 ?_
  rw [Ideal.ofList]
  refine Ideal.span_mono ?_ hmap
  rintro _ ⟨q, hq, rfl⟩
  exact List.mem_map_of_mem hq

omit hφ in
theorem eval_eq_zero_of_associated {a b : S.leftInvariants} (h : Associated a b) {z : S.Point}
    (ha : (a : S.Point → ℂ) z = 0) : (b : S.Point → ℂ) z = 0 := by
  obtain ⟨u, rfl⟩ := h
  show (a : S.Point → ℂ) z * _ = 0
  rw [ha, zero_mul]

omit hφ in
theorem eval_eq_zero_of_mem_ofList {U : List (MvPolynomial σ ℂ)} {z : S.Point}
    (hz : ∀ q ∈ U, (φ q : S.Point → ℂ) z = 0) {a : S.leftInvariants}
    (ha : a ∈ Ideal.ofList (U.map φ)) : (a : S.Point → ℂ) z = 0 := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    exact hz q hq
  | zero => rfl
  | add a b _ _ ha hb =>
    show (a : S.Point → ℂ) z + (b : S.Point → ℂ) z = 0
    rw [ha, hb, add_zero]
  | smul r a _ ha =>
    show (r : S.Point → ℂ) z * (a : S.Point → ℂ) z = 0
    rw [ha, mul_zero]

omit hφ in
theorem ofList_le_ofList (U : List (MvPolynomial σ ℂ)) {ι : Type*} {l : List ι}
    (E : ι → MvPolynomial σ ℂ) {row : ι → S.leftInvariants}
    (hE : ∀ a, Associated (φ (E a)) (row a)) :
    Ideal.ofList ((U ++ l.map E).map φ) ≤ Ideal.ofList (U.map φ ++ l.map row) := by
  refine Ideal.span_le.2 fun x hx => ?_
  change x ∈ (U ++ l.map E).map φ at hx
  rw [List.map_append, List.map_map] at hx
  rcases List.mem_append.1 hx with h | h
  · exact Ideal.subset_span (List.mem_append_left _ h)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    obtain ⟨w, hw⟩ := hE a
    exact (Ideal.mul_unit_mem_iff_mem _ w.isUnit).1
      (hw.symm ▸ Ideal.subset_span (List.mem_append_right _ (List.mem_map_of_mem ha)))

/-- Polynomials that extend, in a weakly regular way, polynomials cutting out the ideal of `Z₁`
to polynomials cutting out that of `Z₂` give a relative presentation. -/
theorem isRelativePresentation {Z₁ Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type}
    [Fintype ι] [LinearOrder ι] {row : ι → S.leftInvariants} (U : List (MvPolynomial σ ℂ))
    {l : List ι} (hl : l.Nodup) (hall : ∀ a, a ∈ l) (E : ι → MvPolynomial σ ℂ)
    (hE : ∀ a, Associated (φ (E a)) (row a))
    (hZ₁ : ∀ z, z ∈ Z₁ ↔ ∀ q ∈ U, (φ q : S.Point → ℂ) z = 0)
    (hZ₂ : ∀ z, z ∈ Z₂ ↔ z ∈ Z₁ ∧ ∀ a, (row a : S.Point → ℂ) z = 0)
    (hU : CutsOutIdeal D {q | q ∈ U}) (hUE : CutsOutIdeal D {q | q ∈ U ++ l.map E})
    (hreg : IsWeaklyRegular S.leftInvariants ((U ++ l.map E).map φ)) :
    IsRelativePresentation S Z₁ Z₂ row where
  le _ hz := ((hZ₂ _).1 hz).1
  vanishes a _ hz := ((hZ₂ _).1 hz).2 a
  exact j c hsupp hzero hcycle := by
    have hval : ∀ (Y : Finset ι → S.leftInvariants) B z,
        (KoszulForms.contraction row Finset.univ Y B).1 z =
          KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
            (fun A => (Y A : S.Point → ℂ) z) B := fun Y B z => by
      simp [KoszulForms.contraction_apply, Finset.sum_apply]
    have hreg' : IsWeaklyRegular S.leftInvariants (U.map φ ++ l.map row) := by
      refine isWeaklyRegular_of_associated ?_ hreg
      rw [List.map_append, List.map_map]
      refine List.rel_append (List.forall₂_same.2 fun x _ => Associated.refl x) ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun a _ => hE a
    obtain ⟨y, hy, hyc⟩ := exists_contraction_sub_mem hl hall hreg' hsupp
      (fun hj => ofList_le_ofList U E hE (hφ.mem_ofList hUE fun z hz => hzero hj z ((hZ₂ z).2
        ⟨(hZ₁ z).2 fun q hq => hz q (List.mem_append_left _ hq), fun a => eval_eq_zero_of_associated
          (hE a) (hz _ (List.mem_append_right _ (List.mem_map_of_mem (hall a))))⟩)))
      fun hj B hB => hφ.mem_ofList hU fun z hz =>
        (hval c B z).trans (hcycle hj z ((hZ₁ z).2 hz) B hB)
    refine ⟨y, hy, fun z hz B _ => ?_⟩
    rw [← hval, ← sub_eq_zero]
    exact eval_eq_zero_of_mem_ofList (fun q hq => (hZ₁ z).1 hz q hq) (hyc B)

/-- A regularly cutting list extending one that cuts out `Z₁` to one that cuts out `Z₂` gives a
relative presentation. -/
theorem isRelativePresentation_of_cutsOutRegularly
    {Z₁ Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → S.leftInvariants} {U : List (MvPolynomial σ ℂ)} (hU : CutsOutRegularly D U)
    {l : List ι} (hl : l.Nodup) (hall : ∀ a, a ∈ l) {E : ι → MvPolynomial σ ℂ}
    (hUE : CutsOutRegularly D (U ++ l.map E)) (hE : ∀ a, Associated (φ (E a)) (row a))
    (hZ₁ : ∀ z, z ∈ Z₁ ↔ ∀ q ∈ U, (φ q : S.Point → ℂ) z = 0)
    (hZ₂ : ∀ z, z ∈ Z₂ ↔ z ∈ Z₁ ∧ ∀ a, (row a : S.Point → ℂ) z = 0) :
    IsRelativePresentation S Z₁ Z₂ row := by
  let := φ.toRingHom.toAlgebra
  have := hφ.localization
  exact hφ.isRelativePresentation U hl hall E hE hZ₁ hZ₂ hU.cutsOut hUE.cutsOut
    (isWeaklyRegular_map_of_pow (D := D) S.leftInvariants _ hUE.regular)

end IsInvariantCoordinates

end OblomkovRozansky
