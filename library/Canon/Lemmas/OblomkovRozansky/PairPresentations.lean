/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorEquations
import Canon.Lemmas.OblomkovRozansky.PairLoci
import Canon.Lemmas.OblomkovRozansky.WindowRegularity

/-!
# The equations of the images of two crossings present them

In the coordinates `X̃ = g₁⁻¹ X g₁`, `g₁`, `u = g₁⁻¹ g₂`, `Y₁`, `Y₂` the equations of the image of
two crossings are coordinates but two, or three for adjacent crossings the last one first, and
these are, up to the unit `det u`, polynomials linear in entries of `X̃` or, for the entry of `u⁻¹`
between the outer strands, a minor of `u`.  Hence they are weakly regular and generate the ideal of
their common zeros.

## Main results

* `OblomkovRozansky.exists_isInvariantPresentation_farPairRow`,
  `OblomkovRozansky.exists_isInvariantPresentation_ascendingPairRow`,
  `OblomkovRozansky.exists_isInvariantPresentation_descendingPairRow`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

variable {n : ℕ}

/-- Appending a sum of terms linear in variables free of the others and of the coefficients. -/
theorem CutsOutRegularly.append_sum {σ : Type*} {B : Type*} [Field B] {D : MvPolynomial σ B}
    {L : List (MvPolynomial σ B)} (hL : CutsOutRegularly D L) {m : ℕ} {v : Fin m → σ}
    (hv : Function.Injective v) (c : Fin m → MvPolynomial σ B) (r : MvPolynomial σ B)
    (hLv : ∀ k, ∀ q ∈ L, q ∈ freeOf B (v k)) (hc : ∀ k l, c k ∈ freeOf B (v l))
    (hr : ∀ k, r ∈ freeOf B (v k)) (hDv : ∀ k, D ∈ freeOf B (v k))
    (hrad : D ∈ (Ideal.ofList L ⊔ Ideal.span (Set.range c)).radical) :
    CutsOutRegularly D (L ++ [r + ∑ k, c k * X (v k)]) :=
  hL.append_linear v c hLv (fun k => hc k k) (fun k => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_assoc, add_sub_cancel_left]
    exact add_mem (hr k) (sum_mem fun l hl => mul_mem (hc l k)
      (X_mem_freeOf fun e => Finset.ne_of_mem_erase hl (hv e)))) hDv hrad

/-- The variables of the roots outside a list. -/
def otherRootVars (S : List (Root n 2)) : List (ConfigVar n 2) :=
  (Finset.univ.filter (· ∉ S)).toList.map rootVar

variable {S : List (Root n 2)}

theorem mem_otherRootVars {v : ConfigVar n 2} :
    v ∈ otherRootVars S ↔ ∃ a ∉ S, rootVar a = v := by
  simp [otherRootVars]

theorem cutsOutRegularly_otherRootVars (S : List (Root n 2)) :
    CutsOutRegularly (detProduct n 2) ((otherRootVars S).map X) :=
  cutsOutRegularly_variables ((Finset.nodup_toList _).map rootVar_injective)
    (killVars_detProduct_ne_zero fun _ hv =>
      let ⟨a, _, e⟩ := mem_otherRootVars.1 hv
      ⟨a, e⟩)

theorem inl_notMem_otherRootVars {k l : Fin n} (h : k ≤ l) :
    (.inl (k, l) : ConfigVar n 2) ∉ otherRootVars S := fun hm =>
  let ⟨a, _, e⟩ := mem_otherRootVars.1 hm
  notMem_range_rootVar_of_inl h ⟨a, e⟩

theorem transitionVar_notMem_otherRootVars {k l : Fin n}
    (h : k ≤ l ∨ ∃ a ∈ S, rootVar a = transitionVar k l) :
    transitionVar k l ∉ otherRootVars S := fun hm => by
  obtain ⟨a, ha, e⟩ := mem_otherRootVars.1 hm
  rcases h with h | ⟨b, hb, e'⟩
  · rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with hc | hc <;> simp [rootVar, hc] at e
    obtain ⟨rfl, rfl⟩ := e
    exact absurd a.row_lt_col (not_lt.2 h)
  · exact ha (rootVar_injective (e.trans e'.symm) ▸ hb)

theorem transitionVar_mem_otherRootVars {k l : Fin n} (h : l < k)
    (hS : ∀ a ∈ S, a.col = k → a.row ≠ l) : transitionVar k l ∈ otherRootVars S :=
  mem_otherRootVars.2 ⟨⟨1, l, k, h⟩, fun hm => hS _ hm rfl rfl, if_neg (by simp)⟩

/-- Equations of the unit outside a list, and on it invariant units times functions given by
polynomials in the straightened coordinates that with the other variables cut out their ideal
regularly, present their common zeros. -/
theorem exists_isInvariantPresentation_of_cutsOutRegularly
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
    (hmem : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants)
    (hZ : ∀ z, z ∈ Z ↔ ∀ a, row a z = 0) (hS : S.Nodup) (hoff : ∀ a ∉ S, row a = unitRow a)
    (poly : Root n 2 → MvPolynomial (ConfigVar n 2) ℂ)
    {s : Root n 2 → (configurationSpace n 2).leftInvariants} (hs : ∀ a, IsUnit (s a))
    (hpoly : ∀ a ∈ S, ∀ z : (configurationSpace n 2).Point,
      eval (fun v => coordValue v (straighten z)) (poly a) = (s a).1 z * row a z)
    (hcut : CutsOutRegularly (detProduct n 2) ((otherRootVars S).map X ++ S.map poly)) :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) Z (fun a => ⟨row a, hmem a⟩) l
      (coordinateSection 0).retraction := by
  classical
  let _ := coordinateAlgebra n 2
  have := isLocalization_configRing n 2
  let s' : Root n 2 → (configurationSpace n 2).leftInvariants := fun a =>
    if a ∈ S then s a else 1
  have hs' : ∀ a, IsUnit (s' a) := fun a => by
    by_cases h : a ∈ S <;> simp [s', h, hs]
  let T := (Finset.univ.filter (· ∉ S)).toList
  have hT : ∀ a, a ∈ T ↔ a ∉ S := fun a => by simp [T]
  let E : Root n 2 → MvPolynomial (ConfigVar n 2) ℂ := fun a =>
    if a ∈ S then poly a else X (rootVar a)
  have hl : (T ++ S).map E = (otherRootVars S).map X ++ S.map poly := by
    rw [List.map_append, otherRootVars, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun a ha => if_neg ((hT a).1 ha))
      (List.map_congr_left fun a ha => if_pos ha)
  have hall : ∀ a, a ∈ T ++ S := fun a =>
    List.mem_append.2 ((em (a ∈ S)).symm.imp_left (hT a).2)
  have h := isInvariantPresentation_of_coordinates (Z := Z)
    (row := fun a => s' a * ⟨row a, hmem a⟩) E (fun a z => ?_) (fun z => ?_)
    (List.nodup_append.2 ⟨Finset.nodup_toList _, hS, fun a ha b hb e => (hT a).1 ha (e ▸ hb)⟩)
    hall (isWeaklyRegular_map_of_pow (D := detProduct n 2) (configRing n 2) _ ?_) fun p hp => ?_
  rotate_left
  · by_cases ha : a ∈ S
    · simp only [E, s', if_pos ha]
      exact hpoly a ha z
    · simp only [E, s', if_neg ha, one_mul, eval_X, hoff a ha]
      exact eval_rootVar a z
  · rw [hZ]
    refine forall_congr' fun a => ⟨fun ha => ?_, fun ha => ?_⟩
    · show (s' a).1 z * row a z = 0
      rw [ha, mul_zero]
    · obtain ⟨b, hb⟩ := (hs' a).exists_right_inv
      refine (mul_eq_zero.1 (ha : (s' a).1 z * row a z = 0)).resolve_left fun h0 => ?_
      have := congrArg (fun f : (configurationSpace n 2).leftInvariants => f.1 z) hb
      simp [h0] at this
  · rw [hl]
    exact hcut.regular
  · obtain ⟨m, hm⟩ := hcut.cutsOut p fun x hx => hp x fun a => hx (E a) <| by
      rw [Set.mem_ofPred_eq, ← hl]
      exact List.mem_map_of_mem (hall a)
    refine ⟨m, Ideal.span_mono (fun q hq => ?_) hm⟩
    rw [Set.mem_ofPred_eq, ← hl] at hq
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨a, rfl⟩
  have hassoc : List.Forall₂ Associated
      ((T ++ S).map fun a => (⟨(s' a * ⟨row a, hmem a⟩).1, (s' a * ⟨row a, hmem a⟩).2.1⟩ :
        (configurationSpace n 2).ring))
      ((T ++ S).map fun a => (⟨row a, (hmem a).1⟩ : (configurationSpace n 2).ring)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro a _
    obtain ⟨b, hb⟩ := (hs' a).exists_right_inv
    have hu : IsUnit (⟨(s' a).1, (s' a).2.1⟩ : (configurationSpace n 2).ring) :=
      IsUnit.of_mul_eq_one ⟨b.1, b.2.1⟩ (Subtype.ext (congrArg Subtype.val hb :))
    exact (associated_unit_mul_left _ _ hu :
      Associated ((⟨(s' a).1, (s' a).2.1⟩ : (configurationSpace n 2).ring) * ⟨row a, (hmem a).1⟩)
        _)
  refine ⟨T ++ S, h.nodup, h.mem, h.retract, isWeaklyRegular_of_associated hassoc h.regular,
    fun a z hz => (hZ z).1 hz a, fun a ha hinv => ?_⟩
  refine Submodule.smul_mono_left (Ideal.span_le.2 fun q hq => ?_) (h.mem_span a ha hinv)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hq : q ∈ List.map _ _)
  refine Ideal.mul_mem_left _ (⟨(s' b).1, (s' b).2.1⟩ : (configurationSpace n 2).ring)
    (b := ⟨row b, (hmem b).1⟩) (Ideal.subset_span ?_)
  exact List.mem_map.2 ⟨b, hb, rfl⟩

/-! ### The polynomials -/

attribute [local instance] invariantAlgebra in
/-- The determinant of `u` is an invariant unit. -/
theorem isUnit_invariantHom_det : IsUnit (invariantHom n (varMatrix ℂ uVar).det) :=
  haveI := isLocalization_leftInvariants n
  IsLocalization.Away.algebraMap_isUnit (varMatrix ℂ (uVar (n := n))).det

theorem coordValue_inl_straighten (k l : Fin n) (z : (configurationSpace n 2).Point) :
    coordValue (.inl (k, l)) (straighten z) = framedX z k l :=
  rfl

theorem coordValue_transitionVar_straighten (k l : Fin n)
    (z : (configurationSpace n 2).Point) :
    coordValue (transitionVar k l) (straighten z) = transition z k l := by
  simp [coordValue, straighten, transition]

/-- The variables of `u` take the values of `u`. -/
theorem map_varMatrix_transitionVar (z : (configurationSpace n 2).Point) :
    (varMatrix ℂ (transitionVar (n := n))).map (eval fun v => coordValue v (straighten z)) =
      transition z := by
  ext k l
  exact (eval_X _).trans (coordValue_transitionVar_straighten k l z)

/-- The adjugate of the variables of `u` takes the values of `det u • u⁻¹`. -/
theorem map_adjugate_transitionVar (z : (configurationSpace n 2).Point) :
    (varMatrix ℂ (transitionVar (n := n))).adjugate.map
      (eval fun v => coordValue v (straighten z)) = (transition z).det • transitionInv z := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply,
    map_varMatrix_transitionVar, ← Matrix.mul_one (transition z).adjugate,
    ← transition_mul_transitionInv z, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]

theorem eval_adjugate_transitionVar (z : (configurationSpace n 2).Point) (k l : Fin n) :
    eval (fun v => coordValue v (straighten z)) ((varMatrix ℂ transitionVar).adjugate k l) =
      (transition z).det * transitionInv z k l :=
  congrFun (congrFun (map_adjugate_transitionVar z) k) l

theorem adjugate_transitionVar_mem_freeOf (k l : Fin n) (p : Fin n × Fin n) :
    (varMatrix ℂ transitionVar).adjugate k l ∈ freeOf ℂ (.inl p : ConfigVar n 2) :=
  adjugate_mem _ (fun _ _ => X_mem_freeOf (by simp)) k l

theorem eval_crossingPolynomial (i : Fin (n - 1)) (z : (configurationSpace n 2).Point) :
    eval (fun v => coordValue v (straighten z)) (crossingPolynomial i) =
      crossingRow i (crossingRoot i) z := by
  simp [crossingRow_crossingRoot, crossingPolynomial, coordValue, straighten, transition]

theorem crossingPolynomial_mem_freeOf (i : Fin (n - 1)) {p : Fin n × Fin n}
    (h₁ : p ≠ (leftStrand i, leftStrand i)) (h₂ : p ≠ (rightStrand i, rightStrand i))
    (h₃ : p ≠ (leftStrand i, rightStrand i)) :
    crossingPolynomial i ∈ freeOf ℂ (.inl p : ConfigVar n 2) :=
  add_mem (mul_mem (X_mem_freeOf (by simp)) (sub_mem (X_mem_freeOf (by simpa using h₁.symm))
    (X_mem_freeOf (by simpa using h₂.symm))))
    (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (by simpa using h₃.symm)))

/-- Appending the equation of a crossing. -/
theorem CutsOutRegularly.append_crossing {L : List (MvPolynomial (ConfigVar n 2) ℂ)}
    (hL : CutsOutRegularly (detProduct n 2) L) (i : Fin (n - 1))
    (hLv : ∀ l, (l = leftStrand i ∨ l = rightStrand i) →
      ∀ q ∈ L, q ∈ freeOf ℂ (.inl (leftStrand i, l) : ConfigVar n 2))
    (hrad : detProduct n 2 ∈ (Ideal.ofList L ⊔ Ideal.span (Set.range
      ![X (transitionVar (leftStrand i) (leftStrand i)),
        X (transitionVar (rightStrand i) (leftStrand i))])).radical) :
    CutsOutRegularly (detProduct n 2) (L ++ [crossingPolynomial i]) :=
  hL.append_linear ![.inl (leftStrand i, leftStrand i), .inl (leftStrand i, rightStrand i)]
    ![X (transitionVar (leftStrand i) (leftStrand i)),
      X (transitionVar (rightStrand i) (leftStrand i))]
    (Fin.forall_fin_two.2 ⟨hLv _ (.inl rfl), hLv _ (.inr rfl)⟩)
    (Fin.forall_fin_two.2 ⟨X_mem_freeOf (by simp), X_mem_freeOf (by simp)⟩)
    (Fin.forall_fin_two.2 (sub_crossingPolynomial_mem_freeOf i))
    (Fin.forall_fin_two.2 ⟨detProduct_mem_freeOf _, detProduct_mem_freeOf _⟩) hrad

/-- Where `u` is parabolic for a window, the determinants are nilpotent if that of the block of
the window is zero, or that of the block of the adjugate. -/
theorem detProduct_mem_radical_window {i m : ℕ} (h : i + m ≤ n)
    {I : Ideal (MvPolynomial (ConfigVar n 2) ℂ)}
    (hlow : ∀ k l : Fin n, l < k → ¬(i ≤ (l : ℕ) ∧ (k : ℕ) < i + m) →
      X (transitionVar k l) ∈ I)
    (hblock : (block h (varMatrix ℂ transitionVar)).det ∈ I ∨
      (block h (varMatrix ℂ (transitionVar (n := n))).adjugate).det ∈ I) :
    detProduct n 2 ∈ I.radical := by
  refine Ideal.mem_of_dvd _ det_transitionVar_dvd (det_mem_radical_of_block h
    (b := fun k : Fin n => window i m k) (fun k a => ?_) (fun k l hkl => ?_) hblock)
  · have := a.2
    rw [window_windowIdx]
    unfold window
    constructor <;> intro hk <;> split_ifs <;> omega
  · have hlk : l < k := lt_of_not_ge fun hle => hkl.not_ge (window_monotone i m hle)
    refine hlow k l hlk fun hw => ?_
    simp only [window] at hkl
    have : (l : ℕ) < k := hlk
    split_ifs at hkl <;> omega

/-- Where `u` is parabolic for three strands the entry of `u⁻¹` between the outer ones is, up
to units, a minor of `u`, so with the other variables it cuts out its ideal regularly. -/
theorem cutsOutRegularly_append_outerEntry {i : ℕ} (h : i + 3 ≤ n) {S : List (Root n 2)}
    (hlow : ∀ k l : Fin n, l < k → ¬(i ≤ (l : ℕ) ∧ (k : ℕ) < i + 3) →
      transitionVar k l ∈ otherRootVars S)
    (hS : ∀ a b : Fin 3, b < a →
      transitionVar (windowIdx h a) (windowIdx h b) ∉ otherRootVars S) :
    CutsOutRegularly (detProduct n 2) ((otherRootVars S).map X ++
      [(varMatrix ℂ transitionVar).adjugate (windowIdx h 2) (windowIdx h 0)]) := by
  classical
  let M := varMatrix ℂ (transitionVar (n := n))
  let a : Fin 4 → ConfigVar n 2 :=
    ![transitionVar (windowIdx h 1) (windowIdx h 0), transitionVar (windowIdx h 2) (windowIdx h 1),
      transitionVar (windowIdx h 1) (windowIdx h 1), transitionVar (windowIdx h 2) (windowIdx h 0)]
  have ha : Function.Injective a := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> simp [a, windowIdx, Fin.ext_iff] at hpq ⊢
  have haS : ∀ k, a k ∉ otherRootVars S := fun k => match k with
    | 0 => hS 1 0 (by decide)
    | 1 => hS 2 1 (by decide)
    | 2 => transitionVar_notMem_otherRootVars (.inl le_rfl)
    | 3 => hS 2 0 (by decide)
  -- a point where the four variables are one and so the minor is zero
  let x : ConfigVar n 2 → ℂ := fun v =>
    if (∃ c k, v = .inr (.inl (c, k, k))) ∨ v ∈ Set.range a then 1 else 0
  have hx : ∀ v ∈ otherRootVars S, x v = 0 := fun v hv => by
    refine if_neg (not_or.2 ⟨?_, fun ⟨k, e⟩ => haS k (e ▸ hv)⟩)
    rintro ⟨c, k, rfl⟩
    obtain ⟨b, -, e⟩ := mem_otherRootVars.1 hv
    rcases Fin.exists_fin_two.1 ⟨b.copy, rfl⟩ with hc | hc <;> simp [rootVar, hc] at e
    exact b.row_lt_col.ne (e.2.2.trans e.2.1.symm)
  have hax : ∀ k, x (a k) = 1 := fun k => if_pos (.inr ⟨k, rfl⟩)
  have hDx : eval x (detProduct n 2) ≠ 0 := by
    have hlower : ∀ k : Fin 2, (Matrix.of fun p q => x (.inr (.inl (k, p, q)))).det = 1 :=
      fun k => by
        rw [Matrix.det_of_isLowerTriangular]
        · exact Finset.prod_eq_one fun p _ => if_pos (.inl ⟨k, p, rfl⟩)
        intro p q hpq
        have hlt : (p : ℕ) < q := hpq
        refine if_neg (not_or.2 ⟨?_, ?_⟩)
        · rintro ⟨c, r, e⟩
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
          rw [e.2.1, e.2.2] at hlt
          exact lt_irrefl _ hlt
        · rintro ⟨r, e⟩
          fin_cases r <;> simp [a, windowIdx, Fin.ext_iff] at e <;> omega
    rw [detProduct, map_prod, Finset.prod_eq_one fun k _ => (eval_gMatrix_det x k).trans (hlower k)]
    exact one_ne_zero
  have hminor := cutsOutRegularly_append_minor (L := otherRootVars S)
    ((Finset.nodup_toList _).map rootVar_injective) ha haS hx (by simp [hax])
    (fun k => by simp [hax]) hDx (detProduct_mem_radical_window h
      (fun k l hlk hw => Ideal.mem_sup_left (Ideal.subset_span
        (List.mem_map_of_mem (hlow k l hlk hw))))
      (.inl (by
        have hm : ∀ k, Ideal.Quotient.mk
            (Ideal.ofList ((otherRootVars S).map X) ⊔
              Ideal.span (Set.range fun k => (X (a k) : MvPolynomial _ ℂ))) (X (a k)) = 0 :=
          fun k => Ideal.Quotient.eq_zero_iff_mem.2
            (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩))
        rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.det_fin_three]
        have h₀ := hm 0
        have h₁ := hm 1
        have h₂ := hm 2
        have h₃ := hm 3
        simp only [a, Matrix.cons_val] at h₀ h₁ h₂ h₃
        simp only [block_apply, Matrix.of_apply, map_add, map_sub, map_mul]
        erw [h₀, h₁, h₂, h₃]
        ring)))
  refine CutsOutRegularly.of_pow two_ne_zero (((cutsOutRegularly_otherRootVars S).pow
    two_ne_zero).replace_last (hminor.pow two_ne_zero) (d := M.det ^ 2)
    (e := (block h M.adjugate).det) (e' := M.det * (block h M).det)
    (pow_dvd_pow_of_dvd det_transitionVar_dvd 2) (fun y hy hD => ?_) fun y hy hD => ?_)
  all_goals
    obtain ⟨z₀, hz₀⟩ := exists_point_of_eval_ne_zero fun h0 => hD (by
      rw [map_pow, h0, zero_pow two_ne_zero])
    obtain ⟨z, rfl⟩ : ∃ z : (configurationSpace n 2).Point,
        (fun v => coordValue v (straighten z)) = y :=
      ⟨unstraighten z₀, by rw [straighten_unstraighten]; exact hz₀⟩
    have hu : IsParabolic i 3 (transition z) := fun k l hkl => by
      have hlk : l < k := lt_of_not_ge fun hle => hkl.not_ge (window_monotone _ _ hle)
      have := hy _ (List.mem_map_of_mem (hlow k l hlk fun hw => by
        simp only [window] at hkl
        split_ifs at hkl <;> omega))
      rwa [eval_X, coordValue_transitionVar_straighten] at this
    have hv := blockTriangular_of_mul_eq_one hu (transitionInv_mul_transition z)
    have hBN := det_block_mul_inv_apply h hu hv (transitionInv_mul_transition z)
    have hAB : (block h (transitionInv z)).det * (block h (transition z)).det = 1 := by
      rw [← Matrix.det_mul, ← block_mul h hv hu, transitionInv_mul_transition, block_one,
        Matrix.det_one]
    have hM : ∀ P : Matrix (Fin n) (Fin n) (MvPolynomial (ConfigVar n 2) ℂ),
        eval (fun v => coordValue v (straighten z)) (block h P).det =
          (block h (P.map (eval fun v => coordValue v (straighten z)))).det := fun P =>
      RingHom.map_det _ _
    have eM : eval (fun v => coordValue v (straighten z)) M.det = (transition z).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, map_varMatrix_transitionVar]
    have eA : eval (fun v => coordValue v (straighten z)) (block h M.adjugate).det =
        (transition z).det ^ 3 * (block h (transitionInv z)).det := by
      rw [hM, map_adjugate_transitionVar, show block h ((transition z).det • transitionInv z) =
        (transition z).det • block h (transitionInv z) from rfl, Matrix.det_smul, Fintype.card_fin]
    have eB : eval (fun v => coordValue v (straighten z)) (block h M).det =
        (block h (transition z)).det := by
      rw [hM, map_varMatrix_transitionVar]
    simp only [map_mul, map_pow, map_sub, eval_X, eM, eA, eB, eval_adjugate_transitionVar, a,
      Matrix.cons_val, coordValue_transitionVar_straighten]
  · linear_combination
      -((transition z).det ^ 3 * transitionInv z (windowIdx h 2) (windowIdx h 0)) * hAB +
        (transition z).det ^ 3 * (block h (transitionInv z)).det * hBN
  · linear_combination -((transition z).det ^ 2) * hBN

/-! ### The presentations -/

variable {i j : Fin (n - 1)}

/-- The equations of two crossings of disjoint pairs of strands present their image. -/
theorem exists_isInvariantPresentation_farPairRow (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) (pathLocus i.val [j.val])
      (fun a => ⟨farPairRow i j a, farPairRow_mem i j a⟩) l (coordinateSection 0).retraction := by
  have hne : crossingRoot i ≠ crossingRoot j := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, leftStrand] at this
    omega
  refine exists_isInvariantPresentation_of_cutsOutRegularly _
    (fun z => mem_pathLocus_iff_farPairRow hij)
    (S := [crossingRoot i, crossingRoot j]) (by simp [hne])
    (fun a ha => farPairRow_of_ne (fun e => ha (by simp [e])) fun e => ha (by simp [e]))
    (fun a => if a = crossingRoot j then crossingPolynomial j else crossingPolynomial i)
    (s := fun _ => 1) (fun _ => isUnit_one) (fun a ha z => ?_) ?_
  · rw [List.mem_pair] at ha
    rw [show (1 : (configurationSpace n 2).leftInvariants).1 z = 1 from rfl, one_mul]
    rcases ha with rfl | rfl <;> simp [farPairRow, hne, eval_crossingPolynomial]
  set K := (otherRootVars [crossingRoot i, crossingRoot j]).map
    (X : ConfigVar n 2 → MvPolynomial (ConfigVar n 2) ℂ)
  have hK : ∀ k l : Fin n, l < k → ¬(k.val = i.val + 1 ∧ l.val = i.val) →
      ¬(k.val = j.val + 1 ∧ l.val = j.val) → X (transitionVar k l) ∈ K := fun k l hlk h₁ h₂ =>
    List.mem_map_of_mem (transitionVar_mem_otherRootVars hlk fun a ha hc hr => by
      rw [List.mem_pair] at ha
      rcases ha with rfl | rfl <;>
        simp [crossingRoot, leftStrand, rightStrand, Fin.ext_iff] at hc hr
      · exact h₁ ⟨hc.symm, hr.symm⟩
      · exact h₂ ⟨hc.symm, hr.symm⟩)
  have hrad : ∀ {L : List (MvPolynomial (ConfigVar n 2) ℂ)} (l : Fin (n - 1)), K ⊆ L →
      (l = i ∨ l = j) → detProduct n 2 ∈ (Ideal.ofList L ⊔ Ideal.span (Set.range
        ![X (transitionVar (leftStrand l) (leftStrand l)),
          X (transitionVar (rightStrand l) (leftStrand l))])).radical := by
    intro L l hKL hl
    have hl2 : l.val + 2 ≤ n := by omega
    refine Ideal.mem_of_dvd _ det_transitionVar_dvd (det_mem_radical_of_block hl2
      (fun k a => pairWindow_separated hij hl2 (hl.imp (congrArg Fin.val) (congrArg Fin.val)) k a)
      (fun k x hkx => ?_) (.inl (det_mem_of_column_mem 0 (Fin.forall_fin_two.2
        ⟨Ideal.mem_sup_right (Ideal.subset_span ⟨0, ?_⟩),
         Ideal.mem_sup_right (Ideal.subset_span ⟨1, ?_⟩)⟩))))
    · have hlk : x < k := lt_of_not_ge fun hle => hkx.not_ge
        (window_monotone _ _ (window_monotone _ _ hle))
      refine Ideal.mem_sup_left (Ideal.subset_span (hKL (hK k x hlk (fun h => ?_) fun h => ?_)))
      all_goals
        simp only [window] at hkx
        split_ifs at hkx <;> omega
    · rfl
    · rfl
  have hLv : ∀ l : Fin (n - 1), ∀ k, (k = leftStrand l ∨ k = rightStrand l) →
      ∀ q ∈ K, q ∈ freeOf ℂ (.inl (leftStrand l, k) : ConfigVar n 2) := fun l k hk q hq =>
    mem_freeOf_of_mem_map_X (inl_notMem_otherRootVars
      (hk.elim (fun e => e ▸ le_rfl) fun e => e ▸ (leftStrand_lt_rightStrand l).le)) hq
  have h₁ := (cutsOutRegularly_otherRootVars _).append_crossing i (hLv i)
    (hrad i (List.Subset.refl _) (.inl rfl))
  have h₂ := h₁.append_crossing j (fun k hk q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hLv j k hk q hq
    rw [List.mem_singleton.1 hq]
    refine crossingPolynomial_mem_freeOf i ?_ ?_ ?_ <;> rcases hk with rfl | rfl <;>
      simp [leftStrand, rightStrand, Fin.ext_iff] <;> omega)
    (hrad j (List.subset_append_left _ _) (.inr rfl))
  simpa [hne] using h₂

/-- The equations of the crossings of `i, i + 1` and then of `i + 1, i + 2` present their
image. -/
theorem exists_isInvariantPresentation_ascendingPairRow (h : i.val + 1 = j.val) :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) (pathLocus i.val [j.val])
      (fun a => ⟨ascendingPairRow i j a, ascendingPairRow_mem i j a⟩) l
      (coordinateSection 0).retraction := by
  have h3 : i.val + 3 ≤ n := by omega
  have e0 : windowIdx h3 0 = leftStrand i := Fin.ext rfl
  have e1 : windowIdx h3 1 = leftStrand j := Fin.ext (by simp [windowIdx, leftStrand, h])
  have e1' : windowIdx h3 1 = rightStrand i := Fin.ext (by simp [windowIdx, rightStrand])
  have e2 : windowIdx h3 2 = rightStrand j :=
    Fin.ext (by simp [windowIdx, rightStrand, ← h, add_assoc])
  have hne : crossingRoot i ≠ crossingRoot j := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, leftStrand] at this
    omega
  let M := varMatrix ℂ (transitionVar (n := n))
  let v : Fin 3 → ConfigVar n 2 := ![.inl (rightStrand j, rightStrand j),
    .inl (leftStrand j, rightStrand j), .inl (leftStrand i, rightStrand j)]
  let c : Fin 3 → MvPolynomial (ConfigVar n 2) ℂ := ![M.adjugate (rightStrand j) (rightStrand j),
    M.adjugate (rightStrand j) (leftStrand j), M.adjugate (rightStrand j) (leftStrand i)]
  let E := -(c 0 * X (.inl (leftStrand i, leftStrand i))) + ∑ k, c k * X (v k)
  refine exists_isInvariantPresentation_of_cutsOutRegularly _
    (fun z => mem_pathLocus_iff_ascendingPairRow h)
    (S := [crossingRoot i, crossingRoot j]) (by simp [hne])
    (fun a ha => _root_.funext fun z => by
      rw [ascendingPairRow, if_neg fun e => ha (by simp [e]),
        crossingRow_of_ne i fun e => ha (by simp [e])])
    (fun a => if a = crossingRoot j then E else crossingPolynomial i)
    (s := fun a => if a = crossingRoot j then invariantHom n (varMatrix ℂ uVar).det else 1)
    (fun a => by by_cases ha : a = crossingRoot j <;> simp [ha, isUnit_invariantHom_det])
    (fun a ha z => ?_) ?_
  · rw [List.mem_pair] at ha
    rcases ha with rfl | rfl
    · rw [if_neg hne, if_neg hne, ascendingPairRow, if_neg hne, eval_crossingPolynomial,
        show (1 : (configurationSpace n 2).leftInvariants).1 z = 1 from rfl, one_mul]
    · simp only [if_true, ascendingPairRow, E, v, c, M, Fin.sum_univ_three, Matrix.cons_val,
        map_add, map_mul, map_neg, eval_X, eval_adjugate_transitionVar, invariantHom_det,
        coordValue_inl_straighten]
      ring
  set K := (otherRootVars [crossingRoot i, crossingRoot j]).map
    (X : ConfigVar n 2 → MvPolynomial (ConfigVar n 2) ℂ)
  have hK : ∀ k l : Fin n, l < k → ¬(k.val = i.val + 1 ∧ l.val = i.val) →
      ¬(k.val = i.val + 2 ∧ l.val = i.val + 1) → X (transitionVar k l) ∈ K :=
    fun k l hlk h₁ h₂ => List.mem_map_of_mem (transitionVar_mem_otherRootVars hlk
      fun a ha hc hr => by
        rw [List.mem_pair] at ha
        rcases ha with rfl | rfl <;>
          simp [crossingRoot, leftStrand, rightStrand, Fin.ext_iff] at hc hr <;> omega)
  have hKv : ∀ k l : Fin n, k ≤ l → ∀ q ∈ K, q ∈ freeOf ℂ (.inl (k, l) : ConfigVar n 2) :=
    fun k l hkl q hq => mem_freeOf_of_mem_map_X (inl_notMem_otherRootVars hkl) hq
  have h₁ := (cutsOutRegularly_otherRootVars _).append_crossing i
    (fun k hk => hKv _ k (hk.elim (fun e => e ▸ le_rfl) fun e =>
      e ▸ (leftStrand_lt_rightStrand i).le))
    (detProduct_mem_radical_window h3 (fun k l hlk hw =>
      Ideal.mem_sup_left (Ideal.subset_span (hK k l hlk (by omega) (by omega))))
      (.inl (det_mem_of_column_mem 0 fun k => match k with
        | 0 => Ideal.mem_sup_right (Ideal.subset_span ⟨0, by simp [block_apply, e0]⟩)
        | 1 => Ideal.mem_sup_right (Ideal.subset_span ⟨1, by simp [block_apply, e0, e1']⟩)
        | 2 => Ideal.mem_sup_left (Ideal.subset_span (hK (windowIdx h3 2) (windowIdx h3 0)
            (Fin.mk_lt_mk.2 (by simp)) (by simp [windowIdx]) (by simp [windowIdx]))))))
  have hv : Function.Injective v := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp [v, leftStrand, rightStrand, Fin.ext_iff] at hab ⊢ <;>
      omega
  have h₂ := h₁.append_sum hv c (-(c 0 * X (.inl (leftStrand i, leftStrand i))))
    (fun k q hq => ?_) (fun k l => ?_) (fun k => ?_) (fun k => ?_)
    (detProduct_mem_radical_window h3 (fun k l hlk hw => Ideal.mem_sup_left (Ideal.subset_span
      (List.mem_append_left _ (hK k l hlk (by omega) (by omega)))))
      (.inr (det_mem_of_row_mem 2 fun k => Ideal.mem_sup_right (Ideal.subset_span (match k with
        | 0 => ⟨2, by simp [block_apply, c, M, e0, e2]⟩
        | 1 => ⟨1, by simp [block_apply, c, M, e1, e2]⟩
        | 2 => ⟨0, by simp [block_apply, c, M, e2]⟩)))))
  · simpa [hne, E] using h₂
  · have hlr := leftStrand_lt_rightStrand j
    rcases List.mem_append.1 hq with hq | hq
    · match k with
      | 0 => exact hKv _ _ le_rfl q hq
      | 1 => exact hKv _ _ hlr.le q hq
      | 2 => exact hKv _ _ (Fin.mk_le_mk.2 (by omega)) q hq
    · rw [List.mem_singleton.1 hq]
      fin_cases k <;> refine crossingPolynomial_mem_freeOf i ?_ ?_ ?_ <;>
        simp [leftStrand, rightStrand, Fin.ext_iff] <;> omega
  · fin_cases k <;> fin_cases l <;> exact adjugate_transitionVar_mem_freeOf _ _ _
  · fin_cases k <;> exact neg_mem (mul_mem (adjugate_transitionVar_mem_freeOf _ _ _)
      (X_mem_freeOf (by simp [v, leftStrand, rightStrand, Fin.ext_iff]; omega)))
  · fin_cases k <;> exact detProduct_mem_freeOf _

/-- The equations of the crossings of `i + 1, i + 2` and then of `i, i + 1` present their
image. -/
theorem exists_isInvariantPresentation_descendingPairRow (h : i.val + 1 = j.val) :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) (pathLocus j.val [i.val])
      (fun a => ⟨descendingPairRow h a, descendingPairRow_mem h a⟩) l
      (coordinateSection 0).retraction := by
  have h3 : i.val + 3 ≤ n := by omega
  have e0 : windowIdx h3 0 = leftStrand i := Fin.ext rfl
  have e1 : windowIdx h3 1 = leftStrand j := Fin.ext (by simp [windowIdx, leftStrand, h])
  have e2 : windowIdx h3 2 = rightStrand j :=
    Fin.ext (by simp [windowIdx, rightStrand, ← h, add_assoc])
  have hij : crossingRoot i ≠ crossingRoot j := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, leftStrand] at this
    omega
  have hio : crossingRoot i ≠ outerRoot h := fun e => by
    have := congrArg (fun a : Root n 2 => a.col.val) e
    simp [crossingRoot, outerRoot, rightStrand] at this
    omega
  have hjo : crossingRoot j ≠ outerRoot h := fun e => by
    have := congrArg (fun a : Root n 2 => a.row.val) e
    simp [crossingRoot, outerRoot, leftStrand] at this
    omega
  let M := varMatrix ℂ (transitionVar (n := n))
  let N := M.adjugate (rightStrand j) (leftStrand i)
  let v : Fin 2 → ConfigVar n 2 :=
    ![.inl (rightStrand j, rightStrand j), .inl (leftStrand j, rightStrand j)]
  let c : Fin 2 → MvPolynomial (ConfigVar n 2) ℂ :=
    ![M.adjugate (rightStrand j) (rightStrand j), M.adjugate (rightStrand j) (leftStrand j)]
  let Q := -(c 0 * X (.inl (leftStrand j, leftStrand j))) + ∑ k, c k * X (v k)
  let w : Fin 3 → ConfigVar n 2 := ![.inl (leftStrand i, leftStrand i),
    .inl (leftStrand i, leftStrand j), .inl (leftStrand i, rightStrand j)]
  let d : Fin 3 → MvPolynomial (ConfigVar n 2) ℂ :=
    ![X (transitionVar (leftStrand i) (leftStrand i)),
      X (transitionVar (leftStrand j) (leftStrand i)),
      X (transitionVar (rightStrand j) (leftStrand i))]
  let F := -(d 0 * X (.inl (rightStrand j, rightStrand j))) + ∑ k, d k * X (w k)
  refine exists_isInvariantPresentation_of_cutsOutRegularly _
    (fun z => mem_pathLocus_iff_descendingPairRow h)
    (S := [outerRoot h, crossingRoot j, crossingRoot i]) (by simp [hij.symm, hio.symm, hjo.symm])
    (fun a ha => _root_.funext fun z => by
      rw [descendingPairRow, if_neg fun e => ha (by simp [e]), if_neg fun e => ha (by simp [e]),
        if_neg fun e => ha (by simp [e])])
    (fun a => if a = crossingRoot i then F else if a = crossingRoot j then Q else N)
    (s := fun a => if a = crossingRoot i then 1 else invariantHom n (varMatrix ℂ uVar).det)
    (fun a => by by_cases ha : a = crossingRoot i <;> simp [ha, isUnit_invariantHom_det])
    (fun a ha z => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp only [if_neg hio.symm, if_neg hjo.symm, descendingPairRow, if_true, N, M,
        eval_adjugate_transitionVar, invariantHom_det]
    · simp only [if_neg hij.symm, if_true, descendingPairRow, Q, v, c, M, Fin.sum_univ_two,
        Matrix.cons_val, map_add, map_mul, map_neg, eval_X, eval_adjugate_transitionVar,
        invariantHom_det, coordValue_inl_straighten]
      ring
    · simp only [if_true, descendingPairRow, F, w, d, Fin.sum_univ_three, Matrix.cons_val,
        map_add, map_mul, map_neg, eval_X, coordValue_inl_straighten,
        coordValue_transitionVar_straighten,
        show (1 : (configurationSpace n 2).leftInvariants).1 z = 1 from rfl]
      ring
  set S₀ := [outerRoot h, crossingRoot j, crossingRoot i]
  set K := (otherRootVars S₀).map (X : ConfigVar n 2 → MvPolynomial (ConfigVar n 2) ℂ)
  have hK : ∀ k l : Fin n, l < k → ¬(i.val ≤ (l : ℕ) ∧ (k : ℕ) < i.val + 3) →
      X (transitionVar k l) ∈ K :=
    fun k l hlk hw => List.mem_map_of_mem (transitionVar_mem_otherRootVars hlk fun a ha hc hr => by
      simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;>
        simp [crossingRoot, outerRoot, leftStrand, rightStrand, Fin.ext_iff] at hc hr <;> omega)
  have hKv : ∀ k l : Fin n, k ≤ l → ∀ q ∈ K, q ∈ freeOf ℂ (.inl (k, l) : ConfigVar n 2) :=
    fun k l hkl q hq => mem_freeOf_of_mem_map_X (inl_notMem_otherRootVars hkl) hq
  have hN : CutsOutRegularly (detProduct n 2) (K ++ [N]) := by
    have h' := cutsOutRegularly_append_outerEntry h3 (S := S₀) (fun k l hlk hw =>
      transitionVar_mem_otherRootVars hlk fun a ha hc hr => by
        simp only [S₀, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;>
          simp [crossingRoot, outerRoot, leftStrand, rightStrand, Fin.ext_iff] at hc hr <;> omega)
      (fun a b hab => transitionVar_notMem_otherRootVars (.inr ?_))
    · simpa [e0, e2] using h'
    · match a, b, hab with
      | 1, 0, _ => exact ⟨crossingRoot i, by simp [S₀], (if_neg (by simp [crossingRoot])).trans
          (by simp [crossingRoot, e0, e1, leftStrand, rightStrand, h])⟩
      | 2, 1, _ => exact ⟨crossingRoot j, by simp [S₀], (if_neg (by simp [crossingRoot])).trans
          (by simp [crossingRoot, e1, e2])⟩
      | 2, 0, _ => exact ⟨outerRoot h, by simp [S₀], (if_neg (by simp [outerRoot])).trans
          (by simp [outerRoot, e0, e2])⟩
  have hv : Function.Injective v := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> simp [v, leftStrand, rightStrand, Fin.ext_iff] at hpq ⊢
  have hw : Function.Injective w := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> simp [w, leftStrand, rightStrand, Fin.ext_iff] at hpq ⊢ <;>
      omega
  have hQ := hN.append_sum hv c (-(c 0 * X (.inl (leftStrand j, leftStrand j))))
    (fun k q hq => ?_) (fun k l => ?_) (fun k => ?_) (fun k => ?_)
    (detProduct_mem_radical_window h3 (fun k l hlk hw => Ideal.mem_sup_left (Ideal.subset_span
      (List.mem_append_left _ (hK k l hlk hw))))
      (.inr (det_mem_of_row_mem 2 fun k => match k with
        | 0 => Ideal.mem_sup_left (Ideal.subset_span (by simp [block_apply, e0, e2, N, M]))
        | 1 => Ideal.mem_sup_right (Ideal.subset_span ⟨1, by simp [block_apply, c, M, e1, e2]⟩)
        | 2 => Ideal.mem_sup_right (Ideal.subset_span ⟨0, by simp [block_apply, c, M, e2]⟩))))
  have hF := hQ.append_sum hw d (-(d 0 * X (.inl (rightStrand j, rightStrand j))))
    (fun k q hq => ?_) (fun k l => ?_) (fun k => ?_) (fun k => ?_)
    (detProduct_mem_radical_window h3 (fun k l hlk hw => Ideal.mem_sup_left (Ideal.subset_span
      (List.mem_append_left _ (List.mem_append_left _ (hK k l hlk hw)))))
      (.inl (det_mem_of_column_mem 0 fun k => Ideal.mem_sup_right (Ideal.subset_span (match k with
        | 0 => ⟨0, by simp [block_apply, d, e0]⟩
        | 1 => ⟨1, by simp [block_apply, d, e0, e1]⟩
        | 2 => ⟨2, by simp [block_apply, d, e0, e2]⟩)))))
  · simpa [S₀, hij.symm, hio.symm, hjo.symm, Q, F] using hF
  · rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · match k with
        | 0 => exact hKv _ _ le_rfl q hq
        | 1 => exact hKv _ _ (Fin.mk_le_mk.2 (by omega)) q hq
        | 2 => exact hKv _ _ (Fin.mk_le_mk.2 (by omega)) q hq
      · rw [List.mem_singleton.1 hq]
        fin_cases k <;> exact adjugate_transitionVar_mem_freeOf _ _ _
    · rw [List.mem_singleton.1 hq]
      refine add_mem (neg_mem (mul_mem ?_ (X_mem_freeOf ?_)))
        (sum_mem fun l _ => mul_mem ?_ (X_mem_freeOf ?_))
      · fin_cases k <;> exact adjugate_transitionVar_mem_freeOf _ _ _
      · fin_cases k <;> simp [w, leftStrand, rightStrand, Fin.ext_iff] <;> omega
      · fin_cases k <;> fin_cases l <;> exact adjugate_transitionVar_mem_freeOf _ _ _
      · fin_cases k <;> fin_cases l <;> simp [v, w, leftStrand, rightStrand, Fin.ext_iff] <;> omega
  · fin_cases k <;> fin_cases l <;> exact X_mem_freeOf (by simp [w])
  · fin_cases k <;> exact neg_mem (mul_mem (X_mem_freeOf (by simp [w]))
      (X_mem_freeOf (by simp [w, leftStrand, rightStrand, Fin.ext_iff] <;> omega)))
  · fin_cases k <;> exact detProduct_mem_freeOf _
  · have hlr := leftStrand_lt_rightStrand j
    rcases List.mem_append.1 hq with hq | hq
    · fin_cases k
      · exact hKv _ _ le_rfl q hq
      · exact hKv _ _ hlr.le q hq
    · rw [List.mem_singleton.1 hq]
      fin_cases k <;> exact adjugate_transitionVar_mem_freeOf _ _ _
  · fin_cases k <;> fin_cases l <;> exact adjugate_transitionVar_mem_freeOf _ _ _
  · fin_cases k <;> exact neg_mem (mul_mem (adjugate_transitionVar_mem_freeOf _ _ _)
      (X_mem_freeOf (by simp [v, leftStrand, rightStrand, Fin.ext_iff])))
  · fin_cases k <;> exact detProduct_mem_freeOf _

end OblomkovRozansky
