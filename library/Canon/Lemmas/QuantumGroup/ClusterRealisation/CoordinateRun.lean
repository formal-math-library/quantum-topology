import Canon.Cluster.CoordinateSequence
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateStep
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Skein.QuantumTorus.FractionField

/-!
# Quantum coordinates along a green sequence of mutations

If every mutation of a sequence takes place at an exponent of positive degree, the quantum
coordinates after the sequence have in the completion the images of the monomials of the final
tropical seed, conjugated by the product of the quantum dilogarithms of the exponents at which
the mutations take place, in the order of the mutations.

## Main results

* `isImage_coordinatesAlong`: the images of the coordinates after a sequence.
* `cVectorsAlong_eq_args`: the c-vectors are the arguments of the green run when these are
  nonnegative.
* `exists_algEquiv_coordinatesAlong`: the birational map of a sequence is that conjugation.
-/

open Skein FractionImage Cluster

namespace QuasiRFactorisation

variable {I Λ : Type*} [DecidableEq I] [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- Along a sequence of vertices with integral rows, the form on the exponents of the green
run stays twice the mutated exchange function. -/
theorem form_greenRun (hω : ∀ a b, ω b a = -ω a b) (ks : List I) {ε : I → I → ℚ} {C : I → Λ}
    (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e)
    (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i) (i j : I) :
    (ω (GreenRun.seedAfter (-ω) C ks i) (GreenRun.seedAfter (-ω) C ks j) : ℚ) =
      2 * mutatedExchange ε ks j i := by
  induction ks generalizing ε C with
  | nil => exact hC i j
  | cons v ks ih =>
    exact ih (fun w hw => mutateExchange_integral_row {w | w ∈ v :: ks} hint
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ hw))
      (form_greenStep hω hC (hint v (List.mem_cons_self ..)))

/-- Along a green run at nonnegative vectors of `ℤ^I` a matrix whose first block is the transposed
exchange function and whose second block is the tropical seed mutates into the next such matrix. -/
theorem extension_rows_eq_args {η : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hη : ∀ a b, η b a = -η a b)
    (ks : List I) {ε : I → I → ℚ} {C : I → I → ℤ} {E : I ⊕ I → I ⊕ I → ℚ}
    (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e)
    (hC : ∀ i j, (η (C i) (C j) : ℚ) = 2 * ε j i)
    (hl : ∀ a b, E (.inl a) (.inl b) = ε b a) (hr : ∀ a x, E (.inl a) (.inr x) = C a x)
    (hpos : ∀ c ∈ GreenRun.args (-η) C ks, 0 ≤ c) :
    (ks.mapIdx fun j v x =>
        ⌊mutatedExchange E ((ks.take j).map Sum.inl) (.inl v) (.inr x)⌋) =
      GreenRun.args (-η) C ks := by
  induction ks generalizing ε C E with
  | nil => rfl
  | cons v ks ih =>
    have hl' : ∀ a b, CoordinateSeed.mutateExchange E (.inl v) (.inl a) (.inl b) =
        CoordinateSeed.mutateExchange ε v b a := by
      intro a b
      simp only [CoordinateSeed.mutateExchange, hl, Sum.inl.injEq, mul_comm (ε v a), or_comm]
      split_ifs with h₁ h₂
      · rfl
      · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [abs_of_pos hb, abs_of_pos ha]
          ring
        · rw [abs_of_neg hb, abs_of_neg ha]
          ring
      · rfl
    have hr' : ∀ a x, CoordinateSeed.mutateExchange E (.inl v) (.inl a) (.inr x) =
        (GreenRun.step (-η) C v a x : ℚ) := by
      intro a x
      by_cases ha : a = v
      · subst ha
        simp [CoordinateSeed.mutateExchange, hr, GreenRun.step_self]
      obtain ⟨e, he⟩ := hint v (List.mem_cons_self ..) a
      have h0 : (0 : ℚ) ≤ C v x := Int.cast_nonneg (hpos (C v) (List.mem_cons_self ..) x)
      rw [greenStep_of_ne hη hC ha he]
      simp only [CoordinateSeed.mutateExchange, hl, hr, he, Sum.inl.injEq, reduceCtorEq, ha,
        or_self, if_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_max, Int.cast_zero]
      split_ifs with h
      · have he0 : (0 : ℚ) < e := (pos_iff_pos_of_mul_pos h).2 (lt_of_le_of_ne h0 fun h' => by
          rw [← h'] at h; simp at h)
        rw [abs_of_pos he0, max_eq_left he0.le]
      · rcases h0.eq_or_lt with h' | h'
        · rw [← h', mul_zero, add_zero]
        · rw [max_eq_right (not_lt.1 fun he0 => h (mul_pos he0 h')), zero_mul, add_zero]
    rw [List.mapIdx_cons, GreenRun.args_cons]
    refine congrArg₂ _ (funext fun x => ?_) ?_
    · simp [mutatedExchange, hr]
    · simpa [mutatedExchange] using ih
        (fun w hw => mutateExchange_integral_row {w | w ∈ v :: ks} hint
          (List.mem_cons_self ..) (List.mem_cons_of_mem _ hw))
        (form_greenStep hη hC (hint v (List.mem_cons_self ..))) hl' hr'
        fun c hc => hpos c (List.mem_cons_of_mem _ hc)

/-- A green run at nonnegative vectors of `ℤ^I` from the unit vectors computes the c-vectors. -/
theorem cVectorsAlong_eq_args {η : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hη : ∀ a b, η b a = -η a b)
    (ks : List I) {ε : I → I → ℚ} (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e)
    (hC : ∀ i j, (η (Pi.single i 1) (Pi.single j 1) : ℚ) = 2 * ε j i)
    (hpos : ∀ c ∈ GreenRun.args (-η) (fun i => Pi.single i 1) ks, 0 ≤ c) :
    cVectorsAlong ε ks = GreenRun.args (-η) (fun i => Pi.single i 1) ks :=
  extension_rows_eq_args hη ks hint hC (fun a b => rfl)
    (fun a x => by
      rcases eq_or_ne a x with rfl | h
      · simp [principalExtension]
      · simp [principalExtension, h, Ne.symm h]) hpos

variable {k : Type*} [Field k] {t : kˣ} [UniqueSums Λ] {φ : Λ →+ ℤ} {D : Type*} [DivisionRing D]
  [Algebra k D] {ι : QuantumTorus k t ω →ₐ[k] D}

/-- **A green sequence.** If the coordinates have the images `P e (C i) P⁻¹`, those after the
mutations have the images of the monomials of the run conjugated by `P Ψ₁ ⋯ Ψ_N`. -/
theorem isImage_coordinatesAlong (hι : Function.Injective ι) (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) (ks : List I) {ε : I → I → ℚ}
    {C : I → Λ} (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e)
    (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i)
    (hpos : ∀ c ∈ GreenRun.args (-ω) C ks, 0 < φ c) {X : I → D}
    (P Q : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)
    (hQ : Q.val = P.val * ((GreenRun.args (-ω) C ks).map (hahnDilog t ω φ)).prod)
    (hX : ∀ i, IsImage ι (torusToHahn t ω φ) (X i) (P * hahnMono t ω φ (C i) * ↑P⁻¹)) (i : I) :
    IsImage ι (torusToHahn t ω φ)
      (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X ks i)
      (Q.val * hahnMono t ω φ (GreenRun.seedAfter (-ω) C ks i) * Q⁻¹.val) := by
  induction ks generalizing ε C X P with
  | nil =>
    have h : Q = P := Units.ext (by simpa using hQ)
    subst h
    exact hX i
  | cons v ks ih =>
    set W := (isUnit_hahnDilog (t := t) (ω := ω) (φ := φ) (C v)).unit with hW
    refine ih (fun w hw => mutateExchange_integral_row {w | w ∈ v :: ks} hint
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ hw))
      (form_greenStep hω hC (hint v (List.mem_cons_self ..)))
      (fun c hc => hpos c (List.mem_cons_of_mem _ hc)) (P * W) ?_
      (isImage_mutateCoordinates hι hω hq (hint v (List.mem_cons_self ..)) hC
        (hpos _ (List.mem_cons_self ..)) P W (IsUnit.unit_spec _) hX)
    rw [hQ, GreenRun.args_cons, List.map_cons, List.prod_cons, Units.val_mul, hW,
      IsUnit.unit_spec, mul_assoc]

/-- The product of the quantum dilogarithms of a sequence is invertible. -/
theorem isUnit_prod_hahnDilog (l : List Λ) : IsUnit (l.map (hahnDilog t ω φ)).prod := by
  induction l with
  | nil => simp
  | cons c l ih => simpa using (isUnit_hahnDilog c).mul ih

omit [UniqueSums Λ] in
/-- The exponents before a green run lie in the group generated by those after it. -/
theorem mem_closure_greenRun (η : Λ →+ Λ →+ ℤ) (ks : List I) (C : I → Λ) (i : I) :
    C i ∈ AddSubgroup.closure (Set.range (GreenRun.seedAfter η C ks)) := by
  induction ks generalizing C i with
  | nil => exact AddSubgroup.subset_closure ⟨i, rfl⟩
  | cons v ks ih =>
    rw [GreenRun.seedAfter_cons]
    have hv : C v ∈ AddSubgroup.closure (Set.range (GreenRun.seedAfter η (GreenRun.step η C v) ks)) := by
      have h := neg_mem (ih (GreenRun.step η C v) v)
      rwa [GreenRun.step_self, neg_neg] at h
    by_cases hi : i = v
    · rw [hi]
      exact hv
    have h := sub_mem (ih (GreenRun.step η C v) i) (zsmul_mem hv (GreenRun.arrows η C v i))
    rwa [GreenRun.step_of_ne η C hi, add_sub_cancel_right] at h

/-- A subalgebra closed under inversion that contains the coordinates after a green sequence
contains those before it. -/
theorem mem_of_coordinatesAlong_mem (hι : Function.Injective ι) (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) (K : Subalgebra k D)
    (hK : ∀ z ∈ K, z⁻¹ ∈ K) (ks : List I) {ε : I → I → ℚ}
    {C : I → Λ} (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e)
    (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i)
    (hpos : ∀ c ∈ GreenRun.args (-ω) C ks, 0 < φ c) {X : I → D}
    (P : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)
    (hX : ∀ i, IsImage ι (torusToHahn t ω φ) (X i) (P * hahnMono t ω φ (C i) * ↑P⁻¹))
    (hmem : ∀ i, coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X ks i ∈ K) (i : I) :
    X i ∈ K := by
  induction ks generalizing ε C X P i with
  | nil => exact hmem i
  | cons v ks ih =>
    obtain ⟨W, hW⟩ := isUnit_hahnDilog (t := t) (ω := ω) (φ := φ) (C v)
    have himg := isImage_mutateCoordinates hι hω hq (hint v (List.mem_cons_self ..)) hC
      (hpos _ (List.mem_cons_self ..)) P W hW hX
    have hnew := ih (fun w hw => mutateExchange_integral_row {w | w ∈ v :: ks} hint
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ hw))
      (form_greenStep hω hC (hint v (List.mem_cons_self ..)))
      (fun c hc => hpos c (List.mem_cons_of_mem _ hc)) (P * W) himg hmem
    have hv : X v ∈ K := by simpa using hK _ (hnew v)
    by_cases hi : i = v
    · rw [hi]
      exact hv
    set F := IsQuantumXVariety.mutationFactor (algebraMap k D ((t ^ 2 : kˣ) : k)) (X v) ⌊ε v i⌋
      with hF
    have hXF : X i * F ∈ K := by
      have h := hnew i
      rwa [if_neg hi] at h
    have hne : X i * F ≠ 0 := by
      have h := himg i
      rw [if_neg hi] at h
      exact h.ne_zero (isSetting_torusToHahn φ hι)
        (((P * W).isUnit.mul (isUnit_hahnMono _)).mul (P * W)⁻¹.isUnit).ne_zero
    have hFK : F ∈ K := by
      have hz : ∀ z ∈ K, ∀ m : ℤ, z ^ m ∈ K := by
        intro z hz m
        obtain ⟨l, rfl | rfl⟩ := m.eq_nat_or_neg
        · rw [zpow_natCast]
          exact pow_mem hz l
        · rw [zpow_neg, zpow_natCast]
          exact hK _ (pow_mem hz l)
      refine list_prod_mem fun z h => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
      exact hz _ (add_mem (one_mem K) (mul_mem (pow_mem (K.algebraMap_mem _) _) (hz _ hv _))) _
    have h := mul_mem hXF (hK _ hFK)
    rwa [mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul hne), mul_one] at h

/-- **The birational map of a green sequence.** For coordinates that start as the generators of
the skew field of a quantum torus, and a permutation `σ` under which the mutated exchange
function is the initial one, there is an automorphism `Φ` of the skew field taking the generator
of `a` to the coordinate of `σ a`, and `A Ψ (L x) = B Ψ` whenever `A Φ x = B`, for the product
`Ψ` of the quantum dilogarithms and the linear part `L` given by the final tropical seed. -/
theorem exists_algEquiv_coordinatesAlong [Finite I] {η : (I → ℤ) →+ (I → ℤ) →+ ℤ} {s : kˣ}
    {θ : (I → ℤ) →+ ℤ} (hη : ∀ a b, η b a = -η a b)
    (hq : ∀ m : ℕ, 0 < m → ((s : k) ^ 2) ^ (2 * m) ≠ 1) (ks : List I) {ε : I → I → ℚ}
    (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e)
    (hC : ∀ i j, (η (Pi.single i 1) (Pi.single j 1) : ℚ) = 2 * ε j i)
    (hpos : ∀ c ∈ GreenRun.args (-η) (fun i => Pi.single i 1) ks, 0 < θ c) (σ : Equiv.Perm I)
    (hσ : ∀ a b, mutatedExchange ε ks (σ a) (σ b) = ε a b) :
    ∃ (L : (I → ℤ) →+ (I → ℤ)) (hL : ∀ a b, η (L a) (L b) = η a b)
      (Φ : QuantumTorus.FractionField k s η ≃ₐ[k] QuantumTorus.FractionField k s η),
      (∀ a, L (Pi.single a 1) = GreenRun.seedAfter (-η) (fun i => Pi.single i 1) ks (σ a)) ∧
      (∀ a, Φ (QuantumTorus.toFractionField s η (QuantumTorus.e s η (Pi.single a 1))) =
        coordinatesAlong (algebraMap k _ ((s ^ 2 : kˣ) : k)) ε
          (fun i => QuantumTorus.toFractionField s η (QuantumTorus.e s η (Pi.single i 1))) ks
          (σ a)) ∧
      ∀ x A B, QuantumTorus.toFractionField s η A * Φ (QuantumTorus.toFractionField s η x) =
          QuantumTorus.toFractionField s η B →
        torusToHahn s η θ A *
            (((GreenRun.args (-η) (fun i => Pi.single i 1) ks).map (hahnDilog s η θ)).prod *
              torusToHahn s η θ (QuantumTorus.map L hL x)) =
          torusToHahn s η θ B *
            ((GreenRun.args (-η) (fun i => Pi.single i 1) ks).map (hahnDilog s η θ)).prod := by
  classical
  cases nonempty_fintype I
  set C : I → I → ℤ := fun i => Pi.single i 1 with hCdef
  set v : I → I → ℤ := fun a => GreenRun.seedAfter (-η) C ks (σ a) with hvdef
  let L : (I → ℤ) →+ (I → ℤ) := (Fintype.linearCombination ℤ v).toAddMonoidHom
  have hLs : ∀ a, L (Pi.single a 1) = v a := fun a => by
    simp [L, Fintype.linearCombination_apply_single]
  have hLv : ∀ a b, η (v a) (v b) = η (C a) (C b) := by
    intro a b
    have h := form_greenRun hη ks hint hC (σ a) (σ b)
    rw [hσ, ← hC a b] at h
    exact_mod_cast h
  have hL : ∀ a b, η (L a) (L b) = η a b := by
    intro a b
    have ha : ∀ c : I → ℤ, c = ∑ i, c i • C i := by
      intro c
      ext l
      simp [hCdef, Finset.sum_apply, Pi.single_apply]
    rw [ha a, ha b]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
    simp only [hCdef, hLs, hLv]
  have hLsurj : Function.Surjective L := by
    have htop : (⊤ : AddSubgroup (I → ℤ)) ≤ L.range := by
      intro c _
      have hC' : ∀ i, C i ∈ L.range := fun i =>
        (AddSubgroup.closure_le _).2 (by
          rintro _ ⟨l, rfl⟩
          exact ⟨Pi.single (σ.symm l) 1, by rw [hLs, hvdef]; simp⟩)
          (mem_closure_greenRun (-η) ks C i)
      rw [← Finset.univ_sum_single c]
      refine sum_mem fun i _ => ?_
      have : (Pi.single i (c i) : I → ℤ) = c i • Pi.single i 1 := by
        ext l
        simp [Pi.single_apply]
      rw [this]
      exact zsmul_mem (hC' i) _
    exact fun c => htop (AddSubgroup.mem_top c)
  have hLinj : Function.Injective L :=
    OrzechProperty.injective_of_surjective_endomorphism L.toIntLinearMap hLsurj
  set ι' := QuantumTorus.toFractionField (R := k) s η with hι'
  have hι : Function.Injective ι' := QuantumTorus.toFractionField_injective ..
  have S := isSetting_torusToHahn θ hι
  set Q := (isUnit_prod_hahnDilog (t := s) (ω := η) (φ := θ) (GreenRun.args (-η) C ks)).unit
  have hQv : Q.val = ((GreenRun.args (-η) C ks).map (hahnDilog s η θ)).prod :=
    IsUnit.unit_spec _
  let f : QuantumTorus k s η →ₐ[k] HahnSeries ℤ (QuantumTorus k s η) :=
    (MulSemiringAction.toAlgEquiv k (HahnSeries ℤ (QuantumTorus k s η))
      (ConjAct.toConjAct Q)).toAlgHom.comp ((torusToHahn s η θ).comp (QuantumTorus.map L hL))
  have hf : ∀ y, f y = Q.val * torusToHahn s η θ (QuantumTorus.map L hL y) * Q⁻¹.val :=
    fun y => rfl
  have hX : ∀ i, IsImage ι' (torusToHahn s η θ) (ι' (QuantumTorus.e s η (C i)))
      ((1 : (HahnSeries ℤ (QuantumTorus k s η))ˣ).val * hahnMono s η θ (C i) *
        (1 : (HahnSeries ℤ (QuantumTorus k s η))ˣ)⁻¹.val) := fun i => by
    simpa using isImage_apply (ι := ι') (j := torusToHahn s η θ) (QuantumTorus.e s η (C i))
  obtain ⟨g, hg, himg⟩ := exists_algHom_isImage hι f
    (fun a => coordinatesAlong (algebraMap k _ ((s ^ 2 : kˣ) : k)) ε
      (fun i => ι' (QuantumTorus.e s η (C i))) ks (σ a)) fun a => by
    rw [hf, QuantumTorus.map_e, hLs, torusToHahn_e]
    exact isImage_coordinatesAlong hι hη hq ks hint hC hpos 1 Q
      (by rw [hQv, Units.val_one, one_mul]) hX (σ a)
  have hginj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
    have h := himg x
    rw [hx] at h
    have hz : IsImage ι' (torusToHahn s η θ) (0 : QuantumTorus.FractionField k s η) 0 := by
      simpa using isImage_apply (ι := ι') (j := torusToHahn s η θ) 0
    have h0 := h.unique S hz
    rw [hf, Units.mul_left_eq_zero, Units.mul_right_eq_zero,
      map_eq_zero_iff _ torusToHahn_injective,
      map_eq_zero_iff _ (QuantumTorus.map_injective L hL hLinj)] at h0
    exact h0
  let Φ₀ := QuantumTorus.FractionField.lift g hginj
  have hrange : Φ₀.range = ⊤ := by
    have hinv : ∀ z ∈ Φ₀.range, z⁻¹ ∈ Φ₀.range := by
      rintro _ ⟨z, rfl⟩
      exact ⟨z⁻¹, map_inv₀ Φ₀ z⟩
    have hgen : ∀ i, ι' (QuantumTorus.e s η (C i)) ∈ Φ₀.range := by
      refine mem_of_coordinatesAlong_mem hι hη hq _ hinv ks hint hC hpos 1 hX fun i => ?_
      refine ⟨ι' (QuantumTorus.e s η (C (σ.symm i))), ?_⟩
      show Φ₀ _ = _
      rw [QuantumTorus.FractionField.lift_toFractionField, hg, Equiv.apply_symm_apply]
    refine QuantumTorus.FractionField.eq_top_of_inv_mem _ (fun a => ?_) hinv
    refine QuantumTorus.FractionField.toFractionField_mem_of_closure _ (Set.range C) ?_ ?_ _
    · refine top_unique fun c _ => ?_
      rw [← Finset.univ_sum_single c]
      refine sum_mem fun i _ => ?_
      have : (Pi.single i (c i) : I → ℤ) = c i • C i := by
        ext l
        simp [hCdef, Pi.single_apply]
      rw [this]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    rintro _ ⟨i, rfl⟩
    refine ⟨hgen i, ?_⟩
    have h0 : η (C i) (C i) = 0 := by
      have := hη (C i) (C i)
      omega
    have h := hinv _ (hgen i)
    rw [QuantumTorus.FractionField.inv_toFractionField_e, h0, zpow_zero, Units.val_one,
      one_smul] at h
    exact h
  let Φ := AlgEquiv.ofBijective Φ₀ ⟨QuantumTorus.FractionField.lift_injective g hginj,
    fun y => (hrange ▸ Algebra.mem_top : y ∈ Φ₀.range)⟩
  have hΦ : ∀ x, Φ (ι' x) = g x := fun x =>
    QuantumTorus.FractionField.lift_toFractionField g hginj x
  refine ⟨L, hL, Φ, hLs, fun a => ?_, fun x A B hAB => ?_⟩
  · rw [hΦ, hg]
  rw [hΦ] at hAB
  rw [← hQv]
  refine (himg x).mul_conj_eq S ?_ hAB
  rw [hf, mul_assoc, Units.inv_mul, mul_one]

end QuasiRFactorisation
