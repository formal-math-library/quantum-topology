/-
Polytabloids over the rationals span an irreducible representation.
-/
import Canon.RepresentationTheory.Modular.SymmetricGroup

/-!
# Polytabloids over the rationals

Facts about the span of the polytabloids of a Young diagram over `ℚ`. A polytabloid is the signed
column sum applied to its tabloid (`YoungDiagram.polytabloid_eq`); the signed column sum of a
numbering maps the span of all polytabloids onto the line of that polytabloid
(`YoungDiagram.fibreSum_apply_mem_line`); as the standard inner product of tabloids is positive
definite, the span is an irreducible representation
(`YoungDiagram.spechtSubrep_eq_bot_or_eq_top`).
-/

open MonoidAlgebra Equiv

namespace YoungDiagram

section FibreSum

variable {N : ℕ}

/-- The sum of the permutations that keep a function on the points, weighted by a character. -/
noncomputable def fibreSum (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) : ℚ[Perm (Fin N)] :=
  ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin N) => ∀ a, g (π a) = g a), χ π • of ℚ _ π

/-- The sign of a permutation as a rational number. -/
noncomputable def signRat (N : ℕ) : Perm (Fin N) →* ℚ :=
  (Int.castRingHom ℚ).toMonoidHom.comp ((Units.coeHom ℤ).comp Perm.sign)

/-- A permutation that keeps the function is absorbed from the left by its weight. -/
theorem of_mul_fibreSum (χ : Perm (Fin N) →* ℚ) {g : Fin N → ℕ} {s : Perm (Fin N)}
    (hs : ∀ a, g (s a) = g a) : of ℚ _ s * fibreSum χ g = χ s⁻¹ • fibreSum χ g := by
  simp only [fibreSum, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, ← map_mul, smul_smul]
  refine Finset.sum_nbij' (fun π => s * π) (fun π => s⁻¹ * π) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro a
    rw [Perm.mul_apply, hs, hπ]
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro a
    rw [Perm.mul_apply, ← hs (s⁻¹ (π a)), Perm.coe_inv, Equiv.apply_symm_apply, hπ]
  · intro π _; simp
  · intro π _; simp
  · intro π _
    simp

/-- A permutation that keeps the function is absorbed from the right by its weight. -/
theorem fibreSum_mul_of (χ : Perm (Fin N) →* ℚ) {g : Fin N → ℕ} {s : Perm (Fin N)}
    (hs : ∀ a, g (s a) = g a) : fibreSum χ g * of ℚ _ s = χ s⁻¹ • fibreSum χ g := by
  simp only [fibreSum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, ← map_mul, smul_smul]
  refine Finset.sum_nbij' (fun π => π * s) (fun π => π * s⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro a
    rw [Perm.mul_apply, hπ, hs]
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro a
    rw [Perm.mul_apply, hπ, ← hs (s⁻¹ a), Perm.coe_inv, Equiv.apply_symm_apply]
  · intro π _; simp
  · intro π _; simp
  · intro π _
    rw [map_mul χ, mul_comm (χ s⁻¹), ← map_mul χ, mul_inv_cancel_right]

/-- The weighted sum is quasi-idempotent. -/
theorem fibreSum_mul_fibreSum (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) :
    fibreSum χ g * fibreSum χ g =
      ((Finset.univ.filter fun π : Perm (Fin N) => ∀ a, g (π a) = g a).card : ℚ) •
        fibreSum χ g := by
  conv_lhs => enter [1]; rw [fibreSum]
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun _ => fibreSum χ g) fun π hπ => ?_]
  · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
  · rw [smul_mul_assoc, of_mul_fibreSum χ (Finset.mem_filter.1 hπ).2, smul_smul, ← map_mul,
      mul_inv_cancel, map_one, one_smul]

/-- Conjugating the weighted sum by a permutation moves the function along it. -/
theorem of_mul_fibreSum_eq (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) (s : Perm (Fin N)) :
    of ℚ _ s * fibreSum χ g = fibreSum χ (g ∘ s.symm) * of ℚ _ s := by
  simp only [fibreSum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul]
  refine Finset.sum_nbij' (fun π => s * π * s⁻¹) (fun π => s⁻¹ * π * s) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact fun a => by simpa using hπ (s⁻¹ a)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact fun a => by simpa using hπ (s a)
  · intro π _; group
  · intro π _; group
  · intro π _
    rw [map_mul χ, map_mul χ, mul_comm (χ s) (χ π), mul_assoc, ← map_mul χ, mul_inv_cancel,
      map_one, mul_one, inv_mul_cancel_right]

end FibreSum

variable (μ : YoungDiagram)

/-- The column of an entry in a numbering. -/
def entryCol (t : μ.cells ≃ Fin μ.cells.card) : Fin μ.cells.card → ℕ := fun a => (t.symm a).1.2

/-- A place permutation moves a tabloid along its inverse. -/
theorem placePermutationFun_single {N : ℕ} (σ : Perm (Fin N)) (f : Fin N → ℕ) (c : ℚ) :
    Representation.placePermutationFun ℚ N ℕ σ (single f c) = single (f ∘ σ.symm) c := by
  let _ := arrowAction (G := Perm (Fin N)) (A := Fin N) (B := ℕ)
  exact Representation.ofMulAction_single σ f c

/-- The coefficient of a permuted vector. -/
theorem coeff_placePermutationFun {N : ℕ} (σ : Perm (Fin N)) (y : ℚ[Fin N → ℕ])
    (f : Fin N → ℕ) :
    (Representation.placePermutationFun ℚ N ℕ σ y).coeff f = y.coeff (f ∘ σ) := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single g c =>
    have hiff : g ∘ σ.symm = f ↔ g = f ∘ σ := by
      constructor
      · rintro rfl; funext a; simp
      · rintro rfl; funext a; simp
    rw [placePermutationFun_single]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]

/-- The coefficient of a weighted sum applied to a vector. -/
theorem coeff_fibreSum_apply {N : ℕ} (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) (y : ℚ[Fin N → ℕ])
    (f : Fin N → ℕ) :
    ((Representation.placePermutationFun ℚ N ℕ).asAlgebraHom (fibreSum χ g) y).coeff f =
      ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin N) => ∀ a, g (π a) = g a),
        χ π * y.coeff (f ∘ π) := by
  rw [fibreSum, map_sum, LinearMap.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul, Representation.asAlgebraHom_of, LinearMap.smul_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, coeff_placePermutationFun, smul_eq_mul]

/-- A polytabloid is the signed column sum applied to its tabloid. -/
theorem polytabloid_eq (t : μ.cells ≃ Fin μ.cells.card) :
    μ.polytabloid ℚ t = (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) (single (μ.tabloid t) 1) := by
  simp only [polytabloid, fibreSum, map_sum, LinearMap.sum_apply, map_smul,
    Representation.asAlgebraHom_of, LinearMap.smul_apply, placePermutationFun_single]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ]
  rfl

/-- The coefficient of a polytabloid at its own tabloid is one. -/
theorem coeff_polytabloid_self (t : μ.cells ≃ Fin μ.cells.card) :
    (μ.polytabloid ℚ t).coeff (μ.tabloid t) = 1 := by
  classical
  rw [polytabloid_eq, coeff_fibreSum_apply, Finset.sum_eq_single 1]
  · simp
  · intro π hπ hne
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg, mul_zero]
    intro h
    refine hne (Equiv.ext fun a => t.symm.injective (Subtype.ext (Prod.ext ?_ ?_)))
    · exact (congrFun h a).symm
    · exact (Finset.mem_filter.1 hπ).2 a
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩) h

/-- Moving a polytabloid by a permutation gives the polytabloid of the moved numbering. -/
theorem placePermutationFun_polytabloid_eq_trans (t : μ.cells ≃ Fin μ.cells.card)
    (σ : Perm (Fin μ.cells.card)) :
    Representation.placePermutationFun ℚ μ.cells.card ℕ σ (μ.polytabloid ℚ t) =
      μ.polytabloid ℚ (t.trans σ) := by
  rw [polytabloid_eq, polytabloid_eq, ← Representation.asAlgebraHom_of, ← Module.End.mul_apply,
    ← map_mul, of_mul_fibreSum_eq, map_mul, Module.End.mul_apply, Representation.asAlgebraHom_of,
    placePermutationFun_single]
  rfl

/-- The signed column sum of a numbering sends every tabloid of the diagram to a multiple of its
polytabloid. -/
theorem fibreSum_single_mem_line (s t : μ.cells ≃ Fin μ.cells.card) :
    (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
        (fibreSum (signRat _) (μ.entryCol t)) (single (μ.tabloid s) 1) ∈
      ℚ ∙ μ.polytabloid ℚ t := by
  classical
  by_cases hrep : ∃ a b, a ≠ b ∧ μ.entryCol t a = μ.entryCol t b ∧
      μ.tabloid s a = μ.tabloid s b
  · -- a transposition in the column fixes the tabloid
    obtain ⟨a, b, hab, hc, hf⟩ := hrep
    have hswap : ∀ {g : Fin μ.cells.card → ℕ}, g a = g b → ∀ x, g (swap a b x) = g x := by
      intro g hg x
      rcases eq_or_ne x a with rfl | hxa
      · rw [swap_apply_left, hg]
      · rcases eq_or_ne x b with rfl | hxb
        · rw [swap_apply_right, hg]
        · rw [swap_apply_of_ne_of_ne hxa hxb]
    set x := (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) (single (μ.tabloid s) 1) with hx
    have h1 : (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
        (fibreSum (signRat _) (μ.entryCol t) * of ℚ _ (swap a b)) (single (μ.tabloid s) 1) = x := by
      rw [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_of,
        placePermutationFun_single, symm_swap,
        show μ.tabloid s ∘ swap a b = μ.tabloid s from funext (hswap hf), hx]
    rw [fibreSum_mul_of _ (hswap hc), map_smul, LinearMap.smul_apply, ← hx] at h1
    have hsign : signRat _ (swap a b)⁻¹ = -1 := by simp [signRat, Perm.sign_swap hab]
    rw [hsign] at h1
    have h2 : (2 : ℚ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      rw [neg_one_smul, neg_add_cancel]
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero]
    exact zero_mem _
  · push Not at hrep
    -- the entries of one column sit in different rows, hence in the rows of that column
    have hcell : ∀ a, (μ.tabloid t a, μ.entryCol t a) ∈ μ := fun a =>
      (mem_cells _).1 (t.symm a).2
    let B : ℕ → ℕ → Finset (Fin μ.cells.card) := fun k j =>
      Finset.univ.filter fun a => μ.entryCol t a = j ∧ μ.tabloid t a < k
    let A : ℕ → ℕ → Finset (Fin μ.cells.card) := fun k j =>
      Finset.univ.filter fun a => μ.entryCol t a = j ∧ μ.tabloid s a < k
    have hB : ∀ k j, (B k j).card = min k (μ.colLen j) := by
      intro k j
      conv_rhs => rw [← Finset.card_range (min k (μ.colLen j))]
      refine Finset.card_bij' (fun a _ => μ.tabloid t a)
        (fun r hr => t ⟨(r, j), (mem_cells _).2 (mem_iff_lt_colLen.2
          ((Finset.mem_range.1 hr).trans_le (min_le_right _ _)))⟩) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨hj, hk⟩ := (Finset.mem_filter.1 ha).2
        rw [Finset.mem_range, lt_min_iff]
        exact ⟨hk, hj ▸ mem_iff_lt_colLen.1 (hcell a)⟩
      · intro r hr
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [entryCol]
        · simpa [tabloid] using (Finset.mem_range.1 hr).trans_le (min_le_left _ _)
      · intro a ha
        rw [← t.eq_symm_apply]
        exact Subtype.ext (Prod.ext rfl ((Finset.mem_filter.1 ha).2.1.symm))
      · intro r hr
        simp [tabloid]
    have hA : ∀ k j, (A k j).card ≤ (B k j).card := by
      intro k j
      rw [hB, le_min_iff]
      constructor
      · refine le_trans (Finset.card_le_card_of_injOn (μ.tabloid s) (fun a ha =>
          Finset.mem_range.2 (Finset.mem_filter.1 ha).2.2) fun a ha b hb h => ?_)
          (Finset.card_range k).le
        by_contra hne
        exact hrep a b hne ((Finset.mem_filter.1 ha).2.1.trans
          (Finset.mem_filter.1 hb).2.1.symm) h
      · refine le_trans (Finset.card_le_card (t := B (μ.colLen j) j) fun a ha => ?_)
          (by rw [hB]; exact min_le_right _ _)
        obtain ⟨hj, -⟩ := (Finset.mem_filter.1 ha).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hj ▸ mem_iff_lt_colLen.1 (hcell a)⟩
    have hlt : ∀ a, μ.tabloid s a < μ.colLen (μ.entryCol t a) := by
      intro a
      set k := μ.colLen (μ.entryCol t a)
      have hsum : ∀ f : Fin μ.cells.card → ℕ, (Finset.univ.filter fun b => f b < k).card =
          ∑ j ∈ Finset.univ.image (μ.entryCol t),
            (Finset.univ.filter fun b => μ.entryCol t b = j ∧ f b < k).card := by
        intro f
        rw [Finset.card_eq_sum_card_fiberwise (f := μ.entryCol t)
          (t := Finset.univ.image (μ.entryCol t))
          (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.filter_filter]
        exact congrArg Finset.card (Finset.filter_congr fun b _ => and_comm)
      have htot : (Finset.univ.filter fun b => μ.tabloid s b < k).card =
          (Finset.univ.filter fun b => μ.tabloid t b < k).card :=
        Finset.card_equiv (s.symm.trans t) fun b => by
          rw [Finset.mem_filter, Finset.mem_filter]
          simp [tabloid]
      rw [hsum, hsum] at htot
      have heq := (Finset.sum_eq_sum_iff_of_le fun j _ => hA k j).1 htot _
        (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      have hsub : A k (μ.entryCol t a) = B k (μ.entryCol t a) :=
        Finset.eq_of_subset_of_card_le (fun b hb => by
          obtain ⟨hj, -⟩ := (Finset.mem_filter.1 hb).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, ?_⟩
          have := mem_iff_lt_colLen.1 (hcell b)
          rwa [hj] at this) heq.ge
      have ha : a ∈ B k (μ.entryCol t a) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, mem_iff_lt_colLen.1 (hcell a)⟩
      rw [← hsub] at ha
      exact (Finset.mem_filter.1 ha).2.2
    let ψ : Fin μ.cells.card → Fin μ.cells.card := fun a =>
      t ⟨(μ.tabloid s a, μ.entryCol t a), (mem_cells _).2 (mem_iff_lt_colLen.2 (hlt a))⟩
    have hψ : Function.Injective ψ := by
      intro a b h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (t.injective h))
      by_contra hne
      exact hrep a b hne h2 h1
    let π : Perm (Fin μ.cells.card) :=
      (Equiv.ofBijective ψ ⟨hψ, Finite.injective_iff_surjective.1 hψ⟩).symm
    have hπ : ∀ a, π.symm a = ψ a := fun _ => rfl
    have hkeep : ∀ a, μ.entryCol t (π a) = μ.entryCol t a := by
      intro a
      conv_rhs => rw [← π.symm_apply_apply a, hπ]
      simp [ψ, entryCol]
    have hf : μ.tabloid s = μ.tabloid t ∘ π.symm := by
      funext a
      rw [Function.comp_apply, hπ]
      simp [ψ, tabloid]
    rw [hf, ← placePermutationFun_single, ← Representation.asAlgebraHom_of,
      ← Module.End.mul_apply, ← map_mul, fibreSum_mul_of _ hkeep, map_smul, LinearMap.smul_apply,
      ← polytabloid_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The signed column sum of a numbering sends the span of the polytabloids to the line of its
polytabloid. -/
theorem fibreSum_apply_mem_line (t : μ.cells ≃ Fin μ.cells.card)
    {w : ℚ[Fin μ.cells.card → ℕ]} (hw : w ∈ (μ.spechtSubrep ℚ).toSubmodule) :
    (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) w ∈ ℚ ∙ μ.polytabloid ℚ t := by
  change w ∈ Submodule.span ℚ (Set.range (μ.polytabloid ℚ)) at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    generalize hE : μ.polytabloid ℚ t = E
    rw [polytabloid, map_sum]
    refine Submodule.sum_mem _ fun π _ => ?_
    rw [map_zsmul, ← hE]
    exact zsmul_mem (μ.fibreSum_single_mem_line _ t) _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- **The span of the polytabloids over `ℚ` is irreducible.** -/
theorem spechtSubrep_eq_bot_or_eq_top (U : Submodule ℚ ℚ[Fin μ.cells.card → ℕ])
    (hle : U ≤ (μ.spechtSubrep ℚ).toSubmodule)
    (hU : ∀ σ, ∀ u ∈ U, Representation.placePermutationFun ℚ μ.cells.card ℕ σ u ∈ U) :
    U = ⊥ ∨ U = (μ.spechtSubrep ℚ).toSubmodule := by
  classical
  refine or_iff_not_imp_left.2 fun hne => le_antisymm hle ?_
  obtain ⟨u, huU, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hUalg : ∀ x : ℚ[Perm (Fin μ.cells.card)], ∀ y ∈ U,
      (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom x y ∈ U := by
    intro x y hy
    induction x using MonoidAlgebra.induction_on with
    | of σ => rw [Representation.asAlgebraHom_of]; exact hU σ y hy
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
    | smul r a ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ha
  obtain ⟨t, ht⟩ : ∃ t, (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) u ≠ 0 := by
    by_contra h
    push Not at h
    let L : ℚ[Fin μ.cells.card → ℕ] →ₗ[ℚ] ℚ :=
      Finsupp.linearCombination ℚ u.coeff ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
    have hLs : ∀ f, L (single f 1) = u.coeff f := fun f => by
      simp [L, MonoidAlgebra.coeffLinearEquiv, Finsupp.linearCombination_single]
    have hL : ∀ t, L (μ.polytabloid ℚ t) = 0 := by
      intro t
      have h0 := coeff_fibreSum_apply (signRat _) (μ.entryCol t) u (μ.tabloid t)
      rw [h t, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
      rw [h0, polytabloid, map_sum]
      refine Finset.sum_nbij' (fun π => π⁻¹) (fun π => π⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        exact fun a => by simpa [entryCol] using (hπ (π⁻¹ a)).symm
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        exact fun a => by simpa [entryCol] using (hπ (π⁻¹ a)).symm
      · intro π _; simp
      · intro π _; simp
      · intro π _
        rw [map_zsmul, hLs, zsmul_eq_mul]
        simp only [signRat, MonoidHom.coe_comp, Function.comp_apply, Perm.sign_inv]
        rfl
    have hLu : L u = 0 := by
      have : (μ.spechtSubrep ℚ).toSubmodule ≤ LinearMap.ker L :=
        Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact hL t)
      exact this (hle huU)
    refine hu (MonoidAlgebra.coeff_injective (Finsupp.ext fun f => ?_))
    have hsum : ∑ g ∈ u.coeff.support, u.coeff g * u.coeff g = 0 := by
      simpa [L, MonoidAlgebra.coeffLinearEquiv, Finsupp.linearCombination_apply, Finsupp.sum]
        using hLu
    by_contra hf
    simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hf
    exact hf (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun g _ => mul_self_nonneg _).1 hsum f (Finsupp.mem_support_iff.2 hf)))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (μ.fibreSum_apply_mem_line t (hle huU))
  have hc0 : c ≠ 0 := fun h0 => ht (by rw [← hc, h0, zero_smul])
  have het : μ.polytabloid ℚ t ∈ U :=
    (Submodule.smul_mem_iff U hc0).1 (hc ▸ hUalg _ u huU)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨t', rfl⟩
  have h := hU (t.symm.trans t') _ het
  rw [placePermutationFun_polytabloid_eq_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm,
    Equiv.refl_trans] at h
  exact h

end YoungDiagram
