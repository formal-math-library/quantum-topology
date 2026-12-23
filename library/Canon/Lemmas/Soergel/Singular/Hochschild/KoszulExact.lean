import Canon.Soergel.HochschildHomology
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Exactness of Koszul complexes of variables

For endomorphisms `θ i` with operators `D i` that divide by `θ i` once the earlier ones are set
to zero, the Koszul complex of `θ` has an explicit contracting homotopy away from the empty set.
The variables of a polynomial ring have such operators, and so have their images under an
algebra automorphism.

## Main results

* `Soergel.exists_koszulDiff_eq_of_division`: exactness from division operators.
* `Soergel.exists_koszulDiff_mulLeft_eq`: exactness for a family of variables, transported by an
  automorphism.
* `Soergel.sub_mem_of_X_sub_mem`: the kernel of a split map of polynomial rings.
-/

noncomputable section

namespace Soergel

open MvPolynomial

variable {k : Type} [CommRing k] {n : ℕ} {V : Type} [AddCommGroup V] [Module k V]

section Division

variable (θ D : Fin n → V →ₗ[k] V)

open Classical in
/-- The homotopy of division operators: at a set with least element `m` the value of `D m` on
the value at the rest. -/
def divisionHomotopy (f : Finset (Fin n) → V) (J : Finset (Fin n)) : V :=
  if h : J.Nonempty then D (J.min' h) (f (J.erase (J.min' h))) else 0

variable {θ D}

/-- Away from the empty set the homotopy contracts the Koszul complex. -/
theorem koszulDiff_divisionHomotopy (hgt : ∀ i j, i < j → ∀ x, D i (θ j x) = θ j (D i x))
    (hlt : ∀ i j, j < i → ∀ x, D i (θ j x) = 0)
    (heq : ∀ i x, D i (θ i x) = x - ∑ j ∈ Finset.Iio i, θ j (D j x))
    (f : Finset (Fin n) → V) {J : Finset (Fin n)} (hJ : J.Nonempty) :
    koszulDiff θ (divisionHomotopy D f) J + divisionHomotopy D (koszulDiff θ f) J = f J := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = J.min' hJ := ⟨_, rfl⟩
  have hmJ : m ∈ J := hm ▸ J.min'_mem hJ
  have hmin : ∀ i, i ∈ J → m ≤ i := fun i hi => hm ▸ J.min'_le i hi
  have hins : (J.erase m)ᶜ = insert m Jᶜ := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, ne_eq]
    tauto
  have hsplit : Jᶜ = Jᶜ.filter (· < m) ∪ Jᶜ.filter (m < ·) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hi => ?_, by tauto⟩
    rcases lt_trichotomy i m with h | h | h
    · exact Or.inl ⟨hi, h⟩
    · exact absurd (h ▸ hmJ) hi
    · exact Or.inr ⟨hi, h⟩
  have hdisj : Disjoint (Jᶜ.filter (· < m)) (Jᶜ.filter (m < ·)) :=
    Finset.disjoint_left.2 fun i h1 h2 =>
      lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hlow : Jᶜ.filter (· < m) = Finset.Iio m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio, and_iff_right_iff_imp]
    exact fun h hi => not_le.2 h (hmin i hi)
  simp only [divisionHomotopy, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hJ, ← hm,
    Finset.insert_nonempty, ↓reduceDIte]
  rw [hins, Finset.sum_insert (by simpa using hmJ), map_add, map_sum]
  have hself : ((insert m (J.erase m)).filter (fun j => j < m)).card = 0 := by
    rw [Finset.insert_erase hmJ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i hi => not_lt.2 (hmin i hi)
  rw [hself, pow_zero, one_smul, Finset.insert_erase hmJ, heq, hsplit,
    Finset.sum_union hdisj, Finset.sum_union hdisj]
  have h1 : ∑ i ∈ Jᶜ.filter (· < m), ((-1 : ℤ) ^ ((insert i J).filter (fun j => j < i)).card) •
      θ i (D ((insert i J).min' (Finset.insert_nonempty i J))
        (f ((insert i J).erase ((insert i J).min' (Finset.insert_nonempty i J))))) =
      ∑ i ∈ Finset.Iio m, θ i (D i (f J)) := by
    rw [← hlow]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter, Finset.mem_compl] at hi
    have hi' : (insert i J).min' (Finset.insert_nonempty i J) = i := by
      rw [Finset.min'_insert i J hJ, ← hm]
      simp [hi.2.le]
    have hc : ((insert i J).filter (fun j => j < i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact lt_irrefl _
      · exact not_lt.2 (hi.2.le.trans (hmin j hj))
    rw [hi', hc, pow_zero, one_smul, Finset.erase_insert hi.1]
  have h2 : ∑ i ∈ Jᶜ.filter (· < m),
      D m (((-1 : ℤ) ^ ((insert i (J.erase m)).filter (fun j => j < i)).card) •
        θ i (f (insert i (J.erase m)))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_zsmul, hlt _ _ (Finset.mem_filter.1 hi).2, smul_zero]
  have h3 : ∀ i ∈ Jᶜ.filter (m < ·), ((-1 : ℤ) ^ ((insert i J).filter (fun j => j < i)).card) •
      θ i (D ((insert i J).min' (Finset.insert_nonempty i J))
        (f ((insert i J).erase ((insert i J).min' (Finset.insert_nonempty i J))))) +
      D m (((-1 : ℤ) ^ ((insert i (J.erase m)).filter (fun j => j < i)).card) •
        θ i (f (insert i (J.erase m)))) = 0 := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_compl] at hi
    have hi' : (insert i J).min' (Finset.insert_nonempty i J) = m := by
      rw [Finset.min'_insert i J hJ, ← hm]
      simp [hi.2.le]
    have hne : i ≠ m := hi.2.ne'
    have hc : ((insert i J).filter (fun j => j < i)).card =
        ((insert i (J.erase m)).filter (fun j => j < i)).card + 1 := by
      have : (insert i J).filter (fun j => j < i) =
          insert m ((insert i (J.erase m)).filter (fun j => j < i)) := by
        rw [← Finset.erase_insert_of_ne hne, Finset.filter_erase, Finset.insert_erase]
        exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hmJ, hi.2⟩
      rw [this, Finset.card_insert_of_notMem]
      simp [hne.symm]
    rw [hi', Finset.erase_insert_of_ne hne, map_zsmul, hgt _ _ hi.2, hc, pow_succ, mul_neg,
      mul_one, neg_smul, neg_add_cancel]
  have h4 := Finset.sum_eq_zero h3
  rw [Finset.sum_add_distrib] at h4
  rw [h1, h2, zero_add]
  rw [add_add_add_comm, h4, add_zero, add_sub_cancel]

/-- **Exactness.** A cycle of the Koszul complex is a boundary if its value at the empty set is in
the span of the images of the operators. -/
theorem exists_koszulDiff_eq_of_division (hgt : ∀ i j, i < j → ∀ x, D i (θ j x) = θ j (D i x))
    (hlt : ∀ i j, j < i → ∀ x, D i (θ j x) = 0)
    (heq : ∀ i x, D i (θ i x) = x - ∑ j ∈ Finset.Iio i, θ j (D j x))
    (hcomm : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) {f : Finset (Fin n) → V}
    (hf : koszulDiff θ f = 0) (h0 : f ∅ ∈ ⨆ i, LinearMap.range (θ i)) :
    ∃ g, koszulDiff θ g = f := by
  classical
  refine ⟨divisionHomotopy D f, funext fun J => ?_⟩
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have hE : ∀ x ∈ ⨆ i, LinearMap.range (θ i), ∑ i, θ i (D i x) = x := by
      intro x hx
      induction hx using Submodule.iSup_induction' with
      | mem j x hx =>
        obtain ⟨y, rfl⟩ := hx
        have hu : (Finset.univ : Finset (Fin n)) =
            insert j (Finset.Iio j ∪ Finset.Ioi j) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
            Finset.mem_Ioi, true_iff]
          exact (lt_trichotomy i j).elim (fun h => Or.inr (Or.inl h))
            fun h => h.elim Or.inl fun h => Or.inr (Or.inr h)
        rw [hu, Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.2 fun i h1 h2 =>
          lt_asymm (Finset.mem_Iio.1 h1) (Finset.mem_Ioi.1 h2)), heq, map_sub, map_sum]
        have h1 : ∑ i ∈ Finset.Iio j, θ i (D i (θ j y)) =
            ∑ i ∈ Finset.Iio j, θ j (θ i (D i y)) :=
          Finset.sum_congr rfl fun i hi => by
            rw [hgt _ _ (Finset.mem_Iio.1 hi)]
            exact LinearMap.congr_fun (hcomm i j) _
        have h2 : ∑ i ∈ Finset.Ioi j, θ i (D i (θ j y)) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hlt _ _ (Finset.mem_Ioi.1 hi), map_zero]
        rw [h1, h2, add_zero, sub_add_cancel]
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Finset.compl_empty]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hE _ h0)
    simp [divisionHomotopy, Finset.filter_singleton]
  · have h := koszulDiff_divisionHomotopy hgt hlt heq f hJ
    rw [hf] at h
    simpa [divisionHomotopy] using h

end Division

section Polynomial

variable {σ : Type} (e : Fin n → σ)

open Classical in
/-- Division by the variable `X (e i)` after setting the earlier ones of the family to zero. -/
def variableDivision (i : Fin n) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (basisMonomials σ k).constr k fun α =>
    if (∀ j < i, α (e j) = 0) ∧ α (e i) ≠ 0 then monomial (α - Finsupp.single (e i) 1) 1 else 0

open Classical in
theorem variableDivision_monomial (i : Fin n) (α : σ →₀ ℕ) :
    variableDivision e i (monomial α (1 : k)) =
      if (∀ j < i, α (e j) = 0) ∧ α (e i) ≠ 0 then monomial (α - Finsupp.single (e i) 1) 1
      else 0 := by
  have h := (basisMonomials σ k).constr_basis k (fun α : σ →₀ ℕ =>
    if (∀ j < i, α (e j) = 0) ∧ α (e i) ≠ 0 then monomial (α - Finsupp.single (e i) 1) (1 : k)
    else 0) α
  rwa [coe_basisMonomials] at h

variable {e}

/-- A cycle of the Koszul complex of a family of variables is a boundary if its value at the
empty set is in their ideal. -/
theorem exists_koszulDiff_mulLeft_X_eq (he : Function.Injective e)
    {f : Finset (Fin n) → MvPolynomial σ k}
    (hf : koszulDiff (fun i => LinearMap.mulLeft k (X (e i))) f = 0)
    (h0 : f ∅ ∈ Ideal.span (Set.range fun i => X (e i))) :
    ∃ g, koszulDiff (fun i => LinearMap.mulLeft k (X (e i))) g = f := by
  classical
  have hmon : ∀ (i : Fin n) (α : σ →₀ ℕ),
      (LinearMap.mulLeft k (X (e i)) : MvPolynomial σ k →ₗ[k] _) (monomial α 1) =
        monomial (α + Finsupp.single (e i) 1) 1 := fun i α => by
    rw [LinearMap.mulLeft_apply, X, monomial_mul, mul_one, add_comm]
  refine exists_koszulDiff_eq_of_division (D := variableDivision e) ?_ ?_ ?_
    (fun i j => LinearMap.ext fun x => mul_left_comm _ _ _) hf ?_
  · intro i j hij
    suffices h : variableDivision e i ∘ₗ LinearMap.mulLeft k (X (e j)) =
        LinearMap.mulLeft k (X (e j)) ∘ₗ variableDivision e i from LinearMap.congr_fun h
    refine (basisMonomials σ k).ext fun α => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, hmon, variableDivision_monomial]
    have hne : ∀ l ≤ i, Finsupp.single (e j) (1 : ℕ) (e l) = 0 := fun l hl =>
      Finsupp.single_eq_of_ne fun h => (hl.trans_lt hij).ne (he h.symm).symm
    have hiff : ((∀ l < i, (α + Finsupp.single (e j) (1 : ℕ)) (e l) = 0) ∧
        (α + Finsupp.single (e j) (1 : ℕ)) (e i) ≠ 0) ↔ ((∀ l < i, α (e l) = 0) ∧ α (e i) ≠ 0) := by
      simp only [Finsupp.coe_add, Pi.add_apply, hne i le_rfl, add_zero]
      exact and_congr_left' (forall₂_congr fun l hl => by rw [hne l hl.le, add_zero])
    by_cases h : (∀ l < i, α (e l) = 0) ∧ α (e i) ≠ 0
    · rw [if_pos (hiff.2 h), if_pos h, hmon]
      congr 2
      rw [tsub_add_eq_add_tsub]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h.2)
    · rw [if_neg fun h' => h (hiff.1 h'), if_neg h, map_zero]
  · intro i j hji
    suffices h : variableDivision e i ∘ₗ LinearMap.mulLeft k (X (e j)) = 0 from
      LinearMap.congr_fun h
    refine (basisMonomials σ k).ext fun α => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, hmon, variableDivision_monomial,
      LinearMap.zero_apply]
    rw [if_neg]
    rintro ⟨h, -⟩
    simpa using h j hji
  · intro i
    have key : ∀ m : ℕ, ∀ α : σ →₀ ℕ,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m),
          (LinearMap.mulLeft k (X (e j)) : MvPolynomial σ k →ₗ[k] _)
            (variableDivision e j (monomial α 1)) =
          if ∀ j : Fin n, (j : ℕ) < m → α (e j) = 0 then 0 else monomial α 1 := by
      intro m α
      split_ifs with h
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [variableDivision_monomial, if_neg fun h' => h'.2 (h j (Finset.mem_filter.1 hj).2),
          map_zero]
      · push Not at h
        obtain ⟨j₁, hj₁, hα⟩ := h
        obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter fun j : Fin n => α (e j) ≠ 0) id ⟨j₁, by simpa using hα⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj₀ hmin
        have hlt₀ : (j₀ : ℕ) < m := lt_of_le_of_lt (hmin j₁ hα) hj₁
        rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt₀⟩)
          fun j _ hj => ?_, variableDivision_monomial,
          if_pos ⟨fun j hj => by_contra fun h => absurd (hmin j h) hj.not_ge, hj₀⟩, hmon,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj₀))]
        rw [variableDivision_monomial, if_neg, map_zero]
        rintro ⟨h1, h2⟩
        exact hj₀ (h1 _ (lt_of_le_of_ne (hmin j h2) (Ne.symm hj)))
    have hfilter : Finset.Iio i = Finset.univ.filter (fun j : Fin n => (j : ℕ) < i) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def
    suffices h : variableDivision e i ∘ₗ LinearMap.mulLeft k (X (e i)) = LinearMap.id -
        ∑ j ∈ Finset.Iio i,
          (LinearMap.mulLeft k (X (e j)) : MvPolynomial σ k →ₗ[k] _) ∘ₗ variableDivision e j by
      intro x
      simpa using LinearMap.congr_fun h x
    refine (basisMonomials σ k).ext fun α => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.sum_apply, hfilter]
    rw [key i α, hmon, variableDivision_monomial, add_tsub_cancel_right]
    have hiff : ((∀ l < i, (α + Finsupp.single (e i) (1 : ℕ)) (e l) = 0) ∧
        (α + Finsupp.single (e i) (1 : ℕ)) (e i) ≠ 0) ↔ ∀ l : Fin n, (l : ℕ) < i → α (e l) = 0 := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, and_true, Fin.lt_def]
      exact forall₂_congr fun l hl => by
        rw [Finsupp.single_eq_of_ne fun h => absurd (congrArg Fin.val (he h.symm)) (by omega)]
        simp
    simp only [hiff]
    split_ifs <;> simp
  · change f ∅ ∈ Submodule.span _ _ at h0
    generalize f ∅ = z at h0 ⊢
    induction h0 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem i ⟨1, by simp⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x hx' hx =>
      clear hx'
      induction hx using Submodule.iSup_induction' with
      | mem i x hx =>
        obtain ⟨y, rfl⟩ := hx
        exact Submodule.mem_iSup_of_mem i ⟨a * y, by simp [mul_left_comm]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy

/-- A cycle of the Koszul complex of the images of a family of variables under an automorphism
is a boundary if its value at the empty set is in the ideal of these images. -/
theorem exists_koszulDiff_mulLeft_eq (he : Function.Injective e)
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) {h : Fin n → MvPolynomial σ k}
    (hφ : ∀ i, φ (X (e i)) = h i) {f : Finset (Fin n) → MvPolynomial σ k}
    (hf : koszulDiff (fun i => LinearMap.mulLeft k (h i)) f = 0)
    (h0 : f ∅ ∈ Ideal.span (Set.range h)) :
    ∃ g, koszulDiff (fun i => LinearMap.mulLeft k (h i)) g = f := by
  have hcomm : ∀ (g : Finset (Fin n) → MvPolynomial σ k) (J : Finset (Fin n)),
      φ (koszulDiff (fun i => LinearMap.mulLeft k (X (e i))) g J) =
        koszulDiff (fun i => LinearMap.mulLeft k (h i)) (fun J' => φ (g J')) J := by
    intro g J
    simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply, map_sum,
      map_zsmul, map_mul, hφ]
  have hinv : ∀ i, φ.symm (h i) = X (e i) := fun i => by rw [← hφ, AlgEquiv.symm_apply_apply]
  obtain ⟨g, hg⟩ := exists_koszulDiff_mulLeft_X_eq he (f := fun J => φ.symm (f J))
    (funext fun J => φ.injective <| by
      rw [hcomm]
      simp only [AlgEquiv.apply_symm_apply, Pi.zero_apply, map_zero]
      exact congrFun hf J)
    (by
      have hmem := Ideal.mem_map_of_mem φ.symm h0
      rw [Ideal.map_span, ← Set.range_comp] at hmem
      simpa only [Function.comp_def, hinv] using hmem)
  refine ⟨fun J => φ (g J), funext fun J => ?_⟩
  rw [← hcomm, hg, AlgEquiv.apply_symm_apply]

/-- If an endomorphism of the polynomials moves every variable by an element of an ideal, it
moves every polynomial by one. -/
theorem sub_mem_of_X_sub_mem (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (I : Ideal (MvPolynomial σ k)) (h : ∀ s, X s - ψ (X s) ∈ I) (f : MvPolynomial σ k) :
    f - ψ f ∈ I := by
  have heq : Ideal.Quotient.mkₐ k I = (Ideal.Quotient.mkₐ k I).comp ψ :=
    algHom_ext fun s => by
      simpa [Ideal.Quotient.eq] using h s
  have := AlgHom.congr_fun heq f
  simpa [Ideal.Quotient.eq] using this

end Polynomial

end Soergel
