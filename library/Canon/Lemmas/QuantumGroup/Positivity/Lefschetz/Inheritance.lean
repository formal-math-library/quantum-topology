/-
The mixed Hodge–Riemann property from a positive decomposition of the degree functional.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Middle

/-!
# Inheritance of the mixed Hodge–Riemann property

Let the functional `x ↦ deg (C x)` of an algebra be a nonnegative combination of functionals
`deg_γ (C_γ res_γ x)` along maps of rings that send classes of the cone to nef classes and the
annihilator of `C` to that of `C_γ`.  If
`B_γ / ann C_γ` has the mixed Hodge–Riemann property and the socle degree of `A / ann C` for
every `γ`, then so has `A / ann C`: a primitive class stays primitive in every component, and
the middle lemma signs its forms there.  This covers images of birational maps and degenerations
into several components.

* `HodgeRiemann.isMixedHR_of_decomposition`: the statement.
-/

namespace HodgeRiemann

variable {A : Type*} [CommRing A] [Algebra ℝ A] {L : LefschetzAlgebra A} {K : Set A}

/-- A product of nef classes can be adjoined to the class of a mixed Hodge–Riemann algebra. -/
theorem IsMixedHR.mul_list_prod (hK : IsOpenCone L K) {m : ℕ} {C : A} (hC : C ∈ L.gr m) :
    ∀ (l : List A) (e : ℕ), (∀ a ∈ l, IsNef L K a) → m + (l.length + e) = L.dim →
      IsMixedHR L K C (l.length + e) → IsMixedHR L K (C * l.prod) e
  | [], e, _, _, h => by simpa using h
  | a :: l, e, hl, he, h => by
    simp only [List.length_cons] at he h
    have hl' : ∀ b ∈ l, IsNef L K b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have h₁ := mul_list_prod hK hC l (e + 1) hl' (by omega)
      (by rwa [show l.length + (e + 1) = l.length + 1 + e by omega])
    have h₂ := h₁.descent hK (L.mul_mem hC (L.list_prod_mem fun b hb => (hl' b hb).1))
      (by omega) (hl a List.mem_cons_self)
    rwa [List.prod_cons, show C * (a * l.prod) = C * l.prod * a by ring]

variable {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ γ, CommRing (B γ)] [∀ γ, Algebra ℝ (B γ)]

/-- A decomposition of the functional of `A / ann C` along maps of rings to algebras with the
mixed Hodge–Riemann property and the same socle degree, the classes of `K` going to nef classes,
gives `A / ann C` the property. -/
theorem isMixedHR_of_decomposition (hK : IsOpenCone L K) {m e : ℕ} {C : A} (hC : C ∈ L.gr m)
    (hm : m + e = L.dim) {alg : ∀ γ, LefschetzAlgebra (B γ)} {cone : ∀ γ, Set (B γ)}
    (hcone : ∀ γ, IsOpenCone (alg γ) (cone γ)) {res : ∀ γ, A →ₐ[ℝ] B γ}
    (hres : ∀ γ n, ∀ x ∈ L.gr n, res γ x ∈ (alg γ).gr n)
    (hnef : ∀ γ, ∀ l ∈ K, IsNef (alg γ) (cone γ) (res γ l)) {deg : ι → ℕ} {C' : ∀ γ, B γ}
    (hC' : ∀ γ, C' γ ∈ (alg γ).gr (deg γ)) (hdim : ∀ γ, deg γ + e = (alg γ).dim)
    (hHR : ∀ γ, IsMixedHR (alg γ) (cone γ) (C' γ) e) {t : ι → ℝ} (ht : ∀ γ, 0 ≤ t γ)
    (hker : ∀ γ x, C * x = 0 → C' γ * res γ x = 0)
    (hdec : ∀ x, L.deg (C * x) = ∑ γ, t γ * (alg γ).deg (C' γ * res γ x)) :
    IsMixedHR L K C e := by
  -- the middle lemma in a component, after the slots of a list
  have hmid : ∀ (γ : ι) (i : ℕ) (r : List A), (∀ b ∈ r, b ∈ K) → r.length + 2 * i = e →
      ∀ c ∈ K, ∀ x ∈ L.gr i, C' γ * res γ r.prod * res γ c * res γ x = 0 →
      0 ≤ (-1 : ℝ) ^ i * (alg γ).deg (C' γ * res γ (r.prod * x * x)) ∧
        ((alg γ).deg (C' γ * res γ (r.prod * x * x)) = 0 →
          ∀ y ∈ L.gr i, (alg γ).deg (C' γ * res γ (r.prod * x * y)) = 0) := by
    intro γ i r hr hri c hc x hx h0
    have hR : (r.map (res γ)).prod = res γ r.prod := (map_list_prod (res γ) r).symm
    have hd := (show IsMixedHR (alg γ) (cone γ) (C' γ) ((r.map (res γ)).length + 2 * i) by
        rw [List.length_map, hri]; exact hHR γ) |> IsMixedHR.mul_list_prod (hcone γ) (hC' γ)
      (r.map (res γ)) (2 * i) (by simpa [List.forall_mem_map] using fun b hb => hnef γ b (hr b hb))
      (by rw [List.length_map, hri, hdim γ])
    rw [hR] at hd
    have hF : IsRelInterior (alg γ) (cone γ) ((L.gr 1).map (res γ).toLinearMap) (res γ c) := by
      refine ⟨?_, Submodule.mem_map_of_mem (hK.subset hc), hnef γ c hc, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact hres γ 1 v hv
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨ε, hε, hεK⟩ := hK.exists_add_mem c hc v hv
        exact ⟨ε, hε, fun s hs => by simpa using hnef γ _ (hεK s hs)⟩
    have hadj : ∀ y : A,
        res γ y ∈ Algebra.adjoin ℝ ((L.gr 1).map (res γ).toLinearMap : Set (B γ)) := fun y => by
      have hy : y ∈ Algebra.adjoin ℝ (L.gr 1 : Set A) := L.generated.symm ▸ Algebra.mem_top
      rw [Submodule.map_coe]
      exact (Algebra.adjoin_image ℝ (res γ) _).symm ▸ Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
    obtain ⟨h₁, h₂⟩ := hd.middle (hcone γ)
      ((alg γ).mul_mem (hC' γ) (hres γ _ _ (L.list_prod_mem fun b hb => hK.subset (hr b hb))))
      (by have := hdim γ; omega) hF (hres γ i x hx) (hadj x) h0
    have hassoc : ∀ y, C' γ * res γ r.prod * res γ x * res γ y =
        C' γ * res γ (r.prod * x * y) := fun y => by simp only [map_mul]; ring
    simp only [hassoc] at h₁ h₂
    refine ⟨h₁, fun h y hy => ?_⟩
    have := h₂ h (res γ y) (hres γ i y hy) (hadj y)
    rwa [hassoc] at this
  -- a class killed by `C` in every component of the decomposition
  have hzero : ∀ {n k : ℕ} {z : A}, z ∈ L.gr n → n + k = L.dim - m → n + m ≤ L.dim →
      (∀ y ∈ L.gr k, ∀ γ, t γ * (alg γ).deg (C' γ * res γ (z * y)) = 0) → C * z = 0 :=
    fun {n k z} hz hnk hnm h => L.eq_zero_of_deg_mul_eq_zero (L.mul_mem hC hz) (m := k) (by omega)
      fun y hy => by
        rw [mul_assoc, hdec]
        exact Finset.sum_eq_zero fun γ _ => h y hy γ
  -- one slot can be cancelled
  have hcancel : ∀ (i : ℕ) (r : List A), (∀ b ∈ r, b ∈ K) → r.length + 1 + 2 * i = e →
      ∀ a ∈ K, ∀ x ∈ L.gr i, C * (a * r.prod * x) = 0 → C * (r.prod * x) = 0 := by
    intro i r hr hri a ha x hx hax
    have h0 := fun γ => hker γ _ hax
    have hR : r.prod ∈ L.gr r.length := L.list_prod_mem fun b hb => hK.subset (hr b hb)
    rw [← mul_assoc]
    refine L.eq_zero_of_mul_gr_one (L.mul_mem (L.mul_mem hC hR) hx) (by omega)
      (hK.mul_eq_zero fun l hl => ?_)
    rw [mul_assoc, mul_assoc, ← mul_assoc r.prod]
    refine hzero (k := i) (L.mul_mem (L.mul_mem hR hx) (hK.subset hl)) (by omega) (by omega)
      fun y hy γ => ?_
    obtain ⟨ε, hε, hεK⟩ := hK.exists_add_mem a ha l (hK.subset hl)
    set s := -(ε / 2)
    have hs : |s| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
    have hQ : ∀ c ∈ K,
        0 ≤ (-1 : ℝ) ^ i * (alg γ).deg (C' γ * res γ (r.prod * x * x * c)) ∧
          ((alg γ).deg (C' γ * res γ (r.prod * x * x * c)) = 0 →
            ∀ y ∈ L.gr i, (alg γ).deg (C' γ * res γ (r.prod * x * y * c)) = 0) := by
      intro c hc
      have h := hmid γ i (c :: r) (List.forall_mem_cons.2 ⟨hc, hr⟩)
        (by rw [List.length_cons]; omega) a ha x hx (by
          rw [show C' γ * res γ (c :: r).prod * res γ a * res γ x =
            C' γ * res γ (a * r.prod * x) * res γ c by
              simp only [List.prod_cons, map_mul]; ring, h0 γ, zero_mul])
      simp only [List.prod_cons] at h
      have hassoc : ∀ y, c * r.prod * x * y = r.prod * x * y * c := fun y => by ring
      simpa only [hassoc] using h
    have ha0 : ∀ y, (alg γ).deg (C' γ * res γ (r.prod * x * y * a)) = 0 := fun y => by
      rw [show r.prod * x * y * a = a * r.prod * x * y by ring, map_mul _ (a * r.prod * x) y,
        ← mul_assoc, h0 γ, zero_mul, map_zero]
    have h₁ := (hQ l hl).1
    have h₂ := (hQ _ (hεK s hs)).1
    rw [mul_add, mul_smul_comm, map_add, map_smul, mul_add, mul_smul_comm, map_add, map_smul,
      ha0, zero_add, smul_eq_mul] at h₂
    have hQ0 : (alg γ).deg (C' γ * res γ (r.prod * x * x * l)) = 0 := by
      have hsneg : s < 0 := neg_neg_of_pos (half_pos hε)
      have : (-1 : ℝ) ^ i * (alg γ).deg (C' γ * res γ (r.prod * x * x * l)) ≤ 0 := by
        by_contra hpos
        have := mul_neg_of_neg_of_pos hsneg (not_le.1 hpos)
        linarith [mul_left_comm s ((-1 : ℝ) ^ i)
          ((alg γ).deg (C' γ * res γ (r.prod * x * x * l)))]
      exact (mul_eq_zero.1 (le_antisymm this h₁)).resolve_left (pow_ne_zero _ (by norm_num))
    have h₃ := (hQ l hl).2 hQ0 y hy
    rw [show r.prod * x * l * y = r.prod * x * y * l by ring, h₃, mul_zero]
  intro i j hij l hl x hx
  -- products of slots are cancelled one at a time
  have hsub : ∀ (k : ℕ), k + 1 + 2 * i = e → ∀ (w : List A), (∀ b ∈ w, b ∈ K) → w.length ≤ k →
      (∀ v : List A, (∀ b ∈ v, b ∈ K) → v.length + w.length = k →
        C * (v.prod * (w.prod * x)) = 0) →
      ∀ v : List A, (∀ b ∈ v, b ∈ K) → v.length = k → C * (v.prod * x) = 0 := by
    intro k hk w
    induction w with
    | nil => exact fun _ _ h v hv hvk => by simpa using h v hv (by simpa using hvk)
    | cons b w ih =>
      intro hw hlen h
      simp only [List.length_cons] at hlen h
      refine ih (fun c hc => hw c (List.mem_cons_of_mem b hc)) (by omega) fun v hv hvk => ?_
      obtain ⟨a, v, rfl⟩ := List.exists_cons_of_length_pos (l := v) (by omega)
      have h₁ := h v (fun c hc => hv c (List.mem_cons_of_mem a hc))
        (by simp only [List.length_cons] at hvk; omega)
      have h₂ := hcancel i (a :: v ++ w)
        (List.forall_mem_append.2 ⟨hv, fun c hc => hw c (List.mem_cons_of_mem b hc)⟩)
        (by simp only [List.length_append]; omega) b (hw b List.mem_cons_self) x hx (by
          rw [List.prod_cons] at h₁
          rw [List.prod_append, List.prod_cons]
          linear_combination a * h₁)
      rw [List.prod_append, mul_assoc] at h₂
      exact h₂
  have hdown : ∀ k, k + 2 * i ≤ e → (∀ v : List A, (∀ b ∈ v, b ∈ K) → v.length = k →
      C * (v.prod * x) = 0) → C * x = 0 := by
    intro k
    induction k with
    | zero => exact fun _ h => by simpa using h [] (by simp) rfl
    | succ k ih =>
      intro hk h
      refine ih (by omega) fun v hv hvk => ?_
      rw [← mul_assoc]
      refine L.eq_zero_of_mul_gr_one
        (L.mul_mem (L.mul_mem hC (L.list_prod_mem fun b hb => hK.subset (hv b hb))) hx)
        (by omega) (hK.mul_eq_zero fun c hc => ?_)
      rw [← h (c :: v) (List.forall_mem_cons.2 ⟨hc, hv⟩) (by simpa using hvk), List.prod_cons]
      ring
  have hHL : C * (∏ s, l s) * x = 0 → C * x = 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    refine hdown k (by omega) (hsub k (by omega) (List.ofFn fun s => l s.succ)
      (List.forall_mem_ofFn_iff.2 fun s => hl _) (by simp) fun v _ hvk => ?_)
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hvk)
    simp only [List.prod_nil, one_mul]
    refine hcancel i _ (List.forall_mem_ofFn_iff.2 fun s => hl _) (by rw [List.length_ofFn]; omega)
      (l 0) (hl 0) x hx ?_
    rw [List.prod_ofFn, ← Fin.prod_univ_succ, ← mul_assoc, h0]
  refine ⟨hHL, fun l₀ hl₀ h0 => ?_⟩
  have hq := fun γ => hmid γ i (List.ofFn l) (List.forall_mem_ofFn_iff.2 hl)
    (by rw [List.length_ofFn]; omega) l₀ hl₀ x hx (by
      rw [List.prod_ofFn, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
      exact hker γ _ (by rw [← h0]; ring))
  rw [List.prod_ofFn] at hq
  have hsum : ∀ y, L.deg (C * (∏ s, l s) * x * y) =
      ∑ γ, t γ * (alg γ).deg (C' γ * res γ ((∏ s, l s) * x * y)) := fun y => by
    rw [← hdec]
    congr 1
    ring
  refine ⟨?_, fun hzero' => hHL ?_⟩
  · rw [hsum, Finset.mul_sum]
    exact Finset.sum_nonneg fun γ _ => by
      rw [mul_left_comm]
      exact mul_nonneg (ht γ) (hq γ).1
  · rw [hsum] at hzero'
    rw [mul_assoc]
    refine hzero (k := i) (L.mul_mem (L.prod_mem fun s => hK.subset (hl s)) hx) (by omega)
      (by omega) fun y hy γ => ?_
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun δ _ => mul_nonneg (ht δ) (hq δ).1).1
      (by
        simp only [mul_left_comm (t _) ((-1 : ℝ) ^ i), ← Finset.mul_sum, hzero', mul_zero])
      γ (Finset.mem_univ γ)
    rcases mul_eq_zero.1 hterm with h | h
    · rw [h, zero_mul]
    · rw [(hq γ).2 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))) y hy, mul_zero]

end HodgeRiemann
