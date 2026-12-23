/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AffineSystem
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelBundle

/-!
# Bases adapted to families of flags

Let a chain of subspaces be spanned by the columns of matrices of rational functions.  Where it
has an adapted family of vectors subject to affine conditions, and to memberships in the members
of the chain of vectors affine in the family, it has rational ones on finitely many constructible
pieces.  The independence in the graded pieces is witnessed by annihilating functionals, so that
everything is one affine system off the zeros of one determinant.

## Main results

* `SkeinStructure.Constructible.exists_rational_adapted_pieces`.
* `SkeinStructure.Constructible.isConstructible_setOf_exists_adapted`.
-/

open Set Module MvPolynomial
open scoped Matrix

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type}

/-- An affine condition read on some of the unknowns is affine. -/
theorem IsAffineOn.comp {ι ι' : Type*} [Fintype ι] [Fintype ι'] {X : Set (σ → ℝ)}
    {φ : (σ → ℝ) → (ι' → ℂ) → ℂ} (hφ : IsAffineOn φ X) (e : ι' → ι) :
    IsAffineOn (fun x (g : ι → ℂ) => φ x (g ∘ e)) X := by
  obtain ⟨a, c, ha, hc, h⟩ := hφ
  obtain ⟨a', c', ha', hc', h'⟩ := (IsAffineOn.sum Finset.univ fun i _ =>
    (isAffineOn_unknown (e i) X).rational_mul (ha i)).add hc.isAffineOn
  exact ⟨a', c', ha', hc', fun x hx g => (h x hx (g ∘ e)).trans (h' x hx g)⟩

/-- Inclusions between column spaces define constructible sets. -/
theorem isConstructible_setOf_range_le {ι : Type*} [Fintype ι] {X : Set (σ → ℝ)}
    (hX : IsConstructible X) {A B : (σ → ℝ) → Matrix ι ι ℂ}
    (hA : ∀ i k, IsRationalOn (fun x => A x i k) X)
    (hB : ∀ i k, IsRationalOn (fun x => B x i k) X) :
    IsConstructible {x ∈ X | (A x).mulVecLin.range ≤ (B x).mulVecLin.range} := by
  classical
  have h := isConstructible_setOf_exists_affine hX
    (φ := fun t : ι × ι => fun x (g : ι × ι → ℂ) => ∑ k, B x t.1 k * g (k, t.2) - A x t.1 t.2)
    (fun t => (IsAffineOn.sum _ fun k _ => (isAffineOn_unknown (k, t.2) X).rational_mul
      (hB t.1 k)).sub (hA t.1 t.2).isAffineOn) 1
  convert h using 1
  ext x
  refine and_congr_right fun _ => ⟨fun hle => ?_, fun ⟨g, hg, _⟩ => ?_⟩
  · choose c hc using fun l => LinearMap.mem_range.1 (hle ⟨Pi.single l 1, rfl⟩)
    refine ⟨fun t => c t.2 t.1, fun t => sub_eq_zero.2 ?_, by simp⟩
    have := congrFun (hc t.2) t.1
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at this
    exact this
  · have hAB : A x = B x * Matrix.of fun k l => g (k, l) :=
      Matrix.ext fun i l => (sub_eq_zero.1 (hg (i, l))).symm
    rintro _ ⟨v, rfl⟩
    exact ⟨(Matrix.of fun k l => g (k, l)) *ᵥ v, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAB]⟩

section quotient

variable {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The span of a family independent modulo a subspace, with that subspace, has the sum of the
dimensions. -/
theorem finrank_span_image_sup {E' : Submodule K V} (b : κ → V) (s : Finset κ)
    (h : ∀ c : κ → K, ∑ p ∈ s, c p • b p ∈ E' → ∀ p ∈ s, c p = 0) :
    finrank K ↥(Submodule.span K (b '' s) ⊔ E') = finrank K E' + s.card := by
  classical
  set q : s → V ⧸ E' := fun p => E'.mkQ (b p)
  set F := Submodule.span K (b '' s) ⊔ E'
  have hq : LinearIndependent K q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have := h (fun x => if hx : x ∈ s then c ⟨x, hx⟩ else 0) ?_ p p.2
    · simpa using this
    · rw [← E'.ker_mkQ, LinearMap.mem_ker, map_sum, ← hc, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun x _ => by simp [q]
  have hspan : F.map E'.mkQ = Submodule.span K (Set.range q) := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, Submodule.map_span]
    congr 1
    ext v
    simp [q]
  have hdim := (E'.mkQ.comp F.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (p := E') (q := F) le_sup_right).finrank_eq, hspan,
    finrank_span_eq_card hq, Fintype.card_coe] at hdim
  omega

/-- A family spans a subspace over a smaller one with the least dimension exactly when it is
independent modulo the smaller one and the dimensions fit. -/
theorem eq_span_sup_and_finrank_iff {E E' : Submodule K V} (hle : E' ≤ E) (b : κ → V)
    (s : Finset κ) (hb : ∀ p ∈ s, b p ∈ E) :
    E = Submodule.span K (b '' s) ⊔ E' ∧ finrank K E = finrank K E' + s.card ↔
      finrank K E = finrank K E' + s.card ∧
        ∀ c : κ → K, ∑ p ∈ s, c p • b p ∈ E' → ∀ p ∈ s, c p = 0 := by
  classical
  constructor
  · rintro ⟨hE, hdim⟩
    refine ⟨hdim, fun c hc p hp => ?_⟩
    by_contra hne
    -- one vector of the family is redundant
    have hbp : b p ∈ Submodule.span K (b '' ↑(s.erase p)) ⊔ E' := by
      have hrest : ∑ q ∈ s.erase p, c q • b q ∈ Submodule.span K (b '' ↑(s.erase p)) :=
        Submodule.sum_mem _ fun q hq =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, Finset.mem_coe.2 hq, rfl⟩)
      rw [← Submodule.smul_mem_iff _ hne]
      have := Submodule.sub_mem _ (Submodule.mem_sup_right hc)
        (Submodule.mem_sup_left (T := E') hrest)
      rwa [← Finset.add_sum_erase _ _ hp, add_sub_cancel_right] at this
    have hspan : Submodule.span K (b '' s) ⊔ E' ≤ Submodule.span K (b '' ↑(s.erase p)) ⊔ E' :=
      sup_le (Submodule.span_le.2 (by
        rintro _ ⟨q, hq, rfl⟩
        rcases eq_or_ne q p with rfl | hqp
        · exact hbp
        · exact Submodule.mem_sup_left
            (Submodule.subset_span ⟨q, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqp, hq⟩), rfl⟩)))
        le_sup_right
    have h1 := Submodule.finrank_mono (hE.le.trans hspan)
    have h2 := (Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span K (b '' ↑(s.erase p))) E').trans (Nat.add_le_add_right
      (by
        rw [← Finset.coe_image]
        exact (finrank_span_finset_le_card _).trans Finset.card_image_le :
        finrank K (Submodule.span K (b '' ↑(s.erase p))) ≤ (s.erase p).card) _)
    have h3 := Finset.card_erase_add_one hp
    omega
  · rintro ⟨hdim, hind⟩
    have hsup : Submodule.span K (b '' s) ⊔ E' ≤ E :=
      sup_le (Submodule.span_le.2 (by rintro _ ⟨p, hp, rfl⟩; exact hb p hp)) hle
    refine ⟨(Submodule.eq_of_le_of_finrank_le hsup ?_).symm, hdim⟩
    rw [finrank_span_image_sup b s hind, hdim]

omit [FiniteDimensional K V] in
open scoped Classical in
/-- A family independent modulo a subspace has dual functionals killing the subspace. -/
theorem exists_dual_of_indep {E' : Submodule K V} {b : κ → V} {s : Finset κ}
    (h : ∀ c : κ → K, ∑ p ∈ s, c p • b p ∈ E' → ∀ p ∈ s, c p = 0) :
    ∃ φ : κ → Dual K V, (∀ p, E' ≤ LinearMap.ker (φ p)) ∧
      ∀ p ∈ s, ∀ q ∈ s, φ p (b q) = if p = q then 1 else 0 := by
  classical
  let L : (s → K) →ₗ[K] V ⧸ E' := Fintype.linearCombination K fun p : s => E'.mkQ (b p)
  have hL : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    funext p
    have := h (fun x => if hx : x ∈ s then c ⟨x, hx⟩ else 0) ?_ p p.2
    · simpa using this
    · rw [← E'.ker_mkQ, LinearMap.mem_ker, map_sum, ← LinearMap.mem_ker.1 hc, ← Finset.sum_attach]
      simp [L, Fintype.linearCombination_apply, Finset.univ_eq_attach]
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hL
  refine ⟨fun p => if hp : p ∈ s then (LinearMap.proj ⟨p, hp⟩ ∘ₗ g) ∘ₗ E'.mkQ else 0,
    fun p v hv => ?_, fun p hp q hq => ?_⟩
  · simp only [LinearMap.mem_ker]
    split_ifs
    · simp [(Submodule.Quotient.mk_eq_zero E').2 hv]
    · rfl
  · have hLq : L (Pi.single ⟨q, hq⟩ 1) = E'.mkQ (b q) := by
      simp [L, Fintype.linearCombination_apply_single]
    have hgq : g (E'.mkQ (b q)) = Pi.single ⟨q, hq⟩ 1 := by
      rw [← hLq]
      exact LinearMap.congr_fun hg _
    simp only [dif_pos hp]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hgq, LinearMap.proj_apply,
      Pi.single_apply]
    simp [Subtype.ext_iff]

end quotient

/-- The conditions asked of a family `b` adapted to the chain `N`: it lies in the members `r`,
it spans them over the next ones with the least dimensions, the vectors `w` lie in the members
`t`, and the functions `φ` vanish. -/
def IsAdapted {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] (N : ℕ → Matrix ι ι ℂ) (D : ℕ) (r : κ → ℕ)
    (w : μ → (κ × ι → ℂ) → ι → ℂ) (t : μ → ℕ) (φ : ν → (κ × ι → ℂ) → ℂ) (b : κ × ι → ℂ) :
    Prop :=
  (∀ p, (fun i => b (p, i)) ∈ (N (r p)).mulVecLin.range) ∧
    (∀ u < D, (N u).mulVecLin.range =
        Submodule.span ℂ ((fun p i => b (p, i)) '' {p | r p = u}) ⊔
          (N (u + 1)).mulVecLin.range ∧
      finrank ℂ (N u).mulVecLin.range =
        finrank ℂ (N (u + 1)).mulVecLin.range + (Finset.univ.filter fun p => r p = u).card) ∧
    (∀ m, w m b ∈ (N (t m)).mulVecLin.range) ∧ ∀ m, φ m b = 0

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  {X : Set (σ → ℝ)} {N : ℕ → (σ → ℝ) → Matrix ι ι ℂ} {D : ℕ} {r : κ → ℕ}
  {w : μ → (σ → ℝ) → (κ × ι → ℂ) → ι → ℂ} {t : μ → ℕ} {φ : ν → (σ → ℝ) → (κ × ι → ℂ) → ℂ}

/-- **Rational adapted families on pieces.** -/
theorem exists_rational_adapted_pieces (hX : IsConstructible X)
    (hN : ∀ u i k, IsRationalOn (fun x => N u x i k) X) (hr : ∀ p, r p < D)
    (hchain : ∀ x ∈ X, ∀ u < D, (N (u + 1) x).mulVecLin.range ≤ (N u x).mulVecLin.range)
    (hw : ∀ m i, IsAffineOn (fun x b => w m x b i) X) (hφ : ∀ m, IsAffineOn (φ m) X) :
    ∃ (K : ℕ) (S : Fin K → Set (σ → ℝ)) (b : Fin K → (σ → ℝ) → κ × ι → ℂ),
      (∀ k, IsConstructible (S k)) ∧ (Pairwise fun k k' => Disjoint (S k) (S k')) ∧
      {x ∈ X | ∃ g, IsAdapted (N · x) D r (w · x) t (φ · x) g} = ⋃ k, S k ∧
      (∀ k q, IsRationalOn (fun x => b k x q) (S k)) ∧
      ∀ k, ∀ x ∈ S k, IsAdapted (N · x) D r (w · x) t (φ · x) (b k x) := by
  classical
  -- the dimensions are as they should be on a constructible set
  set X' := {x ∈ X | ∀ u : Fin D, (N u x).rank = (N (u + 1) x).rank +
    (Finset.univ.filter fun p => r p = (u : ℕ)).card}
  have hX'X : X' ⊆ X := sep_subset _ _
  have hX' : IsConstructible X' :=
    isConstructible_setOf_ranks hX (M := fun u : Fin (D + 1) => N u) (fun u => hN u)
      fun ρ => ∀ u : Fin D, ρ u.castSucc = ρ u.succ +
        (Finset.univ.filter fun p => r p = (u : ℕ)).card
  -- the unknowns: the family, the functionals, and the witnesses of the memberships
  let J := (κ × ι) ⊕ (κ × ι) ⊕ ((κ ⊕ μ) × ι)
  let Φ : ((κ ⊕ μ) × ι) ⊕ (κ × ι) ⊕ ν → (σ → ℝ) → (J → ℂ) → ℂ := Sum.elim
    (fun s x g => ∑ k, N (Sum.elim r t s.1) x s.2 k * g (Sum.inr (Sum.inr (s.1, k))) -
      Sum.elim (fun p i => g (Sum.inl (p, i))) (fun m => w m x (g ∘ Sum.inl)) s.1 s.2)
    (Sum.elim (fun s x g => ∑ i, N (r s.1 + 1) x i s.2 * g (Sum.inr (Sum.inl (s.1, i))))
      fun m x g => φ m x (g ∘ Sum.inl))
  have hΦ : ∀ s, IsAffineOn (Φ s) X' := by
    rintro (⟨p | m, i⟩ | ⟨p, k⟩ | m)
    · exact (IsAffineOn.sum _ fun k _ => (isAffineOn_unknown _ X').rational_mul
        ((hN _ i k).mono hX'X)).sub (isAffineOn_unknown _ X')
    · refine (IsAffineOn.sum _ fun k _ => (isAffineOn_unknown _ X').rational_mul
        ((hN _ i k).mono hX'X)).sub ?_
      obtain ⟨a, c, ha, hc, h⟩ := (hw m i).comp (Sum.inl : κ × ι → J)
      exact ⟨a, c, fun j => (ha j).mono hX'X, hc.mono hX'X, fun x hx => h x (hX'X hx)⟩
    · exact IsAffineOn.sum _ fun i _ => (isAffineOn_unknown _ X').rational_mul
        ((hN _ i k).mono hX'X)
    · obtain ⟨a, c, ha, hc, h⟩ := (hφ m).comp (Sum.inl : κ × ι → J)
      exact ⟨a, c, fun j => (ha j).mono hX'X, hc.mono hX'X, fun x hx => h x (hX'X hx)⟩
  let P : MvPolynomial J ℂ := (Matrix.of fun p q => if r p = r q then
    ∑ i, MvPolynomial.X (Sum.inr (Sum.inl (p, i))) * MvPolynomial.X (Sum.inl (q, i)) else 0).det
  have hP : ∀ g : J → ℂ, eval g P = (Matrix.of fun p q => if r p = r q then
      ∑ i, g (Sum.inr (Sum.inl (p, i))) * g (Sum.inl (q, i)) else 0).det := fun g => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext p q
    simp only [Matrix.map_apply, Matrix.of_apply]
    split <;> simp
  have hrank : ∀ u x, finrank ℂ (N u x).mulVecLin.range = (N u x).rank := fun u x => rfl
  -- solutions of the system are the adapted families
  have hiff : ∀ x ∈ X, ∀ b, IsAdapted (N · x) D r (w · x) t (φ · x) b ↔
      x ∈ X' ∧ ∃ g : J → ℂ, (∀ s, Φ s x g = 0) ∧ eval g P ≠ 0 ∧ g ∘ Sum.inl = b := by
    intro x hx b
    constructor
    · rintro ⟨hmem, hadapt, hwm, hφ0⟩
      have hx' : x ∈ X' := ⟨hx, fun u => (hadapt u u.2).2⟩
      choose h hh using hmem
      choose h' hh' using hwm
      have hindep := fun u (hu : u < D) =>
        ((eq_span_sup_and_finrank_iff (hchain x hx u hu) (fun p i => b (p, i))
          (Finset.univ.filter fun p => r p = u)
          fun p hp => (Finset.mem_filter.1 hp).2 ▸ ⟨h p, hh p⟩).1
          (by simpa using hadapt u hu)).2
      choose ψ hψ hψδ using fun u : Fin D => exists_dual_of_indep (hindep u u.2)
      let a : κ × ι → ℂ := fun s => ψ ⟨r s.1, hr s.1⟩ s.1 (Pi.single s.2 1)
      have ha : ∀ p (v : ι → ℂ), ∑ i, a (p, i) * v i = ψ ⟨r p, hr p⟩ p v := fun p v => by
        conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, smul_eq_mul, mul_comm]
      refine ⟨hx', Sum.elim b (Sum.elim a fun s => Sum.elim h h' s.1 s.2),
        ?_, ?_, rfl⟩
      · rintro (⟨p | m, i⟩ | ⟨p, k⟩ | m)
        · exact sub_eq_zero.2 (congrFun (hh p) i)
        · exact sub_eq_zero.2 (congrFun (hh' m) i)
        · show ∑ i, N (r p + 1) x i k * a (p, i) = 0
          rw [Finset.sum_congr rfl fun i _ => mul_comm (N (r p + 1) x i k) (a (p, i)), ha]
          refine LinearMap.mem_ker.1 (hψ _ p ⟨Pi.single k 1, ?_⟩)
          exact Matrix.mulVec_single_one _ _
        · exact hφ0 m
      · rw [hP]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [show (Matrix.of fun p q => if r p = r q then
            ∑ i, a (p, i) * b (q, i) else 0) = (1 : Matrix κ κ ℂ) from ?_, Matrix.det_one]
        · exact one_ne_zero
        ext p q
        rw [Matrix.of_apply, Matrix.one_apply]
        by_cases hpq : r p = r q
        · rw [if_pos hpq, ha p fun i => b (q, i)]
          exact hψδ _ p (by simp) q (by simp [hpq])
        · rw [if_neg hpq, if_neg (fun h => hpq (congrArg r h))]
    · rintro ⟨hx', g, hg, hdet, rfl⟩
      have hmem : ∀ p, (fun i => g (Sum.inl (p, i))) ∈ (N (r p) x).mulVecLin.range := fun p =>
        ⟨fun k => g (Sum.inr (Sum.inr (Sum.inl p, k))),
          funext fun i => sub_eq_zero.1 (hg (Sum.inl (Sum.inl p, i)))⟩
      refine ⟨hmem, fun u hu => ?_, fun m => ⟨fun k => g (Sum.inr (Sum.inr (Sum.inr m, k))),
        funext fun i => sub_eq_zero.1 (hg (Sum.inl (Sum.inr m, i)))⟩,
        fun m => hg (Sum.inr (Sum.inr m))⟩
      have hfil : {p | r p = u} = ↑(Finset.univ.filter fun p => r p = u) := by simp
      rw [hfil]
      refine (eq_span_sup_and_finrank_iff (hchain x hx u hu) _ _ fun p hp => ?_).2
        ⟨by simpa [hrank] using hx'.2 ⟨u, hu⟩, fun c hc p hp => ?_⟩
      · exact (Finset.mem_filter.1 hp).2 ▸ hmem p
      obtain ⟨v, hv⟩ := hc
      simp only [Function.comp_apply] at hv
      by_contra hcp
      rw [hP] at hdet
      refine hdet (Matrix.exists_mulVec_eq_zero_iff.1
        ⟨fun q => if r q = u then c q else 0, fun h => hcp ?_, funext fun p' => ?_⟩)
      · simpa [(Finset.mem_filter.1 hp).2] using congrFun h p
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      by_cases hp' : r p' = u
      · calc _ = ∑ i, g (Sum.inr (Sum.inl (p', i))) *
              (∑ q ∈ Finset.univ.filter fun q => r q = u,
                c q • fun i => g (Sum.inl (q, i))) i := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hq : r q = u
              · simp only [hp', hq, if_pos, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => by ring
              · simp [hq]
          _ = ∑ k, (∑ i, N (r p' + 1) x i k * g (Sum.inr (Sum.inl (p', i)))) * v k := by
              rw [← hv]
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
                Finset.sum_mul, hp']
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := Finset.sum_eq_zero fun k _ => by
              rw [show ∑ i, N (r p' + 1) x i k * g (Sum.inr (Sum.inl (p', i))) = 0 from
                hg (Sum.inr (Sum.inl (p', k))), zero_mul]
      · exact Finset.sum_eq_zero fun q _ => by
          by_cases hq : r q = u
          · simp [hq, hp']
          · simp [hq]
  obtain ⟨K, S, g, hS, hd, hU, hgR, hsol⟩ :=
    exists_rational_affine_solution_pieces hX' hΦ P
  have hSX' : ∀ k, S k ⊆ X' := fun k x hx =>
    ((Set.ext_iff.1 hU x).2 (mem_iUnion.2 ⟨k, hx⟩)).1
  refine ⟨K, S, fun k x => g k x ∘ Sum.inl, hS, hd, ?_, fun k q => hgR k _, fun k x hx =>
    (hiff x (hX'X (hSX' k hx)) _).2 ⟨hSX' k hx, g k x, (hsol k x hx).1, (hsol k x hx).2, rfl⟩⟩
  rw [← hU]
  ext x
  refine ⟨fun ⟨hx, b, hb⟩ => ?_, fun ⟨hx', g, hg, hgP⟩ =>
    ⟨hX'X hx', _, (hiff x (hX'X hx') _).2 ⟨hx', g, hg, hgP, rfl⟩⟩⟩
  obtain ⟨hx', g, hg, hgP, -⟩ := (hiff x hx b).1 hb
  exact ⟨hx', g, hg, hgP⟩

/-- **Chains with adapted families form a constructible set.** -/
theorem isConstructible_setOf_exists_adapted (hX : IsConstructible X)
    (hN : ∀ u i k, IsRationalOn (fun x => N u x i k) X) (hr : ∀ p, r p < D)
    (hchain : ∀ x ∈ X, ∀ u < D, (N (u + 1) x).mulVecLin.range ≤ (N u x).mulVecLin.range)
    (hw : ∀ m i, IsAffineOn (fun x b => w m x b i) X) (hφ : ∀ m, IsAffineOn (φ m) X) :
    IsConstructible {x ∈ X | ∃ g, IsAdapted (N · x) D r (w · x) t (φ · x) g} := by
  obtain ⟨K, S, b, hS, -, hU, -⟩ := exists_rational_adapted_pieces hX hN hr hchain hw hφ
  rw [hU]
  simpa using IsConstructible.iUnion_finset Finset.univ fun k _ => hS k

end SkeinStructure.Constructible
