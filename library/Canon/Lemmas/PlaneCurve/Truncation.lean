/-
Ideals of finite colength of a plane curve germ seen in the truncated local ring.
-/
import Canon.Lemmas.Grassmannian.Coframe
import Canon.Lemmas.PlaneCurve.GermAlgebra
import Canon.PlaneCurve.NestedHilbert

/-!
# Ideals in the truncated local ring

The ideals of `R = ℂ{x, y}/(f)` containing `𝔪^N` correspond to the subspaces of `R/𝔪^N` stable
under multiplication by `x` and `y`.  Hence for `N ≥ l + m` the nested pairs of colengths `l` and
`l + m` form a Zariski closed subset of a product of two Grassmannians, and changing `N` gives
regular maps.

## Main results

* `PlaneCurve.finite_truncation`.
* `PlaneCurve.exists_ideal_of_mul_mem`.
* `PlaneCurve.exists_nestedPairsEquiv`.
* `PlaneCurve.nestedHilbertSpaceAt_eq`.
* `PlaneCurve.exists_nestedPairsEquiv_nestedHilbertSpaceAt`.
* `PlaneCurve.isZariskiClosedPair_nestedHilbertImage`.
* `PlaneCurve.exists_regular_nestedHilbertImage_equiv`.
-/

open Module MvPolynomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace PlaneCurve

variable (f : convergentSeries) (N : ℕ)

/-- The quotient map from the local ring to `R/𝔪^N`. -/
noncomputable abbrev toTruncation : LocalRing f →ₐ[ℂ] Truncation f N :=
  Ideal.Quotient.factorₐ ℂ le_sup_left

theorem toTruncation_surjective : Function.Surjective (toTruncation f N) :=
  Ideal.Quotient.factor_surjective le_sup_left

theorem truncate_eq_map (I : Ideal (LocalRing f)) :
    truncate f N I = (I.map (toTruncation f N)).restrictScalars ℂ := by
  conv_rhs => rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (Ideal.span {f}))
    Ideal.Quotient.mk_surjective I]
  rw [truncate]
  congr 1
  rw [show Ideal.map (toTruncation f N) = Ideal.map (Ideal.Quotient.factor le_sup_left :
      LocalRing f →+* Truncation f N) from rfl, Ideal.map_map, Ideal.Quotient.factor_comp_mk]

theorem ker_toTruncation : RingHom.ker (toTruncation f N) = maximalIdeal f ^ N := by
  ext x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : (maximalIdeal f ^ N).comap (Ideal.Quotient.mk (Ideal.span {f})) =
      Ideal.span {f} ⊔ origin ^ N := by
    rw [maximalIdeal, ← Ideal.map_pow, Ideal.comap_map_of_surjective _
      Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  rw [← Ideal.mem_comap (f := Ideal.Quotient.mk (Ideal.span {f})) (K := maximalIdeal f ^ N), h,
    RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The algebra `R/𝔪^N` is finite dimensional. -/
theorem finite_truncation : Module.Finite ℂ (Truncation f N) := by
  obtain ⟨V, hV, -, htop⟩ := exists_fg_le_adjoin_sup_pow N
  have : Module.Finite ℂ V := Module.Finite.iff_fg.2 hV
  refine Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span {f} ⊔ origin ^ N)).toLinearMap.comp V.subtype) fun t => ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨v, hv, r, hr, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top : g ∈ ⊤))
  refine ⟨⟨v, hv⟩, (Ideal.Quotient.eq.2 ?_)⟩
  simpa using Ideal.mem_sup_right (S := Ideal.span {f}) hr

/-- The images of `x` and `y` in `R/𝔪^N`. -/
noncomputable abbrev truncationX (i : Fin 2) : Truncation f N :=
  Ideal.Quotient.mk _ (X i)

/-- A subspace of `R/𝔪^N` stable under multiplication by `x` and `y` is the image of an ideal
containing `𝔪^N`. -/
theorem exists_ideal_of_mul_mem (W : Submodule ℂ (Truncation f N))
    (h : ∀ i, ∀ w ∈ W, truncationX f N i * w ∈ W) :
    ∃ I : Ideal (LocalRing f), maximalIdeal f ^ N ≤ I ∧ truncate f N I = W := by
  obtain ⟨V, -, hVA, htop⟩ := exists_fg_le_adjoin_sup_pow N
  let S : Subalgebra ℂ convergentSeries :=
  { carrier := {g | ∀ w ∈ W, Ideal.Quotient.mk _ g * w ∈ W}
    mul_mem' := fun {a b} ha hb w hw => by
      rw [map_mul, mul_assoc]
      exact ha _ (hb w hw)
    add_mem' := fun {a b} ha hb w hw => by
      rw [map_add, add_mul]
      exact W.add_mem (ha w hw) (hb w hw)
    algebraMap_mem' := fun c w hw => by
      rw [Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def]
      exact W.smul_mem c hw }
  have hS : Algebra.adjoin ℂ {X 0, X 1} ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · exact h 0
    · exact h 1
  have hmul : ∀ t : Truncation f N, ∀ w ∈ W, t * w ∈ W := by
    intro t w hw
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨v, hv, r, hr, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top : g ∈ ⊤))
    rw [map_add, add_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right hr), zero_mul,
      add_zero]
    exact hS (hVA hv) w hw
  let W' : Ideal (Truncation f N) :=
  { carrier := W
    add_mem' := fun ha hb => W.add_mem ha hb
    zero_mem' := W.zero_mem
    smul_mem' := fun t w hw => hmul t w hw }
  refine ⟨W'.comap (toTruncation f N), (ker_toTruncation f N).ge.trans (Ideal.ker_le_comap _), ?_⟩
  rw [truncate_eq_map, Ideal.map_comap_of_surjective _ (toTruncation_surjective f N)]
  rfl

variable {f N} {I J : Ideal (LocalRing f)}

theorem toTruncation_mem_truncate_iff (hI : maximalIdeal f ^ N ≤ I) {x : LocalRing f} :
    toTruncation f N x ∈ truncate f N I ↔ x ∈ I := by
  rw [truncate_eq_map, Submodule.restrictScalars_mem, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ (toTruncation_surjective f N), ← RingHom.ker_eq_comap_bot,
    ker_toTruncation, sup_eq_left.2 hI]

theorem truncate_le_truncate_iff (hI : maximalIdeal f ^ N ≤ I) :
    truncate f N J ≤ truncate f N I ↔ J ≤ I := by
  refine ⟨fun h x hx => (toTruncation_mem_truncate_iff hI).1 (h ?_), fun h => ?_⟩
  · rw [truncate_eq_map]
    exact Ideal.mem_map_of_mem _ hx
  · simp only [truncate_eq_map]
    exact (Submodule.restrictScalars_le ℂ).2 (Ideal.map_mono h)

theorem truncate_injective (hI : maximalIdeal f ^ N ≤ I) (hJ : maximalIdeal f ^ N ≤ J)
    (h : truncate f N I = truncate f N J) : I = J :=
  le_antisymm ((truncate_le_truncate_iff hJ).1 h.le) ((truncate_le_truncate_iff hI).1 h.ge)

/-- An ideal containing `𝔪^N` and its image in `R/𝔪^N` have the same colength. -/
theorem rank_quotient_truncate (hI : maximalIdeal f ^ N ≤ I) :
    Module.rank ℂ (Truncation f N ⧸ truncate f N I) = Module.rank ℂ (LocalRing f ⧸ I) := by
  let L : LocalRing f →ₗ[ℂ] Truncation f N ⧸ truncate f N I :=
    (truncate f N I).mkQ.comp (toTruncation f N).toLinearMap
  have hL : Function.Surjective L :=
    (Submodule.mkQ_surjective _).comp (toTruncation_surjective f N)
  have hker : LinearMap.ker L = I.restrictScalars ℂ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact toTruncation_mem_truncate_iff hI
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ I).rank_eq, ← hker]
  exact (L.quotKerEquivOfSurjective hL).rank_eq.symm

theorem mul_mem_truncate (hJ : maximalIdeal f * I ≤ J) (i : Fin 2) {w : Truncation f N}
    (hw : w ∈ truncate f N I) : truncationX f N i * w ∈ truncate f N J := by
  rw [truncate_eq_map, Submodule.restrictScalars_mem] at hw ⊢
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (toTruncation_surjective f N)).1 hw
  rw [show truncationX f N i = toTruncation f N (Ideal.Quotient.mk _ (X i)) from rfl, ← map_mul]
  refine Ideal.mem_map_of_mem _ (hJ (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ?_) ha))
  exact Ideal.subset_span (by fin_cases i <;> simp)

theorem maximalIdeal_mul_le (hJ : maximalIdeal f ^ N ≤ J)
    (h : ∀ i, ∀ w ∈ truncate f N I, truncationX f N i * w ∈ truncate f N J) :
    maximalIdeal f * I ≤ J := by
  refine Ideal.mul_le.2 fun r hr s hs => ?_
  obtain ⟨g, hg, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hr
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hg
  have hX : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (X i) * s ∈ J := fun i => by
    rw [← toTruncation_mem_truncate_iff hJ, map_mul]
    refine h i _ ?_
    rw [truncate_eq_map]
    exact Ideal.mem_map_of_mem _ hs
  rw [map_add, map_mul, map_mul, add_mul, mul_assoc, mul_assoc]
  exact J.add_mem (J.mul_mem_left _ (hX 0)) (J.mul_mem_left _ (hX 1))

variable {l m : ℕ}

theorem pow_le_fst {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : p ∈ nestedPairs f l m)
    (hN : l + m ≤ N) : maximalIdeal f ^ N ≤ p.1 :=
  (Ideal.pow_le_pow_right (le_of_add_le_left hN)).trans (maximalIdeal_pow_le_of_rank_eq hp.2.2.1)

theorem pow_le_snd {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : p ∈ nestedPairs f l m)
    (hN : l + m ≤ N) : maximalIdeal f ^ N ≤ p.2 :=
  (Ideal.pow_le_pow_right hN).trans (maximalIdeal_pow_le_of_rank_eq hp.2.2.2)

/-- For `N ≥ l + m` the nested pairs are in bijection with their images in `R/𝔪^N`. -/
theorem exists_nestedPairsEquiv (hN : l + m ≤ N) :
    ∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m N,
      ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f N p.1.1 ∧
        (e p).1.2.toSubmodule = truncate f N p.1.2 := by
  choose A hA using fun p : nestedPairs f l m => Grassmannian.exists_toSubmodule_eq (l := l)
    (truncate f N p.1.1) ((rank_quotient_truncate (pow_le_fst p.2 hN)).trans p.2.2.2.1)
  choose B hB using fun p : nestedPairs f l m => Grassmannian.exists_toSubmodule_eq (l := l + m)
    (truncate f N p.1.2) ((rank_quotient_truncate (pow_le_snd p.2 hN)).trans p.2.2.2.2)
  let g : nestedPairs f l m → nestedHilbertImage f l m N := fun p =>
    ⟨(A p, B p), p.1, p.2, (hA p).symm, (hB p).symm⟩
  have hinj : Function.Injective g := fun p q hpq => by
    have h : (A p, B p) = (A q, B q) := congrArg Subtype.val hpq
    rw [Prod.mk.injEq] at h
    refine Subtype.ext (Prod.ext
      (truncate_injective (pow_le_fst p.2 hN) (pow_le_fst q.2 hN) ?_)
      (truncate_injective (pow_le_snd p.2 hN) (pow_le_snd q.2 hN) ?_))
    · rw [← hA p, ← hA q, h.1]
    · rw [← hB p, ← hB q, h.2]
  have hsurj : Function.Surjective g := by
    rintro ⟨W, p, hp, h₁, h₂⟩
    exact ⟨⟨p, hp⟩, Subtype.ext (Prod.ext (Grassmannian.ext ((hA _).trans h₁))
      (Grassmannian.ext ((hB _).trans h₂)))⟩
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun p => ⟨hA p, hB p⟩⟩

/-- For `N ≥ l + m` the image consists of the pairs `W₂ ⊆ W₁` with `x W₁, y W₁ ⊆ W₂`. -/
theorem mem_nestedHilbertImage_iff (hN : l + m ≤ N)
    (W : Grassmannian ℂ (Truncation f N) l × Grassmannian ℂ (Truncation f N) (l + m)) :
    W ∈ nestedHilbertImage f l m N ↔ W.2.toSubmodule ≤ W.1.toSubmodule ∧
      ∀ i, ∀ w ∈ W.1.toSubmodule, truncationX f N i * w ∈ W.2.toSubmodule := by
  constructor
  · rintro ⟨p, hp, h₁, h₂⟩
    rw [← h₁, ← h₂]
    exact ⟨(truncate_le_truncate_iff (pow_le_fst hp hN)).2 hp.1,
      fun i w hw => mul_mem_truncate hp.2.1 i hw⟩
  · rintro ⟨hle, hmul⟩
    obtain ⟨I, hI, hIW⟩ :=
      exists_ideal_of_mul_mem f N W.1.toSubmodule fun i w hw => hle (hmul i w hw)
    obtain ⟨J, hJ, hJW⟩ :=
      exists_ideal_of_mul_mem f N W.2.toSubmodule fun i w hw => hmul i w (hle hw)
    refine ⟨(I, J), ⟨(truncate_le_truncate_iff hI).1 (by rw [hIW, hJW]; exact hle),
      maximalIdeal_mul_le hJ (by rw [hIW, hJW]; exact hmul), ?_, ?_⟩, hIW, hJW⟩
    · rw [← rank_quotient_truncate hI, hIW]
      exact Grassmannian.rank_quotient W.1
    · rw [← rank_quotient_truncate hJ, hJW]
      exact Grassmannian.rank_quotient W.2

/-- The image is Zariski closed in the product of the two Grassmannians. -/
theorem isZariskiClosedPair_nestedHilbertImage (hN : l + m ≤ N) :
    Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m N) := by
  let V := Truncation f N
  let P₀ : (Fin (l + m) → V) → V → (Fin l → V) → Fin l →
      MvPolynomial ((Fin l → V) ⊕ (Fin (l + m) → V)) ℂ := fun v u w j =>
    MvPolynomial.X (Sum.inr v) * MvPolynomial.X (Sum.inl (Function.update w j u)) -
      ∑ i, MvPolynomial.X (Sum.inr (Function.update v i u)) *
        MvPolynomial.X (Sum.inl (Function.update w j (v i)))
  let P₁ : Fin 2 → (Fin l → V) → V → (Fin (l + m) → V) → Fin (l + m) →
      MvPolynomial ((Fin l → V) ⊕ (Fin (l + m) → V)) ℂ := fun k v u w j =>
    MvPolynomial.X (Sum.inl v) *
        MvPolynomial.X (Sum.inr (Function.update w j (truncationX f N k * u))) -
      ∑ i, MvPolynomial.X (Sum.inl (Function.update v i u)) *
        MvPolynomial.X (Sum.inr (Function.update w j (truncationX f N k * v i)))
  refine ⟨{p | (∃ v u w j, p = P₀ v u w j) ∨ ∃ k v u w j, p = P₁ k v u w j},
    fun W φ ψ hφ hψ => ?_⟩
  rw [mem_nestedHilbertImage_iff hN]
  constructor
  · rintro ⟨hle, hmul⟩ p (⟨v, u, w, j, rfl⟩ | ⟨k, v, u, w, j, rfl⟩)
    · simp only [P₀, map_sub, map_mul, map_sum, eval_X, Grassmannian.pairCoord, Sum.elim_inl,
        Sum.elim_inr, sub_eq_zero]
      exact (Grassmannian.forall_mem_imp_iff_pluckerCoord hψ hφ LinearMap.id).1
        (fun x hx => hle hx) v u w j
    · simp only [P₁, map_sub, map_mul, map_sum, eval_X, Grassmannian.pairCoord, Sum.elim_inl,
        Sum.elim_inr, sub_eq_zero]
      exact (Grassmannian.forall_mem_imp_iff_pluckerCoord hφ hψ
        (LinearMap.mulLeft ℂ (truncationX f N k))).1 (hmul k) v u w j
  · intro h
    refine ⟨fun x hx => ?_, fun k => ?_⟩
    · refine (Grassmannian.forall_mem_imp_iff_pluckerCoord hψ hφ LinearMap.id).2
        (fun v u w j => ?_) x hx
      have := h _ (Or.inl ⟨v, u, w, j, rfl⟩)
      simpa [P₀, Grassmannian.pairCoord, sub_eq_zero] using this
    · refine (Grassmannian.forall_mem_imp_iff_pluckerCoord hφ hψ
        (LinearMap.mulLeft ℂ (truncationX f N k))).2 fun v u w j => ?_
      have := h _ (Or.inr ⟨k, v, u, w, j, rfl⟩)
      simpa [P₁, Grassmannian.pairCoord, sub_eq_zero] using this

/-- Two exponents `N`, `N' ≥ l + m` give isomorphic varieties. -/
theorem exists_regular_nestedHilbertImage_equiv {N' : ℕ} (hN : l + m ≤ N) (hN' : l + m ≤ N') :
    ∃ e : nestedHilbertImage f l m N ≃ nestedHilbertImage f l m N',
      (∀ (W : nestedHilbertImage f l m N) (p : Ideal (LocalRing f) × Ideal (LocalRing f)),
        p ∈ nestedPairs f l m → truncate f N p.1 = W.1.1.toSubmodule →
        truncate f N p.2 = W.1.2.toSubmodule →
        truncate f N' p.1 = (e W).1.1.toSubmodule ∧ truncate f N' p.2 = (e W).1.2.toSubmodule) ∧
      Grassmannian.IsRegularPairMap _ _ e ∧ Grassmannian.IsRegularPairMap _ _ e.symm := by
  obtain ⟨e₁, he₁⟩ := exists_nestedPairsEquiv (f := f) hN
  obtain ⟨e₂, he₂⟩ := exists_nestedPairsEquiv (f := f) hN'
  have key : ∀ {N N' : ℕ}, l + m ≤ N → l + m ≤ N' →
      ∀ (g : nestedHilbertImage f l m N → nestedHilbertImage f l m N'),
      (∀ W, ∃ p ∈ nestedPairs f l m,
        (truncate f N p.1 = W.1.1.toSubmodule ∧ truncate f N p.2 = W.1.2.toSubmodule) ∧
        truncate f N' p.1 = (g W).1.1.toSubmodule ∧ truncate f N' p.2 = (g W).1.2.toSubmodule) →
      Grassmannian.IsRegularPairMap _ _ g := by
    intro N N' hN hN' g hg
    obtain ⟨L, hL⟩ := (toTruncation f N').toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (toTruncation_surjective f N'))
    have hcomap : ∀ {I : Ideal (LocalRing f)}, maximalIdeal f ^ N ≤ I →
        maximalIdeal f ^ N' ≤ I →
        truncate f N' I = (truncate f N I).comap ((toTruncation f N).toLinearMap.comp L) := by
      intro I hI hI'
      ext x
      have hx : toTruncation f N' (L x) = x := LinearMap.congr_fun hL x
      conv_lhs => rw [← hx]
      rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        toTruncation_mem_truncate_iff hI, toTruncation_mem_truncate_iff hI']
    refine Grassmannian.isRegularPairMap_of_comap g ((toTruncation f N).toLinearMap.comp L)
      (fun W => ?_) (fun W => ?_)
    · obtain ⟨p, hp, ⟨h₁, -⟩, h₁', -⟩ := hg W
      rw [← h₁, ← h₁']
      exact hcomap (pow_le_fst hp hN) (pow_le_fst hp hN')
    · obtain ⟨p, hp, ⟨-, h₂⟩, -, h₂'⟩ := hg W
      rw [← h₂, ← h₂']
      exact hcomap (pow_le_snd hp hN) (pow_le_snd hp hN')
  refine ⟨e₁.symm.trans e₂, fun W p hp h₁ h₂ => ?_, key hN hN' _ fun W => ?_,
    key hN' hN _ fun W => ?_⟩
  · have : e₁ ⟨p, hp⟩ = W := Subtype.ext (Prod.ext (Grassmannian.ext ((he₁ _).1.trans h₁))
      (Grassmannian.ext ((he₁ _).2.trans h₂)))
    rw [← this, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ⟨(he₂ ⟨p, hp⟩).1.symm, (he₂ ⟨p, hp⟩).2.symm⟩
  · obtain ⟨p, rfl⟩ := e₁.surjective W
    exact ⟨p.1, p.2, ⟨(he₁ p).1.symm, (he₁ p).2.symm⟩, by simp [(he₂ p).1], by simp [(he₂ p).2]⟩
  · obtain ⟨p, rfl⟩ := e₂.surjective W
    exact ⟨p.1, p.2, ⟨(he₂ p).1.symm, (he₂ p).2.symm⟩, by simp [(he₁ p).1], by simp [(he₁ p).2]⟩

/-- The pairs seen in `R/𝔪^N`, with the classical topology. -/
noncomputable def nestedHilbertImageSpace (f : convergentSeries) (l m N : ℕ) : TopCat :=
  letI := Module.Grassmannian.classicalTopology ℂ (Truncation f N) l
  letI := Module.Grassmannian.classicalTopology ℂ (Truncation f N) (l + m)
  TopCat.of (nestedHilbertImage f l m N)

/-- From the exponent `l + m` on, the space at an exponent is that of the pairs seen there. -/
theorem nestedHilbertSpaceAt_eq {f : convergentSeries} {l m N : ℕ} (hN : l + m ≤ N) :
    nestedHilbertSpaceAt f l m N = nestedHilbertImageSpace f l m N :=
  congrArg (nestedHilbertImageSpace f l m) (max_eq_left hN)

/-- For every exponent `N` the points of the space at `N` are the nested pairs of ideals, seen in
`R/𝔪^K` for `K = max N (l + m)`. -/
theorem exists_nestedPairsEquiv_nestedHilbertSpaceAt (f : convergentSeries) (l m N : ℕ) :
    ∃ e : nestedPairs f l m ≃ nestedHilbertSpaceAt f l m N, ∀ p : nestedPairs f l m,
      (e p).1.1.toSubmodule = truncate f (max N (l + m)) p.1.1 ∧
        (e p).1.2.toSubmodule = truncate f (max N (l + m)) p.1.2 :=
  exists_nestedPairsEquiv (le_max_right N (l + m))

end PlaneCurve
