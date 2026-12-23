/-
Compactly supported isotopies of `ℝ³`.
-/
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.PlaneIsotopy.Bijective

/-!
# Compactly supported isotopies of `ℝ³`

* `Skein.Fibred.IsCompactIsotopy D K`: the maps `D s` form a smooth family of diffeomorphisms of
  `ℝ³` that starts at the identity and is the identity outside the compact set `K`.
* `Skein.Fibred.isCompactIsotopy_of_injective`: injectivity of the maps and of their
  differentials is enough.
* `Skein.Fibred.IsCompactIsotopy.symm`: the inverses form a compactly supported isotopy.
* `Skein.Fibred.isCompactIsotopy_shrink`: the radial shrinking family of `Skein.BallStandard`.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- The maps `D s` form a **compactly supported isotopy** of `ℝ³`: they depend smoothly on
`(s, x)`, start at the identity, each is a bijection with invertible differentials, and all are
the identity outside the compact set `K`. -/
def IsCompactIsotopy (D : ℝ → E3 → E3) (K : Set E3) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × E3 => D z.1 z.2) ∧ (∀ x, D 0 x = x) ∧
    (∀ s, Function.Bijective (D s)) ∧
    (∀ s x, ∃ f' : E3 ≃L[ℝ] E3, HasFDerivAt (D s) (f' : E3 →L[ℝ] E3) x) ∧
    IsCompact K ∧ ∀ s x, x ∉ K → D s x = x

/-- Each map of a jointly smooth family is smooth. -/
theorem contDiff_of_contDiff_uncurry {D : ℝ → E3 → E3}
    (hD : ContDiff ℝ ∞ fun z : ℝ × E3 => D z.1 z.2) (s : ℝ) : ContDiff ℝ ∞ (D s) :=
  hD.comp (contDiff_prodMk_right s)

/-- An injective differential of a map of `ℝ³` into itself is invertible. -/
theorem exists_equiv_hasFDerivAt_of_injective {f : E3 → E3} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ f' : E3 ≃L[ℝ] E3, HasFDerivAt f (f' : E3 →L[ℝ] E3) x := by
  refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : E3 →ₗ[ℝ] E3)
    hinj).toContinuousLinearEquiv, ?_⟩
  have heq : (((LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : E3 →ₗ[ℝ] E3)
      hinj).toContinuousLinearEquiv : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) = fderiv ℝ f x := by
    ext v
    simp
  rw [heq]
  exact hf.hasFDerivAt

/-- (E-L0) A smooth family of injective maps with injective differentials which start at the
identity and are the identity outside a compact set is a compactly supported isotopy. -/
theorem isCompactIsotopy_of_injective {D : ℝ → E3 → E3} {K : Set E3}
    (hD : ContDiff ℝ ∞ fun z : ℝ × E3 => D z.1 z.2) (h0 : ∀ x, D 0 x = x)
    (hinj : ∀ s, Function.Injective (D s))
    (hder : ∀ s x, Function.Injective (fderiv ℝ (D s) x)) (hK : IsCompact K)
    (hsupp : ∀ s x, x ∉ K → D s x = x) : IsCompactIsotopy D K := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs : ∀ s, ContDiff ℝ ∞ (D s) := contDiff_of_contDiff_uncurry hD
  have hequiv : ∀ s x, ∃ f' : E3 ≃L[ℝ] E3, HasFDerivAt (D s) (f' : E3 →L[ℝ] E3) x :=
    fun s x => exists_equiv_hasFDerivAt_of_injective ((hs s).differentiable hn x) (hder s x)
  refine ⟨hD, h0, fun s => ⟨hinj s, ?_⟩, hequiv, hK, hsupp⟩
  -- the range is open and closed
  have hopen : IsOpen (range (D s)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨f', hf'⟩ := hequiv s x
    rw [← ((hs s).contDiffAt.hasStrictFDerivAt' hf' hn).map_nhds_eq_of_equiv, ← image_univ]
    exact Filter.image_mem_map Filter.univ_mem
  have hrange : range (D s) = D s '' K ∪ Kᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ K
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (by rwa [hsupp s x hx])
    · rintro (⟨x, -, rfl⟩ | hy)
      · exact ⟨x, rfl⟩
      · exact ⟨y, hsupp s y hy⟩
  have hfix : IsClosed {z : E3 | D s z = z} := isClosed_eq (hs s).continuous continuous_id
  have hclosed : IsClosed (range (D s)) := by
    rw [← closure_subset_iff_isClosed, hrange, closure_union,
      (hK.image (hs s).continuous).isClosed.closure_eq]
    refine union_subset subset_union_left fun y hy => ?_
    have hy' : D s y = y := closure_minimal (fun z hz => hsupp s z hz) hfix hy
    rw [← hrange]
    exact ⟨y, hy'⟩
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty _))

/-- (E-SYM) The inverses of a compactly supported isotopy form a compactly supported isotopy. -/
theorem IsCompactIsotopy.symm {D : ℝ → E3 → E3} {K : Set E3} (h : IsCompactIsotopy D K) :
    IsCompactIsotopy (fun s => Function.invFun (D s)) K := by
  obtain ⟨hD, h0, hbij, hder, hK, hsupp⟩ := h
  have hl : ∀ s x, Function.invFun (D s) (D s x) = x := fun s =>
    Function.leftInverse_invFun (hbij s).1
  have hr : ∀ s y, D s (Function.invFun (D s) y) = y := fun s =>
    Function.rightInverse_invFun (hbij s).2
  -- the inverses depend smoothly on the time and the point
  have hF : ContDiff ℝ ∞ (fun q : ℝ × E3 => (q.1, D q.1 q.2)) := contDiff_fst.prodMk hD
  have hFbij : Function.Bijective (fun q : ℝ × E3 => (q.1, D q.1 q.2)) := by
    constructor
    · rintro ⟨t, x⟩ ⟨s, y⟩ hq
      have h1 : t = s := congrArg Prod.fst hq
      subst h1
      have h2 : D t x = D t y := congrArg Prod.snd hq
      rw [(hbij t).1 h2]
    · rintro ⟨t, y⟩
      exact ⟨(t, Function.invFun (D t) y), by simp [hr t y]⟩
  have hinv := PlaneIsotopy.contDiff_symm_of_bijective hF hFbij
    (PlaneIsotopy.exists_equiv_hasFDerivAt_prodMk_fst hD hder)
  have hsymm : ∀ z : ℝ × E3, (Equiv.ofBijective _ hFbij).symm z =
      (z.1, Function.invFun (D z.1) z.2) := by
    rintro ⟨t, y⟩
    rw [Equiv.symm_apply_eq]
    simp [hr t y]
  have hsmooth : ContDiff ℝ ∞ (fun z : ℝ × E3 => Function.invFun (D z.1) z.2) := by
    have h1 : (fun z : ℝ × E3 => Function.invFun (D z.1) z.2) =
        fun z => ((Equiv.ofBijective _ hFbij).symm z).2 := by
      funext z
      rw [hsymm z]
    rw [h1]
    exact contDiff_snd.comp hinv
  refine ⟨hsmooth, fun x => ?_, fun s => ⟨?_, ?_⟩, fun s y => ?_, hK, fun s x hx => ?_⟩
  · have h1 := hl 0 x
    rwa [h0 x] at h1
  · exact Function.LeftInverse.injective (hr s)
  · exact Function.LeftInverse.surjective (hl s)
  · obtain ⟨f', hf'⟩ := hder s (Function.invFun (D s) y)
    refine ⟨f'.symm, HasFDerivAt.of_local_left_inverse ?_ hf' (Filter.Eventually.of_forall (hr s))⟩
    exact (contDiff_of_contDiff_uncurry (D := fun s => Function.invFun (D s)) hsmooth
      s).continuous.continuousAt
  · have h1 := hl s x
    rwa [hsupp s x hx] at h1

/-- (E-P4) The radial shrinking family of `BallStandard`, with the time clamped to `[0, 1]`, is a
compactly supported isotopy. -/
theorem isCompactIsotopy_shrink {m : ℕ} {a b r : ℝ} (hab : a < b) (hr0 : 0 < r) (hr : r ≤ 1)
    (hK : IsCompact {x : E3 | gauge m x ≤ b}) :
    IsCompactIsotopy (fun s x => shrink m a b r (Real.smoothTransition s, x))
      {x : E3 | gauge m x ≤ b} := by
  have hmem : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine isCompactIsotopy_of_injective ?_ (fun x => ?_) (fun s => injective_shrink hab hr0 hr
    (hmem s)) (fun s x => injective_fderiv_shrink hab hr0 hr (hmem s) x) hK fun s x hx => ?_
  · exact (contDiff_shrink m a b r).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · rw [Real.smoothTransition.zero, shrink_zero]
  · exact shrink_of_le_gauge hab _ (not_le.1 hx).le

end Skein.Fibred
