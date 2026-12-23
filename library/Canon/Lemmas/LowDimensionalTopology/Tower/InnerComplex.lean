/-
Complexes inside a polyhedron around a given compact set.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# A complex inside a polyhedron

A polyhedron of space is a union of cells of the affine functions of its simplices, and so is its
frontier.  Relax each cell of the frontier by `δ`: a zero becomes `|ψ| < δ`, a sign `ψ > -δ` or
`ψ < δ`.  What remains of the polyhedron is a union of cells of the functions and their shifts by
`± δ`, so it is a complex of boundedly many simplices, whatever `δ` is.  It has no hole, as a
relaxed cell is convex and holds its cell, and every compact set in the interior lies inside it
for small `δ`.

## Main results

* `LowDimensionalTopology.Tower.exists_weight`: the affine weight at a face of a simplex.
* `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_complex_inside`: **the complex**.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An affine function with the value one at the vertices of a simplex in `u` and zero at the
others. -/
theorem exists_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (u : Finset E) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ v ∈ s, ℓ v = if v ∈ u then 1 else 0 := by
  obtain ⟨S, hsS, hind, hspan⟩ : ∃ S, (s : Set E) ⊆ S ∧
      AffineIndependent ℝ (Subtype.val : S → E) ∧ affineSpan ℝ S = ⊤ :=
    exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis S ℝ E := ⟨Subtype.val, hind, by rw [Subtype.range_coe]; exact hspan⟩
  have := b.finite
  have := Fintype.ofFinite S
  refine ⟨∑ i ∈ Finset.univ.filter (fun i : S => (i : E) ∈ u), b.coord i, fun v hv => ?_⟩
  have hsum : ∀ (A : Finset S) (x : E),
      (∑ i ∈ A, b.coord i : E →ᵃ[ℝ] ℝ) x = ∑ i ∈ A, b.coord i x := fun A x => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih => simp [Finset.sum_insert hi, ih]
  rw [hsum, show v = b ⟨v, hsS hv⟩ from rfl]
  simp only [b.coord_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The real numbers within `δ` of those of a sign. -/
def signMargin (δ : ℝ) : SignType → Set ℝ
  | .zero => Ioo (-δ) δ
  | .pos => Ioi (-δ)
  | .neg => Iio δ

theorem convex_signMargin (δ : ℝ) (σ : SignType) : Convex ℝ (signMargin δ σ) := by
  cases σ
  exacts [convex_Ioo _ _, convex_Iio _, convex_Ioi _]

theorem isOpen_signMargin (δ : ℝ) (σ : SignType) : IsOpen (signMargin δ σ) := by
  cases σ
  exacts [isOpen_Ioo, isOpen_Iio, isOpen_Ioi]

theorem mem_signMargin_self {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x ∈ signMargin δ (SignType.sign x) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg h]
    exact h.trans hδ
  · rw [sign_zero]
    exact ⟨neg_lt_zero.2 hδ, hδ⟩
  · rw [sign_pos h]
    exact (neg_lt_zero.2 hδ).trans h

/-- Within every margin of a sign is only that sign or zero. -/
theorem sign_eq_or_eq_zero {σ : SignType} {x : ℝ} (h : ∀ k : ℕ, x ∈ signMargin (1 / (k + 1)) σ) :
    SignType.sign x = σ ∨ SignType.sign x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · cases σ
    case neg => exact .inl (sign_neg hx)
    all_goals
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
      exfalso
      have := h k
      simp only [signMargin, mem_Ioo, mem_Ioi] at this
      linarith
  · exact .inr sign_zero
  · cases σ
    case pos => exact .inl (sign_pos hx)
    all_goals
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
      exfalso
      have := h k
      simp only [signMargin, mem_Ioo, mem_Iio] at this
      linarith

/-- A point in a margin keeps in it all cells that have its cell as a face. -/
theorem mem_signMargin_of_face {δ a b : ℝ} {σ : SignType}
    (h₁ : SignType.sign (b + δ) = SignType.sign (a + δ) ∨ SignType.sign (b + δ) = 0)
    (h₂ : SignType.sign (b - δ) = SignType.sign (a - δ) ∨ SignType.sign (b - δ) = 0)
    (hb : b ∈ signMargin δ σ) : a ∈ signMargin δ σ := by
  have hpos : -δ < b → -δ < a := fun h => by
    have h' : (0 : ℝ) < b + δ := by linarith
    rcases h₁ with e | e
    · rw [sign_pos h'] at e
      linarith [sign_eq_one_iff.1 e.symm]
    · exact absurd (sign_eq_zero_iff.1 e) h'.ne'
  have hneg : b < δ → a < δ := fun h => by
    have h' : b - δ < 0 := by linarith
    rcases h₂ with e | e
    · rw [sign_neg h'] at e
      linarith [sign_eq_neg_one_iff.1 e.symm]
    · exact absurd (sign_eq_zero_iff.1 e) h'.ne
  cases σ
  exacts [⟨hpos hb.1, hneg hb.2⟩, hneg hb, hpos hb]

/-- **The complex inside.**  A compact set in the interior of a polyhedron of size `t` lies in the
interior of a complex in that interior with at most `(384 t + 2) ^ 12` simplices, which holds each
compact set of the interior whose frontier it holds. -/
theorem IsPolyhedronWith.exists_complex_inside {t : ℕ}
    {M C : Set (EuclideanSpace ℝ (Fin 3))} (hM : IsPolyhedronWith t M) (hC : IsCompact C)
    (hCM : C ⊆ interior M) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), K.faces.Finite ∧
      K.faces.ncard ≤ (384 * t + 2) ^ 12 ∧ C ⊆ interior K.space ∧ K.space ⊆ interior M ∧
      ∀ A, IsCompact A → A ⊆ interior M → frontier A ⊆ K.space → A ⊆ K.space := by
  classical
  obtain ⟨r, hr, P, rfl⟩ := hM
  set M := ⋃ i, convexHull ℝ (range (P i))
  have hMc : IsCompact M := isCompact_iUnion fun i => (finite_range (P i)).isCompact_convexHull ℝ
  choose ψ hψ using fun i => exists_hull_coords (d := 4) (S := Finset.univ.image (P i))
    (Finset.card_image_le.trans (Finset.card_fin 4).le)
  let Ψ := fun q : Fin r × _ => ψ q.1 q.2
  have hΨM : IsSignClosed Ψ M := isSignClosed_iUnion fun i => by
    refine IsSignClosed.of_comp (e := fun q => (i, q)) ?_
    have h := hψ i
    simp only [Finset.coe_image, Finset.coe_univ, image_univ] at h
    exact h
  have hΨf : IsSignClosed Ψ (frontier M) := hΨM.frontier hMc.isClosed
  have hΨc : ∀ q, Continuous (Ψ q) := fun q => (Ψ q).continuous_of_finiteDimensional
  -- the relaxed cells of the frontier
  let J : Set _ := signsAt Ψ '' frontier M
  let U : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun δ =>
    ⋃ σ ∈ J, ⋂ q, Ψ q ⁻¹' signMargin δ (σ q)
  have hUo : ∀ δ, IsOpen (U δ) := fun δ => isOpen_biUnion fun σ _ =>
    isOpen_iInter_of_finite fun q => (isOpen_signMargin δ _).preimage (hΨc q)
  -- for small `δ` their closures miss the compact set
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧
      Disjoint C (⋃ σ ∈ J, closure (⋂ q, Ψ q ⁻¹' signMargin δ (σ q))) := by
    have hanti : ∀ σ : Fin r × _ → SignType, Antitone fun k : ℕ =>
        closure (⋂ q, Ψ q ⁻¹' signMargin (1 / (k + 1)) (σ q)) := fun σ i j hij => by
      refine closure_mono (iInter_mono fun q => preimage_mono ?_)
      have h : (1 : ℝ) / (j + 1) ≤ 1 / (i + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      cases σ q
      exacts [Ioo_subset_Ioo (neg_le_neg h) h, Iio_subset_Iio h, Ioi_subset_Ioi (neg_le_neg h)]
    have hcl : ∀ (σ : Fin r × _ → SignType) (x : EuclideanSpace ℝ (Fin 3)) (k : ℕ),
        x ∈ closure (⋂ q, Ψ q ⁻¹' signMargin (1 / (k + 2)) (σ q)) →
        ∀ q, Ψ q x ∈ signMargin (1 / (k + 1)) (σ q) := fun σ x k hx q => by
      have h : (1 : ℝ) / (k + 2) < 1 / (k + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hx' : Ψ q x ∈ closure (signMargin (1 / (k + 2)) (σ q)) :=
        (hΨc q).closure_preimage_subset _ (closure_mono (iInter_subset _ q) hx)
      cases hσ : σ q <;> rw [hσ] at hx'
      · obtain ⟨h₁, h₂⟩ := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx'
        exact ⟨by linarith, by linarith⟩
      · have h₁ := closure_minimal Iio_subset_Iic_self isClosed_Iic hx'
        exact lt_of_le_of_lt h₁ h
      · have h₁ := closure_minimal Ioi_subset_Ici_self isClosed_Ici hx'
        exact lt_of_lt_of_le (neg_lt_neg h) h₁
    have hk : ∀ σ ∈ J, ∃ k : ℕ,
        Disjoint C (closure (⋂ q, Ψ q ⁻¹' signMargin (1 / (k + 1)) (σ q))) := fun σ hσ => by
      obtain ⟨p, hp, rfl⟩ := hσ
      obtain ⟨k, hk⟩ := hC.elim_directed_family_closed _ (fun _ => isClosed_closure)
        (eq_empty_of_forall_notMem fun x hx => by
          refine ((hΨf p hp x fun q => sign_eq_or_eq_zero fun k => ?_).2 (hCM hx.1))
          refine hcl _ x k ?_ q
          have := mem_iInter.1 hx.2 (k + 1)
          rwa [Nat.cast_succ, add_assoc, one_add_one_eq_two] at this)
        ((hanti (signsAt Ψ p)).directed_ge)
      exact ⟨k, disjoint_iff_inter_eq_empty.2 hk⟩
    choose! k hk using hk
    refine ⟨1 / ((((toFinite J).toFinset.sup k : ℕ) : ℝ) + 1), by positivity, ?_⟩
    simp only [disjoint_iUnion_right]
    exact fun σ hσ => (hk σ hσ).mono_right
      (hanti σ (Finset.le_sup ((toFinite J).mem_toFinset.2 hσ)))
  set X := M \ U δ
  have hself : ∀ p ∈ frontier M, p ∈ ⋂ q, Ψ q ⁻¹' signMargin δ (signsAt Ψ p q) := fun p _ =>
    mem_iInter.2 fun q => mem_signMargin_self hδ _
  have hXint : X ⊆ interior M := fun x hx => by
    refine self_sdiff_frontier M ▸ ⟨hx.1, fun h => hx.2 ?_⟩
    exact mem_biUnion (mem_image_of_mem _ h) (hself x h)
  have hCX : C ⊆ interior X := by
    refine fun x hx => interior_maximal (s := X) ?_ (isOpen_interior.sdiff
      ((toFinite J).isClosed_biUnion fun σ _ => isClosed_closure))
      ⟨hCM hx, disjoint_left.1 hδC hx⟩
    rintro y ⟨hy, hyU⟩
    exact ⟨interior_subset hy, fun h => hyU (biUnion_mono subset_rfl
      (fun σ _ => subset_closure) h)⟩
  -- the functions and their shifts decide it
  let Φ := Sum.elim Ψ (Sum.elim (fun q => Ψ q + AffineMap.const ℝ _ δ)
    fun q => Ψ q - AffineMap.const ℝ _ δ)
  have hXs : IsSignClosed Φ X := fun x hx y hy => by
    refine ⟨hΨM x hx.1 y fun q => hy (.inl q), fun hyU => hx.2 ?_⟩
    obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 hyU
    refine mem_biUnion hσ (mem_iInter.2 fun q => ?_)
    have h₁ := hy (.inr (.inl q))
    have h₂ := hy (.inr (.inr q))
    simp only [signsAt, Φ, Sum.elim_inr, Sum.elim_inl, AffineMap.coe_add, AffineMap.coe_sub,
      Pi.add_apply, Pi.sub_apply, AffineMap.const_apply] at h₁ h₂
    exact mem_signMargin_of_face h₁ h₂ (mem_iInter.1 hyσ q)
  obtain ⟨T, hcard, hT, hglue, hY⟩ :=
    exists_sign_triangulation hXs (hMc.isBounded.subset sdiff_subset)
  let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { faces := T
      isRelLowerSet_faces := fun {s} hs =>
        ⟨(hT s hs).1, fun u hu hne => (hT s hs).2.2.1 u hu hne⟩
      indep := fun hs => (hT _ hs).2.1
      inter_subset_convexHull := fun hs hu => hglue _ hs _ hu }
  have hspace : K.space = X := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.1 hx
      exact (hY X subset_rfl hXs).1 s hs (hT s hs).2.2.2.1 hxs
    · obtain ⟨s, hs, -, hxs⟩ := (hY X subset_rfl hXs).2 x hx
      exact K.mem_space_iff.2 ⟨s, hs, hxs⟩
  refine ⟨K, T.finite_toSet, ?_, hspace ▸ hCX, hspace ▸ hXint, fun A hA hAM hAX x hxA => ?_⟩
  · refine (ncard_coe_finset T).trans_le (hcard.trans ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace]
    rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    refine Nat.pow_le_pow_left (Nat.pow_lt_pow_left ?_ three_ne_zero) 4
    omega
  · rw [hspace] at hAX ⊢
    refine by_contra fun hxX => ?_
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 (by_contra fun h => hxX ⟨interior_subset (hAM hxA), h⟩)
    obtain ⟨p, hp, rfl⟩ := hσ
    have hconv : Convex ℝ (⋂ q, Ψ q ⁻¹' signMargin δ (signsAt Ψ p q)) :=
      convex_iInter fun q => (convex_signMargin δ _).affine_preimage _
    have hseg : segment ℝ x p ⊆ interior A ∪ Aᶜ := fun z hz => by
      by_cases h : z ∈ A
      · refine .inl (self_sdiff_frontier A ▸ ⟨h, fun hf => (hAX hf).2 ?_⟩)
        exact mem_biUnion (mem_image_of_mem _ hp) (hconv.segment_subset hxσ (hself p hp) hz)
      · exact .inr h
    refine hp.2 (hAM (interior_subset
      ((convex_segment x p).isPreconnected.subset_left_of_subset_union
      isOpen_interior hA.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      hseg ⟨x, left_mem_segment ℝ x p, ?_⟩ (right_mem_segment ℝ x p))))
    exact self_sdiff_frontier A ▸ ⟨hxA, fun hf => hxX (hAX hf)⟩

end LowDimensionalTopology.Tower
