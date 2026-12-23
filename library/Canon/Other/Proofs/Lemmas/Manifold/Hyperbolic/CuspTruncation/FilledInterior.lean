import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledCover
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The interior of a filling of a truncation

The interior of a filling of some cusps of a truncated hyperbolic manifold is what the quotient
without the filled horoballs and the solid tori cover: everything off the unfilled boundary tori.
It is σ-compact.

## Main results

* `Canon.IsFilledModel.manifoldInterior_eq`
* `Canon.IsFilledModel.sigmaCompactSpace_manifoldInterior`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open SolidTorus UpperHalfSpace3

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

omit [Finite ι] [TopologicalSpace M] in
/-- The quotient without the open filled horoballs is closed. -/
theorem IsCuspEnds.isClosed_filledDomain (hE : IsCuspEnds g h a b j e η E) (F : Set ι) :
    IsClosed (filledDomain F h E) := by
  refine (isOpen_biUnion fun i _ => ?_).isClosed_compl
  have ho : IsOpen {p : Torus × ℝ | h i < p.2} := isOpen_lt continuous_const continuous_snd
  have := hE.isOpenEmbedding.isOpenMap _
    (IsOpenEmbedding.sigmaMk (σ := fun i => {p : Torus × ℝ // η i < p.2}) (i := i)
      |>.isOpenMap _ (ho.preimage continuous_subtype_val))
  rw [image_image] at this
  convert this using 1
  ext q
  exact ⟨fun ⟨p, hp, hpq⟩ => ⟨⟨p, (hE.eta_lt i).trans hp⟩, hp, hpq⟩,
    fun ⟨p, hp, hpq⟩ => ⟨p.1, hp, hpq⟩⟩

namespace IsFilledModel

variable {F : Set ι} {s : F → Slope} {jN : M → N} {tori : F → SolidTorus → N}
  {A : F → Torus ≃ₜ Torus} {k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N}

/-- Off the unfilled boundary tori a filling is locally Euclidean. -/
theorem mem_manifoldInterior (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)) {n : N}
    (hn : n ∉ jN '' ⋃ l ∈ Fᶜ, range (e l)) : n ∈ manifoldInterior 3 N := by
  -- any radius and rate that keep the continued tubes in their cusps
  set R : F → ℝ := fun i => Real.log (h i / η i) / 2
  have hq : ∀ i : F, 1 < h i / η i := fun i =>
    (one_lt_div (hm.ends.eta_pos i)).2 (hm.ends.eta_lt i)
  have hR : ∀ i, 0 < R i := fun i => half_pos (Real.log_pos (hq i))
  have hr : ∀ i : F, η i < h i * Real.exp (R i * (1 - 2)) := fun i => by
    have hh : 0 < h (i : ι) := (hm.ends.eta_pos i).trans (hm.ends.eta_lt i)
    calc η i = h i * Real.exp (-Real.log (h i / η i)) := by
          rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans (hq i))]
          field_simp [hh.ne', (hm.ends.eta_pos i).ne']
      _ < _ := by
          refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hh
          have := Real.log_pos (hq i)
          simp only [R]
          linarith
  rcases hm.exists_parameter (R := R) hn with ⟨p, hp, rfl⟩ | ⟨i, x, hx, rfl⟩
  · obtain ⟨c, hc, hce⟩ := hm.isLocalHomeomorphOn_quotient hΓ p hp
    show (k ∘ Quotient.mk _) p ∈ _
    rw [hce]
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff c hc).1
      ⟨isOpenEmbedding_toEuclidean.toOpenPartialHomeomorph _, trivial⟩
  · obtain ⟨c, hc, hce⟩ :=
      hm.isLocalHomeomorphOn_liftedTube i (hR i) one_lt_two (hr i) x (hx.trans_lt one_lt_two)
    let φ : ℝ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun v => !₂[v.2.re, v.2.im, v.1]
        invFun := fun w => (w 2, (w 0 : ℂ) + (w 1 : ℂ) * Complex.I)
        left_inv := fun v => by simp
        right_inv := fun w => by ext i; fin_cases i <;> simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    rw [hce]
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff c hc).1
      ⟨φ.toOpenPartialHomeomorph, trivial⟩

/-- The unfilled boundary tori do not meet the solid tori. -/
theorem tori_notMem (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (H : IsHoroballTruncationBy Γ g h a b j e) (i : F) (p : SolidTorus) :
    tori i p ∉ jN '' ⋃ l ∈ Fᶜ, range (e l) := by
  rintro ⟨m, hm', he⟩
  simp only [mem_iUnion, mem_range] at hm'
  obtain ⟨l, hl, z, rfl⟩ := hm'
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (hm.filling.inter_eq i).subset ⟨⟨_, he⟩, mem_range_self p⟩
  have := hm.filling.isClosedEmbedding.injective
    (he.trans (ht.symm.trans (hm.gluing i t).symm))
  obtain rfl : l = i := congrArg Sigma.fst (H.isEmbedding_torus.injective
    (a₁ := ⟨l, z⟩) (a₂ := ⟨i, A i t⟩) this)
  exact hl i.2

/-- The interior of the filling is everything off the unfilled boundary tori. -/
theorem manifoldInterior_eq (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (H : IsHoroballTruncationBy Γ g h a b j e) :
    manifoldInterior 3 N = (jN '' ⋃ l ∈ Fᶜ, range (e l))ᶜ := by
  refine Subset.antisymm ?_ fun n hn => hm.mem_manifoldInterior H.isUniformizingGroup hn
  rintro n hn ⟨m, hm', rfl⟩
  -- near an unfilled torus the filling is the truncation
  have hbd : m ∈ manifoldBoundary 3 M := by
    rw [← H.hasTorusCusps.iUnion_range]
    exact iUnion₂_subset_iUnion _ _ hm'
  set U : Set N := (⋃ i, range (tori i))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    (hm.filling.isClosedEmbedding_solidTorus i).isClosed_range).isOpen_compl
  have hmU : jN m ∈ U := by
    simp only [U, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact fun i p hp => hm.tori_notMem H i p (hp ▸ mem_image_of_mem jN hm')
  have hUr : U ⊆ range jN := fun y hy =>
    (hm.filling.union_eq_univ ▸ mem_univ y : y ∈ range jN ∪ ⋃ i, range (tori i)).resolve_right hy
  have ho : IsOpen (jN ⁻¹' U) := hU.preimage hm.filling.isClosedEmbedding.continuous
  have hemb : IsOpenEmbedding fun x : jN ⁻¹' U => jN x := by
    refine ⟨hm.filling.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have : range (fun x : jN ⁻¹' U => jN x) = U := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hy => by
        obtain ⟨x, rfl⟩ := hUr hy
        exact ⟨⟨x, hy⟩, rfl⟩⟩
    rw [this]
    exact hU
  have : Nonempty (jN ⁻¹' U) := ⟨⟨m, hmU⟩⟩
  have h1 := (OpenPartialHomeomorph.mem_manifoldInterior_iff (hemb.toOpenPartialHomeomorph _)
    (x := ⟨m, hmU⟩) (n := 3) trivial).2 hn
  exact hbd ((OpenPartialHomeomorph.mem_manifoldInterior_iff
    (ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) trivial).1 h1)

/-- The interior is covered by the quotient without the filled horoballs and the solid tori. -/
theorem manifoldInterior_eq_union (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (H : IsHoroballTruncationBy Γ g h a b j e) :
    manifoldInterior 3 N = k '' filledDomain F h E ∪ ⋃ i, range (tori i) := by
  rw [hm.manifoldInterior_eq H, hm.image_eq]
  ext n
  constructor
  · intro hn
    rcases (hm.filling.union_eq_univ ▸ mem_univ n : n ∈ range jN ∪ ⋃ i, range (tori i)) with h' | h'
    exacts [.inl ⟨h', hn⟩, .inr h']
  · rintro (hn | hn)
    · exact hn.2
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hn
      exact hm.tori_notMem H i p

/-- The interior of the filling is σ-compact. -/
theorem sigmaCompactSpace_manifoldInterior
    (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (H : IsHoroballTruncationBy Γ g h a b j e) :
    SigmaCompactSpace (manifoldInterior 3 N) := by
  have : SigmaCompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    isSigmaCompact_univ_iff.1 (by
      rw [← Quotient.mk_surjective.range_eq]
      exact isSigmaCompact_range continuous_quotient_mk')
  have := hm.ends.isClosed_filledDomain F |>.sigmaCompactSpace
  have hD : IsSigmaCompact (k '' filledDomain F h E) :=
    (isSigmaCompact_iff_sigmaCompactSpace.2 this).image_of_continuousOn hm.continuousOn
  rw [← isSigmaCompact_iff_sigmaCompactSpace, hm.manifoldInterior_eq_union H]
  have ht : IsSigmaCompact (⋃ i, range (tori i)) := isSigmaCompact_iUnion_of_isCompact _ fun i =>
    isCompact_range (hm.filling.isClosedEmbedding_solidTorus i).continuous
  rw [union_eq_iUnion]
  exact isSigmaCompact_iUnion _ (Bool.rec ht hD)

end IsFilledModel

end Canon

end
