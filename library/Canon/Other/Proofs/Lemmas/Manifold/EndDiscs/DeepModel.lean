import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Skein.OpenSurfaceCurve
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush

/-!
# Deep models of a surface of finite type

For every compact set of a surface of finite type there is a closed oriented surface less finitely
many points that sits in the surface as an open piece containing the set, and in which the cores
of given bands round the ends are peripheral loops at the points.

## Main results

* `Canon.EndSystem.exists_deepModel`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.EndSystem

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι : Type} [Fintype ι] (D : EndSystem F ι)

/-- The surface outside the open discs at the ends lies in the outer part with the bands. -/
lemma mem_inner_of_notMem {x : F} (hx : x ∉ ⋃ i, endSet (D.coord i) (D.param i) (ball 0 1)) :
    x ∈ D.inner := by
  by_cases h : ∃ i, x ∈ endSet (D.coord i) (D.param i) (closedBall 0 1)
  · obtain ⟨i, hi⟩ := h
    rw [IsEndBand.endSet_closedBall] at hi
    exact D.range_band_subset_inner i (image_subset_range _ _
      ((D.isEndBand i).image_core.ge (hi.resolve_left fun hb => hx (mem_iUnion_of_mem i hb))))
  · exact Or.inl (by simpa using h)

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S]
  [CompactSpace S] {V : Finset S} [Nonempty ↥V] {h : F ≃ₜ ((V : Set S)ᶜ : Set S)}
  {c : ↥V → ℂ → S}

/-- **A deep model** of a surface of finite type around a compact set. -/
theorem exists_deepModel {g : ℕ} (o : ManifoldOrientation (𝓡 2) F) (hS : IsSurfaceOfType g 0 S)
    (D : EndSystem F ↥V) (hD : D.IsExtendedBy h c) {K : Set F} (hK : IsCompact K) :
    ∃ (T : ClosedOrientedManifold 2) (P : ↥V → T.carrier) (U : Opens T.carrier) (f : U → F),
      IsSurfaceOfType g 0 T.carrier ∧ Injective P ∧ (U : Set T.carrier) = (range P)ᶜ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f ∧ K ⊆ range f ∧
      ∀ v, ∃ γ : SimpleClosedCurve (𝓡 2) U, f '' γ.range = (D.isEndBand v).loop.range ∧
        γ.IsPeripheralAt (P v) := by
  classical
  -- a system of bands beyond the compact set and the cores
  set L : Set F := K ∪ ⋃ v, (D.isEndBand v).loop.range with hL
  have hLc : IsCompact L := hK.union (isCompact_iUnion fun v =>
    (D.isEndBand v).loop.periodic.compact_of_continuous one_ne_zero
      (D.isEndBand v).loop.contMDiff_toFun.continuous)
  set O : Set S := ((fun x => (h x : S)) '' L)ᶜ
  have hO : IsOpen O :=
    (hLc.image (continuous_subtype_val.comp h.continuous)).isClosed.isOpen_compl
  have hVO : (V : Set S) ⊆ O := fun s hs ⟨x, _, hx⟩ => (h x).2 (show (h x : S) ∈ (V : Set S) from
    (show (h x : S) = s from hx) ▸ hs)
  obtain ⟨D', c', hD', hc'⟩ := exists_endSystem o h hO hVO
  have := D'.t2Space_capped
  have := D'.compactSpace_capped
  obtain ⟨Θ, hΘ, hΘc⟩ := D'.exists_capped_homeomorph hD'
  obtain ⟨e, hed, heb, -⟩ := exists_bijective_standardSurface (D'.orientation o) hS Θ
  have hout : ∀ x ∈ L, x ∉ ⋃ v, endSet (D'.coord v) (D'.param v) (ball 0 1) := fun x hx hx' => by
    obtain ⟨v, hv⟩ := mem_iUnion.1 hx'
    obtain ⟨_, ⟨z, -, rfl⟩, hz⟩ :=
      (mem_endSet_iff (hD'.apply_zero v) (hD'.apply_coord v)).1 hv
    exact hc' v (mem_range_self _) ⟨x, hx, hz.symm⟩
  have hin : ∀ x ∈ L, x ∈ D'.inner := fun x hx => D'.mem_inner_of_notMem (hout x hx)
  -- the piece
  let U : Opens (StandardCollar.surface g).carrier :=
    ⟨(range (e ∘ D'.centre))ᶜ, (finite_range _).isClosed.isOpen_compl⟩
  have hUeq : (U : Set (StandardCollar.surface g).carrier) = range (e ∘ D'.outer) := by
    show (range (e ∘ D'.centre))ᶜ = range (e ∘ D'.outer)
    rw [range_comp, range_comp, D'.range_outer, image_compl_eq heb]
  have hJ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e ∘ D'.outer) := fun a =>
    (OpenGluing.isLocalDiffeomorph_left a).comp (g := e) (hg := hed _)
  let J : D'.inner → U := fun a => ⟨e (D'.outer a), hUeq.ge (mem_range_self a)⟩
  have hJd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ J := fun a =>
    (U.isLocalDiffeomorph_val (J a)).of_comp
      (IsInducing.subtypeVal.continuousAt_iff.2 (hJ a).contMDiffAt.continuousAt) (hJ a)
  have hJb : Bijective J := ⟨fun a b hab => OpenGluing.left_injective
      (heb.1 (congrArg Subtype.val hab)), fun y => by
    obtain ⟨a, ha⟩ := hUeq.le y.2
    exact ⟨a, Subtype.ext ha⟩⟩
  let Ψ := hJd.diffeomorphOfBijective hJb
  have hΨ : ∀ a, Ψ a = J a := fun a => rfl
  let f : U → F := fun y => (Ψ.symm y : F)
  refine ⟨StandardCollar.surface g, e ∘ D'.centre, U, f, StandardSurface.isSurfaceOfType g,
    heb.1.comp D'.centre_injective, rfl, ?_,
    Subtype.val_injective.comp Ψ.symm.injective, fun x hx => ?_, fun v => ?_⟩
  · exact fun y => (Ψ.symm.isLocalDiffeomorph y).comp
      (hg := D'.inner.isLocalDiffeomorph_val _)
  · exact ⟨J ⟨x, hin x (Or.inl hx)⟩,
      congrArg Subtype.val (Ψ.symm_apply_apply (⟨x, hin x (Or.inl hx)⟩ : D'.inner))⟩
  set δ := (D.isEndBand v).loop
  have hδL : ∀ t, δ t ∈ L := fun t => Or.inr (mem_iUnion_of_mem v (mem_range_self t))
  obtain ⟨δ', hδ'⟩ := SimpleClosedCurve.exists_curve_restrict D'.inner δ fun t =>
    hin _ (hδL t)
  let γ : SimpleClosedCurve (𝓡 2) U := δ'.map hJd.contMDiff hJb.1 fun a =>
    ((hJd a).mfderivToContinuousLinearEquiv (by simp)).injective
  have hγ : ∀ t, γ t = J (δ' t) := fun t => rfl
  refine ⟨γ, ?_, ?_⟩
  · show f '' range γ.toFun = range δ.toFun
    rw [← range_comp]
    refine congrArg range (funext fun t => ?_)
    show (Ψ.symm (γ t) : F) = δ t
    rw [hγ, ← hΨ, Ψ.symm_apply_apply, hδ']
  -- the disc
  let d : closedBall (0 : ℂ) 1 → (StandardCollar.surface g).carrier := fun z =>
    e (Θ.symm (c v (D.param v z)))
  have hdc : Continuous d := hed.contMDiff.continuous.comp (Θ.symm.continuous.comp
    ((hD.isOpenEmbedding v).continuous.comp (D.isEndBand v).continuousOn.domRestrict))
  have hdi : Injective d := fun a b hab => Subtype.ext ((D.isEndBand v).injOn a.2 b.2
    ((hD.isOpenEmbedding v).injective (Θ.symm.injective (heb.1 hab))))
  have hcentre : ∀ w : ↥V, D'.centre w = Θ.symm w := fun w =>
    Θ.injective (by rw [hΘc, Θ.apply_symm_apply])
  refine ⟨d, (hdc.isClosedEmbedding hdi).isEmbedding, ?_, ?_⟩
  · -- its edge
    have hcore : c v '' (D.param v '' sphere 0 1) = (fun x => (h x : S)) '' δ.range := by
      ext s
      rw [IsEndBand.range_loop, (D.isEndBand v).image_core]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have h0 : z ≠ 0 := fun h0 => by simp [h0] at hz
        exact ⟨_, ⟨⟨_, (D.isEndBand v).apply_ne_zero (sphere_subset_closedBall hz) h0⟩,
          ⟨z, hz, rfl⟩, rfl⟩, hD.apply_coord v _⟩
      · rintro ⟨x, hx, rfl⟩
        exact (mem_endSet_iff (hD.apply_zero v) (hD.apply_coord v)).1 hx
    have hγJ : ∀ t, Θ.symm (h (δ t) : S) = D'.outer (δ' t) := fun t => by
      rw [Θ.symm_apply_eq, hΘ _ (by rw [hδ']; exact hout _ (hδL t)), hδ']
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hcore.le
        ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, rfl⟩
      exact ⟨γ t, ⟨t, rfl⟩, by
        show e (D'.outer (δ' t)) = e (Θ.symm (c v (D.param v z)))
        rw [← hγJ, ← ht]⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hzt⟩ := hcore.ge ⟨δ t, mem_range_self t, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, by
        show e (Θ.symm (c v (D.param v z))) = e (D'.outer (δ' t))
        rw [hzt, hγJ]⟩
  · -- its puncture
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, rfl⟩, hz⟩
      obtain ⟨w, hw⟩ := not_not.1 hz
      have hw' : Θ.symm (w : S) = Θ.symm (c v (D.param v z)) :=
        (hcentre w).symm.trans (heb.1 hw)
      obtain rfl : v = w := by_contra fun hne => disjoint_left.1 (hD.disjoint hne)
        (mem_range_self _) ⟨0, (hD.apply_zero w).trans (Θ.symm.injective hw')⟩
      exact hw.symm
    · rintro _ rfl
      refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩, fun hU => hU (mem_range_self v)⟩
      show e (Θ.symm (c v (D.param v 0))) = e (D'.centre v)
      rw [(D.isEndBand v).apply_zero, hD.apply_zero, hcentre]

end Canon.EndSystem

end
