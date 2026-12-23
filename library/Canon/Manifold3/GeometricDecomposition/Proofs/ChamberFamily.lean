/-
Tori with geometrically atoroidal pieces in a manifold inside a toral one.
-/
import Canon.Manifold3.GeometricDecomposition.Proofs.ChamberTorus
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.NextCut

/-!
# Tori with geometrically atoroidal pieces, any boundary

Let a compact 3-manifold `X` lie, injectively on fundamental groups, in a compact orientable
irreducible 3-manifold `M` with toral boundary, the rest of whose interior is connected with a
closure that meets two boundary components.  Then finitely many tori of `X` leave geometrically
atoroidal pieces.  Indeed, a bad torus of a piece of `X` gives a step of the iteration in `M`
which keeps an open embedding of what the tori leave of `M` into the cut manifold, and steps come
to an end.

## Main results

* `Manifold3.GeometricDecompositionExistence.exists_topBandFamily_isGeomAtoroidal`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (TopBandFamily BandFamily IsGeomAtoroidal IsInnerTorus
  IsParallelBy isPi1Injective_image injective_map_of_isPi1Injective_range
  exists_boundaryBands exists_forall_step_not)

namespace Manifold3.GeometricDecompositionExistence

/-- An open embedding of a compact set in a subspace carries components onto components. -/
theorem exists_homeomorph_component_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {A : Set X} {B : Set Y} (hA : IsCompact A) {f : C(A, B)}
    (hf : IsOpenEmbedding f) {z : X} (hz : z ∈ A) :
    ∃ e : ↥(connectedComponentIn A z) ≃ₜ ↥(connectedComponentIn B (f ⟨z, hz⟩)),
      ∀ w, (e w : Y) = f ⟨w, connectedComponentIn_subset _ _ w.2⟩ := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hcl : IsClosed (range f) := (isCompact_range f.continuous).isClosed
  have himg : f '' connectedComponent ⟨z, hz⟩ = connectedComponent (f ⟨z, hz⟩) := by
    refine (f.continuous.image_connectedComponent_subset _).antisymm ?_
    have hsub : connectedComponent (f ⟨z, hz⟩) ⊆ range f :=
      IsClopen.connectedComponent_subset ⟨hcl, hf.isOpen_range⟩ (mem_range_self _)
    refine (image_preimage_eq_of_subset hsub).superset.trans (image_mono ?_)
    refine IsPreconnected.subset_connectedComponent ?_ mem_connectedComponent
    exact hf.isInducing.isPreconnected_image.1 (by
      rw [image_preimage_eq_of_subset hsub]; exact isPreconnected_connectedComponent)
  have hmem : ∀ w : ↥(connectedComponentIn A z),
      (⟨w, connectedComponentIn_subset _ _ w.2⟩ : A) ∈ connectedComponent ⟨z, hz⟩ := fun w => by
    obtain ⟨v, hv, hvw⟩ := (connectedComponentIn_eq_image hz).le w.2
    obtain rfl : v = ⟨w, connectedComponentIn_subset _ _ w.2⟩ := Subtype.ext hvw
    exact hv
  have hto : ∀ w : ↥(connectedComponentIn A z),
      (f ⟨w, connectedComponentIn_subset _ _ w.2⟩ : Y) ∈ connectedComponentIn B (f ⟨z, hz⟩) :=
    fun w => by
      rw [connectedComponentIn_eq_image (f ⟨z, hz⟩).2]
      exact ⟨_, himg.le ⟨_, hmem w, rfl⟩, rfl⟩
  let g : ↥(connectedComponentIn A z) → ↥(connectedComponentIn B (f ⟨z, hz⟩)) := fun w =>
    ⟨f ⟨w, connectedComponentIn_subset _ _ w.2⟩, hto w⟩
  have hgi : Injective g := fun u v h => Subtype.ext (congrArg Subtype.val
    (hf.injective (Subtype.ext (congrArg Subtype.val h :))) :)
  have hgs : Surjective g := fun ⟨y, hy⟩ => by
    obtain ⟨u, hu, rfl⟩ := (connectedComponentIn_eq_image (f ⟨z, hz⟩).2).le hy
    obtain ⟨v, hv, rfl⟩ := himg.ge hu
    exact ⟨⟨v, (connectedComponentIn_eq_image hz).ge ⟨v, hv, rfl⟩⟩, rfl⟩
  have : CompactSpace ↥(connectedComponentIn A z) := isCompact_iff_compactSpace.1 <| by
    rw [connectedComponentIn_eq_image hz]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hgc : Continuous g :=
    (continuous_subtype_val.comp (f.continuous.comp (by fun_prop))).subtype_mk _
  exact ⟨hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩), fun _ => rfl⟩

/-- A continuous injective map of the torus times the line into a 3-manifold is an open
embedding into the interior. -/
theorem isOpenEmbedding_torusLine {Y : Type*} [TopologicalSpace Y]
    (hY : Canon.IsTopologicalManifoldWithBoundary 3 Y) {f : (Circle × Circle) × ℝ → Y}
    (hf : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f ∧ range f ⊆ Canon.manifoldInterior 3 Y := by
  refine ⟨.of_continuous_injective_isOpenMap hf hi fun W hW =>
    (NormalSurfaces.TorusFamily.isOpen_image_and_subset_interior_torusLine hY hW hf.continuousOn
      hi.injOn).1, ?_⟩
  rw [← image_univ]
  exact (NormalSurfaces.TorusFamily.isOpen_image_and_subset_interior_torusLine hY isOpen_univ
    hf.continuousOn hi.injOn).2

/-- Heights are squeezed into any interval around `[-1, 1]` without moving that interval. -/
theorem exists_squeeze {a : ℝ} (ha : 1 < a) : ∃ h : ℝ → ℝ, Continuous h ∧ Injective h ∧
    (∀ t, |t| ≤ 1 → h t = t) ∧ (∀ t, |h t| < a) ∧ ∀ t, |h t| < 1 → |t| < 1 := by
  let g : ℝ → ℝ := fun m => (a - (a - 1) / m) / m
  let h : ℝ → ℝ := fun t => t * g (max 1 |t|)
  have hfix : ∀ t, |t| ≤ 1 → h t = t := fun t ht => by simp [h, g, max_eq_left ht]
  have habs : ∀ t, 1 ≤ |t| → |h t| = a - (a - 1) / |t| := fun t ht => by
    have h0 : (0 : ℝ) < |t| := by linarith
    have : (a - 1) / |t| ≤ a - 1 := div_le_self (by linarith) ht
    have hg : 0 < g |t| := div_pos (by linarith) h0
    simp only [h, max_eq_right ht]
    rw [abs_mul, abs_of_pos hg]
    simp only [g]
    field_simp
  have hge : ∀ t, 1 ≤ |t| → 1 ≤ |h t| := fun t ht => by
    rw [habs t ht]
    have : (a - 1) / |t| ≤ a - 1 := div_le_self (by linarith) ht
    linarith
  have hlt : ∀ t, |h t| < 1 → |t| < 1 := fun t ht => not_le.1 fun hle => (hge t hle).not_gt ht
  have hpos : ∀ t, 0 < g (max 1 |t|) := fun t => by
    have h1 : (1 : ℝ) ≤ max 1 |t| := le_max_left _ _
    have : (a - 1) / max 1 |t| ≤ a - 1 := div_le_self (by linarith) h1
    exact div_pos (by linarith) (by linarith)
  refine ⟨h, ?_, fun t u htu => ?_, hfix, fun t => ?_, hlt⟩
  · refine continuous_id.mul (Continuous.div (continuous_const.sub (continuous_const.div ?_ ?_)) ?_
      ?_) <;> first
      | fun_prop
      | exact fun t => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  · have hsign : ∀ t, (0 ≤ h t ↔ 0 ≤ t) := fun t =>
      ⟨fun hh => le_of_mul_le_mul_right (by simpa using hh) (hpos t),
        fun hh => mul_nonneg hh (hpos t).le⟩
    have heq : |t| = |u| := by
      rcases le_or_gt |t| 1 with h1 | h1 <;> rcases le_or_gt |u| 1 with h2 | h2
      · rw [hfix t h1, hfix u h2] at htu
        rw [htu]
      · have := habs u h2.le
        rw [← htu, hfix t h1] at this
        have : (a - 1) / |u| < a - 1 := div_lt_self (by linarith) h2
        linarith
      · have := habs t h1.le
        rw [htu, hfix u h2] at this
        have : (a - 1) / |t| < a - 1 := div_lt_self (by linarith) h1
        linarith
      · have h3 := habs t h1.le
        rw [htu, habs u h2.le] at h3
        have h4 : (a - 1) / |u| = (a - 1) / |t| := by linarith
        rw [div_eq_div_iff (by linarith) (by linarith)] at h4
        exact mul_left_cancel₀ (by linarith : a - 1 ≠ 0) h4
    rcases abs_eq_abs.1 heq with h | rfl
    · exact h
    · have h5 := hsign (-u)
      rw [htu, hsign u] at h5
      rcases le_total 0 u with h6 | h6
      · linarith [h5.1 h6]
      · linarith [h5.2 (by linarith)]
  · rcases le_or_gt |t| 1 with h1 | h1
    · rw [hfix t h1]; linarith
    · rw [habs t h1.le]
      linarith [show 0 < (a - 1) / |t| from div_pos (by linarith) (by linarith)]

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [CompactSpace X]
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  (hMt : Canon.IsTopologicalManifoldWithBoundary 3 M) {j : C(X, M)} {hj : IsEmbedding j}
  {hji : ∀ x, Injective (FundamentalGroup.map j x)}

/-- The cut manifolds of the bands of `X` in `M` go openly into those of the family. -/
def IsCarrying (j : C(X, M)) (hj : IsEmbedding j) (hji : ∀ x, Injective (FundamentalGroup.map j x))
    (S' : BandFamily M) : Prop :=
  ∃ (S : TopBandFamily X)
    (φ : C(↥(S.map Canon.isTopologicalManifoldWithBoundary_of_chartedSpace j hj hji).cut, ↥S'.cut)),
      IsOpenEmbedding φ

/-- **A bad piece of `X` gives a step that keeps the open embedding.** -/
theorem exists_step_of_not_isGeomAtoroidal
    (hC : IsPreconnected ((range j)ᶜ ∩ Canon.manifoldInterior 3 M)) {a b : M}
    (ha : a ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 M))
    (hb : b ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 M))
    (haB : a ∈ Canon.manifoldBoundary 3 M) (hbB : b ∈ Canon.manifoldBoundary 3 M)
    (hab : b ∉ connectedComponentIn (Canon.manifoldBoundary 3 M) a) (S : TopBandFamily X)
    {S' : BandFamily M} (φ : C(↥(S.map hMt j hj hji).cut, ↥S'.cut)) (hφ : IsOpenEmbedding φ)
    {y : X} (hy : y ∈ S.cut) (hbad : ¬ IsGeomAtoroidal ↥(S.piece y)) :
    ∃ s : S'.Step, IsCarrying j hj hji s.next := by
  have hXt : Canon.IsTopologicalManifoldWithBoundary 3 X :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  simp only [IsGeomAtoroidal, not_forall, not_exists, not_and] at hbad
  obtain ⟨F, ⟨⟨cF, hcF, hcFi, hcFr⟩, hFi⟩, hnp⟩ := hbad
  let T := S.map hMt j hj hji
  have hjy : j y ∈ T.cut := (map_mem_cut_iff S).2 hy
  set ι := (mapsTo_piece_map (hD := hMt) (j := j) (hj := hj) (hji := hji) S hy).restrict j _ _
  have hιc : Continuous ι := (j.continuous.comp continuous_subtype_val).subtype_mk _
  have hιi : Injective ι := fun u v h => Subtype.ext (hj.injective (congrArg Subtype.val h))
  obtain ⟨e, he⟩ := exists_homeomorph_component_of_isOpenEmbedding T.isClosed_cut.isCompact hφ hjy
  obtain ⟨x, hxφ⟩ : ∃ x : M, (φ ⟨j y, hjy⟩ : M) = x := ⟨_, rfl⟩
  have hx : x ∈ S'.cut := hxφ ▸ (φ ⟨j y, hjy⟩).2
  let e' : ↥(T.piece (j y)) ≃ₜ ↥(S'.piece x) :=
    e.trans (Homeomorph.setCongr (congrArg (connectedComponentIn S'.cut) hxφ))
  let κ : C(↥(S.piece y), ↥(S'.piece x)) := ⟨e' ∘ ι, e'.continuous.comp hιc⟩
  have hκi : Injective κ := e'.injective.comp hιi
  let g : C(↥(S.piece y), M) := ⟨fun w => κ w, continuous_subtype_val.comp κ.continuous⟩
  -- the torus in the piece of the family
  let cB : (Circle × Circle) × ℝ → ↥(S.piece y) := fun p => cF (p.1, Real.arctan p.2)
  have hcB : Continuous cB := hcF.continuous.comp (by fun_prop)
  have hcBi : Injective cB := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hcF.injective h)
    exact Prod.ext h1 (Real.arctan_injective h2)
  obtain ⟨hgo, hgint⟩ := isOpenEmbedding_torusLine hMt (g.continuous.comp hcB)
    ((Subtype.val_injective.comp hκi).comp hcBi)
  have hcB' : IsOpenEmbedding (κ ∘ cB) := by
    refine .of_continuous_injective_isOpenMap (κ.continuous.comp hcB) (hκi.comp hcBi) fun W hW => ?_
    refine isOpen_induced_iff.2 ⟨_, hgo.isOpenMap W hW, ?_⟩
    ext z
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, Subtype.ext h⟩,
      fun ⟨w, hw, h⟩ => ⟨w, hw, congrArg Subtype.val h⟩⟩
  have hbP := T.manifoldBoundary_piece hjy
  have hcBint : range (κ ∘ cB) ⊆ Canon.manifoldInterior 3 ↥(S'.piece x) := by
    rintro _ ⟨p, rfl⟩
    by_contra hn
    obtain ⟨w, hw, hwe⟩ := (Canon.image_manifoldBoundary (n := 3) e').ge
      (show e' (ι (cB p)) ∈ Canon.manifoldBoundary 3 ↥(S'.piece x) from hn)
    rw [e'.injective hwe, hbP] at hw
    have hcFp : cB p ∉ Canon.manifoldBoundary 3 ↥(S.piece y) := fun h => h (hcFi ⟨_, rfl⟩)
    rw [S.manifoldBoundary_piece hy] at hcFp
    rcases hw with h | h
    · exact hcFp (.inl ((map_mem_ends_iff S).1 h))
    · exact h (mem_manifoldInterior_map hMt hj (by_contra fun h' => hcFp (.inr h')))
  have hmid : range (fun k => (κ ∘ cB) (k, 0)) = κ '' F := by
    rw [← hcFr, ← range_comp]
    simp [cB, Function.comp_def]
  have hF' : Canon.IsPi1Injective (κ '' F) := by
    have hDF : Canon.IsPi1Injective (j '' (Subtype.val '' F)) :=
      isPi1Injective_image hj hji
        (NormalSurfaces.TorusUniqueness.isPi1Injective_image_val (S.isPi1Injective_piece y) hFi)
    have hP' : Canon.IsPi1Injective (ι '' F) := by
      refine Canon.IsPi1Injective.of_image IsEmbedding.subtypeVal ?_
      rw [image_image]
      rwa [image_image] at hDF
    have h := hP'.image e'
    rwa [image_image] at h
  have hnp' : ∀ c ∈ Canon.manifoldBoundary 3 ↥(S'.piece x), ∀ W, ¬ IsParallelBy (κ '' F)
      (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S'.piece x)) c) W := fun c hc W hW => by
    have h := hW.image e'.symm.isEmbedding
    rw [show κ '' F = e' '' (ι '' F) from (image_image e' ι F).symm, ← image_comp e'.symm e',
      e'.symm_comp_self, image_id,
      e'.symm.image_connectedComponentIn hc, Canon.image_manifoldBoundary] at h
    obtain ⟨x', hx', W', hW'⟩ := exists_isParallelBy_of_map S hC ha hb haB hbB hab hy
      (hcFr ▸ (range_comp_subset_range (fun k => (k, (0 : ℝ))) cF).trans hcFi) h
    exact hnp x' hx' W' hW'
  obtain ⟨s, -, hse⟩ := BandFamily.exists_step_of_not_isParallelBy hx hcB' hcBint hmid hF' hnp'
  -- the new band in `X`
  have hsg : range s.e ⊆ range (g ∘ cB) := hse.trans (by rw [← range_comp]; exact subset_rfl)
  let G := hgo.isEmbedding.toHomeomorph
  let eY : C((Circle × Circle) × ℝ, ↥(S.piece y)) :=
    ⟨fun p => cB (G.symm ⟨s.e p, hsg ⟨p, rfl⟩⟩),
      hcB.comp (G.symm.continuous.comp (s.isOpenEmbedding.continuous.subtype_mk _))⟩
  have hgY : ∀ p, g (eY p) = s.e p := fun p => congrArg Subtype.val (G.apply_symm_apply _)
  have heYi : Injective eY := fun p q h => s.isOpenEmbedding.injective (by rw [← hgY, ← hgY, h])
  let eX : (Circle × Circle) × ℝ → X := fun p => eY p
  obtain ⟨heX, heXint⟩ : IsOpenEmbedding eX ∧ range eX ⊆ Canon.manifoldInterior 3 X :=
    isOpenEmbedding_torusLine hXt
    (continuous_subtype_val.comp eY.continuous) (Subtype.val_injective.comp heYi)
  set K : Set X := (fun p => (cF p : X)) '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image
    (continuous_subtype_val.comp hcF.continuous)
  have heK : range eX ⊆ K := range_subset_iff.2 fun p => ⟨_, ⟨mem_univ _,
    by have := Real.neg_pi_div_two_lt_arctan (G.symm ⟨s.e p, hsg ⟨p, rfl⟩⟩).2
       have := Real.arctan_lt_pi_div_two (G.symm ⟨s.e p, hsg ⟨p, rfl⟩⟩).2
       constructor <;> linarith [Real.pi_le_four]⟩, rfl⟩
  -- the old bands squeezed away from the new one
  obtain ⟨A, hA, hroom⟩ : ∃ A, 1 < A ∧ ∀ i q, |q.2| < A → S.band i q ∉ K := by
    have h1 : ∀ i (q : (Circle × Circle) × ℝ), |q.2| ≤ 1 → S.band i q ∉ K := fun i q hq hqK => by
      obtain ⟨p, -, hp⟩ := hqK
      have hpF : cF p ∉ Canon.manifoldBoundary 3 ↥(S.piece y) := fun h => h (hcFi ⟨p, rfl⟩)
      rw [S.manifoldBoundary_piece hy] at hpF
      have hcut := S.piece_subset y (cF p).2
      simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion, not_exists] at hcut
      refine hpF (.inl (mem_iUnion.2 ⟨i, q, ?_, hp.symm⟩))
      refine (abs_eq zero_le_one).1 (hq.antisymm (not_lt.1 fun hlt => ?_))
      exact hcut i ⟨q, abs_lt.1 hlt, hp.symm⟩
    set C : Set ℝ := ⋃ i, (fun q : (Circle × Circle) × ℝ => |q.2|) ''
      ((univ ×ˢ Icc (-2 : ℝ) 2) ∩ S.band i ⁻¹' K)
    have hCc : IsClosed C := isClosed_iUnion_of_finite fun i =>
      (((isCompact_univ.prod isCompact_Icc).inter_right
        (hK.isClosed.preimage (S.isOpenEmbedding i).continuous)).image
          (continuous_snd.abs)).isClosed
    have hC1 : (1 : ℝ) ∉ C := fun h => by
      obtain ⟨i, q, hq, hq1⟩ := mem_iUnion.1 h
      exact h1 i q hq1.le hq.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl 1 hC1
    refine ⟨min 2 (1 + δ), lt_min one_lt_two (by linarith), fun i q hq hqK => ?_⟩
    have hgt : 1 < |q.2| := not_le.1 fun hle => h1 i q hle hqK
    refine hball (Metric.mem_ball.2 ?_) (mem_iUnion.2 ⟨i, q,
      ⟨⟨mem_univ _, abs_le.1 (hq.trans_le (min_le_left _ _)).le⟩, hqK⟩, rfl⟩)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
    linarith [hq.trans_le (min_le_right _ _)]
  obtain ⟨h, hhc, hhi, hhfix, hhA, hhlt⟩ := exists_squeeze hA
  -- the new family
  have hmidY : ∀ p : Circle × Circle, Injective (FundamentalGroup.map
      (⟨fun k => eX (k, 0), heX.continuous.comp (by fun_prop)⟩ : C(Circle × Circle, X)) p) := by
    intro p
    let m : C(Circle × Circle, ↥(S.piece y)) := eY.comp ⟨fun k => (k, 0), by fun_prop⟩
    let vY : C(↥(S.piece y), X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hm : Injective (FundamentalGroup.map m p) := by
      refine Canon.fundamentalGroup_map_injective_of_comp (g := g) ?_
      have hms : IsEmbedding fun k => s.e (k, 0) :=
        s.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
      rw [show g.comp m = ⟨_, hms.continuous⟩ from ContinuousMap.ext fun k => hgY (k, 0)]
      exact injective_map_of_isPi1Injective_range (f := ⟨_, hms.continuous⟩) hms
        s.isPi1Injective p
    intro u v huv
    refine hm (S.isPi1Injective_piece y (m p) ?_)
    exact (Canon.fundamentalGroup_map_comp_apply vY m p u).symm.trans
      (Eq.trans huv (Canon.fundamentalGroup_map_comp_apply vY m p v))
  have hsq : ∀ i, IsOpenEmbedding (S.band i ∘ Prod.map id h) ∧
      range (S.band i ∘ Prod.map id h) ⊆ Canon.manifoldInterior 3 X := fun i =>
    isOpenEmbedding_torusLine hXt ((S.isOpenEmbedding i).continuous.comp (by fun_prop))
      ((S.isOpenEmbedding i).injective.comp (injective_id.prodMap hhi))
  have hdis : ∀ i, Disjoint (range (S.band i ∘ Prod.map id h)) (range eX) := fun i =>
    disjoint_left.2 fun _ ⟨p, hp⟩ he => hroom i (p.1, h p.2) (hhA _) (by
      rw [show S.band i (p.1, h p.2) = _ from hp]; exact heK he)
  let S₁ : TopBandFamily X :=
    { n := S.n + 1
      band := Fin.snoc (fun i => S.band i ∘ Prod.map id h) eX
      isOpenEmbedding := Fin.lastCases (by simpa using heX) fun i => by simpa using (hsq i).1
      pairwise_disjoint := by
        intro i k hik
        induction i using Fin.lastCases with
        | last => induction k using Fin.lastCases with
          | last => exact absurd rfl hik
          | cast k => simpa using (hdis k).symm
        | cast i => induction k using Fin.lastCases with
          | last => simpa using hdis i
          | cast k =>
            simpa using (S.pairwise_disjoint fun h => hik (congrArg Fin.castSucc h)).mono
              (range_comp_subset_range _ _) (range_comp_subset_range _ _)
      range_subset_interior := Fin.lastCases (by simpa using heXint) fun i => by
        simpa using (hsq i).2
      isPi1Injective := Fin.lastCases
        (by
          simp only [Fin.snoc_last]
          exact Canon.isPi1Injective_range
            (heX.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))) fun k l hl =>
              Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ k).1
                (hmidY k) _ (Path.Homotopic.Quotient.eq.2 hl)))
        fun i => by simpa [hhfix 0 (by simp)] using S.isPi1Injective i }
  set T₁ := S₁.map hMt j hj hji
  have hT₁ : T₁.cut = T.cut \ ((j ∘ eX) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
    ext z
    simp only [TopBandFamily.cut, T₁, T, TopBandFamily.map, S₁, mem_compl_iff, mem_iUnion,
      mem_sdiff, not_exists]
    refine ⟨fun hz => ⟨fun i => ?_, by simpa using hz (Fin.last _)⟩, fun hz i => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      refine hz i.castSucc ⟨p, hp, ?_⟩
      simp [show Prod.map id h p = p from Prod.ext rfl (hhfix p.2 (abs_lt.2 hp).le)]
    · induction i using Fin.lastCases with
      | last => simpa using hz.2
      | cast i =>
        rintro ⟨p, hp, hpz⟩
        have hp' : |p.2| < 1 := abs_lt.2 hp
        exact hz.1 i ⟨p, hp, by
          simpa [show Prod.map id h p = p from Prod.ext rfl (hhfix p.2 hp'.le)] using hpz⟩
  -- the open embedding
  have hT₁c : CompactSpace ↥T₁.cut := isCompact_iff_compactSpace.1 T₁.isClosed_cut.isCompact
  set B := s.e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
  have hsub : T₁.cut ⊆ T.cut := hT₁.le.trans sdiff_subset
  have hφe : ∀ p, ∀ hp : j (eX p) ∈ T.cut, (φ ⟨j (eX p), hp⟩ : M) = s.e p := fun p hp =>
    (he ⟨j (eX p), (ι (eY p)).2⟩).symm.trans (hgY p)
  have hnot : ∀ z : ↥T₁.cut, (φ ⟨z, hsub z.2⟩ : M) ∉ B := fun z ⟨p, hp, hpz⟩ => by
    have hjp : j (eX p) ∈ T.cut := T.piece_subset _ (ι (eY p)).2
    have := hφ.injective (Subtype.ext ((hφe p hjp).trans hpz) :
      φ ⟨j (eX p), hjp⟩ = φ ⟨z, hsub z.2⟩)
    exact (hT₁.le z.2).2 ⟨p, hp, congrArg Subtype.val this⟩
  let ρ : C(↥T₁.cut, ↥(S'.cut \ B)) :=
    ⟨fun z => ⟨φ ⟨z, hsub z.2⟩, (φ ⟨z, hsub z.2⟩).2, hnot z⟩,
      (continuous_subtype_val.comp (φ.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hρ : IsOpenEmbedding ρ := by
    have hρi : Injective ρ := fun u v h => Subtype.ext (congrArg Subtype.val
      (hφ.injective (Subtype.ext (congrArg Subtype.val h :))) :)
    refine ⟨(ρ.continuous.isClosedEmbedding hρi).isEmbedding, ?_⟩
    convert hφ.isOpen_range.preimage (continuous_inclusion (sdiff_subset (s := S'.cut) (t := B)))
      using 1
    ext w
    refine ⟨fun ⟨z, hz⟩ => ⟨⟨z, hsub z.2⟩, Subtype.ext (congrArg Subtype.val hz :)⟩,
      fun ⟨⟨z, hz⟩, hzw⟩ => ?_⟩
    have hz1 : z ∈ T₁.cut := hT₁.ge ⟨hz, fun ⟨p, hp, hpz⟩ => w.2.2 ⟨p, hp, ?_⟩⟩
    · exact ⟨⟨z, hz1⟩, Subtype.ext (congrArg Subtype.val hzw :)⟩
    · subst hpz
      exact (hφe p hz).symm.trans (congrArg Subtype.val hzw)
  obtain ⟨H⟩ := s.nonempty_homeomorph_cut_next
  exact ⟨s, S₁, (H : C(↥(S'.cut \ B), ↥s.next.cut)).comp ρ, H.isOpenEmbedding.comp hρ⟩

/-- **Tori with geometrically atoroidal pieces.** A compact 3-manifold that lies, injectively on
fundamental groups, in a compact orientable irreducible 3-manifold with toral boundary, with a
connected rest of the interior whose closure meets two components of the boundary, contains
finitely many bands about tori along which all pieces are geometrically atoroidal. -/
theorem exists_topBandFamily_isGeomAtoroidal [ConnectedSpace X] [ConnectedSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (j : C(X, M)) (hj : IsEmbedding j) (hji : ∀ x, Injective (FundamentalGroup.map j x))
    (hC : IsPreconnected ((range j)ᶜ ∩ Canon.manifoldInterior 3 M)) {a b : M}
    (ha : a ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 M))
    (hb : b ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 M))
    (haB : a ∈ Canon.manifoldBoundary 3 M) (hbB : b ∈ Canon.manifoldBoundary 3 M)
    (hab : b ∉ connectedComponentIn (Canon.manifoldBoundary 3 M) a) :
    ∃ S : TopBandFamily X, ∀ y ∈ S.cut, IsGeomAtoroidal ↥(S.piece y) := by
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hcut : (TopBandFamily.empty X).cut = univ :=
    eq_univ_of_forall fun y => by simp [TopBandFamily.cut, TopBandFamily.empty]
  by_cases hF : ∃ F : Set X, IsInnerTorus F
  swap
  · refine ⟨TopBandFamily.empty X, fun y _ => ?_⟩
    have hg : IsGeomAtoroidal X := fun F hF' => absurd ⟨F, hF'⟩ hF
    refine hg.of_homeomorph
      ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr ?_))
    rw [TopBandFamily.piece, hcut, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  obtain ⟨F₀, ⟨c₀, hc₀, -, hcF₀⟩, hF₀i⟩ := hF
  let j₀ : C(Circle × Circle, M) :=
    ⟨fun k => j (c₀ (k, 0)), j.continuous.comp (hc₀.continuous.comp (by fun_prop))⟩
  have hem : IsEmbedding j₀ :=
    hj.comp (hc₀.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
  have hr : range j₀ = j '' F₀ := by rw [← hcF₀, ← range_comp]; rfl
  have hj₀ : ∀ p, Injective (FundamentalGroup.map j₀ p) :=
    injective_map_of_isPi1Injective_range hem (hr ▸ isPi1Injective_image hj hji hF₀i)
  have hbdM : ∀ y ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) y ≃ₜ Circle × Circle) := by
    rw [Canon.manifoldBoundary_eq_boundary]
    exact hbd
  obtain ⟨S₀, hn, hstart, φ, hφ⟩ :=
    exists_boundaryBands (hirr.toOther (.ofOther hMt)) hbdM j₀ hj₀
  set T := (TopBandFamily.empty X).map hMt j hj hji
  have hTcut : T.cut = univ := eq_univ_of_forall fun z => by
    simp [T, TopBandFamily.cut, TopBandFamily.map, TopBandFamily.empty]
  let incl : C(↥T.cut, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : IsOpenEmbedding incl :=
    (hTcut ▸ isOpen_univ : IsOpen T.cut).isOpenEmbedding_subtypeVal
  obtain ⟨S', -, ⟨S, φ', hφ'⟩, hno⟩ := exists_forall_step_not hM hirr hbd
    (hn ⟨a, (Canon.manifoldBoundary_eq_boundary (n := 3) (M := M)).subset haB⟩) hstart
    (IsCarrying j hj hji) ⟨TopBandFamily.empty X, φ.comp incl, hφ.comp hincl⟩
  refine ⟨S, fun y hy => by_contra fun hbad => ?_⟩
  obtain ⟨s, hs⟩ := exists_step_of_not_isGeomAtoroidal hMt hC ha hb haB hbB hab S φ' hφ' hy hbad
  exact hno s hs

end Manifold3.GeometricDecompositionExistence

end
