import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SmoothDisc
import Canon.Lemmas.Manifold3.SeifertFibred.PlaneChart
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Manifold3.SeifertFibred.TubeCoordinate
import Canon.Lemmas.NormalSurfaces.SeifertBase.ExceptionalTube

/-!
# Tubes of a Seifert fibration over a smooth base

If the space of fibres of a Seifert fibration is a smooth surface, then over a small open subset the
fibration is the projection of a smooth manifold, which is a product with a circle off an
exceptional fibre and contains a fibred solid torus.

## Main definitions and results

* `Manifold3.SeifertFibration.eventually_notMem_exceptional`: exceptional fibres are isolated.
* `Manifold3.SmoothTube`: the part of a Seifert fibration over a small open subset of the base.
* `Manifold3.SeifertFibration.nonempty_smoothTube`: every point of the base has one.
-/

open Set Function Filter Topology Manifold TopologicalSpace Metric
open NormalSurfaces.SeifertBase (exceptional exists_discChart exists_isTube_of_mem_exceptional
  exists_trivializations)
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- The other points near a point of the base are not exceptional. -/
theorem SeifertFibration.eventually_notMem_exceptional (b : Quotient S.fibres) :
    ∀ᶠ x in 𝓝[≠] b, x ∉ exceptional S := by
  have := S.t2Space_fibreSpace
  obtain ⟨D, hD⟩ := exists_discChart S b
  obtain ⟨v, hv⟩ := interior_subset hD
  have h : ∀ᶠ x in 𝓝[≠] b, x ≠ D.disc ⟨0, by simp⟩ := by
    by_cases hb : b = D.disc ⟨0, by simp⟩
    · rw [← hb]
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hb)
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hD)] with x hx hxD hxe
  obtain ⟨w, rfl⟩ := interior_subset hxD
  obtain ⟨e, he⟩ := D.exists_trivialization
    (fun h0 => hx (congrArg D.disc (Subtype.ext h0))) hxD
  exact hxe e he

variable [ChartedSpace (EuclideanHalfSpace 2) (Quotient S.fibres)]

/-- A tube of a Seifert fibration over a smooth open subset of the base, with coordinates off the
exceptional fibre and a smooth closed disc in the subset over which it is a fibred solid torus. -/
structure SmoothTube (b : Quotient S.fibres) where
  /-- The subset. -/
  U : Opens (Quotient S.fibres)
  /-- The tube. -/
  φ : Circle × U → M
  /-- The coordinates. -/
  T : Circle × U → Quotient S.fibres × Circle
  /-- The first invariant. -/
  p : ℤ
  /-- The second invariant. -/
  q : ℕ
  /-- The disc. -/
  d : ℂ → U
  /-- The coordinate of the disc. -/
  g : U → ℂ
  isOpenEmbedding : IsOpenEmbedding φ
  preimage_eq : S.fibreMk ⁻¹' U = range φ
  eq_of_mem_exceptional : ∀ x ∈ U, x ∈ exceptional S → x = b
  isLocalDiffeomorphAt : ∀ a, S.fibreMk (φ a) ∉ exceptional S →
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 1)) ∞ T a
  injOn : InjOn T {a | S.fibreMk (φ a) ∉ exceptional S}
  fst_T : ∀ a, (T a).1 = S.fibreMk (φ a)
  exists_T : ∀ x ∈ U, x ∉ exceptional S → ∀ u, ∃ a, T a = (x, u)
  isCoprime : IsCoprime p q
  ne_zero : q ≠ 0
  contMDiffOn_d : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ d (closedBall 0 1)
  contMDiffOn_g : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g (d '' closedBall 0 1)
  leftInvOn : LeftInvOn g d (closedBall 0 1)
  mem : b ∈ U
  image_mem_nhds : ∀ a, S.fibreMk (φ a) = b → d '' closedBall 0 1 ∈ 𝓝 a.2
  eq_iff : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w a, S.fibreMk (φ a) = S.fibreMk (φ (w, d z)) ↔
    ∃ θ : Circle, a = (θ ^ q * w, d ((θ ^ p : Circle) * z))

variable [IsManifold (𝓡∂ 2) ∞ (Quotient S.fibres)]

/-- Every point of the base lies under such a tube. -/
theorem SeifertFibration.nonempty_smoothTube (b : Quotient S.fibres) :
    Nonempty (SmoothTube S b) := by
  by_cases hb : b ∈ exceptional S
  · obtain ⟨p₀, q, φ₀, hφ₀, hb0⟩ := exists_isTube_of_mem_exceptional hb
    obtain ⟨c₀, hc₀, hcφ₀, -⟩ := hφ₀.exists_chart
    let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
    have hbi : (𝓡∂ 2).IsInteriorPoint b := by
      refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ b).2
        ⟨(hc₀.toOpenPartialHomeomorph c₀).symm.trans L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
      rw [← hb0, ← hcφ₀]
      simp
    obtain ⟨j, hj, hjd, hj0, hjW⟩ := exists_isLocalDiffeomorph_complex L hbi
      (eventually_nhdsWithin_iff.1 (S.eventually_notMem_exceptional b))
    obtain ⟨p, φ', ρ, hρ, hφ', hφj⟩ := hφ₀.exists_adapted hj (hj0.trans hb0.symm)
    have hc : IsOpenEmbedding (j ∘ discMap 0 ρ) := hj.comp (isOpenEmbedding_discMap 0 hρ)
    have hc0 : (j ∘ discMap 0 ρ) 0 = b := by rw [comp_apply, discMap_zero, hj0]
    obtain ⟨e, he⟩ := exists_diffeomorph_range (I := 𝓡∂ 2) hc fun z =>
      (isLocalDiffeomorph_discMap 0 hρ z).comp _ _ (hjd _)
    obtain ⟨T, hTs, hTt, hTp⟩ := exists_tubeCoordinate hφ'.isCoprime hφ'.ne_zero
    let U : Opens (Quotient S.fibres) := ⟨range (j ∘ discMap 0 ρ), hc.isOpen_range⟩
    let r : Diffeomorph ((𝓡 1).prod (𝓡∂ 2)) (𝓘(ℝ, ℂ).prod (𝓡 1)) (Circle × U) (ℂ × Circle) ∞ :=
      (Diffeomorph.prodComm (𝓡 1) (𝓡∂ 2) Circle U ∞).trans
        (e.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))
    have hπ : ∀ a, S.fibreMk (φ' (r a)) = e (tubeProj p q (r a)) := fun a => by rw [hφj, he]; rfl
    have hne : ∀ a, S.fibreMk (φ' (r a)) ∉ exceptional S → (r a).1 ≠ 0 := fun a ha h0 => ha (by
      rwa [hπ, (tubeProj_eq_zero_iff hφ'.ne_zero).2 h0, he, hc0])
    exact ⟨{
      U := U
      φ := φ' ∘ r
      T := Prod.map (fun z => (e z : Quotient S.fibres)) id ∘ T ∘ r
      p := p
      q := q
      d := e
      g := e.symm
      isOpenEmbedding := hφ'.isOpenEmbedding.comp r.toHomeomorph.isOpenEmbedding
      preimage_eq := by
        rw [EquivLike.range_comp φ' r]
        refine Subset.antisymm ?_ (range_subset_iff.2 fun a => ⟨_, (hφj a).symm⟩)
        rintro y ⟨v, hv⟩
        obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) hφ'.ne_zero v
        exact hφ'.mem_range a (S.fibreMk_eq_iff.1 ((hφj a).trans hv))
      eq_of_mem_exceptional := fun x hx hxe =>
        by_contra fun h => hjW (range_comp_subset_range _ _ hx) h hxe
      isLocalDiffeomorphAt := fun a ha => ((r.isLocalDiffeomorph a).comp _ _
        (T.isLocalDiffeomorphAt _ _ _ (hTs.superset (hne a ha)))).comp _ _
          (.prodMap ((e.isLocalDiffeomorph _).comp _ _ (isLocalDiffeomorph_subtype_val U _))
            ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _))
      injOn := fun a ha a' ha' h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact r.injective (T.injOn (hTs.superset (hne a ha)) (hTs.superset (hne a' ha'))
          (Prod.ext (e.injective (Subtype.ext h1)) h2))
      fst_T := fun a => by simp [hπ, hTp]
      exists_T := by
        rintro _ ⟨v, rfl⟩ hv u
        have h1 : (v, u) ∈ T.target := hTt.superset fun (h0 : v = 0) => hv (by rwa [h0, hc0])
        refine ⟨r.symm (T.toPartialEquiv.symm (v, u)), ?_⟩
        have h2 : T (T.toPartialEquiv.symm (v, u)) = (v, u) := T.right_inv h1
        rw [comp_apply, comp_apply, r.apply_symm_apply, h2]
        exact Prod.ext (he v) rfl
      isCoprime := hφ'.isCoprime
      ne_zero := hφ'.ne_zero
      contMDiffOn_d := e.contMDiff.contMDiffOn
      contMDiffOn_g := e.symm.contMDiff.contMDiffOn
      leftInvOn := fun z _ => e.symm_apply_apply z
      mem := ⟨0, hc0⟩
      image_mem_nhds := fun a ha => by
        have h1 : (r a).1 = 0 := (tubeProj_eq_zero_iff (p := p) hφ'.ne_zero).1
          (hc.injective ((hφj (r a)).symm.trans (ha.trans hc0.symm)))
        rw [show a.2 = e 0 from e.symm_apply_eq.1 h1]
        exact e.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)
      eq_iff := fun z _ w a => by
        have h1 : r (w, e z) = (z, w) := Prod.ext (e.symm_apply_apply z) rfl
        rw [comp_apply, comp_apply, h1, eq_comm, S.fibreMk_eq_iff, hφ'.rel_iff]
        refine exists_congr fun θ => hφ'.isOpenEmbedding.injective.eq_iff.trans ?_
        rw [← r.injective.eq_iff]
        exact Eq.congr_right (Prod.ext (e.symm_apply_apply _).symm rfl) }⟩
  obtain ⟨e, he⟩ := exists_trivializations S ⟨b, hb⟩
  let U : Opens (Quotient S.fibres) := ⟨e.baseSet, e.open_baseSet⟩
  let φ : Circle × U → M := fun a => (e.preimageHomeomorph subset_rfl).symm (a.2, a.1)
  have hφ : IsOpenEmbedding φ :=
    ((e.open_baseSet.preimage S.continuous_fibreMk).isOpenEmbedding_subtypeVal.comp
      (e.preimageHomeomorph subset_rfl).symm.isOpenEmbedding).comp
        (Homeomorph.prodComm Circle U).isOpenEmbedding
  have hπ : ∀ a, S.fibreMk (φ a) = a.2 := fun a => e.proj_symm_apply' a.2.2
  obtain ⟨d, g, hd, hg, hgd, -, hdb⟩ := exists_smoothDisc (b := (⟨b, he⟩ : U)) univ_mem
  exact ⟨{
    U := U
    φ := φ
    T := fun a => (a.2, a.1)
    p := 0
    q := 1
    d := d
    g := g
    isOpenEmbedding := hφ
    preimage_eq := by
      rw [show φ = Subtype.val ∘ ((Homeomorph.prodComm Circle U).trans
        (e.preimageHomeomorph subset_rfl).symm) from rfl, EquivLike.range_comp, Subtype.range_val]
      rfl
    eq_of_mem_exceptional := fun x hx h => absurd hx (h e)
    isLocalDiffeomorphAt := fun a _ => ((Diffeomorph.prodComm (𝓡 1) (𝓡∂ 2) Circle U
      ∞).isLocalDiffeomorph a).comp _ _ (.prodMap (isLocalDiffeomorph_subtype_val U _)
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _))
    injOn := fun a _ a' _ h => Prod.ext (congrArg Prod.snd h) (Subtype.ext (congrArg Prod.fst h))
    fst_T := fun a => (hπ a).symm
    exists_T := fun x hx _ u => ⟨(u, ⟨x, hx⟩), rfl⟩
    isCoprime := isCoprime_zero_left.2 (by simp)
    ne_zero := one_ne_zero
    contMDiffOn_d := hd
    contMDiffOn_g := hg
    leftInvOn := hgd
    mem := he
    image_mem_nhds := fun a ha => by
      rwa [show a.2 = ⟨b, he⟩ from Subtype.ext ((hπ a).symm.trans ha)]
    eq_iff := fun z _ w a => by
      rw [hπ, hπ, ← Subtype.ext_iff]
      refine ⟨fun h => ⟨a.1 / w, Prod.ext (by simp) (by simpa using h)⟩, ?_⟩
      rintro ⟨θ, rfl⟩
      simp }⟩

end Manifold3
