/-
Smooth bands beside the boundary tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Step
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar

/-!
# Bands beside the boundary

In an irreducible 3-manifold with an injective torus and toral boundary the boundary tori are
injective, and copies of them pushed into the collar are the middles of smooth bands.  A piece of
the manifold cut along these bands that meets the boundary lies in a collar of one boundary torus,
so its fundamental group is commutative, and the part above the bands is the manifold again.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_boundaryBands`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
/-- A height of the middle half of the unit interval. -/
private def midHeight (t : ℝ) : ℝ := 1 / 2 + Real.arctan t / (2 * Real.pi)

private theorem midHeight_mem (t : ℝ) : midHeight t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hπ := Real.pi_pos
  have h : |Real.arctan t / (2 * Real.pi)| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_lt_iff₀ (by positivity)]
    rw [abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t]
  rw [abs_lt] at h
  constructor <;> simp only [midHeight] <;> linarith

private theorem isOpenEmbedding_midHeight :
    IsOpenEmbedding fun t : ℝ => (⟨midHeight t, le_of_lt (lt_trans (by norm_num)
      (midHeight_mem t).1), lt_trans (midHeight_mem t).2 (by norm_num)⟩ : Ico (0 : ℝ) 1) := by
  have hπ := Real.pi_pos
  let j : ℝ → ℝ := fun t => midHeight t
  have hj : IsOpenEmbedding j := by
    have h := ((Homeomorph.addLeft (1 / 2 : ℝ)).isOpenEmbedding.comp
      ((Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (by positivity)).isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)))
    convert h using 1
    funext t
    simp [j, midHeight, Real.arctan, div_eq_mul_inv]
  refine .of_continuous_injective_isOpenMap (hj.continuous.subtype_mk _)
    (fun a b h => hj.injective (congrArg Subtype.val h)) fun W hW => ?_
  refine isOpen_induced_iff.2 ⟨j '' W, hj.isOpenMap W hW, ?_⟩
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, Subtype.ext hwz⟩,
    fun ⟨w, hw, hwz⟩ => ⟨w, hw, congrArg Subtype.val hwz⟩⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- The heights of the middle half increase. -/
private theorem strictMono_midHeight : StrictMono midHeight := fun a b h => by
  have hπ := Real.pi_pos
  simp only [midHeight]
  gcongr

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] in
/-- The manifold is the part of itself above a height of the collar. -/
private theorem exists_embedding_above (K : Canon.CollarPush 3 M) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b < 7 / 8) :
    ∃ G : C(M, M), IsEmbedding G ∧ range G = (K.collar '' {p | (p.2 : ℝ) < b})ᶜ := by
  classical
  let γ : ℝ → ℝ := fun t => max t (b + t * (1 - 8 * b / 7))
  have hγ : StrictMono γ := fun t u h => max_lt_max h (by nlinarith)
  have hγhi : ∀ t, 7 / 8 ≤ t → γ t = t := fun t ht => max_eq_left (by nlinarith)
  have hγ0 : γ 0 = b := by simp [γ, hb]
  have hγmem : ∀ t : Ico (0 : ℝ) 1, γ t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨t.2.1.trans (le_max_left _ _), max_lt t.2.2 (by nlinarith [t.2.1, t.2.2])⟩
  let up : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M := fun p =>
    K.collar (p.1, ⟨γ p.2, hγmem p.2⟩)
  let G : M → M := Function.extend K.collar up id
  have hG : ∀ p, G (K.collar p) = up p := fun p => K.isOpenEmbedding.injective.extend_apply _ _ p
  have hG' : ∀ z ∉ range K.collar, G z = z := fun z hz => Function.extend_apply' _ _ z hz
  have hγc : Continuous γ := by fun_prop
  have hB : IsClosed (K.collar '' {p | (p.2 : ℝ) ≤ 7 / 8}) := by
    have h := (TorusFamily.isCompact_collarBelow K (isClosed_univ)
      (show (7 / 8 : ℝ) < 1 by norm_num)).isClosed
    simpa using h
  have hhi : ∀ z ∉ K.collar '' {p | (p.2 : ℝ) ≤ 7 / 8}, G z = z := fun z hz => by
    by_cases hzK : z ∈ range K.collar
    · obtain ⟨p, rfl⟩ := hzK
      rw [hG]
      exact congrArg K.collar (Prod.ext rfl (Subtype.ext
        (hγhi _ (le_of_lt (not_le.1 fun h => hz ⟨p, h, rfl⟩)))))
    · exact hG' z hzK
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ range K.collar
    · obtain ⟨p, rfl⟩ := hz
      refine (K.isOpenEmbedding.continuousAt_iff).1 ?_
      rw [show G ∘ K.collar = up from funext hG]
      exact (K.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
        ((hγc.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))).continuousAt
    · exact continuousAt_id.congr (Filter.mem_of_superset (hB.isOpen_compl.mem_nhds
        fun h => hz (image_subset_range _ _ h)) fun w hw => (hhi w hw).symm)
  have hGi : Injective G := fun z w h => by
    by_cases hz : z ∈ range K.collar <;> by_cases hw : w ∈ range K.collar
    · obtain ⟨p, rfl⟩ := hz
      obtain ⟨q, rfl⟩ := hw
      rw [hG, hG] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (K.isOpenEmbedding.injective h)
      exact congrArg K.collar
        (Prod.ext h1 (Subtype.ext (hγ.injective (congrArg Subtype.val h2))))
    · obtain ⟨p, rfl⟩ := hz
      rw [hG, hG' w hw] at h
      exact absurd ⟨_, h⟩ hw
    · obtain ⟨q, rfl⟩ := hw
      rw [hG, hG' z hz] at h
      exact absurd ⟨_, h.symm⟩ hz
    · rwa [hG' z hz, hG' w hw] at h
  refine ⟨⟨G, hGc⟩, (hGc.isClosedEmbedding hGi).isEmbedding, ?_⟩
  show range G = _
  ext z
  constructor
  · rintro ⟨w, rfl⟩ ⟨q, hq, he⟩
    by_cases hw : w ∈ range K.collar
    · obtain ⟨p, rfl⟩ := hw
      rw [hG] at he
      obtain rfl := K.isOpenEmbedding.injective he
      exact absurd hq (not_lt.2 (hγ0.ge.trans (hγ.monotone p.2.2.1)))
    · rw [hG' w hw] at he
      exact hw ⟨q, he⟩
  · intro hz
    by_cases hzK : z ∈ range K.collar
    · obtain ⟨p, rfl⟩ := hzK
      have hp : b ≤ p.2 := not_lt.1 fun h => hz ⟨p, h, rfl⟩
      rcases le_or_gt (p.2 : ℝ) (7 / 8) with h | h
      · obtain ⟨t, ht, htp⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 7 / 8 by norm_num)
          hγc.continuousOn (show (p.2 : ℝ) ∈ Icc (γ 0) (γ (7 / 8)) by
            rw [hγ0, hγhi _ le_rfl]; exact ⟨hp, h⟩)
        refine ⟨K.collar (p.1, ⟨t, ht.1, ht.2.trans_lt (by norm_num)⟩), ?_⟩
        rw [hG]
        exact congrArg K.collar (Prod.ext rfl (Subtype.ext htp))
      · exact ⟨_, hhi _ fun ⟨q, hq, hqp⟩ =>
          h.not_ge (K.isOpenEmbedding.injective hqp ▸ hq)⟩
    · exact ⟨z, hG' z hzK⟩

/-- **Bands beside the boundary tori.** With an injective torus in the manifold there is a family
of bands, not empty if the boundary is not, whose pieces that meet the boundary have commutative
fundamental groups; and the manifold is homeomorphic to an open part of what the bands leave. -/
theorem exists_boundaryBands (hirr : Canon.IsIrreducible M)
    (hbd : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle))
    (j₀ : C((Circle × Circle), M)) (hj₀ : ∀ p, Injective (FundamentalGroup.map j₀ p)) :
    ∃ S : BandFamily M, (((𝓡∂ 3).boundary M).Nonempty → 0 < S.n) ∧
      (∀ x ∈ S.cut, (S.piece x ∩ (𝓡∂ 3).boundary M).Nonempty →
        ∀ (y : S.piece x) (a b : FundamentalGroup ↥(S.piece x) y), Commute a b) ∧
      ∃ φ : C(M, S.cut), IsOpenEmbedding φ := by
  classical
  have hinj := isPi1Injective_manifoldBoundary hirr hbd j₀ hj₀
  obtain ⟨K⟩ := (hirr.1).nonempty_collarPush
  have hBd := hirr.1.isClosedTopologicalManifold_boundary (m := 1)
  let Bd := Canon.manifoldBoundary 3 M
  have := hBd.compactSpace
  have : LocallyPathConnectedSpace Bd :=
    hBd.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : Finite (ConnectedComponents Bd) := finite_of_compact_of_discrete
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents Bd)
  choose b hb using fun q : Fin m => ConnectedComponents.surjective_coe (σ.symm q)
  have hθ : ∀ q, ∃ θ : C((Circle × Circle), Bd), IsEmbedding θ ∧ range θ = connectedComponent (b q)
      := fun q => by
    obtain ⟨e⟩ := hbd (b q) (b q).2
    let g : ↥(connectedComponent (b q)) ≃ₜ (Circle × Circle) :=
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image (b q).2).symm)).trans e
    refine ⟨⟨fun k => (g.symm k).1, by fun_prop⟩,
      IsEmbedding.subtypeVal.comp g.symm.isEmbedding, ?_⟩
    show range (Subtype.val ∘ g.symm) = _
    rw [g.symm.surjective.range_comp, Subtype.range_coe]
  choose θ hθe hθr using hθ
  have hθo : ∀ q, IsOpenEmbedding (θ q) := fun q =>
    ⟨hθe q, hθr q ▸ isOpen_connectedComponent⟩
  -- the topological collars
  let ht : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨midHeight t, le_of_lt (lt_trans (by norm_num)
    (midHeight_mem t).1), lt_trans (midHeight_mem t).2 (by norm_num)⟩
  let d : Fin m → (Circle × Circle) × ℝ → M := fun q p => K.collar (θ q p.1, ht p.2)
  have hd : ∀ q, IsOpenEmbedding (d q) := fun q =>
    K.isOpenEmbedding.comp ((hθo q).prodMap isOpenEmbedding_midHeight)
  have hdi : ∀ q, range (d q) ⊆ (𝓡∂ 3).interior M := fun q => range_subset_iff.2 fun p => by
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact fun h => absurd (K.eq_zero_of_mem _ h)
      (lt_trans (by norm_num) (midHeight_mem p.2).1).ne'
  obtain ⟨N, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ 3) M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.refl ℝ _)
  choose dN hdN using fun q p => (hκr.superset (hdi q ⟨p, rfl⟩) : d q p ∈ range κ)
  have hdNo : ∀ q, IsOpenEmbedding (dN q) := fun q =>
    IsOpenEmbedding.of_comp (dN q) hκo (by rw [show κ ∘ dN q = d q from funext (hdN q)]; exact hd q)
  choose Ψ e C hC hCd hΨC he hed heC he0 using fun q => exists_smooth_collar (hdNo q)
  choose ψ hψ hψC using fun q =>
    Canon.exists_homeomorph_extend hκo (Ψ q) (hC q) fun z hz => hΨC q hz
  have hCd' : ∀ q, κ '' C q ⊆ range (d q) := fun q => image_subset_iff.2 fun z hz => by
    obtain ⟨p, rfl⟩ := hCd q hz
    exact ⟨p, (hdN q p).symm⟩
  have hmid : ∀ q k, κ (e q (k, 0)) = ψ q (d q (k, 0)) := fun q k => by
    rw [he0, ← hdN, hψ]
  -- the middles are injective
  have hbdM : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  let ι : C(Bd, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hpush : ∀ (q) (t : Ico (0 : ℝ) 1),
      Continuous fun k : (Circle × Circle) => K.collar (θ q k, t) := fun q t =>
    K.isOpenEmbedding.continuous.comp ((θ q).continuous.prodMk continuous_const)
  have hdinj : ∀ q, Canon.IsPi1Injective (range fun k => d q (k, 0)) := fun q => by
    have hem : IsEmbedding fun k => d q (k, 0) :=
      (hd q).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
    refine Canon.isPi1Injective_range hem fun k l hl => Path.Homotopic.Quotient.eq.1
      ((Canon.fundamentalGroup_map_injective_iff ⟨_, hem.continuous⟩ k).1 ?_ _
        (Path.Homotopic.Quotient.eq.2 hl))
    refine Canon.fundamentalGroup_map_injective_of_homotopic
      (f := ι.comp (θ q)) ⟨{
        toFun := fun u => K.collar (θ q u.2, ⟨(u.1 : ℝ) * midHeight 0,
          mul_nonneg u.1.2.1 (le_of_lt (lt_trans (by norm_num) (midHeight_mem 0).1)),
          lt_of_le_of_lt (mul_le_of_le_one_left
            (le_of_lt (lt_trans (by norm_num) (midHeight_mem 0).1)) u.1.2.2)
            (lt_trans (midHeight_mem 0).2 (by norm_num))⟩)
        continuous_toFun := K.isOpenEmbedding.continuous.comp (by fun_prop)
        map_zero_left := fun u => by simpa [ι] using K.collar_zero (θ q u)
        map_one_left := fun u => by simp [d, ht] }⟩ ?_
    intro u v huv
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
    have hθi : Injective (FundamentalGroup.map (θ q) k) := by
      let g : (Circle × Circle) ≃ₜ ↥(connectedComponent (b q)) :=
        (hθe q).toHomeomorph.trans (Homeomorph.setCongr (hθr q))
      have hcl : IsClopen (connectedComponent (b q)) :=
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      intro u v huv
      refine (Canon.fundamentalGroup_map_bijective_of_homeomorph g k).1 ((
        Canon.bijective_map_val_of_connectedComponent_subset (L := connectedComponent (b q))
          (x := (g k).1) (g k).2 (hcl.connectedComponent_subset (g k).2)).1 ?_)
      let v' : C(↥(connectedComponent (b q)), Bd) := ⟨Subtype.val, continuous_subtype_val⟩
      let g' : C((Circle × Circle), ↥(connectedComponent (b q))) := g
      exact (Canon.fundamentalGroup_map_comp_apply v' g' k u).symm.trans
        (Eq.trans huv (Canon.fundamentalGroup_map_comp_apply v' g' k v))
    exact hθi (hinj _ huv)
  have hsep : Pairwise fun p q => Disjoint (range (d p)) (range (d q)) := fun p q hpq =>
    disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ => hpq <| σ.symm.injective <| by
      have h := congrArg Prod.fst (K.isOpenEmbedding.injective (hu.trans hv.symm))
      rw [← hb, ← hb, ← ConnectedComponents.coe_eq_coe'.2 (hθr p ▸ mem_range_self u.1),
        show θ p u.1 = θ q v.1 from h,
        ConnectedComponents.coe_eq_coe'.2 (hθr q ▸ mem_range_self v.1)]
  have hband : ∀ q, range (κ ∘ e q) ⊆ range (d q) := fun q =>
    (range_subset_iff.2 fun p => mem_image_of_mem κ (heC q ⟨p, rfl⟩)).trans (hCd' q)
  let S : BandFamily M :=
    { n := m
      band := fun q => κ ∘ e q
      isOpenEmbedding := fun q => hκo.comp (he q)
      isLocalDiffeomorphAt := fun q p => (hed q p).comp (K := 𝓡∂ 3) (P := M) (hκd _)
      pairwise_disjoint := fun p q hpq => (hsep hpq).mono (hband p) (hband q)
      range_subset_interior := fun q => (hband q).trans (hdi q)
      isPi1Injective := fun q => by
        rw [show (range fun k => (κ ∘ e q) (k, 0)) = ψ q '' range fun k => d q (k, 0) by
          rw [← range_comp]; exact congrArg range (funext (hmid q))]
        exact (hdinj q).image (ψ q) }
  obtain ⟨φ, hφ⟩ : ∃ φ : C(M, S.cut), IsOpenEmbedding φ := by
    -- the moves of the collars, as one homeomorphism
    have hψd : ∀ q z, z ∉ range (d q) → ψ q z = z := fun q z hz =>
      hψC q z fun h => hz (hCd' q h)
    have hψd' : ∀ q z, z ∈ range (d q) → ψ q z ∈ range (d q) := fun q z hz => by
      by_contra h
      exact h (((ψ q).injective (hψd q _ h)).symm ▸ hz)
    obtain ⟨Ψ, hΨ, -⟩ : ∃ Ψ : M ≃ₜ M, (∀ q ∈ Finset.univ, EqOn Ψ (ψ q) (range (d q))) ∧
        ∀ z, (∀ q ∈ Finset.univ, z ∉ range (d q)) → Ψ z = z := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => exact ⟨Homeomorph.refl M, by simp, fun z _ => rfl⟩
      | insert a t hat ih =>
        obtain ⟨Ψ, h1, h2⟩ := ih
        have hfix : ∀ z ∈ range (d a), Ψ z = z := fun z hz => h2 z fun q hq =>
          disjoint_left.1 (hsep fun h : a = q => hat (by rw [h]; exact hq)) hz
        refine ⟨Ψ.trans (ψ a), fun q hq z hz => ?_, fun z hz => ?_⟩
        · show ψ a (Ψ z) = ψ q z
          rcases Finset.mem_insert.1 hq with rfl | hq
          · rw [hfix z hz]
          · rw [h1 q hq hz, hψd a _ (disjoint_left.1
              (hsep fun h : q = a => hat (by rw [← h]; exact hq)) (hψd' q z hz))]
        · show ψ a (Ψ z) = z
          rw [h2 z fun q hq => hz q (Finset.mem_insert_of_mem hq),
            hψd a z (hz a (Finset.mem_insert_self _ _))]
    -- the middles as one space
    have hμ : ∀ p : Fin m × (Circle × Circle), κ (e p.1 (p.2, 0)) ∈ ⋃₀ S.tori := fun p =>
      mem_sUnion.2 ⟨S.torus p.1, ⟨p.1, rfl⟩, p.2, rfl⟩
    let μ : Fin m × (Circle × Circle) → ↥(⋃₀ S.tori) := fun p => ⟨_, hμ p⟩
    have hμc : Continuous μ := (continuous_prod_of_discrete_left.2 fun q =>
      (hκo.comp (he q)).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    have hμb : Bijective μ := by
      refine ⟨fun p p' h => ?_, fun ⟨z, hz⟩ => ?_⟩
      · have h' : κ (e p.1 (p.2, 0)) = κ (e p'.1 (p'.2, 0)) := congrArg Subtype.val h
        obtain ⟨a, u⟩ := p
        obtain ⟨a', u'⟩ := p'
        obtain rfl : a = a' := by_contra fun hne =>
          disjoint_left.1 (S.pairwise_disjoint hne) ⟨_, rfl⟩ ⟨_, h'.symm⟩
        exact Prod.ext rfl (congrArg Prod.fst ((he a).injective (hκo.injective h')) :)
      · obtain ⟨_, ⟨q, rfl⟩, k, hk⟩ := hz
        exact ⟨(q, k), Subtype.ext hk⟩
    let μ' : Fin m × (Circle × Circle) ≃ₜ ↥(⋃₀ S.tori) :=
      hμc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective μ hμb)
    -- the topological collar of the middles
    let cd : (Fin m × (Circle × Circle)) × ℝ → M := fun p => d p.1.1 (p.1.2, p.2)
    have hcd : IsOpenEmbedding cd := by
      refine .of_continuous_injective_isOpenMap ?_ (fun p p' h => ?_) fun W hW => ?_
      · exact (continuous_prod_of_discrete_left (α := Fin m)
          (f := fun p : Fin m × ((Circle × Circle) × ℝ) => d p.1 p.2)).2
            (fun q => (hd q).continuous) |>.comp (Homeomorph.prodAssoc _ _ _).continuous
      · obtain h1 : p.1.1 = p'.1.1 := by_contra fun hne =>
          disjoint_left.1 (hsep hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
        have h2 := (hd p.1.1).injective (h.trans (by rw [h1]))
        exact Prod.ext (Prod.ext h1 (congrArg Prod.fst h2 :)) (congrArg Prod.snd h2 :)
      · rw [show cd '' W = ⋃ q, d q '' ((fun u => ((q, u.1), u.2)) ⁻¹' W) by
          ext z
          simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists, cd]]
        exact isOpen_iUnion fun q => (hd q).isOpenMap _ (hW.preimage (by fun_prop))
    let c' : ↥(⋃₀ S.tori) × ℝ → M := fun p => Ψ (cd (μ'.symm p.1, p.2))
    have hc' : IsOpenEmbedding c' := Ψ.isOpenEmbedding.comp
      (hcd.comp (μ'.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
    have hc'0 : ∀ x, c' (x, 0) = x := fun x => by
      obtain ⟨p, rfl⟩ := μ'.surjective x
      show Ψ (cd (μ'.symm (μ' p), 0)) = κ (e p.1 (p.2, 0))
      rw [μ'.symm_apply_apply, hmid]
      exact hΨ p.1 (Finset.mem_univ _) (mem_range_self _)
    obtain ⟨c, hc, h0, -, hcut, -, -⟩ := S.exists_collar
    obtain ⟨Φ, hΦ⟩ := exists_homeomorph_collar S.isCompact_union hc hc' h0 hc'0
    rw [show (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = S.cut from hcut] at hΦ
    set A : Set M := (cd '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hAdef
    let H : M ≃ₜ M := Ψ.trans Φ
    have hHA : H '' A = S.cut := by
      rw [← hΦ]
      show (Φ ∘ Ψ) '' A = _
      rw [image_comp, hAdef, Ψ.image_compl, ← image_comp]
      congr 2
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(μ' p.1, p.2), hp, by simp [c']⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(μ'.symm p.1, p.2), hp, rfl⟩
    -- the part above the bands
    have hb1 := midHeight_mem 1
    obtain ⟨G, hG, hGr⟩ := exists_embedding_above K (b := midHeight 1) (by linarith [hb1.1])
      (by linarith [hb1.2])
    have hGA : ∀ z, G z ∈ A := fun z => by
      rintro ⟨p, hp, hpz⟩
      exact hGr.subset ⟨z, rfl⟩ ⟨(θ p.1.1 p.1.2, ht p.2), strictMono_midHeight hp.2, hpz⟩
    let G' : C(M, A) := ⟨fun z => ⟨G z, hGA z⟩, G.continuous.subtype_mk _⟩
    have hG' : IsOpenEmbedding G' := by
      refine ⟨hG.codRestrict _ hGA, ?_⟩
      have hL : IsClosed (K.collar '' {p | (p.2 : ℝ) ≤ midHeight 0}) := by
        have h := (TorusFamily.isCompact_collarBelow K isClosed_univ
          ((midHeight_mem 0).2.trans (show (3 / 4 : ℝ) < 1 by norm_num))).isClosed
        simpa using h
      convert hL.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
      ext ⟨z, hz⟩
      show (⟨z, hz⟩ : A) ∈ range G' ↔ z ∉ K.collar '' _
      constructor
      · rintro ⟨w, hw⟩ ⟨p, hp, rfl⟩
        exact hGr.subset ⟨w, rfl⟩ ⟨p, lt_of_le_of_lt hp (strictMono_midHeight zero_lt_one),
          (congrArg Subtype.val hw).symm⟩
      · intro hzL
        obtain ⟨w, hw⟩ : z ∈ range G := by
          rw [hGr]
          rintro ⟨p, hp, rfl⟩
          have hp0 : midHeight 0 < p.2 := not_le.1 fun h => hzL ⟨p, h, rfl⟩
          obtain ⟨t, ht', htp⟩ := intermediate_value_Ioo zero_le_one
            (show Continuous midHeight by unfold midHeight; fun_prop).continuousOn ⟨hp0, hp⟩
          obtain ⟨k, hk⟩ : p.1 ∈ range (θ (σ (ConnectedComponents.mk p.1))) := by
            rw [hθr]
            refine ConnectedComponents.coe_eq_coe'.1 ?_
            rw [hb, σ.symm_apply_apply]
          exact hz ⟨((_, k), t), ⟨by linarith [ht'.1], ht'.2⟩,
            congrArg K.collar (Prod.ext hk (Subtype.ext htp))⟩
        exact ⟨w, Subtype.ext hw⟩
    let Hc : A ≃ₜ S.cut := (H.image A).trans (Homeomorph.setCongr hHA)
    exact ⟨(Hc : C(A, S.cut)).comp G', Hc.isOpenEmbedding.comp hG'⟩
  refine ⟨S, fun ⟨y, hy⟩ => ?_, fun x hx ⟨b₀, hb₀P, hb₀⟩ => ?_, φ, hφ⟩
  · exact (σ (ConnectedComponents.mk (⟨y, hbdM.superset hy⟩ : Bd))).pos
  rw [← hbdM] at hb₀
  set q := σ (ConnectedComponents.mk (⟨b₀, hb₀⟩ : Bd)) with hq
  set P := S.piece x
  let A : Set Bd := connectedComponent (b q)
  have hA : IsClopen A := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hbA : (⟨b₀, hb₀⟩ : Bd) ∈ A := by
    refine ConnectedComponents.coe_eq_coe'.1 ?_
    rw [hb, hq, σ.symm_apply_apply]
  -- the moved open collar below the middle
  let L : Set M := K.collar '' {p | p.1 ∈ A ∧ (p.2 : ℝ) < midHeight 0}
  let L' : Set M := K.collar '' {p | p.1 ∈ A ∧ (p.2 : ℝ) ≤ midHeight 0}
  have hL : IsOpen L := K.isOpenEmbedding.isOpenMap _
    ((hA.isOpen.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hL' : IsClosed L' := (TorusFamily.isCompact_collarBelow K hA.isClosed
    (lt_trans (midHeight_mem 0).2 (by norm_num))).isClosed
  have hLL' : L ⊆ L' := image_mono fun _ hp => ⟨hp.1, le_of_lt hp.2⟩
  have hPL : P ⊆ ψ q '' L := by
    refine (S.isPreconnected_piece x).subset_left_of_subset_union ((ψ q).isOpenMap _ hL)
      ((ψ q).isClosedMap _ hL').isOpen_compl
      (disjoint_compl_right.mono_left (image_mono hLL'))
      (fun z hz => ?_) ⟨b₀, hb₀P, b₀, ?_, hψC q b₀ fun h => ?_⟩
    · by_cases hz' : z ∈ ψ q '' L'
      · obtain ⟨_, ⟨p, ⟨hp, hpt⟩, rfl⟩, rfl⟩ := hz'
        refine .inl ⟨_, ⟨p, ⟨hp, hpt.lt_of_ne fun h => ?_⟩, rfl⟩, rfl⟩
        obtain ⟨k, hk⟩ : p.1 ∈ range (θ q) := hθr q ▸ hp
        refine absurd (S.mem_cut_iff.1 (S.piece_subset x hz) q (k, 0) ?_) (by simp)
        show κ (e q (k, 0)) = _
        rw [hmid, show d q (k, 0) = K.collar p from
          congrArg K.collar (Prod.ext hk (Subtype.ext h.symm))]
      · exact .inr hz'
    · exact ⟨(⟨b₀, hb₀⟩, ⟨0, by simp⟩),
        ⟨hbA, lt_trans (by norm_num) (midHeight_mem 0).1⟩, K.collar_zero _⟩
    · obtain ⟨p, hp⟩ := hCd' q h
      have := hdi q ⟨p, hp⟩
      rw [← ModelWithCorners.compl_boundary, ← hbdM] at this
      exact this hb₀
  -- the piece is carried into the torus
  let kk : Bd × Ico (0 : ℝ) 1 ≃ₜ range K.collar := K.isOpenEmbedding.isEmbedding.toHomeomorph
  have hPc : ∀ z : P, ∃ p, p.1 ∈ A ∧ K.collar p = (ψ q).symm z := fun z => by
    obtain ⟨_, ⟨p, hp, rfl⟩, hpz⟩ := hPL z.2
    exact ⟨p, hp.1, by rw [← hpz, (ψ q).symm_apply_apply]⟩
  let col : C(P, Bd × Ico (0 : ℝ) 1) := ⟨fun z => kk.symm ⟨(ψ q).symm z,
    (hPc z).elim fun p hp => ⟨p, hp.2⟩⟩, by fun_prop⟩
  have hcol : ∀ z : P, K.collar (col z) = (ψ q).symm z := fun z =>
    congrArg Subtype.val (kk.apply_symm_apply _)
  have hcolA : ∀ z : P, (col z).1 ∈ range (θ q) := fun z => by
    obtain ⟨p, hp, hpz⟩ := hPc z
    rw [hθr, K.isOpenEmbedding.injective ((hcol z).trans hpz.symm)]
    exact hp
  let f : C(P, (Circle × Circle)) :=
      ⟨fun z => (hθe q).toHomeomorph.symm ⟨(col z).1, hcolA z⟩, by fun_prop⟩
  have hf : ∀ z, θ q (f z) = (col z).1 := fun z =>
    congrArg Subtype.val ((hθe q).toHomeomorph.apply_symm_apply _)
  let g : C((Circle × Circle), M) := ⟨fun k => ψ q (K.collar (θ q k, ⟨0, by simp⟩)),
    (ψ q).continuous.comp (hpush q _)⟩
  have hom : (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M)).Homotopic (g.comp f) := ⟨{
    toFun := fun u => ψ q (K.collar ((col u.2).1, ⟨(1 - (u.1 : ℝ)) * (col u.2).2,
      mul_nonneg (by linarith [u.1.2.2]) (col u.2).2.2.1,
      (mul_le_of_le_one_left (col u.2).2.2.1 (by linarith [u.1.2.1])).trans_lt (col u.2).2.2.2⟩))
    continuous_toFun := (ψ q).continuous.comp (K.isOpenEmbedding.continuous.comp (by fun_prop))
    map_zero_left := fun z => by simp [hcol]
    map_one_left := fun z => by simp [g, hf] }⟩
  intro y u v
  have hfi : Injective (FundamentalGroup.map f y) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := g)
      (Canon.fundamentalGroup_map_injective_of_homotopic hom (S.isPi1Injective_piece x y))
  refine hfi ?_
  rw [map_mul, map_mul]
  exact (FundamentalGroup.torusEquiv (f y).1 (f y).2).injective
    (by rw [map_mul, map_mul, mul_comm])

end NormalSurfaces.TorusUniqueness

end
