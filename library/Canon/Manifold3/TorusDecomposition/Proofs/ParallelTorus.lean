/-
Inner tori of atoroidal pieces are parallel to the boundary.
-/
import Canon.Bridge.Proofs.Knot.Menasco.TorusRegion
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.NormalSurfaces.TorusFamily.Peripheral
import Canon.Lemmas.Manifold3.Retract
import Canon.Manifold3.TorusDecomposition.Proofs.BorderedPiece
import Canon.Manifold3.TorusDecomposition.Proofs.EndsAvoided
import Canon.Manifold3.TorusDecomposition.Proofs.IndexTwo
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Mathlib.GroupTheory.IndexNormal

/-!
# Inner tori with the group of a boundary component

In a piece of a torus decomposition an inner torus whose group is carried by some path to a group
that commutes with that of a boundary component is parallel to a boundary component: in the
interior the torus and the pushed boundary tori bound a product, which the collar continues to
the boundary.  The other boundary components may be of any genus: they lie off the product.  If
the two groups are only commensurable, either the boundary group has index at
most two, and then they commute, or the first lies in the second. In particular atoroidal pieces
and pieces with a boundary group of finite index are geometrically atoroidal.

* `NormalSurfaces.TorusUniqueness.IsBorderedPiece.exists_isParallelBy_of_commute`,
  `NormalSurfaces.TorusUniqueness.exists_isParallelBy_of_commute`;
* `NormalSurfaces.TorusUniqueness.exists_torus_of_injective_map`;
* `NormalSurfaces.TorusUniqueness.IsBorderedPiece.isGeomAtoroidal`;
* `NormalSurfaces.TorusUniqueness.exists_isParallelBy_of_commensurable`;
* `NormalSurfaces.TorusUniqueness.isGeomAtoroidal_of_isAtoroidal`,
  `NormalSurfaces.TorusUniqueness.isGeomAtoroidal_of_isVirtuallyBoundary`.
-/

open Set Topology MulAction
open scoped unitInterval Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath toPath map fundamentalGroupMulEquivOfPath)

namespace NormalSurfaces.TorusUniqueness

/-- An injective continuous map of the torus into itself is surjective. -/
theorem surjective_of_injective_torus {g : Circle × Circle → Circle × Circle} (hg : Continuous g)
    (hi : Function.Injective g) : Function.Surjective g := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hM : Canon.IsTopologicalManifoldWithBoundary 2 (Circle × Circle) :=
    Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ Canon.manifoldInterior_torus
  have ho : IsOpen (range g) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, rfl⟩
    obtain ⟨e, he⟩ : p ∈ Canon.manifoldInterior 2 (Circle × Circle) :=
      Canon.manifoldInterior_torus ▸ mem_univ p
    have h := (hM.isOpen_image e.open_target (hg.comp_continuousOn e.continuousOn_symm)
      (hi.injOn.comp e.symm.injOn (mapsTo_univ _ _))).1
    refine Filter.mem_of_superset (h.mem_nhds ⟨e p, e.map_source he, ?_⟩)
      (by rintro _ ⟨q, -, rfl⟩; exact ⟨_, rfl⟩)
    exact congrArg g (e.left_inv he)
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hg).isClosed, ho⟩ (range_nonempty g))

/-- Two free abelian subgroups of rank two, each element of the first having a power in the
second, share a subgroup of finite index in the second. -/
theorem exists_le_inf_relIndex_ne_zero {G : Type*} [Group G] {A H : Subgroup G}
    (eA : A ≃* Multiplicative (ℤ × ℤ)) (eH : H ≃* Multiplicative (ℤ × ℤ))
    (hpow : ∀ g ∈ A, ∃ k : ℕ, k ≠ 0 ∧ g ^ k ∈ H) :
    ∃ K : Subgroup G, K ≤ A ∧ K ≤ H ∧ K.relIndex H ≠ 0 := by
  let e : ℤ × ℤ → A := fun v => eA.symm (Multiplicative.ofAdd v)
  obtain ⟨k, hk, hk'⟩ := hpow _ (e (1, 0)).2
  obtain ⟨l, hl, hl'⟩ := hpow _ (e (0, 1)).2
  let f : Multiplicative (ℤ × ℤ) →* G :=
    (A.subtype.comp eA.symm.toMonoidHom).comp (powMonoidHom (k * l))
  have hf : Function.Injective f := fun u v huv => by
    have h : u ^ (k * l) = v ^ (k * l) := eA.symm.injective (Subtype.ext huv)
    have h' : (k * l) • u.toAdd = (k * l) • v.toAdd := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (nsmul_right_injective (mul_ne_zero hk hl) h')
  have hfH : f.range ≤ H := by
    rintro _ ⟨u, rfl⟩
    have hu : u ^ (k * l) = (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ k) ^ (u.toAdd.1 * (l : ℤ)) *
        (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ l) ^ (u.toAdd.2 * (k : ℤ)) := by
      apply Multiplicative.toAdd.injective
      ext <;> simp <;> ring
    show (A.subtype.comp eA.symm.toMonoidHom) (u ^ (k * l)) ∈ H
    rw [hu]
    simp only [map_mul, map_zpow, map_pow]
    exact H.mul_mem (H.zpow_mem hk' _) (H.zpow_mem hl' _)
  exact ⟨f.range, by rintro _ ⟨u, rfl⟩; exact (eA.symm _).2, hfH,
    Subgroup.relIndex_ne_zero_of_mulEquiv_prod_int hfH (MonoidHom.ofInjective hf).symm eH⟩

/-- An element that commutes with a part of finite index of a normal free abelian subgroup of rank
two commutes with all of it. -/
theorem commute_of_normal {G : Type*} [Group G] {K H : Subgroup G} [H.Normal]
    (eH : H ≃* Multiplicative (ℤ × ℤ)) (hK : K.relIndex H ≠ 0) {g : G}
    (hg : ∀ h ∈ K, Commute g h) {h : G} (hh : h ∈ H) : Commute g h := by
  obtain ⟨n, hn, -, hnK, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hK hh
  have h1 : (⟨g * h * g⁻¹, Subgroup.Normal.conj_mem ‹_› h hh g⟩ : H) ^ n = (⟨h, hh⟩ : H) ^ n := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
    show (g * h * g⁻¹) ^ n = h ^ n
    rw [conj_pow, (hg _ hnK).eq, mul_inv_cancel_right]
  have h2 := congrArg Multiplicative.toAdd (congrArg eH h1)
  simp only [map_pow, toAdd_pow] at h2
  have h3 := congrArg Subtype.val (eH.injective (Multiplicative.toAdd.injective
    (nsmul_right_injective hn.ne' h2)))
  exact mul_inv_eq_iff_eq_mul.1 h3

variable {X : Type} [TopologicalSpace X]

/-- The class of a loop that fixes a piece is carried by a path to the piece into the classes of
loops of the set. -/
theorem exists_loop_of_mem_stabilizer {W : Set X} {x₀ y : X} (hy : y ∈ W) (q : Path x₀ y)
    {g : FundamentalGroup X x₀}
    (hg : g ∈ stabilizer (FundamentalGroup X x₀) (Canon.Piece.of hy (qmk q))) :
    ∃ η : Path y y, (∀ t, η t ∈ W) ∧ fundamentalGroupMulEquivOfPath q g = fromPath (qmk η) := by
  have hg' : g • Canon.Piece.of hy (qmk q) = Canon.Piece.of hy (qmk q) := hg
  rw [Canon.Piece.smul_of] at hg'
  obtain ⟨η, hη, h⟩ := Canon.Piece.of_eq_of_iff.1 hg'
  refine ⟨η, hη, ?_⟩
  rw [show g⁻¹.toPath = g.toPath.symm from rfl] at h
  have h2 : g.toPath.trans (qmk q) = (qmk q).trans (qmk η) := by
    conv_lhs => rw [h]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, h2,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- An embedded product that ends at a height of a collar of the boundary and misses the collar
below it goes on along the collar to the boundary. -/
theorem exists_product_continued [T2Space X] (K : Canon.CollarPush 3 X) {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {f : Y × I → X} (hf : IsEmbedding f)
    {k : Y → Canon.manifoldBoundary 3 X} (hk : Continuous k) (hki : Function.Injective k) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hkf : ∀ p, f (p, 1) = K.collar (k p, ⟨ε, hε.le, hε1⟩))
    (hoff : ∀ z (b : Canon.manifoldBoundary 3 X) (r : Ico (0 : ℝ) 1), (r : ℝ) < ε →
      f z ≠ K.collar (b, r)) :
    ∃ Φ : Y × I → X, IsEmbedding Φ ∧ (∀ p, Φ (p, 0) = f (p, 0)) ∧ ∀ p, Φ (p, 1) = k p := by
  let Φ : Y × I → X := fun z =>
    if (z.2 : ℝ) ≤ 1 / 2 then f (z.1, projIcc 0 1 zero_le_one (2 * (z.2 : ℝ)))
    else K.collar (k z.1, ⟨max 0 ((2 - 2 * (z.2 : ℝ)) * ε) ⊓ ε, le_inf (le_max_left _ _) hε.le,
      inf_le_right.trans_lt hε1⟩)
  have hup : ∀ z : Y × I, 1 / 2 ≤ (z.2 : ℝ) →
      max 0 ((2 - 2 * (z.2 : ℝ)) * ε) ⊓ ε = (2 - 2 * (z.2 : ℝ)) * ε := fun z hz => by
    rw [max_eq_right (mul_nonneg (by linarith [z.2.2.2]) hε.le)]
    exact inf_eq_left.2 (mul_le_of_le_one_left hε.le (by linarith))
  have hΦc : Continuous Φ := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) fun z hz => ?_
    · exact hf.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))
    · exact K.isOpenEmbedding.continuous.comp ((hk.comp continuous_fst).prodMk
        ((by fun_prop : Continuous _).subtype_mk _))
    · rw [show projIcc 0 1 zero_le_one (2 * (z.2 : ℝ)) = 1 from
        projIcc_of_right_le _ (by rw [hz]; norm_num), hkf]
      refine congrArg K.collar (Prod.ext rfl (Subtype.ext ?_))
      show ε = max 0 ((2 - 2 * (z.2 : ℝ)) * ε) ⊓ ε
      rw [hup z hz.ge, hz]
      ring
  have hmix : ∀ z z' : Y × I, (z.2 : ℝ) ≤ 1 / 2 → ¬ (z'.2 : ℝ) ≤ 1 / 2 → Φ z ≠ Φ z' :=
    fun z z' hz hz' h => by
      simp only [Φ, if_pos hz, if_neg hz'] at h
      refine hoff _ _ _ ?_ h
      show max 0 ((2 - 2 * (z'.2 : ℝ)) * ε) ⊓ ε < ε
      rw [hup z' (not_le.1 hz').le]
      exact mul_lt_of_lt_one_left hε (by linarith [not_le.1 hz'])
  have hΦi : Function.Injective Φ := fun z z' h => by
    by_cases hz : (z.2 : ℝ) ≤ 1 / 2 <;> by_cases hz' : (z'.2 : ℝ) ≤ 1 / 2
    · simp only [Φ, if_pos hz, if_pos hz'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
      refine Prod.ext h1 (Subtype.ext ?_)
      have h3 := congrArg Subtype.val h2
      rw [projIcc_of_mem _ ⟨by linarith [z.2.2.1], by linarith⟩,
        projIcc_of_mem _ ⟨by linarith [z'.2.2.1], by linarith⟩] at h3
      linarith [show 2 * (z.2 : ℝ) = 2 * z'.2 from h3]
    · exact absurd h (hmix z z' hz hz')
    · exact absurd h.symm (hmix z' z hz' hz)
    · simp only [Φ, if_neg hz, if_neg hz'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.isOpenEmbedding.injective h)
      refine Prod.ext (hki h1) (Subtype.ext ?_)
      have h3 := congrArg Subtype.val h2
      simp only [hup z (not_le.1 hz).le, hup z' (not_le.1 hz').le] at h3
      linarith [mul_right_cancel₀ hε.ne' h3]
  refine ⟨Φ, (hΦc.isClosedEmbedding hΦi).isEmbedding, fun p => by simp [Φ], fun p => ?_⟩
  simp only [Φ, Icc.coe_one, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
  rw [show (⟨max 0 ((2 - 2 * (1 : ℝ)) * ε) ⊓ ε, _⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩ from
    Subtype.ext (by norm_num [hε.le]), K.collar_zero]

/-- An inner torus is a two-sided π₁-injective torus of the interior. -/
theorem IsInnerTorus.exists_twoSidedCut {F : Set X} (hF : IsInnerTorus F) :
    ∃ C : Canon.TwoSidedCut (Canon.manifoldInterior 3 X),
      Nonempty (Circle × Circle ≃ₜ C.surface) ∧ C.surface = Subtype.val ⁻¹' F ∧
        Canon.IsPi1Injective C.surface := by
  obtain ⟨⟨c, hc, hcint, hcF⟩, hFi⟩ := hF
  set M := Canon.manifoldInterior 3 X
  have hv : IsOpenEmbedding (Subtype.val : M → X) :=
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hFM : F ⊆ M := hcF ▸ range_subset_iff.2 fun p => hcint ⟨(p, 0), rfl⟩
  let cM : (Circle × Circle) × ℝ → M := fun p => ⟨c p, hcint ⟨p, rfl⟩⟩
  have hcM : IsOpenEmbedding cM := .of_comp _ hv hc
  set S : Set M := Subtype.val ⁻¹' F
  have hS : range (fun p => cM (p, 0)) = S := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact hcF.subset ⟨p, rfl⟩
    · intro hy
      obtain ⟨p, hp⟩ := hcF.symm.subset hy
      exact ⟨p, Subtype.ext hp⟩
  let eS : Circle × Circle ≃ₜ S :=
    (hcM.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hS)
  let C : Canon.TwoSidedCut M :=
    { surface := S
      collar := fun p => cM (eS.symm p.1, p.2)
      isCompact := hS ▸ isCompact_range (hcM.continuous.comp (by fun_prop))
      isOpenEmbedding := hcM.comp (eS.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
      collar_zero := fun s => congrArg Subtype.val (eS.apply_symm_apply s) }
  let κ : C(S, F) := ⟨fun s => ⟨(s : M), s.2⟩, by fun_prop⟩
  let κ' : C(F, S) := ⟨fun y => ⟨⟨y, hFM y.2⟩, y.2⟩, by fun_prop⟩
  have hCi : Canon.IsPi1Injective C.surface := fun s =>
    Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(M, X))) <| by
      intro u v huv
      have hκ : Function.Injective (map κ s) :=
        Canon.fundamentalGroup_map_injective_of_comp (g := κ')
          (Canon.fundamentalGroup_map_id_injective s)
      refine hκ (hFi (κ s) ?_)
      rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
      exact huv
  exact ⟨C, ⟨eS⟩, rfl, hCi⟩

/-- A pushed boundary torus is π₁-injective in the interior. -/
theorem isPi1Injective_pushed [T2Space X]
    {ψ : C(X, Canon.manifoldInterior 3 X)}
    (hpush : (ContinuousMap.id X).Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldInterior 3 X, X)).comp ψ))
    {B : Set (Canon.manifoldBoundary 3 X)} (hB : IsClopen B)
    (hinj : ∀ b ∈ B, Function.Injective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) b))
    {D : Canon.TwoSidedCut (Canon.manifoldInterior 3 X)} (eD : B ≃ₜ D.surface)
    (hpt : ∀ d : D.surface, (d : Canon.manifoldInterior 3 X) = ψ (eD.symm d).1.1) :
    Canon.IsPi1Injective D.surface := fun d => by
  let Bd := Canon.manifoldBoundary 3 X
  let ι₀ : C(Bd, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let vM : C(Canon.manifoldInterior 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(D.surface, Bd) := ⟨fun z => (eD.symm z).1, by fun_prop⟩
  let vB : C(B, Bd) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : Function.Injective (map j d) := by
    intro u v huv
    refine (Canon.fundamentalGroup_map_bijective_of_homeomorph eD.symm d).1 ?_
    have hcl : connectedComponent (eD.symm d).1 ⊆ B :=
      hB.connectedComponent_subset (eD.symm d).2
    refine (Canon.bijective_map_val_of_connectedComponent_subset
      (eD.symm d).2 hcl).1 ?_
    let eC : C(D.surface, B) := eD.symm
    exact ((Canon.fundamentalGroup_map_comp_apply vB eC d u).symm.trans huv).trans
      (Canon.fundamentalGroup_map_comp_apply vB eC d v)
  have h1 : Function.Injective (map (ι₀.comp j) d) := fun u v huv => hj (hinj (j d)
    (eD.symm d).2
    (by rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
        exact huv))
  refine Canon.fundamentalGroup_map_injective_of_comp (g := vM)
    (Canon.fundamentalGroup_map_injective_of_homotopic ?_ h1)
  obtain ⟨H⟩ := hpush
  refine ⟨(H.compContinuousMap (ι₀.comp j)).cast (by ext z; rfl) ?_⟩
  ext z
  exact congrArg Subtype.val (hpt z).symm

/-- The interior outside the collar pushed boundary is the image of the push. -/
theorem compl_iUnion_below [CompactSpace X] (K : Canon.CollarPush 3 X) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2) {ψ : C(X, Canon.manifoldInterior 3 X)}
    (hψv : ∀ y, (ψ y : X) = K.push ε y) :
    (⋃ q : ConnectedComponents (Canon.manifoldBoundary 3 X), Subtype.val ⁻¹'
      (K.collar '' {p | p.1 ∈ ConnectedComponents.mk ⁻¹' {q} ∧ (p.2 : ℝ) < ε}) :
        Set (Canon.manifoldInterior 3 X))ᶜ = range ψ := by
  ext y
  have : y ∈ range ψ ↔ (y : X) ∈ range (K.push ε) :=
    ⟨fun ⟨z, hz⟩ => ⟨z, (hψv z).symm.trans (congrArg Subtype.val hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, Subtype.ext ((hψv z).trans hz)⟩⟩
  rw [this, NormalSurfaces.TorusFamily.range_push K hε hε', mem_compl_iff,
    mem_compl_iff, not_iff_not, mem_iUnion]
  constructor
  · rintro ⟨q, p, hp, hpy⟩
    exact ⟨p, hp.2, hpy⟩
  · rintro ⟨p, hp, hpy⟩
    exact ⟨ConnectedComponents.mk p.1, p, ⟨rfl, hp⟩, hpy⟩

/-- Pushed into the interior, two groups that commute in the space stay commuting: pieces over
the torus and over the pushed boundary component have commuting stabilisers. -/
theorem exists_pieces_commute (K : Canon.CollarPush 3 X) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    {ψ : C(X, Canon.manifoldInterior 3 X)} (hψv : ∀ y, (ψ y : X) = K.push ε y) {F : Set X}
    (x : F) (hFM : F ⊆ Canon.manifoldInterior 3 X) {S : Set (Canon.manifoldInterior 3 X)}
    (hS : S = Subtype.val ⁻¹' F) {a : Canon.manifoldBoundary 3 X}
    {B : Set (Canon.manifoldBoundary 3 X)} (haB : a ∈ B) {D : Set (Canon.manifoldInterior 3 X)}
    (eD : B ≃ₜ D) (heD : ∀ b : B, (eD b : Canon.manifoldInterior 3 X) = ψ b.1.1)
    (w : Path (x : X) a)
    (hcomm : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range,
      ∀ h ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 X, X)) a).range,
      Commute (fundamentalGroupMulEquivOfPath w g) h) :
    ∃ (e : Canon.Piece (ψ x) S) (b : Canon.Piece (ψ x) D),
      ∀ g ∈ stabilizer (FundamentalGroup _ (ψ x)) e,
        ∀ h ∈ stabilizer (FundamentalGroup _ (ψ x)) b, Commute g h := by
  let M : Set X := Canon.manifoldInterior 3 X
  let ι₀ : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let vM : C(M, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hGm : ∀ z : I × M, K.push ((z.1 : ℝ) * ε) z.2 ∈ M := fun z => by
    rcases z.1.2.1.lt_or_eq with h | h
    · exact not_not.1 (K.push_notMem_boundary (mul_pos h hε)
        ((mul_le_of_le_one_left hε.le z.1.2.2).trans (by linarith)) _)
    · rw [← h, zero_mul, K.push_zero]; exact z.2.2
  let G : (ContinuousMap.id M).Homotopy (ψ.comp vM) :=
    { toFun := fun z => ⟨K.push ((z.1 : ℝ) * ε) z.2, hGm z⟩
      continuous_toFun := (K.continuous_push.comp (by fun_prop : Continuous
        fun z : I × M => (((z.1 : ℝ) * ε), (z.2 : X)))).subtype_mk hGm
      map_zero_left := fun z => Subtype.ext (by simp [K.push_zero])
      map_one_left := fun z => Subtype.ext (by simp [vM, hψv]) }
  let xM : M := ⟨x, hFM x.2⟩
  let hp : Path xM (ψ (x : X)) := G.evalAt xM
  have hxS : xM ∈ S := hS.ge x.2
  have haD : ψ (a : X) ∈ D := heD ⟨a, haB⟩ ▸ (eD ⟨a, haB⟩).2
  let r : Path (ψ (x : X)) (ψ (a : X)) := w.map ψ.continuous
  have hpt : ∀ d : D, (d : M) = ψ (eD.symm d).1.1 := fun d => by
    rw [← heD, eD.apply_symm_apply]
  refine ⟨Canon.Piece.of hxS (qmk hp.symm), Canon.Piece.of haD (qmk r), fun g hg h hh => ?_⟩
  obtain ⟨η, hη, hgη⟩ := exists_loop_of_mem_stabilizer hxS hp.symm hg
  let η' : Path x x :=
    { toFun := fun t => ⟨(η t : X), hS.subset (hη t)⟩
      continuous_toFun := (continuous_subtype_val.comp η.continuous).subtype_mk _
      source' := Subtype.ext (show (η 0 : X) = x from congrArg Subtype.val η.source)
      target' := Subtype.ext (show (η 1 : X) = x from congrArg Subtype.val η.target) }
  obtain ⟨θ, hθ, hhθ⟩ := exists_loop_of_mem_stabilizer haD r hh
  let θ' : Path a a :=
    { toFun := fun t => (eD.symm ⟨θ t, hθ t⟩).1
      continuous_toFun := continuous_subtype_val.comp
        (eD.symm.continuous.comp (θ.continuous.subtype_mk _))
      source' := by
        rw [show (⟨θ 0, hθ 0⟩ : D) = eD ⟨a, haB⟩ from
          Subtype.ext (θ.source.trans (heD ⟨a, haB⟩).symm), Homeomorph.symm_apply_apply]
      target' := by
        rw [show (⟨θ 1, hθ 1⟩ : D) = eD ⟨a, haB⟩ from
          Subtype.ext (θ.target.trans (heD ⟨a, haB⟩).symm), Homeomorph.symm_apply_apply] }
  let l : FundamentalGroup X (x : X) :=
    map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x (fromPath (qmk η'))
  let m : FundamentalGroup X (a : X) := map ι₀ a (fromPath (qmk θ'))
  have hl : g = map ψ (x : X) l := by
    apply (fundamentalGroupMulEquivOfPath hp.symm).injective
    have h1 := FundamentalGroup.map_eq_mulEquivOfPath_evalAt G xM (fromPath (qmk η))
    have h2 : map ψ (x : X) l = map (ψ.comp vM) xM (fromPath (qmk η)) :=
      congrArg (fun p => fromPath (qmk p)) (Path.ext rfl)
    have h3 : map (ContinuousMap.id M) xM (fromPath (qmk η)) = fromPath (qmk η) :=
      congrArg (fun p => fromPath (qmk p)) (Path.ext rfl)
    rw [hgη, h2, h1, h3]
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply hp _).symm
  have hm : h = map ψ (x : X) ((fundamentalGroupMulEquivOfPath w).symm m) := by
    apply (fundamentalGroupMulEquivOfPath r).injective
    rw [hhθ, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, MulEquiv.apply_symm_apply]
    refine congrArg (fun p => fromPath (qmk p)) (Path.ext (funext fun t => ?_))
    exact hpt ⟨θ t, hθ t⟩
  rw [hl, hm]
  refine Commute.map ?_ (map ψ (x : X))
  have h := hcomm l ⟨_, rfl⟩ m ⟨_, rfl⟩
  simpa using h.map (fundamentalGroupMulEquivOfPath w).symm.toMonoidHom

/-- An embedded product from a torus to a height of the collar over a component of the boundary,
with nothing below that height, is a parallelism to that component. -/
theorem exists_isParallelBy_of_product [T2Space X]
    (K : Canon.CollarPush 3 X) {F : Set X} {f : (Circle × Circle) × I → X} (hf : IsEmbedding f)
    (hf0 : range (fun p => f (p, 0)) = F) {k : Circle × Circle → Canon.manifoldBoundary 3 X}
    (hk : Continuous k) {a : Canon.manifoldBoundary 3 X} (hka : ∀ p, k p ∈ connectedComponent a)
    (φ₀ : connectedComponentIn (Canon.manifoldBoundary 3 X) a ≃ₜ Circle × Circle)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hkf : ∀ p, f (p, 1) = K.collar (k p, ⟨ε, hε.le, hε1⟩))
    (hoff : ∀ z (b : Canon.manifoldBoundary 3 X) (r : Ico (0 : ℝ) 1), (r : ℝ) < ε →
      f z ≠ K.collar (b, r)) :
    ∃ W, IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W := by
  have hki : Function.Injective k := fun p p' h => congrArg Prod.fst (hf.injective
    ((hkf p).trans ((congrArg (fun b => K.collar (b, _)) h).trans (hkf p').symm)))
  let φ : connectedComponent a ≃ₜ Circle × Circle :=
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image a.2).symm)).trans φ₀
  have hkB : range k = connectedComponent a := by
    refine Subset.antisymm (range_subset_iff.2 hka) fun b hb => ?_
    obtain ⟨p, hp⟩ := surjective_of_injective_torus (g := fun p => φ ⟨k p, hka p⟩)
      (φ.continuous.comp (hk.subtype_mk _))
      (fun p p' h => hki (show k p = k p' from
        congrArg Subtype.val (φ.injective h))) (φ ⟨b, hb⟩)
    exact ⟨p, congrArg Subtype.val (φ.injective hp)⟩
  obtain ⟨Φ, hΦ, h0, h1⟩ := exists_product_continued K hf hk hki hε hε1 hkf hoff
  refine ⟨range Φ, Φ, hΦ, rfl, by simpa only [h0] using hf0, ?_⟩
  simp only [h1]
  rw [range_comp' Subtype.val k, hkB, connectedComponentIn_eq_image a.2]

/-- **An inner torus whose group commutes with a boundary group is parallel to the boundary.** -/
theorem IsBorderedPiece.exists_isParallelBy_of_commute (hX : IsBorderedPiece X) {F : Set X}
    (hF : IsInnerTorus F) (x : F) (a : Canon.manifoldBoundary 3 X)
    (τ : connectedComponentIn (Canon.manifoldBoundary 3 X) a ≃ₜ Circle × Circle)
    (hinj : Function.Injective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) a))
    (w : Path (x : X) a)
    (hcomm : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range,
      ∀ h ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 X, X)) a).range,
      Commute (fundamentalGroupMulEquivOfPath w g) h) :
    ∃ W, IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W := by
  classical
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isIrreducible.1
  have := hM.t2Space
  have := hM.secondCountable
  have hF' := hF
  obtain ⟨⟨c, hc, hcint, hcF⟩, -⟩ := hF
  -- the interior
  set M := Canon.manifoldInterior 3 X
  obtain ⟨cs⟩ := NormalSurfaces.TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := cs
  have hv : IsOpenEmbedding (Subtype.val : M → X) :=
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hFM : F ⊆ M := hcF ▸ range_subset_iff.2 fun p => hcint ⟨(p, 0), rfl⟩
  have : Nonempty M := ⟨⟨x, hFM x.2⟩⟩
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1
    ⟨⟨x, hFM x.2⟩, hM.isPreconnected_manifoldInterior⟩
  -- the torus in the interior
  obtain ⟨C, ⟨eS⟩, hCS, hCi⟩ := hF'.exists_twoSidedCut
  -- the pushed boundary tori
  obtain ⟨K⟩ := hM.nonempty_collarPush
  have hFc : IsCompact F := hcF ▸ isCompact_range (hc.continuous.comp (by fun_prop))
  obtain ⟨ε, hε, hε', hlow⟩ := NormalSurfaces.TorusFamily.exists_height_lt K hFc hFM
  obtain ⟨ψ, hψ, hψv, hpush⟩ :=
    NormalSurfaces.TorusFamily.exists_pushIn K hε (by linarith)
  let Bd := Canon.manifoldBoundary 3 X
  have hbd := hM.isClosedTopologicalManifold_boundary (m := 1)
  have := hbd.compactSpace
  have : LocallyPathConnectedSpace Bd :=
    hbd.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : Finite (ConnectedComponents Bd) := finite_of_compact_of_discrete
  let ι₀ : C(Bd, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let vM : C(M, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let B : ConnectedComponents Bd → Set Bd := fun q => ConnectedComponents.mk ⁻¹' {q}
  have hB : ∀ q, IsClopen (B q) := fun q =>
    (isClopen_discrete {q}).preimage ConnectedComponents.continuous_coe
  choose D eD heD hDlt hDle using fun q =>
    NormalSurfaces.TorusFamily.exists_endCut K hε hε' hψ hψv (hB q)
  have hpt : ∀ q (d : (D q).surface),
      (d : M) = ψ ((eD q).symm d).1.1 := fun q d => by
    rw [← heD, (eD q).apply_symm_apply]
  have hBc : ∀ b : Bd, B (ConnectedComponents.mk b) = connectedComponent b := fun b =>
    connectedComponents_preimage_singleton
  set q₀ := ConnectedComponents.mk a
  have hcomp : ∀ b : Bd, Nonempty ((D (ConnectedComponents.mk b)).surface ≃ₜ
      connectedComponentIn Bd b) := fun b =>
    ⟨(eD _).symm.trans ((Homeomorph.setCongr (hBc b)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image b.2).symm)))⟩
  have hD₀ : Nonempty ((D q₀).surface ≃ₜ Circle × Circle) :=
    let ⟨e⟩ := hcomp a
    ⟨e.trans τ⟩
  have hDi : Canon.IsPi1Injective (D q₀).surface :=
    isPi1Injective_pushed hpush (hB q₀) (fun b hb => by
      rw [hBc a, ← pathComponent_eq_connectedComponent] at hb
      exact FundamentalGroup.map_injective_of_path _ hb.somePath hinj) (eD q₀) (hpt q₀)
  have hconn : ∀ q, PreconnectedSpace (D q).surface := fun q => by
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe q
    have : PreconnectedSpace (connectedComponentIn Bd (b : X)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    obtain ⟨e⟩ := hcomp b
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have hDne : ∀ q, Nonempty (D q).surface := fun q => by
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe q
    exact ⟨eD _ ⟨b, rfl⟩⟩
  have hDs : ∀ q, Canon.manifoldInterior 2 (D q).surface = univ := fun q => by
    have hBd : Canon.manifoldInterior 2 (B q) = univ := eq_univ_of_forall fun y => not_not.1
      fun hy => ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2)
        (hB q).isOpen.isOpenEmbedding_subtypeVal y).2 hy)
          ((hM.manifoldInterior_boundary_eq_univ (m := 1)).symm ▸ mem_univ _)
    have h := Canon.image_manifoldInterior (n := 2) (eD q)
    rw [hBd, image_univ, (eD q).range_coe] at h
    exact h.symm
  obtain ⟨j₀, hj₀, hj₀b, -⟩ := hX.exists_torus
  have hsph : ∀ q, IsEmpty ((D q).surface ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun q => by
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨e⟩ := hcomp b
    exact ⟨fun f => (isEmpty_sphere_component hX.isIrreducible hX.isOrientableManifold τ b).false
      (e.symm.trans f)⟩
  have hbelow : ∀ q, IsClosed ((D q).collar '' (univ ×ˢ Iic 0)) := fun q => by
    rw [hDle]
    exact (NormalSurfaces.TorusFamily.isCompact_collarBelow K (hB q).isClosed
      (by linarith)).isClosed.preimage continuous_subtype_val
  have hCD : ∀ q, Disjoint C.surface ((D q).collar '' (univ ×ˢ Iic 0)) := fun q => by
    rw [hDle]
    refine disjoint_left.2 fun y hy ⟨p, ⟨_, hp⟩, hpy⟩ => ?_
    exact (hlow p (hpy ▸ (hCS.subset hy))).not_ge hp
  have hDD : Pairwise fun i j => Disjoint ((D i).collar '' (univ ×ˢ Iic 0))
      ((D j).collar '' (univ ×ˢ Iic 0)) := fun i j hij => by
    show Disjoint _ _
    rw [hDle, hDle]
    refine disjoint_left.2 fun y ⟨p, ⟨hp, _⟩, hpy⟩ ⟨p', ⟨hp', _⟩, hp'y⟩ => hij ?_
    obtain rfl := K.isOpenEmbedding.injective (hpy.trans hp'y.symm)
    exact hp.symm.trans hp'
  have hends : (⋃ q, (D q).collar '' (univ ×ˢ Iio 0))ᶜ = range ψ := by
    simp only [hDlt]
    exact compl_iUnion_below K hε.le (by linarith) hψv
  -- the groups commute
  obtain ⟨pF, pB, hpair⟩ := exists_pieces_commute K hε hε' hψv x hFM hCS (a := a)
    (show a ∈ B q₀ from rfl) (eD q₀) (heD q₀) w hcomm
  obtain ⟨U, hU, hfr, hpre, hne, hsub, hUi, hloop⟩ := C.exists_flatSide_of_commute
    (NormalSurfaces.TorusFamily.subsingleton_piTwo_manifoldInterior
      (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
        hX.boundary_nonempty) K)
    ⟨eS.symm⟩ hCi (fun _ : Unit => D q₀) (fun _ => hD₀) (fun _ => hDi) (fun _ => hbelow q₀)
    (fun _ => hCD q₀) (fun u v h => absurd (Subsingleton.elim u v) h) (i := ()) hpair
  have hor : Canon.IsOrientableManifold 3 M := hX.isOrientableManifold.of_isOpenEmbedding hv
  have hcpt : IsCompact (⋃ q, (D q).collar '' (univ ×ˢ Iio 0))ᶜ :=
    hends ▸ isCompact_range ψ.continuous
  have havoid := C.closure_subset_compl_ends_of_flatSide hor ⟨eS.symm⟩ D (i := q₀) hD₀ hDs hconn
    hsph hDne hbelow hCD hDD hcpt hU hfr hpre hne
    (disjoint_left.2 fun y hy hy' => hsub hy (mem_iUnion_of_mem () hy')) hUi hloop
  obtain ⟨f, hf, hf0, hf1, hfU⟩ := C.exists_product_of_flatSide hor
    hX.isIrreducible.isIrreducible_manifoldInterior ⟨eS.symm⟩ hCi (D q₀) hD₀ hDi
    ((hCD q₀).mono_right (show (D q₀).surface ⊆ (D q₀).collar '' (univ ×ˢ Iic 0) from fun y hy =>
      ⟨(⟨y, hy⟩, 0), ⟨trivial, self_mem_Iic⟩, (D q₀).collar_zero _⟩))
    hU hfr hpre hne (hcpt.of_isClosed_subset isClosed_closure havoid) hUi hloop
  have hfends : ∀ p, f p ∈ (⋃ q, (D q).collar '' (univ ×ˢ Iio 0))ᶜ := fun p => havoid (hfU p)
  -- the product continued along the collar
  let k : Circle × Circle → Bd := fun p => ((eD q₀).symm ⟨_, hf1 (eS p)⟩).1
  refine exists_isParallelBy_of_product K (f := fun z => (f (eS z.1, z.2) : X))
    (IsEmbedding.subtypeVal.comp (hf.comp (eS.isEmbedding.prodMap IsEmbedding.id))) ?_
    (k := k) (continuous_subtype_val.comp ((eD q₀).symm.continuous.comp
      ((f.continuous.comp (eS.continuous.prodMk continuous_const)).subtype_mk _)))
    (fun p => hBc a ▸ ((eD q₀).symm ⟨_, hf1 (eS p)⟩).2) τ hε (by linarith)
    (fun p => (congrArg Subtype.val (hpt q₀ ⟨_, hf1 (eS p)⟩)).trans
      ((hψv _).trans (K.push_boundary hε.le (by linarith) (k p))))
    fun z b r hr he => hfends (eS z.1, z.2) (mem_iUnion.2
      ⟨ConnectedComponents.mk b, by rw [hDlt]; exact ⟨(b, r), ⟨rfl, hr⟩, he.symm⟩⟩)
  simp only [hf0]
  ext y
  refine ⟨?_, fun hy => ⟨eS.symm ⟨⟨y, hFM hy⟩, hCS.ge hy⟩, by simp⟩⟩
  rintro ⟨p, rfl⟩
  exact hCS.subset (eS p).2

/-- In a toral piece every boundary component will do. -/
theorem exists_isParallelBy_of_commute (hX : IsToralPiece X) {F : Set X} (hF : IsInnerTorus F)
    (x : F) (a : Canon.manifoldBoundary 3 X) (w : Path (x : X) a)
    (hcomm : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range,
      ∀ h ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 X, X)) a).range,
      Commute (fundamentalGroupMulEquivOfPath w g) h) :
    ∃ W, IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W :=
  let ⟨τ⟩ := hX.nonempty_torus a a.2
  hX.isBorderedPiece.exists_isParallelBy_of_commute hF x a τ (hX.isPi1Injective a) w hcomm

/-- A map of a torus into a boundary component that is injective on fundamental groups in the
manifold makes that component a torus, itself injective there. -/
theorem exists_torus_of_injective_map [CompactSpace X] (hor : Canon.IsOrientableManifold 3 X)
    {a : Canon.manifoldBoundary 3 X} (g : C(Circle × Circle, Canon.manifoldBoundary 3 X))
    (p : Circle × Circle) (hgp : g p = a) (hgi : Function.Injective
      (map ((⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)).comp g) p)) :
    Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) a ≃ₜ Circle × Circle) ∧
      (∀ u v : FundamentalGroup (Canon.manifoldBoundary 3 X) a, Commute u v) ∧
      Function.Injective
        (map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) a) := by
  subst hgp
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let Bd := Canon.manifoldBoundary 3 X
  let ι₀ : C(Bd, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let G : Set Bd := connectedComponent (g p)
  have hGc := hor.isClosedTopologicalManifold_boundaryComponent (g p)
  have := hGc.compactSpace
  have := hor.1.t2Space
  have := (hor.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : ConnectedSpace G := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hGor : Canon.IsOrientableManifold 2 G := hor.isOrientableManifold_boundaryComponent (g p)
  have hGint : Canon.manifoldInterior 2 G = univ := hGc.interior_eq_univ
  let v : C(G, Bd) := ⟨Subtype.val, continuous_subtype_val⟩
  let g' : C(Circle × Circle, G) := ⟨fun q => ⟨g q,
    (isPreconnected_range g.continuous).subset_connectedComponent (mem_range_self p)
      (mem_range_self q)⟩, g.continuous.subtype_mk _⟩
  have hg'i : Function.Injective (map g' p) := fun u w huw => hgi (by
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply,
      show g = v.comp g' from rfl, Canon.fundamentalGroup_map_comp_apply,
      Canon.fundamentalGroup_map_comp_apply, huw])
  let T : FundamentalGroup (Circle × Circle) p ≃* Multiplicative (ℤ × ℤ) :=
    (FundamentalGroup.torusEquiv p.1 p.2).trans (MulEquiv.prodMultiplicative ℤ ℤ).symm
  have hab : ∀ u w : FundamentalGroup G (g' p), Commute u w := by
    by_contra hno
    simp only [not_forall] at hno
    exact TorusTheorem.not_exists_injective_hom_of_not_commute hGor hGint hno
      ⟨(map g' p).comp T.symm.toMonoidHom, hg'i.comp T.symm.injective⟩
  have : Nontrivial (FundamentalGroup (Circle × Circle) p) := T.toEquiv.nontrivial
  have : Nontrivial (FundamentalGroup G (g' p)) := hg'i.nontrivial
  obtain ⟨τ⟩ := TorusTheorem.nonempty_homeomorph_torus_of_commute hGor hGint hab
  have hbij : Function.Bijective (map v (g' p)) :=
    Canon.bijective_map_val_of_connectedComponent_subset (x := g p) (g' p).2 subset_rfl
  refine ⟨⟨((Homeomorph.setCongr (connectedComponentIn_eq_image (g p).2)).trans
    (IsEmbedding.subtypeVal.homeomorphImage G).symm).trans τ⟩, fun u w => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hbij.2 u
    obtain ⟨w, rfl⟩ := hbij.2 w
    exact (hab u w).map _
  -- the kernel meets the image of the torus only in the unit
  let eG : FundamentalGroup G (g' p) ≃* Multiplicative (ℤ × ℤ) :=
    (MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph τ (g' p))).trans
      ((FundamentalGroup.torusEquiv _ _).trans (MulEquiv.prodMultiplicative ℤ ℤ).symm)
  have hfin := Subgroup.relIndex_ne_zero_of_mulEquiv_prod_int (le_top : (map g' p).range ≤ ⊤)
    ((MonoidHom.ofInjective hg'i).symm.trans T) (Subgroup.topEquiv.trans eG)
  rw [injective_iff_map_eq_one]
  intro u hu
  obtain ⟨u, rfl⟩ := hbij.2 u
  obtain ⟨n, hn, -, hun, -⟩ :=
    Subgroup.exists_pow_mem_of_relIndex_ne_zero hfin (Subgroup.mem_top u)
  obtain ⟨t, ht⟩ := hun
  have h1 : t = 1 := hgi (by
    rw [map_one, Canon.fundamentalGroup_map_comp_apply, show g = v.comp g' from rfl,
      Canon.fundamentalGroup_map_comp_apply, ht, map_pow, map_pow]
    exact hu.symm ▸ one_pow n)
  rw [h1, map_one] at ht
  have h2 := congrArg Multiplicative.toAdd (congrArg eG ht.symm)
  rw [map_pow, map_one, toAdd_pow, toAdd_one] at h2
  have h3 : eG u = 1 := Multiplicative.toAdd.injective
    ((smul_eq_zero.1 h2).resolve_left hn.ne')
  rw [eG.injective (h3.trans (map_one eG).symm), map_one]

/-- **An atoroidal bordered piece is geometrically atoroidal.** -/
theorem IsBorderedPiece.isGeomAtoroidal (hX : IsBorderedPiece X) (h : Manifold3.IsAtoroidal X) :
    IsGeomAtoroidal X := by
  have := hX.compactSpace
  intro F hF
  obtain ⟨⟨c, hc, -, hcF⟩, hFi⟩ := id hF
  let e : Circle × Circle ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  let ιF : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι₀ : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(Circle × Circle, X) := ιF.comp (e : C(Circle × Circle, F))
  have hf : ∀ p, Function.Injective (map f p) := fun p u v huv =>
    (Canon.fundamentalGroup_map_bijective_of_homeomorph e p).1 (hFi (e p) (by
      rwa [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv))
  obtain ⟨g, ⟨H⟩, hg⟩ := h f hf
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  let g₀ : C(Circle × Circle, Canon.manifoldBoundary 3 X) :=
    ⟨fun q => ⟨g q, hbe ▸ hg q⟩, g.continuous.subtype_mk _⟩
  let p : Circle × Circle := (1, 1)
  obtain ⟨⟨τ⟩, hab, hinj⟩ := exists_torus_of_injective_map hX.isOrientableManifold g₀ p rfl
    (Canon.fundamentalGroup_map_injective_of_homotopic (f := f) (g := ι₀.comp g₀) ⟨H⟩ (hf p))
  refine ⟨_, (g₀ p).2, hX.exists_isParallelBy_of_commute hF (e p) (g₀ p) τ hinj (H.evalAt p)
    fun u hu v hv => ?_⟩
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨u, rfl⟩ := (Canon.fundamentalGroup_map_bijective_of_homeomorph e p).2 u
  obtain ⟨v, rfl⟩ := hv
  have hu' : fundamentalGroupMulEquivOfPath (H.evalAt p)
      (map ιF (e p) (map (e : C(Circle × Circle, F)) p u)) = map ι₀ (g₀ p) (map g₀ p u) :=
    (congrArg _ (Canon.fundamentalGroup_map_comp_apply ιF
      (e : C(Circle × Circle, F)) p u).symm).trans ((FundamentalGroup.map_eq_mulEquivOfPath_evalAt
        H p u).symm.trans (Canon.fundamentalGroup_map_comp_apply ι₀ g₀ p u))
  exact hu' ▸ (hab (map g₀ p u) v).map (map ι₀ (g₀ p))

/-- **An atoroidal piece is geometrically atoroidal.** -/
theorem isGeomAtoroidal_of_isAtoroidal (hX : IsToralPiece X) (h : Manifold3.IsAtoroidal X) :
    IsGeomAtoroidal X :=
  hX.isBorderedPiece.isGeomAtoroidal h

/-- **An inner torus whose group is virtually carried into a boundary group is parallel to the
boundary.** -/
theorem exists_isParallelBy_of_commensurable (hX : IsToralPiece X) {F : Set X}
    (hF : IsInnerTorus F) (x : F) (a : Canon.manifoldBoundary 3 X) (w : Path (x : X) a)
    (hpow : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range,
      ∃ k : ℕ, k ≠ 0 ∧ fundamentalGroupMulEquivOfPath w g ^ k ∈
        (map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Canon.manifoldBoundary 3 X, X)) a).range) :
    ∃ W, IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W := by
  refine exists_isParallelBy_of_commute hX hF x a w ?_
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨⟨c, hc, -, hcF⟩, hFi⟩ := id hF
  let e : Circle × Circle ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨E⟩ := hX.nonempty_mulEquiv a
  set H := (map ι a).range
  let eH : H ≃* Multiplicative (ℤ × ℤ) := (MonoidHom.ofInjective (hX.isPi1Injective a)).symm.trans E
  let f := (fundamentalGroupMulEquivOfPath w).toMonoidHom.comp
    (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x)
  let eA : f.range ≃* Multiplicative (ℤ × ℤ) :=
    (MonoidHom.ofInjective (f := f)
      ((fundamentalGroupMulEquivOfPath w).injective.comp (hFi x))).symm.trans
      ((MulEquiv.ofBijective _
        (Canon.fundamentalGroup_map_bijective_of_homeomorph e.symm x)).trans
        ((FundamentalGroup.torusEquiv _ _).trans (MulEquiv.prodMultiplicative ℤ ℤ).symm))
  have hA : ∀ g ∈ f.range, ∀ h ∈ f.range, Commute g h := fun g hg h hh =>
    congrArg Subtype.val (eA.injective (by rw [map_mul, map_mul, mul_comm]) :
      (⟨g, hg⟩ : f.range) * ⟨h, hh⟩ = ⟨h, hh⟩ * ⟨g, hg⟩)
  have hH : ∀ g ∈ H, ∀ h ∈ H, Commute g h := fun g hg h hh =>
    congrArg Subtype.val (eH.injective (by rw [map_mul, map_mul, mul_comm]) :
      (⟨g, hg⟩ : H) * ⟨h, hh⟩ = ⟨h, hh⟩ * ⟨g, hg⟩)
  suffices hs : ∀ g ∈ f.range, ∀ h ∈ H, Commute g h from
    fun g ⟨u, hu⟩ h hh => hs _ ⟨u, congrArg (fundamentalGroupMulEquivOfPath w) hu⟩ h hh
  by_cases hle : f.range ≤ H
  · exact fun g hg h hh => hH g (hle hg) h hh
  obtain ⟨g₀, hg₀, hg₀H⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨K, hKA, hKH, hK⟩ := exists_le_inf_relIndex_ne_zero eA eH fun g hg => by
    obtain ⟨u, rfl⟩ := hg
    exact hpow _ ⟨u, rfl⟩
  let K' := K.comap (map ι a)
  have : K'.FiniteIndex := ⟨by rwa [Subgroup.index_comap]⟩
  have hπ : ∀ y : X, Subsingleton (π_ 2 X y) :=
    hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty
  obtain ⟨hfin, -⟩ := NormalSurfaces.TorusFamily.finiteIndex_range_of_commensurable_boundary_groups
    hX.isIrreducible.1 hπ (ι := ι) IsEmbedding.subtypeVal Subtype.range_coe (a := a) (c := a)
    (hX.isPi1Injective a) (toPath g₀) (fun η hη => hg₀H ⟨fromPath η, congrArg fromPath hη⟩) K'
    fun β hβ => ⟨β, (hA g₀ hg₀ _ (hKA hβ)).eq⟩
  have : H.Normal := by
    by_cases htop : H = ⊤
    · rw [htop]; infer_instance
    · have : (map ι a).range.FiniteIndex := hfin
      exact Subgroup.normal_of_index_eq_two (NormalSurfaces.TorusFamily.index_eq_two_of_finiteIndex
        hX.isIrreducible.1 hπ (ι := ι) IsEmbedding.subtypeVal Subtype.range_coe
        (hX.isPi1Injective a) htop)
  exact fun g hg h hh => commute_of_normal eH hK (fun k hk => hA g hg k (hKA hk)) hh

/-- **A piece with a boundary group of finite index is geometrically atoroidal.** -/
theorem isGeomAtoroidal_of_isVirtuallyBoundary (hX : IsToralPiece X) (h : IsVirtuallyBoundary X) :
    IsGeomAtoroidal X := by
  obtain ⟨a, hfin⟩ := h
  intro F hF
  obtain ⟨⟨c, -, -, hcF⟩, -⟩ := id hF
  have := hX.connectedSpace
  have := hX.isIrreducible.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let x : F := ⟨c ((1, 1), 0), hcF.subset ⟨(1, 1), rfl⟩⟩
  refine ⟨a, a.2, exists_isParallelBy_of_commensurable hX hF x a
    (PathConnectedSpace.somePath (x : X) a) fun g _ => ?_⟩
  obtain ⟨k, hk, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero _
  exact ⟨k, hk.ne', hmem⟩

end NormalSurfaces.TorusUniqueness
