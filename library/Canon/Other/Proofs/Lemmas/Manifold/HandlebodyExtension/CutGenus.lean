import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Analysis.Convex.Contractible

/-!
# The genus of a surface with a cutting map

A cutting map along `m` curves makes the surface, cut along the curves, the sphere less `2 m`
discs. So the surface has Euler characteristic `2 - 2 m`, and a cut system of the curves is
maximal.

## Main results

* `CuttingMap.hasEulerChar`: `χ = 2 - 2 m`;
* `CuttingMap.not_isPreconnected_compl_sdiff`: the curves are maximal if they are a cut system.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The unit circle of the plane has Euler characteristic `0`. -/
theorem hasEulerChar_planeSphere : HasEulerChar (sphere (0 : E2) 1) 0 :=
  hasEulerChar_circle.of_homeomorph
    ((Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z : ℂ => by
      simp : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : E2) 1))

/-- The sphere has Euler characteristic `2`. -/
theorem hasEulerChar_spaceSphere : HasEulerChar (sphere (0 : E3) 1) 2 := by
  set v : E3 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  let p : sphere (0 : E3) 1 := ⟨v, by simp [hv]⟩
  let q : sphere (0 : E3) 1 := ⟨-v, by simp [hv]⟩
  have hpq : p ≠ q := fun h => ne_neg_self hv0 (congrArg Subtype.val h)
  have : ContractibleSpace ↥({p}ᶜ : Set (sphere (0 : E3) 1)) := contractibleSpace_sphere_compl hv
  have : ContractibleSpace ↥({q}ᶜ : Set (sphere (0 : E3) 1)) :=
    contractibleSpace_sphere_compl (v := -v) (by simp [hv])
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hv0).repr
  have e : sphere (0 : (ℝ ∙ v)ᗮ) 1 ≃ₜ sphere (0 : E2) 1 :=
    L.toHomeomorph.subtype fun z => by simp
  simpa using (hasEulerChar_of_contractible (X := ↥({p}ᶜ : Set (sphere (0 : E3) 1)))).of_cover
    isOpen_compl_singleton isOpen_compl_singleton
    (by rw [← compl_inter, singleton_inter_eq_empty.2 (by simpa using hpq), compl_empty])
    hasEulerChar_of_contractible
    ((hasEulerChar_planeSphere.of_homeomorph e.symm).of_homotopyEquiv
      (equatorHomotopyEquiv v hv).symm)

/-- Finitely many copies of an annulus have Euler characteristic `0`. -/
theorem hasEulerChar_annuli {a b : ℝ} (h : a < b) (ι : Type) [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] : HasEulerChar ((sphere (0 : E2) 1 × Ioo a b) × ι) 0 := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 h)
  simpa using (hasEulerChar_planeSphere.prod_contractible (Y := Ioo a b)).prod_finite ι

variable {X : Type} [TopologicalSpace X]

/-- For a set covered by two relatively open parts, Euler characteristics of the parts and their
common part give one of the set, and those of the set and the common part decide the first part. -/
theorem HasEulerChar.of_cover_subset {A U V : Set X} {O₁ O₂ : Set X} (h₁ : IsOpen O₁)
    (h₂ : IsOpen O₂) (hU : U = O₁ ∩ A) (hV : V = O₂ ∩ A) (hA : A ⊆ U ∪ V) {c : ℤ}
    (hc : HasEulerChar ↥(U ∩ V) c) :
    (∀ {a b : ℤ}, HasEulerChar U a → HasEulerChar V b → HasEulerChar A (a + b - c)) ∧
      ∀ {d : ℤ}, HasEulerChar A d → ∃ a, HasEulerChar U a := by
  have hUA : U ⊆ A := hU ▸ inter_subset_right
  have hVA : V ⊆ A := hV ▸ inter_subset_right
  have hUo : IsOpen (Subtype.val ⁻¹' U : Set A) := by
    rw [hU, preimage_inter, Subtype.coe_preimage_self, inter_univ]
    exact h₁.preimage continuous_subtype_val
  have hVo : IsOpen (Subtype.val ⁻¹' V : Set A) := by
    rw [hV, preimage_inter, Subtype.coe_preimage_self, inter_univ]
    exact h₂.preimage continuous_subtype_val
  have hcov : (Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V : Set A) = univ :=
    eq_univ_of_forall fun x => hA x.2
  have hI : HasEulerChar ↥(Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' V : Set A) c :=
    hc.of_homeomorph (subsetHomeomorph (inter_subset_left.trans hUA))
  refine ⟨fun ha hb => (ha.of_homeomorph (subsetHomeomorph hUA)).of_cover hUo hVo hcov
    (hb.of_homeomorph (subsetHomeomorph hVA)) hI, fun hd => ?_⟩
  obtain ⟨a, ha⟩ := HasEulerChar.exists_of_cover hUo hVo hcov hd hI
  exact ⟨a, ha.of_homeomorph (subsetHomeomorph hUA).symm⟩

namespace CuttingMap

variable [T2Space X] {m : ℕ} {U F : Set X} {c : Fin m → Set X} (P : CuttingMap U F c)

omit [T2Space X] in
theorem surfacePart_subset_sphere : P.surfacePart ⊆ sphere (0 : E3) 1 := fun _ hx =>
  ((P.mem_iff hx.1).1 hx.2).1

omit [T2Space X] in
/-- A point of the discs over `F` is on a rim. -/
theorem mem_sphere_of_disc_mem {p : Fin m × Bool} {z : E2} (hz : z ∈ closedBall (0 : E2) 1)
    (h : P.disc p z ∈ P.surfacePart) : z ∈ sphere (0 : E2) 1 := by
  refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm ?_)
  by_contra hlt
  exact ((P.mem_iff h.1).1 h.2).2 p ⟨z, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩

omit [T2Space X] in
/-- The sphere off the discs is the part over `F` off the curves. -/
theorem sphere_sdiff_discs : sphere (0 : E3) 1 \ ⋃ p, P.disc p '' closedBall 0 1 =
    P.surfacePart ∩ P.toFun ⁻¹' (⋃ i, c i)ᶜ := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨hs, hd⟩ := hx
    rw [mem_iUnion, not_exists] at hd
    have hb := sphere_subset_closedBall hs
    refine ⟨⟨hb, (P.mem_iff hb).2 ⟨hs, fun p h => hd p (image_mono ball_subset_closedBall h)⟩⟩,
      fun hc => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    obtain ⟨b, θ, hθ, rfl⟩ := P.exists_eq_disc_of_mem_curve hb hi
    exact hd _ ⟨θ, sphere_subset_closedBall hθ, rfl⟩
  · refine ⟨P.surfacePart_subset_sphere hx.1, fun h => ?_⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact (P.unique_of_notMem_curve hx.1.1 hx.1.1 hx.1.2 hx.2 rfl).2 p hp

/-- The map is an embedding of the part over `F` off the curves. -/
theorem isEmbedding_offCurves (hF : IsClosed F) :
    IsEmbedding fun x : ↥(P.surfacePart ∩ P.toFun ⁻¹' (⋃ i, c i)ᶜ) => P.toFun x := by
  have : CompactSpace P.surfacePart := isCompact_iff_compactSpace.1 (P.isCompact_surfacePart hF)
  let π : P.surfacePart → X := fun x => P.toFun x
  have hπ : Continuous π := P.continuousOn_toFun.comp_continuous continuous_subtype_val fun x =>
    x.2.1
  set T : Set X := (⋃ i, c i)ᶜ
  have h1 : IsClosedEmbedding (T.restrictPreimage π) := by
    refine .of_continuous_injective_isClosedMap hπ.restrictPreimage ?_
      (hπ.isClosedMap.restrictPreimage T)
    intro x y h
    exact Subtype.ext (Subtype.ext (P.unique_of_notMem_curve y.1.2.1 x.1.2.1 y.1.2.2 y.2
      (congrArg Subtype.val h :)).1)
  let incl : ↥(P.surfacePart ∩ P.toFun ⁻¹' T) → π ⁻¹' T := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  have hincl : IsEmbedding incl := (IsEmbedding.subtypeVal.codRestrict P.surfacePart
    (fun x => x.2.1)).codRestrict (π ⁻¹' T) fun x => x.2.2
  exact (IsEmbedding.subtypeVal.comp h1.isEmbedding).comp hincl

/-- A band about a curve, from the two closed collars. -/
def bandMap (a : (sphere (0 : E2) 1 × Icc (-1 : ℝ) 1) × Fin m) : X :=
  if (0 : ℝ) ≤ a.1.2 then P.toFun (P.collar (a.2, true) (a.1.1, a.1.2))
  else P.toFun (P.collar (a.2, false) (a.1.1, -(a.1.2 : ℝ)))

omit [T2Space X] in
theorem continuous_bandMap : Continuous P.bandMap := by
  refine continuous_prod_of_discrete_right.2 fun i => ?_
  refine continuous_if_le continuous_const (continuous_subtype_val.comp continuous_snd)
    ?_ ?_ fun a (ha : (0 : ℝ) = a.2) => ?_
  · refine (P.continuousOn_toFun.comp (P.continuousOn_collar (i, true)) fun x hx =>
      (P.mapsTo_collar _ hx).1).comp (Continuous.continuousOn (by fun_prop)) fun a ha => ?_
    exact ⟨a.1.2, ha, a.2.2.2⟩
  · refine (P.continuousOn_toFun.comp (P.continuousOn_collar (i, false)) fun x hx =>
      (P.mapsTo_collar _ hx).1).comp (Continuous.continuousOn (by fun_prop)) fun a ha => ?_
    exact ⟨a.1.2, neg_nonneg.2 ha, neg_le.2 a.2.2.1⟩
  · simp only [← ha, neg_zero, P.collar_zero _ _ a.1.2]
    exact P.apply_disc i _ (sphere_subset_closedBall a.1.2)

omit [T2Space X] in
/-- Two collar points with the same image are equal or at height `0` over one point. -/
theorem eq_of_apply_collar_eq {p q : Fin m × Bool} {a b : E2 × ℝ}
    (ha : a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) (hb : b ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1)
    (h : P.toFun (P.collar p a) = P.toFun (P.collar q b)) :
    p.1 = q.1 ∧ a = b ∧ (p.2 = q.2 ∨ a.2 = 0) := by
  rcases P.eq_or_of_apply_eq (P.mapsTo_collar p ha).1 (P.mapsTo_collar q hb).1 h with
    e | ⟨j, s, z, hz, e, e'⟩
  · obtain ⟨rfl, rfl⟩ := P.collar_injective ha hb e
    exact ⟨rfl, rfl, .inl rfl⟩
  · have hzs := P.mem_sphere_of_disc_mem hz (e ▸ P.mapsTo_collar p ha)
    rw [← P.collar_zero _ z hzs] at e e'
    obtain ⟨rfl, rfl⟩ := P.collar_injective ha (mk_zero_mem_sphere_prod hzs) e
    obtain ⟨rfl, rfl⟩ := P.collar_injective hb (mk_zero_mem_sphere_prod hzs) e'
    exact ⟨rfl, rfl, .inr rfl⟩

omit [T2Space X] in
theorem injective_bandMap : Injective P.bandMap := by
  rintro ⟨⟨θ, t⟩, i⟩ ⟨⟨φ, s⟩, j⟩ h
  simp only [bandMap] at h
  have hp : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → 0 ≤ u → u ∈ Icc (0 : ℝ) 1 := fun h h0 => ⟨h0, h.2⟩
  have hn : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → ¬0 ≤ u → -u ∈ Icc (0 : ℝ) 1 := fun h h0 =>
    ⟨neg_nonneg.2 (not_le.1 h0).le, neg_le.2 h.1⟩
  have key : i = j ∧ (θ : E2) = φ ∧ (t : ℝ) = s := by
    split_ifs at h with ht hs hs
    · obtain ⟨h1, h2, -⟩ := P.eq_of_apply_collar_eq (a := (θ, t)) (b := (φ, s))
        ⟨θ.2, hp t.2 ht⟩ ⟨φ.2, hp s.2 hs⟩ h
      exact ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    · obtain ⟨-, h2, h3⟩ := P.eq_of_apply_collar_eq (a := (θ, t)) (b := (φ, -(s : ℝ)))
        ⟨θ.2, hp t.2 ht⟩ ⟨φ.2, hn s.2 hs⟩ h
      have ht0 : (t : ℝ) = 0 := h3.resolve_left (by simp)
      have hts : (t : ℝ) = -(s : ℝ) := congrArg Prod.snd h2
      exact absurd (show (0 : ℝ) ≤ s by linarith) hs
    · obtain ⟨-, h2, h3⟩ := P.eq_of_apply_collar_eq (a := (θ, -(t : ℝ))) (b := (φ, s))
        ⟨θ.2, hn t.2 ht⟩ ⟨φ.2, hp s.2 hs⟩ h
      have ht0 : -(t : ℝ) = 0 := h3.resolve_left (by simp)
      exact absurd (show (0 : ℝ) ≤ t by linarith) ht
    · obtain ⟨h1, h2, -⟩ := P.eq_of_apply_collar_eq (a := (θ, -(t : ℝ))) (b := (φ, -(s : ℝ)))
        ⟨θ.2, hn t.2 ht⟩ ⟨φ.2, hn s.2 hs⟩ h
      exact ⟨h1, congrArg Prod.fst h2, neg_inj.1 (congrArg Prod.snd h2)⟩
  obtain ⟨rfl, h2, h3⟩ := key
  rw [Subtype.ext h2, Subtype.ext h3]

/-- The bands have Euler characteristic `0`. -/
theorem hasEulerChar_iUnion_band : HasEulerChar ↥(⋃ i, P.band i) 0 := by
  have hg := (P.continuous_bandMap.isClosedEmbedding P.injective_bandMap).isEmbedding
  let ι : (sphere (0 : E2) 1 × Ioo (-1 : ℝ) 1) × Fin m →
      (sphere (0 : E2) 1 × Icc (-1 : ℝ) 1) × Fin m :=
    Prod.map (Prod.map id (inclusion Ioo_subset_Icc_self)) id
  have hι : IsEmbedding ι :=
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)).prodMap IsEmbedding.id
  have hr : range (P.bandMap ∘ ι) = ⋃ i, P.band i := by
    ext x
    simp only [band, mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨⟨θ, t⟩, i⟩, rfl⟩
      by_cases ht : (0 : ℝ) ≤ t
      · exact ⟨i, true, _, ⟨(θ, t), ⟨θ.2, ht, t.2.2⟩, rfl⟩, (if_pos ht).symm⟩
      · exact ⟨i, false, _, ⟨(θ, -t), ⟨θ.2, by linarith, neg_lt.1 t.2.1⟩, rfl⟩, (if_neg ht).symm⟩
    · rintro ⟨i, b, _, ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩, rfl⟩
      cases b
      · refine ⟨((⟨θ, hθ⟩, ⟨-u, neg_lt_neg hu.2, by linarith [hu.1]⟩), i), ?_⟩
        rcases hu.1.eq_or_lt with rfl | hu'
        · simpa [ι, bandMap, P.collar_zero _ θ hθ] using
            P.apply_disc i θ (sphere_subset_closedBall hθ)
        · simp [ι, bandMap, hu'.not_ge]
      · exact ⟨((⟨θ, hθ⟩, ⟨u, by linarith [hu.1], hu.2⟩), i), by simp [ι, bandMap, hu.1]⟩
  exact hr ▸ (hasEulerChar_annuli (by norm_num) (Fin m)).of_homeomorph (hg.comp hι).toHomeomorph

/-- The union of the open collars off the curves. -/
def openCollars : Set E3 := ⋃ p, P.collar p '' (sphere 0 1 ×ˢ Ioo 0 1)

omit [T2Space X] in
theorem openCollars_subset : P.openCollars ⊆ P.surfacePart ∩ P.toFun ⁻¹' (⋃ i, c i)ᶜ := by
  rintro _ hx
  obtain ⟨p, ⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩ := mem_iUnion.1 hx
  exact ⟨P.mapsTo_collar p ⟨hθ, Ioo_subset_Icc_self hu⟩,
    P.collar_notMem_curve p (a := (θ, u)) ⟨hθ, Ioo_subset_Icc_self hu⟩ hu.1⟩

omit [T2Space X] in
/-- The open collars have Euler characteristic `0`. -/
theorem hasEulerChar_openCollars : HasEulerChar ↥P.openCollars 0 := by
  let Φ : (sphere (0 : E2) 1 × Icc (0 : ℝ) 1) × (Fin m × Bool) → E3 :=
    fun a => P.collar a.2 (a.1.1, a.1.2)
  have hΦ : Continuous Φ := continuous_prod_of_discrete_right.2 fun p =>
    (P.continuousOn_collar p).comp_continuous (g := P.collar p)
      (f := fun a : sphere (0 : E2) 1 × Icc (0 : ℝ) 1 => ((a.1 : E2), (a.2 : ℝ)))
      (by fun_prop) fun a => ⟨a.1.2, a.2.2⟩
  have hΦi : Injective Φ := by
    rintro ⟨⟨θ, t⟩, p⟩ ⟨⟨φ, s⟩, q⟩ h
    obtain ⟨rfl, he⟩ := P.collar_injective (a := ((θ : E2), (t : ℝ))) (b := ((φ : E2), (s : ℝ)))
      ⟨θ.2, t.2⟩ ⟨φ.2, s.2⟩ h
    rw [Subtype.ext (congrArg Prod.fst he : (θ : E2) = φ),
      Subtype.ext (congrArg Prod.snd he : (t : ℝ) = s)]
  let ι : (sphere (0 : E2) 1 × Ioo (0 : ℝ) 1) × (Fin m × Bool) →
      (sphere (0 : E2) 1 × Icc (0 : ℝ) 1) × (Fin m × Bool) :=
    Prod.map (Prod.map id (inclusion Ioo_subset_Icc_self)) id
  have hι : IsEmbedding ι :=
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)).prodMap IsEmbedding.id
  have hr : range (Φ ∘ ι) = P.openCollars := by
    ext x
    simp only [openCollars, mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨⟨θ, t⟩, p⟩, rfl⟩
      exact ⟨p, (θ, t), ⟨θ.2, t.2⟩, rfl⟩
    · rintro ⟨p, ⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩
      exact ⟨((⟨θ, hθ⟩, ⟨u, hu⟩), p), rfl⟩
  exact hr ▸ (hasEulerChar_annuli zero_lt_one (Fin m × Bool)).of_homeomorph
    ((hΦ.isClosedEmbedding hΦi).isEmbedding.comp hι).toHomeomorph

/-- A disc enlarged by its collar. -/
def thickDisc (p : Fin m × Bool) (z : E2) : E3 :=
  if ‖z‖ ≤ 1 / 2 then P.disc p ((2 : ℝ) • z) else P.collar p (‖z‖⁻¹ • z, 2 * ‖z‖ - 1)

omit [T2Space X] in
theorem continuousOn_thickDisc (p : Fin m × Bool) :
    ContinuousOn (P.thickDisc p) (closedBall 0 1) := by
  set s : Set E2 := {z | ‖z‖ ≤ 1 / 2}
  set t : Set E2 := {z | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 1
  have hs : ∀ z ∈ s, (2 : ℝ) • z ∈ closedBall (0 : E2) 1 := fun z (hz : ‖z‖ ≤ 1 / 2) => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  have h0 : ∀ z ∈ t, ‖z‖ ≠ 0 := fun z hz => by linarith [show (1 : ℝ) / 2 ≤ ‖z‖ from hz.1]
  refine ContinuousOn.mono (s := s ∪ t) (ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_norm continuous_const)
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall))
    fun z hz => (le_total ‖z‖ (1 / 2)).imp id fun h => ⟨h, hz⟩
  · exact ((P.continuousOn_disc p).comp (Continuous.continuousOn (by fun_prop)) hs).congr
      fun z hz => if_pos hz
  · refine ContinuousOn.congr (f := fun z => P.collar p (‖z‖⁻¹ • z, 2 * ‖z‖ - 1))
      ((P.continuousOn_collar p).comp (((continuous_norm.continuousOn.inv₀ h0).smul
        continuousOn_id).prodMk (Continuous.continuousOn (by fun_prop))) fun z hz => ?_) ?_
    · refine ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ)
        (norm_ne_zero_iff.1 (h0 z hz))), ?_, ?_⟩
      · linarith [show (1 : ℝ) / 2 ≤ ‖z‖ from hz.1]
      · linarith [mem_closedBall_zero_iff.1 hz.2]
    · intro z hz
      by_cases h : ‖z‖ ≤ 1 / 2
      · have hn : ‖z‖ = 1 / 2 := le_antisymm h hz.1
        rw [thickDisc, if_pos h]
        simp only [hn, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
          show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
        refine (P.collar_zero p _ (mem_sphere_zero_iff_norm.2 ?_)).symm
        rw [norm_smul, Real.norm_two, hn]
        norm_num
      · exact if_neg h

omit [T2Space X] in
theorem thickDisc_injective {p q : Fin m × Bool} {z w : E2} (hz : z ∈ closedBall (0 : E2) 1)
    (hw : w ∈ closedBall (0 : E2) 1) (h : P.thickDisc p z = P.thickDisc q w) : p = q ∧ z = w := by
  rw [mem_closedBall_zero_iff] at hz hw
  have hcb : ∀ {z : E2}, ‖z‖ ≤ 1 / 2 → (2 : ℝ) • z ∈ closedBall (0 : E2) 1 := fun h => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  have hcol : ∀ {z : E2}, ‖z‖ ≤ 1 → ¬‖z‖ ≤ 1 / 2 →
      (‖z‖⁻¹ • z, 2 * ‖z‖ - 1) ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := fun {z} h1 h2 => by
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) ?_), by linarith, by linarith⟩
    exact fun h0 => h2 (by rw [h0, norm_zero]; norm_num)
  have mix : ∀ {p q : Fin m × Bool} {z w : E2}, ‖z‖ ≤ 1 / 2 → ‖w‖ ≤ 1 → ¬‖w‖ ≤ 1 / 2 →
      P.disc p ((2 : ℝ) • z) ≠ P.collar q (‖w‖⁻¹ • w, 2 * ‖w‖ - 1) := by
    intro p q z w h1 h2 h3 h
    have hs := P.mem_sphere_of_disc_mem (hcb h1) (h ▸ P.mapsTo_collar q (hcol h2 h3))
    rw [← P.collar_zero p _ hs] at h
    have := congrArg Prod.snd
      (P.collar_injective (mk_zero_mem_sphere_prod hs) (hcol h2 h3) h).2
    exact h3 (by simp only at this; linarith)
  simp only [thickDisc] at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨hp, e⟩ := P.disc_injective (hcb h1) (hcb h2) h
    exact ⟨hp, smul_right_injective E2 (two_ne_zero (α := ℝ)) e⟩
  · exact absurd h (mix h1 hw h2)
  · exact absurd h.symm (mix h2 hz h1)
  · obtain ⟨hp, e⟩ := P.collar_injective (hcol hz h1) (hcol hw h2) h
    simp only [Prod.mk.injEq] at e
    have hn : ‖z‖ = ‖w‖ := by linarith [e.2]
    refine ⟨hp, smul_right_injective E2 (inv_ne_zero fun h0 : ‖w‖ = 0 =>
      h2 (by rw [h0]; norm_num)) ?_⟩
    simpa [hn] using e.1

/-- The discs enlarged by their open collars. -/
def thickDiscs : Set E3 :=
  ⋃ p, (P.disc p '' ball 0 1 ∪ P.collar p '' (sphere 0 1 ×ˢ Ico 0 1))

omit [T2Space X] in
theorem iUnion_image_thickDisc : (⋃ p, P.thickDisc p '' ball 0 1) = P.thickDiscs := by
  refine iUnion_congr fun p => Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [thickDisc]
    split_ifs with h
    · rcases h.eq_or_lt with h' | h'
      · have hs : (2 : ℝ) • z ∈ sphere (0 : E2) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_two, h']
          norm_num
        exact .inr ⟨((2 : ℝ) • z, 0), ⟨hs, le_rfl, zero_lt_one⟩, P.collar_zero p _ hs⟩
      · refine .inl ⟨(2 : ℝ) • z, ?_, rfl⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_two]
        linarith
    · exact .inr ⟨_, ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ)
        fun h0 => h (by rw [h0, norm_zero]; norm_num)), by linarith, by linarith⟩, rfl⟩
  · rintro _ (⟨z, hz, rfl⟩ | ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩)
    · rw [mem_ball_zero_iff] at hz
      have hn : ‖((1 : ℝ) / 2) • z‖ = ‖z‖ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring
      refine ⟨((1 : ℝ) / 2) • z, mem_ball_zero_iff.2 (by rw [hn]; linarith [norm_nonneg z]), ?_⟩
      rw [thickDisc, if_pos (by rw [hn]; linarith), smul_smul]
      norm_num
    · have hθ' := mem_sphere_zero_iff_norm.1 hθ
      have hn : ‖((u + 1) / 2) • θ‖ = (u + 1) / 2 := by
        rw [norm_smul, hθ', mul_one, Real.norm_of_nonneg (by linarith [hu.1])]
      refine ⟨((u + 1) / 2) • θ, mem_ball_zero_iff.2 (by rw [hn]; linarith [hu.2]), ?_⟩
      rcases hu.1.eq_or_lt with h0 | h0
      · subst h0
        rw [thickDisc, if_pos (by rw [hn]; norm_num), P.collar_zero p θ hθ, smul_smul]
        norm_num
      · rw [thickDisc, if_neg (by rw [hn]; linarith), hn, smul_smul,
          inv_mul_cancel₀ (by linarith), one_smul]
        ring_nf

omit [T2Space X] in
/-- The enlarged discs have Euler characteristic `2 m`. -/
theorem hasEulerChar_thickDiscs : HasEulerChar ↥P.thickDiscs (2 * m) := by
  let δ : closedBall (0 : E2) 1 × (Fin m × Bool) → E3 := fun a => P.thickDisc a.2 a.1
  have hδ : Continuous δ := continuous_prod_of_discrete_right.2 fun p =>
    (P.continuousOn_thickDisc p).comp_continuous continuous_subtype_val fun z => z.2
  have hδi : Injective δ := fun a b h => by
    obtain ⟨hp, he⟩ := P.thickDisc_injective a.1.2 b.1.2 h
    exact Prod.ext (Subtype.ext he) hp
  let ι : ball (0 : E2) 1 × (Fin m × Bool) → closedBall (0 : E2) 1 × (Fin m × Bool) :=
    Prod.map (inclusion ball_subset_closedBall) id
  have hι : IsEmbedding ι :=
    (IsEmbedding.inclusion ball_subset_closedBall).prodMap IsEmbedding.id
  have hr : range (δ ∘ ι) = P.thickDiscs := by
    rw [← iUnion_image_thickDisc]
    ext x
    simp only [mem_range, mem_iUnion, mem_image]
    exact ⟨fun ⟨a, h⟩ => ⟨a.2, a.1, a.1.2, h⟩, fun ⟨p, z, hz, h⟩ => ⟨(⟨z, hz⟩, p), h⟩⟩
  have : ContractibleSpace (ball (0 : E2) 1) :=
    (convex_ball 0 1).contractibleSpace (nonempty_ball.2 one_pos)
  have h := ((hasEulerChar_of_contractible (X := ball (0 : E2) 1)).prod_finite
    (Fin m × Bool)).of_homeomorph ((hδ.isClosedEmbedding hδi).isEmbedding.comp hι).toHomeomorph
  rw [hr] at h
  simpa [mul_comm] using h

omit [T2Space X] in
/-- The enlarged discs are open in the sphere. -/
theorem exists_isOpen_thickDiscs (hF : IsClosed F) :
    ∃ O : Set E3, IsOpen O ∧ P.thickDiscs = O ∩ sphere 0 1 := by
  choose W hWo hW using P.exists_isOpen
  have hWp : ∀ p, P.collar p '' (sphere 0 1 ×ˢ Ico 0 1) = W p ∩ P.surfacePart := hW
  refine ⟨(P.surfacePart \ ⋃ p, W p)ᶜ,
    ((P.isCompact_surfacePart hF).diff (isOpen_iUnion hWo)).isClosed.isOpen_compl,
    Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨p, ⟨z, hz, rfl⟩ | hx⟩ := mem_iUnion.1 hx
    · refine ⟨fun h => ?_, P.mapsTo_disc p (ball_subset_closedBall hz)⟩
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1
        (P.mem_sphere_of_disc_mem (ball_subset_closedBall hz) h.1))
    · rw [hWp] at hx
      exact ⟨fun h => h.2 (mem_iUnion.2 ⟨p, hx.1⟩), P.surfacePart_subset_sphere hx.2⟩
  · have hb := sphere_subset_closedBall hx.2
    by_cases hF' : P.toFun x ∈ F
    · obtain ⟨p, hp⟩ : ∃ p, x ∈ W p := mem_iUnion.1 (by
        by_contra h
        exact hx.1 ⟨⟨hb, hF'⟩, h⟩)
      exact mem_iUnion.2 ⟨p, .inr ((hWp p).ge ⟨hp, hb, hF'⟩)⟩
    · simp only [P.mem_iff hb, hx.2, true_and, not_forall, not_not] at hF'
      obtain ⟨p, hp⟩ := hF'
      exact mem_iUnion.2 ⟨p, .inl hp⟩

include P in
/-- A surface with a cutting map along `m` curves has Euler characteristic `2 - 2 m`. -/
theorem hasEulerChar (hF : IsClosed F) : HasEulerChar F (2 - 2 * (m : ℤ)) := by
  set C : Set X := (⋃ i, c i)ᶜ with hC
  set S : Set E3 := P.surfacePart ∩ P.toFun ⁻¹' C
  have hCo : IsOpen C :=
    (isClosed_iUnion_of_finite fun i => (P.isCompact_curve i).isClosed).isOpen_compl
  -- the sphere
  have hD : IsOpen (⋃ p, P.disc p '' closedBall 0 1)ᶜ :=
    (isClosed_iUnion_of_finite fun p => ((isCompact_closedBall 0 1).image_of_continuousOn
      (P.continuousOn_disc p)).isClosed).isOpen_compl
  have hS : S = (⋃ p, P.disc p '' closedBall 0 1)ᶜ ∩ sphere 0 1 := by
    rw [inter_comm, ← sdiff_eq]
    exact P.sphere_sdiff_discs.symm
  obtain ⟨O₂, hO₂, hT⟩ := P.exists_isOpen_thickDiscs hF
  have hcov₃ : sphere (0 : E3) 1 ⊆ S ∪ P.thickDiscs := fun x hx => by
    by_cases h : x ∈ ⋃ p, P.disc p '' closedBall 0 1
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 h
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
      · exact .inr (mem_iUnion.2 ⟨p, .inl ⟨z, mem_ball_zero_iff.2 h1, rfl⟩⟩)
      · exact .inr (mem_iUnion.2 ⟨p, .inr ⟨(z, 0), ⟨mem_sphere_zero_iff_norm.2 h1, le_rfl,
          zero_lt_one⟩, P.collar_zero p z (mem_sphere_zero_iff_norm.2 h1)⟩⟩)
    · exact .inl (hS.ge ⟨h, hx⟩)
  have hint₃ : S ∩ P.thickDiscs = P.openCollars := by
    refine Subset.antisymm ?_ fun x hx => ⟨P.openCollars_subset hx, ?_⟩
    · rintro _ ⟨hxS, hx⟩
      obtain ⟨p, ⟨z, hz, rfl⟩ | ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩⟩ := mem_iUnion.1 hx
      · exact ((hS.le hxS).1 (mem_iUnion.2 ⟨p, z, ball_subset_closedBall hz, rfl⟩)).elim
      · refine mem_iUnion.2 ⟨p, _, ⟨hθ, hu.1.lt_of_ne fun (h : (0 : ℝ) = u) => ?_, hu.2⟩, rfl⟩
        refine (hS.le hxS).1 (mem_iUnion.2 ⟨p, θ, sphere_subset_closedBall hθ, ?_⟩)
        rw [← h, P.collar_zero p θ hθ]
    · obtain ⟨p, h⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨p, .inr (image_mono (prod_mono subset_rfl Ioo_subset_Ico_self) h)⟩
  obtain ⟨hadd, hex⟩ := HasEulerChar.of_cover_subset hD hO₂ hS hT hcov₃ (c := 0)
    (by rw [hint₃]; exact P.hasEulerChar_openCollars)
  obtain ⟨a, ha⟩ := hex hasEulerChar_spaceSphere
  have ha2 : (2 : ℤ) = a + 2 * m - 0 :=
    hasEulerChar_spaceSphere.unique (hadd ha P.hasEulerChar_thickDiscs)
  -- the surface
  have hπ := P.isEmbedding_offCurves hF
  have himg : ∀ A ⊆ S, ∀ χ, HasEulerChar A χ → HasEulerChar ↥(P.toFun '' A) χ := by
    intro A hA χ h
    have he := h.of_homeomorph (hπ.comp (IsEmbedding.inclusion hA)).toHomeomorph
    rwa [show range ((fun x : S => P.toFun x) ∘ inclusion hA) = P.toFun '' A from by
      ext q
      exact ⟨fun ⟨x, e⟩ => ⟨x.1, x.2, e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩⟩] at he
  have hoff : P.toFun '' S = C ∩ F := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hx.2, hx.1.2⟩) ?_
    rintro q ⟨hqC, hqF⟩
    obtain ⟨x, hx, rfl⟩ := P.exists_apply_eq hqF
    exact ⟨x, ⟨hx, hqC⟩, rfl⟩
  choose O hO hband using P.exists_isOpen_band hF
  have hbands : (⋃ i, P.band i) = (⋃ i, O i) ∩ F := by
    rw [iUnion_inter]
    exact iUnion_congr hband
  have hcov : F ⊆ P.toFun '' S ∪ ⋃ i, P.band i := fun q hq => by
    by_cases h : q ∈ ⋃ i, c i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ := (P.rim_eq (i, true)).ge hi
      exact .inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨true, _, ⟨(θ, 0), ⟨hθ, le_rfl, zero_lt_one⟩,
        P.collar_zero _ θ hθ⟩, rfl⟩⟩)
    · exact .inl (hoff.ge ⟨h, hq⟩)
  have hint : P.toFun '' S ∩ ⋃ i, P.band i = P.toFun '' P.openCollars := by
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨hqS, hq⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨b, _, ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hi
      refine ⟨_, mem_iUnion.2 ⟨(i, b), _, ⟨hθ, hu.1.lt_of_ne fun (h : (0 : ℝ) = u) => ?_, hu.2⟩,
        rfl⟩, rfl⟩
      refine (hoff.le hqS).1 (mem_iUnion.2 ⟨i, ?_⟩)
      rw [← h, P.collar_zero _ θ hθ]
      exact (P.apply_rim_mem (i, b) hθ).2
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem _ (P.openCollars_subset hx), ?_⟩
      obtain ⟨⟨i, b⟩, h⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b,
        mem_image_of_mem _ (image_mono (prod_mono subset_rfl Ioo_subset_Ico_self) h)⟩⟩
  have hF' := (HasEulerChar.of_cover_subset hCo (isOpen_iUnion hO) hoff hbands hcov (c := 0)
    (by rw [hint]; exact himg _ P.openCollars_subset _ P.hasEulerChar_openCollars)).1
    (himg S subset_rfl a ha) P.hasEulerChar_iUnion_band
  convert hF' using 1
  omega

/-- If the curves of a cutting map of a connected surface are a cut system, then this cannot be
extended. -/
theorem not_isPreconnected_compl_sdiff {g : ℕ} {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {emb : S.carrier → X} (hemb : IsEmbedding emb)
    (hF : range emb = F) {x : Fin g → SimpleClosedCurve (𝓡 2) S.carrier} (hx : IsCutSystem x)
    (P : CuttingMap U F fun i => emb '' (x i).range)
    (γ : SimpleClosedCurve (𝓡 2) S.carrier) (hγ : ∀ i, Disjoint (x i).range γ.range) :
    ¬IsPreconnected ((⋃ i, (x i).range)ᶜ \ γ.range) := by
  subst hF
  exact hx.not_isPreconnected_compl_sdiff ((P.hasEulerChar
    (isCompact_range hemb.continuous).isClosed).of_homeomorph hemb.toHomeomorph.symm) γ hγ

end CuttingMap

end Canon
