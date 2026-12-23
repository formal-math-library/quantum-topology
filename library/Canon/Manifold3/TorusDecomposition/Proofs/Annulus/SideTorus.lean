/-
The part of the cut manifold behind a side torus of an essential annulus.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Absorb
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Frame
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SideRegion
import Canon.Manifold3.TorusDecomposition.Proofs.EssentialAnnulus

/-!
# The part behind a side torus

In a geometrically atoroidal piece cut along an essential annulus, the component at a side torus
holds no other side and is a solid torus or the product of a torus with the interval with the side
torus as one end.

Route: the side torus pushed along a collar of the cut manifold is a torus of the interior which
carries the core, so it bounds a region of one of the two shapes away from the band; the
component is the collar with this region.

## Main results

* `NormalSurfaces.AnnulusCut.IsBand.isOpenEmbedding_interior_cut`
* `NormalSurfaces.AnnulusCut.IsBand.exists_levels`
* `NormalSurfaces.AnnulusCut.exists_homeomorph_absorbed`
* `NormalSurfaces.AnnulusCut.connectedComponentIn_eq_union`
* `NormalSurfaces.AnnulusCut.exists_homeomorph_region`
* `NormalSurfaces.AnnulusCut.exists_model_of_sideTorus`
-/

noncomputable section

open Set Function Topology Metric Manifold3
open NormalSurfaces.TorusUniqueness
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

/-- The interior of the cut manifold is the interior of the space less the closed band. -/
theorem IsBand.isOpenEmbedding_interior_cut (hc : IsBand c)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) :
    IsOpenEmbedding (fun y : Canon.manifoldInterior 3 (cut c) => ((y : cut c) : X)) ∧
      range (fun y : Canon.manifoldInterior 3 (cut c) => ((y : cut c) : X)) =
        Canon.manifoldInterior 3 X \ c '' {q | |q.2| ≤ 1} := by
  have := hM.t2Space
  have hr : range (fun y : Canon.manifoldInterior 3 (cut c) => ((y : cut c) : X)) =
      Canon.manifoldInterior 3 X \ c '' {q | |q.2| ≤ 1} := by
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      have hb : y ∉ Canon.manifoldBoundary 3 (cut c) := fun h => h hy
      rw [hc.mem_boundary_cut_iff hM, not_or] at hb
      refine ⟨not_not.1 hb.1, fun ⟨q, hq, h⟩ => hb.2 ⟨q, ?_, h⟩⟩
      exact le_antisymm hq (hc.mem_cut_iff.1 (h ▸ y.2))
    · rintro ⟨hz, hzb⟩
      let y : cut c := ⟨z, fun ⟨q, hq, h⟩ => hzb ⟨q, (show |q.2| < 1 from hq).le, h⟩⟩
      refine ⟨⟨y, not_not.1 fun h => ?_⟩, rfl⟩
      rcases (hc.mem_boundary_cut_iff hM).1 h with h1 | ⟨q, hq, h1⟩
      · exact h1 hz
      · exact hzb ⟨q, (hq : _ = _).le, h1⟩
  refine ⟨⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩, hr⟩
  rw [hr]
  exact Canon.isOpen_manifoldInterior.sdiff hc.isCompact_closedBand.isClosed

/-- **Levels beside a part of the boundary of the cut manifold**: a collar read in the space, open
in its levels, and the open product around the middle level, which lies in the interior off the
band. -/
theorem IsBand.exists_levels [CompactSpace X] (hc : IsBand c)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    {B : Set (Canon.manifoldBoundary 3 (cut c))} (hB : IsClopen B) :
    ∃ (κ : Canon.manifoldBoundary 3 (cut c) × ℝ → X) (e : B × ℝ → X),
      Continuous κ ∧ InjOn κ (univ ×ˢ Icc (0 : ℝ) (3 / 4)) ∧ (∀ q, κ q ∈ cut c) ∧
      (∀ b, κ (b, 0) = (b : cut c)) ∧
      (∀ b : Canon.manifoldBoundary 3 (cut c), ∀ t ∈ Icc (0 : ℝ) (3 / 4),
        κ (b, t) ∈ c '' {q | |q.2| = 1} → t = 0) ∧
      IsOpen (Subtype.val ⁻¹' (κ '' (B ×ˢ Ico 0 (1 / 2))) : Set (cut c)) ∧
      IsOpen (κ '' (B ×ˢ Ioo 0 (1 / 2))) ∧ IsOpenEmbedding e ∧
      range e ⊆ Canon.manifoldInterior 3 X \ c '' {q | |q.2| ≤ 1} ∧
      ∀ b : B, e (b, 0) = κ (b.1, 1 / 4) := by
  have := hM.t2Space
  have hcut := hc.isTopologicalManifoldWithBoundary_cut hM
  have : CompactSpace (cut c) := isCompact_iff_compactSpace.1 hc.isClosed_cut.isCompact
  have := hcut.t2Space
  obtain ⟨C⟩ := hcut.nonempty_collarPush
  let κ : Canon.manifoldBoundary 3 (cut c) × ℝ → X := fun q =>
    (C.collar (q.1, ⟨max 0 (min q.2 (3 / 4)), le_max_left _ _,
      max_lt one_pos (min_lt_of_right_lt (by norm_num))⟩) : cut c)
  have hκ : Continuous κ := continuous_subtype_val.comp (C.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk ((continuous_const.max (continuous_snd.min continuous_const)).subtype_mk
      _)))
  have hκv : ∀ (b : Canon.manifoldBoundary 3 (cut c)) (t : Ico (0 : ℝ) 1), (t : ℝ) ≤ 3 / 4 →
      κ (b, t) = C.collar (b, t) := fun b t ht => by
    refine congrArg (fun u => ((C.collar (b, u) : cut c) : X)) (Subtype.ext ?_)
    show max 0 (min (t : ℝ) (3 / 4)) = t
    rw [min_eq_left ht, max_eq_right t.2.1]
  obtain ⟨hji, hjr⟩ := hc.isOpenEmbedding_interior_cut hM
  obtain ⟨ψ, hψ, hψv, -⟩ := TorusFamily.exists_pushIn C (s := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨D, eB, heB, -, -⟩ :=
    TorusFamily.exists_endCut C (ε := 1 / 4) (by norm_num) le_rfl hψ hψv hB
  refine ⟨κ, fun p => ((D.collar (eB p.1, p.2)).1 : cut c), hκ, ?_, fun q => Subtype.prop _,
    fun b => ?_, fun b t ht hbt => ?_, ?_, ?_,
    hji.comp (D.isOpenEmbedding.comp ((eB.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)),
    range_subset_iff.2 fun p => hjr.subset (mem_range_self (D.collar (eB p.1, p.2))), fun b => ?_⟩
  · rintro ⟨b, t⟩ ⟨-, ht⟩ ⟨b', t'⟩ ⟨-, ht'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (C.isOpenEmbedding.injective (Subtype.ext h))
    have h3 := congrArg Subtype.val h2
    simp only [min_eq_left ht.2, min_eq_left ht'.2, max_eq_right ht.1, max_eq_right ht'.1] at h3
    exact Prod.ext h1 h3
  · rw [show κ (b, 0) = ((C.collar (b, ⟨0, by simp⟩) : cut c) : X) from
      hκv b ⟨0, by simp⟩ (by norm_num), C.collar_zero]
  · let t' : Ico (0 : ℝ) 1 := ⟨t, ht.1, by linarith [ht.2]⟩
    exact C.eq_zero_of_mem (b, t')
      ((hc.mem_boundary_cut_iff hM).2 (.inr (hκv b t' ht.2 ▸ hbt)))
  · have : (Subtype.val ⁻¹' (κ '' (B ×ˢ Ico 0 (1 / 2))) : Set (cut c)) =
        C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) < 1 / 2} := by
      ext y
      constructor
      · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, hy⟩
        refine ⟨(b, ⟨t, ht.1, ht.2.trans (by norm_num)⟩), ⟨hb, ht.2⟩, Subtype.ext ?_⟩
        exact (hκv b ⟨t, ht.1, ht.2.trans (by norm_num)⟩ (le_of_lt (ht.2.trans (by norm_num)))
          ).symm.trans hy
      · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
        exact ⟨(b, t), ⟨hb, t.2.1, ht⟩, hκv b t (le_of_lt (ht.trans (by norm_num)))⟩
    rw [this]
    exact C.isOpenEmbedding.isOpenMap _ ((hB.isOpen.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  · have : κ '' (B ×ˢ Ioo 0 (1 / 2)) =
        (fun y : Canon.manifoldInterior 3 (cut c) => ((y : cut c) : X)) ''
        (Subtype.val ⁻¹' (C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) ∈ Ioo 0 (1 / 2)})) := by
      ext y
      constructor
      · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
        let t' : Ico (0 : ℝ) 1 := ⟨t, ht.1.le, ht.2.trans (by norm_num)⟩
        exact ⟨⟨C.collar (b, t'), not_not.1 fun h => ht.1.ne' (C.eq_zero_of_mem (b, t') h)⟩,
          ⟨(b, t'), ⟨hb, ht⟩, rfl⟩, (hκv b t' (le_of_lt (ht.2.trans (by norm_num)))).symm⟩
      · rintro ⟨z, ⟨⟨b, t⟩, ⟨hb, ht⟩, hz⟩, rfl⟩
        exact ⟨(b, t), ⟨hb, ht⟩,
          (hκv b t (le_of_lt (ht.2.trans (by norm_num)))).trans (congrArg Subtype.val hz)⟩
    rw [this]
    exact hji.isOpenMap _ ((C.isOpenEmbedding.isOpenMap _ ((hB.isOpen.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)))).preimage
        continuous_subtype_val)
  · show ((D.collar (eB b, 0)).1 : X) = _
    rw [D.collar_zero, heB, hψv, C.push_boundary (by norm_num) (by norm_num)]
    exact (hκv b.1 ⟨1 / 4, by norm_num, by norm_num⟩ (by norm_num)).symm

/-- A collar between the heights `0` and `1/2`, of which a compact set holds what is above
`1/4` and nothing below, is absorbed: the union is carried onto the set, the height `0` onto the
height `1/4`. -/
theorem exists_homeomorph_absorbed {Y β : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace β] {B : Set β} [CompactSpace B] {κ : β × ℝ → Y} (hκ : Continuous κ)
    (hκi : InjOn κ (univ ×ˢ Icc (0 : ℝ) (3 / 4))) (hopen : IsOpen (κ '' (B ×ˢ Ioo 0 (1 / 2))))
    {V : Set Y} (hV : IsCompact V) (hmid : κ '' (B ×ˢ {1 / 4}) ⊆ V)
    (hhigh : κ '' (B ×ˢ Ioc (1 / 4) (1 / 2)) ⊆ V)
    (hlow : Disjoint (κ '' (B ×ˢ Ico 0 (1 / 4))) V) :
    ∃ H : ↥(κ '' (B ×ˢ Icc 0 (1 / 4)) ∪ V) ≃ₜ V,
      ∀ y, ((H y : Y) ∈ κ '' (B ×ˢ {1 / 4}) ↔ (y : Y) ∈ κ '' (B ×ˢ {0})) := by
  let F' : Set Y := V \ κ '' (B ×ˢ Ioo 0 (1 / 2))
  let ee : B × ℝ → Y := fun p => κ (p.1.1, (2 - p.2) / 4)
  have hee : Continuous ee := hκ.comp (by fun_prop)
  have hlow' : ∀ b ∈ B, ∀ t : ℝ, 0 ≤ t → t < 1 / 4 → κ (b, t) ∉ V := fun b hb t h0 h1 =>
    disjoint_left.1 hlow ⟨(b, t), ⟨hb, h0, h1⟩, rfl⟩
  have hmem : ∀ p : B × ℝ, p.2 ∈ Icc (0 : ℝ) 2 → (ee p ∈ F' ↔ p.2 = 0) := fun p hp => by
    constructor
    · intro h
      by_contra h0
      rcases hp.2.lt_or_eq with h2 | h2
      · exact h.2 ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, by linarith, by
          linarith [hp.1.lt_of_ne' h0]⟩, rfl⟩
      · exact hlow' _ p.1.2 _ (by norm_num [h2]) (by norm_num [h2]) h.1
    · intro h0
      refine ⟨hhigh ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, by norm_num [h0]⟩, rfl⟩,
        fun ⟨q, hq, hqp⟩ => ?_⟩
      have h3 := (Prod.mk.inj (hκi ⟨trivial, hq.2.1.le, by linarith [hq.2.2]⟩
        ⟨trivial, by norm_num [h0]⟩ hqp)).2
      rw [h0] at h3
      linarith [hq.2.2]
  obtain ⟨h, hhF, hhe⟩ := TorusFamily.exists_homeomorph_union_image_halved
    (F := F') (hV.diff hopen) hee (fun p hp q hq he' => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hκi
        ⟨trivial, by constructor <;> linarith [hp.1, hp.2]⟩
        ⟨trivial, by constructor <;> linarith [hq.1, hq.2]⟩ he')
      exact Prod.ext (Subtype.ext h1) (by linarith)) hmem
  have hinto : ∀ b, ∀ hb : b ∈ B, ∀ t : ℝ, ∀ T : Set ℝ, 2 - 4 * t ∈ T →
      κ (b, t) ∈ ee '' {p | p.2 ∈ T} := fun b hb t T ht =>
    ⟨(⟨b, hb⟩, 2 - 4 * t), ht, congrArg κ (Prod.ext rfl (by ring))⟩
  have hA : F' ∪ ee '' {p | p.2 ∈ Icc (0 : ℝ) 2} = κ '' (B ×ˢ Icc 0 (1 / 4)) ∪ V := by
    refine subset_antisymm (union_subset (sdiff_subset.trans subset_union_right) ?_)
      (union_subset ?_ fun y hy => ?_)
    · rintro _ ⟨p, hp, rfl⟩
      rcases le_or_gt ((2 - p.2) / 4) (1 / 4) with h1 | h1
      · exact .inl ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, by linarith [hp.2], h1⟩, rfl⟩
      · exact .inr (hhigh ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, h1, by linarith [hp.1]⟩, rfl⟩)
    · rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
      exact .inr (hinto b hb t _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · by_cases hy' : y ∈ κ '' (B ×ˢ Ioo 0 (1 / 2))
      · obtain ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩ := hy'
        exact .inr (hinto b hb t _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      · exact .inl ⟨hy, hy'⟩
  have hA1 : F' ∪ ee '' {p | p.2 ∈ Icc (0 : ℝ) 1} = V := by
    refine subset_antisymm (union_subset sdiff_subset ?_) fun y hy => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rcases hp.2.eq_or_lt with h1 | h1
      · exact hmid ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, by norm_num [h1]⟩, rfl⟩
      · exact hhigh ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, by linarith, by linarith [hp.1]⟩, rfl⟩
    · by_cases hy' : y ∈ κ '' (B ×ˢ Ioo 0 (1 / 2))
      · obtain ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩ := hy'
        have ht' : 1 / 4 ≤ t := not_lt.1 fun hlt => hlow' b hb t ht.1.le hlt hy
        exact .inr (hinto b hb t _ ⟨by linarith [ht.2], by linarith⟩)
      · exact .inl ⟨hy, hy'⟩
  let H : ↥(κ '' (B ×ˢ Icc 0 (1 / 4)) ∪ V) ≃ₜ V :=
    ((Homeomorph.setCongr hA.symm).trans h).trans (Homeomorph.setCongr hA1)
  refine ⟨H, fun y => ⟨fun hyF => ?_, fun hy => ?_⟩⟩
  · rcases hA.ge y.2 with hy | ⟨p, hp, hpy⟩
    · have : (H y : Y) = y := hhF ⟨y, hA.ge y.2⟩ hy
      rw [this] at hyF
      obtain ⟨q, hq, hqy⟩ := hyF
      exact absurd ⟨q, ⟨hq.1, by rw [show q.2 = 1 / 4 from hq.2]; norm_num⟩, hqy⟩ hy.2
    · have he' : (H y : Y) = ee (p.1, p.2 / 2) := hhe ⟨y, hA.ge y.2⟩ p hp hpy.symm
      rw [he'] at hyF
      obtain ⟨q, hq, hqy⟩ := hyF
      have h3 := (Prod.mk.inj (hκi ⟨trivial, by rw [show q.2 = 1 / 4 from hq.2]; norm_num⟩
        ⟨trivial, by constructor <;> linarith [hp.1, hp.2]⟩ hqy)).2
      rw [show q.2 = 1 / 4 from hq.2] at h3
      exact ⟨(p.1.1, (2 - p.2) / 4), ⟨p.1.2, mem_singleton_iff.2 (by linarith)⟩, hpy⟩
  · obtain ⟨⟨b, t⟩, ⟨hb, rfl : t = 0⟩, hy⟩ := hy
    have hpy : (y : Y) = ee (⟨b, hb⟩, 2) := hy.symm.trans (congrArg κ (Prod.ext rfl (by norm_num)))
    rw [show (H y : Y) = ee (⟨b, hb⟩, (2 : ℝ) / 2) from
      hhe ⟨y, hA.ge y.2⟩ (⟨b, hb⟩, 2) (by norm_num) hpy]
    exact ⟨(b, 1 / 4), ⟨hb, rfl⟩, congrArg κ (Prod.ext rfl (by norm_num))⟩

/-- The core of a band pushed along a family of levels that starts at a side torus is not
null-homotopic. -/
theorem exists_coreLoop_not_nullhomotopic (hc : IsBand c) {a : C(Circle × I, X)}
    (ha : IsEssentialAnnulus a) (hca : ∀ p, c (p, 0) = a p) [T2Space X]
    (Φ : C(Circle × Circle, X)) (hΦ : Injective Φ) {s : ℝ} (hside : side c s ⊆ range Φ)
    (K : C((Circle × Circle) × ℝ, X)) (hK : ∀ k, K (k, 0) = Φ k) :
    ∃ γ : C(Circle, Circle × Circle), (∀ z, Φ (γ z) = c ((z, 0), s)) ∧ ∀ t : ℝ,
      ¬ ContinuousMap.Nullhomotopic
        (⟨fun z => K (γ z, t), by fun_prop⟩ : C(Circle, X)) := by
  have hΦe := (Φ.continuous.isClosedEmbedding hΦ).isEmbedding
  let sideArc : C(Circle, range Φ) := ⟨fun z => ⟨c ((z, 0), s), hside ⟨(z, 0), rfl⟩⟩,
    (hc.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  let γ : C(Circle, Circle × Circle) :=
    ⟨fun z => hΦe.toHomeomorph.symm (sideArc z),
      (Homeomorph.continuous _).comp sideArc.continuous⟩
  have hγ : ∀ z, Φ (γ z) = c ((z, 0), s) := fun z =>
    congrArg Subtype.val (hΦe.toHomeomorph.apply_symm_apply (sideArc z))
  refine ⟨γ, hγ, fun t => ?_⟩
  rintro ⟨y, hy⟩
  refine ha.not_nullhomotopic_rim (e := 0) (.inl rfl) ⟨y, .trans ?_ hy⟩
  exact .trans (g := ⟨fun z => c ((z, 0), s), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩)
    ⟨{ toFun := fun q => c ((q.2, 0), (q.1 : ℝ) * s)
       continuous_toFun := hc.isOpenEmbedding.continuous.comp (by fun_prop)
       map_zero_left := fun z => by
         show c ((z, 0), ((0 : I) : ℝ) * s) = rim a 0 z
         rw [Icc.coe_zero, zero_mul, hca]
         rfl
       map_one_left := fun z => by simp }⟩
    ⟨{ toFun := fun q => K (γ q.2, t * (q.1 : ℝ))
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by simpa [hK] using hγ z
       map_one_left := fun z => by simp }⟩

/-- A component of the boundary that is the range of an embedded torus, with these coordinates. -/
theorem exists_coordinates_of_component {P : Set X} [T2Space X] (Φ : C(Circle × Circle, X))
    (hΦ : Injective Φ) (hP : Canon.IsTopologicalManifoldWithBoundary 3 P) [CompactSpace P]
    (hsub : range Φ ⊆ P) (x : P) (hx : (x : X) ∈ range Φ)
    (hcomp : range Φ = Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 P) x) :
    ∃ (B : Set (Canon.manifoldBoundary 3 P)) (g : Circle × Circle ≃ₜ B),
      IsClopen B ∧ IsPreconnected B ∧ (∀ k, (((g k).1 : P) : X) = Φ k) ∧
        ∀ b : Canon.manifoldBoundary 3 P, b ∈ B ↔ ((b : P) : X) ∈ range Φ := by
  have hmemb : ∀ y : P, (y : X) ∈ range Φ → y ∈ Canon.manifoldBoundary 3 P := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hcomp.subset hy
    obtain rfl : z = y := Subtype.ext hzy
    exact connectedComponentIn_subset _ _ hz
  have := hP.t2Space
  have hbd := hP.isClosedTopologicalManifold_boundary (m := 1)
  have := hbd.compactSpace
  have : LocallyPathConnectedSpace (Canon.manifoldBoundary 3 P) :=
    hbd.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  let B : Set (Canon.manifoldBoundary 3 P) := connectedComponent ⟨x, hmemb x hx⟩
  have hBmem : ∀ b : Canon.manifoldBoundary 3 P, b ∈ B ↔ ((b : P) : X) ∈ range Φ := fun b => by
    rw [hcomp, connectedComponentIn_eq_image (hmemb x hx)]
    exact ⟨fun h => ⟨b, ⟨b, h, rfl⟩, rfl⟩, fun ⟨_, ⟨b', hb', rfl⟩, h⟩ =>
      Subtype.ext (Subtype.ext h) ▸ hb'⟩
  have hB : IsClopen B := isClopen_connectedComponent
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isClosed.isCompact
  let g₀ : Circle × Circle ≃ B := Equiv.ofBijective
    (fun k => ⟨⟨⟨Φ k, hsub (mem_range_self k)⟩, hmemb _ (mem_range_self k)⟩,
      (hBmem _).2 (mem_range_self k)⟩)
    ⟨fun k k' h => hΦ (congrArg (fun b : B => ((b.1 : P) : X)) h), fun ⟨b, hb⟩ => by
      obtain ⟨k, hk⟩ := (hBmem b).1 hb
      exact ⟨k, Subtype.ext (Subtype.ext (Subtype.ext hk))⟩⟩
  exact ⟨B, (show Continuous g₀ from
    ((Φ.continuous.subtype_mk _).subtype_mk _).subtype_mk _).homeoOfEquivCompactToT2, hB,
      isPreconnected_connectedComponent, fun k => rfl, hBmem⟩

/-- The component of a point at height `0` is the lower half of the collar with the region beyond
the middle height, if the upper half lies in that region. -/
theorem connectedComponentIn_eq_union {Z β : Type*} [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace β] {P : Set Z} {B : Set β} (hBc : IsCompact B) (hB : IsPreconnected B)
    {κ : β × ℝ → Z} (hκ : Continuous κ) (hκi : InjOn κ (univ ×ˢ Icc (0 : ℝ) (3 / 4)))
    (hκP : ∀ q, κ q ∈ P) (hopen : IsOpen (Subtype.val ⁻¹' (κ '' (B ×ˢ Ico 0 (1 / 2))) : Set P))
    {V : Set Z} (hV : IsCompact V) (hVo : IsOpen (V \ κ '' (B ×ˢ {1 / 4})))
    (hVc : IsPreconnected (V \ κ '' (B ×ˢ {1 / 4}))) (hVP : V ⊆ P)
    (hhigh : κ '' (B ×ˢ Ioc (1 / 4) (1 / 2)) ⊆ V)
    {b : β} (hb : b ∈ B) :
    connectedComponentIn P (κ (b, 0)) = κ '' (B ×ˢ Icc 0 (1 / 4)) ∪ V := by
  set Y := connectedComponentIn P (κ (b, 0))
  have hlev : ∀ {R : Set ℝ}, R ⊆ Ico 0 (1 / 2) → κ '' (B ×ˢ R) ⊆ Y := fun {R} hR =>
    (image_mono (prod_mono subset_rfl hR)).trans
      (((hB.prod isPreconnected_Ico).image _ hκ.continuousOn).subset_connectedComponentIn
        ⟨(b, 0), ⟨hb, by norm_num⟩, rfl⟩ (image_subset_iff.2 fun q _ => hκP q))
  have hlow : κ '' (B ×ˢ Icc 0 (1 / 4)) ⊆ Y := hlev (Icc_subset_Ico_right (by norm_num))
  have hmidY : κ '' (B ×ˢ {1 / 4}) ⊆ Y :=
    (image_mono (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))).trans hlow
  refine subset_antisymm (fun y hy => ?_) (union_subset hlow fun y hy => ?_)
  · let W : Set P := Subtype.val ⁻¹' (κ '' (B ×ˢ Icc 0 (1 / 4)) ∪ V)
    have hW : W = Subtype.val ⁻¹' (κ '' (B ×ˢ Ico 0 (1 / 2))) ∪
        Subtype.val ⁻¹' (V \ κ '' (B ×ˢ {1 / 4})) := by
      ext z
      constructor
      · rintro (h | h)
        · exact .inl (image_mono (prod_mono subset_rfl (Icc_subset_Ico_right (by norm_num))) h)
        · by_cases hz : (z : Z) ∈ κ '' (B ×ˢ {1 / 4})
          · exact .inl (image_mono (prod_mono subset_rfl
              (singleton_subset_iff.2 (by norm_num))) hz)
          · exact .inr ⟨h, hz⟩
      · rintro (⟨⟨c, t⟩, ⟨hc, ht⟩, hz⟩ | h)
        · rcases le_or_gt t (1 / 4) with h | h
          · exact .inl ⟨(c, t), ⟨hc, ht.1, h⟩, hz⟩
          · exact .inr (hz ▸ hhigh ⟨(c, t), ⟨hc, h, ht.2.le⟩, rfl⟩)
        · exact .inr h.1
    have hclop : IsClopen W :=
      ⟨(((hBc.prod isCompact_Icc).image hκ).union hV).isClosed.preimage continuous_subtype_val,
        hW ▸ hopen.union (hVo.preimage continuous_subtype_val)⟩
    rw [show Y = Subtype.val '' connectedComponent (⟨κ (b, 0), hκP _⟩ : P) from
      connectedComponentIn_eq_image (hκP _)] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hclop.connectedComponent_subset
      (show (⟨κ (b, 0), hκP _⟩ : P) ∈ W from .inl ⟨(b, 0), ⟨hb, by norm_num⟩, rfl⟩) hz
  · by_cases hym : y ∈ κ '' (B ×ˢ {1 / 4})
    · exact hmidY hym
    have hq : κ (b, 3 / 8) ∈ V \ κ '' (B ×ˢ {1 / 4}) := by
      refine ⟨hhigh ⟨(b, 3 / 8), ⟨hb, by norm_num⟩, rfl⟩, fun ⟨p, hp, hpq⟩ => ?_⟩
      have h3 := (Prod.mk.inj (hκi ⟨trivial, by rw [show p.2 = 1 / 4 from hp.2]; norm_num⟩
        ⟨trivial, by norm_num⟩ hpq)).2
      rw [show p.2 = 1 / 4 from hp.2] at h3
      norm_num at h3
    rw [show Y = connectedComponentIn P (κ (b, 3 / 8)) from connectedComponentIn_eq
      (hlev Subset.rfl ⟨(b, 3 / 8), ⟨hb, by norm_num⟩, rfl⟩)]
    exact hVc.subset_connectedComponentIn hq (sdiff_subset.trans hVP) ⟨hy, hym⟩

/-- Of a collar whose height `0` meets a closed band, the part below the middle height and the
band miss a region with the middle height as frontier that does not hold the middle of the band;
the part above lies in it. -/
theorem disjoint_and_subset_of_region [T2Space X] (hc : IsBand c) {β : Type*} [TopologicalSpace β]
    {B : Set β} (hB : IsPreconnected B) {κ : β × ℝ → X} (hκ : Continuous κ)
    (hκi : InjOn κ (univ ×ˢ Icc (0 : ℝ) (3 / 4))) (hopen : IsOpen (κ '' (B ×ˢ Ioo 0 (1 / 2))))
    {p : Circle × I} {s : ℝ} (hs : |s| ≤ 1) {b : β} (hb : b ∈ B) (hbp : κ (b, 0) = c (p, s))
    (hband : Disjoint (c '' {q | |q.2| ≤ 1}) (κ '' (B ×ˢ {1 / 4})))
    {V : Set X} (hV : IsCompact V) (hVo : IsOpen (V \ κ '' (B ×ˢ {1 / 4})))
    (hcl : κ '' (B ×ˢ {1 / 4}) ⊆ closure (V \ κ '' (B ×ˢ {1 / 4})))
    (hnot : ¬ range (fun p => c (p, 0)) ⊆ V) :
    Disjoint (κ '' (B ×ˢ Ico 0 (1 / 4)) ∪ c '' {q | |q.2| ≤ 1}) V ∧
      κ '' (B ×ˢ Ioc (1 / 4) (1 / 2)) ⊆ V := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hlev : ∀ {R : Set ℝ}, R ⊆ Icc 0 (3 / 4) → (1 / 4 : ℝ) ∉ R →
      Disjoint (κ '' (B ×ˢ R)) (κ '' (B ×ˢ {1 / 4})) := fun {R} hR hR' =>
    disjoint_left.2 fun y ⟨q, hq, hqy⟩ ⟨q', hq', hq'y⟩ => by
      have h : q' = q := hκi ⟨trivial, by rw [show q'.2 = 1 / 4 from hq'.2]; norm_num⟩
        ⟨trivial, hR hq.2⟩ (hq'y.trans hqy.symm)
      exact hR' ((show q'.2 = 1 / 4 from hq'.2) ▸ h ▸ hq.2)
  let N : Set X := κ '' (B ×ˢ Ico 0 (1 / 4)) ∪ c '' {q | |q.2| ≤ 1}
  have hband' : IsPreconnected (c '' {q | |q.2| ≤ 1}) := by
    refine IsPreconnected.image ?_ _ hc.isOpenEmbedding.continuous.continuousOn
    rw [show {q : (Circle × I) × ℝ | |q.2| ≤ 1} = univ ×ˢ Icc (-1) 1 by ext; simp [abs_le]]
    exact isPreconnected_univ.prod isPreconnected_Icc
  have hN : IsPreconnected N := IsPreconnected.union (κ (b, 0))
    ⟨(b, 0), ⟨hb, by norm_num⟩, rfl⟩ ⟨(p, s), hs, hbp.symm⟩
    ((hB.prod isPreconnected_Ico).image _ hκ.continuousOn) hband'
  have hNF : Disjoint N (κ '' (B ×ˢ {1 / 4})) := disjoint_union_left.2
    ⟨hlev (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (fun h => lt_irrefl _ h.2), hband⟩
  have hNV : Disjoint N V := disjoint_iff_inter_eq_empty.2 <| not_nonempty_iff_eq_empty.1 fun h =>
    hnot fun y ⟨q, hq⟩ =>
      subset_of_isPreconnected_disjoint hV hVo hN hNF h (.inr ⟨(q, 0), by simp, hq⟩)
  refine ⟨hNV, subset_of_isPreconnected_disjoint hV hVo
    ((hB.prod isPreconnected_Ioc).image _ hκ.continuousOn)
    (hlev (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun h => lt_irrefl _ h.1) ?_⟩
  obtain ⟨v, hvU, hvV⟩ := mem_closure_iff.1 (hcl ⟨(b, 1 / 4), ⟨hb, rfl⟩, rfl⟩) _ hopen
    ⟨(b, 1 / 4), ⟨hb, by norm_num⟩, rfl⟩
  obtain ⟨⟨b', t⟩, ⟨hb', ht⟩, rfl⟩ := hvU
  rcases lt_trichotomy t (1 / 4) with h | h | h
  · exact absurd hvV.1 (disjoint_left.1 hNV (.inl ⟨(b', t), ⟨hb', ht.1.le, h⟩, rfl⟩))
  · exact absurd ⟨(b', t), ⟨hb', h⟩, rfl⟩ hvV.2
  · exact ⟨_, ⟨(b', t), ⟨hb', h, ht.2.le⟩, rfl⟩, hvV.1⟩

/-- **The component at a side torus from a region beside it.**  If every torus of the interior
that is homotopic to the side torus through the inclusion bounds a region without the middle of
the band, the component is a copy of such a region, and it holds no side outside the side
torus. -/
theorem exists_homeomorph_region [CompactSpace X] (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (hc : IsBand c) (Φ : C(Circle × Circle, X)) (hΦ : Injective Φ)
    (hsub : range Φ ⊆ cut c) {s : ℝ} (hs : s = 1 ∨ s = -1) (hside : side c s ⊆ range Φ)
    (hcomp : ∀ x : cut c, (x : X) ∈ range Φ →
      range Φ = Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 (cut c)) x)
    {x : X} (hx : x ∈ range Φ) (R : Set X → Set X → Prop)
    (hregion : ∀ (e : (Circle × Circle) × ℝ → X) (he : IsOpenEmbedding e),
      range e ⊆ Canon.manifoldInterior 3 X →
      (⟨fun k => e (k, 0), he.continuous.comp (by fun_prop)⟩ :
        C(Circle × Circle, X)).Homotopic Φ →
      ∃ V : Set X, IsCompact V ∧ range (fun p => e (p, 0)) ⊆ V ∧
        IsOpen (V \ range fun p => e (p, 0)) ∧ IsPreconnected (V \ range fun p => e (p, 0)) ∧
        range (fun p => e (p, 0)) ⊆ closure (V \ range fun p => e (p, 0)) ∧
        ¬ range (fun p => c (p, 0)) ⊆ V ∧ R V (range fun p => e (p, 0))) :
    (∀ s', (s' = 1 ∨ s' = -1) → connectedComponentIn (cut c) x ∩ side c s' ⊆ range Φ) ∧
    ∃ V F : Set X, R V F ∧ ∃ H : connectedComponentIn (cut c) x ≃ₜ V,
      ∀ y, (H y : X) ∈ F ↔ (y : X) ∈ range Φ := by
  have := hM.t2Space
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hcut := hc.isTopologicalManifoldWithBoundary_cut hM
  have : CompactSpace (cut c) := isCompact_iff_compactSpace.1 hc.isClosed_cut.isCompact
  have := hcut.t2Space
  obtain ⟨B, g, hB, hBconn, hgv, hBmem⟩ := exists_coordinates_of_component Φ hΦ hcut hsub
    ⟨x, hsub hx⟩ hx (hcomp _ hx)
  have := (hcut.isClosedTopologicalManifold_boundary (m := 1)).compactSpace
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isClosed.isCompact
  -- the collar and the pushed torus
  obtain ⟨κ, eL, hκ, hκi, hκcut, hκ0, hκs, hlevo, hlevX, heL, heLr, heL0⟩ :=
    hc.exists_levels hM hB
  let lev : Set ℝ → Set X := fun R => κ '' (B ×ˢ R)
  let e : (Circle × Circle) × ℝ → X := fun p => eL (g p.1, p.2)
  have he : IsOpenEmbedding e := heL.comp ((g.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have hei : range e ⊆ Canon.manifoldInterior 3 X :=
    range_subset_iff.2 fun p => (heLr (mem_range_self _)).1
  have he0 : ∀ k, e (k, 0) = κ ((g k).1, 1 / 4) := fun k => heL0 (g k)
  set F : Set X := range fun p => e (p, 0)
  have hFlev : F = lev {1 / 4} := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨((g k).1, 1 / 4), ⟨(g k).2, rfl⟩, (he0 k).symm⟩
    · rintro ⟨⟨b, t⟩, ⟨hb, rfl : t = 1 / 4⟩, rfl⟩
      exact ⟨g.symm ⟨b, hb⟩, (he0 _).trans (by rw [g.apply_symm_apply])⟩
  obtain ⟨V, hV, hFV, hVo, hVc, hFcl, hanot, hR⟩ := hregion e he hei
    ⟨{ toFun := fun p => κ ((g p.2).1, (1 - (p.1 : ℝ)) * (1 / 4))
       continuous_toFun := by fun_prop
       map_zero_left := fun k => by
         show κ ((g k).1, (1 - ((0 : I) : ℝ)) * (1 / 4)) = e (k, 0)
         rw [he0, Icc.coe_zero, sub_zero, one_mul]
       map_one_left := fun k => by simp [hκ0, hgv] }⟩
  -- the band and the lower levels are on the other side
  have hband : Disjoint (c '' {q | |q.2| ≤ 1}) (lev {1 / 4}) := hFlev ▸ disjoint_right.2 (by
    rintro _ ⟨k, rfl⟩
    exact (heLr (mem_range_self (g k, 0))).2)
  replace hVo : IsOpen (V \ lev {1 / 4}) := hFlev ▸ hVo
  replace hVc : IsPreconnected (V \ lev {1 / 4}) := hFlev ▸ hVc
  replace hFcl : lev {1 / 4} ⊆ closure (V \ lev {1 / 4}) := hFlev ▸ hFcl
  obtain ⟨k₁, hk₁⟩ := hside ⟨((1 : Circle), (0 : I)), rfl⟩
  obtain ⟨hNV, hhigh⟩ := disjoint_and_subset_of_region hc hBconn hκ hκi hlevX
    (p := ((1 : Circle), (0 : I))) (s := s) (by rcases hs with rfl | rfl <;> simp) (g k₁).2
    (by rw [hκ0, hgv, hk₁]) hband hV hVo hFcl hanot
  have hVcut : V ⊆ cut c := fun y hy ⟨q, hq, h⟩ =>
    disjoint_left.1 hNV (.inr ⟨q, (show |q.2| < 1 from hq).le, h⟩) hy
  -- the component
  set Y := connectedComponentIn (cut c) x
  have hY : Y = lev (Icc 0 (1 / 4)) ∪ V := by
    obtain ⟨k, hk⟩ := hx
    rw [show Y = connectedComponentIn (cut c) (κ ((g k).1, 0)) by rw [hκ0, hgv, hk]]
    exact connectedComponentIn_eq_union hB.isClosed.isCompact hBconn hκ hκi hκcut hlevo hV
      hVo hVc hVcut hhigh (g k).2
  refine ⟨fun s' hs' y ⟨hyY, hys⟩ => ?_, V, F, hR, ?_⟩
  · obtain ⟨p, rfl⟩ := hys
    have hb : c (p, s') ∈ c '' {q | |q.2| ≤ 1} := ⟨_, by rcases hs' with rfl | rfl <;> simp, rfl⟩
    obtain ⟨⟨b, t⟩, ⟨hbB, ht⟩, hbt⟩ :=
      (hY.le hyY).resolve_right fun h => disjoint_left.1 hNV (.inr hb) h
    have h0 : t = 0 := hκs b t ⟨ht.1, by linarith [ht.2]⟩
      ⟨(p, s'), by rcases hs' with rfl | rfl <;> simp, hbt.symm⟩
    rw [← hbt, h0, hκ0]
    exact (hBmem b).1 hbB
  obtain ⟨H₀, hH₀⟩ := exists_homeomorph_absorbed hκ hκi hlevX hV (hFlev.ge.trans hFV) hhigh
    (disjoint_union_left.1 hNV).1
  have hzero : lev {0} = range Φ := by
    ext y
    constructor
    · rintro ⟨⟨b, t⟩, ⟨hb, rfl : t = 0⟩, rfl⟩
      rw [hκ0]
      exact (hBmem b).1 hb
    · rintro ⟨k, rfl⟩
      exact ⟨((g k).1, 0), ⟨(g k).2, rfl⟩, by rw [hκ0, hgv]⟩
  exact ⟨(Homeomorph.setCongr hY).trans H₀, fun y => hFlev ▸ hzero ▸ hH₀ _⟩

/-- **Behind a side torus.**  In a geometrically atoroidal piece cut along an essential annulus
the component at a side torus holds no side outside that torus, and it is a solid torus or a
product with that torus as one end. -/
theorem exists_model_of_sideTorus (hX : IsBorderedPiece X) (hg : IsGeomAtoroidal X)
    {a : C(Circle × I, X)} (ha : IsEssentialAnnulus a) (hc : IsBand c)
    (hca : ∀ p, c (p, 0) = a p) (Φ : C(Circle × Circle, X)) (hΦ : Injective Φ)
    (hsub : range Φ ⊆ cut c) {s : ℝ} (hs : s = 1 ∨ s = -1) (hside : side c s ⊆ range Φ)
    (hcomp : ∀ x : cut c, (x : X) ∈ range Φ →
      range Φ = Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 (cut c)) x)
    {x : X} (hx : x ∈ range Φ) :
    (∀ s', (s' = 1 ∨ s' = -1) → connectedComponentIn (cut c) x ∩ side c s' ⊆ range Φ) ∧
    ((∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ connectedComponentIn (cut c) x,
        ∀ p, (φ p : X) ∈ range Φ ↔ ‖(p.1 : ℂ)‖ = 1) ∨
      ∃ e : (Circle × Circle) × I ≃ₜ connectedComponentIn (cut c) x,
        ∀ p, (e p : X) ∈ range Φ ↔ p.2 = 0) := by
  have hM := hX.isIrreducible.1
  have := hM.t2Space
  have := hX.compactSpace
  -- the loop of the core on the torus
  obtain ⟨γ, -, hγn⟩ := exists_coreLoop_not_nullhomotopic hc ha hca Φ hΦ hside
    (Φ.comp ContinuousMap.fst) fun k => rfl
  obtain ⟨hother, V, F, hmodel, H, hH⟩ := exists_homeomorph_region hM hc Φ hΦ hsub hs hside hcomp hx
    (fun V F => (∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ V,
        ∀ p, (φ p : X) ∈ F ↔ ‖(p.1 : ℂ)‖ = 1) ∨
      ∃ φ : (Circle × Circle) × I ≃ₜ V, ∀ p, (φ p : X) ∈ F ↔ p.2 = 0) fun e he hei hhom => by
      obtain ⟨V, hV, hFV, hVo, hVc, hFcl, hanot, hmodel⟩ :=
        exists_region_of_torus hX hg ha he hei γ fun ⟨y, hy⟩ =>
          hγn 0 ⟨y, (hhom.symm.comp (ContinuousMap.Homotopic.refl γ)).trans hy⟩
      exact ⟨V, hV, hFV, hVo, hVc, hFcl,
        by rwa [show (fun p => c (p, 0)) = a from funext hca], hmodel⟩
  refine ⟨hother, ?_⟩
  have hφH : ∀ v : V, ((H.symm v : connectedComponentIn (cut c) x) : X) ∈ range Φ ↔
      (v : X) ∈ F := fun v => by rw [← hH, H.apply_symm_apply]
  exact hmodel.imp (fun ⟨φ, hφ⟩ => ⟨φ.trans H.symm, fun p => (hφH _).trans (hφ p)⟩)
    fun ⟨φ, hφ⟩ => ⟨φ.trans H.symm, fun p => (hφH _).trans (hφ p)⟩

end NormalSurfaces.AnnulusCut

end
