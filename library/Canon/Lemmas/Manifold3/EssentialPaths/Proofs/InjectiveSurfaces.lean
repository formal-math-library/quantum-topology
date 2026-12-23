/-
Essential surfaces and injectivity on fundamental groups in a 3-manifold bounded by a torus.
-/
import Canon.Bridge.Proofs.Slope.OrientableSlope
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.Knot.ExteriorOrientable
import Canon.Lemmas.Links2.Proofs.ThreeManifold.EssentialSurface

/-!
# Essential surfaces and injectivity on fundamental groups

A two-sided surface of a compact oriented 3-manifold bounded by a torus, such as the exterior of a
knot, is essential exactly when it is injective on fundamental groups and no component of it is an
annulus whose crossing arc can be moved into the torus with its ends fixed.

A path of an injective surface between two boundary points that is homotopic to a path of the torus
conjugates the boundary circles at its ends, because the two circles are freely homotopic in the
torus or one of them is null-homotopic.  So its ends are on one circle, along which it can be moved,
or it crosses a component that is an annulus.

## Main results

* `Manifold3.isEssentialSurface_iff_of_isTwoSided`
* `Manifold3.isEssentialSurface_iff_isBoundaryIncompressibleRel`: surfaces of any kind.
* `Knot.Tube.isEssentialSurface_iff_isPi1Injective_of_exterior`: surfaces of a knot exterior without
  annuli.
-/

open Set Function Topology Published2.Links.ThreeManifold
open scoped unitInterval
open FundamentalGroup (circleLoop)

namespace Manifold3

/-- A circle parametrised from one of its points. -/
theorem exists_circle_apply_one {X : Type*} [TopologicalSpace X] (c : C(Circle, X)) {x : X}
    (hx : x ∈ range c) : ∃ d : C(Circle, X), d 1 = x ∧ range d = range c ∧
      (Injective c → Injective d) ∧ d.Homotopic c := by
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨w, rfl⟩ := hx
  let γ := PathConnectedSpace.somePath w 1
  have h : (ContinuousMap.mulLeft w).Homotopic (.id Circle) :=
    ⟨{ toFun := fun p => γ p.1 * p.2
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp }⟩
  exact ⟨c.comp (.mulLeft w), by simp, (Homeomorph.mulLeft w).surjective.range_comp c,
    fun hc => hc.comp (mul_right_injective w), (ContinuousMap.Homotopic.refl c).comp h⟩

/-- Of two disjoint circles of the torus one is null-homotopic, or they are freely homotopic in
suitable parametrisations from given points. -/
theorem exists_homotopic_circles {c d : C(Circle, Circle × Circle)} (hc : Injective c)
    (hd : Injective d) (hcd : Disjoint (range c) (range d)) {a b : Circle × Circle}
    (ha : a ∈ range c) (hb : b ∈ range d) :
    ∃ c' d' : C(Circle, Circle × Circle), Injective c' ∧ Injective d' ∧ range c' = range c ∧
      range d' = range d ∧ c' 1 = a ∧ d' 1 = b ∧
      (c'.Nullhomotopic ∨ d'.Nullhomotopic ∨ c'.Homotopic d') := by
  suffices ∃ c₁ d₁ : C(Circle, Circle × Circle), Injective c₁ ∧ Injective d₁ ∧
      range c₁ = range c ∧ range d₁ = range d ∧
      (c₁.Nullhomotopic ∨ d₁.Nullhomotopic ∨ c₁.Homotopic d₁) by
    obtain ⟨c₁, d₁, hc₁, hd₁, hcr, hdr, h⟩ := this
    obtain ⟨c', hc'1, hc'r, hc', hcc'⟩ := exists_circle_apply_one c₁ (hcr.symm ▸ ha)
    obtain ⟨d', hd'1, hd'r, hd', hdd'⟩ := exists_circle_apply_one d₁ (hdr.symm ▸ hb)
    exact ⟨c', d', hc' hc₁, hd' hd₁, hc'r.trans hcr, hd'r.trans hdr, hc'1, hd'1,
      h.imp (fun ⟨x, hx⟩ => ⟨x, hcc'.trans hx⟩) (.imp (fun ⟨x, hx⟩ => ⟨x, hdd'.trans hx⟩)
        fun h => hcc'.trans (h.trans hdd'.symm))⟩
  by_cases hc0 : c.Nullhomotopic
  · exact ⟨c, d, hc, hd, rfl, rfl, .inl hc0⟩
  by_cases hd0 : d.Nullhomotopic
  · exact ⟨c, d, hc, hd, rfl, rfl, .inr (.inl hd0)⟩
  obtain ⟨r, hr⟩ := Canon.exists_ofRat_isRepresentedBy
    ⟨c, (c.continuous.isClosedEmbedding hc).isEmbedding, rfl, hc0⟩
  have hr' := hr.of_disjoint ⟨d, (d.continuous.isClosedEmbedding hd).isEmbedding, rfl, hd0⟩ hcd
  obtain ⟨p, q, hpq, he⟩ : ∃ (p q : ℤ) (h : IsCoprime p q),
      Canon.Slope.ofRat r = Canon.Slope.ofCoprime p q h := by
    induction r using OnePoint.rec with
    | infty => exact ⟨1, 0, isCoprime_one_left, rfl⟩
    | coe r => exact ⟨r.num, r.den, Rat.isCoprime_num_den r, rfl⟩
  obtain ⟨c₁, hc₁, hcr, ⟨H₁⟩, ⟨H₂⟩⟩ := Knot.exists_parametrisation_of_isRepresentedBy (he ▸ hr)
  obtain ⟨d₁, hd₁, hdr, ⟨G₁⟩, ⟨G₂⟩⟩ := Knot.exists_parametrisation_of_isRepresentedBy (he ▸ hr')
  exact ⟨c₁, d₁, hc₁, hd₁, hcr, hdr, .inr (.inr
    ⟨(H₁.symm.trans G₁).prodMk (H₂.symm.trans G₂)⟩)⟩

/-- Paths with the same ends are homotopic if the loops at one end are null-homotopic. -/
theorem homotopic_of_forall_loop {X : Type*} [TopologicalSpace X] {x y : X}
    (h : (∀ l : Path x x, l.Homotopic (.refl x)) ∨ ∀ l : Path y y, l.Homotopic (.refl y))
    (p q : Path x y) : p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq]
  rcases h with h | h
  · have h' := Path.Homotopic.Quotient.eq.2 (h (p.trans q.symm))
    calc Path.Homotopic.Quotient.mk p =
          (Path.Homotopic.Quotient.mk (p.trans q.symm)).trans (.mk q) := by simp
      _ = _ := by rw [h']; simp
  · have h' := Path.Homotopic.Quotient.eq.2 (h (q.symm.trans p))
    calc Path.Homotopic.Quotient.mk p =
          (Path.Homotopic.Quotient.mk q).trans (.mk (q.symm.trans p)) := by
            simp [← Path.Homotopic.Quotient.trans_assoc]
      _ = _ := by rw [h']; simp

section Surface

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) {S : Set M}
  (hSp : TopManifold.IsProperSubmanifold 3 2 S) {q : S × ℝ → M} (hq : Continuous q)
  (hqi : Injective q) (hinj : IsPi1Injective S) {T : Circle × Circle → M} (hT : IsEmbedding T)
  (hTr : range T = TopManifold.boundary 3 M)

include hM o hSp hq hqi hinj hT hTr in
/-- Loops at a boundary circle that is null-homotopic in the torus are null-homotopic. -/
theorem homotopic_refl_of_nullhomotopic {c : C(Circle, Circle × Circle)} (hc : Injective c)
    (hcS : ∀ z, T (c z) ∈ S) (h0 : c.Nullhomotopic)
    (l : Path (⟨T (c 1), hcS 1⟩ : S) ⟨T (c 1), hcS 1⟩) : l.Homotopic (.refl _) := by
  have hS := hSp.isTopologicalManifold hM
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSp.2.1.isCompact
  let c' := liftCurve hT.continuous c hcS
  let i : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 (g : FundamentalGroup Circle 1) : FundamentalGroup.map c' 1 g = 1 := hinj (c' 1) <| by
    have h2 := FundamentalGroup.map_eq_one_of_nullhomotopic (i.comp c')
      (h0.comp_right ⟨T, hT.continuous⟩) 1 g
    rw [FundamentalGroup.map_comp_apply] at h2
    exact h2.trans (map_one _).symm
  have h2 (p : Path (1 : Circle) 1) : (p.map c'.continuous).Homotopic (.refl (c' 1)) :=
    Quotient.exact (h1 (FundamentalGroup.fromPath (.mk p)))
  obtain ⟨p, hp⟩ := exists_homotopic_map hS hM o hq hqi (c := c')
    (fun z w e => hc (hT.injective (congrArg Subtype.val e)))
    (range_subset_iff.2 fun z => (hSp.mem_boundary_subtype_iff _).2 (hTr ▸ mem_range_self _)) l
    <| by
      have h3 : (circleLoop c').Homotopic (.refl _) := h2 (circleLoop (.id Circle))
      exact (h3.hcomp (.refl l)).trans (.trans ⟨(Path.Homotopy.reflTrans l).trans
        (Path.Homotopy.transRefl l).symm⟩ ((Path.Homotopic.refl l).hcomp h3.symm))
  exact hp.trans (h2 p)

/-- A path across an annulus continued along the end of the annulus is a crossing arc. -/
theorem exists_homotopic_crossing_arc {z w : Circle} (α : Path (z, (0 : I)) (w, 1)) :
    ∃ (τ : Path (w, (1 : I)) (z, 1)) (γ : Path (z, (0 : I)) (z, 1)), (∀ t, (τ t).2 = 1) ∧
      (∀ t, γ t = (z, t)) ∧ (α.trans τ).Homotopic γ := by
  let i : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  refine ⟨(α.map continuous_fst).symm.prod (.refl 1), (Path.refl z).prod i, fun t => rfl,
    fun t => rfl, ?_⟩
  obtain ⟨H⟩ : ((α.map continuous_snd).trans (.refl 1)).Homotopic i :=
    SimplyConnectedSpace.paths_homotopic _ _
  have e : α.trans ((α.map continuous_fst).symm.prod (.refl 1)) =
      ((α.map continuous_fst).trans (α.map continuous_fst).symm).prod
        ((α.map continuous_snd).trans (.refl 1)) :=
    (Path.trans_prod_eq_prod_trans (α.map continuous_fst) _ (α.map continuous_snd) _)
  rw [e]
  exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTransSymm _).symm H⟩

include hM o hSp hq hqi hinj hT hTr in
/-- A path of the surface between two boundary points that is homotopic in the manifold to a path of
the boundary is homotopic in the surface to a path of its boundary, or else a component is an
annulus with a crossing arc that is homotopic in the manifold to a path of the boundary. -/
theorem exists_boundary_path_or_annulus (hP : Canon.IsProperlyEmbeddedSurface S)
    {a b : Circle × Circle} {ha : T a ∈ S} {hb : T b ∈ S}
    (α : Path (⟨T a, ha⟩ : S) ⟨T b, hb⟩) {β : Path a b}
    (h : (α.map continuous_subtype_val).Homotopic (β.map hT.continuous)) :
    (∃ α' : Path (⟨T a, ha⟩ : S) ⟨T b, hb⟩,
      (∀ t, (α' t : M) ∈ TopManifold.boundary 3 M) ∧ α.Homotopic α') ∨
    ∃ (e : Circle × I → S) (z : Circle) (γ : Path (e (z, 0)) (e (z, 1)))
      (δ : Path (e (z, 0) : M) (e (z, 1))), IsOpenEmbedding e ∧ (∀ t, γ t = e (z, t)) ∧
      range δ ⊆ TopManifold.boundary 3 M ∧ (γ.map continuous_subtype_val).Homotopic δ := by
  have hS := hSp.isTopologicalManifold hM
  have := hS.t2Space
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSp.2.1.isCompact
  have hTc := hT.continuous
  obtain ⟨k, hk, hkr⟩ := exists_embedding_range_eq hM hP hT hTr ha
  obtain ⟨l, hl, hlr⟩ := exists_embedding_range_eq hM hP hT hTr hb
  have hak : a ∈ range k := hkr ▸ mem_connectedComponentIn ha
  have hbl : b ∈ range l := hlr ▸ mem_connectedComponentIn hb
  have hmem {c : C(Circle, Circle × Circle)} {x : Circle × Circle}
      (hc : range c = connectedComponentIn (T ⁻¹' S) x) (z : Circle) : T (c z) ∈ S :=
    connectedComponentIn_subset (T ⁻¹' S) x (hc.subset (mem_range_self z))
  by_cases hbk : b ∈ range k
  · -- on one circle
    obtain ⟨c, rfl, hcr, hc, -⟩ := exists_circle_apply_one k hak
    obtain ⟨w, rfl⟩ := hcr.symm.subset hbk
    exact .inl (exists_homotopic_of_boundary hM o hSp.2.1.isCompact hSp hq hqi hinj hT hTr
      (hc hk.injective) (hmem (hcr.trans hkr)) α h)
  · -- on two circles
    have hkl : Disjoint (range k) (range l) := by
      rw [hkr, hlr]
      refine disjoint_left.2 fun x hx hx' => hbk ?_
      rw [hkr, connectedComponentIn_eq hx, ← connectedComponentIn_eq hx']
      exact mem_connectedComponentIn hb
    obtain ⟨c, d, hc, hd, hcr, hdr, rfl, rfl, hcd⟩ :=
      exists_homotopic_circles hk.injective hl.injective hkl hak hbl
    have hcS := hmem (hcr.trans hkr)
    have hdS := hmem (hdr.trans hlr)
    have hconj : ((circleLoop (liftCurve hTc c hcS)).trans α).Homotopic
        (α.trans (circleLoop (liftCurve hTc d hdS))) := by
      rcases hcd with h0 | h0 | h0
      · exact homotopic_of_forall_loop (.inl (homotopic_refl_of_nullhomotopic hM o hSp hq hqi hinj
          hT hTr hc hcS h0)) _ _
      · exact homotopic_of_forall_loop (.inr (homotopic_refl_of_nullhomotopic hM o hSp hq hqi hinj
          hT hTr hd hdS h0)) _ _
      · exact circleLoop_trans_homotopic_liftCurve hinj hTc hcS hdS h0 α h
    have hbd (x : Circle × Circle) (hx : T x ∈ S) : (⟨T x, hx⟩ : S) ∈ TopManifold.boundary 2 S :=
      (hSp.mem_boundary_subtype_iff _).2 (hTr ▸ mem_range_self x)
    obtain ⟨e, he, he0, he1⟩ := exists_isOpenEmbedding_annulus hS hM o hq hqi
      (c := liftCurve hTc c hcS) (d := liftCurve hTc d hdS)
      (fun z w e => hc (hT.injective (congrArg Subtype.val e)))
      (fun z w e => hd (hT.injective (congrArg Subtype.val e)))
      (range_subset_iff.2 fun z => hbd _ _) (range_subset_iff.2 fun z => hbd _ _)
      (disjoint_left.2 (by
        rintro _ ⟨z, rfl⟩ ⟨w, h⟩
        exact disjoint_left.1 hkl (hcr ▸ mem_range_self z)
          (hdr ▸ ⟨w, hT.injective (congrArg Subtype.val h)⟩))) α hconj
    obtain ⟨z, hz : e (z, 0) = ⟨T (c 1), hcS 1⟩⟩ := he0.superset (mem_range_self 1)
    obtain ⟨w, hw : e (w, 1) = ⟨T (d 1), hdS 1⟩⟩ := he1.superset (mem_range_self 1)
    obtain ⟨α₁, hα₁⟩ := exists_path_of_isOpenEmbedding he α hz hw
    obtain ⟨τ, γ, hτ, hγ, hh⟩ := exists_homotopic_crossing_arc α₁
    let f : C(Circle × I, M) := ⟨fun p => e p, continuous_subtype_val.comp he.continuous⟩
    have hz' : f (z, 0) = T (c 1) := congrArg Subtype.val hz
    have hw' : f (w, 1) = T (d 1) := congrArg Subtype.val hw
    refine .inr ⟨e, z, γ.map he.continuous,
      ((β.map hTc).cast hz' hw').trans (τ.map f.continuous), he, fun t => congrArg e (hγ t), ?_, ?_⟩
    · rw [Path.trans_range]
      refine union_subset (range_subset_iff.2 fun t => hTr ▸ mem_range_self (β t))
        (range_subset_iff.2 fun t => ?_)
      obtain ⟨u, hu⟩ := he1.subset (mem_range_self (τ t).1)
      have h1 : τ t = ((τ t).1, 1) := Prod.ext rfl (hτ t)
      show (e (τ t) : M) ∈ _
      rw [h1, ← hu]
      exact hTr ▸ mem_range_self (d u)
    · have h1 := hh.symm.map f
      rw [Path.map_trans] at h1
      refine h1.trans (Path.Homotopic.hcomp ?_ (.refl _))
      have h2 : α₁.map f.continuous = (α.map continuous_subtype_val).cast hz' hw' :=
        Path.ext (funext fun t => congrArg Subtype.val (hα₁ t))
      exact h2 ▸ h.pathCast hz' hw'

end Surface

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
  {T : Circle × Circle → M} (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M)
  {S : Set M} (hS : IsProperlyEmbeddedSurface S)

include hM o hT hTr hS

/-- A two-sided surface that is injective on fundamental groups is boundary-incompressible for
paths, or else a component is an annulus parallel into the boundary. -/
theorem isBoundaryIncompressibleRel_or_exists_annulus (h2 : IsTwoSided S)
    (hinj : IsPi1Injective S) : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S ∨
      ∃ (e : Circle × I → S) (z : Circle) (γ : Path (e (z, 0)) (e (z, 1)))
        (δ : Path (e (z, 0) : M) (e (z, 1))), IsOpenEmbedding e ∧ (∀ t, γ t = e (z, t)) ∧
        range δ ⊆ TopManifold.boundary 3 M ∧ (γ.map continuous_subtype_val).Homotopic δ := by
  refine or_iff_not_imp_right.2 fun hA => ?_
  have h2' := h2.toOther hM (TopManifold.IsProperSubmanifold.isTopologicalManifold hS hM)
  have hP := TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface hS h2 hM
  obtain ⟨w, hw, -⟩ := h2'
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  rintro ⟨x, hxS⟩ ⟨y, hyS⟩ α hx hy ⟨β, hβ, hαβ⟩
  obtain ⟨a, rfl⟩ : x ∈ range T := hTr ▸ hx
  obtain ⟨b, rfl⟩ : y ∈ range T := hTr ▸ hy
  obtain ⟨β', rfl⟩ := exists_path_map_eq hT (hβ.trans hTr.ge)
  refine (exists_boundary_path_or_annulus hM o hS (q := fun z => w (z.1, φ z.2))
    (hw.continuous.comp (by fun_prop)) (fun x y h => ?_) hinj hT hTr hP α hαβ).resolve_right hA
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hw.injective h)
  exact Prod.ext h1 (φ.injective h2)

/-- **Essential surfaces and fundamental groups.**  Let `M` be a compact oriented 3-manifold bounded
by a torus, such as the exterior of a knot.  A two-sided surface properly embedded in `M` is
essential exactly when it is injective on fundamental groups and no component of it is an annulus
parallel into the boundary: the arc `γ` across an annulus can never be moved, with its ends fixed,
to a path `δ` of the boundary torus. -/
theorem isEssentialSurface_iff_of_isTwoSided (hne : S.Nonempty) (h2 : IsTwoSided S) :
    IsEssentialSurface S ↔ IsPi1Injective S ∧
      ∀ (e : Circle × I → S) (z : Circle) (γ : Path (e (z, 0)) (e (z, 1)))
        (δ : Path (e (z, 0) : M) (e (z, 1))), IsOpenEmbedding e → (∀ t, γ t = e (z, t)) →
        range δ ⊆ TopManifold.boundary 3 M → ¬ (γ.map continuous_subtype_val).Homotopic δ := by
  have hSm := TopManifold.IsProperSubmanifold.isTopologicalManifold hS hM
  have hP := TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface hS h2 hM
  have hiff := isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther hP
    (h2.toOther hM hSm)
  constructor
  · rintro ⟨-, -, htwo, -, -⟩
    obtain ⟨hl, hb⟩ := htwo h2
    refine ⟨hiff.1 hl, fun e z γ δ he hγ hδ hh => ?_⟩
    have := hSm.t2Space
    have hbd (x : Circle × I) : (e x : M) ∈ TopManifold.boundary 3 M ↔ x.2 = 0 ∨ x.2 = 1 := by
      rw [← hS.mem_boundary_subtype_iff, TopManifold.mem_boundary_iff_of_isOpenEmbedding he,
        TopManifold.boundary_circle_prod_unitInterval, mem_ofPred_eq]
    obtain ⟨a, ha⟩ : (e (z, 0) : M) ∈ range T := hTr ▸ (hbd _).2 (.inl rfl)
    obtain ⟨b, hb'⟩ : (e (z, 1) : M) ∈ range T := hTr ▸ (hbd _).2 (.inr rfl)
    have haS : T a ∈ S := ha ▸ (e (z, 0)).2
    have hbS : T b ∈ S := hb' ▸ (e (z, 1)).2
    obtain ⟨β, hβ⟩ := exists_path_map_eq hT (β := δ.cast ha hb') (hδ.trans hTr.ge)
    have hmem := hb.mem_connectedComponentIn hM hS hT hTr (ha := haS) (hb := hbS)
      (α := γ.cast (Subtype.ext ha) (Subtype.ext hb')) (β := β)
      (fun s t h => by simpa [hγ, he.injective.eq_iff] using h) (hβ ▸ hh.pathCast ha hb')
    -- the curve between the ends crosses the middle of the annulus
    let C : Set S := Subtype.val ⁻¹' (T '' connectedComponentIn (T ⁻¹' S) a)
    have hC : IsPreconnected C := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (image_subset_iff.2 (connectedComponentIn_subset _ _))]
      exact isPreconnected_connectedComponentIn.image T hT.continuous.continuousOn
    have hC0 : e (z, 0) ∈ C := ⟨a, mem_connectedComponentIn haS, ha⟩
    have hCe : C ⊆ range e := hC.subset_isClopen
      ⟨(isCompact_range he.continuous).isClosed, he.isOpen_range⟩ ⟨_, hC0, mem_range_self _⟩
    have hC' : IsPreconnected (e ⁻¹' C) := by
      rwa [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset hCe]
    obtain ⟨x, hx, hx2⟩ := (hC'.image Prod.snd continuous_snd.continuousOn).Icc_subset
      ⟨_, hC0, rfl⟩ ⟨_, ⟨b, hmem, hb'⟩, rfl⟩ (show (⟨1 / 2, by norm_num, by norm_num⟩ : I) ∈
        Icc 0 1 from ⟨unitInterval.nonneg', unitInterval.le_one'⟩)
    obtain ⟨y, -, hy⟩ := hx
    rcases (hbd x).1 (hTr ▸ ⟨y, hy⟩) with h | h <;>
      exact absurd (congrArg Subtype.val (hx2.symm.trans h)) (by norm_num)
  · rintro ⟨hinj, hA⟩
    exact ⟨hS, hne, fun _ => ⟨hiff.2 hinj,
      ((isBoundaryIncompressibleRel_or_exists_annulus hM o hT hTr hS h2 hinj).resolve_right
        fun ⟨e, z, γ, δ, he, hγ, hδ, h⟩ => hA e z γ δ he hγ hδ h)
        |>.isBoundaryIncompressible_of_isProperSubmanifold hS rfl⟩, fun h => absurd h2 h, hM⟩

/-- **Essential surfaces, one-sided or not**, of a compact oriented 3-manifold bounded by a torus
are those that are injective on fundamental groups and boundary-incompressible for all paths. -/
theorem isEssentialSurface_iff_isBoundaryIncompressibleRel (hne : S.Nonempty) :
    IsEssentialSurface S ↔
      IsPi1Injective S ∧ IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  refine ⟨fun h => ?_, fun ⟨hinj, hb⟩ =>
    ((isEssentialSurface_iff_isPi1Injective hM).2
      ⟨hS, hne, hinj, hb⟩).1⟩
  have key {D : Set M} (hD : IsEssentialSurface D) (h2 : IsTwoSided D) :
      IsPi1Injective D ∧ IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) D := by
    obtain ⟨hinj, hA⟩ := (isEssentialSurface_iff_of_isTwoSided hM o hT hTr hD.1 hD.2.1 h2).1 hD
    exact ⟨hinj, (isBoundaryIncompressibleRel_or_exists_annulus hM o hT hTr hD.1 h2
      hinj).resolve_right fun ⟨e, z, γ, δ, he, hγ, hδ, h⟩ => hA e z γ δ he hγ hδ h⟩
  by_cases h2 : IsTwoSided S
  · exact key h h2
  obtain ⟨D, hSD, hDp, hl, hb⟩ := h.2.2.2.1 h2
  have hD2 := (hSD.isTwoSided_other hM.toOther hDp).toManifold3
  have hDne : D.Nonempty := by
    obtain ⟨τ, g, -, -, -, -, -, -, hgS, -⟩ := hSD
    obtain ⟨x, -⟩ := hgS.superset hne.some_mem
    exact ⟨x, x.2⟩
  obtain ⟨h1, h3⟩ := key ⟨hDp, hDne, fun _ => ⟨hl, hb⟩, fun h => absurd hD2 h, hM⟩ hD2
  exact ⟨(isPi1Injective_iff_of_isTubularBoundary hSD).2 h1,
    (isBoundaryIncompressibleRel_iff_of_isTubularBoundary hS hDp hSD).2 h3⟩

end Manifold3

open scoped Manifold in
/-- **Essential surfaces of a knot exterior.**  An orientable surface properly embedded in the
exterior of a knot, no component of which is an annulus, is essential exactly when it is injective
on fundamental groups. -/
theorem Knot.Tube.isEssentialSurface_iff_isPi1Injective_of_exterior
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Knot.Tube K)
    {S : Set ↥N.exterior} (hS : Manifold3.IsProperlyEmbeddedSurface S) (hne : S.Nonempty)
    (h2 : Manifold3.IsTwoSided S) (hA : ∀ e : Circle × I → S, ¬ IsOpenEmbedding e) :
    Manifold3.IsEssentialSurface S ↔ Manifold3.IsPi1Injective S := by
  have : CompactSpace ↥N.exterior := isCompact_iff_compactSpace.1 N.isCompact_exterior
  obtain ⟨o⟩ := N.nonempty_orientation_exterior
  obtain ⟨e⟩ := N.nonempty_homeomorph_boundary_exterior
  refine (Manifold3.isEssentialSurface_iff_of_isTwoSided N.isTopologicalManifold_exterior o
    (T := fun x => e.symm x) (IsEmbedding.subtypeVal.comp e.symm.isEmbedding) ?_ hS hne h2).trans
      (and_iff_left fun e' _ _ _ he => absurd he (hA e'))
  rw [range_comp' Subtype.val e.symm, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
