/-
The annulus through a circle that does not separate a boundary surface.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Manifold3.Fibration.Proofs.AnnulusOfCyclic
import Canon.Manifold3.Fibration.Proofs.FibreSurface
import Canon.Manifold3.Fibration.Proofs.NonseparatingCurve
import Canon.Manifold3.Fibration.Proofs.TracedPart
import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.EndClasses
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PullbackLabels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# The annulus through a non-separating circle

In a compact irreducible 3-manifold with a closed boundary surface that carries its fundamental
group, the edges of the tree of a non-separating circle of that surface have cyclic stabilisers.
So the surface dual to the tree with trace a parallel of the circle has an annulus through it,
whose other circle lies in the rest of the boundary.

## Main results

* `Canon.TwoSidedCut.exists_homeomorph_shift`: the middle moved along the collar.
* `Manifold3.exists_annulus_of_boundary_surface`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

/-- A homeomorphism of the space moves the middle of a collar to any height. -/
theorem exists_homeomorph_shift {M : Type*} [TopologicalSpace M] [T2Space M] (D : TwoSidedCut M)
    (a : ℝ) : ∃ g : M ≃ₜ M, ∀ s : D.surface, g (D.collar (s, 0)) = D.collar (s, a) := by
  classical
  have : CompactSpace D.surface := isCompact_iff_compactSpace.1 D.isCompact
  set R : ℝ := |a| + 1 with hR
  have hR0 : 0 < R := by positivity
  let φ : ℝ → ℝ := fun r => r + a * max 0 (1 - |r| / R)
  have hφc : Continuous φ := by fun_prop
  have hout : ∀ r, R ≤ |r| → φ r = r := fun r hr => by
    simp only [φ]
    rw [max_eq_left (by rw [sub_nonpos, le_div_iff₀ hR0, one_mul]; exact hr), mul_zero, add_zero]
  have hmono : StrictMono φ := fun r r' h => by
    have h1 : |max 0 (1 - |r| / R) - max 0 (1 - |r'| / R)| ≤ (r' - r) / R := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
      rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hR0]
      exact div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq
        (abs_of_pos (sub_pos.2 h))) hR0.le
    have h2 : |a * (max 0 (1 - |r| / R) - max 0 (1 - |r'| / R))| < r' - r := by
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (abs_nonneg a)) ?_
      rw [mul_div_assoc', div_lt_iff₀ hR0, hR]
      nlinarith
    simp only [φ]
    linarith [(abs_lt.1 h2).2, (abs_lt.1 h2).1]
  have hsurj : Surjective φ := hφc.surjective
    (Filter.tendsto_atTop_mono' _ (Filter.eventually_atTop.2 ⟨R, fun r hr =>
      (hout r (hr.trans (le_abs_self r))).ge⟩) Filter.tendsto_id)
    (Filter.tendsto_atBot_mono' _ (Filter.eventually_atBot.2 ⟨-R, fun r hr =>
      (hout r ((le_neg.2 hr).trans (neg_le_abs r))).le⟩) Filter.tendsto_id)
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective φ hmono hsurj).toHomeomorph
  let K : Set M := D.collar '' (univ ×ˢ Icc (-R) R)
  have hK : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image D.isOpenEmbedding.continuous).isClosed
  let move : (ℝ ≃ₜ ℝ) → M → M := fun ψ =>
    extend D.collar (fun z => D.collar (z.1, ψ z.2)) id
  have happ : ∀ ψ z, move ψ (D.collar z) = D.collar (z.1, ψ z.2) := fun ψ z =>
    D.isOpenEmbedding.injective.extend_apply _ _ z
  have hfix : ∀ ψ : ℝ ≃ₜ ℝ, (∀ r, R ≤ |r| → ψ r = r) → ∀ x ∉ K, move ψ x = x := by
    intro ψ hψ x hx
    by_cases h : x ∈ range D.collar
    · obtain ⟨z, rfl⟩ := h
      rw [happ, hψ z.2 (by
        by_contra hz
        exact hx ⟨z, ⟨trivial, abs_le.1 (not_le.1 hz).le⟩, rfl⟩)]
    · exact extend_apply' _ _ _ h
  have hcont : ∀ ψ : ℝ ≃ₜ ℝ, (∀ r, R ≤ |r| → ψ r = r) → Continuous (move ψ) := fun ψ hψ =>
    continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ range D.collar
      · obtain ⟨z, rfl⟩ := hx
        rw [← D.isOpenEmbedding.continuousAt_iff,
          show move ψ ∘ D.collar = fun z => D.collar (z.1, ψ z.2) from funext (happ ψ)]
        exact (D.isOpenEmbedding.continuous.comp
          (continuous_fst.prodMk (ψ.continuous.comp continuous_snd))).continuousAt
      · refine continuousAt_id.congr (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds
          fun h => hx (image_subset_range _ _ h)) fun y hy => (hfix ψ hψ y hy).symm)
  have hes : ∀ r, R ≤ |r| → e.symm r = r := fun r hr =>
    e.injective ((e.apply_symm_apply r).trans (hout r hr).symm)
  have hinv : ∀ (ψ ψ' : ℝ ≃ₜ ℝ), (∀ r, ψ (ψ' r) = r) → ∀ x, move ψ (move ψ' x) = x := by
    intro ψ ψ' h x
    by_cases hx : x ∈ range D.collar
    · obtain ⟨z, rfl⟩ := hx
      rw [happ, happ, h]
    · have : ∀ χ : ℝ ≃ₜ ℝ, move χ x = x := fun χ => extend_apply' _ _ _ hx
      rw [this, this]
  refine ⟨⟨⟨move e, move e.symm, hinv e.symm e e.symm_apply_apply, hinv e e.symm e.apply_symm_apply⟩,
    hcont e hout, hcont e.symm hes⟩, fun s => (happ e (s, 0)).trans (congrArg D.collar ?_)⟩
  exact Prod.ext rfl (show φ 0 = a by simp [φ])

end Canon.TwoSidedCut

namespace Manifold3

open Canon

/-- A map that is bijective on the fundamental group at each point of a path connected space is
bijective on the classes of paths between any two points. -/
private theorem bijective_map_pathClasses {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y))
    (h : ∀ x, Bijective (FundamentalGroup.map f x)) (x y : X) :
    Bijective fun γ : Quotient x y => γ.map f := by
  let v : Quotient y x := .mk (PathConnectedSpace.somePath y x)
  have hl : ∀ γ : Quotient x y, γ = (γ.trans v).trans v.symm := fun γ => by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  refine ⟨fun γ δ hγδ => ?_, fun η => ?_⟩
  · have h1 : γ.trans v = δ.trans v := (h x).1 (by
      show (γ.trans v).map f = (δ.trans v).map f
      rw [quotient_map_trans, quotient_map_trans, show γ.map f = δ.map f from hγδ])
    rw [hl γ, hl δ, h1]
  · obtain ⟨α, hα⟩ := (h x).2 (FundamentalGroup.fromPath (η.trans (v.map f)))
    refine ⟨Path.Homotopic.Quotient.trans α v.symm, ?_⟩
    show (Path.Homotopic.Quotient.trans α v.symm).map f = η
    rw [quotient_map_trans, show Path.Homotopic.Quotient.map α f = η.trans (v.map f) from hα,
      quotient_map_symm, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **The annulus through a non-separating circle.**  A closed boundary surface that carries the
fundamental group of a compact irreducible manifold and has a non-trivial map to the integers is
joined to the rest of the boundary by a smooth two-sided annulus, injective on fundamental groups,
that does not separate the surface. -/
theorem exists_annulus_of_boundary_surface [PathConnectedSpace X] (hX : IsIrreducible X)
    {C₀ : Set X} (hC₀ : C₀ ⊆ manifoldBoundary 3 X) (hcl : IsClosed C₀)
    (hrest : IsClosed (manifoldBoundary 3 X \ C₀)) [PathConnectedSpace ↥C₀]
    (hplane : HasPlaneCharts ↥C₀)
    (hbij : ∀ x, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C₀, X)) x))
    (x₀ : ↥C₀) {χ : FundamentalGroup ↥C₀ x₀ →* Multiplicative ℤ} (hχ : χ ≠ 1) :
    ∃ (A : Set X) (e : Circle × I ≃ₜ ↥A), IsSmoothTwoSidedSurface A ∧ IsPi1Injective A ∧
      (∀ p, (e p : X) ∈ manifoldBoundary 3 X ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) ∧
      (∀ p, (e p : X) ∈ C₀ ↔ (p.2 : ℝ) = 0) ∧
      IsPreconnected (Subtype.val ⁻¹' Aᶜ : Set ↥C₀) := by
  classical
  have : LocallyPathConnectedSpace ↥C₀ := hplane.locallyPathConnectedSpace
  have : CompactSpace ↥C₀ := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨Γ, γ, U, lev, hγi, hγK, hKc, hγn, hU, hlev, hlevI, hUC, hlevc, hext₁, hext₂⟩ :=
    exists_nonseparating_curve hC₀ hcl hrest hplane x₀ (hbij x₀) hχ
  have hloc := hplane.exists_nhds_loops_nullhomotopic
  let ι : C(↥C₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hpath := bijective_map_pathClasses ι hbij
  let Θ : BoundaryPathIso ι (ContinuousMap.id ↥C₀) (ContinuousMap.id ↥C₀) :=
    { toEquiv := fun x y => (Equiv.ofBijective _ (hpath x y)).symm
      map_trans := fun x y z p q => by
        refine (Equiv.symm_apply_eq _).2 ?_
        refine Eq.trans ?_ (quotient_map_trans ι _ _).symm
        exact congrArg₂ _ ((Equiv.ofBijective _ (hpath x y)).apply_symm_apply p).symm
          ((Equiv.ofBijective _ (hpath y z)).apply_symm_apply q).symm
      map_boundary := fun x y α => by
        induction α using Path.Homotopic.Quotient.ind with | mk α => ?_
        exact (Equiv.symm_apply_eq _).2 rfl }
  let V := Piece x₀ Γ.surfaceᶜ
  let iso : FundamentalGroup X (ι x₀) →* FundamentalGroup ↥C₀ x₀ :=
    (Θ.groupEquiv x₀).toMonoidHom
  let _ : MulAction (FundamentalGroup X (ι x₀)) V := MulAction.compHom V iso
  -- the labels of the strip and of the surface off the circle
  have hUW : U ∩ C₀ = ι '' {a | (ContinuousMap.id ↥C₀) (ContinuousMap.id ↥C₀ a) ∈
      range Γ.collar} := by
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, hx⟩, (hUC _).1 h, rfl⟩,
      fun ⟨a, ha, hax⟩ => hax ▸ ⟨(hUC a).2 ha, a.2⟩⟩
  have h₁ : ∀ x ∈ U, ∃ y ∈ ι '' {a | (ContinuousMap.id ↥C₀) (ContinuousMap.id ↥C₀ a) ∈
      range Γ.collar}, ∃ η : Path x y, ∀ t, η t ∈ U := by
    rw [← hUW]; exact hext₁
  have h₂ : ∀ x y, x ∈ ι '' {a | (ContinuousMap.id ↥C₀) (ContinuousMap.id ↥C₀ a) ∈
      range Γ.collar} → y ∈ ι '' {a | (ContinuousMap.id ↥C₀) (ContinuousMap.id ↥C₀ a) ∈
      range Γ.collar} → ∀ ζ : Path x y, (∀ t, ζ t ∈ U) →
        ∃ ζ' : Path x y, (∀ t, ζ' t ∈ ι '' {a | (ContinuousMap.id ↥C₀)
          (ContinuousMap.id ↥C₀ a) ∈ range Γ.collar}) ∧ ζ.Homotopic ζ' := by
    rw [← hUW]; exact hext₂
  let back : ∀ a : ↥C₀, Quotient (ι x₀) (a : X) → Quotient x₀ a := fun a p => Θ.toEquiv x₀ a p
  let lab : ∀ {b : ℝ}, b ≠ 0 → Labelling (fun (g : FundamentalGroup X (ι x₀)) (v : V) => g • v) U :=
    fun hb => (Θ.pullLabels IsEmbedding.subtypeVal x₀ (Γ.endLabelling x₀ hb)).extend h₁ h₂
  have hlab : ∀ {b : ℝ} (hb : b ≠ 0) (a : ↥C₀) (ha : (a : X) ∈ U)
      (p : Quotient (ι x₀) (a : X)),
      (lab hb).toFun (a : X) ha p =
        (Γ.endLabelling x₀ hb).toFun a ((hUC a).1 ha) (back a p) := by
    intro b hb a ha p
    refine (Labelling.extend_apply _ h₁ h₂ ha (mem_image_of_mem ι ((hUC a).1 ha)) p (Path.refl _)
      fun _ => ha).trans ?_
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    exact Θ.pullLabels_apply IsEmbedding.subtypeVal x₀ _ ((hUC a).1 ha) p
  let La := lab (neg_ne_zero.2 one_ne_zero)
  let Lb := lab one_ne_zero
  have hzero : ∀ a : ↥C₀, ((a : X) ∈ U ∧ lev a = 0) ↔ a ∈ Γ.surface := fun a => by
    constructor
    · rintro ⟨ha, h0⟩
      obtain ⟨⟨s, t⟩, rfl⟩ := (hUC a).1 ha
      rw [hlevc, div_eq_zero_iff, or_iff_left (by norm_num)] at h0
      obtain rfl : t = 0 := by_contra fun ht => openLevel_ne_middle ht h0
      exact Γ.collar_mem_surface_iff.2 rfl
    · intro ha
      refine ⟨(hUC a).2 (Γ.surface_subset_range ha), ?_⟩
      rw [show (a : X) = Γ.collar (⟨a, ha⟩, 0) from
        congrArg Subtype.val (Γ.collar_zero ⟨a, ha⟩).symm, hlevc, openLevel_zero]
      simp
  have hW₀ : C₀ \ {x ∈ U | lev x = 0} ⊆ ι '' {a | (ContinuousMap.id ↥C₀)
      (ContinuousMap.id ↥C₀ a) ∈ Γ.surfaceᶜ} :=
    fun x ⟨hx, h⟩ => ⟨⟨x, hx⟩, fun h' => h ((hzero _).2 h'), rfl⟩
  let L₀ : Labelling (fun (g : FundamentalGroup X (ι x₀)) (v : V) => g • v)
      (C₀ \ {x ∈ U | lev x = 0}) :=
    (Θ.pullLabels IsEmbedding.subtypeVal x₀ (Piece.labelling x₀ Γ.surfaceᶜ)).restrict hW₀
  have hcoord : ∀ s t (h : Γ.collar (s, t) ∈ range Γ.collar), Γ.coord ⟨_, h⟩ = (s, t) :=
    fun s t h => Γ.isOpenEmbedding.injective (Γ.collar_coord _)
  have hL : ∀ {b : ℝ} (hb : b ≠ 0) x hx₀ (hx : x ∈ U), 0 < b * lev x → ∀ p,
      L₀.toFun x hx₀ p = (lab hb).toFun x hx p := by
    intro b hb x hx₀ hx hbx p
    obtain ⟨a, rfl⟩ : ∃ a : ↥C₀, (a : X) = x := ⟨⟨x, hx₀.1⟩, rfl⟩
    have haS : a ∈ Γ.surfaceᶜ := fun h => hx₀.2 ((hzero a).2 h)
    rw [hlab hb a hx p, Γ.endLabelling_eq_of hb ((hUC a).1 hx) haS ?_ _]
    · show (Θ.pullLabels IsEmbedding.subtypeVal x₀ (Piece.labelling x₀ Γ.surfaceᶜ)).toFun _ _ p = _
      exact Θ.pullLabels_apply IsEmbedding.subtypeVal x₀ _ haS p
    obtain ⟨⟨s, t⟩, rfl⟩ := (hUC a).1 hx
    erw [hcoord s t]
    rw [hlevc] at hbx
    have hsgn : 0 < (openLevel t : ℝ) ↔ 0 < t := by
      constructor
      · intro h
        by_contra ht
        have := ((orderIsoIooNegOneOne ℝ).monotone (not_lt.1 ht))
        have h0 : (openLevel t : ℝ) ≤ openLevel 0 := this
        rw [openLevel_zero] at h0
        exact absurd h (not_lt.2 h0)
      · intro h
        have h0 : (openLevel 0 : ℝ) < openLevel t := (orderIsoIooNegOneOne ℝ).strictMono h
        rwa [openLevel_zero] at h0
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have : (openLevel t : ℝ) < 0 := lt_of_le_of_ne
        (not_lt.1 fun h => (hsgn.1 h).not_gt ht) (openLevel_ne_middle ht.ne)
      exact mul_pos_of_neg_of_neg (by nlinarith) ht
    · rw [openLevel_zero] at hbx
      simp at hbx
    · have := hsgn.2 ht
      exact mul_pos (by nlinarith) ht
  -- the dual surface
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hirr := hX.toOther TopManifold.IsTopologicalManifold.of_chartedSpace
  have : CompactSpace Γ.surface := isCompact_iff_compactSpace.1 Γ.isCompact
  obtain ⟨c, hc⟩ := exists_openLevel_eq (s := ⟨1 / 2, by norm_num⟩) (by norm_num)
  have hle : ∀ t, |(openLevel t : ℝ)| ≤ 1 / 2 → t ∈ Icc (-c) c := fun t ht => by
    have hodd : (openLevel (-c) : ℝ) = -(openLevel c : ℝ) := by
      simp [openLevel, orderIsoIooNegOneOne, Set.codRestrict, abs_neg, neg_div]
    rw [hc] at hodd
    simp only at hodd
    constructor <;> by_contra h
    · have : (openLevel t : ℝ) < openLevel (-c) :=
        (orderIsoIooNegOneOne ℝ).strictMono (not_le.1 h)
      linarith [(abs_le.1 ht).1]
    · have : (openLevel c : ℝ) < openLevel t := (orderIsoIooNegOneOne ℝ).strictMono (not_le.1 h)
      rw [hc] at this
      simp only at this
      linarith [(abs_le.1 ht).2]
  have hKδ : IsCompact {x ∈ U ∩ C₀ | |lev x| ≤ 1 / 6} := by
    have hB : IsCompact ((fun z => (Γ.collar z : X)) '' (univ ×ˢ Icc (-c) c)) :=
      (isCompact_univ.prod isCompact_Icc).image
        (continuous_subtype_val.comp Γ.isOpenEmbedding.continuous)
    convert hB.inter_right (t := (fun z => (Γ.collar z : X)) '' (univ ×ˢ Icc (-c) c) ∩
      {x | |lev x| ≤ 1 / 6}) ?_ using 1
    · ext x
      constructor
      · rintro ⟨⟨hxU, hxC⟩, hx⟩
        obtain ⟨⟨s, t⟩, hst⟩ := (hUC ⟨x, hxC⟩).1 hxU
        obtain rfl : (Γ.collar (s, t) : X) = x := congrArg Subtype.val hst
        have hmem : (Γ.collar (s, t) : X) ∈ (fun z => (Γ.collar z : X)) '' (univ ×ˢ Icc (-c) c) := by
          refine ⟨(s, t), ⟨trivial, hle t ?_⟩, rfl⟩
          rw [hlevc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hx
          linarith
        exact ⟨hmem, hmem, hx⟩
      · rintro ⟨⟨z, -, rfl⟩, -, hx⟩
        exact ⟨⟨(hUC _).2 (mem_range_self z), (Γ.collar z).2⟩, hx⟩
    · refine ContinuousOn.preimage_isClosed_of_isClosed ((hlev.continuousOn).abs.mono ?_) hB.isClosed
        isClosed_Iic
      rintro _ ⟨z, -, rfl⟩
      exact (hUC _).2 (mem_range_self z)
  have hz : closure {x ∈ U ∩ C₀ | lev x = 0} ∩ C₀ ⊆ U := by
    have : {x ∈ U ∩ C₀ | lev x = 0} ⊆ ι '' Γ.surface := fun x ⟨⟨hxU, hxC⟩, h⟩ =>
      ⟨⟨x, hxC⟩, (hzero ⟨x, hxC⟩).1 ⟨hxU, h⟩, rfl⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := closure_minimal this (Γ.isCompact.image ι.continuous).isClosed hx.1
    exact (hUC a).2 (Γ.surface_subset_range ha)
  obtain ⟨s, hs, S, hS, htr, hinj, hnsph, Lc, Ls, hLsadj, hLse, -, -, -⟩ :=
    exists_dualSurface_part (M := X) (x₀ := ι x₀) (T := Γ.graph x₀)
      (fun S' hS' x _ ⟨f⟩ => hirr.2 _ ⟨f⟩ (hS'.component x).isTwoSided)
      (Γ.isTree_graph hloc) (fun g => Γ.preservesAdj (iso g))
      (pos := Γ.IsPositive) (fun g => Γ.isPositive_smul_iff (iso g))
      (fun _ _ h => Γ.isPositive_iff_not hloc h) (Bd := C₀) (W₀ := C₀) hC₀ hcl subset_rfl hrest hU
      hlev hlevI (δ := 1 / 6) (by norm_num) hKδ hz La Lb
      (fun x hx p => by
        obtain ⟨y, hy, η, hη⟩ := hext₁ x hx
        obtain ⟨a, rfl⟩ : ∃ a : ↥C₀, (a : X) = y := ⟨⟨y, hy.2⟩, rfl⟩
        rw [← La.map_path x _ hx hy.1 p η hη, ← Lb.map_path x _ hx hy.1 p η hη, hlab _ a hy.1,
          hlab _ a hy.1, TwoSidedCut.endLabelling_apply, TwoSidedCut.endLabelling_apply]
        exact ⟨Γ.adj_ends hloc _, ⟨_, rfl, rfl⟩⟩)
      L₀ (fun x hx₀ hx h p => hL _ x hx₀ hx (by linarith) p)
      fun x hx₀ hx h p => hL _ x hx₀ hx (by linarith) p
  -- the trace is a parallel of the circle
  obtain ⟨t₀, ht₀⟩ := exists_openLevel_eq (s := ⟨3 * s, by
    constructor <;> linarith [abs_lt.1 hs]⟩) (by
    show |3 * s| < 1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith)
  have htrace : ∀ a : ↥C₀, (a : X) ∈ S ↔ ∃ k, Γ.collar (k, t₀) = a := fun a => by
    constructor
    · intro ha
      obtain ⟨⟨haU, -⟩, hla⟩ := htr.le ⟨ha, a.2⟩
      obtain ⟨⟨k, t⟩, rfl⟩ := (hUC a).1 haU
      rw [hlevc] at hla
      have : openLevel t = openLevel t₀ := Subtype.ext (by rw [ht₀]; show _ = 3 * s; linarith)
      exact ⟨k, by rw [isEmbedding_openLevel.injective this]⟩
    · rintro ⟨k, rfl⟩
      refine (htr.ge ⟨⟨(hUC _).2 (mem_range_self _), (Γ.collar (k, t₀)).2⟩, ?_⟩).1
      rw [hlevc, ht₀]
      show 3 * s / 3 = s
      ring
  let kγ : C(Circle, Γ.surface) := ⟨fun z => ⟨γ z, hγK.le (mem_range_self z)⟩,
    γ.continuous.subtype_mk _⟩
  let γs : C(Circle, ↥C₀) := ⟨fun z => Γ.collar (kγ z, t₀),
    Γ.isOpenEmbedding.continuous.comp (kγ.continuous.prodMk continuous_const)⟩
  have hkγs : ∀ k : Γ.surface, ∃ z, kγ z = k := fun k => by
    obtain ⟨z, hz⟩ := hγK.ge k.2
    exact ⟨z, Subtype.ext hz⟩
  have hγsS : ∀ z, (γs z : X) ∈ S := fun z => (htrace _).2 ⟨kγ z, rfl⟩
  set A := connectedComponentIn S (γs 1 : X)
  have hA := hS.component (γs 1 : X)
  have hAinj : IsPi1Injective A := hinj.connectedComponentIn _
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hγsA : ∀ z, (γs z : X) ∈ A := fun z =>
    (isPreconnected_range (ι.comp γs).continuous).subset_connectedComponentIn (mem_range_self 1)
      (range_subset_iff.2 hγsS) (mem_range_self z)
  have hAC : ∀ a : ↥C₀, (a : X) ∈ A ↔ ∃ z, γs z = a := fun a =>
    ⟨fun ha => by
      obtain ⟨k, hk⟩ := (htrace a).1 (connectedComponentIn_subset _ _ ha)
      obtain ⟨z, rfl⟩ := hkγs k
      exact ⟨z, hk⟩, fun ⟨z, hz⟩ => hz ▸ hγsA z⟩
  -- the parallel is not null-homotopic
  have hγsn : ¬ γs.Nullhomotopic := fun h => hγn <| by
    obtain ⟨y, hy⟩ := h
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨⟨⟨fun p => Γ.collar (kγ p.2, (p.1 : ℝ) * t₀),
      Γ.isOpenEmbedding.continuous.comp ((kγ.continuous.comp continuous_snd).prodMk (by fun_prop))⟩,
      fun z => by simp [Γ.collar_zero]; rfl, fun z => by simp; rfl⟩⟩ hy⟩
  -- so the component is an annulus
  let c : C(Circle, ↥A) := ⟨fun z => ⟨γs z, hγsA z⟩,
    (continuous_subtype_val.comp γs.continuous).subtype_mk _⟩
  have hsurj : Surjective (FundamentalGroup.map c 1) := by
    intro l
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨m, hm⟩ := (hbij (γs 1)).2
      (FundamentalGroup.fromPath (qmk (l.map continuous_subtype_val)))
    obtain ⟨q₀⟩ := PathConnectedSpace.joined x₀ (γs 1)
    have hxS : (γs 1 : X) ∈ S := hγsS 1
    have hxU : (γs 1 : X) ∈ U := (hUC _).2 (mem_range_self _)
    have hsame := Ls.map_path _ _ hxS hxS ((qmk q₀).map ι) (l.map continuous_subtype_val)
      fun t => connectedComponentIn_subset _ _ (l t).2
    rw [hLse _ hxS (γs 1).2 hxU, hLse _ hxS (γs 1).2 hxU,
      show (((qmk q₀).map ι).trans (qmk (l.map continuous_subtype_val)) :
          Quotient (ι x₀) (γs 1 : X)) =
        (Path.Homotopic.Quotient.trans (qmk q₀) m).map ι from by
      rw [quotient_map_trans]
      exact congrArg _ hm.symm] at hsame
    have hΘ : ∀ q : Quotient x₀ (γs 1), back (γs 1) (q.map ι) = q := fun q =>
      (Equiv.ofBijective _ (hpath x₀ (γs 1))).symm_apply_apply q
    rw [Prod.mk.injEq] at hsame
    obtain ⟨hsa, hsb⟩ := hsame
    simp only [La, Lb, hlab _ (γs 1) hxU, hΘ, TwoSidedCut.endLabelling_apply] at hsa hsb
    have hedge := Γ.ends_injective hloc hsa hsb
    have hγs1 : γs 1 = Γ.collar (kγ 1, t₀) := rfl
    change Γ.collarLabelling.toFun (Γ.collar (kγ 1, t₀)) _ _ =
      Γ.collarLabelling.toFun (Γ.collar (kγ 1, t₀)) _ _ at hedge
    rw [Γ.collarLabelling_collar, Γ.collarLabelling_collar, TwoSidedCut.edgeAt,
      TwoSidedCut.edgeAt, eq_comm, Piece.of_eq_of_iff] at hedge
    obtain ⟨η, hη, hη'⟩ := hedge
    let ηK : Path (kγ 1) (kγ 1) := ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    obtain ⟨lc, hlc⟩ : ∃ lc : Path (1 : Circle) 1, lc.map kγ.continuous = ηK := by
      let ε : Circle ≃ₜ Γ.surface := kγ.continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective kγ ⟨fun z w h => hγi (Subtype.ext_iff.1 h :),
          fun k => hkγs k⟩)
      refine ⟨(ηK.map ε.symm.continuous).cast (ε.symm_apply_apply 1).symm
        (ε.symm_apply_apply 1).symm, Path.ext (funext fun t => ?_)⟩
      exact ε.apply_symm_apply (ηK t)
    refine ⟨FundamentalGroup.fromPath (qmk lc), hAinj _ ?_⟩
    show (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map (qmk lc) c)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))) = qmk (l.map continuous_subtype_val)
    let ηs : Path (γs 1) (γs 1) := lc.map γs.continuous
    have hline := Γ.out_trans_collar (ηK.prod (Path.refl t₀))
    have hcomp : (ηK.prod (Path.refl t₀)).map Γ.isOpenEmbedding.continuous = ηs := by
      refine Path.ext (funext fun t => ?_)
      show Γ.collar (ηK t, t₀) = Γ.collar (kγ (lc t), t₀)
      rw [← congrArg (fun p : Path (kγ 1) (kγ 1) => p t) hlc]
      rfl
    change (Γ.out (kγ 1) t₀).trans (qmk ((ηK.prod (Path.refl t₀)).map _)) =
      (qmk η).trans (Γ.out (kγ 1) t₀) at hline
    rw [hcomp] at hline
    have hm' : m = qmk ηs := by
      have h := congrArg (fun r => Path.Homotopic.Quotient.trans r (Γ.out (kγ 1) t₀)) hη'
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl] at h
      rw [← hline, ← Path.Homotopic.Quotient.trans_assoc (Γ.out (kγ 1) t₀).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h
      have := congrArg (Path.Homotopic.Quotient.trans (qmk q₀).symm) h
      simpa [← Path.Homotopic.Quotient.trans_assoc] using this
    rw [← show Path.Homotopic.Quotient.map m ι = qmk (l.map continuous_subtype_val) from hm, hm']
    rfl
  have hAs : IsPreconnected A := isPreconnected_connectedComponentIn
  have : ConnectedSpace ↥A := isConnected_iff_connectedSpace.1 ⟨⟨_, hγsA 1⟩, hAs⟩
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA.1.isCompact
  have : Nontrivial (FundamentalGroup ↥A (c 1)) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    refine hγsn ((FundamentalGroup.circleLoop_homotopic_refl_iff γs).1 ?_)
    refine Path.Homotopic.Quotient.eq.1 ((hbij (γs 1)).1 ?_)
    exact congrArg (fun r => Path.Homotopic.Quotient.map r
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))
      (@Subsingleton.elim (FundamentalGroup ↥A (c 1)) hsub (qmk (FundamentalGroup.circleLoop c))
        (qmk (Path.refl (c 1))))
  have hA2 := hA.isTopologicalManifoldWithBoundary
  have hcb : ∀ z, c z ∈ manifoldBoundary 2 ↥A := fun z =>
    (hA.mem_boundary_iff _).2 (hC₀ (γs z).2)
  obtain ⟨e₀⟩ := nonempty_homeomorph_annulus_of_surjective_circle hA2 c hcb hsurj
  have hbe : ∀ p, (e₀ p : X) ∈ manifoldBoundary 3 X ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := fun p => by
    rw [← hA.mem_boundary_iff, ← image_manifoldBoundary e₀, e₀.injective.mem_set_image,
      Annulus.mem_boundary_iff]
  have hrim : IsPreconnected (range γs) := isPreconnected_range γs.continuous
  -- the circle in the surface is one end
  obtain ⟨j, hj⟩ : ∃ j : I, ((j : ℝ) = 0 ∨ (j : ℝ) = 1) ∧
      ∀ p, (e₀ p : X) ∈ C₀ ↔ p.2 = j := by
    let g : Circle → I := fun z => (e₀.symm (c z)).2
    have hg : Continuous g := continuous_snd.comp (e₀.symm.continuous.comp c.continuous)
    have hg01 : ∀ z, (g z : ℝ) = 0 ∨ (g z : ℝ) = 1 := fun z =>
      (hbe _).1 (by rw [e₀.apply_symm_apply]; exact hC₀ (γs z).2)
    have hconst : ∀ z, g z = g 1 := fun z => Subtype.ext <|
      isPreconnected_univ.constant_of_mapsTo (toFinite ({0, 1} : Set ℝ)).isDiscrete
        (f := fun z => (g z : ℝ)) (continuous_subtype_val.comp hg).continuousOn
        (fun z _ => hg01 z) trivial trivial
    refine ⟨g 1, hg01 1, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · obtain ⟨z, hz⟩ := (hAC ⟨_, hp⟩).1 (e₀ p).2
      have : c z = e₀ p := Subtype.ext (congrArg Subtype.val hz :)
      rw [← hconst z]
      show p.2 = (e₀.symm (c z)).2
      rw [this, e₀.symm_apply_apply]
    · -- the end is a circle, covered by the parallel
      let f : C(Circle, Circle) := ⟨fun z => (e₀.symm (c z)).1,
        continuous_fst.comp (e₀.symm.continuous.comp c.continuous)⟩
      have hf : Surjective f := by
        by_contra h
        simp only [Surjective, not_forall, not_exists] at h
        obtain ⟨a, ha⟩ := h
        refine hγsn ?_
        obtain ⟨y, hy⟩ := Circle.nullhomotopic_of_forall_ne f a ha
        refine (FundamentalGroup.circleLoop_homotopic_refl_iff γs).1
          (Path.Homotopic.Quotient.eq.1 ((hbij (γs 1)).1 ?_))
        have hnull : c.Nullhomotopic := by
          refine ⟨e₀ (y, g 1), ?_⟩
          have hc : c = ((e₀ : C(Circle × I, ↥A)).comp
              ⟨fun w => (w, g 1), by fun_prop⟩).comp f := ContinuousMap.ext fun z => by
            show c z = e₀ ((e₀.symm (c z)).1, g 1)
            rw [← hconst z]
            exact (e₀.apply_symm_apply (c z)).symm
          rw [hc]
          exact (ContinuousMap.Homotopic.refl _).comp hy
        exact congrArg (fun r => Path.Homotopic.Quotient.map r
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))
          (Path.Homotopic.Quotient.eq.2 ((FundamentalGroup.circleLoop_homotopic_refl_iff c).2 hnull))
      obtain ⟨z, hz⟩ := hf p.1
      have : c z = e₀ p := by
        rw [show p = e₀.symm (c z) from Prod.ext hz.symm (hp.trans (hconst z).symm),
          e₀.apply_symm_apply]
      exact this ▸ (γs z).2
  obtain ⟨hj01, hjC⟩ := hj
  have hcompl : IsPreconnected (Subtype.val ⁻¹' Aᶜ : Set ↥C₀) := by
    obtain ⟨g, hg⟩ := Γ.exists_homeomorph_shift t₀
    have : (Subtype.val ⁻¹' Aᶜ : Set ↥C₀) = g '' Γ.surfaceᶜ := by
      rw [image_compl_eq g.bijective, show g '' Γ.surface = range γs from ?_]
      · ext a
        exact (hAC a).not
      ext a
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨z, hz⟩ := hkγs ⟨k, hk⟩
        refine ⟨z, ?_⟩
        show Γ.collar (kγ z, t₀) = g k
        rw [hz, ← hg, Γ.collar_zero]
      · rintro ⟨z, rfl⟩
        exact ⟨_, Γ.collar_mem_surface_iff.2 rfl, hg (kγ z)⟩
    rw [this]
    exact hKc.image _ g.continuous.continuousOn
  rcases hj01 with h0 | h1
  · exact ⟨A, e₀, hA, hAinj, hbe, fun p => (hjC p).trans
      ⟨fun h => h ▸ h0, fun h => Subtype.ext (h.trans h0.symm)⟩, hcompl⟩
  · let sw : Circle × I ≃ₜ Circle × I := (Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph
    refine ⟨A, sw.trans e₀, hA, hAinj, fun p => ?_, fun p => ?_, hcompl⟩
    · refine (hbe (p.1, unitInterval.symm p.2)).trans ?_
      simp only [unitInterval.coe_symm_eq]
      constructor <;> rintro (h | h) <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
    · refine (hjC (p.1, unitInterval.symm p.2)).trans ?_
      rw [Subtype.ext_iff, unitInterval.coe_symm_eq, h1]
      constructor <;> intro h <;> linarith

end Manifold3

end
