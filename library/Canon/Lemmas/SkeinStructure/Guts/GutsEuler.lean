/-
The Euler characteristic of the guts of a pair.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold3.SeifertVolume.ToroidalBoundary
import Canon.Lemmas.SkeinStructure.Guts.CollaredPieceManifold
import Canon.Lemmas.SkeinStructure.Guts.FrontierAnnuli
import Canon.Lemmas.TopManifold.EulerNonpos
import Canon.Lemmas.TopManifold.FinProd
import Canon.Manifold3.CharacteristicSubmanifold
import Canon.Manifold3.ProductDisc

/-!
# The Euler characteristic of the guts

For a fibred submanifold `C` of an incompressible pair with frontier in essential annuli, `C` and
the closure of its complement are compact oriented manifolds meeting in annuli.  A Seifert piece
has Euler characteristic zero, as its boundary is made of tori.  When every component of the
boundary of the manifold carries a loop of infinite order, every boundary component of a component
of the guts does, as the annuli are `π₁`-injective, so that component has Euler characteristic at
most zero.  Hence `χ₋` of the guts is the Euler characteristic of the bundle part less that of the
manifold.

## Main results

* `SkeinStructure.Guts.exists_isCollaredPiece_of_isFibredSubmanifold`.
* `SkeinStructure.Guts.eulerCharacteristic_eq_zero_of_seifertFibration`.
* `SkeinStructure.Guts.negEulerCharacteristic_guts_eq`.
-/

open Set Topology AlgebraicTopology TopManifold Manifold3
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] {P C : Set X}

/-- The frontier of a fibred submanifold as the middle of one product neighbourhood, each of its
annuli `π₁`-injective. -/
theorem exists_isCollaredPiece_of_isFibredSubmanifold [T2Space X]
    (hC : IsFibredSubmanifold P C) :
    ∃ (k : ℕ) (c : (Fin k × (Circle × I)) × ℝ → X), IsCollaredPiece C c ∧
      ∀ i, IsPi1Injective (range fun p => c ((i, p), 0)) := by
  classical
  obtain ⟨hcl, hreg, -, 𝒜, hA, hd, hfr⟩ := hC
  choose e he hrange _ hinj _ using fun A : 𝒜 => hA A.1 A.2
  let v := 𝒜.equivFin
  obtain ⟨c, hc, hc0⟩ := exists_isCollaredPiece hcl hreg (fun i => e (v.symm i))
    (fun i => he _) (fun i j hij => by
      simp only [hrange]
      exact hd (v.symm i).2 (v.symm j).2 fun h => hij (v.symm.injective (Subtype.ext h)))
    (by
      rw [hfr]
      ext x
      simp only [mem_iUnion, hrange]
      exact ⟨fun ⟨A, hA, hx⟩ => ⟨v ⟨A, hA⟩, by simpa using hx⟩,
        fun ⟨i, hx⟩ => ⟨_, (v.symm i).2, hx⟩⟩)
  refine ⟨𝒜.card, c, hc, fun i => ?_⟩
  rw [show (range fun p => c ((i, p), 0)) = range fun p => e (v.symm i) (p, 0) from
    congrArg range (funext fun p => hc0 i p), hrange]
  exact hinj (v.symm i)

/-- A compact oriented Seifert fibred space has Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero_of_seifertFibration {S : Type} [TopologicalSpace S]
    [CompactSpace S] (F : SeifertFibration S) (hS : IsTopologicalManifold 3 S)
    (μ : ROrientation ℤ 3 ↥(boundary 3 S)ᶜ) : eulerCharacteristic S = 0 := by
  obtain ⟨k, ⟨e⟩⟩ := F.hasToroidalBoundary μ
  have h := eulerCharacteristic_boundary_eq_two_mul (d := 2) (by decide) hS μ
  rw [eulerCharacteristic_eq_of_homeomorph e,
    eulerCharacteristic_fin_prod_circle_prod isTopologicalManifold_circle k] at h
  omega

/-- The loop around an injective annulus has infinite order in the space. -/
theorem not_isOfFinOrder_annulus_loop {f : C(Circle × I, X)} (hf : IsEmbedding f)
    (hinj : IsPi1Injective (range f)) (s : I) :
    ¬ IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((Circle.loop 0 1).prod (Path.refl s)).map f.continuous))) := fun h => by
  let e := hf.toHomeomorph
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((Circle.loop 0 1).prod (Path.refl s)).map e.continuous))
  have hg : IsOfFinOrder g := by
    rw [← Function.Injective.isOfFinOrder_iff (f := FundamentalGroup.map
      ⟨Subtype.val, continuous_subtype_val⟩ (e (Circle.exp 0, s))) (hinj _)]
    exact h
  let r : C(↥(range f), Circle) :=
    ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  have hr : r (e (Circle.exp 0, s)) = Circle.exp 0 := by simp [r]
  have hmap := (FundamentalGroup.mapOfEq r hr).isOfFinOrder hg
  have hval : FundamentalGroup.mapOfEq r hr g =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp [r]
  rw [hval] at hmap
  have h1 := (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom.isOfFinOrder hmap
  rw [MulEquiv.coe_toMonoidHom, Circle.fundamentalGroupEquiv_loop] at h1
  exact not_isOfFinOrder_of_isMulTorsionFree (by decide) h1

/-- A loop of the space that runs in an embedded part lifts to it with no smaller order. -/
theorem exists_loop_of_path {B : Type} [TopologicalSpace B] {j : C(B, X)} (hj : IsEmbedding j)
    {x : B} {y : X} {γ : Path y y} (hγ : ∀ t, γ t ∈ j '' connectedComponent x)
    (hord : ¬ IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
    ∃ z ∈ connectedComponent x, ∃ δ : FundamentalGroup B z, ¬ IsOfFinOrder δ := by
  choose l hl hlj using hγ
  have hl0 : j (l 0) = y := (hlj 0).trans γ.source
  subst hl0
  let δ : Path (l 0) (l 0) :=
    { toFun := l
      continuous_toFun := hj.isInducing.continuous_iff.2 (by
        rw [show j ∘ l = γ from funext hlj]
        exact γ.continuous)
      source' := rfl
      target' := hj.injective ((hlj 1).trans γ.target) }
  refine ⟨l 0, hl 0, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), fun h => hord ?_⟩
  have := (FundamentalGroup.map j (l 0)).isOfFinOrder h
  refine (congrArg IsOfFinOrder ?_).mp this
  show (Path.Homotopic.Quotient.mk δ).map j = _
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hlj))

/-- A part open and closed in a collared piece with injective annuli has Euler characteristic at
most zero when every boundary component of the manifold carries a loop of infinite order: then so
does every boundary component of the part. -/
theorem eulerCharacteristic_nonpos_of_isCollaredPiece [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) (μ : ROrientation ℤ 3 ↥(boundary 3 X)ᶜ) {Y : Set X} {k : ℕ}
    {c : (Fin k × (Circle × I)) × ℝ → X} (h : IsCollaredPiece Y c)
    (hinj : ∀ i, IsPi1Injective (range fun p => c ((i, p), 0)))
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    {W : Set ↥Y} (hW : IsClopen W) : eulerCharacteristic ↥W ≤ 0 := by
  have := hX.t2Space
  have hK := isTopologicalManifold_fin_prod (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval) k
  have hY := h.isTopologicalManifold (n := 2) hX hK
  have hWm := hY.of_isOpen hW.2
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 hW.1.isCompact
  obtain ⟨ν⟩ := h.nonempty_rOrientation (n := 2) hK μ hW.2
  refine eulerCharacteristic_nonpos_of_loops hWm ν fun x => ?_
  let j : C(boundary 3 ↥W, X) := ⟨fun z => z.1.1.1, by fun_prop⟩
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hmem : ∀ w : ↥W, w ∈ boundary 3 ↥W ↔ (w.1 : X) ∈ boundary 3 X ∪ frontier Y := fun w => by
    rw [boundary_subtype_of_isOpen hW.2, mem_preimage, h.boundary_eq (n := 2) hK]
    rfl
  by_cases hfront : ∃ z ∈ connectedComponent x, j z ∈ frontier Y
  · obtain ⟨z, hz, hzf⟩ := hfront
    rw [h.frontier_eq] at hzf
    obtain ⟨⟨i, u, s⟩, hu⟩ := hzf
    let f : C(Circle × I, X) :=
      ⟨fun p => c ((i, p), 0), h.isOpenEmbedding.continuous.comp (by fun_prop)⟩
    have hf : IsEmbedding f := (f.continuous.isClosedEmbedding fun p q hpq => by
      simpa using h.isOpenEmbedding.injective hpq).isEmbedding
    have hfY : ∀ p, f p ∈ Y := fun p => h.middle_mem _
    have hpre : IsPreconnected (range fun p => (⟨f p, hfY p⟩ : ↥Y)) :=
      isPreconnected_range (f.continuous.subtype_mk _)
    have hz' : (⟨f (u, s), hfY _⟩ : ↥Y) = z.1.1 := Subtype.ext hu
    have hsub : ∀ p, (⟨f p, hfY p⟩ : ↥Y) ∈ W := fun p =>
      hpre.subset_isClopen hW ⟨_, ⟨(u, s), hz'⟩, z.1.2⟩ ⟨p, rfl⟩
    let lift : C(Circle × I, boundary 3 ↥W) :=
      ⟨fun p => ⟨⟨⟨f p, hfY p⟩, hsub p⟩, (hmem _).2 (Or.inr (h.frontier_eq ▸ ⟨(i, p), rfl⟩))⟩,
        ((f.continuous.subtype_mk _).subtype_mk _).subtype_mk _⟩
    refine exists_loop_of_path hj (y := f (Circle.exp 0, s))
      (γ := ((Circle.loop 0 1).prod (Path.refl s)).map f.continuous) (fun t => ?_)
      (not_isOfFinOrder_annulus_loop hf (hinj i) s)
    refine ⟨lift (Circle.loop 0 1 t, s), ?_, rfl⟩
    rw [connectedComponent_eq hz]
    refine (isPreconnected_range lift.continuous).subset_connectedComponent ⟨(u, s), ?_⟩
      (mem_range_self _)
    exact Subtype.ext (Subtype.ext hz')
  · simp only [not_exists, not_and] at hfront
    have hint : ∀ z ∈ connectedComponent x, j z ∈ boundary 3 X ∧ j z ∈ interior Y := fun z hz =>
      ⟨((hmem z.1).1 z.2).resolve_right (hfront z hz),
        by_contra fun hi => hfront z hz ⟨subset_closure z.1.1.2, hi⟩⟩
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 hW.2
    have hBl : LocallyConnectedSpace (boundary 3 ↥W) := by
      choose e he using fun z : boundary 3 ↥W => exists_chart_boundary (n := 2) z
      let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (boundary 3 ↥W) :=
        { atlas := range e, chartAt := e, mem_chart_source := he,
          chart_mem_atlas := mem_range_self }
      exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    -- the part of the boundary of `W` off the frontier is open in the boundary of the manifold
    let D : Set ↥(boundary 3 X) := Subtype.val ⁻¹' (j '' connectedComponent x)
    have hDo : IsOpen D := by
      obtain ⟨Q, hQ, hQx⟩ := hj.isInducing.isOpen_iff.1 (isOpen_connectedComponent (x := x))
      have : D = Subtype.val ⁻¹' (interior Y ∩ O ∩ Q) := by
        ext ⟨a, ha⟩
        constructor
        · rintro ⟨z, hz, rfl : j z = a⟩
          exact ⟨⟨(hint z hz).2, hOW.symm.subset z.1.2⟩, (hQx.symm.subset hz : _)⟩
        · rintro ⟨⟨hai, haO⟩, haQ⟩
          refine ⟨⟨⟨⟨a, interior_subset hai⟩, hOW.subset haO⟩, (hmem _).2 (Or.inl ha)⟩,
            hQx.subset haQ, rfl⟩
      rw [this]
      exact ((isOpen_interior.inter hO).inter hQ).preimage continuous_subtype_val
    have : CompactSpace (boundary 3 ↥W) := isCompact_iff_compactSpace.1
      (isClosed_boundary_of_forall_exists_chart fun z => hWm.exists_halfSpace_chart z).isCompact
    have hDc : IsClosed D :=
      (((isClosed_connectedComponent (x := x)).isCompact.image j.continuous).isClosed).preimage
        continuous_subtype_val
    obtain ⟨y, hy, g, hg⟩ := hloop ⟨j x, (hint x mem_connectedComponent).1⟩
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep g
    refine exists_loop_of_path hj (γ := γ.map continuous_subtype_val) (fun t => ?_) hg
    have hcomp : connectedComponent (⟨j x, (hint x mem_connectedComponent).1⟩ :
        boundary 3 X) ⊆ D :=
      IsClopen.connectedComponent_subset ⟨hDc, hDo⟩ ⟨x, mem_connectedComponent, rfl⟩
    refine hcomp ?_
    rw [connectedComponent_eq hy]
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩
      (mem_range_self t)

/-- The components of a collared piece that are Seifert pieces have Euler characteristic zero,
so the piece has that of the union of its interval bundle components. -/
theorem eulerCharacteristic_intervalBundlePart_eq [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) (μ : ROrientation ℤ 3 ↥(boundary 3 X)ᶜ) {k : ℕ}
    {c : (Fin k × (Circle × I)) × ℝ → X} (h : IsCollaredPiece C c)
    (hpieces : ∀ x ∈ C, IsIntervalBundlePiece P (connectedComponentIn C x) ∨
      IsSeifertPiece P (connectedComponentIn C x)) :
    eulerCharacteristic ↥(intervalBundlePart P C) = eulerCharacteristic ↥C := by
  classical
  have := hX.t2Space
  have hK := isTopologicalManifold_fin_prod (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval) k
  have hY := h.isTopologicalManifold (n := 2) hX hK
  have : CompactSpace ↥C := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  choose e he using hY.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) ↥C :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) ↥C
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_components (𝓡∂ 3) ↥C
  have : Finite (ConnectedComponents ↥C) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents ↥C)
  let W : ConnectedComponents ↥C → Set ↥C := fun a => ConnectedComponents.mk ⁻¹' {a}
  let s : Finset (ConnectedComponents ↥C) :=
    Finset.univ.filter fun a => IsIntervalBundlePiece P (Subtype.val '' W a)
  have hcomp : ∀ x : ↥C,
      Subtype.val '' W (ConnectedComponents.mk x) = connectedComponentIn C x := fun x => by
    simp only [W, connectedComponents_preimage_singleton, connectedComponentIn_eq_image x.2]
  have hWc : ∀ a, IsClopen (W a) := fun a =>
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  obtain ⟨-, -, -, hsum⟩ := exists_isHomologyFinite_of_parts W (fun a => (hWc a).2)
    (fun a b hab => disjoint_left.2 fun x hx hx' => hab (hx.symm.trans hx')) s fun a _ => hN a
  have hB : Subtype.val '' (⋃ a ∈ s, W a) = intervalBundlePart P C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
      obtain rfl : ConnectedComponents.mk y = a := hya
      exact ⟨y.2, hcomp y ▸ (Finset.mem_filter.1 ha).2⟩
    · rintro ⟨hx, hb⟩
      have hs : ConnectedComponents.mk (⟨x, hx⟩ : ↥C) ∈ s :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcomp ⟨x, hx⟩).symm ▸ hb⟩
      exact ⟨⟨x, hx⟩, mem_iUnion₂.2 ⟨_, hs, rfl⟩, rfl⟩
  rw [← hB, eulerCharacteristic_eq_of_homeomorph
    (IsEmbedding.subtypeVal.homeomorphImage _).symm, hsum,
    eulerCharacteristic_eq_sum_components hN]
  refine Finset.sum_subset (Finset.subset_univ s) fun a _ ha => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨F, -⟩ := (hpieces x x.2).resolve_left fun hb =>
    ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcomp x).symm ▸ hb⟩)
  let Z : Set ↥C := W (ConnectedComponents.mk x)
  let ψ : ↥Z ≃ₜ ↥(connectedComponentIn C (x : X)) :=
    (IsEmbedding.subtypeVal.homeomorphImage Z).trans (Homeomorph.setCongr (hcomp x))
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.1 (hWc _).1.isCompact
  have := ψ.compactSpace
  obtain ⟨ν⟩ := h.nonempty_rOrientation (n := 2) hK μ (hWc (ConnectedComponents.mk x)).2
  have hb : (boundary 3 ↥Z)ᶜ = ψ ⁻¹' (boundary 3 ↥(connectedComponentIn C (x : X)))ᶜ := by
    rw [preimage_compl, preimage_boundary ψ]
  obtain ⟨ν'⟩ := ROrientation.nonempty_of_homeomorph
    ((Homeomorph.setCongr hb).trans (ψ.sets rfl)) ν
  rw [show eulerCharacteristic ↥(W (ConnectedComponents.mk x)) = _ from
    eulerCharacteristic_eq_of_homeomorph ψ]
  exact eulerCharacteristic_eq_zero_of_seifertFibration F
    ((hY.of_isOpen (hWc _).2).of_homeomorph ψ) ν'

/-- **The Euler characteristic of the guts.**  For a characteristic submanifold of a pair in a
manifold each of whose boundary components carries a loop of infinite order, `χ₋` of the guts is
`χ` of the bundle part less `χ` of the manifold. -/
theorem negEulerCharacteristic_guts_eq (hC : IsCharacteristicSubmanifold P C)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ)) :
    (negEulerCharacteristic ↥(guts hC) : ℤ) =
      eulerCharacteristic ↥(intervalBundlePart P C) - eulerCharacteristic X := by
  obtain ⟨⟨hX, hXc, ⟨o⟩, -⟩, hfib, -⟩ := id hC
  have := hX.t2Space
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨k, c, hc, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hfib
  have hZ := isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval
  have hK := isTopologicalManifold_fin_prod hZ k
  obtain ⟨N₁, f₁⟩ := hX.exists_isHomologyFinite
  obtain ⟨N₂, f₂⟩ := hK.exists_isHomologyFinite
  have hadd := hc.eulerCharacteristic_add (f₁.mono (le_max_left N₁ N₂))
    (f₂.mono (le_max_right N₁ N₂))
  rw [eulerCharacteristic_fin_prod_circle_prod isTopologicalManifold_unitInterval k, sub_zero,
    ← eulerCharacteristic_intervalBundlePart_eq hX μ hc hfib.2.2.1] at hadd
  have hflip : ∀ i, IsPi1Injective (range fun p => c ((i, p), -(0 : ℝ))) := by simpa using hinj
  have hG := hc.flip.isTopologicalManifold (n := 2) hX hK
  change (negEulerCharacteristic ↥(closure Cᶜ) : ℤ) = _
  have : CompactSpace ↥(closure Cᶜ) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  choose e he using hG.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) ↥(closure Cᶜ) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) ↥(closure Cᶜ)
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_components (𝓡∂ 3) ↥(closure Cᶜ)
  rw [negEulerCharacteristic_eq_neg fun a => ⟨hN a,
    eulerCharacteristic_nonpos_of_isCollaredPiece hX μ hc.flip hflip hloop
      ((isClopen_discrete _).preimage ConnectedComponents.continuous_coe)⟩]
  linarith

end SkeinStructure.Guts
