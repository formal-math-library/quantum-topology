/-
A fibre of a forward map that is piece reduced makes the other fibre piece reduced.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingLine
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.CircleLines
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.HalfDisc
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.PieceLift
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc

/-!
# Piece reducedness of the second fibre

Let `f` turn forward everywhere, with lifted fibres not compact, and let its fibre cut by `g` be
piece reduced. A disc in the fibre with its rim in the crossing and free of it inside, or a half
disc with its arc there, would be a piece of positive weight, so no line over a corner is a circle,
and none is compact with its ends on one boundary component. A piece of positive weight of the
fibre of `g` cut by `f` would give such a line, so there is none.

## Main results

* `Manifold3.IsPieceReduced.not_circle_line`
* `Manifold3.IsPieceReduced.not_compact_line`
* `Manifold3.IsPieceReduced.symm_of_forward`
-/

noncomputable section

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff Real

namespace Manifold3

/-- A map continuous and injective on a compact set maps it homeomorphically. -/
private theorem nonempty_homeomorph_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {F : A → B} {S : Set A} (hS : IsCompact S) (hF : ContinuousOn F S)
    (hi : InjOn F S) : Nonempty (S ≃ₜ F '' S) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hc : Continuous (Equiv.Set.imageOfInjOn F S hi) :=
    (hF.comp_continuous continuous_subtype_val fun a => a.2).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2⟩

/-- A continuous self-map of a space homeomorphic to the disc has a fixed point. -/
private theorem exists_fixedPoint_of_disc {D : Type*} [TopologicalSpace D]
    (ψ : closedBall (0 : ℂ) 1 ≃ₜ D) {F : D → D} (hF : Continuous F) : ∃ y, F y = y := by
  classical
  let R : ℂ → ℂ := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then (ψ.symm (F (ψ ⟨z, hz⟩)) : closedBall (0 : ℂ) 1).1 else 0
  have hR : ∀ z : closedBall (0 : ℂ) 1, R z = (ψ.symm (F (ψ z)) : closedBall (0 : ℂ) 1).1 :=
    fun z => dif_pos z.2
  have hRc : ContinuousOn R (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (ψ.symm.continuous.comp (hF.comp ψ.continuous))).congr
      fun z => (hR z).symm
  obtain ⟨z, hz, hfz⟩ := exists_fixedPoint_closedBall hRc fun z hz => by
    rw [show z = ((⟨z, hz⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, hR]
    exact Subtype.prop _
  refine ⟨ψ ⟨z, hz⟩, ?_⟩
  have := (hR ⟨z, hz⟩).symm.trans hfz
  exact (ψ.apply_symm_apply _).symm.trans (congrArg ψ (Subtype.ext this))

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}

/-- In a piece reduced fibre twice the Euler characteristic of a region is at most that of the
crossing in it. -/
theorem IsPieceReduced.two_mul_le_region (hr : IsPieceReduced f g)
    (h : Circle.IsTransversePair f g) {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
    {D : Set N} (hD : IsCompact D) (hDp : IsPreconnected D) (hDF : ∀ y ∈ D, f y = 1)
    {O : Set N} (hO : IsOpen O)
    (hDO : O ∩ {y | f y = 1} = D \ {y | f y = 1 ∧ g y = 1})
    (hne : (D \ {y | f y = 1 ∧ g y = 1}).Nonempty)
    (hKp : IsPreconnected (D ∩ {y | f y = 1 ∧ g y = 1})) {q : N}
    (hq : q ∈ D ∩ {y | f y = 1 ∧ g y = 1}) (hqD : D ∉ 𝓝[{y | f y = 1}] q) {a c : ℤ}
    (ha : HasEulerChar D a) (hc : HasEulerChar ↥(D ∩ {y | f y = 1 ∧ g y = 1}) c) : 2 * a ≤ c := by
  obtain ⟨r, hr₀, hreg⟩ := h.exists_region_piece hv htan hfv hD hDp hDF hO hDO hne hKp hq hqD
  obtain ⟨ε, hε, hred⟩ := hr
  have hpos : 0 < min r ε := lt_min hr₀ hε
  obtain ⟨x, hne', ⟨e₁⟩, ⟨e₂⟩⟩ := hreg (min r ε / 2)
    ⟨half_pos hpos, by linarith [min_le_left r ε]⟩
  exact hred _ ⟨half_pos hpos, by linarith [min_le_right r ε]⟩ x hne' a c
    (ha.of_homeomorph e₁.symm) (hc.of_homeomorph e₂.symm)

/-- Where the fibre cut by the other is piece reduced no disc in its interior has its rim in the
crossing and is free of it inside. -/
theorem IsPieceReduced.not_free_disc (hr : IsPieceReduced f g)
    (h : Circle.IsTransversePair f g) {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x)) {G : ℂ → N} (hG : IsDiscMap G)
    (hGY : MapsTo G (closedBall 0 1) ({x | f x = 1} \ manifoldBoundary 3 N))
    (hGC : G '' sphere 0 1 ⊆ {x | f x = 1 ∧ g x = 1}) :
    ¬ Disjoint (G '' ball 0 1) {x | f x = 1 ∧ g x = 1} := by
  intro hdis
  set C := {x : N | f x = 1 ∧ g x = 1}
  set Y := {x : N | f x = 1} \ manifoldBoundary 3 N
  have hY := h.hasPlaneCharts_interiorFibre
  set D := G '' closedBall 0 1
  have hDC : D ∩ C = G '' sphere 0 1 := by
    refine Subset.antisymm ?_ fun y hy => ⟨image_mono sphere_subset_closedBall hy, hGC hy⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzC⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact absurd hzC (disjoint_left.1 hdis (mem_image_of_mem G (mem_ball_zero_iff.2 h1)))
    · exact mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1)
  have hDB : D \ C = G '' ball 0 1 := by
    refine Subset.antisymm ?_ fun y hy =>
      ⟨image_mono ball_subset_closedBall hy, disjoint_left.1 hdis hy⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzC⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact mem_image_of_mem G (mem_ball_zero_iff.2 h1)
    · exact absurd (hGC (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1))) hzC
  obtain ⟨O, hO, hOe⟩ := hG.exists_isOpen_inter_eq hY hGY
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨eD⟩ := nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1) hG.continuousOn hG.injOn
  obtain ⟨eS⟩ := nonempty_homeomorph_image (isCompact_sphere (0 : ℂ) 1)
    (hG.continuousOn.mono sphere_subset_closedBall) (hG.injOn.mono sphere_subset_closedBall)
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace D := eD.symm.contractibleSpace
  have key := hr.two_mul_le_region h hv htan hfv hG.isCompact_image hG.isPreconnected_image
    (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact (hGY hz).1)
    (O := O ∩ (manifoldBoundary 3 N)ᶜ) (hO.inter isClosed_manifoldBoundary.isOpen_compl)
    (by
      rw [hDB, ← hOe]
      ext y
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, h2⟩, h1⟩, fun ⟨⟨h3, h2⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩)
    (hDB ▸ (nonempty_ball.2 one_pos).image G)
    (hDC ▸ (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
      (hG.continuousOn.mono sphere_subset_closedBall))
    (q := G 1) (hDC ▸ mem_image_of_mem G h1s) (fun hn => by
      obtain ⟨g', hg', hg'e⟩ := hG.exists_codRestrict hGY
      refine hg'.notMem_interior hY (z := 1) (by simp) (mem_interior_iff_mem_nhds.2 ?_)
      have hmem : Subtype.val ⁻¹' D ∈ 𝓝 (g' 1) := preimage_coe_mem_nhds_subtype.2 (by
        rw [hg'e 1 (sphere_subset_closedBall h1s)]
        exact nhdsWithin_mono _ (fun y hy => hy.1) hn)
      refine mem_of_superset hmem ?_
      rintro y ⟨z, hz, hzy⟩
      exact ⟨z, hz, Subtype.ext ((hg'e z hz).trans hzy)⟩)
    hasEulerChar_of_contractible
    (hasEulerChar_circle.of_homeomorph (eS.trans (Homeomorph.setCongr hDC.symm)))
  norm_num at key

variable {v : (x : N) → TangentSpace (𝓡∂ 3) x}
  (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
  (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
  (hfv : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
  {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [T2Space X] [SecondCountableTopology X] {π' : X → N} (hπ : IsCoveringMap π') (τ : C(X, ℝ × ℝ))
  (hτf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
  (hτg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x))

include hv htan hfv hπ hτf hτg

/-- **No line over a corner is a circle**, if the fibre is piece reduced and the lifted fibres are
not compact. -/
theorem IsPieceReduced.not_circle_line (hr : IsPieceReduced f g)
    (h : Circle.IsTransversePair f g) (hnc : ∀ k : ℤ, ¬ IsCompact {y | (τ y).1 = k})
    {z : ℤ × ℤ} {x : X} (hx : τ x = Topology.Grid.corner z) :
    ¬ Nonempty (connectedComponentIn (τ ⁻¹' {τ x}) x ≃ₜ Circle) :=
  h.not_circle_line hv htan hfv hπ τ hτf hτg hnc
    (fun _ hG hGY hGC => hr.not_free_disc h hv htan hfv hG hGY hGC) hx

/-- **No line over a corner is compact with its ends on one boundary component.** -/
theorem IsPieceReduced.not_compact_line (hr : IsPieceReduced f g)
    (h : Circle.IsTransversePair f g) (hnc : ∀ k : ℤ, ¬ IsCompact {y | (τ y).1 = k}) {x : X}
    (hx : f (π' x) = 1 ∧ g (π' x) = 1)
    (hxc : IsCompact (connectedComponentIn {y | f (π' y) = 1 ∧ g (π' y) = 1} x))
    {B : Set X} (hB : IsPreconnected B) (hBb : B ⊆ manifoldBoundary 3 X) :
    ¬ connectedComponentIn {y | f (π' y) = 1 ∧ g (π' y) = 1} x ∩ manifoldBoundary 3 X ⊆ B := by
  classical
  intro hLB
  set T := {y : X | f (π' y) = 1 ∧ g (π' y) = 1}
  have hloc := hπ.isLocalHomeomorph
  obtain ⟨hT, hTb⟩ := h.isManifold_crossing hloc
  have : LocallyPathConnectedSpace T := hT.locallyPathConnectedSpace
  -- the level of the line
  let u : C(X, ℝ) := ⟨fun y => (τ y).1, by fun_prop⟩
  have hu : ∀ y, Circle.exp (2 * π * u y) = f (π' y) := hτf
  obtain ⟨k, hk⟩ := (Circle.eq_one_iff_exists_int (hu x)).1 hx.1
  have hlevel : ∀ y ∈ T, u y = k → ∀ y' ∈ connectedComponentIn T y, u y' = k :=
    fun y hy hyk y' hy' => hyk ▸ Circle.eq_of_int_values isPreconnected_connectedComponentIn
      u.continuous.continuousOn (fun w hw => (Circle.eq_one_iff_exists_int (hu w)).1
        (connectedComponentIn_subset T y hw).1) hy' (mem_connectedComponentIn hy)
  obtain ⟨hP, hPb⟩ := h.isManifold_liftedLevel hloc hu k
  set P : Set X := u ⁻¹' {(k : ℝ)}
  have : SimplyConnectedSpace P := (Circle.isSimplyConnected_liftedLevel h.contMDiff_left hv htan
    hfv hπ u hu (k : ℝ)).simplyConnectedSpace
  have hPu : ∀ y : P, u y = k := fun y => y.2
  have hPnc : ∀ D : Set P, IsCompact D → IsOpen D → D.Nonempty → False := fun D hD hDo hDne => by
    refine hnc k ?_
    have huniv : D = univ := IsClopen.eq_univ ⟨hD.isClosed, hDo⟩ hDne
    have := (huniv ▸ hD).image continuous_subtype_val
    rwa [image_univ, Subtype.range_coe] at this
  set T' : Set P := Subtype.val ⁻¹' T
  have hT'c : IsClosed T' := ((isClosed_eq (f.continuous.comp hπ.continuous) continuous_const).inter
    (isClosed_eq (g.continuous.comp hπ.continuous) continuous_const)).preimage
    continuous_subtype_val
  have hbdry : ∀ y : P, y ∈ manifoldBoundary 2 P ↔ (y : X) ∈ manifoldBoundary 3 X := fun y =>
    (hPb y).trans (hloc.mem_manifoldBoundary_iff _).symm
  -- the components in the level
  have hcc : ∀ y ∈ T', Subtype.val '' connectedComponentIn T' y = connectedComponentIn T y := by
    intro y hy
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hy))
        (image_subset_iff.2 (connectedComponentIn_subset T' y))) fun y' hy' => ?_
    refine ⟨⟨y', hlevel y hy y.2 y' hy'⟩, ?_, rfl⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn T y : Set P) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2
        (show connectedComponentIn T y ⊆ P from hlevel y hy y.2)]
      exact isPreconnected_connectedComponentIn
    exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hy)
      (preimage_mono (connectedComponentIn_subset T y)) hy'
  have hopen : ∀ y ∈ T', ∃ V, IsOpen V ∧ V ∩ T' = connectedComponentIn T' y := fun y hy => by
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨y, hy⟩ : T)))
    refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, Set.ext fun w => ?_⟩
    rw [← Subtype.val_injective.mem_set_image (s := connectedComponentIn T' y), hcc y hy,
      connectedComponentIn_eq_image (F := T) hy, ← hVe, Subtype.image_preimage_coe]
    exact and_comm
  -- a compact component is an arc
  have harc : ∀ y ∈ T', IsCompact (connectedComponentIn T y) → ∃ c : ℝ → P,
      ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
        c '' Icc 0 1 = connectedComponentIn T' y ∧ c 0 ∈ manifoldBoundary 2 P ∧
        c 1 ∈ manifoldBoundary 2 P ∧ ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ manifoldInterior 2 P := by
    intro y hy hyc
    set L := connectedComponentIn T y
    have hLT : L ⊆ T := connectedComponentIn_subset _ _
    have : ConnectedSpace L := Subtype.connectedSpace
      (isConnected_connectedComponentIn_iff.2 (show (y : X) ∈ T from hy))
    have : CompactSpace L := isCompact_iff_compactSpace.1 hyc
    have hemb : IsOpenEmbedding (Set.inclusion hLT) := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      rw [range_inclusion]
      convert isOpen_connectedComponent (x := (⟨y, hy⟩ : T))
      ext w
      simp only [mem_ofPred_eq, L, connectedComponentIn_eq_image (F := T) hy,
        Subtype.val_injective.mem_set_image]
    have hne : Nonempty L := ⟨⟨y, mem_connectedComponentIn hy⟩⟩
    have hL : IsTopologicalManifoldWithBoundary 1 L := ⟨inferInstance, inferInstance, fun w => by
      obtain ⟨e, he⟩ := hT.exists_chart (Set.inclusion hLT w)
      exact ⟨(hemb.toOpenPartialHomeomorph _).trans e, trivial, he⟩⟩
    have hLb : ∀ w : L, w ∈ manifoldBoundary 1 L ↔ (w : X) ∈ manifoldBoundary 3 X := fun w =>
      ((OpenPartialHomeomorph.mem_manifoldBoundary_iff (hemb.toOpenPartialHomeomorph _)
        (x := w) (by simp)).trans (hTb (Set.inclusion hLT w))).trans
          (hloc.mem_manifoldBoundary_iff _).symm
    have hcirc : ¬ Nonempty (L ≃ₜ Circle) := by
      obtain ⟨m, hm⟩ := (Circle.eq_one_iff_exists_int (hτg y)).1 hy.2
      have hτy : τ (y : X) = Topology.Grid.corner (k, m) := Prod.ext (hPu y) hm
      have heq : connectedComponentIn (τ ⁻¹' {τ (y : X)}) y = L := by
        refine Subset.antisymm (connectedComponentIn_mono _ fun w hw => ?_)
          (isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn hy) fun w hw => ?_)
        · have hw' : τ w = τ (y : X) := hw
          exact ⟨(Circle.eq_one_iff_exists_int (hτf w)).2 ⟨k, by rw [hw']; exact hPu y⟩,
            (Circle.eq_one_iff_exists_int (hτg w)).2 ⟨m, by rw [hw']; exact hm⟩⟩
        · refine Prod.ext ((hlevel y hy y.2 w hw).trans (hPu y).symm) ?_
          exact Circle.eq_of_int_values isPreconnected_connectedComponentIn
            (q := fun w => (τ w).2) (by fun_prop)
            (fun v hv => (Circle.eq_one_iff_exists_int (hτg v)).1 (hLT hv).2) hw
            (mem_connectedComponentIn hy)
      rw [← heq]
      exact hr.not_circle_line hv htan hfv hπ τ hτf hτg h hnc hτy
    obtain ⟨c, hcc', hci, hcu, hc0, hc1, hcint⟩ := hL.exists_arc_of_compactSpace hcirc
    let j : L → P := fun w => ⟨w, hlevel y hy y.2 w w.2⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    refine ⟨j ∘ c, hj.comp_continuousOn hcc',
      fun s hs t ht e => hci hs ht (Subtype.ext (congrArg (fun w : P => (w : X)) e)), ?_,
      (hbdry _).2 ((hLb _).1 hc0), (hbdry _).2 ((hLb _).1 hc1),
      fun t ht => not_not.1 fun hn => (hLb _).2 ((hbdry _).1 hn) (hcint t ht)⟩
    rw [image_comp, hcu, image_univ]
    refine Subtype.val_injective.image_injective ?_
    rw [hcc y hy, ← range_comp]
    exact Subtype.range_coe
  -- a half disc with the fewest lines
  have key : ∀ n : ℕ, ∀ (D : Set P) (y : P), y ∈ T' → IsCompact D →
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ D) → IsCompact (connectedComponentIn T y) →
      connectedComponentIn T' y ⊆ closure (D \ connectedComponentIn T' y) →
      IsOpen (D \ connectedComponentIn T' y) →
      IsPreconnected (D \ connectedComponentIn T' y) →
      (∀ a ∈ D ∩ manifoldBoundary 2 P, ∀ b ∈ D ∩ manifoldBoundary 2 P,
        b ∈ connectedComponentIn (manifoldBoundary 2 P) a) →
      (connectedComponentIn T' '' (D ∩ T')).ncard ≤ n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro D y hy hD hψ hyc hcl hDo hDp hDb hn
    set L := connectedComponentIn T' y
    have hLT : L ⊆ T' := connectedComponentIn_subset _ _
    have hDc := hD.isClosed
    have hLD : L ⊆ D := hcl.trans (closure_minimal sdiff_subset hDc)
    have hcompD : ∀ w ∈ T', (w ∈ D ∧ w ∉ L) → connectedComponentIn T' w ⊆ D \ L := by
      intro w hw hwD
      have hdis : ∀ w' ∈ connectedComponentIn T' w, w' ∉ L := fun w' hw' hw'L =>
        hwD.2 (show w ∈ connectedComponentIn T' y by
          rw [connectedComponentIn_eq hw'L, ← connectedComponentIn_eq hw']
          exact mem_connectedComponentIn hw)
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hDo
        hDc.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset)
        (fun w' hw' => (em (w' ∈ D)).imp (fun hD' => ⟨hD', hdis w' hw'⟩) id)
        ⟨w, mem_connectedComponentIn hw, hwD⟩
    by_cases hmore : ∃ w ∈ D \ L, w ∈ T'
    · obtain ⟨w, hwD, hw⟩ := hmore
      have hL'D : connectedComponentIn T' w ⊆ D \ L := hcompD w hw hwD
      have hL'c : IsCompact (connectedComponentIn T w) := by
        rw [← hcc w hw]
        exact (hD.of_isClosed_subset (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hT'c _)
          (hL'D.trans sdiff_subset)).image continuous_subtype_val
      obtain ⟨c, hcC, hci, hcimg, hc0, hc1, hcint⟩ := harc w hw hL'c
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ D := fun t ht =>
        (hL'D (hcimg ▸ mem_image_of_mem c ht)).1
      obtain ⟨D', hD', hψ', hcl', hD'o, hD'p, hD'b⟩ := hP.exists_halfDisc hcC hci hcint hc0
        (hDb _ ⟨hmem 0 (left_mem_Icc.2 zero_le_one), hc0⟩ _
          ⟨hmem 1 (right_mem_Icc.2 zero_le_one), hc1⟩)
      rw [hcimg] at hcl' hD'o hD'p
      set L' := connectedComponentIn T' w
      have hsub : Disjoint L D' := by
        rw [disjoint_left]
        intro a haL haD
        have haL' : a ∉ L' := fun ha => (hL'D ha).2 haL
        have hLD' : L ⊆ D' \ L' := by
          refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hD'o
            hD'.isClosed.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset)
            (fun b hb => (em (b ∈ D')).imp (fun hb' => ⟨hb', fun hb'' => (hL'D hb'').2 hb⟩) id)
            ⟨a, haL, haD, haL'⟩
        have hu' : D ∪ D' = (D \ L) ∪ (D' \ L') := by
          refine Subset.antisymm ?_ (union_subset_union sdiff_subset sdiff_subset)
          rintro b (hb | hb)
          · exact (em (b ∈ L)).elim (fun hbL => Or.inr (hLD' hbL)) fun hbL => Or.inl ⟨hb, hbL⟩
          · exact (em (b ∈ L')).elim (fun hbL => Or.inl (hL'D hbL)) fun hbL => Or.inr ⟨hb, hbL⟩
        exact hPnc _ (hD.union hD') (hu' ▸ hDo.union hD'o) ⟨a, Or.inr haD⟩
      have hD'D : D' \ L' ⊆ D \ L := by
        refine hD'p.subset_left_of_subset_union hDo hDc.isOpen_compl
          (disjoint_compl_right.mono_left sdiff_subset)
          (fun b hb => (em (b ∈ D)).imp
            (fun hb' => ⟨hb', fun hbL => disjoint_left.1 hsub hbL hb.1⟩) id) ?_
        obtain ⟨b, hb, hb'⟩ := mem_closure_iff.1
          (hcl' (mem_connectedComponentIn hw)) (D \ L) hDo hwD
        exact ⟨b, hb', hb⟩
      have hfin : (connectedComponentIn T' '' (D ∩ T')).Finite := by
        choose V hV hVe using hopen
        obtain ⟨s, hs⟩ := (hD.inter_right hT'c).elim_finite_subcover
          (fun a : T' => V a a.2) (fun a => hV a a.2) fun a ha => mem_iUnion.2
            ⟨⟨a, ha.2⟩, ((hVe a ha.2).ge (mem_connectedComponentIn ha.2)).1⟩
        refine (s.finite_toSet.image fun a : T' => connectedComponentIn T' (a : P)).subset ?_
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hs ha)
        exact ⟨b, hb, connectedComponentIn_eq ((hVe b b.2).le ⟨hab, ha.2⟩)⟩
      have hlt : (connectedComponentIn T' '' (D' ∩ T')).ncard <
          (connectedComponentIn T' '' (D ∩ T')).ncard := by
        refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2
          ⟨L, ⟨y, ⟨hLD (mem_connectedComponentIn hy), hy⟩, rfl⟩, ?_⟩) hfin
        · refine image_mono fun b hb => ⟨?_, hb.2⟩
          exact (em (b ∈ L')).elim (fun h1 => (hL'D h1).1) fun h1 => (hD'D ⟨hb.1, h1⟩).1
        · rintro ⟨b, hb, hbL⟩
          exact disjoint_left.1 hsub (show b ∈ L from hbL ▸ mem_connectedComponentIn hb.2) hb.1
      exact ih _ (hlt.trans_le hn) D' w hw hD' hψ' hL'c hcl' hD'o hD'p
        (fun a ha b hb => connectedComponentIn_eq (hD'b ha) ▸ hD'b hb) le_rfl
    push Not at hmore
    -- the innermost half disc covers its image once
    have hDT : ∀ b ∈ D, b ∈ T' → b ∈ L := fun b hb hbT => by_contra fun hbL =>
      hmore b ⟨hb, hbL⟩ hbT
    obtain ⟨c, hcC, hci, hcimg, hc0, hc1, hcint⟩ := harc y hy hyc
    let p : P → N := fun b => π' b
    have hpc : Continuous p := hπ.continuous.comp continuous_subtype_val
    have hinj : InjOn p D := by
      intro a ha b hb hab
      obtain ⟨d, hdab, hdp, hdu, hdfix⟩ :=
        Circle.exists_deck_level hu hπ hab ((hPu a).trans (hPu b).symm)
      let dP : P ≃ₜ P := d.subtype fun w => by
        show u w = k ↔ u (d w) = k
        rw [hdu]
      have hdab' : dP a = b := Subtype.ext hdab
      have hdT : ∀ w, dP w ∈ T' ↔ w ∈ T' := fun w => by
        show f (π' (d w)) = 1 ∧ g (π' (d w)) = 1 ↔ f (π' w) = 1 ∧ g (π' w) = 1
        rw [hdp]
      suffices ∃ w, dP w = w by
        obtain ⟨w, hw⟩ := this
        exact Subtype.ext (hdfix w (congrArg Subtype.val hw))
      by_cases haT : a ∈ T'
      · have haL := hDT a ha haT
        have hbL : dP a ∈ L := hdab'.symm ▸ hDT b hb (hdab' ▸ (hdT a).2 haT)
        have hmaps : MapsTo dP L L := by
          rw [mapsTo_iff_image_subset]
          refine ((isPreconnected_connectedComponentIn.image _
            dP.continuous.continuousOn).subset_connectedComponentIn (F := T')
              (mem_image_of_mem dP haL)
            (image_subset_iff.2 fun w hw => (hdT w).2 (hLT hw))).trans ?_
          rw [← connectedComponentIn_eq hbL]
        set R := invFunOn c (Icc (0 : ℝ) 1)
        have hRc : ContinuousOn R (c '' Icc 0 1) :=
          continuousOn_invFunOn isCompact_Icc hcC hci
        have hin : ∀ t ∈ Icc (0 : ℝ) 1, dP (c t) ∈ c '' Icc 0 1 := fun t ht =>
          hcimg.ge (hmaps (hcimg.le (mem_image_of_mem c ht)))
        have hRm : ∀ t ∈ Icc (0 : ℝ) 1, R (dP (c t)) ∈ Icc (0 : ℝ) 1 := fun t ht =>
          invFunOn_mem (hin t ht)
        obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ))
          ((hRc.comp (dP.continuous.comp_continuousOn hcC) hin).sub continuousOn_id)
          (show (0 : ℝ) ∈ Icc (R (dP (c 1)) - 1) (R (dP (c 0)) - 0) from
            ⟨by linarith [(hRm 1 (right_mem_Icc.2 zero_le_one)).2],
              by linarith [(hRm 0 (left_mem_Icc.2 zero_le_one)).1]⟩)
        refine ⟨c t, ?_⟩
        rw [← invFunOn_eq (hin t ht), show invFunOn c (Icc (0 : ℝ) 1) (dP (c t)) = t from
          sub_eq_zero.1 hte]
      · have haD : a ∈ D \ L := ⟨ha, fun haL => haT (hLT haL)⟩
        have hbD : dP a ∈ D \ L := hdab'.symm ▸ ⟨hb, fun hbL =>
          haT ((hdT a).1 (hdab'.symm ▸ hLT hbL))⟩
        have hA : dP '' (D \ L) ⊆ D \ L := by
          refine (hDp.image _ dP.continuous.continuousOn).subset_left_of_subset_union hDo
            hDc.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset) ?_
            ⟨_, mem_image_of_mem dP haD, hbD⟩
          rintro _ ⟨w, hw, rfl⟩
          exact (em (dP w ∈ D)).imp (fun hwD => ⟨hwD, fun hwL =>
            hmore w hw ((hdT w).1 (hLT hwL))⟩) id
        have hmaps : ∀ w ∈ D, dP w ∈ D := fun w hw => by
          have hwc : w ∈ closure (D \ L) :=
            (em (w ∈ L)).elim (fun h1 => hcl h1) fun h1 => subset_closure ⟨hw, h1⟩
          exact closure_minimal (hA.trans sdiff_subset) hDc
            (image_closure_subset_closure_image dP.continuous (mem_image_of_mem dP hwc))
        obtain ⟨ψ⟩ := hψ
        obtain ⟨w, hw⟩ := exists_fixedPoint_of_disc ψ (F := fun w : D => ⟨dP w, hmaps w w.2⟩)
          ((dP.continuous.comp continuous_subtype_val).subtype_mk _)
        exact ⟨w, congrArg Subtype.val hw⟩
    obtain ⟨q, hqL, hqD⟩ : ∃ q ∈ L, D ∉ 𝓝 q := by
      by_contra! hall
      refine hPnc D hD (isOpen_iff_mem_nhds.2 fun b hb => ?_) ⟨y, hLD (mem_connectedComponentIn hy)⟩
      by_cases hbL : b ∈ L
      · exact hall b hbL
      · exact mem_of_superset (hDo.mem_nhds ⟨hb, hbL⟩) sdiff_subset
    set C := {b : N | f b = 1 ∧ g b = 1}
    have hpT : ∀ b, p b ∈ C ↔ b ∈ T' := fun b => Iff.rfl
    have hpC : p '' D ∩ C = p '' L := by
      refine Subset.antisymm ?_ fun b hb => ⟨image_mono hLD hb, ?_⟩
      · rintro _ ⟨⟨b, hb, rfl⟩, hbC⟩
        exact mem_image_of_mem p (hDT b hb hbC)
      · obtain ⟨b, hb, rfl⟩ := hb
        exact hLT hb
    have hpD : p '' D \ C = p '' (D \ L) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨b, hb, rfl⟩, hbC⟩
        exact mem_image_of_mem p ⟨hb, fun hbL => hbC (hLT hbL)⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨mem_image_of_mem p hb.1, fun hbC => hmore b hb hbC⟩
    have hpF : ∀ b : P, f (p b) = 1 := fun b =>
      (Circle.eq_one_iff_exists_int (hu b)).2 ⟨k, hPu b⟩
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 hDo
    set W := V ∩ u ⁻¹' Ioo ((k : ℝ) - 1 / 2) (k + 1 / 2)
    have hWO : π' '' W ∩ {b | f b = 1} = p '' D \ C := by
      rw [hpD]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨b, ⟨hbV, hbu⟩, rfl⟩, hb1⟩
        have hbP : b ∈ P := (Circle.liftedBand_eq_level hu k).le ⟨hbu, hb1⟩
        exact ⟨⟨b, hbP⟩, hVe.le (show (⟨b, hbP⟩ : P) ∈ Subtype.val ⁻¹' V from hbV), rfl⟩
      · rintro _ ⟨b, hb, rfl⟩
        refine ⟨⟨b, ⟨hVe.ge hb, ?_⟩, rfl⟩, hpF b⟩
        show u b ∈ Ioo _ _
        rw [hPu b]
        constructor <;> linarith
    have hpq : p '' D ∉ 𝓝[{b | f b = 1}] p q := fun hn => by
      obtain ⟨φ, hqφ, hφp⟩ := hπ.isLocalHomeomorph q
      have hsrc : IsOpen {b : P | (b : X) ∈ φ.source} :=
        φ.open_source.preimage continuous_subtype_val
      have hK : IsCompact (p '' (D \ {b : P | (b : X) ∈ φ.source})) :=
        (hD.diff hsrc).image hpc
      have hqK : p q ∉ p '' (D \ {b : P | (b : X) ∈ φ.source}) := by
        rintro ⟨b, hb, hbq⟩
        exact hb.2 ((hinj hb.1 (hLD hqL) hbq).symm ▸ hqφ)
      have hev : Tendsto p (𝓝 q) (𝓝[{b | f b = 1}] p q) :=
        tendsto_nhdsWithin_iff.2 ⟨hpc.continuousAt, Eventually.of_forall hpF⟩
      refine hqD ?_
      filter_upwards [hev hn, hsrc.mem_nhds hqφ,
        hpc.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hqK)]
        with b hb hbφ hbK
      obtain ⟨d, hd, hdb⟩ := hb
      have hdφ : (d : X) ∈ φ.source := by_contra fun hn' => hbK ⟨d, ⟨hd, hn'⟩, hdb⟩
      rwa [← Subtype.ext (φ.injOn hdφ hbφ (by rw [← hφp]; exact hdb))]
    obtain ⟨eD⟩ := nonempty_homeomorph_image hD hpc.continuousOn hinj
    obtain ⟨eL⟩ := nonempty_homeomorph_image isCompact_Icc (F := p ∘ c)
      (hpc.comp_continuousOn hcC)
      (hinj.comp hci fun t ht => hLD (hcimg.le (mem_image_of_mem c ht)))
    obtain ⟨ψ⟩ := hψ
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace (p '' D) := (ψ.trans eD).symm.contractibleSpace
    have : ContractibleSpace ↥(p '' D ∩ C) :=
      (eL.trans (Homeomorph.setCongr (by rw [image_comp, hcimg, hpC]))).symm.contractibleSpace
    have hDconn : IsPreconnected D :=
      hDp.subset_closure sdiff_subset fun b hb => (em (b ∈ L)).elim (fun h1 => hcl h1)
        fun h1 => subset_closure ⟨hb, h1⟩
    have key' := hr.two_mul_le_region h hv htan hfv (hD.image hpc)
      (hDconn.image _ hpc.continuousOn) (fun b ⟨w, _, hw⟩ => hw ▸ hpF w)
      (hπ.isLocalHomeomorph.isOpenMap _ (hV.inter (isOpen_Ioo.preimage u.continuous))) hWO
      (hpD ▸ (closure_nonempty_iff.1 ⟨y, hcl (mem_connectedComponentIn hy)⟩).image p)
      (hpC ▸ isPreconnected_connectedComponentIn.image _ hpc.continuousOn)
      (q := p q) (hpC ▸ mem_image_of_mem p hqL) hpq hasEulerChar_of_contractible
      hasEulerChar_of_contractible
    norm_num at key'
  -- the ends of the line are joined in the boundary of the level
  set x' : P := ⟨x, hk⟩
  have hx' : x' ∈ T' := hx
  obtain ⟨c, hcC, hci, hcimg, hc0, hc1, hcint⟩ := harc x' hx' hxc
  obtain ⟨r, hru, hrid, hrb⟩ := Circle.exists_boundary_retraction_liftedLevel h.contMDiff_left hv
    htan hfv hπ u hu (k : ℝ)
  set B' : Set P := (fun b => (⟨r b, hru b⟩ : P)) '' B
  have hB' : IsPreconnected B' :=
    hB.image _ (r.continuous.subtype_mk _).continuousOn
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ manifoldBoundary 2 P → c t ∈ B' := fun t ht hb => by
    have hmem : (c t : X) ∈ connectedComponentIn T x := by
      rw [← hcc x' hx', ← hcimg]
      exact mem_image_of_mem _ (mem_image_of_mem c ht)
    exact ⟨c t, hLB ⟨hmem, (hbdry _).1 hb⟩, Subtype.ext (hrid _ (hPu _))⟩
  obtain ⟨D, hD, hψ, hcl, hDo, hDp, hDb⟩ := hP.exists_halfDisc hcC hci hcint hc0
    (hB'.subset_connectedComponentIn (hend 0 (left_mem_Icc.2 zero_le_one) hc0) (by
      rintro _ ⟨b, hb, rfl⟩
      exact (hbdry _).2 ((hrb b).2 (hBb hb))) (hend 1 (right_mem_Icc.2 zero_le_one) hc1))
  rw [hcimg] at hcl hDo hDp
  exact key _ D x' hx' hD hψ hxc hcl hDo hDp
    (fun a ha b hb => connectedComponentIn_eq (hDb ha) ▸ hDb hb) le_rfl

/-- **The second fibre is piece reduced as well.** -/
theorem IsPieceReduced.symm_of_forward (o : Manifold.Orientation (𝓡∂ 3) N)
    (hr : IsPieceReduced f g) (h : Circle.IsTransversePair f g) (hπs : Surjective π')
    (hnc : ∀ k : ℤ, ¬ IsCompact {y | (τ y).1 = k}) : IsPieceReduced g f := by
  by_contra hnr
  obtain ⟨x, hx, hxc, B, hB, hBb, hLB⟩ := h.exists_compact_line o hv htan hfv hπ hπs hnr
  exact hr.not_compact_line hv htan hfv hπ τ hτf hτg h hnc hx hxc hB hBb hLB

end Manifold3
