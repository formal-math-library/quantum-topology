/-
Isotopies of families of ribbon diagrams inside the tubes of a path of block configurations
(Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.TubeFamily

/-!
# Isotopies of diagrams inside tubes

A finite family of diagrams, each carried along the path of one block of a path of block
configurations, forms one diagram (`RibbonGraphB.exists_diagram_tubes`). This file shows that its
isomorphism class depends only on the homotopy class of the path.

## Main results

* `RibbonGraphB.isotopic_tubes_of_homotopyStep`: one step of homotopy between two paths of block
  configurations is realised by an isotopy of the diagrams inside the tubes.
* `RibbonGraphB.isomorphic_of_homotopic_tubes`: homotopic paths give isomorphic diagrams.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A map of space which, near every point of a diagram carried along the path `P`, is the map
given by the path `Q` after the inverse of the map given by `P`, carries the diagram along `P`
onto the diagram along `Q`. -/
theorem Diagram.figure_map_tube_map {A B : Boundary C} (F : Diagram A B) {P Q : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hdet : ∀ t, (P t).det ≠ 0)
    (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hΘ : ∀ q ∈ F.support, Θ =ᶠ[𝓝 (Block.tube P q)]
      fun p => Block.tube Q (Block.tube (fun s => (P s).inv) p)) :
    (F.figure.map (Block.tube P)).map Θ = F.figure.map (Block.tube Q) := by
  have hPi : ContDiff ℝ ∞ (fun s => (P s).inv) := Block.contDiff_inv hP hdet
  have dP : Differentiable ℝ (Block.tube P) := (Block.contDiff_tube hP).differentiable (by simp)
  have dQ : Differentiable ℝ (Block.tube Q) := (Block.contDiff_tube hQ).differentiable (by simp)
  have dI : Differentiable ℝ (Block.tube fun s => (P s).inv) :=
    (Block.contDiff_tube hPi).differentiable (by simp)
  have e1 : (F.figure.map (Block.tube P)).map Θ = (F.figure.map (Block.tube P)).map
      (Block.tube Q ∘ Block.tube fun s => (P s).inv) := by
    refine Figure.map_congr ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hΘ _ (F.fst_mem_support_of_mem_figure hz)
    · rintro _ ⟨w, hw, rfl⟩ q
      exact (hΘ _ (F.apply_mem_support_of_mem_figure hw q)).eq_of_nhds
  rw [e1, Figure.map_map dP (dQ.comp dI)]
  congr 1
  funext p
  show Block.tube Q (Block.tube (fun s => (P s).inv) (Block.tube P p)) = Block.tube Q p
  rw [Block.tube_inv_tube hdet]

/-- The points of a diagram whose figure is the union of the images of the figures of a finite
family of diagrams under maps of space are images of points of the diagrams of the family. -/
theorem Diagram.exists_of_mem_support_of_figure_eq_iSup {κ : Type*} [Fintype κ]
    {A B : κ → Boundary C} (D : ∀ j, Diagram (A j) (B j)) (f : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    {X Y : Boundary C} (E : Diagram X Y) (hE : E.figure = ⨆ j, (D j).figure.map (f j))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ E.support) : ∃ j, ∃ q ∈ (D j).support, p = f j q := by
  obtain ⟨j, -, q, hq, h⟩ := Diagram.exists_of_mem_support_of_figure_eq_biSup D f Finset.univ E
    (by simpa using hE) hp
  exact ⟨j, q, hq, h⟩

/-- One step of homotopy between two paths of block configurations is realised by an isotopy of
the diagrams inside the tubes: two diagrams whose figures are the unions of the images of the
figures of the same family of diagrams, carried along the two paths, are isotopic. The isotopy
moves each tube by the blocks of the homotopy and is cut off away from the tubes, so it is fixed
outside the interior of the cube. -/
theorem isotopic_tubes_of_homotopyStep {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P P' : ℝ → κ → Block} (hP : Block.IsPath P)
    (hstep : Block.HomotopyStep P P') {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) (E E' : Diagram X Y)
    (hE : E.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P t j))
    (hE' : E'.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P' t j)) :
    E.IsotopicB E' := by
  classical
  obtain ⟨H, hH, hHc, ⟨δ, hδ, hHe⟩, hH0, hH1⟩ := hstep
  obtain ⟨δ₁, hδ₁, hP0, hP1⟩ := hP.const_near
  have hdet : ∀ t j, (P t j).det ≠ 0 := fun t j => ne_of_gt ((hP.isConfig t).1 j)
  have hPj : ∀ j, ContDiff ℝ ∞ (fun t => P t j) := fun j => contDiff_pi.1 hP.contDiff j
  have hsq : ∀ j, ∀ q ∈ (D j).support, (q.1, q.2.1) ∈ openSquare ∧ q.2.2 ∈ Icc (0 : ℝ) 1 :=
    fun j q hq => (D j).mem_openSquare_and_mem_Icc_of_mem_support hq
  -- the middle parts of the tubes
  set S : κ → Set (ℝ × ℝ × ℝ) := fun j =>
    Block.tube (fun s => P s j) '' ((D j).support ∩ {q | q.2.2 ∈ Icc (δ / 2) (1 - δ / 2)})
    with hS
  have hScomp : ∀ j, IsCompact (S j) := by
    intro j
    refine IsCompact.image ?_ (Block.contDiff_tube (hPj j)).continuous
    exact (D j).isCompact_support.inter_right
      (isClosed_Icc.preimage (continuous_snd.snd : Continuous fun q : ℝ × ℝ × ℝ => q.2.2))
  have hSmem : ∀ j, ∀ p ∈ S j, ∃ q ∈ (D j).support, q.2.2 ∈ Icc (δ / 2) (1 - δ / 2) ∧
      p = Block.tube (fun s => P s j) q := by
    rintro j _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨q, hq, hq', rfl⟩
  have hScube : ∀ j, S j ⊆ interior (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    intro j p hp
    obtain ⟨q, hq, ht, rfl⟩ := hSmem j p hp
    apply openCube_subset_interior_cube
    refine ⟨(hP.isConfig q.2.2).2.1 j _ (hsq j q hq).1, ⟨?_, ?_⟩⟩
    · show 0 < q.2.2
      linarith [ht.1]
    · show q.2.2 < 1
      linarith [ht.2]
  have hSdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    obtain ⟨q, hq, -, rfl⟩ := hSmem i p hpi
    obtain ⟨q', hq', -, heq⟩ := hSmem j _ hpj
    have hts : q.2.2 = q'.2.2 := by
      have h3 : (Block.tube (fun s => P s i) q).2.2 = (Block.tube (fun s => P s j) q').2.2 :=
        congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq
      exact h3
    have hpos : (P q.2.2 i).app (q.1, q.2.1) = (P q.2.2 j).app (q'.1, q'.2.1) := by
      have h1 : ((P q.2.2 i).app (q.1, q.2.1)).1 = ((P q'.2.2 j).app (q'.1, q'.2.1)).1 :=
        congrArg (fun z : ℝ × ℝ × ℝ => z.1) heq
      have h2 : ((P q.2.2 i).app (q.1, q.2.1)).2 = ((P q'.2.2 j).app (q'.1, q'.2.1)).2 :=
        congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) heq
      rw [← hts] at h1 h2
      exact Prod.ext h1 h2
    exact (hP.isConfig q.2.2).2.2 i j hij _ (hsq i q hq).1 _ (hsq j q' hq').1 hpos
  -- the sets on which the cut-off functions vanish
  set Z : κ → Set (ℝ × ℝ × ℝ) := fun j =>
    (interior (Icc (0 : ℝ × ℝ × ℝ) 1))ᶜ ∪ ⋃ i, if i = j then ∅ else S i with hZ
  have hZclosed : ∀ j, IsClosed (Z j) := by
    intro j
    refine (isClosed_compl_iff.2 isOpen_interior).union (isClosed_iUnion_of_finite fun i => ?_)
    split_ifs
    · exact isClosed_empty
    · exact (hScomp i).isClosed
  have hSZ : ∀ i j, i ≠ j → S i ⊆ Z j := by
    intro i j hij q hq
    refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
    rw [if_neg hij]
    exact hq
  have hdisj : ∀ j, Disjoint (S j) (Z j) := by
    intro j
    refine disjoint_union_right.2 ⟨disjoint_compl_right_iff_subset.2 (hScube j),
      disjoint_iUnion_right.2 fun i => ?_⟩
    split_ifs with h
    · exact disjoint_bot_right
    · exact hSdisj j i (Ne.symm h)
  choose f hf hf1 hf0 using fun j => exists_contDiff_cutoff (hScomp j) (hZclosed j) (hdisj j)
  -- the parameter of the homotopy, kept in `[0, 1]`
  have hc01 : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hc0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hc1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have hQsmooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => H (Real.smoothTransition z.1) z.2) :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hQpath : ∀ u, Block.IsPath (H (Real.smoothTransition u)) := by
    intro u
    refine ⟨hH.comp (contDiff_const.prodMk contDiff_id), fun t => hHc _ (hc01 u) t,
      ⟨min δ δ₁, lt_min hδ hδ₁, ?_, ?_⟩⟩
    · intro t ht
      rw [hHe _ (hc01 u) t (Or.inl (ht.trans (min_le_left _ _))),
        hHe _ (hc01 u) 0 (Or.inl hδ.le), hP0 t (ht.trans (min_le_right _ _))]
    · intro t ht
      rw [hHe _ (hc01 u) t (Or.inr (by linarith [min_le_left δ δ₁])),
        hHe _ (hc01 u) 1 (Or.inr (by linarith)), hP1 t (by linarith [min_le_right δ δ₁])]
  -- near every point of a tube the deformation is given by the blocks of the homotopy
  have hloc : ∀ u j, ∀ q ∈ (D j).support,
      Block.deform f P (H (Real.smoothTransition u)) =ᶠ[𝓝 (Block.tube (fun s => P s j) q)]
        fun p => Block.tube (fun s => H (Real.smoothTransition u) s j)
          (Block.tube (fun s => (P s j).inv) p) := by
    intro u j q hq
    by_cases hmid : q.2.2 ∈ Icc (δ / 2) (1 - δ / 2)
    · have hx : Block.tube (fun s => P s j) q ∈ S j := ⟨q, ⟨hq, hmid⟩, rfl⟩
      have h0 : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) q), ∀ i, i ≠ j → f i p = 0 := by
        rw [Filter.eventually_all]
        intro i
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun p h => absurd hij h
        · filter_upwards [hf0 i _ (hSZ j i (Ne.symm hij) hx)] with p hp _
          exact hp
      filter_upwards [hf1 j _ hx, h0] with p hp1 hp0
      exact Block.deform_of_single P _ j hp1 hp0
    · have hend : q.2.2 < δ / 2 ∨ 1 - δ / 2 < q.2.2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmid
        exact hmid
      have hcont : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.snd
      have hopen : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) q), p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2 := by
        rcases hend with h | h
        · have h1 : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) q), p.2.2 < δ :=
            hcont.continuousAt.eventually (Iio_mem_nhds (by
              show q.2.2 < δ
              linarith))
          filter_upwards [h1] with p hp
          exact Or.inl hp.le
        · have h1 : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) q), 1 - δ < p.2.2 :=
            hcont.continuousAt.eventually (Ioi_mem_nhds (by
              show 1 - δ < q.2.2
              linarith))
          filter_upwards [h1] with p hp
          exact Or.inr hp.le
      filter_upwards [hopen] with p hp
      have hQP : ∀ i, H (Real.smoothTransition u) p.2.2 i = P p.2.2 i := fun i =>
        congrFun (hHe _ (hc01 u) p.2.2 hp) i
      rw [Block.deform_of_eq f (fun i => hdet _ i) hQP]
      have e1 : Block.tube (fun s => H (Real.smoothTransition u) s j)
          (Block.tube (fun s => (P s j).inv) p) =
          Block.tube (fun s => P s j) (Block.tube (fun s => (P s j).inv) p) := by
        simp only [Block.tube, hQP j]
      rw [e1, Block.tube_tube_inv (fun s => hdet s j)]
  have hfig : ∀ u, E.figure.map (Block.deform f P (H (Real.smoothTransition u))) =
      ⨆ j, (D j).figure.map (Block.tube fun t => H (Real.smoothTransition u) t j) := by
    intro u
    rw [hE, Figure.map_iSup]
    refine iSup_congr fun j => ?_
    exact (D j).figure_map_tube_map (hPj j) (contDiff_pi.1 (hQpath u).contDiff j)
      (fun t => hdet t j) _ (fun q hq => hloc u j q hq)
  refine Or.inl ⟨fun u p => Block.deform f P (H (Real.smoothTransition u)) p, ?_, ?_,
    ⟨Icc 0 1, isThreeBall_cube, subset_rfl, ?_⟩, ?_, congrArg _ ?_⟩
  · exact Block.contDiff_deform (H := fun u => H (Real.smoothTransition u)) hf hP.contDiff hdet
      hQsmooth
  · intro p
    show Block.deform f P (H (Real.smoothTransition 0)) p = p
    rw [hc0]
    exact Block.deform_of_eq f (fun j => hdet _ j) (fun j => congrFun (hH0 p.2.2) j)
  · intro u p hp
    apply Block.deform_of_zero
    intro j
    exact (hf0 j p (Or.inl hp)).eq_of_nhds
  · intro u _
    refine ⟨?_, ?_⟩
    · intro p hp p' hp' heq
      obtain ⟨j, q, hq, rfl⟩ := Diagram.exists_of_mem_support_of_figure_eq_iSup D _ E hE hp
      obtain ⟨i, q', hq', rfl⟩ := Diagram.exists_of_mem_support_of_figure_eq_iSup D _ E hE hp'
      have heq' : Block.tube (fun r => H (Real.smoothTransition u) r j) q =
          Block.tube (fun r => H (Real.smoothTransition u) r i) q' := by
        have e1 := (hloc u j q hq).eq_of_nhds
        have e2 := (hloc u i q' hq').eq_of_nhds
        rw [Block.tube_inv_tube (fun r => hdet r j)] at e1
        rw [Block.tube_inv_tube (fun r => hdet r i)] at e2
        rw [← e1, ← e2]
        exact heq
      have hts : q.2.2 = q'.2.2 := by
        have h3 : (Block.tube (fun r => H (Real.smoothTransition u) r j) q).2.2 =
            (Block.tube (fun r => H (Real.smoothTransition u) r i) q').2.2 :=
          congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq'
        exact h3
      have hpos : (H (Real.smoothTransition u) q.2.2 j).app (q.1, q.2.1) =
          (H (Real.smoothTransition u) q.2.2 i).app (q'.1, q'.2.1) := by
        have h1 : ((H (Real.smoothTransition u) q.2.2 j).app (q.1, q.2.1)).1 =
            ((H (Real.smoothTransition u) q'.2.2 i).app (q'.1, q'.2.1)).1 :=
          congrArg (fun z : ℝ × ℝ × ℝ => z.1) heq'
        have h2 : ((H (Real.smoothTransition u) q.2.2 j).app (q.1, q.2.1)).2 =
            ((H (Real.smoothTransition u) q'.2.2 i).app (q'.1, q'.2.1)).2 :=
          congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) heq'
        rw [← hts] at h1 h2
        exact Prod.ext h1 h2
      have hji : j = i := by
        by_contra hne
        exact (hHc _ (hc01 u) q.2.2).2.2 j i hne _ (hsq j q hq).1 _ (hsq i q' hq').1 hpos
      subst hji
      have hab : ((q.1, q.2.1) : ℝ × ℝ) = (q'.1, q'.2.1) :=
        Block.app_injective (ne_of_gt ((hHc _ (hc01 u) q.2.2).1 j)) hpos
      have hqq : q = q' := Prod.ext (Prod.mk.inj hab).1 (Prod.ext (Prod.mk.inj hab).2 hts)
      rw [hqq]
    · have hX' : X.pts = ⋃ j, Boundary.movePt (H (Real.smoothTransition u) 0 j) '' (A j).pts := by
        rw [hHe _ (hc01 u) 0 (Or.inl hδ.le)]
        exact hX
      have hY' : Y.pts = ⋃ j, Boundary.movePt (H (Real.smoothTransition u) 1 j) '' (B j).pts := by
        rw [hHe _ (hc01 u) 1 (Or.inr (by linarith))]
        exact hY
      obtain ⟨G, hG⟩ := exists_diagram_tubes D (hQpath u) X Y hX' hY'
      exact ⟨G, hG.trans (hfig u).symm⟩
  · show E'.figure = E.figure.map (Block.deform f P (H (Real.smoothTransition 1)))
    rw [hfig 1, hE', hc1]
    refine iSup_congr fun j => ?_
    congr 2
    funext t
    rw [hH1 t]

/-- Homotopic paths of block configurations give isomorphic diagrams: two diagrams whose figures
are the unions of the images of the figures of the same family of diagrams, carried along two
homotopic paths, are isomorphic. -/
theorem isomorphic_of_homotopic_tubes {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P P' : ℝ → κ → Block} (hP : Block.IsPath P)
    (h : Block.Homotopic P P') {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) (E E' : Diagram X Y)
    (hE : E.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P t j))
    (hE' : E'.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P' t j)) :
    E.Isomorphic E' := by
  induction h generalizing E E' with
  | rel P P' hstep =>
    exact Relation.EqvGen.rel _ _ (isotopic_tubes_of_homotopyStep D hP hstep hX hY E E' hE hE')
  | refl P =>
    exact Relation.EqvGen.rel _ _
      (isotopic_tubes_of_homotopyStep D hP (Block.homotopyStep_refl hP) hX hY E E' hE hE')
  | symm P P' h ih =>
    have hh := Block.Homotopic.isPath_iff_and_ends h
    exact Relation.EqvGen.symm _ _ (ih (hh.1.2 hP) (by rw [← hh.2.1]; exact hX)
      (by rw [← hh.2.2]; exact hY) E' E hE' hE)
  | trans P Q R h1 _ ih1 ih2 =>
    have hh := Block.Homotopic.isPath_iff_and_ends h1
    have hQ : Block.IsPath Q := hh.1.1 hP
    have hXQ : X.pts = ⋃ j, Boundary.movePt (Q 0 j) '' (A j).pts := by
      rw [hh.2.1]
      exact hX
    have hYQ : Y.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (B j).pts := by
      rw [hh.2.2]
      exact hY
    obtain ⟨G, hG⟩ := exists_diagram_tubes D hQ X Y hXQ hYQ
    exact Relation.EqvGen.trans _ _ _ (ih1 hP hX hY E G hE hG) (ih2 hQ hXQ hYQ G E' hG hE')

/-!
## Isotopies of one diagram of the family

An isotopy of one of the diagrams inside the tubes by maps of space, conjugated by the map of space
given by the path of its block, is an isotopy of the whole: it does not move the other tubes.
-/

/-- A deformation `H` of space, conjugated by the map of space given by a path of blocks: it
moves the tube of the path as `H` moves the cube. -/
def Block.tubeConj (P : ℝ → Block) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  Block.tube P (H t (Block.tube (fun s => (P s).inv) p))

/-- The conjugate of a jointly smooth deformation by the map of space given by a smooth path of
blocks with non-zero determinants is jointly smooth. -/
theorem Block.contDiff_tubeConj {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hdet : ∀ t, (P t).det ≠ 0) {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Block.tubeConj P H z.1 z.2 :=
  (Block.contDiff_tube hP).comp (hH.comp (contDiff_fst.prodMk
    ((Block.contDiff_tube (Block.contDiff_inv hP hdet)).comp contDiff_snd)))

/-- The conjugated deformation moves a point of the tube as the deformation moves the point. -/
theorem Block.tubeConj_tube {P : ℝ → Block} (hdet : ∀ t, (P t).det ≠ 0)
    (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) :
    Block.tubeConj P H t (Block.tube P p) = Block.tube P (H t p) := by
  rw [Block.tubeConj, Block.tube_inv_tube hdet]

/-- The conjugate of a deformation that is fixed outside the open cube fixes every point that
the inverse of the map of space given by the path does not carry into the open cube. -/
theorem Block.tubeConj_of_notMem {P : ℝ → Block} (hdet : ∀ t, (P t).det ≠ 0)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hfix : ∀ q ∉ openCube, H t q = q) {p : ℝ × ℝ × ℝ}
    (hp : Block.tube (fun s => (P s).inv) p ∉ openCube) : Block.tubeConj P H t p = p := by
  rw [Block.tubeConj, hfix _ hp, Block.tube_tube_inv hdet]

/-- **An isotopy of one diagram inside the tubes is an isotopy of the whole.** If the diagram
`F'` is isotopic to the `j`-th diagram of a family, the diagram formed by the family inside the
tubes of a path of block configurations is isotopic to the diagram formed in the same way after
`F'` has replaced the `j`-th diagram. -/
theorem isotopic_tubes_of_isotopic {κ : Type} [Fintype κ] [DecidableEq κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P) (j : κ)
    {F' : Diagram (A j) (B j)} (h : (D j).IsotopicB F') {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) (E E' : Diagram X Y)
    (hE : E.figure = ⨆ i, (D i).figure.map (Block.tube fun t => P t i))
    (hE' : E'.figure = ⨆ i, (Function.update D j F' i).figure.map (Block.tube fun t => P t i)) :
    E.IsotopicB E' := by
  obtain ⟨H, hH, h0, ⟨K, -, hK, hKfix⟩, hmid, hend⟩ | ⟨F, G, hF, hFG, hG⟩ := h
  swap
  · refine Or.inr (exists_isDeformationStep_tubes D hP j hFG hX hY E E' (hE.trans ?_)
      (hE'.trans ?_)) <;>
      refine iSup_congr fun i => ?_ <;>
      by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hF]
    · rw [Function.update_of_ne hij]
    · subst hij
      rw [Function.update_self, Function.update_self, hG]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
  have hfix : ∀ t, ∀ q ∉ openCube, H t q = q := fun t q hq =>
    hKfix t q fun hq' => hq (interior_cube_subset_openCube (interior_mono hK hq'))
  have hdet : ∀ t i, (P t i).det ≠ 0 := fun t i => ne_of_gt ((hP.isConfig t).1 i)
  have hPi : ∀ i, ContDiff ℝ ∞ (fun t => P t i) := fun i => contDiff_pi.1 hP.contDiff i
  have hsq : ∀ i, ∀ q ∈ (D i).support, (q.1, q.2.1) ∈ openSquare :=
    fun i q hq => ((D i).mem_openSquare_and_mem_Icc_of_mem_support hq).1
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Block.tube fun t => P t j with hΦ
  set Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Block.tube fun t => (P t j).inv with hΨ
  have dΦ : Differentiable ℝ Φ := (Block.contDiff_tube (hPi j)).differentiable (by simp)
  have hΘs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
      Block.tubeConj (fun t => P t j) H z.1 z.2 :=
    Block.contDiff_tubeConj (hPi j) (fun t => hdet t j) hH
  have dΘ : ∀ t, Differentiable ℝ (Block.tubeConj (fun t => P t j) H t) := fun t =>
    (contDiff_slice hΘs t).differentiable (by simp)
  have dH : ∀ t, Differentiable ℝ (H t) := fun t => (contDiff_slice hH t).differentiable (by simp)
  -- the other tubes are not moved
  have hother : ∀ t i, i ≠ j → ∀ q ∈ (D i).support,
      Block.tubeConj (fun t => P t j) H t =ᶠ[𝓝 (Block.tube (fun s => P s i) q)] id := by
    intro t i hij q hq
    have hcont : Continuous fun p : ℝ × ℝ × ℝ =>
        (((Block.tube (fun s => (P s i).inv) p).1, (Block.tube (fun s => (P s i).inv) p).2.1) :
          ℝ × ℝ) :=
      (Block.contDiff_tube (Block.contDiff_inv (hPi i) fun s => hdet s i)).continuous.fst.prodMk
        (Block.contDiff_tube (Block.contDiff_inv (hPi i) fun s => hdet s i)).continuous.snd.fst
    have hopen : IsOpen (openSquare : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_Ioo
    have hmem : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s i) q),
        ((Block.tube (fun s => (P s i).inv) p).1, (Block.tube (fun s => (P s i).inv) p).2.1) ∈
          openSquare := by
      refine hcont.continuousAt.eventually (hopen.mem_nhds ?_)
      show ((Block.tube (fun s => (P s i).inv) (Block.tube (fun s => P s i) q)).1,
        (Block.tube (fun s => (P s i).inv) (Block.tube (fun s => P s i) q)).2.1) ∈ openSquare
      rw [Block.tube_inv_tube fun s => hdet s i]
      exact hsq i q hq
    filter_upwards [hmem] with p hp
    refine Block.tubeConj_of_notMem (fun s => hdet s j) (hfix t) ?_
    intro hcube
    refine (hP.isConfig p.2.2).2.2 i j hij _ hp _ hcube.1 ?_
    have e1 := Block.tube_tube_inv (fun s => hdet s i) p
    have e2 := Block.tube_tube_inv (fun s => hdet s j) p
    have h1 : ((P p.2.2 i).app ((Block.tube (fun s => (P s i).inv) p).1,
        (Block.tube (fun s => (P s i).inv) p).2.1)).1 = p.1 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.1) e1
    have h2 : ((P p.2.2 i).app ((Block.tube (fun s => (P s i).inv) p).1,
        (Block.tube (fun s => (P s i).inv) p).2.1)).2 = p.2.1 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e1
    have h3 : ((P p.2.2 j).app ((Block.tube (fun s => (P s j).inv) p).1,
        (Block.tube (fun s => (P s j).inv) p).2.1)).1 = p.1 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.1) e2
    have h4 : ((P p.2.2 j).app ((Block.tube (fun s => (P s j).inv) p).1,
        (Block.tube (fun s => (P s j).inv) p).2.1)).2 = p.2.1 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e2
    exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
  -- the figure under the conjugated deformation
  have hfig : ∀ t, ∀ G : Diagram (A j) (B j), G.figure = (D j).figure.map (H t) →
      E.figure.map (Block.tubeConj (fun t => P t j) H t) =
        ⨆ i, (Function.update D j G i).figure.map (Block.tube fun t => P t i) := by
    intro t G hG
    rw [hE, Figure.map_iSup]
    refine iSup_congr fun i => ?_
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hG, Figure.map_map dΦ (dΘ t), Figure.map_map (dH t) dΦ]
      congr 1
      funext p
      exact Block.tubeConj_tube (fun s => hdet s i) H t p
    · rw [Function.update_of_ne hij]
      have e : ((D i).figure.map (Block.tube fun t => P t i)).map
          (Block.tubeConj (fun t => P t j) H t) =
          ((D i).figure.map (Block.tube fun t => P t i)).map id := by
        refine Figure.map_congr ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact hother t i hij _ ((D i).fst_mem_support_of_mem_figure hz)
        · rintro _ ⟨w, hw, rfl⟩ q
          exact (hother t i hij _ ((D i).apply_mem_support_of_mem_figure hw q)).eq_of_nhds
      rw [e, Figure.map_id]
  refine Or.inl ⟨Block.tubeConj (fun t => P t j) H, hΘs, ?_,
    ⟨Icc 0 1, isThreeBall_cube, subset_rfl, ?_⟩, fun t ht => ?_, ?_⟩
  · intro p
    rw [Block.tubeConj, h0, Block.tube_tube_inv fun s => hdet s j]
  · intro t p hp
    refine Block.tubeConj_of_notMem (fun s => hdet s j) (hfix t) fun hcube => hp ?_
    apply openCube_subset_interior_cube
    have e := Block.tube_tube_inv (fun s => hdet s j) p
    rw [← e]
    exact Block.tube_mem_openCube (fun s => (hP.isConfig s).2.1 j) hcube
  · obtain ⟨hinj, G, hG⟩ := hmid t ht
    refine ⟨?_, ?_⟩
    · have hGsupp : ∀ q ∈ (D j).support, ((H t q).1, (H t q).2.1) ∈ openSquare := by
        intro q hq
        have hq' : H t q ∈ G.support := by
          rw [(D j).support_eq_image_of_figure_eq G hG]
          exact mem_image_of_mem _ hq
        exact (G.mem_openSquare_and_mem_Icc_of_mem_support hq').1
      -- the image of a point of the `j`-th tube is not a point of another tube
      have hcross : ∀ q ∈ (D j).support, ∀ i, i ≠ j → ∀ q' ∈ (D i).support,
          Φ (H t q) ≠ Block.tube (fun s => P s i) q' := by
        intro q hq i hij q' hq' heq
        have hts : (H t q).2.2 = q'.2.2 := by
          have h3 : (Φ (H t q)).2.2 = (Block.tube (fun s => P s i) q').2.2 :=
            congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq
          exact h3
        have h1 : ((P (H t q).2.2 j).app ((H t q).1, (H t q).2.1)).1 =
            ((P q'.2.2 i).app (q'.1, q'.2.1)).1 := congrArg (fun z : ℝ × ℝ × ℝ => z.1) heq
        have h2 : ((P (H t q).2.2 j).app ((H t q).1, (H t q).2.1)).2 =
            ((P q'.2.2 i).app (q'.1, q'.2.1)).2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) heq
        rw [← hts] at h1 h2
        exact (hP.isConfig (H t q).2.2).2.2 i j hij _ (hsq i q' hq') _ (hGsupp q hq)
          (Prod.ext h1.symm h2.symm)
      intro p hp p' hp' heq
      obtain ⟨i, q, hq, rfl⟩ := Diagram.exists_of_mem_support_of_figure_eq_iSup D _ E hE hp
      obtain ⟨i', q', hq', rfl⟩ := Diagram.exists_of_mem_support_of_figure_eq_iSup D _ E hE hp'
      by_cases hij : i = j
      · subst hij
        rw [Block.tubeConj_tube fun s => hdet s i] at heq
        by_cases hij' : i' = i
        · subst hij'
          rw [Block.tubeConj_tube fun s => hdet s i'] at heq
          rw [hinj hq hq' (Block.tube_injective (fun s => hdet s i') heq)]
        · rw [(hother t i' hij' q' hq').eq_of_nhds] at heq
          exact absurd heq (hcross q hq i' hij' q' hq')
      · rw [(hother t i hij q hq).eq_of_nhds] at heq
        by_cases hij' : i' = j
        · subst hij'
          rw [Block.tubeConj_tube fun s => hdet s i'] at heq
          exact absurd heq.symm (hcross q' hq' i hij q hq)
        · rw [(hother t i' hij' q' hq').eq_of_nhds] at heq
          exact heq
    · obtain ⟨S, hS⟩ := exists_diagram_tubes (Function.update D j G) hP X Y
        hX hY
      exact ⟨S, hS.trans (hfig t G hG).symm⟩
  · obtain ⟨-, G, hG⟩ := hmid 1 (right_mem_Icc.2 zero_le_one)
    rw [hE', hfig 1 G hG, forgetParameters_iSup, forgetParameters_iSup]
    refine iSup_congr fun i => ?_
    rw [forgetParameters_map, forgetParameters_map]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self, hend, hG]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]

/-- Replacing one diagram of the family inside the tubes by an isomorphic diagram gives an
isomorphic diagram. -/
theorem isomorphic_tubes_of_isomorphic {κ : Type} [Fintype κ] [DecidableEq κ]
    {A B : κ → Boundary C} (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block}
    (hP : Block.IsPath P) (j : κ) {F F' : Diagram (A j) (B j)} (h : F.Isomorphic F')
    {X Y : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) (E E' : Diagram X Y)
    (hE : E.figure = ⨆ i, (Function.update D j F i).figure.map (Block.tube fun t => P t i))
    (hE' : E'.figure = ⨆ i, (Function.update D j F' i).figure.map (Block.tube fun t => P t i)) :
    E.Isomorphic E' := by
  induction h generalizing E E' with
  | rel F F' hiso =>
    have h1 : (Function.update D j F j).IsotopicB F' := by
      rw [Function.update_self]
      exact hiso
    refine Relation.EqvGen.rel _ _
      (isotopic_tubes_of_isotopic (Function.update D j F) hP j h1 hX hY E E' hE ?_)
    rw [Function.update_idem]
    exact hE'
  | refl F =>
    exact Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq (hE'.trans hE.symm))
  | symm F F' _ ih =>
    exact Relation.EqvGen.symm _ _ (ih E' E hE' hE)
  | trans F G F' _ _ ih1 ih2 =>
    obtain ⟨S, hS⟩ := exists_diagram_tubes (Function.update D j G) hP X Y hX hY
    exact Relation.EqvGen.trans _ _ _ (ih1 E S hE hS) (ih2 S E' hS hE')

/-- Replacing every diagram of the family inside the tubes by an isomorphic diagram gives an
isomorphic diagram. -/
theorem isomorphic_tubes_congr {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D D' : ∀ j, Diagram (A j) (B j)) (h : ∀ j, (D j).Isomorphic (D' j)) {P : ℝ → κ → Block}
    (hP : Block.IsPath P) {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) (E E' : Diagram X Y)
    (hE : E.figure = ⨆ i, (D i).figure.map (Block.tube fun t => P t i))
    (hE' : E'.figure = ⨆ i, (D' i).figure.map (Block.tube fun t => P t i)) :
    E.Isomorphic E' := by
  classical
  have key : ∀ s : Finset κ, ∀ G : Diagram X Y,
      G.figure = ⨆ i, (if i ∈ s then D' i else D i).figure.map (Block.tube fun t => P t i) →
      E.Isomorphic G := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro G hG
      refine Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq (hG.trans ?_))
      rw [hE]
      simp
    | insert a s ha ih =>
      intro G hG
      obtain ⟨S, hS⟩ := exists_diagram_tubes (fun i => if i ∈ s then D' i else D i) hP X Y hX hY
      refine Relation.EqvGen.trans _ _ _ (ih S hS) ?_
      refine isomorphic_tubes_of_isomorphic (fun i => if i ∈ s then D' i else D i) hP a (h a)
        hX hY S G ?_ ?_
      · rw [hS]
        refine iSup_congr fun i => ?_
        by_cases hi : i = a
        · subst hi
          rw [Function.update_self, if_neg ha]
        · rw [Function.update_of_ne hi]
      · rw [hG]
        refine iSup_congr fun i => ?_
        by_cases hi : i = a
        · subst hi
          rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hi]
          by_cases his : i ∈ s
          · rw [if_pos his, if_pos (Finset.mem_insert_of_mem his)]
          · rw [if_neg his, if_neg fun h' => his ((Finset.mem_insert.1 h').resolve_left hi)]
  refine key Finset.univ E' ?_
  rw [hE']
  simp

end RibbonGraphB

end
