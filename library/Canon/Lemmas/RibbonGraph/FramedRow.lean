/-
Diffeomorphisms of the plane that carry the points of an object of the category of ribbon diagrams
to the points of a row, after Cooke, Excision of skein categories and factorisation homology,
Definition 1.5.
-/
import Canon.Lemmas.Manifold.FieldTurn
import Canon.Lemmas.Manifold.SupportedMovePoints
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.PointInduction
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PointPaths

/-!
# Moving framed points to a row

* `RibbonGraphB.exists_isSupportedFamily_framedPoints`: framed points of a connected open subset of
  the plane are carried to any others by diffeomorphisms supported in the set.
* `RibbonGraphB.Boundary.exists_row_motion`: the points of an object are carried to those of a row.
* `RibbonGraphB.Boundary.exists_image`: the image of an object under a diffeomorphism.
-/

open Set Filter Function Manifold
open CategoryTheory (FreeMonoidalCategory)
open scoped ContDiff Topology

universe u

noncomputable section

namespace RibbonGraphB

/-- **Moving framed points.** Distinct points of a connected open subset of the plane, each with a
non-zero vector, are carried to any others by a family of diffeomorphisms supported in the
set. -/
theorem exists_isSupportedFamily_framedPoints {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hc : IsPreconnected U) {ι : Type*} [Finite ι] {x y v w : ι → ℝ × ℝ} (hx : Injective x)
    (hy : Injective y) (hxU : ∀ i, x i ∈ U) (hyU : ∀ i, y i ∈ U) (hv : ∀ i, v i ≠ 0)
    (hw : ∀ i, w i ≠ 0) :
    ∃ Θ, IsSupportedFamily U Θ ∧ ∀ i, Θ 1 (x i) = y i ∧ fderiv ℝ (Θ 1) (x i) (v i) = w i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ Θ, IsSupportedFamily U Θ ∧ (∀ i, Θ 1 (x i) = y i) ∧
      ∀ i ∈ s, fderiv ℝ (Θ 1) (x i) (v i) = w i by
    obtain ⟨Θ, hΘ, h1, h2⟩ := h Finset.univ
    exact ⟨Θ, hΘ, fun i => ⟨h1 i, h2 i (Finset.mem_univ i)⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_forall_apply_eq (by simp) hU hc hx hy hxU hyU
    exact ⟨Θ, hΘ, h, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Θ, hΘ, h1, h2⟩ := ih
    obtain ⟨N, hN, hN0, hNa, hNb⟩ := exists_path_ne_zero (a := fderiv ℝ (Θ 1) (x a) (v a))
      (fun h => hv a ((hΘ.bijective_fderiv 1 (x a)).1 (h.trans (map_zero _).symm))) (hw a)
    have hO : IsOpen (U \ y '' {i | i ≠ a}) := hU.sdiff (toFinite _).isClosed
    have d1 : ∀ q : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => p.1 - (y a).1) q =
        ContinuousLinearMap.fst ℝ ℝ ℝ := fun q => (hasFDerivAt_fst.sub_const _).fderiv
    have d2 : ∀ q : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => p.2 - (y a).2) q =
        ContinuousLinearMap.snd ℝ ℝ ℝ := fun q => (hasFDerivAt_snd.sub_const _).fderiv
    obtain ⟨Ξ, hΞ, hfix, hder⟩ := exists_supportedFamily_turning (P := {y a}) (W := univ) hO
      isCompact_singleton (singleton_subset_iff.2 ⟨hyU a, fun ⟨i, hi, e⟩ => hi (hy e)⟩) isOpen_univ
      (subset_univ _) (F₁ := fun p => p.1 - (y a).1) (F₂ := fun p => p.2 - (y a).2)
      (ν₁ := fun _ => (1, 0)) (ν₂ := fun _ => (0, 1))
      (contDiff_fst.sub contDiff_const).contDiffOn (contDiff_snd.sub contDiff_const).contDiffOn
      contDiffOn_const contDiffOn_const (by rintro _ rfl; simp) (by rintro _ rfl; simp [d1, d2])
      (by rintro _ rfl; simp [d1, d2]) (N := fun s _ => N s)
      (hN.comp contDiff_fst).contDiffOn (by
        rintro s - _ rfl
        rw [d1, d2]
        by_contra! h
        exact hN0 s (Prod.ext h.1 h.2))
    have hd : ∀ i, fderiv ℝ (fun p => Ξ 1 (Θ 1 p)) (x i) (v i) =
        fderiv ℝ (Ξ 1) (y i) (fderiv ℝ (Θ 1) (x i) (v i)) := fun i => by
      rw [← h1 i, fderiv_fun_comp _ ((hΞ.contDiff 1).differentiable (by simp) _)
        ((hΘ.contDiff 1).differentiable (by simp) _)]
      rfl
    refine ⟨fun t p => Ξ t (Θ t p), (hΞ.mono sdiff_subset).comp hΘ, fun i => ?_, fun i hi => ?_⟩
    · show Ξ 1 (Θ 1 (x i)) = y i
      by_cases h : i = a
      · rw [h, h1, hfix 1 _ rfl]
      · rw [h1, hΞ.eq_of_notMem 1 fun hi => hi.2 ⟨i, h, rfl⟩]
    · rw [hd]
      by_cases h : i = a
      · rw [h, ← hNa, hder _ rfl, hNb]
      · obtain ⟨-, -, -, K, hK, hKO, hid⟩ := id hΞ
        have e : Ξ 1 =ᶠ[𝓝 (y i)] id := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hi => (hKO hi).2 ⟨i, h, rfl⟩]
            with p hp using hid 1 p hp
        rw [e.fderiv_eq, fderiv_id, h2 i (Finset.mem_of_mem_insert_of_ne hi h)]
        rfl

variable {C : Type u}

/-- Every object has the colours and the directions of a row. -/
theorem Boundary.exists_row_bijOn (A : Boundary C) :
    ∃ (X : FreeMonoidalCategory (C × Bool))
      (g : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool),
      BijOn g A.pts (RibbonDiagramB.boundary X).pts ∧ ∀ a ∈ A.pts, (g a).2.2 = a.2.2 := by
  classical
  induction hn : A.pts.ncard generalizing A with
  | zero =>
    have hA := (Set.ncard_eq_zero A.finite).1 hn
    exact ⟨FreeMonoidalCategory.unit, id, by
      rw [hA]
      exact bijOn_empty _, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (s := A.pts) (by omega)
    obtain ⟨X, g, hg, hc⟩ := ih (A.erase a₀) (by
      show (A.pts \ {a₀}).ncard = n
      rw [Set.ncard_sdiff_singleton_of_mem ha₀, hn]
      rfl)
    let f : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := fun a =>
      if a = a₀ then movePt Block.lHalf ((1 / 2, 1 / 2), (1, 0), a₀.2.2)
      else movePt Block.rHalf (g a)
    have f0 : f a₀ = movePt Block.lHalf ((1 / 2, 1 / 2), (1, 0), a₀.2.2) := if_pos rfl
    have f1 : ∀ a ≠ a₀, f a = movePt Block.rHalf (g a) := fun a h => if_neg h
    refine ⟨(FreeMonoidalCategory.of a₀.2.2).tensor X, f, ?_, fun a ha => ?_⟩
    · have hpts : (RibbonDiagramB.boundary ((FreeMonoidalCategory.of a₀.2.2).tensor X)).pts =
          {f a₀} ∪ movePt Block.rHalf '' (RibbonDiagramB.boundary X).pts := by
        rw [f0]
        exact congrArg (· ∪ _) image_singleton
      have hr : Block.rHalf.det ≠ 0 := by norm_num [Block.rHalf, Block.det_rect]
      have h1 : BijOn f (A.pts \ {a₀}) (movePt Block.rHalf '' (RibbonDiagramB.boundary X).pts) :=
        ((RibbonDiagramB.movePt_injective hr).injOn.bijOn_image.comp hg).congr fun a ha =>
          (f1 a ha.2).symm
      rw [hpts, ← union_sdiff_cancel (singleton_subset_iff.2 ha₀)]
      refine (bijOn_singleton.2 rfl).union h1 ((injOn_union disjoint_sdiff_right).2
        ⟨injOn_singleton _ _, h1.injOn, ?_⟩)
      rintro _ rfl b hb e
      have h2 := (RibbonDiagramB.boundary X).mem_openSquare _ (hg.mapsTo hb)
      rw [f0, f1 b hb.2] at e
      have e2 := congrArg (fun z => z.1.2) e
      simp only [movePt, Block.lHalf, Block.rHalf, Block.app_rect] at e2
      linarith [h2.2.1]
    · by_cases h : a = a₀
      · rw [h, f0]
        rfl
      · rw [f1 a h, ← hc a ⟨ha, h⟩]
        rfl

/-- **Every object is carried to a row** by a family of diffeomorphisms of the plane supported in
the open square. -/
theorem Boundary.exists_row_motion (A : Boundary C) :
    ∃ (X : FreeMonoidalCategory (C × Bool)) (Θ : ℝ → ℝ × ℝ → ℝ × ℝ),
      IsSupportedFamily openSquare Θ ∧ (RibbonDiagramB.boundary X).pts =
        (fun a => (Θ 1 a.1, fderiv ℝ (Θ 1) a.1 a.2.1, a.2.2)) '' A.pts := by
  obtain ⟨X, g, hg, hc⟩ := A.exists_row_bijOn
  have := A.finite.to_subtype
  have hm : ∀ a : A.pts, g a ∈ (RibbonDiagramB.boundary X).pts := fun a => hg.mapsTo a.2
  obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_framedPoints (ι := A.pts)
    (x := fun a => a.1.1) (y := fun a => (g a).1) (v := fun a => a.1.2.1) (w := fun a => (g a).2.1)
    isOpen_openSquare ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected
    (fun a b e => Subtype.ext (A.position_injective _ a.2 _ b.2 e))
    (fun a b e => Subtype.ext (hg.injOn a.2 b.2
      ((RibbonDiagramB.boundary X).position_injective _ (hm a) _ (hm b) e)))
    (fun a => A.mem_openSquare _ a.2)
    (fun a => (RibbonDiagramB.boundary X).mem_openSquare _ (hm a))
    (fun a => A.framing_ne_zero _ a.2)
    fun a => (RibbonDiagramB.boundary X).framing_ne_zero _ (hm a)
  refine ⟨X, Θ, hΘ, ?_⟩
  rw [← hg.image_eq]
  refine image_congr fun a ha => ?_
  rw [(h ⟨a, ha⟩).1, (h ⟨a, ha⟩).2, ← hc a ha]

/-- The image of an object under a diffeomorphism of the open square. -/
theorem Boundary.exists_image (B : Boundary C) {Θ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hΘ : IsSupportedFamily openSquare Θ) :
    ∃ B' : Boundary C,
      B'.pts = (fun a => (Θ 1 a.1, fderiv ℝ (Θ 1) a.1 a.2.1, a.2.2)) '' B.pts :=
  ⟨{ pts := (fun a => (Θ 1 a.1, fderiv ℝ (Θ 1) a.1 a.2.1, a.2.2)) '' B.pts
     finite := B.finite.image _
     mem_openSquare := by
       rintro _ ⟨a, ha, rfl⟩
       exact hΘ.mapsTo 1 (B.mem_openSquare a ha)
     framing_ne_zero := by
       rintro _ ⟨a, ha, rfl⟩ h
       exact B.framing_ne_zero a ha ((hΘ.bijective_fderiv 1 a.1).1 (h.trans (map_zero _).symm))
     position_injective := by
       rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
       rw [B.position_injective a ha b hb ((hΘ.bijective 1).1 h)] }, rfl⟩

end RibbonGraphB

end
