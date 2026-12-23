/-
General position for lists of slabs, for the locality of skein categories in Cooke, Excision of
skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Main
import Canon.Lemmas.RibbonGraph.Surface.Generic.OfDiagram
import Canon.Lemmas.RibbonGraph.Surface.Locality.Common

/-!
# General position for lists of slabs

A smooth family of stages of a diagram, with finitely many lists of slabs between regular levels at
given times, is moved by isotopies of the stages through which these lists stay lists of slabs, so
that in the end each stage has a list of slabs refining those given at its time. In particular
every diagram is isomorphic to one with a list of slabs over members of the family.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_refining_motion`
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_isSlabList`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S E : SurfaceDiagram U A B} {P : Opens M → Prop}

/-- A list of slabs of one diagram is one of another in which its ends have the property and its
slabs lie over their members. -/
theorem IsSlabList.transfer {Q Q' : ℝ → Prop} :
    ∀ {l : List (Opens M × ℝ)} {a b : ℝ}, S.IsSlabList P Q a l b →
      (∀ t ∈ slabs a l, Q' t.1 ∧ Q' t.2.2 ∧
        ∀ x ∈ E.support, x.2 ∈ Icc t.1 t.2.2 → x.1 ∈ t.2.1) →
      E.IsSlabList P Q' a l b
  | [], _, _, h, _ => h
  | (_, _) :: _, _, _, ⟨h1, h2, h3, h4, _, _, _, h⟩, hE => by
    obtain ⟨g1, g2, g3⟩ := hE _ List.mem_cons_self
    exact ⟨h1, h2, h3, h4, g1, g2, g3,
      IsSlabList.transfer h fun t ht => hE t (List.mem_cons_of_mem _ ht)⟩

/-- The velocities upwards along the coupons of an image are positive in the diagram with its
figure too. -/
theorem upward_of_image {Θ G : M × ℝ → M × ℝ}
    (hG : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) G)
    (hΘ : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ)
    (hE : E.figure = S.figure.mapSpace G)
    (h : ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceDeriv (fun y => Θ (G (S.plaque c y))) q (0, 1)).2.2)
    (c' : Fin E.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < (spaceMapDeriv Θ (E.plaque c' q) (spaceDeriv (E.plaque c') q (0, 1))).2.2 := by
  have hw : (unitSquare.domRestrict (E.plaque c'), Arrow.mk (E.colouring.coupon c')) ∈
      (S.figure.mapSpace G).2 := hE ▸ mem_range_self c'
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw
  obtain ⟨c'', hc''⟩ := exists_plaque_map_of_figure_eq hE c fun q _ => hG _
  obtain rfl : c'' = c' := (E.plaque_injective c'' c' q q hq hq
    ((hc'' q hq).1.trans (congrArg (fun w => w.1 ⟨q, hq⟩) hc))).1
  have hm := (S.contMDiff_plaque c).mdifferentiableAt (n := ∞) (x := q) (by simp)
  rw [(hc'' q hq).1, (hc'' q hq).2, ← spaceMapCLM_apply, ← spaceMapCLM_apply,
    ← spaceDeriv_comp_space (hG _) hm,
    ← spaceDeriv_comp_space (g := fun y => G (S.plaque c y)) (hΘ _) ((hG _).comp q hm)]
  exact h c q hq

variable [T2Space M]

/-- A motion with compact support inside moves a diagram through isomorphic ones. -/
theorem exists_isomorphic_stage (S : SurfaceDiagram U A B) {Φ : ℝ → M × ℝ → M × ℝ}
    {K : Set (M × ℝ)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => Φ z.1 z.2))
    (hKc : IsCompact K) (hK : K ⊆ (U : Set M) ×ˢ Ioo 0 1) (h0 : ∀ q, Φ 0 q = q)
    (hid : ∀ σ, ∀ q ∉ K, Φ σ q = q)
    (hbij : ∀ σ ∈ Icc (0 : ℝ) 1, Bijective (Φ σ) ∧
      ∀ q, 0 < det3 (spaceMapDeriv (Φ σ) q (1, 0, 0)) (spaceMapDeriv (Φ σ) q (0, 1, 0))
        (spaceMapDeriv (Φ σ) q (0, 0, 1)))
    (hup : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (Φ σ) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ E : SurfaceDiagram U A B, S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (Φ σ) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, σ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg hσ.1 hs.1, mul_le_one₀ hσ.2 hs.1 hs.2⟩
  obtain ⟨E, hiso, hE⟩ := S.exists_isomorphic_of_motion (F := fun s => Φ (σ * s)) isOpen_univ
    (subset_univ _)
    (hΦ.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffOn
    (fun x _ => by simp [h0]) (fun s hs => (hbij _ (hI s hs)).1.1.injOn)
    (fun s hs x _ => (hbij _ (hI s hs)).2 x) (fun s hs => hup _ (hI s hs))
    (fun s hs x _ h1 h2 => by
      by_cases hx : x ∈ K
      · refine hK (by_contra fun h => ?_)
        have e : Φ (σ * s) x = x := (hbij _ (hI s hs)).1.1 (hid _ _ h)
        exact h (by rwa [e])
      · rw [hid _ x hx]
        exact ⟨h1, h2⟩)
    (fun top a _ => (hKc.isClosed.isOpen_compl.eventually_mem (x := (a.1.proj, level top))
      fun h => level_notMem_openUnit top (hK h).2).mono fun x hx s => hid _ x hx)
  exact ⟨E, hiso, by simpa using hE⟩

/-- **General position for lists of slabs.** Finitely many lists of slabs of stages of a family
at given times stay lists of slabs along a motion of the stages by isotopies, after which every
stage has a list of slabs that refines those given at its time. -/
theorem exists_refining_motion (S : SurfaceDiagram U A B) (hP : IsFineBasisOn U P)
    {F : ℝ → M × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ t ∈ Icc (0 : ℝ) 1, ∀ top, ∀ a ∈ (if top then B else A).pts,
      F t (a.1.proj, level top) = (a.1.proj, level top))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (F t))
    {ι : Type*} [Finite ι] (τ : ι → ℝ) (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1)
    (l : ι → List (Opens M × ℝ))
    (hl : ∀ i, ∀ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (F (τ i)) →
      E.IsSlabList P E.IsRegularLevel 0 (l i) 1) :
    ∃ (Φ : ℝ → ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × ℝ × M × ℝ => Φ z.1 z.2.1 z.2.2) ∧
      IsCompact K ∧ K ⊆ (U : Set M) ×ˢ Ioo 0 1 ∧ (∀ t q, Φ 0 t q = q) ∧
      (∀ σ t, ∀ q ∉ K, Φ σ t q = q) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (Bijective (Φ σ t) ∧
          ∀ q, 0 < det3 (spaceMapDeriv (Φ σ t) q (1, 0, 0)) (spaceMapDeriv (Φ σ t) q (0, 1, 0))
            (spaceMapDeriv (Φ σ t) q (0, 0, 1))) ∧
        InjOn (fun x => Φ σ t (F t x)) S.support ∧
        ∀ E₀ : SurfaceDiagram U A B, E₀.figure = S.figure.mapSpace (F t) →
          (∀ c, ∀ q ∈ unitSquare,
            0 < (spaceMapDeriv (Φ σ t) (E₀.plaque c q) (spaceDeriv (E₀.plaque c) q (0, 1))).2.2) ∧
          ∃ E : SurfaceDiagram U A B, E₀.SpaceIsotopic E ∧
            E.figure = S.figure.mapSpace fun x => Φ σ t (F t x)) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ E : SurfaceDiagram U A B,
        (E.figure = S.figure.mapSpace fun x => Φ σ (τ i) (F (τ i) x)) →
          E.IsSlabList P E.IsRegularLevel 0 (l i) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ E : SurfaceDiagram U A B,
        (E.figure = S.figure.mapSpace fun x => Φ 1 t (F t x)) →
          ∃ l', E.IsSlabList P E.IsRegularLevel 0 l' 1 ∧ ∀ i, τ i = t → SlabRefines (l i) l' := by
  have hFt : ∀ t, MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F t) :=
    fun t => (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  choose E₀ hE₀ using fun i => (hS (τ i) (hτ i)).2
  let ι' := Σ i, {x // x ∈ slabs 0 (l i)}
  have : ∀ i, Finite {x // x ∈ slabs 0 (l i)} := fun i => (List.finite_toSet _).to_subtype
  have hslab : ∀ p : ι', _ := fun p => (hl p.1 _ (hE₀ p.1)).of_mem_slabs p.2.2
  have hreg : ∀ (i : ι) (h : ℝ), (E₀ i).IsRegularLevel h →
      IsRegularHeight (fun r s => F (τ i) (S.strand r s)) (fun c q => F (τ i) (S.plaque c q)) h :=
    fun i h => (isRegularLevel_iff_isRegularHeight (hFt _) (hE₀ i) h).1
  obtain ⟨Φ, K, hΦ, hKc, hK, h0, hid, hmot, hval, hL⟩ :=
    (isDiagramPath_of_family hF hface hS).exists_sliceable_motion hP (fun p : ι' => τ p.1)
      (fun p => p.2.1.1) (fun p => p.2.1.2.2) (fun p => p.2.1.2.1) (fun p => hτ p.1)
      (fun p => ⟨(hslab p).2.2.2.2.1,
        (hslab p).2.2.1.le.trans (hslab p).2.2.2.2.2.1⟩)
      (fun p => ⟨(hslab p).2.2.2.2.1.trans (hslab p).2.2.1.le, (hslab p).2.2.2.2.2.1⟩)
      (fun p => (hslab p).2.2.1.le) (fun p => hreg p.1 _ (hslab p).2.2.2.2.2.2.1)
      (fun p => hreg p.1 _ (hslab p).2.2.2.2.2.2.2.1)
      (fun p => (liesOverBetween_iff (hE₀ p.1) _ _ _).2 (hslab p).2.2.2.2.2.2.2.2)
  have hΦt : ∀ σ t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Φ σ t) :=
    fun σ t => hΦ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
  have hd : ∀ σ t, MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun x => Φ σ t (F t x)) := fun σ t =>
    ((hΦt σ t).mdifferentiable (by simp)).comp (hFt t)
  have hkeep : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ E : SurfaceDiagram U A B,
      (E.figure = S.figure.mapSpace fun x => Φ σ (τ i) (F (τ i) x)) →
        E.IsSlabList P E.IsRegularLevel 0 (l i) 1 := by
    intro σ hσ i E hE
    refine (hl i _ (hE₀ i)).transfer fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hval σ hσ ⟨i, x, hx⟩
    exact ⟨(isRegularLevel_iff_isRegularHeight (hd σ (τ i)) hE _).2 h1,
      (isRegularLevel_iff_isRegularHeight (hd σ (τ i)) hE _).2 h2,
      (liesOverBetween_iff hE _ _ _).1 h3⟩
  refine ⟨Φ, K, hΦ, hKc, hK, h0, hid, fun σ hσ t ht => ⟨⟨(hmot σ hσ t ht).1, (hmot σ hσ t ht).2.1⟩,
    fun x hx y hy e => (hS t ht).1 hx hy ((hmot σ hσ t ht).1.1 e), fun G hG => ?_⟩, hkeep,
    fun t ht E hE => ?_⟩
  · have hup : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
        0 < (spaceMapDeriv (Φ s t) (G.plaque c q) (spaceDeriv (G.plaque c) q (0, 1))).2.2 :=
      fun s hs => upward_of_image (hFt t) ((hΦt s t).mdifferentiable (by simp)) hG
        (hmot s hs t ht).2.2
    obtain ⟨E, hiso, hE⟩ := G.exists_isomorphic_stage (Φ := fun s => Φ s t)
      (hΦ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))) hKc hK (h0 t)
      (fun s => hid s t) (fun s hs => ⟨(hmot s hs t ht).1, (hmot s hs t ht).2.1⟩) hup hσ
    refine ⟨hup σ hσ, E, hiso, ?_⟩
    rw [hE, hG, SurfaceFigure.mapSpace_comp _ (fun z _ => (hΦt σ t).mdifferentiableAt (by simp))
      fun z _ => hFt t _]
  · obtain ⟨L, hLI, hL0, hL1, hmem, hLreg, hW⟩ := hL t ht
    obtain ⟨l', hl', hR, hthrough⟩ := E.exists_isSlabList (P := P) (Q := E.IsRegularLevel) L
      (fun h W h' => ∀ p : ι', τ p.1 = t → Icc h h' ⊆ Icc p.2.1.1 p.2.1.2.2 → W ≤ p.2.1.2.1)
      (fun h hh => ⟨hLI hh, (isRegularLevel_iff_isRegularHeight (hd 1 t) hE h).2 (hLreg h hh)⟩)
      (fun h hh h' hh' hlt hgap => by
        obtain ⟨W, hPW, -, hlies, hWO⟩ := hW h hh h' hh' hlt hgap
        exact ⟨W, hPW, (liesOverBetween_iff hE h h' W).1 hlies, hWO⟩)
      hL0 hL1 zero_le_one
    refine ⟨l', hl', fun i hi => ?_⟩
    have hli := hkeep 1 ⟨zero_le_one, le_rfl⟩ i E (hi ▸ hE)
    refine hli.refines_of_slabs hl' (fun p hp => ?_) fun x hx x' hx' h1 h2 =>
      hR x' hx' ⟨i, x, hx⟩ hi (Icc_subset_Icc h1 h2)
    obtain ⟨x, hx, rfl⟩ := exists_mem_slabs _ 0 hp
    obtain ⟨-, hx0, hxlt, hx1, -⟩ := hli.of_mem_slabs hx
    exact hthrough _ (hmem ⟨i, x, hx⟩ hi).2 (hx0.trans_lt hxlt) hx1

/-- **Existence of lists of slabs.** Every diagram is isomorphic to one with a list of slabs
between regular levels over members of a fine basis. -/
theorem exists_isomorphic_isSlabList (S : SurfaceDiagram U A B) (hP : IsFineBasisOn U P) :
    ∃ E : SurfaceDiagram U A B, S.SpaceIsotopic E ∧
      ∃ l, E.IsSlabList P E.IsRegularLevel 0 l 1 := by
  obtain ⟨Φ, K, -, -, -, -, -, hmot, -, hL⟩ := S.exists_refining_motion hP (F := fun _ q => q)
    contMDiff_snd (fun _ _ _ _ _ => rfl)
    (fun _ _ => ⟨injOn_id _, S, (SurfaceFigure.mapSpace_id _).symm⟩) (ι := Empty) Empty.elim
    (fun i => i.elim) Empty.elim fun i => i.elim
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, E, hiso, hE⟩ :=
    (hmot 1 ⟨zero_le_one, le_rfl⟩ 0 h00).2.2 S (SurfaceFigure.mapSpace_id _).symm
  obtain ⟨l, hl, -⟩ := hL 0 h00 E hE
  exact ⟨E, hiso, l, hl⟩

end RibbonGraphB.SurfaceDiagram

end
