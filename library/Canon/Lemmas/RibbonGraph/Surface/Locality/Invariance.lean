/-
Invariance of the values of lists of regular levels, for the locality of skein categories in
Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.SystemValue
import Canon.Lemmas.RibbonGraph.Surface.EmbeddingIsotopy
import Canon.Lemmas.RibbonGraph.Surface.Locality.Continuation
import Canon.Lemmas.RibbonGraph.Surface.Locality.GenericPosition

/-!
# Invariance of values

Two lists of regular levels of one diagram have the same value, and so do lists of isomorphic
diagrams. A family of stages that stands still near the bottom and the top is moved into general
position, keeping the lists at its ends, and the value is followed along it. An isotopy is fixed
only outside a ball that may touch the bottom and the top, so it is applied to the padded
diagrams, which such families connect to the diagrams themselves.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.IsStageFamily`: families of stages that start at the diagram and
  stand still near its bottom and top.

## Main statements

* `RibbonGraphB.SkeinSystem.HasValue.eq_of_isSlabList`
* `RibbonGraphB.SkeinSystem.HasValue.eq_of_isomorphic`
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_isCutList`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open FurtherNotions.CouponTurn FurtherNotions.SurfaceDeformation
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

/-- The maps `F t` are stages of moving the diagram `S`: they start at the identity, stand still
near the bottom and the top, and carry `S` injectively onto diagrams. -/
structure IsStageFamily (S : SurfaceDiagram U A B) (F : ℝ → M × ℝ → M × ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2)
  zero : ∀ x, F 0 x = x
  face : ∀ top, ∀ c ∈ (if top then B else A).pts,
    ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x
  stage : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
    ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (F t)

/-- Standing still is a family of stages. -/
theorem isStageFamily_id (S : SurfaceDiagram U A B) : S.IsStageFamily fun _ x => x :=
  ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => Eventually.of_forall fun _ _ => rfl,
    fun _ _ => ⟨injOn_id _, S, (SurfaceFigure.mapSpace_id _).symm⟩⟩

/-- A family of stages of a diagram is one of the diagrams nearby on a path of changes of the
parameters of its coupons. -/
theorem eventually_isStageFamily_turn {S : SurfaceDiagram U A B}
    {R : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ} (hR : ∀ c, ContDiff ℝ ∞ (R c))
    (HR : ∀ t ∈ Icc (0 : ℝ) 1, IsTurn S fun c q => R c (t, q)) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {Φ : ℝ → M × ℝ → M × ℝ} (hΦ : (turn S (HR a ha)).IsStageFamily Φ) :
    ∀ᶠ t in 𝓝 a, ∀ ht : t ∈ Icc (0 : ℝ) 1, (turn S (HR t ht)).IsStageFamily Φ := by
  have hΦt : ∀ σ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Φ σ) :=
    fun σ => hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- the images of the coupons climb at the given time, hence at the times nearby
  have hcont : ∀ c, Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ (fun p => (Φ z.2.1 (S.plaque c (R c (z.1, p)))).2) z.2.2 (0, 1) := fun c => by
    have hs : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ =>
        (Φ z.1.2.1 (S.plaque c (R c (z.1.1, z.2)))).2 :=
      (contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_fst.snd.fst.contMDiff.prodMk
        ((S.contMDiff_plaque c).comp
          ((hR c).comp (contDiff_fst.fst.prodMk contDiff_snd)).contMDiff)))).contDiff
    exact (ContDiff.fderiv (n := 0) (f := fun (z : ℝ × ℝ × ℝ × ℝ) (p : ℝ × ℝ) =>
      (Φ z.2.1 (S.plaque c (R c (z.1, p)))).2) hs contDiff_snd.snd (by simp)).continuous.clm_apply
        continuous_const
  have hup : ∀ᶠ t in 𝓝 a, ∀ c, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ unitSquare,
      0 < fderiv ℝ (fun p => (Φ x.1 (S.plaque c (R c (t, p)))).2) x.2 (0, 1) :=
    eventually_all.2 fun c => (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually fun x hx => by
        obtain ⟨-, D, hD⟩ := hΦ.stage x.1 hx.1
        exact (hcont c).continuousAt.eventually (lt_mem_nhds
          (fderiv_plaque_pos_of_figure_eq (hΦt x.1) hD c hx.2))
  filter_upwards [hup] with t ht ht'
  have h : forgetParameters (turn S (HR a ha)).figure =
      forgetParameters (turn S (HR t ht')).figure :=
    (forgetParameters_figure_turn S _).trans (forgetParameters_figure_turn S _).symm
  refine ⟨hΦ.contMDiff, hΦ.zero, hΦ.face, fun σ hσ => ?_⟩
  obtain ⟨hinj, D, hD⟩ := hΦ.stage σ hσ
  exact ⟨support_eq_of_forgetParameters_eq h ▸ hinj,
    exists_figure_eq_mapSpace h (hΦt σ) hinj hD fun c q hq => ht c (σ, q) ⟨hσ, hq⟩⟩

/-- A list of slabs between regular levels is one of every diagram with the same figure. -/
theorem IsSlabList.congr {S T : SurfaceDiagram U A B} {l : List (Opens M × ℝ)} {a b : ℝ}
    (h : S.IsSlabList P S.IsRegularLevel a l b) (e : T.figure = S.figure) :
    T.IsSlabList P T.IsRegularLevel a l b :=
  h.transfer fun t ht => by
    obtain ⟨-, -, -, -, -, -, h₁, h₂, h₃⟩ := h.of_mem_slabs ht
    refine ⟨h₁.congr e, h₂.congr e, fun x hx => h₃ x ?_⟩
    rwa [support_eq_figure, ← e, ← support_eq_figure]

variable [T2Space M]

/-- **Padded isotopies.** An isotopy squeezed into the middle third is a family of stages of the
padded diagram that ends at the padded second diagram, up to the parameters of its coupons. -/
theorem IsIsotopy.exists_stageFamily_padded {H : ℝ → M × ℝ → M × ℝ}
    {S S' P₀ : SurfaceDiagram U A B} (h : IsIsotopy H S S')
    (hP₀ : P₀.figure = S.figure.padded A B) :
    ∃ H', P₀.IsStageFamily H' ∧ forgetParameters (S'.figure.padded A B) =
      forgetParameters (P₀.figure.mapSpace (H' 1)) := by
  obtain ⟨hsm, h0, ⟨K, -, hK, hKfix⟩, hH, hfin⟩ := h
  have hHt : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H s) :=
    fun s => hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hHfix : ∀ s (y : M × ℝ), y.2 ∉ Ioo (0 : ℝ) 1 → H s y = y := fun s y hy => by
    refine hKfix s y fun hyK => hy ?_
    have h1 := interior_mono hK hyK
    rw [interior_prod_eq, interior_Icc] at h1
    exact h1.2
  set H' : ℝ → M × ℝ → M × ℝ := fun s y => middleThird (H s (y.1, 3 * y.2 - 1)) with hH'
  have hH'sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H' z.1 z.2) :=
    contMDiff_middleThird.comp (hsm.comp (contMDiff_fst.prodMk ((contMDiff_fst.comp
      contMDiff_snd).prodMk (((contDiff_const.mul contDiff_id).sub
        contDiff_const).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))))
  have hconj : ∀ s (y : M × ℝ), H' s (middleThird y) = middleThird (H s y) := fun s y => by
    simp only [hH', middleThird, show 3 * (y.2 / 3 + 1 / 3) - 1 = y.2 by ring]
  have hfix : ∀ s (y : M × ℝ), y.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) → H' s y = y := fun s y hy => by
    have h1 : H s (y.1, 3 * y.2 - 1) = (y.1, 3 * y.2 - 1) := hHfix s _ fun h => hy
      ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [hH', h1]
    exact Prod.ext rfl (by simp only [middleThird]; ring)
  have hH't : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H' s) :=
    fun s => hH'sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hpad : ∀ s (E : SurfaceDiagram U A B), E.figure = S.figure.mapSpace (H s) →
      E.figure.padded A B = P₀.figure.mapSpace (H' s) := fun s E hE => by
    rw [hP₀, SurfaceFigure.padded_mapSpace _ _ _ (hHt s) (hH't s) (hconj s) (hfix s), hE]
  have hmid : ∀ x ∈ P₀.support, x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      ∃ y ∈ S.support, middleThird y = x := by
    intro x hx hxI
    rw [P₀.support_eq_figure, hP₀] at hx
    suffices h : x ∈ middleThird '' S.support from h
    rw [S.support_eq_figure, ← SurfaceFigure.points_mapSpace]
    rcases hx with ⟨z, hz | hz | hz, rfl⟩ | hx
    · exact Or.inl ⟨z, hz, rfl⟩
    · obtain ⟨a, -, t, ht, u, -, w, -, c, rfl⟩ := hz
      exact absurd hxI.1 (not_le.2 ht.2)
    · obtain ⟨a, -, t, ht, u, -, w, -, c, rfl⟩ := hz
      exact absurd hxI.2 (not_le.2 ht.1)
    · obtain ⟨w, hw | hw | hw, hxw⟩ := mem_iUnion₂.1 hx
      · exact Or.inr (mem_iUnion₂.2 ⟨w, hw, hxw⟩)
      · exact (notMem_empty w hw).elim
      · exact (notMem_empty w hw).elim
  refine ⟨H', ⟨hH'sm, fun x => ?_, fun top c _ => ?_, fun t ht => ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [hH', h0, middleThird]
    exact Prod.ext rfl (by ring)
  · have hev : ∀ᶠ h in 𝓝 (level top), h ∉ Icc (1 / 3 : ℝ) (2 / 3) :=
      isClosed_Icc.isOpen_compl.mem_nhds fun h => by cases top <;> norm_num [level] at h
    filter_upwards [(continuousAt_snd (p := ((c.1.proj, level top) : M × ℝ))).eventually hev]
      with x hx s using hfix s x hx
  · obtain ⟨hinj, E, hE⟩ := hH t ht
    have hin : ∀ x ∈ P₀.support, x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
        (H' t x).2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
      intro x hx hxI
      obtain ⟨y, hy, rfl⟩ := hmid x hx hxI
      have hHy : H t y ∈ E.support := support_eq_image hE ▸ mem_image_of_mem _ hy
      have h2 := E.snd_mem_Icc_of_mem_support hHy
      rw [hconj]
      simp only [middleThird]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    intro x hx x' hx' e
    by_cases hxI : x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) <;>
      by_cases hxI' : x'.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · obtain ⟨y, hy, rfl⟩ := hmid x hx hxI
      obtain ⟨y', hy', rfl⟩ := hmid x' hx' hxI'
      rw [hconj, hconj] at e
      have hm : H t y = H t y' := Prod.ext (congrArg Prod.fst e :) (by
        have h2 : (H t y).2 / 3 + 1 / 3 = (H t y').2 / 3 + 1 / 3 := (congrArg Prod.snd e :)
        linarith)
      rw [hinj hy hy' hm]
    · exact absurd (hfix t x' hxI' ▸ e ▸ hin x hx hxI) hxI'
    · exact absurd (hfix t x hxI ▸ e.symm ▸ hin x' hx' hxI') hxI
    · rwa [hfix t x hxI, hfix t x' hxI'] at e
  · obtain ⟨E, hE⟩ := (hH t ht).2
    obtain ⟨Q, -, hQ⟩ := E.exists_isomorphic_padded
    exact ⟨Q, hQ.trans (hpad t E hE)⟩
  · obtain ⟨-, E, hE⟩ := hH 1 ⟨zero_le_one, le_rfl⟩
    rw [← hpad 1 E hE]
    simp only [SurfaceFigure.padded, forgetParameters_sup, forgetParameters_mapSpace, hfin, hE]

/-- **Existence of lists of cuts.** Every diagram is isomorphic to one with a list of cuts over
members of a fine basis. -/
theorem exists_isomorphic_isCutList (S : SurfaceDiagram U A B) (hP : IsFineBasisOn U P) :
    ∃ D : SurfaceDiagram U A B, S.SpaceIsotopic D ∧ ∃ l, D.IsCutList P 0 l 1 := by
  obtain ⟨E, hSE, l, hl⟩ := S.exists_isomorphic_isSlabList hP
  obtain ⟨V, ε, hR, -⟩ := exists_isRoom hP hl (fun _ => U)
    fun _ _ _ x hx _ => E.fst_mem_of_mem_support hx
  obtain ⟨D, hD⟩ := hR.exists_isStraightened hR.pos le_rfl
  obtain ⟨F, K, hF, hKU, e, -⟩ := hD.motion
  obtain ⟨D', hED', e'⟩ := E.exists_isomorphic_of_horizontalMotion hF hKU
  refine ⟨D', hSE.trans _ _ _ hED', shiftList ε l, hD.isCutList.transfer fun t ht => ?_⟩
  obtain ⟨-, -, -, -, -, -, h₁, h₂, h₃⟩ := hD.isCutList.of_mem_slabs ht
  have ee := e'.trans e.symm
  refine ⟨h₁.congr ee, h₂.congr ee, fun x hx => h₃ x ?_⟩
  rwa [support_eq_figure, ← ee, ← support_eq_figure]

end SurfaceDiagram

variable [T2Space M] [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

namespace SkeinSystem

variable {Ψ : SkeinSystem k θ E P} {hP : IsFineBasisOn U P}

/-- **Moving into general position.** A family that stands still near the bottom and the top can
be replaced by one all of whose stages have lists with values, the given values at the given
times. -/
theorem HasValue.exists_valued_family {S : SurfaceDiagram U A B} {F : ℝ → M × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (F t))
    {ι : Type*} [Finite ι] {τ : ι → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1)
    {l : ι → List (Opens M × ℝ)} {v : ι → (Ψ.base hP A ⟶ Ψ.base hP B)}
    {D : ι → SurfaceDiagram U A B} (hD : ∀ i, (D i).figure = S.figure.mapSpace (F (τ i)))
    (hv : ∀ i, Ψ.HasValue hP (D i) (l i) (v i)) :
    ∃ G : ℝ → M × ℝ → M × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × M × ℝ => G z.1 z.2) ∧
      (∀ top, ∀ c ∈ (if top then B else A).pts,
        ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, G t x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InjOn (G t) S.support ∧
        ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (G t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ D' : SurfaceDiagram U A B, D'.figure = S.figure.mapSpace (G t) →
        ∃ l' w, Ψ.HasValue hP D' l' w ∧ ∀ i, τ i = t → v i = w := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hl : ∀ i, ∀ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (F (τ i)) →
      E.IsSlabList P E.IsRegularLevel 0 (l i) 1 := fun i E hE => by
    obtain ⟨V, ε, hR, -⟩ := hv i
    exact hR.isSlabList.congr (hE.trans (hD i).symm)
  obtain ⟨Φ, K, hΦ, hKc, hK, h0, hid, hmot, hkeep, hrefine⟩ := S.exists_refining_motion hP hF
    (fun t _ top a ha => (hface top a ha).self_of_nhds t) hS τ hτ l hl
  have hstill : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ σ t, Φ σ t (F t x) = x := fun top c hc => by
    filter_upwards [hface top c hc, hKc.isClosed.isOpen_compl.eventually_mem
      (x := ((c.1.proj, level top) : M × ℝ)) fun h => level_notMem_openUnit top (hK h).2]
      with x hx hxK σ t
    rw [hx t, hid σ t x hxK]
  have hsm : ∀ {σ τ' : ℝ × M × ℝ → ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ σ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ τ' →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun z => Φ (σ z) (τ' z) (F (τ' z) z.2) := fun h₁ h₂ =>
    hΦ.comp (h₁.prodMk (h₂.prodMk (hF.comp (h₂.prodMk contMDiff_snd))))
  have hstage : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (fun x => Φ σ t (F t x)) S.support ∧
        ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace fun x => Φ σ t (F t x) := by
    intro σ hσ t ht
    obtain ⟨E₀, hE₀⟩ := (hS t ht).2
    obtain ⟨-, E₁, -, hE₁⟩ := (hmot σ hσ t ht).2.2 E₀ hE₀
    exact ⟨(hmot σ hσ t ht).2.1, E₁, hE₁⟩
  refine ⟨fun t x => Φ 1 t (F t x), hsm contMDiff_const contMDiff_fst,
    fun top c hc => (hstill top c hc).mono fun x hx t => hx 1 t, hstage 1 h01,
    fun t ht D' hD' => ?_⟩
  obtain ⟨l', hl', href⟩ := hrefine t ht D' hD'
  obtain ⟨w, hw⟩ := Ψ.exists_hasValue hP hl'
  refine ⟨l', w, hw, fun i hi => ?_⟩
  subst hi
  exact HasValue.eq_of_family_of_list Ψ hP (F := fun σ x => Φ σ (τ i) (F (τ i) x))
    (hsm contMDiff_fst contMDiff_const)
    (fun top c hc => (hstill top c hc).mono fun x hx σ => hx σ (τ i))
    (fun σ hσ => hstage σ hσ (τ i) ht) (by simpa only [h0] using hD i) hD'
    (fun σ hσ => hkeep σ hσ i) (hv i)
    (hw.of_refines Ψ hP (hkeep 1 h01 i D' hD') (href i rfl))

/-- **Two lists of regular levels of one diagram have one value.** -/
theorem HasValue.eq_of_isSlabList {S : SurfaceDiagram U A B} {l l' : List (Opens M × ℝ)}
    {v v' : Ψ.base hP A ⟶ Ψ.base hP B} (h : Ψ.HasValue hP S l v)
    (h' : Ψ.HasValue hP S l' v') : v = v' := by
  obtain ⟨G, -, -, hG, hval⟩ := HasValue.exists_valued_family (F := fun _ x => x)
    (ι := Bool) (τ := fun _ => (0 : ℝ)) (l := fun b => bif b then l' else l)
    (v := fun b => bif b then v' else v) (D := fun _ => S) contMDiff_snd
    (fun _ _ _ => Eventually.of_forall fun _ _ => rfl) S.isStageFamily_id.stage
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => (SurfaceFigure.mapSpace_id _).symm)
    fun b => by cases b <;> assumption
  obtain ⟨D, hD⟩ := (hG 0 ⟨le_rfl, zero_le_one⟩).2
  obtain ⟨-, w, -, hw⟩ := hval 0 ⟨le_rfl, zero_le_one⟩ D hD
  exact (hw false rfl).trans (hw true rfl).symm

/-- **The values at the ends of a family of stages agree**, when it stands still near the bottom
and the top. -/
theorem HasValue.eq_of_ends {S D₀ D₁ : SurfaceDiagram U A B} {F : ℝ → M × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (F t))
    (h₀ : D₀.figure = S.figure.mapSpace (F 0)) (h₁ : D₁.figure = S.figure.mapSpace (F 1))
    {l₀ l₁ : List (Opens M × ℝ)} {v₀ v₁ : Ψ.base hP A ⟶ Ψ.base hP B}
    (hv₀ : Ψ.HasValue hP D₀ l₀ v₀) (hv₁ : Ψ.HasValue hP D₁ l₁ v₁) : v₀ = v₁ := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, hG, hGface, hGS, hval⟩ := HasValue.exists_valued_family hF hface hS
    (ι := Bool) (τ := fun b => bif b then 1 else 0) (l := fun b => bif b then l₁ else l₀)
    (v := fun b => bif b then v₁ else v₀) (D := fun b => bif b then D₁ else D₀)
    (fun b => by cases b <;> simp) (fun b => by cases b <;> assumption)
    fun b => by cases b <;> assumption
  obtain ⟨E₀, hE₀⟩ := (hGS 0 h00).2
  obtain ⟨E₁, hE₁⟩ := (hGS 1 h01).2
  obtain ⟨m₀, w₀, hw₀, e₀⟩ := hval 0 h00 E₀ hE₀
  obtain ⟨m₁, w₁, hw₁, e₁⟩ := hval 1 h01 E₁ hE₁
  refine (e₀ false rfl).trans ((HasValue.eq_of_family Ψ hP hG hGface hGS hE₀ hE₁
    (fun t ht D hD => ?_)
    (fun _ _ _ _ _ _ _ _ h h' => h.eq_of_isSlabList h') hw₀ hw₁).trans (e₁ true rfl).symm)
  obtain ⟨m, w, hw, -⟩ := hval t ht D hD
  obtain ⟨V, ε, hR, -⟩ := hw
  exact ⟨m, hR.isSlabList⟩

/-- **Families of stages joined by a third.** When a family of stages leads from the first diagram
to the second, the diagrams at the ends of families of stages of the two have the same values. -/
theorem HasValue.eq_of_stageFamilies {S₀ S₁ D D' : SurfaceDiagram U A B}
    {Φ H Φ' : ℝ → M × ℝ → M × ℝ} (hΦ : S₀.IsStageFamily Φ)
    (hD : D.figure = S₀.figure.mapSpace (Φ 1)) (hH : S₀.IsStageFamily H)
    (hS₁ : S₁.figure = S₀.figure.mapSpace (H 1)) (hΦ' : S₁.IsStageFamily Φ')
    (hD' : D'.figure = S₁.figure.mapSpace (Φ' 1))
    {l l' : List (Opens M × ℝ)} {v v' : Ψ.base hP A ⟶ Ψ.base hP B}
    (hv : Ψ.HasValue hP D l v) (hv' : Ψ.HasValue hP D' l' v') : v = v' := by
  set r : ℝ → ℝ → ℝ := fun i t => Real.smoothTransition (3 * t - i) with hr
  have hr0 : ∀ i t, 3 * t ≤ i → r i t = 0 := fun i t h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr1 : ∀ i t, i + 1 ≤ 3 * t → r i t = 1 := fun i t h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hrI : ∀ i t, r i t ∈ Icc (0 : ℝ) 1 := fun i t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set G : ℝ → M × ℝ → M × ℝ := fun t x => Φ' (r 2 t) (H (r 1 t) (Φ (1 - r 0 t) x)) with hG
  have hrs : ∀ i, ContDiff ℝ ∞ (r i) := fun i =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) :=
    hΦ'.contMDiff.comp (((hrs 2).contMDiff.comp contMDiff_fst).prodMk
      (hH.contMDiff.comp (((hrs 1).contMDiff.comp contMDiff_fst).prodMk
        (hΦ.contMDiff.comp (((contDiff_const.sub (hrs 0)).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)))))
  have hcomp : ∀ s, S₁.figure.mapSpace (Φ' s) = S₀.figure.mapSpace fun x => Φ' s (H 1 x) :=
    fun s => by
      rw [hS₁]
      exact SurfaceFigure.mapSpace_comp _
        (fun z _ => (hΦ'.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp))
        fun z _ => (hH.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp)
  have e0 : G 0 = Φ 1 := funext fun x => by
    simp only [hG, hr0 2 0 (by norm_num), hr0 1 0 (by norm_num), hr0 0 0 (by norm_num),
      hΦ'.zero, hH.zero, sub_zero]
  have e1 : G 1 = fun x => Φ' 1 (H 1 x) := funext fun x => by
    simp only [hG, hr1 2 1 (by norm_num), hr1 1 1 (by norm_num), hr1 0 1 (by norm_num),
      hΦ.zero, sub_self]
  refine HasValue.eq_of_ends hGs (fun top c hc => ?_) (fun t ht => ?_) (e0 ▸ hD)
    (e1 ▸ hD'.trans (hcomp 1)) hv hv'
  · filter_upwards [hΦ.face top c hc, hH.face top c hc, hΦ'.face top c hc] with x h₁ h₂ h₃ t
    simp only [hG, h₁, h₂, h₃]
  rcases le_total (3 * t) 1 with h | h
  · have e : G t = Φ (1 - r 0 t) := funext fun x => by
      simp only [hG, hr0 2 t (by linarith), hr0 1 t h, hΦ'.zero, hH.zero]
    rw [e]
    exact hΦ.stage _ ⟨sub_nonneg.2 (hrI 0 t).2, sub_le_self _ (hrI 0 t).1⟩
  rcases le_total (3 * t) 2 with h' | h'
  · have e : G t = H (r 1 t) := funext fun x => by
      simp only [hG, hr0 2 t h', hr1 0 t (by linarith), sub_self, hΦ.zero, hΦ'.zero]
    rw [e]
    exact hH.stage _ (hrI 1 t)
  · have e : G t = fun x => Φ' (r 2 t) (H 1 x) := funext fun x => by
      simp only [hG, hr1 1 t (by linarith), hr1 0 t (by linarith), sub_self, hΦ.zero]
    rw [e]
    obtain ⟨hinj, D₂, hD₂⟩ := hΦ'.stage _ (hrI 2 t)
    refine ⟨hinj.comp (hH.stage 1 ⟨zero_le_one, le_rfl⟩).1 fun x hx => ?_, D₂,
      hD₂.trans (hcomp _)⟩
    rw [SurfaceDiagram.support_eq_image hS₁]
    exact mem_image_of_mem _ hx

/-- Some family of stages leads to a diagram with a value. -/
theorem exists_stageFamily_hasValue (S : SurfaceDiagram U A B) :
    ∃ (Φ : ℝ → M × ℝ → M × ℝ) (D : SurfaceDiagram U A B) (l : List (Opens M × ℝ))
      (v : Ψ.base hP A ⟶ Ψ.base hP B), S.IsStageFamily Φ ∧ D.figure = S.figure.mapSpace (Φ 1) ∧
      Ψ.HasValue hP D l v := by
  obtain ⟨Φ, K, hΦ, hKc, hK, h0, hid, hmot, -, hrefine⟩ := S.exists_refining_motion hP
    (F := fun _ x => x) contMDiff_snd (fun _ _ _ _ _ => rfl) S.isStageFamily_id.stage
    (ι := Empty) Empty.elim (fun i => i.elim) Empty.elim fun i => i.elim
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hstage : ∀ σ ∈ Icc (0 : ℝ) 1, InjOn (Φ σ 0) S.support ∧
      ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (Φ σ 0) := fun σ hσ => by
    obtain ⟨-, D, -, hD⟩ := (hmot σ hσ 0 h00).2.2 S (SurfaceFigure.mapSpace_id _).symm
    exact ⟨(hmot σ hσ 0 h00).2.1, D, hD⟩
  obtain ⟨-, D, hD⟩ := hstage 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨l, hl, -⟩ := hrefine 0 h00 D hD
  obtain ⟨v, hv⟩ := Ψ.exists_hasValue hP hl
  exact ⟨fun σ => Φ σ 0, D, l, v,
    ⟨hΦ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)), h0 0,
      fun top c _ => (hKc.isClosed.isOpen_compl.eventually_mem
        (x := ((c.1.proj, level top) : M × ℝ)) fun h => level_notMem_openUnit top (hK h).2).mono
          fun x hx σ => hid σ 0 x hx, hstage⟩, hD, hv⟩

/-- **Diagrams that differ by the parameters of their coupons** have the same values at the ends of
families of their stages. -/
theorem HasValue.eq_of_forgetParameters_eq {S S' D D' : SurfaceDiagram U A B}
    (h : forgetParameters S.figure = forgetParameters S'.figure) {Φ Φ' : ℝ → M × ℝ → M × ℝ}
    (hΦ : S.IsStageFamily Φ) (hD : D.figure = S.figure.mapSpace (Φ 1))
    (hΦ' : S'.IsStageFamily Φ') (hD' : D'.figure = S'.figure.mapSpace (Φ' 1))
    {l l' : List (Opens M × ℝ)} {v v' : Ψ.base hP A ⟶ Ψ.base hP B}
    (hv : Ψ.HasValue hP D l v) (hv' : Ψ.HasValue hP D' l' v') : v = v' := by
  obtain ⟨ρ, H, hH⟩ := exists_turn h
  obtain ⟨R, hR, hR', HR⟩ := H.exists_path
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsame : ∀ {T T' E E' : SurfaceDiagram U A B} {Φ Φ' : ℝ → M × ℝ → M × ℝ}
      {l l' : List (Opens M × ℝ)} {v v' : Ψ.base hP A ⟶ Ψ.base hP B}, T'.figure = T.figure →
      T.IsStageFamily Φ → E.figure = T.figure.mapSpace (Φ 1) → Ψ.HasValue hP E l v →
      T'.IsStageFamily Φ' → E'.figure = T'.figure.mapSpace (Φ' 1) → Ψ.HasValue hP E' l' v' →
      v = v' := fun e hΦ hE hv hΦ' hE' hv' =>
    hv.eq_of_stageFamilies hΦ hE (SurfaceDiagram.isStageFamily_id _)
      (e.trans (SurfaceFigure.mapSpace_id _).symm) hΦ' hE' hv'
  choose G E m f hG hE hf using fun t : Icc (0 : ℝ) 1 =>
    exists_stageFamily_hasValue (Ψ := Ψ) (hP := hP) (turn S (HR t t.2))
  have hconst : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    filter_upwards [(continuous_subtype_val.tendsto a).eventually
      (SurfaceDiagram.eventually_isStageFamily_turn hR HR a.2 (hG a))] with t ht
    obtain ⟨-, E', hE'⟩ := (ht t.2).stage 1 h1
    refine hsame rfl (hG t) (hE t) (hf t) (ht t.2) hE' (hasValue_of_forgetParameters_eq Ψ hP ?_
      (hf a))
    rw [hE, hE', forgetParameters_mapSpace, forgetParameters_mapSpace,
      forgetParameters_figure_turn, forgetParameters_figure_turn]
  calc v = f ⟨0, h0⟩ := hsame (figure_turn_eq S (HR 0 h0) (ρ' := fun _ => id)
        ⟨fun _ => isSquareMap_id, S.plaque_upward⟩ fun c q hq => (hR' c q hq).1)
          hΦ hD hv (hG ⟨0, h0⟩) (hE ⟨0, h0⟩) (hf ⟨0, h0⟩)
    _ = f ⟨1, h1⟩ := hconst.apply_eq_of_preconnectedSpace _ _
    _ = v' := hsame (hH.symm.trans (figure_turn_eq S H (HR 1 h1) fun c q hq => (hR' c q hq).2.symm))
        (hG ⟨1, h1⟩) (hE ⟨1, h1⟩) (hf ⟨1, h1⟩) hΦ' hD' hv'

/-- **SpaceIsotopic diagrams have one value.** -/
theorem HasValue.eq_of_isomorphic {S S' : SurfaceDiagram U A B} {l l' : List (Opens M × ℝ)}
    {v v' : Ψ.base hP A ⟶ Ψ.base hP B} (hSS' : S.SpaceIsotopic S') (h : Ψ.HasValue hP S l v)
    (h' : Ψ.HasValue hP S' l' v') : v = v' := by
  -- the value read at the padded diagram
  let Val : SurfaceDiagram U A B → (Ψ.base hP A ⟶ Ψ.base hP B) → Prop := fun T w =>
    ∃ (P₀ D : SurfaceDiagram U A B) (m : List (Opens M × ℝ)) (Φ : ℝ → M × ℝ → M × ℝ),
      P₀.figure = T.figure.padded A B ∧ P₀.IsStageFamily Φ ∧
      D.figure = P₀.figure.mapSpace (Φ 1) ∧ Ψ.HasValue hP D m w
  have hex : ∀ T, ∃ w, Val T w := fun T => by
    obtain ⟨P₀, -, hP₀⟩ := T.exists_isomorphic_padded
    obtain ⟨Φ, D, m, w, hΦ, hD, hw⟩ := exists_stageFamily_hasValue (Ψ := Ψ) (hP := hP) P₀
    exact ⟨w, P₀, D, m, Φ, hP₀, hΦ, hD, hw⟩
  have hpad : ∀ {T : SurfaceDiagram U A B} {m w w'}, Ψ.HasValue hP T m w → Val T w' → w = w' := by
    rintro T m w w' hw ⟨P₀, D, m', Φ, hP₀, hΦ, hD, hw'⟩
    obtain ⟨Θ, hΘ, hΘ0, hΘface, hΘstage, hΘ1⟩ := T.exists_padding_family
    exact hw.eq_of_stageFamilies T.isStageFamily_id (SurfaceFigure.mapSpace_id _).symm
      ⟨hΘ, hΘ0, hΘface, fun σ hσ => ⟨(hΘstage σ hσ).1.injOn,
        (hΘstage σ hσ).2.imp fun _ h => h.2⟩⟩
      (hP₀.trans hΘ1.symm) hΦ hD hw'
  suffices key : ∀ w w', Val S w → Val S' w' → w = w' by
    obtain ⟨w, hw⟩ := hex S
    obtain ⟨w', hw'⟩ := hex S'
    rw [hpad h hw, hpad h' hw', key w w' hw hw']
  clear h h'
  induction hSS' with
  | rel x y hxy =>
    rintro w w' ⟨P₀, D, m, Φ, hP₀, hΦ, hD, hw⟩ ⟨P₁, D', m', Φ', hP₁, hΦ', hD', hw'⟩
    obtain ⟨H, hH⟩ := hxy
    obtain ⟨H', hH', hH'1⟩ := hH.exists_stageFamily_padded hP₀
    obtain ⟨-, E, hE⟩ := hH'.stage 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨Φ₂, D₂, m₂, u, hΦ₂, hD₂, hu⟩ := exists_stageFamily_hasValue (Ψ := Ψ) (hP := hP) E
    exact (hw.eq_of_stageFamilies hΦ hD hH' hE hΦ₂ hD₂ hu).trans
      (HasValue.eq_of_forgetParameters_eq (by rw [hE, ← hH'1, hP₁]) hΦ₂ hD₂ hΦ' hD' hu hw')
  | refl x =>
    rintro w w' ⟨P₀, D, m, Φ, hP₀, hΦ, hD, hw⟩ ⟨P₁, D', m', Φ', hP₁, hΦ', hD', hw'⟩
    exact hw.eq_of_stageFamilies hΦ hD P₀.isStageFamily_id
      ((hP₁.trans hP₀.symm).trans (SurfaceFigure.mapSpace_id _).symm) hΦ' hD' hw'
  | symm x y _ ih => exact fun w w' hw hw' => (ih w' w hw' hw).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro w w' hw hw'
    obtain ⟨u, hu⟩ := hex y
    exact (ih₁ w u hw hu).trans (ih₂ u w' hu hw')

end SkeinSystem

end RibbonGraphB

end
