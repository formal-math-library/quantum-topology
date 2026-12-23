import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ProductConjugate
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafModelOfTree
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.UprightRechart

/-!
# The grown tree upright at its new leaf

An isotopy that stands the last new disk-leaf of a grown tree upright in the coordinates of the old
leaf, followed by the change back to space with the heights of a new slab taken to `[0, 1]`,
carries the grown tree to one that is upright at this leaf after a change of its chart.

## Main results

* `Canon.GraphClasper.region_grow_subset_growPieces`
* `Canon.Clasper.LeafModel.Models.exists_upright`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open ClasperModels (starChart)
open UnknotTube (V)
open PlaneMotion (shadow)

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o} {v : Fin G.numConstituents} {δ : ℝ}

/-- The region grows by the new pieces only. -/
theorem region_grow_subset_growPieces (h : G.GrowRoom v δ) :
    (grow h).region ⊆ G.region ∪ G.growChart v δ '' growPieces := by
  rintro x (hx | hx) <;> obtain ⟨w, hw⟩ := mem_iUnion.1 hx
  · induction w using Fin.addCases with
    | left u =>
      by_cases hu : u = v
      · subst hu
        obtain ⟨p, hp, rfl⟩ := (GrowRoom.image_node (G := G) (v := u) (δ := δ)).subset hw
        exact .inr ⟨p, .inl hp, rfl⟩
      · rw [(grow_constituentChart_of_ne h hu).1, (grow_constituentChart_of_ne h hu).2] at hw
        exact .inl (.inl (mem_iUnion.2 ⟨u, hw⟩))
    | right j =>
      obtain ⟨p, hp, rfl⟩ := (GrowRoom.image_newLeaf (G := G) (v := v) (δ := δ) j).subset hw
      exact .inr ⟨p, .inr (mem_iUnion.2 ⟨j, .inl hp⟩), rfl⟩
  · induction w using Fin.addCases with
    | left e => exact .inl (.inr (mem_iUnion.2 ⟨e, by simpa [grow, growEdgeChart] using hw⟩))
    | right j =>
      obtain ⟨p, hp, rfl⟩ := (GrowRoom.image_newEdge (G := G) (v := v) (δ := δ) j).subset hw
      exact .inr ⟨p, .inr (mem_iUnion.2 ⟨j, .inr hp⟩), rfl⟩

end GraphClasper

namespace Clasper.LeafModel.Models

variable {M : LeafModel} {T : GraphClasper (standardOrientation 3)}
  {v : Fin T.numConstituents} {H g lm : Fin 3 → ℝ → ℝ} {C S C' : Set ℂ} {F : PlaneMotion}
  {Lo Hi : ℝ}

/-- If the end of `E` makes the last new leaf a product `lm` near its box, keeps the grown tree in
a slab and leaves nothing but this leaf over its rectangle before the joint, then the grown tree,
carried by `E` between changes of coordinates and heights, is upright at this leaf after a change
of its chart; the new leaf stands over a rectangle of `lm` little larger than the box. -/
theorem exists_upright (hM : M.Models T v H g C S F) (hgr : T.GrowRoom v M.δ) (hl : Lo < Hi)
    (hC' : IsCompact C') (E : AmbientIsotopy) (hlm : ∀ i, ContDiff ℝ ∞ (lm i))
    (hlm' : ∀ i t, 0 < deriv (lm i) t) {W₀ : Set V} (hW₀ : IsOpen W₀) (hslab : slab ⊆ W₀)
    (heq : EqOn (E.toFun 1 ∘ boxSqueeze M.δ ∘ starChart 3) (productMap lm) W₀)
    (hbox : ∀ q ∈ M.region ∪ boxSqueeze M.δ '' growPieces,
      shadow (E.toFun 1 q) ∈ interior C' ∧ E.toFun 1 q 2 ∈ Ioo Lo Hi)
    (hcol : ∀ q ∈ M.region ∪ boxSqueeze M.δ '' growPieces,
      shadow (E.toFun 1 q) ∈ planRect lm (-3) 3 (-2) 2 →
        q ∈ boxSqueeze M.δ '' (starChart 3 '' slab)) :
    ∃ ψ : AmbientIsotopy,
      (∀ y, ψ.toFun 1 y =
        productMap ![H 0, H 1, fun z => (z - Lo) / (Hi - Lo)] (E.toFun 1 (productMap g y))) ∧
      ∃ (φ : V → V) (hv : ((GraphClasper.grow hgr).transport ψ.isOpenPush_end
          (subset_univ _)).kind (Fin.natAdd T.numConstituents (1 : Fin 2)) = .diskLeaf)
        (hφ : IsPositiveEmbeddingOn (standardOrientation 3) univ φ) (hfix : EqOn φ id slab)
        (f₂ : Fin 3 → ℝ → ℝ),
        IsUpright (((GraphClasper.grow hgr).transport ψ.isOpenPush_end (subset_univ _)).rechart
          hv hφ hfix) (Fin.natAdd T.numConstituents (1 : Fin 2)) f₂ (planMap H '' C') ∧
        planRect f₂ (-5) 7 (-4) 4 ⊆ planMap H '' planRect lm (-4) 7 (-5 / 2) (5 / 2) ∧
        leafAxis f₂ = planMap H '' leafAxis lm ∧
        leafSide f₂ ⊆ planMap H '' ((fun b => (⟨lm 0 0, lm 1 b⟩ : ℂ)) '' Ioo (-3 : ℝ) (-2)) ∧
        f₂ 1 0 = H 1 (lm 1 0) := by
  have hd := hM.coord
  have hw : 0 < Hi - Lo := sub_pos.2 hl
  set h₂ : ℝ → ℝ := fun z => (z - Lo) / (Hi - Lo)
  set N : Fin 3 → ℝ → ℝ := ![H 0, H 1, h₂] with hN
  have hNs : ∀ i, ContDiff ℝ ∞ (N i) := fun i => by
    fin_cases i
    exacts [hd.contDiff 0, hd.contDiff 1, (contDiff_id.sub contDiff_const).div_const _]
  have hNd : ∀ i x, 0 < deriv (N i) x := fun i x => by
    fin_cases i
    · exact hd.deriv_pos 0 x
    · exact hd.deriv_pos 1 x
    · simpa [N, h₂] using hw
  obtain ⟨Φg, hΦg⟩ := hd.exists_isotopy'
  obtain ⟨ΦN, hΦN⟩ := PlaneMotion.exists_productIsotopy (g := N)
    (k := ![g 0, g 1, fun z => Lo + (Hi - Lo) * z]) hNs
    (fun i => by
      fin_cases i
      exacts [hd.contDiff_inv 0, hd.contDiff_inv 1,
        contDiff_const.add (contDiff_const.mul contDiff_id)])
    (fun i x => by
      fin_cases i
      exacts [hd.left_inv 0 x, hd.left_inv 1 x, by simp [N, h₂, mul_div_cancel₀ _ hw.ne']])
    (fun i x => by
      fin_cases i
      exacts [hd.right_inv 0 x, hd.right_inv 1 x, by simp [N, h₂, hw.ne']]) hNd
  have hg' : ∀ y, Φg.invFun 1 y = productMap g y := fun y => by
    conv_lhs => rw [← hd.productMap_apply_inv y, ← hΦg]
    exact Φg.left_inv 1 _
  set ψ := (Φg.symm.trans E).trans ΦN
  have hψ : ∀ y, ψ.toFun 1 y = productMap N (E.toFun 1 (productMap g y)) := fun y => by
    show ΦN.toFun 1 (E.toFun 1 (Φg.invFun 1 y)) = _
    rw [hg', hΦN]
    rfl
  have hψH : ∀ q, ψ.toFun 1 (productMap H q) = productMap N (E.toFun 1 q) := fun q => by
    rw [hψ, hd.productMap_inv_apply]
  have hplan : ∀ p, shadow (productMap N p) = planMap H (shadow p) := fun p => by
    rw [shadow_productMap]
    rfl
  refine ⟨ψ, hψ, ?_⟩
  -- the new leaf and the region, carried
  set v₂ := Fin.natAdd T.numConstituents (1 : Fin 2)
  set G := (GraphClasper.grow hgr).transport ψ.isOpenPush_end (subset_univ _)
  have hv : G.kind v₂ = .diskLeaf := GraphClasper.growKind_natAdd (G := T) (v := v) 1
  have hc : ∀ p, G.constituentChart v₂ p =
      productMap N (E.toFun 1 (boxSqueeze M.δ (starChart 3 p))) := fun p => by
    show (GraphClasper.grow hgr).pushedConstituent ψ.isOpenPush_end (subset_univ _) v₂ p = _
    refine (congrFun ((GraphClasper.grow hgr).pushedConstituent_of_eq_univ
      ψ.isOpenPush_end (subset_univ _) rfl v₂) p).trans ?_
    show ψ.toFun 1 (T.growConstituentChart v M.δ v₂ p) = _
    rw [show T.growConstituentChart v M.δ v₂ p = T.growChart v M.δ (starChart 3 p) by
      simp [GraphClasper.growConstituentChart, v₂], hM.growChart_eq, comp_apply, hψH]
  have hregion : ∀ x ∈ G.region, ∃ q ∈ M.region ∪ boxSqueeze M.δ '' growPieces,
      x = productMap N (E.toFun 1 q) := fun x hx => by
    rw [GraphClasper.transport_region] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have key : ∀ q, productMap H q = y → ψ.endDiffeomorph y = productMap N (E.toFun 1 q) :=
      fun q e => by rw [← e]; exact hψH q
    rcases GraphClasper.region_grow_subset_growPieces hgr hy with hy | ⟨p, hp, rfl⟩
    · refine ⟨productMap g y, .inl ?_, key _ (hd.productMap_apply_inv y)⟩
      rw [hM.region_eq, mem_preimage, hd.productMap_apply_inv]
      exact hy
    · exact ⟨_, .inr (mem_image_of_mem _ hp), key _ (congrFun hM.growChart_eq p).symm⟩
  set f : Fin 3 → ℝ → ℝ := fun i t => N i (lm i t)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (hNs i).comp (hlm i)
  have hfd : ∀ i t, 0 < deriv (f i) t := fun i t => by
    have h := ((hNs i).differentiable (by simp) (lm i t)).hasDerivAt.comp t
      ((hlm i).differentiable (by simp) t).hasDerivAt
    rw [show deriv (f i) t = _ from h.deriv]
    exact mul_pos (hNd i _) (hlm' i t)
  have hfm : ∀ i, StrictMono (f i) := fun i => strictMono_of_deriv_pos (hfd i)
  have hrect : ∀ a b c d, planRect f a b c d = planMap H '' planRect lm a b c d :=
    fun a b c d => by
      rw [planRect, planRect, image_image]
      rfl
  have hopen : IsOpen (interior (planMap H '' C')) := isOpen_interior
  have hsc : Continuous shadow :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun y : V => (y 0, y 1)) (by fun_prop)
  have hreg : G.region ⊆ interior (PlaneMotion.slab (planMap H '' C')) := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hregion x hx
    obtain ⟨h1, h2, h3⟩ := hbox q hq
    refine interior_maximal (t := shadow ⁻¹' interior (planMap H '' C') ∩
        (fun y : V => y 2) ⁻¹' Ioo 0 1)
      (fun y hy => show y ∈ PlaneMotion.slab (planMap H '' C') from
        ⟨interior_subset hy.1, Ioo_subset_Icc_self hy.2⟩)
      ((hopen.preimage hsc).inter (isOpen_Ioo.preimage (by fun_prop))) ⟨?_, ?_, ?_⟩
    · rw [mem_preimage, hplan]
      have e : planMap H '' interior C' = interior (planMap H '' C') := hd.plane.image_interior C'
      rw [← e]
      exact mem_image_of_mem _ h1
    · simpa [N, h₂] using div_pos (sub_pos.2 h2) hw
    · show productMap N (E.toFun 1 q) 2 < 1
      rw [productMap_apply]
      show (E.toFun 1 q 2 - Lo) / (Hi - Lo) < 1
      rw [div_lt_one hw]
      linarith
  have hcolG : ∀ x ∈ G.region, shadow x ∈ planRect f (-3) 3 (-2) 2 →
      x ∈ G.constituentChart v₂ '' slab := fun x hx hs => by
    obtain ⟨q, hq, rfl⟩ := hregion x hx
    rw [hplan, hrect] at hs
    have hinj : Injective (planMap H) := hd.plane.injective
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hcol q hq (hinj.mem_set_image.1 hs)
    exact ⟨p, hp, hc p⟩
  set U : Set ℂ := {w | w.re ∈ Ioo (f 0 (-4)) (f 0 4) ∧ w.im ∈ Ioo (f 1 (-3)) (f 1 3)}
  have hU : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hUsub : planRect f (-3) 3 (-2) 2 ⊆ U := by
    rintro _ ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩
    exact ⟨⟨hfm 0 (by linarith), hfm 0 (by linarith)⟩, hfm 1 (by linarith), hfm 1 (by linarith)⟩
  obtain ⟨φ, hφ, hfix, f₂, hup, hval, haxis, hside, hfree, hwork⟩ :=
    G.exists_rechart_isUpright hv hW₀ hslab hf (fun p _ i => hfd i _)
      (fun p hp => by
        rw [hc, ← show productMap N (productMap lm p) = productMap f p from
          by ext i; fin_cases i <;> simp [productMap, f], ← heq hp]
        rfl)
      (hC'.image hd.contDiff_planMap.continuous) hreg hcolG hU hUsub
  refine ⟨φ, hv, hφ, hfix, f₂, hup, hwork.trans (hrect _ _ _ _).subset, ?_, ?_, ?_⟩
  · rw [haxis, leafAxis, leafAxis, image_image]
    rfl
  · rintro _ ⟨b, hb, rfl⟩
    have h0 : f₂ 0 0 = f 0 0 := by
      simpa using hval !₂[0, 0, 0] ⟨by simp, by simp, by simp⟩ 0
    have h2 : f₂ 1 (-2) = f 1 (-2) := by
      simpa using hval !₂[0, -2, 0] ⟨by simp, by simp, by simp⟩ 1
    obtain ⟨-, hlo, -⟩ := hfree (hside (mem_image_of_mem _ hb))
    have hlt : f₂ 1 b < f 1 (-2) := h2 ▸ hup.strictMono 1 (by linarith [hb.2])
    obtain ⟨b', hb', e⟩ := intermediate_value_Ioo (show (-3 : ℝ) ≤ -2 by norm_num)
      (hf 1).continuous.continuousOn ⟨hlo, hlt⟩
    exact ⟨_, mem_image_of_mem _ hb', Complex.ext h0.symm e⟩
  · simpa [f, N] using hval !₂[0, 0, 0] ⟨by simp, by simp, by simp⟩ 1

end Clasper.LeafModel.Models

end Canon
