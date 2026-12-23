import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Models.FurtherTheory.RightSelfTensored.InertFamilies

/-!
# A weak enrichment from the right as a part of an action

Let `r : O ⟶ RM^⊗` be a fibration of infinity-operads.  Without the colours `O` is a planar
infinity-operad over `N(Δᵒᵖ)`, and its part with entries of the colour of the algebra acts on it
from the right.  The simplicial set `M^⊛` of the weak enrichment `r` is the full part of this action
on the objects whose marked entry has the colour of the module.

## Main definitions

* `FurtherNotions.MarkedColour.planarProj r`: the part of `O` over `N(Δᵒᵖ)`.
* `FurtherNotions.MarkedColour.planarInclusion r`: the inclusion of its algebra part.
* `FurtherNotions.MarkedColour.moduleColoured r`: the objects whose marked entry has the colour of the
  module.

## Main results

* `FurtherNotions.MarkedColour.exists_iso_moduleColoured`: the isomorphism with `M^⊛`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat InfinityCat.Straightening FurtherTheory FurtherTheory.RightCut

noncomputable section

namespace FurtherNotions.MarkedColour

/-! ### Colours -/

/-- Objects of `RM^⊗` with the same number of entries and the same colours are equal. -/
theorem rm_ext {X Y : RM} (hn : X.n = Y.n)
    (hc : ∀ (k : Fin X.n) (l : Fin Y.n), (k : ℕ) = l → X.col k = Y.col l) : X = Y := by
  obtain ⟨n, c⟩ := X
  obtain ⟨n', c'⟩ := Y
  obtain rfl : n = n' := hn
  exact congrArg _ (funext fun k => hc k k rfl)

/-- An entry that a map of `RM^⊗` sends to one of the algebra is one of the algebra. -/
theorem col_of_mem_fibre {X Y : RM} (φ : X ⟶ Y) {l : Fin Y.n} (hl : Y.col l = .a) {k : Fin X.n}
    (hk : k ∈ Ass.Hom.fibre (RM.toAss.map φ) l) : X.col k = .a := by
  obtain ⟨g, hg⟩ := φ.reverse_mem
  obtain ⟨K, hK⟩ := g.coloring l
  have hk' : k ∈ Ass.Hom.fibre g.toAss l := by
    rw [hg]
    exact List.mem_reverse.2 hk
  have h := List.mem_map_of_mem (f := X.col) hk'
  have hl' : Y.toLM.col l = .a := hl
  rw [show List.map X.col (Ass.Hom.fibre g.toAss l) = _ from hK, hl'] at h
  exact (show ¬K = 0 ∧ X.col k = .a by simpa using h).2

/-- The cut of the forgetting of a marked first vertex keeps all entries but the first, in
order. -/
theorem mem_fibre_markedFirstArrow (t : (NDelta.{u} 1) _⦋0⦌) :
    let G := (assocCut.app _ (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t))).down
    (show ℕ from G.obj 0) = (markedRM.obj (0, nerveEquiv t)).n ∧
      (show ℕ from G.obj 0) = (show ℕ from G.obj 1) + 1 ∧
      ∀ (k : Fin (show ℕ from G.obj 0)) (l : Fin (show ℕ from G.obj 1)), (k : ℕ) = l + 1 →
        k ∈ Ass.Hom.fibre (G.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) l := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective t
  rw [show ihomEdge ((NDelta.markedFirstArrow.{u}).app _ (nerveEquiv.symm X)) =
    ComposableArrows.mk₁
      ((NatTrans.op DeltaN.skipMarkedFirst.{u} : DeltaN.addMarkedFirst.op ⟶ 𝟭 _).app X) from
    ihomEdge_curry_nerveHomotopy _ _]
  let n := (X.unop.shape 0).len
  refine ⟨rfl, rfl, fun k l hkl => (Ass.Hom.mem_fibre _ _ _).2 ?_⟩
  change SimplexCategory.cutMap (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom
    (show Fin (n + 1) from k) = some (show Fin n from l)
  rw [AssociativeCut.cutMap_eq_some_iff]
  change (0 : Fin (n + 2)).succAbove (show Fin n from l).castSucc ≤
      (show Fin (n + 1) from k).castSucc ∧
    (show Fin (n + 1) from k).succ ≤ (0 : Fin (n + 2)).succAbove (show Fin n from l).succ
  rw [Fin.succAbove_zero, Fin.le_def, Fin.le_def]
  simp only [Fin.val_succ]
  exact ⟨hkl.ge, (congrArg (· + 1) hkl).le⟩

/-- A map to entries of the algebra that forgets a first entry, which is one of the module, starts
where `gammaRight` does. -/
theorem eq_markedRM_obj (t : (NDelta.{u} 1) _⦋0⦌) (ρ : rmNerve.{u} _⦋1⦌)
    (h : EkModule.rmToAss.app _ ρ =
      assocCut.app _ (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)))
    (h₁ : ∀ l, (ρ.down.obj 1).col l = .a)
    (h₀ : ∃ k : Fin (ρ.down.obj 0).n, (k : ℕ) = 0 ∧ (ρ.down.obj 0).col k = .m) :
    ρ.down.obj 0 = markedRM.obj (0, nerveEquiv t) := by
  have key := mem_fibre_markedFirstArrow t
  rw [← h] at key
  obtain ⟨hn, hn', hk⟩ := key
  have hn₁ : (ρ.down.obj 0).n = (ρ.down.obj 1).n + 1 := hn'
  obtain ⟨k₀, hk₀, hk₀m⟩ := h₀
  refine rm_ext hn fun k l hkl => ?_
  rw [(markedRM_obj_zero (nerveEquiv t)).2 l, ← hkl]
  by_cases h0 : (k : ℕ) = 0
  · rw [if_pos h0, ← hk₀m]
    exact congrArg _ (Fin.ext (h0.trans hk₀.symm))
  · rw [if_neg h0]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact col_of_mem_fibre (ρ.down.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      (h₁ ⟨j, by omega⟩) (hk k ⟨j, show j < (ρ.down.obj 1).n by omega⟩ hj)

/-- Two maps to the nerve of `RM^⊗` are equal if they agree on vertices and without the
colours. -/
theorem rmNerve_hom_ext {L : SSet.{u}} {a b : L ⟶ rmNerve.{u}}
    (h₀ : ∀ x : L _⦋0⦌, a.app _ x = b.app _ x)
    (h : a ≫ EkModule.rmToAss = b ≫ EkModule.rmToAss) : a = b := by
  ext n x
  have ho : ∀ i, (a.app n x).down.obj i = (b.app n x).down.obj i := by
    intro i
    have := h₀ (L.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
    exact congrArg (fun f : rmNerve.{u} _⦋0⦌ => f.down.obj 0) this
  refine ULift.ext _ _ (CategoryTheory.Functor.hext ho fun i j f => ?_)
  have key : ∀ {X Y X' Y' : RM} (g : X ⟶ Y) (g' : X' ⟶ Y') (_ : X = X') (_ : Y = Y'),
      RM.toAss.map g ≍ RM.toAss.map g' → g ≍ g' := by
    rintro X Y _ _ g g' rfl rfl hg
    exact heq_of_eq (RM.Hom.ext (eq_of_heq hg))
  exact key _ _ (ho i) (ho j) (congr_arg_heq
    (fun G : ComposableArrows Assoc n.unop.len => G.map f)
      (congrArg ULift.down (congrArg (fun φ => φ.app n x) h)))

/-- At the end of `gammaRight` every entry is one of the algebra. -/
theorem gammaRight_end : curry gammaRight.{u} ≫ arrowEnd _ 1 = assocCut ≫ assToRM := by
  rw [curry_arrowEnd]
  ext n x
  exact ULift.ext _ _ (Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-! ### The part of a weak enrichment over `N(Δᵒᵖ)` -/

variable {O : SSet.{u}} (r : O ⟶ rmNerve.{u})

/-- The part of `O` over `N(Δᵒᵖ)`, without the colours. -/
abbrev planarPart : SSet.{u} := pullback (r ≫ EkModule.rmToAss) assocCut.{u}

/-- The map of the part over `N(Δᵒᵖ)` to `N(Δᵒᵖ)`. -/
abbrev planarProj : planarPart r ⟶ NDelta.{u} 1 := pullback.snd _ _

/-- The part of `O` over `N(Δᵒᵖ)` whose entries all have the colour of the algebra. -/
abbrev planarAlgebras : SSet.{u} := pullback r (assocCut.{u} ≫ assToRM)

/-- The inclusion of the algebra part. -/
def planarInclusion : planarAlgebras r ⟶ planarPart r :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
      EkModule.assToRM_comp_rmToAss, Category.comp_id])

theorem planarInclusion_fst : planarInclusion r ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem planarInclusion_snd : planarInclusion r ≫ planarProj r = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

variable {r} in
/-- Over the forgetting of a marked first vertex the coCartesian edges are the inert ones. -/
theorem isCoCartesianEdge_planarProj_iff (hr : IsFibrationOfOperads rmProj r)
    (t : (NDelta.{u} 1) _⦋0⦌) (e : (planarPart r) _⦋1⦌)
    (he : (planarProj r).app _ e = ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)) :
    IsCoCartesianEdge (planarProj r) e ↔
      IsInertOver (r ≫ rmProj) ((pullback.fst _ _ : planarPart r ⟶ O).app _ e) := by
  have sq := IsPullback.of_hasPullback (r ≫ EkModule.rmToAss) assocCut.{u}
  have hiA : InnerFibration EkModule.rmToAss.{u} :=
    FoundationalLemmas.OverAlgebra.innerFibration_uliftFunctor_nerveMap _
  have hi : InnerFibration (r ≫ EkModule.rmToAss) :=
    ⟨innerFibrations.comp_mem _ _ hr.1.1 hiA.mem⟩
  have hw := congrArg (fun φ => φ.app (op ⦋1⦌) e) sq.w
  let x := (pullback.fst _ _ : planarPart r ⟶ O).app _ e
  have h₀ : FinPointed.inert (assProj.app _ ((EkModule.rmToAss.{u}).app _
      (r.app _ x))).down.hom := by
    rw [show (EkModule.rmToAss.{u}).app _ (r.app _ x) =
      assocCut.app _ (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)) by rw [← he]; exact hw]
    exact inert_markedFirstArrow t
  have hass := (InertLifts.isCocartesianEdge_iff _ _).1
    (AssCocartesian.isCocartesianEdge_assProj _ h₀)
  have hrm := isCocartesianEdge_rmProj (r.app _ x) h₀
  obtain ⟨e', h₁, h₂, h₃⟩ := InertLifts.exists_isCoCartesianEdge hr (O.δ 1 x) _ ⟨h₀, hrm⟩
    (δ_naturality_apply r 1 _).symm
  rw [← InertLifts.isCoCartesianEdge_app_iff_of_exists hi sq e ⟨e', h₁,
    (congrArg ((EkModule.rmToAss.{u}).app _) h₂).trans hw,
    h₃.comp_of_app (h₂.symm ▸ ((InertLifts.isCocartesianEdge_iff _ _).1 hrm).of_comp hiA hass)⟩]
  exact ⟨fun h => ⟨h₀, (InertLifts.isCocartesianEdge_iff _ _).2 (h.comp_of_app hass)⟩,
    fun h => ((InertLifts.isCocartesianEdge_iff _ _).1 h.2).of_comp hi hass⟩

/-! ### The action of the algebra part -/

/-- The map that sends an object of the action of the algebra part to its edge of `O`. -/
def planarArrow : rightModuleOfFunctor (planarProj r) (planarInclusion r) ⟶
    (ihom (Δ[1] : SSet.{u})).obj O :=
  rightModuleOfFunctor.arrow _ _ ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _)

/-- The map of the action of the algebra part to `N(Δᵒᵖ)`. -/
def planarBase : rightModuleOfFunctor (planarProj r) (planarInclusion r) ⟶ NDelta.{u} 1 :=
  rightModuleOfFunctor.toAlgebra _ _ ≫ pullback.snd _ _

/-- The object of `RM^⊗` below the family with the marked entry. -/
def colours (v : (rightModuleOfFunctor (planarProj r) (planarInclusion r)) _⦋0⦌) : RM :=
  ((planarArrow r ≫ arrowEnd O 0 ≫ r).app _ v).down.left

/-- The full part on the objects whose marked entry, the first, has the colour of the module. -/
def moduleColoured : (rightModuleOfFunctor (planarProj r) (planarInclusion r)).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {v | ∃ k : Fin (colours r v).n, (k : ℕ) = 0 ∧ (colours r v).col k = .m}

theorem toAlgebra_planarInclusion :
    rightModuleOfFunctor.toAlgebra (planarProj r) (planarInclusion r) ≫ planarInclusion r =
      rightModuleOfFunctor.arrow _ _ ≫ arrowEnd _ 1 :=
  pullback.condition.trans (Category.assoc _ _ _).symm

theorem arrow_map_planarProj : rightModuleOfFunctor.arrow (planarProj r) (planarInclusion r) ≫
    (ihom (Δ[1] : SSet.{u})).map (planarProj r) = planarBase r ≫ NDelta.markedFirstArrow := by
  change (pullback.snd _ _ ≫ Subcomplex.ι _) ≫ (ihom (Δ[1] : SSet.{u})).map (planarProj r) = _
  rw [Category.assoc, rightSelfTensored.ι_map, rightSelfTensored.toBase, ← Category.assoc,
    ← Category.assoc, ← pullback.condition, Category.assoc (pullback.fst _ _), planarInclusion_snd]
  rfl

/-- Maps to the action of the algebra part are determined by the edges of `O` and the map to
`N(Δᵒᵖ)`. -/
theorem planar_hom_ext {K : SSet.{u}}
    {g g' : K ⟶ rightModuleOfFunctor (planarProj r) (planarInclusion r)}
    (h₁ : g ≫ planarArrow r = g' ≫ planarArrow r) (h₂ : g ≫ planarBase r = g' ≫ planarBase r) :
    g = g' := by
  have hpres : PreservesLimitsOfSize.{0, 0} (ihom (Δ[1] : SSet.{u})) :=
    (ihom.adjunction (Δ[1] : SSet.{u})).rightAdjoint_preservesLimits
  have sq := (IsPullback.of_hasPullback (r ≫ EkModule.rmToAss) assocCut.{u}).map
    (ihom (Δ[1] : SSet.{u}))
  have ha : g ≫ rightModuleOfFunctor.arrow _ _ = g' ≫ rightModuleOfFunctor.arrow _ _ := by
    refine sq.hom_ext ?_ ?_
    · simpa only [planarArrow, Category.assoc] using h₁
    · rw [Category.assoc, Category.assoc, arrow_map_planarProj, reassoc_of% h₂]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · have h := congrArg (· ≫ arrowEnd _ 1 ≫ pullback.fst _ _) ha
    simp only [Category.assoc] at h
    rw [← reassoc_of% toAlgebra_planarInclusion, planarInclusion_fst] at h
    simpa only [rightModuleOfFunctor.toAlgebra, Category.assoc] using h
  · simpa only [planarBase, rightModuleOfFunctor.toAlgebra, Category.assoc] using h₂
  · rw [← cancel_mono (rightSelfTensored (planarProj r)).ι]
    simpa only [rightModuleOfFunctor.arrow, Category.assoc] using ha

/-! ### The comparison -/

/-- The map that sends an object of `M^⊛` to its inert edge of `O`. -/
def inertArrow : (inertMarkedEdges r : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj O :=
  (inertMarkedEdges r).ι ≫ pullback.fst _ _

/-- The map of `M^⊛` to `N(Δᵒᵖ)`. -/
def inertBase : (inertMarkedEdges r : SSet.{u}) ⟶ NDelta.{u} 1 :=
  (inertMarkedEdges r).ι ≫ pullback.snd _ _

theorem inertArrow_map : inertArrow r ≫ (ihom (Δ[1] : SSet.{u})).map r =
    inertBase r ≫ curry gammaRight := by
  rw [inertArrow, inertBase, Category.assoc, pullback.condition, Category.assoc]

variable {r} in
/-- An object of `M^⊛` is one of the action of the algebra part, and its marked entry has the
colour of the module. -/
theorem exists_toModuleColoured (hr : IsFibrationOfOperads rmProj r) :
    ∃ a : (inertMarkedEdges r : SSet.{u}) ⟶ (moduleColoured r : SSet.{u}),
      a ≫ (moduleColoured r).ι ≫ planarArrow r = inertArrow r ∧
        a ≫ (moduleColoured r).ι ≫ planarBase r = inertBase r := by
  have hpres : PreservesLimitsOfSize.{0, 0} (ihom (Δ[1] : SSet.{u})) :=
    (ihom.adjunction (Δ[1] : SSet.{u})).rightAdjoint_preservesLimits
  have sq := (IsPullback.of_hasPullback (r ≫ EkModule.rmToAss) assocCut.{u}).map
    (ihom (Δ[1] : SSet.{u}))
  have w : inertArrow r ≫ (ihom (Δ[1] : SSet.{u})).map (r ≫ EkModule.rmToAss) =
      (inertBase r ≫ NDelta.markedFirstArrow) ≫ (ihom (Δ[1] : SSet.{u})).map assocCut := by
    rw [Functor.map_comp, ← Category.assoc, inertArrow_map, Category.assoc, curry_gammaRight_comp,
      Category.assoc]
  have h₁ := sq.lift_fst _ _ w
  have h₂ := sq.lift_snd _ _ w
  generalize sq.lift _ _ w = E at h₁ h₂
  have h₃ : E ≫ arrowEnd _ 1 ≫ planarProj r = inertBase r := by
    rw [← map_arrowEnd, ← Category.assoc, h₂, Category.assoc,
      NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range E ≤ rightSelfTensored (planarProj r) := by
    refine rightSelfTensored.range_le E (by rw [h₂, h₃]) fun y => ?_
    have hy₁ : ((ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _)).app _ (E.app _ y) =
      (inertArrow r).app _ y := congrArg (fun φ => φ.app (op ⦋0⦌) y) h₁
    have hy₂ : ((ihom (Δ[1] : SSet.{u})).map (planarProj r)).app _ (E.app _ y) =
        (NDelta.markedFirstArrow).app _ ((inertBase r).app _ y) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) y) h₂
    refine (isCoCartesianEdge_planarProj_iff hr ((inertBase r).app _ y) _ ?_).2 ?_
    · rw [← ihomEdge_map_app, hy₂]
    · rw [← ihomEdge_map_app, hy₁]
      exact (vertex_mem_fullSubcomplex_iff _).1 y.2
  have w' : (inertArrow r ≫ arrowEnd O 1) ≫ r = inertBase r ≫ assocCut ≫ assToRM := by
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, inertArrow_map, Category.assoc,
      gammaRight_end]
  have w'' : pullback.lift _ _ w' ≫ planarInclusion r =
      Subcomplex.lift E hle ≫ rightSelfTensored.toOperad (planarProj r) := by
    rw [rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, planarInclusion_fst, pullback.lift_fst, Category.assoc, ← map_arrowEnd,
        ← Category.assoc, h₁]
    · rw [Category.assoc, planarInclusion_snd, pullback.lift_snd, Category.assoc, h₃]
  have ha : pullback.lift _ _ w'' ≫ planarArrow r = inertArrow r := by
    rw [planarArrow, rightModuleOfFunctor.arrow, Category.assoc, pullback.lift_snd_assoc,
      Subcomplex.lift_ι_assoc, h₁]
  have hb : pullback.lift _ _ w'' ≫ planarBase r = inertBase r := by
    rw [planarBase, rightModuleOfFunctor.toAlgebra, pullback.lift_fst_assoc, pullback.lift_snd]
  generalize pullback.lift _ _ w'' = m at ha hb
  have hc : m ≫ planarArrow r ≫ arrowEnd O 0 ≫ r =
      inertBase r ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ gammaRight := by
    rw [← Category.assoc, ha, ← map_arrowEnd, ← Category.assoc, inertArrow_map, Category.assoc,
      curry_arrowEnd]
  have hm : Subcomplex.range m ≤ moduleColoured r := by
    refine range_le_fullSubcomplex m fun y => ?_
    have h : colours r (m.app _ y) = markedRM.obj (0, nerveEquiv ((inertBase r).app _ y)) :=
      congrArg (fun φ => (φ.app (op ⦋0⦌) y).down.left) hc
    change ∃ k : Fin (colours r (m.app _ y)).n, _
    rw [h]
    exact ⟨⟨0, Nat.succ_pos _⟩, rfl, ((markedRM_obj_zero _).2 _).trans (if_pos rfl)⟩
  exact ⟨Subcomplex.lift m hm, by rw [Subcomplex.lift_ι_assoc, ha],
    by rw [Subcomplex.lift_ι_assoc, hb]⟩

/-- The edges of `O` at the objects whose marked entry has the colour of the module lie over
`gammaRight`. -/
theorem moduleColoured_map : ((moduleColoured r).ι ≫ planarArrow r) ≫
    (ihom (Δ[1] : SSet.{u})).map r = ((moduleColoured r).ι ≫ planarBase r) ≫ curry gammaRight := by
  have hA : planarArrow r ≫ (ihom (Δ[1] : SSet.{u})).map (r ≫ EkModule.rmToAss) =
      planarBase r ≫ NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map assocCut := by
    rw [planarArrow, Category.assoc, ← Functor.map_comp, pullback.condition, Functor.map_comp,
      ← Category.assoc, arrow_map_planarProj, Category.assoc]
  have h₁ : planarArrow r ≫ arrowEnd O 1 ≫ r = planarBase r ≫ assocCut ≫ assToRM := by
    rw [planarArrow, Category.assoc, ← Category.assoc _ (arrowEnd O 1), map_arrowEnd,
      Category.assoc, ← Category.assoc, ← toAlgebra_planarInclusion, Category.assoc,
      ← Category.assoc (planarInclusion r), planarInclusion_fst, pullback.condition, planarBase,
      Category.assoc]
  have hx : ∀ (g : (moduleColoured r : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj rmNerve)
      (i : Fin 2) (v : (moduleColoured r : SSet.{u}) _⦋0⦌),
      (uncurry g).app _ (stdSimplex.obj₀Equiv.symm i, v) = (g ≫ arrowEnd _ i).app _ v :=
    fun g i v => by
      rw [← InfinityCat.lift_const_uncurry]
      exact congrArg ((uncurry g).app (op ⦋0⦌)) (Prod.ext (ArrowVertex.const_app _ v).symm rfl)
  refine MonoidalClosed.uncurry_injective (rmNerve_hom_ext (fun x => ?_) ?_)
  · obtain ⟨i, v⟩ := x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    rw [hx, hx]
    match i with
    | 1 =>
      refine congrArg (fun φ : (moduleColoured r : SSet.{u}) ⟶ rmNerve => φ.app (op ⦋0⦌) v) ?_
      rw [Category.assoc, Category.assoc, map_arrowEnd, h₁, Category.assoc, Category.assoc,
        gammaRight_end]
    | 0 =>
      let e := r.app _ (ihomEdge ((planarArrow r).app _ v.1))
      let t := (planarBase r).app _ v.1
      have k₁ : (EkModule.rmToAss.{u}).app _ e =
          assocCut.app _ (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)) := by
        have h := congrArg (fun φ => ihomEdge (φ.app (op ⦋0⦌) v.1)) hA
        simp only [NatTrans.comp_app_apply, ihomEdge_map_app] at h
        exact h
      have k₂ : ∀ l, (e.down.obj 1).col l = .a := by
        have h : rmNerve.{u}.δ 0 e = assToRM.app _ (assocCut.app _ t) := by
          rw [← δ_naturality_apply, ihomEdge_δ_zero_eq]
          exact congrArg (fun φ => φ.app (op ⦋0⦌) v.1) h₁
        rw [show e.down.obj 1 = Ass.toRM.obj _ from congrArg (fun x => x.down.obj 0) h]
        exact fun _ => rfl
      have k₃ : colours r v.1 = e.down.obj 0 := by
        have h : rmNerve.{u}.δ 1 e = (planarArrow r ≫ arrowEnd O 0 ≫ r).app _ v.1 := by
          rw [← δ_naturality_apply, ihomEdge_δ_one_eq]
          rfl
        exact congrArg (fun x => x.down.obj 0) h.symm
      have hv : ∃ k : Fin (colours r v.1).n, (k : ℕ) = 0 ∧ (colours r v.1).col k = .m :=
        (vertex_mem_fullSubcomplex_iff _).1 v.2
      rw [k₃] at hv
      refine ULift.ext _ _ (ComposableArrows.ext₀ ?_)
      have h := k₃.trans (eq_markedRM_obj t e k₁ k₂ hv)
      rw [Category.assoc, Category.assoc, Category.assoc, map_arrowEnd, curry_arrowEnd]
      exact h
  · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right]
    refine congrArg uncurry ?_
    rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, hA, Category.assoc,
      curry_gammaRight_comp]

variable {r} in
/-- An object of the action of the algebra part whose marked entry has the colour of the module is
one of `M^⊛`. -/
theorem exists_ofModuleColoured (hr : IsFibrationOfOperads rmProj r) :
    ∃ b : (moduleColoured r : SSet.{u}) ⟶ (inertMarkedEdges r : SSet.{u}),
      b ≫ inertArrow r = (moduleColoured r).ι ≫ planarArrow r ∧
        b ≫ inertBase r = (moduleColoured r).ι ≫ planarBase r := by
  have h₁ := pullback.lift_fst _ _ (moduleColoured_map r)
  have h₂ := pullback.lift_snd _ _ (moduleColoured_map r)
  generalize pullback.lift _ _ (moduleColoured_map r) = b at h₁ h₂
  have hle : Subcomplex.range b ≤ inertMarkedEdges r := by
    refine range_le_fullSubcomplex b fun y => ?_
    have hy : (pullback.fst _ _ : markedEdges r ⟶ _).app _ (b.app _ y) =
        (planarArrow r).app _ y.1 := congrArg (fun φ => φ.app (op ⦋0⦌) y) h₁
    have hp : ((ihom (Δ[1] : SSet.{u})).map (planarProj r)).app _
        ((rightModuleOfFunctor.arrow (planarProj r) (planarInclusion r)).app _ y.1) =
          (NDelta.markedFirstArrow.{u}).app _ ((planarBase r).app _ y.1) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) y.1) (arrow_map_planarProj r)
    change IsInertOver (r ≫ rmProj) (ihomEdge ((pullback.fst _ _ : markedEdges r ⟶ _).app _
      (b.app _ y)))
    rw [hy, planarArrow, NatTrans.comp_app_apply, ihomEdge_map_app]
    exact (isCoCartesianEdge_planarProj_iff hr ((planarBase r).app _ y.1) _
      (by rw [← ihomEdge_map_app, hp])).1 (rightSelfTensored.isCoCartesianEdge_vertex
        ((pullback.snd _ (rightSelfTensored.toOperad (planarProj r))).app _ y.1))
  exact ⟨Subcomplex.lift b hle, by rw [inertArrow, Subcomplex.lift_ι_assoc, h₁],
    by rw [inertBase, Subcomplex.lift_ι_assoc, h₂]⟩

variable {r} in
/-- **The simplicial set `M^⊛` of a weak enrichment from the right** is the full part of the action
of the algebra part on the objects whose marked entry has the colour of the module. -/
theorem exists_iso_moduleColoured (hr : IsFibrationOfOperads rmProj r) :
    ∃ e : (inertMarkedEdges r : SSet.{u}) ≅ (moduleColoured r : SSet.{u}),
      e.hom ≫ (moduleColoured r).ι ≫ planarArrow r = inertArrow r ∧
        e.hom ≫ (moduleColoured r).ι ≫ planarBase r = inertBase r := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_toModuleColoured hr
  obtain ⟨b, hb₁, hb₂⟩ := exists_ofModuleColoured hr
  refine ⟨⟨a, b, ?_, ?_⟩, ha₁, ha₂⟩
  · rw [← cancel_mono (inertMarkedEdges r).ι, Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) hb₁).trans ha₁))
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) hb₂).trans ha₂))
  · rw [← cancel_mono (moduleColoured r).ι, Category.id_comp]
    refine planar_hom_ext r ?_ ?_
    · rw [Category.assoc, Category.assoc, ha₁, hb₁]
    · rw [Category.assoc, Category.assoc, ha₂, hb₂]

end FurtherNotions.MarkedColour
