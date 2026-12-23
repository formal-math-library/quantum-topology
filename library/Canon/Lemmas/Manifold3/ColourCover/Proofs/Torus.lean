/-
Inner tori under coverings of interiors.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.Centralized
import Canon.Lemmas.Covering.Peripheral
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# Inner tori under coverings of interiors

An inner torus lifts along a covering of interiors when its group is carried by a path into the
group of the covering space, and the lift is again an inner torus.  An inner torus that is
homotopic into the boundary is parallel to a boundary component.

## Main results

* `Manifold3.ColourPattern.exists_innerTorus_lift`;
* `Manifold3.ColourPattern.exists_isParallelBy_of_homotopic`.
-/

open Set Function Topology
open FundamentalGroup (map mapOfEq fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus IsParallelBy)

namespace Manifold3.ColourPattern

/-- **An inner torus homotopic into the boundary is parallel to it.** -/
theorem exists_isParallelBy_of_homotopic {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    {F : Set X} (hF : IsInnerTorus F) (e g : C(Circle × Circle, X)) (he : IsEmbedding e)
    (hr : range e = F) (hh : e.Homotopic g) (hg : ∀ p, g p ∈ Canon.manifoldBoundary 3 X) :
    ∃ x ∈ Canon.manifoldBoundary 3 X, ∃ W,
      IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) x) W := by
  obtain ⟨H⟩ := hh
  let eF : Circle × Circle ≃ₜ F := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  let p₀ : Circle × Circle := (1, 1)
  let g' : C(Circle × Circle, Canon.manifoldBoundary 3 X) :=
    ⟨fun p => ⟨g p, hg p⟩, g.continuous.subtype_mk _⟩
  refine ⟨g p₀, hg p₀, NormalSurfaces.TorusUniqueness.exists_isParallelBy_of_commensurable hX hF
    (eF p₀) (g' p₀) (H.evalAt p₀) fun y hy => ⟨1, one_ne_zero, ?_⟩⟩
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨u₀, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective eF p₀).2 u
  refine ⟨map g' p₀ u₀, ?_⟩
  rw [pow_one]
  exact ((FundamentalGroup.map_comp_apply ⟨Subtype.val, continuous_subtype_val⟩ g' p₀ u₀).symm.trans
    (FundamentalGroup.map_eq_mulEquivOfPath_evalAt H p₀ u₀)).trans
      (congrArg _ (FundamentalGroup.map_comp_apply ⟨Subtype.val, continuous_subtype_val⟩
        (eF : C(Circle × Circle, F)) p₀ u₀))

variable {N D : Type} [TopologicalSpace N] [TopologicalSpace D]

/-- A path in the base of a covering lifts backwards so that the loops that it carries into the
group of the covering space are in that group at the start of the lift. -/
private theorem exists_fibre_le {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {c : C(E, B)} (hc : IsCoveringMap c) {y : B} {n : E} (w : Path y (c n)) :
    ∃ (n₀ : E) (h₀ : c n₀ = y), ∀ g : FundamentalGroup B y,
      fundamentalGroupMulEquivOfPath w g ∈ (map c n).range → g ∈ (mapOfEq c h₀).range := by
  obtain ⟨n₀, Γ, hn₀, hΓ⟩ := hc.exists_path_lift w.symm (e := n) rfl
  subst hn₀
  refine ⟨n₀, rfl, fun g hg => ?_⟩
  obtain ⟨k, hk⟩ := hg
  refine ⟨fundamentalGroupMulEquivOfPath Γ k, ?_⟩
  have hw : Γ.map c.continuous = w.symm := Path.ext (funext hΓ)
  rw [FundamentalGroup.mapOfEq_apply]
  refine (Path.Homotopic.Quotient.cast_rfl_rfl _).trans ?_
  refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath c Γ k).trans ?_
  rw [hk, hw, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

/-- **Inner tori lift along coverings of interiors.** -/
theorem exists_innerTorus_lift [CompactSpace D] [T2Space D]
    (hD : Canon.IsTopologicalManifoldWithBoundary 3 D)
    [PathConnectedSpace (Canon.manifoldInterior 3 D)]
    {c : C(Canon.manifoldInterior 3 N, Canon.manifoldInterior 3 D)} (hc : IsCoveringMap c)
    (hN : Canon.IsTopologicalManifoldWithBoundary 3 N) {F : Set D} (hF : IsInnerTorus F) (x : F)
    (n : Canon.manifoldInterior 3 N) (w : Path (x : D) (c n : D))
    (hle : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, D)) x).range,
      fundamentalGroupMulEquivOfPath w g ∈
        (map ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(Canon.manifoldInterior 3 D, D)).comp c) n).range) :
    ∃ e : C(Circle × Circle, Canon.manifoldInterior 3 N),
      IsInnerTorus (range fun p => (e p : N)) ∧ IsEmbedding (fun p => (e p : N)) ∧
      IsEmbedding (fun p => (c (e p) : D)) ∧ range (fun p => (c (e p) : D)) = F := by
  obtain ⟨⟨b, hb, hbi, hbF⟩, hFi⟩ := hF
  let vD : C(Canon.manifoldInterior 3 D, D) := ⟨Subtype.val, continuous_subtype_val⟩
  let vF : C(F, D) := ⟨Subtype.val, continuous_subtype_val⟩
  let bI : C((Circle × Circle) × ℝ, Canon.manifoldInterior 3 D) :=
    ⟨fun p => ⟨b p, hbi (mem_range_self p)⟩, hb.continuous.subtype_mk _⟩
  let eF : Circle × Circle ≃ₜ F :=
    (hb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hbF)
  obtain ⟨q, rfl⟩ := eF.surjective x
  -- the path in the interior
  have hbij := TorusTheorem.bijective_map_interior hD (c n)
  let w₁ : Path (bI (q, 0)) (c n) := PathConnectedSpace.somePath _ _
  obtain ⟨γ, hγ⟩ := hbij.2 (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((w₁.map vD.continuous).symm.trans w)))
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  let w₂ : Path (bI (q, 0)) (c n) := w₁.trans l
  have hw : Path.Homotopic (w₂.map vD.continuous) w := by
    rw [Path.map_trans]
    have hl' : Path.Homotopic (l.map vD.continuous) ((w₁.map vD.continuous).symm.trans w) := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      have hγl : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := hl.symm
      rw [hγl] at hγ
      exact congrArg FundamentalGroup.toPath hγ
    exact ((Path.Homotopic.refl _).hcomp hl').trans
      (Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
        ((Path.Homotopic.hcomp ⟨(Path.Homotopy.reflTransSymm _).symm⟩
          (Path.Homotopic.refl w)).trans ⟨Path.Homotopy.reflTrans w⟩))
  obtain ⟨n₀, hn₀, hlift⟩ := exists_fibre_le hc w₂
  -- the group of the product is that of the core
  let i₀ : C(Circle × Circle, (Circle × Circle) × ℝ) := ⟨fun p => (p, 0), by fun_prop⟩
  let pr : C((Circle × Circle) × ℝ, Circle × Circle) := ⟨Prod.fst, continuous_fst⟩
  let H : (ContinuousMap.id ((Circle × Circle) × ℝ)).Homotopy (i₀.comp pr) :=
    { toFun := fun p => (p.2.1, (1 - (p.1 : ℝ)) * p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [i₀, pr] }
  have hcore : ∀ u, ∃ v, map i₀ q v = u := fun u => ⟨map pr (q, 0) u, by
    refine (FundamentalGroup.map_comp_apply i₀ pr (q, 0) u).symm.trans
      ((FundamentalGroup.map_eq_mulEquivOfPath_evalAt H (q, 0) u).trans ?_)
    rw [show H.evalAt (q, 0) = Path.refl (q, 0) from Path.ext (funext fun t =>
      show ((q, (1 - (t : ℝ)) * 0) : (Circle × Circle) × ℝ) = (q, 0) by rw [mul_zero])]
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).trans
      (FundamentalGroup.map_id_apply _ u)⟩
  let csT : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have : LocallyPathConnectedSpace (Circle × Circle) :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have : LocallyPathConnectedSpace ((Circle × Circle) × ℝ) := inferInstance
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hc.existsUnique_continuousMap_lifts_of_range_le (f := bI)
    (a₀ := (q, 0)) (e₀ := n₀) hn₀ (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := hcore u
      refine hlift _ ?_
      obtain ⟨k, hk⟩ := hle _ ⟨map (eF : C(Circle × Circle, F)) q v, rfl⟩
      refine ⟨k, hbij.1 ?_⟩
      rw [← FundamentalGroup.map_comp_apply, hk, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hw]
      refine congrArg _ ?_
      induction v using Quotient.inductionOn with | _ γ => rfl)
  have hbIo : IsOpenEmbedding bI := IsOpenEmbedding.of_comp _
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal hb
  have hLo : IsOpenEmbedding L := hc.isLocalHomeomorph.isOpenEmbedding_of_comp (hL ▸ hbIo) L.continuous
  have hLN : IsOpenEmbedding fun p => (L p : N) := Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.comp hLo
  let e : C(Circle × Circle, Canon.manifoldInterior 3 N) := L.comp i₀
  have hce : (fun p => (c (e p) : D)) = fun p => b (p, 0) :=
    funext fun p => congrArg Subtype.val (congrFun hL (p, 0))
  have he : IsEmbedding fun p => (e p : N) :=
    hLN.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  refine ⟨e, ⟨⟨fun p => L p, hLN, range_subset_iff.2 fun p => (L p).2, rfl⟩, ?_⟩, he,
    hce ▸ hb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)), hce ▸ hbF⟩
  let τ : C(Circle × Circle, N) := ⟨fun p => e p, he.continuous⟩
  refine Canon.isPi1Injective_range he fun a l hl => Path.Homotopic.Quotient.eq.1
    ((Canon.fundamentalGroup_map_injective_iff τ a).1 (fun u v huv => ?_) (.mk l)
      (Path.Homotopic.Quotient.eq.2 hl))
  have h₁ : map e a u = map e a v := hN.interior_map_injective (e a) (by
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    exact huv)
  have hmaps : (vD.comp c).comp e = vF.comp (eF : C(Circle × Circle, F)) :=
    ContinuousMap.ext (congrFun hce)
  have key : ∀ f g : C(Circle × Circle, D), f = g → map f a u = map f a v →
      map g a u = map g a v := by
    rintro f g rfl h
    exact h
  refine (FundamentalGroup.map_homeomorph_bijective eF a).1 (hFi (eF a) ?_)
  refine (FundamentalGroup.map_comp_apply vF (eF : C(Circle × Circle, F)) a u).symm.trans
    (Eq.trans ?_ (FundamentalGroup.map_comp_apply vF (eF : C(Circle × Circle, F)) a v))
  exact key _ _ hmaps ((FundamentalGroup.map_comp_apply (vD.comp c) e a u).trans
    ((congrArg _ h₁).trans (FundamentalGroup.map_comp_apply (vD.comp c) e a v).symm))

end Manifold3.ColourPattern
