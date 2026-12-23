import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ProductConjugate
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowTaming
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafModel
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ProductChart
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport

/-!
# The model of a tree that realises a motion

A product of increasing diffeomorphisms of the line is the chart of the upright leaf of a
realising tree near its box, and the end of an ambient isotopy. In these coordinates surgery on
the tree is a leaf model, for every small enlargement of the box, and the taming maps of the tree
grown at the leaf are its grown maps.

## Main definitions

* `Canon.Clasper.planMap`: a product map of the plane;
* `Canon.Clasper.IsCoordChange`: a change of each coordinate by an increasing diffeomorphism;
* `Canon.Clasper.LeafModel.Models`: a leaf model is that of a tree in given coordinates.

## Main results

* `Canon.Clasper.IsCoordChange.exists_move`
* `Canon.Clasper.Realises.exists_leafModel`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (shadow point MeetsInLines IsTracks slabConj toSlab ofSlab)
open ClasperModels (starEdge starClasper)

/-- The map of the plane made of the first two of three maps of the line. -/
def planMap (f : Fin 3 → ℝ → ℝ) (w : ℂ) : ℂ := ⟨f 0 w.re, f 1 w.im⟩

@[simp] lemma shadow_productMap (f : Fin 3 → ℝ → ℝ) (p : V) :
    shadow (productMap f p) = planMap f (shadow p) := by
  simp [shadow, productMap, planMap]

@[simp] lemma productMap_apply (f : Fin 3 → ℝ → ℝ) (p : V) (i : Fin 3) :
    productMap f p i = f i (p i) := by
  fin_cases i <;> simp [productMap]

/-- The maps `H` are increasing diffeomorphisms of the line and `g` are their inverses. -/
structure IsCoordChange (H g : Fin 3 → ℝ → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (H i)
  contDiff_inv : ∀ i, ContDiff ℝ ∞ (g i)
  strictMono : ∀ i, StrictMono (H i)
  left_inv : ∀ i x, g i (H i x) = x
  right_inv : ∀ i x, H i (g i x) = x

namespace IsCoordChange

variable {H g : Fin 3 → ℝ → ℝ} (hd : IsCoordChange H g)
include hd

theorem deriv_pos (i : Fin 3) (x : ℝ) : 0 < deriv (H i) x := by
  refine (hd.strictMono i).monotone.deriv_nonneg.lt_of_ne fun h0 => ?_
  have h := ((hd.contDiff_inv i).differentiable (by simp) (H i x)).hasDerivAt.comp x
    ((hd.contDiff i).differentiable (by simp) x).hasDerivAt
  rw [show g i ∘ H i = id from funext (hd.left_inv i), ← h0, mul_zero] at h
  exact zero_ne_one (h.unique (hasDerivAt_id x))

theorem strictMono_inv (i : Fin 3) : StrictMono (g i) := fun a b h =>
  (hd.strictMono i).lt_iff_lt.1 (by rwa [hd.right_inv, hd.right_inv])

theorem lo_lt_hi : g 2 0 < g 2 1 := hd.strictMono_inv 2 one_pos

theorem productMap_inv_apply (p : V) : productMap g (productMap H p) = p :=
  productMap_productMap fun i => hd.left_inv i _

theorem productMap_apply_inv (p : V) : productMap H (productMap g p) = p :=
  productMap_productMap fun i => hd.right_inv i _

theorem contDiff_planMap : ContDiff ℝ ∞ (planMap H) := by
  rw [show planMap H = fun w : ℂ => Complex.equivRealProdCLM.symm (H 0 w.re, H 1 w.im) by
    funext w; apply Complex.ext <;> simp [planMap, Complex.equivRealProdCLM_symm_apply]]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((hd.contDiff 0).comp Complex.reCLM.contDiff).prodMk
      ((hd.contDiff 1).comp Complex.imCLM.contDiff))

theorem contDiff_planMap_inv : ContDiff ℝ ∞ (planMap g) := by
  rw [show planMap g = fun w : ℂ => Complex.equivRealProdCLM.symm (g 0 w.re, g 1 w.im) by
    funext w; apply Complex.ext <;> simp [planMap, Complex.equivRealProdCLM_symm_apply]]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((hd.contDiff_inv 0).comp Complex.reCLM.contDiff).prodMk
      ((hd.contDiff_inv 1).comp Complex.imCLM.contDiff))

theorem planMap_inv_apply (w : ℂ) : planMap g (planMap H w) = w := by
  simp [planMap, hd.left_inv]

theorem planMap_apply_inv (w : ℂ) : planMap H (planMap g w) = w := by
  simp [planMap, hd.right_inv]

theorem mem_image_inv {A : Set ℂ} {w : ℂ} : w ∈ planMap g '' A ↔ planMap H w ∈ A :=
  ⟨fun ⟨a, ha, e⟩ => by rwa [← e, hd.planMap_apply_inv],
    fun h => ⟨_, h, hd.planMap_inv_apply w⟩⟩

/-- The change of the first two coordinates as a homeomorphism of the plane. -/
def plane : ℂ ≃ₜ ℂ where
  toFun := planMap H
  invFun := planMap g
  left_inv := hd.planMap_inv_apply
  right_inv := hd.planMap_apply_inv
  continuous_toFun := hd.contDiff_planMap.continuous
  continuous_invFun := hd.contDiff_planMap_inv.continuous

theorem image_interior_inv (A : Set ℂ) :
    planMap g '' interior A = interior (planMap g '' A) :=
  hd.plane.symm.image_interior A

/-- A motion seen in the coordinates. -/
def motion (F : PlaneMotion) : PlaneMotion where
  toFun z w := planMap g (F.toFun z (planMap H w))
  invFun z w := planMap g (F.invFun z (planMap H w))
  contDiff_toFun := hd.contDiff_planMap_inv.comp
    (F.contDiff_toFun_comp le_rfl contDiff_fst (hd.contDiff_planMap.comp contDiff_snd))
  contDiff_invFun := hd.contDiff_planMap_inv.comp
    (F.contDiff_invFun_comp le_rfl contDiff_fst (hd.contDiff_planMap.comp contDiff_snd))
  left_inv z w := by rw [hd.planMap_apply_inv, F.left_inv, hd.planMap_inv_apply]
  right_inv z w := by rw [hd.planMap_apply_inv, F.right_inv, hd.planMap_inv_apply]
  before z hz w := by rw [F.before z hz, hd.planMap_inv_apply]
  after z hz w := by rw [F.after z hz]

@[simp] theorem motion_toFun (F : PlaneMotion) (z : ℝ) (w : ℂ) :
    (hd.motion F).toFun z w = planMap g (F.toFun z (planMap H w)) := rfl

/-- The coordinates are the end of an ambient isotopy. -/
theorem exists_isotopy' : ∃ Φ : AmbientIsotopy, ∀ y, Φ.toFun 1 y = productMap H y :=
  PlaneMotion.exists_productIsotopy hd.contDiff hd.contDiff_inv hd.left_inv hd.right_inv
    hd.deriv_pos

/-- The coordinates after an increasing affine change of the heights are the end of an ambient
isotopy. -/
theorem exists_isotopy {lo hi : ℝ} (hl : lo < hi) :
    ∃ Φ : AmbientIsotopy, ∀ y, Φ.toFun 1 y = productMap H (toSlab lo hi y) := by
  have hne : hi - lo ≠ 0 := (sub_pos.2 hl).ne'
  have ha : ∀ z, HasDerivAt (fun z => lo + (hi - lo) * z) (hi - lo) z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul (hi - lo)).const_add lo
  obtain ⟨Φ, hΦ⟩ := PlaneMotion.exists_productIsotopy
    (g := ![H 0, H 1, fun z => H 2 (lo + (hi - lo) * z)])
    (k := ![g 0, g 1, fun z => (g 2 z - lo) / (hi - lo)])
    (Fin.forall_fin_succ.2 ⟨hd.contDiff 0, Fin.forall_fin_two.2 ⟨hd.contDiff 1,
      (hd.contDiff 2).comp (contDiff_const.add (contDiff_const.mul contDiff_id))⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hd.contDiff_inv 0, Fin.forall_fin_two.2 ⟨hd.contDiff_inv 1,
      ((hd.contDiff_inv 2).sub contDiff_const).div_const _⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hd.left_inv 0, Fin.forall_fin_two.2 ⟨hd.left_inv 1,
      fun z => by simp [hd.left_inv, hne]⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hd.right_inv 0, Fin.forall_fin_two.2 ⟨hd.right_inv 1,
      fun z => by simp [mul_div_cancel₀ _ hne, hd.right_inv]⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hd.deriv_pos 0, Fin.forall_fin_two.2 ⟨hd.deriv_pos 1, fun z => by
      show 0 < deriv (fun z => H 2 (lo + (hi - lo) * z)) z
      rw [show deriv (fun z => H 2 (lo + (hi - lo) * z)) z = _ from
        (((hd.contDiff 2).differentiable (by simp) _).hasDerivAt.comp z
          (ha z)).deriv]
      exact mul_pos (hd.deriv_pos 2 _) (sub_pos.2 hl)⟩⟩)
  refine ⟨Φ, fun y => (hΦ y).trans ?_⟩
  ext i
  fin_cases i <;> simp [toSlab]

/-- A knot seen in the coordinates has the type of the knot. -/
theorem exists_move (K : Knot) :
    ∃ K' : Knot, K'.curve = productMap g ∘ K.curve ∧ K'.type = K.type := by
  obtain ⟨Φ, hΦ⟩ := hd.exists_isotopy'
  refine ⟨K.move Φ.symm, funext fun t => ?_,
    (Knot.type_eq_of_ambientIsotopy Φ.symm .id fun t => rfl).symm⟩
  show Φ.symm.toFun 1 (K.curve t) = productMap g (K.curve t)
  conv_lhs => rw [← hd.productMap_apply_inv (K.curve t), ← hΦ]
  exact Φ.left_inv 1 _

/-- A knot given in the coordinates has the type of the knot in space. -/
theorem exists_move' (K : Knot) :
    ∃ K' : Knot, K'.curve = productMap H ∘ K.curve ∧ K'.type = K.type := by
  obtain ⟨Φ, hΦ⟩ := hd.exists_isotopy'
  exact ⟨K.move Φ, funext fun t => hΦ _,
    (Knot.type_eq_of_ambientIsotopy Φ .id fun t => rfl).symm⟩

/-- A surgery which puts, up to isotopy near the slab, the tracks of a motion in the place of
lines does so, read in the coordinates and in the heights between the images of `0` and `1`, for
the motion seen in the coordinates. -/
theorem exists_slabConj {ψ : V → V} {F : PlaneMotion} {C P : Set ℂ}
    (hs : ∀ (K : Knot) (h : MeetsInLines K C (planMap H '' P))
      (hγ : IsTracks C (planMap H '' P) F.tracks),
      ∃ K' : Knot, K'.curve = ψ ∘ K.curve ∧
        K'.IsotopicNear (PlaneMotion.slab C) (h.insert hγ))
    (K : Knot) (h : MeetsInLines K (planMap g '' C) P)
    (hγ : IsTracks (planMap g '' C) P (hd.motion F).tracks) :
    ∃ K' : Knot, K'.curve = slabConj (g 2 0) (g 2 1) (productMap g ∘ ψ ∘ productMap H) ∘ K.curve ∧
      K'.IsotopicNear (PlaneMotion.slab (planMap g '' C)) (h.insert hγ) := by
  classical
  set lo := g 2 0
  set hi := g 2 1
  have hl : lo < hi := hd.lo_lt_hi
  obtain ⟨Φ, hΦ⟩ := hd.exists_isotopy hl
  have hshadow : ∀ y, shadow (Φ.toFun 1 y) = planMap H (shadow y) := fun y => by
    rw [hΦ, shadow_productMap, PlaneMotion.shadow_toSlab]
  have htwo : ∀ y, Φ.toFun 1 y 2 = H 2 (lo + (hi - lo) * y 2) := fun y => by simp [hΦ]
  have hiff : ∀ z, H 2 (lo + (hi - lo) * z) ∈ Icc (0 : ℝ) 1 ↔ z ∈ Icc (0 : ℝ) 1 := fun z => by
    conv_lhs => rw [← hd.right_inv 2 0, ← hd.right_inv 2 1, mem_Icc,
      (hd.strictMono 2).le_iff_le, (hd.strictMono 2).le_iff_le]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
  have hmem : ∀ A : Set ℂ, ∀ y,
      Φ.toFun 1 y ∈ PlaneMotion.slab A ↔ y ∈ PlaneMotion.slab (planMap g '' A) := fun A y => by
    simp only [PlaneMotion.slab, mem_ofPred_eq, hshadow, htwo, hiff, hd.mem_image_inv]
  have hHP : ∀ y, planMap H y ∈ planMap H '' P ↔ y ∈ P := fun y =>
    hd.plane.injective.mem_set_image
  have h₁ : MeetsInLines (K.move Φ) C (planMap H '' P) := by
    refine ⟨?_, h.finite.image _, ?_, Set.ext fun x => ?_⟩
    · rw [← hd.plane.symm.isClosed_image]
      exact h.isClosed
    · rintro _ ⟨q, hq, rfl⟩
      exact hd.mem_image_inv.1 ((hd.image_interior_inv C).symm ▸ h.subset hq)
    · obtain ⟨y, rfl⟩ : ∃ y, Φ.toFun 1 y = x := ⟨Φ.invFun 1 x, Φ.right_inv 1 x⟩
      have hS : Φ.toFun 1 y ∈ PlaneMotion.slab (planMap H '' P) ↔ y ∈ PlaneMotion.slab P := by
        simp only [PlaneMotion.slab, mem_ofPred_eq, hshadow, htwo, hiff, hHP]
      rw [hS, ← h.inter_slab, mem_inter_iff, mem_inter_iff, hmem]
      refine and_congr_left fun _ => ⟨?_, ?_⟩ <;> rintro ⟨t, ht⟩
      · exact ⟨t, LeftInverse.injective (Φ.left_inv 1) ht⟩
      · exact ⟨t, congrArg (Φ.toFun 1) ht⟩
  have hγ₁ : IsTracks C (planMap H '' P) F.tracks := by
    refine ⟨fun q _ => F.contDiff_tracks q, ?_, ?_, fun q _ q' _ z e => F.injective z e⟩
    · rintro _ ⟨q, hq, rfl⟩ z hz
      have := congrArg (planMap H) (hγ.ends q hq z hz)
      rwa [PlaneMotion.tracks, hd.motion_toFun, hd.planMap_apply_inv] at this
    · rintro _ ⟨q, hq, rfl⟩ z
      have := hd.mem_image_inv.1 (hγ.mem q hq z)
      rwa [PlaneMotion.tracks, hd.motion_toFun, hd.planMap_apply_inv] at this
  set φ : ℝ → ℝ := fun z => (g 2 z - lo) / (hi - lo)
  have hφ : ∀ z, φ (H 2 (lo + (hi - lo) * z)) = z := fun z => by
    simp [φ, hd.left_inv, (sub_pos.2 hl).ne']
  have hom := hγ₁.homotopic_retime_id (φ := φ)
    (((hd.contDiff_inv 2).sub contDiff_const).div_const _)
    (fun z hz => div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ((hd.strictMono_inv 2).monotone hz)) (sub_nonneg.2 hl.le))
    fun z hz => (one_le_div (sub_pos.2 hl)).2 (by
      linarith [(hd.strictMono_inv 2).monotone hz])
  obtain ⟨K₁, hK₁, ht⟩ := hs _ h₁ hγ₁
  refine ⟨K₁.move Φ.symm, funext fun t => ?_, ?_⟩
  · have e : ∀ y, Φ.symm.toFun 1 y = ofSlab lo hi (productMap g y) := fun y => by
      conv_lhs =>
        rw [← hd.productMap_apply_inv y, ← PlaneMotion.toSlab_ofSlab hl (productMap g y), ← hΦ]
      exact Φ.left_inv 1 _
    show Φ.symm.toFun 1 (K₁.curve t) = _
    rw [hK₁, e]
    show _ = ofSlab lo hi (productMap g (ψ (productMap H (toSlab lo hi (K.curve t)))))
    rw [comp_apply, show (K.move Φ).curve t = Φ.toFun 1 (K.curve t) from rfl, hΦ]
  · refine ((ht.trans (hom.isotopicNear_insert h₁).symm).move Φ.symm
      (L' := (h₁.insert hom.left).move Φ.symm) (fun _ => rfl) (fun _ => rfl) ?_).trans
      (.of_curve_eq (funext fun t => ?_))
    · rintro _ ⟨y, hy, rfl⟩
      exact (hmem C _).1 (by rwa [show Φ.toFun 1 (Φ.symm.toFun 1 y) = y from Φ.right_inv 1 y])
    suffices key : Φ.toFun 1 ((h.insert hγ).curve t) = (h₁.insert hom.left).curve t by
      show Φ.symm.toFun 1 ((h₁.insert hom.left).curve t) = _
      rw [← key]
      exact Φ.left_inv 1 _
    rw [MeetsInLines.insert_curve, MeetsInLines.insert_curve]
    have ec : (K.move Φ).curve t = Φ.toFun 1 (K.curve t) := rfl
    by_cases ht : K.curve t ∈ PlaneMotion.slab (planMap g '' C)
    · rw [PlaneMotion.insertCurve_of_mem ht,
        PlaneMotion.insertCurve_of_mem (ec ▸ (hmem C _).2 ht), ec]
      refine PlaneMotion.point_shadow _ |>.symm.trans (PlaneMotion.point_inj.2 ⟨?_, ?_⟩)
      · rw [hshadow, PlaneMotion.shadow_point, htwo, hshadow, PlaneMotion.retime, hφ]
        exact hd.planMap_apply_inv _
      · simp [htwo]
    · rw [PlaneMotion.insertCurve_of_notMem ht,
        PlaneMotion.insertCurve_of_notMem (ec ▸ fun hc => ht ((hmem C _).1 hc)), ec]

end IsCoordChange

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}
  {f H g : Fin 3 → ℝ → ℝ} {C S : Set ℂ} {F : PlaneMotion}

/-- The model `M` is the tree `T` at its leaf `v`, realising `F` on the points `S`, seen in the
coordinates `H`. -/
structure LeafModel.Models (M : LeafModel) (T : GraphClasper (standardOrientation 3))
    (v : Fin T.numConstituents) (H g : Fin 3 → ℝ → ℝ) (C S : Set ℂ) (F : PlaneMotion) : Prop where
  coord : IsCoordChange H g
  C_eq : M.C = planMap g '' C
  S_eq : M.S = planMap g '' S
  lo_eq : M.lo = g 2 0
  hi_eq : M.hi = g 2 1
  region_eq : M.region = productMap H ⁻¹' T.region
  motion_eq : ∀ z w, M.F.toFun z w = planMap g (F.toFun z (planMap H w))
  growChart_eq : T.growChart v M.δ = productMap H ∘ boxSqueeze M.δ
  cores_eq : ∀ hgr : T.GrowRoom v M.δ,
    (⋃ i, (GraphClasper.grow hgr).halfEdgeImage i hairpin) = productMap H '' M.grownCores
  isTamingMap : ∀ (hgr : T.GrowRoom v M.δ) {τ σ : Fin 2 × Bool → Circle × ℂ → V} {χ : V → V}
    {B : Set V},
    IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ χ →
    IsCompact B → B ⊆ interior growPieces → (∀ p ∈ B, p 0 ≤ 2) → Disjoint hairpin B →
    (∀ p ∉ B, χ p = p) →
    (∀ x, range (τ x) ⊆ B ∧
      coreCircle (τ x) = (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
        (x.1.succ, x.2) hairpin ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ x (z, (t : ℂ)) ∈
        (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
          (x.1.succ, x.2) framingPlane) →
    (GraphClasper.grow hgr).IsTamingMap (productMap H ∘ M.grownMap χ ∘ productMap g)

/-- The region of a clasper in space is closed. -/
theorem isClosed_region (G : GraphClasper (standardOrientation 3)) : IsClosed G.region := by
  refine (isClosed_iUnion_of_finite fun w => ?_).union (isClosed_iUnion_of_finite fun e => ?_)
  · have hc : IsCompact (G.kind w).region := by
      by_cases hk : G.kind w = .leaf
      · rw [hk]
        exact isCompact_slab.inter_right (isClosed_le continuous_const (by fun_prop))
      · exact ((G.kind w).region_props hk).1
    exact (hc.image_of_continuousOn
      ((G.constituentChart_isPositiveEmbeddingOn w).2.1.continuousOn.mono
        (G.kind w).region_subset_domain)).isClosed
  · exact (edgeRegion_props.1.image (continuousOn_univ.1
      (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn)).isClosed

namespace Realises

variable (h : Realises T v f C S F)
include h

/-- A tree that realises a motion is, in coordinates that straighten the chart of its upright
leaf, a leaf model for every small enlargement of the box of the leaf. -/
theorem exists_leafModel (hin : S ∪ freeColumn f ⊆ interior C)
    (hsouth : ∀ w ∈ S, w.re ∈ Icc (f 0 (-5)) (f 0 3) → f 1 3 < w.im)
    {K₀ : Knot} (hK : MeetsInLines K₀ C S) :
    ∃ H g : Fin 3 → ℝ → ℝ,
      (∀ i, EqOn (H i) (f i)
        (Icc ((workBoxBound i).1 + 1 / 10) ((workBoxBound i).2 - 1 / 10))) ∧
      ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ M : LeafModel, M.δ = δ ∧ M.Models T v H g C S F := by
  obtain ⟨H, g, hHg, hHf⟩ := h.upright.exists_bijective
  have hd : IsCoordChange H g := ⟨fun i => (hHg i).1, fun i => (hHg i).2.1,
    fun i => (hHg i).2.2.1, fun i x => (hHg i).2.2.2.2.1 x, fun i x => (hHg i).2.2.2.2.2 x⟩
  have h0 : ∀ {x : ℝ}, x ∈ Icc (-49 / 10 : ℝ) (69 / 10) → H 0 x = f 0 x := fun hx =>
    hHf 0 (by norm_num [workBoxBound]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h12 : ∀ i : Fin 3, i ≠ 0 → ∀ {x : ℝ}, |x| ≤ 39 / 10 → H i x = f i x := fun i hi x hx =>
    hHf i (by norm_num [workBoxBound, hi]; exact abs_le.1 hx)
  have hplan : ∀ {w : ℂ}, w.re ∈ Icc (-49 / 10 : ℝ) (69 / 10) → |w.im| ≤ 39 / 10 →
      planMap H w = ⟨f 0 w.re, f 1 w.im⟩ := fun ha hb => by
    rw [planMap, h0 ha, h12 1 (by decide) hb]
  have hchart : ∀ {p : V}, p 0 ∈ Icc (-7 / 2 : ℝ) (13 / 2) → |p 1| ≤ 5 / 2 → |p 2| ≤ 5 / 2 →
      T.constituentChart v p = productMap H p := fun {p} ⟨a, a'⟩ hb hc => by
    rw [h.upright.chart_eq ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩]
    ext i
    rw [productMap_apply, productMap_apply]
    fin_cases i
    · show f 0 (p 0) = H 0 (p 0)
      exact (h0 ⟨by linarith, by linarith⟩).symm
    · show f 1 (p 1) = H 1 (p 1)
      exact (h12 1 (by decide) (by linarith)).symm
    · show f 2 (p 2) = H 2 (p 2)
      exact (h12 2 (by decide) (by linarith)).symm
  have hslab : ∀ {p : V}, p ∈ slab → T.constituentChart v p = productMap H p :=
    fun {p} ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ => hchart ⟨by linarith, by linarith⟩
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  -- the region stands over `C`, between the heights `g 2 0` and `g 2 1`
  have hreg : ∀ {p : V}, productMap H p ∈ T.region →
      planMap H (shadow p) ∈ C ∧ p 2 ∈ Ioo (g 2 0) (g 2 1) := fun {p} hp => by
    have hi := h.upright.region_subset hp
    refine ⟨shadow_productMap H p ▸ (interior_subset hi).1, ?_⟩
    have hopen : IsOpenMap fun y : V => y 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isOpenMap fun z =>
        ⟨EuclideanSpace.single 2 z, by simp⟩
    have hz : productMap H p 2 ∈ interior (Icc (0 : ℝ) 1) :=
      interior_maximal (image_subset_iff.2 fun y hy => (interior_subset hy).2)
        (hopen _ isOpen_interior) ⟨_, hi, rfl⟩
    rw [interior_Icc, productMap_apply] at hz
    constructor
    · rw [← hd.left_inv 2 (p 2)]; exact hd.strictMono_inv 2 hz.1
    · rw [← hd.left_inv 2 (p 2)]; exact hd.strictMono_inv 2 hz.2
  have hleaf : ∀ p ∈ slab, productMap H p ∈ T.region := fun p hp =>
    .inl (mem_iUnion.2 ⟨v, p, by rw [h.upright.kind_eq]; exact hp, hslab hp⟩)
  have hlo : g 2 0 < -2 := by
    simpa using (hreg (hleaf !₂[0, 0, -2]
      ⟨by simp, by simp, by simp⟩)).2.1
  have hhi : 2 < g 2 1 := by
    simpa using (hreg (hleaf !₂[0, 0, 2]
      ⟨by simp, by simp, by simp⟩)).2.2
  refine ⟨H, g, hHf, min (1 / 2) (min (-2 - g 2 0) (g 2 1 - 2)),
    lt_min (by norm_num) (lt_min (by linarith) (by linarith)), fun δ hδ => ?_⟩
  obtain ⟨hδ1, hδ2, hδ3⟩ : δ < 1 / 2 ∧ δ < -2 - g 2 0 ∧ δ < g 2 1 - 2 := by
    simpa [lt_min_iff] using hδ.2
  have hgrow : T.GrowRoom v (1 / 4 : ℝ) := h.upright.growRoom (by norm_num)
  have hcol : ∀ {p : V}, productMap H p ∈ T.region → shadow p ∈ leafColumn → p ∈ slab := by
    rintro p hp ⟨⟨a, a'⟩, b⟩
    obtain ⟨q, hq, e⟩ := h.upright.column_subset _ hp (by
      rw [shadow_productMap, hplan ⟨a, by linarith⟩ (by linarith)]
      exact ⟨((shadow p).re, (shadow p).im),
        ⟨⟨by linarith, a'⟩, abs_le.1 b⟩, rfl⟩)
    rw [hslab hq] at e
    have := congrArg (productMap g) e
    rw [hd.productMap_inv_apply, hd.productMap_inv_apply] at this
    exact this ▸ hq
  obtain ⟨ψ, hψ, hs⟩ := h.surgery
  obtain ⟨τ₀, σ₀, ⟨-, hτ₀⟩, hgl, hout⟩ := id hψ
  have hcore : (⋃ i, coreCircle (τ₀ i))ᶜ = (⋃ i, T.halfEdgeImage i hairpin)ᶜ := by
    simp only [(hτ₀ _).2.1]
  set cores : Set V := productMap H ⁻¹' ⋃ i, T.halfEdgeImage i hairpin
  have hHd := contDiff_productMap hd.contDiff
  have hgd := contDiff_productMap hd.contDiff_inv
  let M : LeafModel :=
    { psi := productMap g ∘ ψ ∘ productMap H
      region := productMap H ⁻¹' T.region
      cores := cores
      C := planMap g '' C
      S := planMap g '' S
      F := hd.motion F
      lo := g 2 0
      hi := g 2 1
      δ := δ
      delta_mem := ⟨hδ.1, hδ1⟩
      lo_lt := by linarith
      lt_hi := by linarith
      isCompact_C := h.upright.isCompact.image hd.contDiff_planMap_inv.continuous
      subset_interior := by
        rw [← hd.image_interior_inv]
        intro w hw
        refine hd.mem_image_inv.2 (hin ?_)
        rcases hw with hw | ⟨⟨a, a'⟩, b⟩
        · exact .inl (hd.mem_image_inv.1 hw)
        · refine .inr ?_
          rw [hplan ⟨a, by linarith⟩ (by linarith)]
          exact ⟨(w.re, w.im), ⟨⟨by linarith, a'⟩, abs_le.1 b⟩, rfl⟩
      isClosed_region := (isClosed_region T).preimage hHd.continuous
      isClosed_cores :=
        (isClosed_iUnion_of_finite T.halfEdgeImage_hairpin_props.1).preimage hHd.continuous
      cores_subset := fun p hp => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        exact GraphClasper.halfEdgeImage_subset subset_union_left i hi
      region_subset := fun p hp => ⟨hd.mem_image_inv.2 (hreg hp).1, (hreg hp).2⟩
      column_subset := fun p hp => hcol hp
      cores_column := fun p hp hs' hp2 => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        have hps := hcol (GraphClasper.halfEdgeImage_subset subset_union_left i hi) hs'
        by_contra hn
        refine disjoint_left.1 (GraphClasper.disjoint_halfEdgeImage_growChart hgrow (B := {p})
          (by simpa using hp2) (disjoint_singleton_right.2 hn) i) hi ⟨p, rfl, ?_⟩
        rw [hgrow.growChart_eq hps, hslab hps]
      psi_eq := fun p hp => by
        show productMap g (ψ (productMap H p)) = p
        rw [hout _ hp, hd.productMap_inv_apply]
      contDiffOn_psi := by
        have h1 : ContDiffOn ℝ ∞ ψ (⋃ i, T.halfEdgeImage i hairpin)ᶜ := hcore ▸ fun y hy =>
          (contMDiffAt_iff_contDiffAt.1
            (hgl.contMDiffOn.contMDiffAt (hgl.isOpen_compl_core.mem_nhds hy))).contDiffWithinAt
        exact hgd.comp_contDiffOn (h1.comp hHd.contDiffOn fun p hp => hp)
      injOn_psi := fun p hp q hq e => by
        have e1 := congrArg (productMap H) e
        simp only [comp_apply, hd.productMap_apply_inv] at e1
        have := hgl.injOn (hcore.symm.subset hp) (hcore.symm.subset hq) e1
        simpa [hd.productMap_inv_apply] using congrArg (productMap g) this
      injective_fderiv_psi := fun p hp => by
        have hy : productMap H p ∈ (⋃ i, coreCircle (τ₀ i))ᶜ := hcore.symm.subset hp
        have hbij := bijective_differential (hgl.isLocalDiffeomorphAt hy) (by simp)
        rw [differential, mfderiv_eq_fderiv] at hbij
        have hinj : ∀ {a b : Fin 3 → ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (a i)) →
            (∀ i, ContDiff ℝ ∞ (b i)) → (∀ i x, b i (a i x) = x) →
            ∀ x, Injective (fderiv ℝ (productMap a) x) := fun {a b} ha hb hba x => by
          refine LeftInverse.injective (g := fderiv ℝ (productMap b) (productMap a x)) fun w => ?_
          have := congrArg (fun f => fderiv ℝ f x w)
            (show productMap b ∘ productMap a = id from
              funext fun q => productMap_productMap fun i => hba i _)
          simpa [fderiv_comp x ((contDiff_productMap hb).differentiable (by simp) _)
            ((contDiff_productMap ha).differentiable (by simp) _)] using this
        have hψd : DifferentiableAt ℝ ψ (productMap H p) :=
          (contMDiffAt_iff_contDiffAt.1 (hgl.contMDiffOn.contMDiffAt
            (hgl.isOpen_compl_core.mem_nhds hy))).differentiableAt (by simp)
        rw [fderiv_comp p (hgd.differentiable (by simp) _)
            (hψd.comp p (hHd.differentiable (by simp) p)),
          fderiv_comp p hψd (hHd.differentiable (by simp) p)]
        exact (hinj hd.contDiff_inv hd.contDiff hd.right_inv _).comp
          (hbij.1.comp (hinj hd.contDiff hd.contDiff_inv hd.left_inv p))
      supportedIn := fun z w hw => by
        rw [hd.motion_toFun, h.supportedIn z, hd.planMap_inv_apply]
        rintro ⟨hC, hr⟩
        refine hw ⟨hd.mem_image_inv.2 hC, fun hr' => hr ?_⟩
        obtain ⟨⟨a, a'⟩, b⟩ := hr'
        rw [hplan ⟨by linarith, by linarith⟩ (by linarith)]
        exact ⟨(w.re, w.im), ⟨⟨a, a'⟩, abs_le.1 b⟩, rfl⟩
      side_back := fun b hb => by
        rw [hd.motion_toFun, h.side_back _ ⟨b, hb, ?_⟩, hd.planMap_inv_apply]
        exact (hplan (w := ⟨0, b⟩) (by norm_num)
          (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)).symm
      others_back := fun w hw => by
        rw [hd.motion_toFun, h.others_back _ (hd.mem_image_inv.1 hw), hd.planMap_inv_apply]
      others_outside := disjoint_left.2 fun w hw hc => by
        have hw' := hd.mem_image_inv.1 hw
        rcases hc with ⟨⟨a, a'⟩, b⟩ | ⟨⟨a, a'⟩, b⟩
        · refine disjoint_left.1 h.others_outside hw' (.inl ?_)
          rw [hplan ⟨by linarith, by linarith⟩ (by linarith)]
          exact ⟨(w.re, w.im), ⟨⟨a, a'⟩, abs_le.1 b⟩, rfl⟩
        · have hre : (planMap H w).re = f 0 w.re := h0 ⟨a, by linarith⟩
          have := hsouth _ hw' (hre.symm ▸ ⟨(h.upright.strictMono 0).monotone (by linarith),
            (h.upright.strictMono 0).monotone a'⟩)
          rw [← h12 1 (by decide) (show |(3 : ℝ)| ≤ 39 / 10 by norm_num)] at this
          exact absurd b (not_le.2 ((hd.strictMono 1).lt_iff_lt.1 this))
      others_avoid := fun p hp hs' => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        have hin' := interior_subset
          (h.upright.region_subset (GraphClasper.halfEdgeImage_subset subset_union_left i hi))
        refine GraphClasper.notMem_halfEdgeImage_hairpin (h.isFor ∅ (empty_subset _) ∅
          (empty_subset _) K₀ (by simpa using hK)).1 i hi
          (hK.inter_slab.symm.subset ⟨?_, hin'.2⟩).1
        rw [shadow_productMap]
        exact hd.mem_image_inv.1 hs'
      surgery := fun P hP hSP K hKP hγ => by
        refine hd.exists_slabConj ?_ K hKP hγ
        have e : S ∪ planMap H '' P ∩ leafAxis f ∪ planMap H '' P ∩ leafSide f =
            planMap H '' P := by
          refine Subset.antisymm (union_subset (union_subset ?_ inter_subset_left)
            inter_subset_left) ?_
          · exact fun w hw => ⟨planMap g w, hSP (mem_image_of_mem _ hw), hd.planMap_apply_inv w⟩
          · rintro _ ⟨q, hq, rfl⟩
            rcases hP hq with (hm | ⟨hr, hi⟩) | ⟨hr, hi⟩
            · exact .inl (.inl (hd.mem_image_inv.1 hm))
            · refine .inl (.inr ⟨mem_image_of_mem _ hq, q.re, hr, ?_⟩)
              rw [hplan ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by norm_num [hi]), hi]
            · refine .inr ⟨mem_image_of_mem _ hq, q.im, hi, ?_⟩
              rw [hplan (by norm_num [hr]) (abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩),
                hr]
        rw [← e]
        exact hs _ inter_subset_right _ inter_subset_right }
  have hgc : T.growChart v δ = productMap H ∘ boxSqueeze δ := by
    funext p
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := ((boxSqueeze_props hδ.1).2.1 p).2
    exact hchart ⟨by linarith, by linarith⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨M, rfl, ⟨hd, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hgc, fun hgr => ?_,
    fun hgr {τ σ χ B} hχ hB hBi hB2 hBd hfix hτ => ?_⟩⟩
  · have hne : ∀ i : Fin T.numEdges × Bool,
        (GraphClasper.grow hgr).halfEdgeImage (i.1.castAdd 2, i.2) hairpin =
          T.halfEdgeImage i hairpin := fun i =>
      GraphClasper.halfEdgeImage_grow hgr
        (fun q hq => hairpinBox_subset_slab (hairpin_bounds hq).1) i
    have hnew : ∀ (j : Fin 2) (b : Bool),
        (GraphClasper.grow hgr).halfEdgeImage (Fin.natAdd _ j, b) hairpin =
          productMap H '' (boxSqueeze δ '' (starEdge j.succ '' oval b)) := fun j b => by
      rw [GraphClasper.halfEdgeImage_grow_new hgr, ← starEdge_image_oval, ← image_comp _ _ (_ '' _)]
      exact congrArg (· '' _) hgc
    ext x
    obtain ⟨y, rfl⟩ : ∃ y, productMap H y = x := ⟨_, hd.productMap_apply_inv x⟩
    have hinj : Injective (productMap H) := LeftInverse.injective hd.productMap_inv_apply
    rw [hinj.mem_set_image]
    constructor
    · intro hx
      obtain ⟨⟨e, b⟩, hx⟩ := mem_iUnion.1 hx
      change Fin (T.numEdges + 2) at e
      induction e using Fin.addCases with
      | left e => exact .inl (mem_iUnion.2 ⟨(e, b), hne (e, b) ▸ hx⟩)
      | right j =>
        rw [hnew, hinj.mem_set_image] at hx
        exact .inr (image_mono (fun q hq => mem_iUnion.2 ⟨(j, b), hq⟩) hx)
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨(i.1.castAdd 2, i.2), (hne i).symm ▸ hi⟩
      · rw [image_iUnion] at hx
        obtain ⟨⟨j, b⟩, hx⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨(Fin.natAdd _ j, b), hnew j b ▸ mem_image_of_mem _ hx⟩
  · obtain ⟨χ', hχ', hout', ht⟩ :=
      GraphClasper.exists_isTamingMap_grow hψ hgr hχ hB hBi hB2 hBd hfix hτ
    convert ht using 1
    funext x
    show productMap H (productMap g (ψ (productMap H
      (Function.extend (boxSqueeze δ) (boxSqueeze δ ∘ χ) id (productMap g x))))) = ψ (χ' x)
    rw [hd.productMap_apply_inv]
    congr 1
    have hbi : Injective (boxSqueeze δ) :=
      injOn_univ.1 ((boxSqueeze_props hδ.1).1 isOpen_univ).injOn
    by_cases hx : ∃ p, boxSqueeze δ p = productMap g x
    · obtain ⟨p, hp⟩ := hx
      have hxp : x = T.growChart v δ p := by
        rw [hgc, comp_apply, hp, hd.productMap_apply_inv]
      rw [← hp, hbi.extend_apply, hxp]
      exact ((hχ' p).trans (congrFun hgc (χ p))).symm
    · rw [extend_apply' _ _ _ hx, id, hd.productMap_apply_inv, hout' x]
      rintro ⟨p, -, e⟩
      exact hx ⟨p, by rw [← e, show T.growChart v M.δ p = _ from congrFun hgc p, comp_apply,
        hd.productMap_inv_apply]⟩

end Realises

end Canon.Clasper
