/-
The positive product over a disc less the centres, and the classes of its loops.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.EndLoops
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.PuncturedProduct
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold3.SeifertFibred.BundleMap
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Manifold3.SeifertInvariants.Proofs.Complement
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart.Defs

/-!
# The product over the disc

Over a chart less finitely many points a Seifert fibration is a product, and one of its two
directions is positive.  The class of a loop in a product is given by its two projections, so the
fibre is central, a loop over a point is a power of it, and a small loop round a centre is a
conjugate of a power of the lasso.

## Main results

* `NormalSurfaces.SeifertClass.exists_positive_product`: the positive product.
* `NormalSurfaces.SeifertClass.eq_zpow_fibre`: a loop over a point is a power of the fibre.
* `NormalSurfaces.SeifertClass.exists_conj_lasso_zpow`: a small loop round a centre.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Manifold3 FundamentalGroup
open scoped Manifold unitInterval
open Canon.AxisPunctures (complement base lasso)

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

variable {n : ℕ}

/-- A punctured disc of radius one half round a centre misses all centres. -/
theorem mem_complement_of_dist_lt (k : Fin n) {z : ℂ} (hz : z ≠ ((k : ℕ) : ℂ))
    (h : dist z ((k : ℕ) : ℂ) < 1 / 2) : z ∈ complement n := fun l hl => by
  rcases eq_or_ne l k with rfl | hlk
  · exact hz hl
  · have h1 : (1 : ℝ) ≤ dist z ((k : ℕ) : ℂ) := by
      rw [hl, dist_eq_norm, show ((l : ℕ) : ℂ) - ((k : ℕ) : ℂ) =
        (((l : ℕ) : ℤ) - (k : ℕ) : ℤ) by push_cast; ring, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2
        fun e : ((l : ℕ) : ℤ) = (k : ℕ) => hlk (Fin.ext (Int.ofNat_inj.1 e)))
    linarith

/-- A small loop round a centre of winding `d` is, carried to the base point, a conjugate of the
`d`-th power of the lasso. -/
theorem exists_conj_lasso_zpow (k : Fin n) (w : C(Circle, ℂ)) (hw : ∀ u, w u ≠ 0)
    (hwn : ∀ u, ‖w u‖ < 1 / 4) {d : ℤ}
    (hd : Circle.degree ⟨fun u => Jordan.dir (w u),
      Jordan.continuousOn_dir.comp_continuous w.continuous hw⟩ = d)
    (μ : C(Circle, complement n)) (hμ : ∀ u, (μ u : ℂ) = (k : ℕ) + w u) :
    ∃ g, RepresentsLoop (g * lasso n k ^ d * g⁻¹) μ := by
  set r : ℝ := 1 / (2 * ((n : ℝ) + 4)) with hr
  have hr0 : 0 < r := by positivity
  have hrn : r * ((n : ℝ) + 4) ≤ 1 := by
    rw [hr]; field_simp; norm_num
  have hr4 : r ≤ 1 / 4 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let μb : C(Circle, complement n) := ⟨fun u => ⟨(k : ℕ) + (r : ℂ) * u,
    mem_complement_of_dist_lt k (by simp [hr0.ne']) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
      linarith)⟩, by fun_prop⟩
  have hμb : ∀ t : ℝ, (μb (Circle.exp (2 * Real.pi * t))).1 =
      Canon.AxisPunctures.endPoint (some k) r t := fun t => by
    simp [μb, Canon.AxisPunctures.endPoint, Circle.coe_exp]
  set D : C(Circle, Circle) := ⟨fun u => Jordan.dir (w u),
    Jordan.continuousOn_dir.comp_continuous w.continuous hw⟩
  obtain ⟨F⟩ := Circle.homotopic_of_degree_eq (f := D)
    (g := ⟨fun u => u ^ d, continuous_zpow d⟩) (hd.trans (Circle.degree_zpow d).symm)
  have hρ : ∀ x : I × Circle, 0 < (1 - (x.1 : ℝ)) * ‖w x.2‖ + (x.1 : ℝ) * r ∧
      (1 - (x.1 : ℝ)) * ‖w x.2‖ + (x.1 : ℝ) * r ≤ 1 / 4 := fun x => by
    have h1 := norm_pos_iff.2 (hw x.2)
    have h2 := hwn x.2
    constructor
    · rcases eq_or_lt_of_le x.1.2.1 with h | h
      · rw [← h]; simpa using h1
      · nlinarith [x.1.2.2]
    · nlinarith [x.1.2.1, x.1.2.2]
  have hmem : ∀ x : I × Circle, ((k : ℕ) : ℂ) +
      ((((1 - (x.1 : ℝ)) * ‖w x.2‖ + (x.1 : ℝ) * r : ℝ) : ℂ)) * (F x : ℂ) ∈ complement n :=
    fun x => by
      refine mem_complement_of_dist_lt k (fun h => ?_) ?_
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ x).1.ne') (Circle.coe_ne_zero _)
          (add_eq_left.1 h)
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hρ x).1.le]
        linarith [(hρ x).2]
  have hom : μ.Homotopic (μb.comp (Circle.zpowMap d)) := ⟨{
    toFun := fun x => ⟨_, hmem x⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => Subtype.ext (by
      simp [hμ, D, Jordan.norm_mul_dir (hw u)])
    map_one_left := fun u => Subtype.ext (by simp [μb, Circle.zpowMap]) }⟩
  have : PathConnectedSpace (complement n) := pathConnectedSpace_complement n
  let c : Path (μb.comp (Circle.zpowMap d) 1) (base n) := PathConnectedSpace.somePath _ _
  obtain ⟨g, hg⟩ := exists_transport_endCircle_zpow_eq_conj (some k) hr0 hrn μb hμb d c
    (circleClass (ContinuousMap.id Circle))
  refine ⟨g, RepresentsLoop.of_homotopic ?_ hom.symm⟩
  rw [Circle.fundamentalGroupEquiv_circleClass_id, toAdd_ofAdd, mul_one] at hg
  rw [show lasso n k = Canon.AxisPunctures.endWord (some k) from rfl, ← hg,
    representsLoop_mulEquivOfPath_iff]
  exact representsLoop_circleClass _

section Product

variable {X : Type u} [TopologicalSpace X] (e : X ≃ₜ complement n × Circle)

/-- The projection to the base. -/
def baseCoord : C(X, complement n) := ⟨fun x => (e x).1, continuous_fst.comp e.continuous⟩

/-- The coordinate along the fibres. -/
def fibreCoord : C(X, Circle) := ⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩

/-- The two projections determine a class of the product. -/
theorem eq_of_map_eq {x : X} {a b : FundamentalGroup X x}
    (h₁ : map (baseCoord e) x a = map (baseCoord e) x b)
    (h₂ : map (fibreCoord e) x a = map (fibreCoord e) x b) : a = b := by
  let f : C(X, complement n × Circle) := ⟨e, e.continuous⟩
  refine (map_homeomorph_bijective e x).1 ?_
  refine (prodMulEquiv (e x).1 (e x).2).injective (Prod.ext ?_ ?_)
  · exact ((map_comp_apply ContinuousMap.fst f x a).symm.trans h₁).trans
      (map_comp_apply ContinuousMap.fst f x b)
  · exact ((map_comp_apply ContinuousMap.snd f x a).symm.trans h₂).trans
      (map_comp_apply ContinuousMap.snd f x b)

/-- A class that represents a loop over one point goes to one in the base. -/
theorem map_baseCoord_eq_one {x : X} {g : FundamentalGroup X x} {μ : C(Circle, X)}
    (h : RepresentsLoop g μ) {z : complement n} (hz : ∀ u, (e (μ u)).1 = z) :
    map (baseCoord e) x g = 1 :=
  (h.map (baseCoord e)).eq_one_iff_nullhomotopic.2 ⟨z, by
    rw [show (baseCoord e).comp μ = ContinuousMap.const _ z from ContinuousMap.ext hz]⟩

/-- A class that represents a loop over one point is central. -/
theorem commute_of_representsLoop {x : X} {g : FundamentalGroup X x} {μ : C(Circle, X)}
    (h : RepresentsLoop g μ) {z : complement n} (hz : ∀ u, (e (μ u)).1 = z)
    (c : FundamentalGroup X x) : Commute g c := by
  refine eq_of_map_eq e ?_ ?_
  · rw [map_mul, map_mul, map_baseCoord_eq_one e h hz, one_mul, mul_one]
  · refine (Circle.fundamentalGroupEquiv _).injective ?_
    rw [map_mul, map_mul, map_mul, map_mul, mul_comm]

/-- **A loop over a point is a power of the fibre.** -/
theorem eq_zpow_fibre {x : X} {g h : FundamentalGroup X x} {μ ν : C(Circle, X)}
    (hg : RepresentsLoop g μ) (hh : RepresentsLoop h ν) {z z' : complement n}
    (hz : ∀ u, (e (μ u)).1 = z) (hz' : ∀ u, (e (ν u)).1 = z') {m : ℤ}
    (hν : Circle.degree ((fibreCoord e).comp ν) = -1)
    (hμ : Circle.degree ((fibreCoord e).comp μ) = m) : g = h ^ (-m) := by
  refine eq_of_map_eq e ?_ ?_
  · rw [map_zpow, map_baseCoord_eq_one e hg hz, map_baseCoord_eq_one e hh hz', one_zpow]
  · refine (Circle.fundamentalGroupEquiv _).injective ?_
    rw [map_zpow, map_zpow, (Circle.representsLoop_iff _ _).1 (hg.map (fibreCoord e)),
      (Circle.representsLoop_iff _ _).1 (hh.map (fibreCoord e)), hμ, hν, ← ofAdd_zsmul,
      smul_eq_mul, mul_neg_one, neg_neg]

/-- The product read on the plane times the circle. -/
def planeProduct {M : Type u} [TopologicalSpace M] {U : Set M}
    (e : U ≃ₜ complement n × Circle) (a : ℂ × Circle) : M :=
  open Classical in if h : a.1 ∈ complement n then (e.symm (⟨a.1, h⟩, a.2) : M)
    else (e.symm (base n, a.2) : M)

/-- The product read on the plane, over a point off the centres. -/
theorem planeProduct_eq {M : Type u} [TopologicalSpace M] {U : Set M}
    (e : U ≃ₜ complement n × Circle) (z : complement n) (v : Circle) :
    planeProduct e (z, v) = (e.symm (z, v) : M) := by
  simp [planeProduct]

/-- The product read on the plane is continuous off the centres. -/
theorem continuousOn_planeProduct {M : Type u} [TopologicalSpace M] {U : Set M}
    (e : U ≃ₜ complement n × Circle) :
    ContinuousOn (planeProduct e) (complement n ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : domRestrict (complement n ×ˢ univ) (planeProduct e) =
      fun a : ↥(complement n ×ˢ (univ : Set Circle)) =>
        (e.symm (⟨a.1.1, a.2.1⟩, a.1.2) : M) := funext fun a =>
    planeProduct_eq e ⟨a.1.1, a.2.1⟩ a.1.2
  rw [h]
  exact continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))

/-- The product read on the plane is injective off the centres. -/
theorem injOn_planeProduct {M : Type u} [TopologicalSpace M] {U : Set M}
    (e : U ≃ₜ complement n × Circle) : InjOn (planeProduct e) (complement n ×ˢ univ) := by
  rintro ⟨z, v⟩ ⟨hz, -⟩ ⟨z', v'⟩ ⟨hz', -⟩ h
  rw [planeProduct_eq e ⟨z, hz⟩ v, planeProduct_eq e ⟨z', hz'⟩ v'] at h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (e.symm.injective (Subtype.ext h))
  exact Prod.ext (congrArg Subtype.val h1) rfl

end Product

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {S : SeifertFibration M} {J : ℂ → Quotient S.fibres}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- A product over the chart turns round when the circle does. -/
theorem planeProduct_trans_inv {U : Set M} (e : U ≃ₜ complement n × Circle) (a : ℂ × Circle) :
    planeProduct (e.trans ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle))) a =
      planeProduct e (invTorus a) := by
  show planeProduct _ (a.1, a.2) = planeProduct e (a.1, a.2⁻¹)
  unfold planeProduct
  dsimp only
  split_ifs <;> rfl

/-- **The positive product over a chart less the centres.** -/
theorem exists_positive_product [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    (hJ : IsOpenEmbedding J) (hreg : J '' complement n ⊆ S.regularPart) :
    ∃ e : ↥(discSpace S J n) ≃ₜ complement n × Circle,
      (∀ x : ↥(discSpace S J n), S.fibreMk (x : M) = J (e x).1) ∧
      ∀ a : ℂ × Circle, a.1 ∈ complement n → IsPositiveAt o (planeProduct e) a := by
  classical
  let f : complement n → Quotient S.fibres := fun z => J z
  have hf : IsOpenEmbedding f :=
    hJ.comp Canon.AxisPunctures.isOpen_complement.isOpenEmbedding_subtypeVal
  have hfr : range f = J '' complement n := (image_eq_range _ _).symm
  obtain ⟨Φ, Ψ, h⟩ := S.exists_product_compl_nat o n hf (hfr ▸ hreg)
  let P : ↥(discSpace S J n) → complement n := fun x =>
    hf.isEmbedding.toHomeomorph.symm ⟨S.fibreMk (x : M), hfr.superset x.2⟩
  have hPc : Continuous P := hf.isEmbedding.toHomeomorph.symm.continuous.comp
    ((S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _)
  have hfP : ∀ x : ↥(discSpace S J n), S.fibreMk (x : M) = f (P x) := fun x =>
    (congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨S.fibreMk (x : M), hfr.superset x.2⟩)).symm
  have hΨ : ∀ z : complement n × Circle, Ψ z ∈ discSpace S J n := fun z =>
    ⟨z.1, z.1.2, (h.proj_param z.1 (mem_univ _) z.2).symm⟩
  let e₀ : ↥(discSpace S J n) ≃ₜ complement n × Circle :=
    { toFun := fun x => (P x, Φ (x.1, P x))
      invFun := fun z => ⟨Ψ z, hΨ z⟩
      left_inv := fun x => Subtype.ext (h.param_coord x.1 (P x) (mem_univ _) (hfP x))
      right_inv := fun z => by
        have h1 : P ⟨Ψ z, hΨ z⟩ = z.1 :=
          hf.injective ((hfP _).symm.trans (h.proj_param z.1 (mem_univ _) z.2))
        refine Prod.ext h1 ?_
        show Φ (Ψ z, P _) = z.2
        rw [h1]
        exact h.coord_param z.1 (mem_univ _) z.2
      continuous_toFun := hPc.prodMk (h.continuousOn_coord.comp_continuous
        (continuous_subtype_val.prodMk hPc) fun x => ⟨mem_univ _, hfP x⟩)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        rw [← continuousOn_univ, ← univ_prod_univ]
        exact h.continuousOn_param }
  have hW : IsOpen (complement n ×ˢ (univ : Set Circle)) :=
    Canon.AxisPunctures.isOpen_complement.prod isOpen_univ
  have := pathConnectedSpace_complement n
  have hpre : IsPreconnected (complement n ×ˢ (univ : Set Circle)) :=
    (isPathConnected_iff_pathConnectedSpace.2 this).isConnected.isPreconnected.prod
      isPreconnected_univ
  have hconst : ∀ (o : Manifold.Orientation (𝓡 3) M) (a b : ℂ × Circle),
      a.1 ∈ complement n → b.1 ∈ complement n →
      (IsPositiveAt o (planeProduct e₀) a ↔ IsPositiveAt o (planeProduct e₀) b) :=
    fun o a b ha hb => isPositiveAt_iff_of_isPreconnected hW (continuousOn_planeProduct e₀)
      (injOn_planeProduct e₀) hpre Subset.rfl ⟨ha, mem_univ _⟩ ⟨hb, mem_univ _⟩
  rcases em (IsPositiveAt o (planeProduct e₀) ((base n : ℂ), 1)) with hp | hp
  · exact ⟨e₀, hfP, fun a ha => (hconst o _ _ (base n).2 ha).1 hp⟩
  · refine ⟨e₀.trans ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle)), hfP,
      fun a ha => ?_⟩
    have h1 := isPositiveAt_neg_iff_inv.1 ((hconst (-o) _ (invTorus a) (base n).2 ha).1
      ((isPositiveAt_neg_iff_not hW (continuousOn_planeProduct e₀) (injOn_planeProduct e₀)
        ⟨(base n).2, mem_univ _⟩).2 hp))
    rw [show planeProduct (e₀.trans ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle))) =
      planeProduct e₀ ∘ invTorus from funext (planeProduct_trans_inv e₀)]
    simpa [invTorus] using h1

end NormalSurfaces.SeifertClass
