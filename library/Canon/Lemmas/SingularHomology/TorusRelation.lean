/-
The relation between the boundary tori of disjoint tubes in Euclidean 3-space.
-/
import Canon.Lemmas.SingularHomology.ComplementPeripheralSpan
import Canon.Lemmas.SingularHomology.TorusClass
import Canon.Lemmas.SingularHomology.TorusTwoCyclic
import Mathlib.Topology.Homotopy.Contractible

/-!
# The boundary tori of a system of tubes bound

Let `g i` be disjoint open tubes in `ℝ³` that all have local degree one at a point of the core.
The boundary tori carry the second homology of the complement of the cores, and the projections
from the points of the cores show that a large sphere is, up to one common sign, the sum of the
tori. So the tori sum to zero in every space in which the large spheres die, as they do in the
complement in the 3-sphere.

## Main results

* `SingularHomology.surjective_map_smallSphere`: a small sphere carries the second homology of a
  solid torus without a point.
* `SingularHomology.sum_map_torus_eq_zero`: the relation.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace SingularHomology

/-- The small sphere around `(1, 0)` in the open solid torus. -/
def smallSphere {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ↥({((1 : Circle), (0 : ℂ))}ᶜ : Set (Circle × ℂ))) :=
  ⟨fun u => ⟨(Circle.exp (r * u.1 0), r • Complex.equivRealProdCLM.symm (u.1 1, u.1 2)),
    fun h => by
      obtain ⟨h0, h12⟩ := Prod.mk.inj (mem_singleton_iff.1 h)
      rw [smul_eq_zero, or_iff_right hr.ne', map_eq_zero_iff _ (ContinuousLinearEquiv.injective _),
        Prod.mk_eq_zero] at h12
      have hu := EuclideanSpace.norm_sq_eq u.1
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, h12.1, h12.2] at hu
      simp only [one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.norm_eq_abs, sq_abs] at hu
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h0.trans Circle.exp_zero.symm)
      rw [zero_add] at hk
      have hk2 : r ^ 2 = (k : ℝ) ^ 2 * (2 * Real.pi) ^ 2 := by
        rw [← mul_pow, ← hk, mul_pow, ← hu, mul_one]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hr.ne'] at hk2
      · have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast (Int.one_le_abs hk0).trans (by rw [← sq_abs]; nlinarith [Int.one_le_abs hk0])
        nlinarith [Real.pi_pos]⟩,
    by fun_prop⟩

/-- The small sphere carries the second homology of the solid torus without the point. -/
theorem surjective_map_smallSphere {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (smallSphere hr hr'))).hom := by
  let x₀ : Circle × ℂ := (1, 0)
  let chart : C(↥(ball (0 : EuclideanSpace ℝ (Fin 3)) Real.pi), Circle × ℂ) :=
    ⟨fun x => (Circle.exp (x.1 0), Complex.equivRealProdCLM.symm (x.1 1, x.1 2)), by fun_prop⟩
  have hchart : IsOpenEmbedding chart := by
    let L : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℂ :=
      { toFun := fun x => (x 0, Complex.equivRealProdCLM.symm (x 1, x 2))
        invFun := fun q => !₂[q.1, q.2.re, q.2.im]
        left_inv := fun x => by
          ext i
          fin_cases i <;> simp
        right_inv := fun q => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine .of_continuous_injective_isOpenMap chart.continuous ?_
      (((Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id).comp L.isOpenMap).comp
        isOpen_ball.isOpenMap_subtype_val)
    intro x y h
    obtain ⟨h0, h12⟩ := Prod.mk.inj h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h0
    have hx : |x.1 0| < Real.pi :=
      (PiLp.norm_apply_le x.1 0).trans_lt (mem_ball_zero_iff.1 x.2)
    have hy : |y.1 0| < Real.pi :=
      (PiLp.norm_apply_le y.1 0).trans_lt (mem_ball_zero_iff.1 y.2)
    rw [abs_lt] at hx hy
    have h1 : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < k by nlinarith [Real.pi_pos])
    have h2 : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
    obtain rfl : k = 0 := by omega
    apply Subtype.ext
    apply L.injective
    refine Prod.ext ?_ h12
    change x.1 0 = y.1 0
    simpa using hk
  have hx₀ : x₀ ∈ range chart :=
    ⟨⟨0, mem_ball_self Real.pi_pos⟩, Prod.ext Circle.exp_zero (map_zero Complex.equivRealProdCLM.symm)⟩
  have hH2 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × ℂ))) := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ℂ
    have := subsingleton_singularHomology_circle (n := 2) le_rfl
    exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr e).trans
        (Homeomorph.prodPUnit Circle).toHomotopyEquiv)).toEquiv.subsingleton
  have hsub : range chart \ {x₀} ⊆ (⋃ _ : Unit, ({x₀} : Set (Circle × ℂ)))ᶜ := by
    rw [iUnion_const]
    exact fun y hy => hy.2
  have key := iSup_range_subspaceHomologyIncl_sdiff_eq_top (fun _ : Unit => ({x₀} : Set _))
    (fun _ => range chart) (fun _ => isClosed_singleton) (fun _ => hchart.isOpen_range)
    (fun _ => singleton_subset_iff.2 hx₀) (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun _ => hsub) 2
  rw [iSup_const] at key
  let c : C(↥(range chart \ {x₀}), ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) Real.pi)) :=
    ⟨fun y => hchart.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩,
      hchart.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hc : ∀ y, chart (c y) = y.1 := fun y =>
    congrArg Subtype.val (hchart.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hc0 : ∀ y, (c y).1 ≠ 0 := fun y h0 => y.2.2 (by
    rw [mem_singleton_iff, ← hc y]
    exact Prod.ext (by simp [chart, h0, x₀]) (by simp [chart, h0, x₀]))
  let p : C(↥(range chart \ {x₀}), sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun y => ⟨‖(c y).1‖⁻¹ • (c y).1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hc0 y))])⟩,
      ((Continuous.inv₀ (by fun_prop) fun y => norm_ne_zero_iff.2 (hc0 y)).smul
        (by fun_prop)).subtype_mk _⟩
  let rad : I × ↥(range chart \ {x₀}) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) + q.1 * (r * ‖(c q.2).1‖⁻¹)
  have hrad : ∀ q, 0 < rad q ∧ rad q * ‖(c q.2).1‖ < Real.pi := fun q => by
    have hpos := norm_pos_iff.2 (hc0 q.2)
    have hlt := mem_ball_zero_iff.1 (c q.2).2
    have hinv := mul_pos hr (inv_pos.2 hpos)
    constructor
    · rcases q.1.2.2.lt_or_eq with ht | ht
      · nlinarith [q.1.2.1]
      · simp only [rad]
        rw [ht]
        linarith
    · simp only [rad]
      rw [add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      rcases q.1.2.2.lt_or_eq with ht | ht
      · nlinarith [q.1.2.1]
      · rw [ht]
        linarith
  let P : C(I × ↥(range chart \ {x₀}), ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) Real.pi)) :=
    ⟨fun q => ⟨rad q • (c q.2).1, mem_ball_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (hrad q).1.le]
        exact (hrad q).2)⟩,
      (Continuous.smul ((continuous_const.sub (by fun_prop)).add
        ((show Continuous fun q : I × ↥(range chart \ {x₀}) => (q.1 : ℝ) by fun_prop).mul
          (continuous_const.mul ((show Continuous fun q : I × ↥(range chart \ {x₀}) =>
            ‖(c q.2).1‖ by fun_prop).inv₀ fun q => norm_ne_zero_iff.2 (hc0 q.2)))))
        (by fun_prop)).subtype_mk _⟩
  have hP : ∀ q, chart (P q) ∈ (⋃ _ : Unit, ({x₀} : Set (Circle × ℂ)))ᶜ := fun q => by
    rw [iUnion_const]
    intro h
    have h0 : P q = ⟨0, mem_ball_self Real.pi_pos⟩ := hchart.injective ((mem_singleton_iff.1 h).trans
      (Prod.ext Circle.exp_zero (map_zero Complex.equivRealProdCLM.symm)).symm)
    exact smul_ne_zero (hrad q).1.ne' (hc0 q.2) (congrArg Subtype.val h0)
  let W : C(↥({x₀}ᶜ : Set (Circle × ℂ)), ↥(⋃ _ : Unit, ({x₀} : Set (Circle × ℂ)))ᶜ) :=
    ⟨fun y => ⟨y.1, fun hy => (mem_iUnion.1 hy).elim fun _ hy => y.2 hy⟩,
      continuous_subtype_val.subtype_mk _⟩
  let W' : C(↥(⋃ _ : Unit, ({x₀} : Set (Circle × ℂ)))ᶜ, ↥({x₀}ᶜ : Set (Circle × ℂ))) :=
    ⟨fun y => ⟨y.1, fun hy => y.2 (mem_iUnion.2 ⟨(), hy⟩)⟩, continuous_subtype_val.subtype_mk _⟩
  have hhom : (restrictPair (ContinuousMap.id (Circle × ℂ)) hsub).Homotopic
      (W.comp ((smallSphere hr hr').comp p)) := by
    refine ⟨⟨⟨fun q => ⟨chart (P q), hP q⟩, (chart.continuous.comp P.continuous).subtype_mk _⟩,
      fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩⟩
    · change chart (P (0, y)) = y.1
      rw [show P (0, y) = c y from Subtype.ext (by simp [P, rad])]
      exact hc y
    · refine Prod.ext ?_ ?_
      · simp [chart, P, rad, W, p, smallSphere, mul_assoc]
      · simp [chart, P, rad, W, p, smallSphere, ← map_smul, mul_assoc]
  have hmap : subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) hsub 2 =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (W.comp ((smallSphere hr hr').comp p)))).hom :=
    congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (f := TopCat.ofHom (restrictPair (ContinuousMap.id _) hsub))
      (g := TopCat.ofHom (W.comp ((smallSphere hr hr').comp p))) hhom)
  intro z
  obtain ⟨a, ha⟩ := (key ▸ Submodule.mem_top : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom W)).hom z ∈ LinearMap.range
      (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) hsub 2))
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom p)).hom a, singularHomology_map_injective_of_leftInverse 2 W W'
      (fun y => rfl) (Eq.trans ?_ ha)⟩
  rw [hmap]
  simp only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **The tori bound.** Disjoint open tubes in `ℝ³` of local degree one at a point of the core
have boundary tori whose sum dies wherever the large spheres die. -/
theorem sum_map_torus_eq_zero {ι : Type} [Fintype ι] (g : ι → C(Circle × ℂ, EuclideanSpace ℝ (Fin 3)))
    (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise (Function.onFun Disjoint fun i => range (g i)))
    (hdeg : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}),
        (∀ u, (F u : EuclideanSpace ℝ (Fin 3)) =
          g i (Circle.exp (r * u.1 0), r • Complex.equivRealProdCLM.symm (u.1 1, u.1 2)) -
            g i (1, 0)) ∧
        F.Homotopic ⟨fun u => ⟨u.1, ne_zero_of_mem_unit_sphere u⟩,
          continuous_subtype_val.subtype_mk _⟩)
    {X : Type} [TopologicalSpace X]
    (j : C(↥(⋃ i, g i '' {p | p.2 = 0})ᶜ, X))
    (T : ι → C(Circle × Circle, ↥(⋃ i, g i '' {p | p.2 = 0})ᶜ))
    (hT : ∀ i p, (T i p : EuclideanSpace ℝ (Fin 3)) = g i (p.1, (p.2 : ℂ)))
    (hout : ∀ᶠ R : ℝ in atTop, ∀ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ↥(⋃ i, g i '' {p | p.2 = 0})ᶜ), (∀ u, (F u).1 = R • u.1) → (j.comp F).Nullhomotopic)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))) :
    ∑ i, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (j.comp (T i)))).hom e = 0 := by
  classical
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hcomp : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (a : C(B, C)) (b : C(A, B)) (z : H.obj (TopCat.of A)),
      (H.map (TopCat.ofHom (a.comp b))).hom z =
        (H.map (TopCat.ofHom a)).hom ((H.map (TopCat.ofHom b)).hom z) := by
    intro A B C _ _ _ a b z
    rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hhtpy : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a b : C(A, B)},
      a.Homotopic b → ∀ z, (H.map (TopCat.ofHom a)).hom z = (H.map (TopCat.ofHom b)).hom z :=
    fun {A B} _ _ {a b} h z => congrArg (fun k => k.hom z)
      (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (f := TopCat.ofHom a) (g := TopCat.ofHom b) h)
  let K : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i => g i '' {p | p.2 = 0}
  have hK : ∀ i, IsCompact (K i) := fun i => by
    rw [show K i = range fun z : Circle => g i (z, 0) from Set.ext fun y =>
      ⟨fun ⟨p, hp, hy⟩ => ⟨p.1, (congrArg (g i) (show (p.1, (0 : ℂ)) = p from Prod.ext rfl (Eq.symm hp))).trans hy⟩,
        fun ⟨z, hy⟩ => ⟨(z, 0), rfl, hy⟩⟩]
    exact isCompact_range ((g i).continuous.comp (by fun_prop))
  have hKV : ∀ i, K i ⊆ range (g i) := fun i => image_subset_range _ _
  -- the tori carry the second homology
  have hsub : ∀ i, range (g i) \ K i ⊆ (⋃ k, K k)ᶜ := by
    rintro i y ⟨hy, hyi⟩ hU
    obtain ⟨k, hk⟩ := mem_iUnion.1 hU
    by_cases hki : k = i
    · exact hyi (hki ▸ hk)
    · exact Set.disjoint_left.1 (hd hki) (hKV k hk) hy
  have : Subsingleton (H.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) :=
    subsingleton_singularHomology_of_contractibleSpace _ two_ne_zero _
  have hspan : ⨆ i, LinearMap.range (H.map (TopCat.ofHom (T i))).hom = ⊤ := by
    have key := iSup_range_subspaceHomologyIncl_sdiff_eq_top K (fun i => range (g i))
      (fun i => (hK i).isClosed) (fun i => (hg i).isOpen_range) hKV hd hsub 2
    refine eq_top_iff.2 (key.ge.trans (iSup_mono fun i => ?_))
    let c : C(↥(range (g i) \ K i), Circle × ℂ) :=
      ⟨fun y => (hg i).isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩,
        (hg i).isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)⟩
    have hc : ∀ y, g i (c y) = y.1 := fun y =>
      congrArg Subtype.val ((hg i).isEmbedding.toHomeomorph.apply_symm_apply _)
    have hc0 : ∀ y, (c y).2 ≠ 0 := fun y h0 => y.2.2 ⟨c y, h0, hc y⟩
    let r : C(↥(range (g i) \ K i), Circle × Circle) :=
      ⟨fun y => ((c y).1, ⟨(c y).2 / (‖(c y).2‖ : ℂ),
          mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 (hc0 y)])⟩),
        Continuous.prodMk (by fun_prop) ((Continuous.div (by fun_prop) (by fun_prop) fun y => by
          simpa using hc0 y).subtype_mk _)⟩
    let rad : I × ↥(range (g i) \ K i) → ℝ := fun q =>
      (1 - (q.1 : ℝ)) + q.1 * ‖(c q.2).2‖⁻¹
    have hrad : ∀ q, 0 < rad q := fun q => by
      have := inv_pos.2 (norm_pos_iff.2 (hc0 q.2))
      rcases q.1.2.2.lt_or_eq with ht | ht
      · nlinarith [q.1.2.1]
      · simp only [rad]
        rw [ht]
        linarith
    have hP : ∀ q, g i ((c q.2).1, rad q • (c q.2).2) ∈ (⋃ k, K k)ᶜ := fun q => by
      refine hsub i ⟨mem_range_self _, ?_⟩
      rintro ⟨p, hp, hpq⟩
      rw [(hg i).injective hpq] at hp
      exact smul_ne_zero (hrad q).ne' (hc0 q.2) hp
    have hhom : (restrictPair (ContinuousMap.id (EuclideanSpace ℝ (Fin 3))) (hsub i)).Homotopic
        ((T i).comp r) := by
      refine ⟨⟨⟨fun q => ⟨_, hP q⟩, ((g i).continuous.comp (Continuous.prodMk (by fun_prop)
        ((((continuous_const.sub (by fun_prop)).add
          ((show Continuous fun q : I × ↥(range (g i) \ K i) => (q.1 : ℝ) by fun_prop).mul
            ((show Continuous fun q : I × ↥(range (g i) \ K i) => ‖(c q.2).2‖ by fun_prop).inv₀
              fun q => norm_ne_zero_iff.2 (hc0 q.2))))).smul (by fun_prop)))).subtype_mk _⟩,
        fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩⟩
      · change g i ((c y).1, rad (0, y) • (c y).2) = y.1
        rw [show rad (0, y) = 1 by simp [rad], one_smul]
        exact hc y
      · change g i ((c y).1, rad (1, y) • (c y).2) = (T i (r y)).1
        rw [hT]
        congr 1
        exact Prod.ext rfl (by simp [rad, r, div_eq_inv_mul])
    have hmap : subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (hsub i) 2 =
        (H.map (TopCat.ofHom ((T i).comp r))).hom :=
      congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (f := TopCat.ofHom (restrictPair (ContinuousMap.id _) (hsub i)))
        (g := TopCat.ofHom ((T i).comp r)) hhom)
    rw [hmap, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  -- generators
  obtain ⟨e₀, he₀⟩ := exists_generator_homologyTwo_torus
  obtain ⟨ψ⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero
  let φ := ψ.trans ULift.moduleEquiv
  -- common small radius
  obtain ⟨r, hr, hrpi, hrdeg⟩ : ∃ r : ℝ, 0 < r ∧ r < Real.pi ∧ ∀ i,
      ∃ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}),
        (∀ u, (F u : EuclideanSpace ℝ (Fin 3)) =
          g i (Circle.exp (r * u.1 0), r • Complex.equivRealProdCLM.symm (u.1 1, u.1 2)) -
            g i (1, 0)) ∧
        F.Homotopic ⟨fun u => ⟨u.1, ne_zero_of_mem_unit_sphere u⟩,
          continuous_subtype_val.subtype_mk _⟩ := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < Real.pi :=
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)
    obtain ⟨r, ⟨hr, hrpi⟩, hrdeg⟩ :=
      (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))).and h1).and
        (eventually_all.2 hdeg)).exists
    exact ⟨r, hr, hrpi, hrdeg⟩
  let τ : C(Circle × Circle, ↥({((1 : Circle), (0 : ℂ))}ᶜ : Set (Circle × ℂ))) :=
    ⟨fun p => ⟨(p.1, (p.2 : ℂ)), fun h =>
      Circle.coe_ne_zero p.2 (congrArg Prod.snd (mem_singleton_iff.1 h))⟩, by fun_prop⟩
  obtain ⟨s, hs⟩ := surjective_map_smallSphere hr hrpi ((H.map (TopCat.ofHom τ)).hom e₀)
  -- projections from the points of the cores
  have ha : ∀ i, g i (1, 0) ∈ ⋃ k, K k := fun i => mem_iUnion.2 ⟨i, (1, 0), rfl, rfl⟩
  let J : ∀ i, C(↥(⋃ k, K k)ᶜ, {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) := fun i =>
    ⟨fun y => ⟨y.1 - g i (1, 0), sub_ne_zero.2 fun h => y.2 (by rw [h]; exact ha i)⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  let incl : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) :=
    ⟨fun u => ⟨u.1, ne_zero_of_mem_unit_sphere u⟩, continuous_subtype_val.subtype_mk _⟩
  have hself : ∀ i, (H.map (TopCat.ofHom (J i))).hom ((H.map (TopCat.ofHom (T i))).hom e₀) =
      (H.map (TopCat.ofHom incl)).hom s := by
    intro i
    obtain ⟨F, hF, hFh⟩ := hrdeg i
    let G : C(↥({((1 : Circle), (0 : ℂ))}ᶜ : Set (Circle × ℂ)),
        {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) :=
      ⟨fun y => ⟨g i y.1 - g i (1, 0), sub_ne_zero.2 fun h => y.2 ((hg i).injective h)⟩,
        (((g i).continuous.comp continuous_subtype_val).sub continuous_const).subtype_mk _⟩
    have e1 : (J i).comp (T i) = G.comp τ := ContinuousMap.ext fun p => Subtype.ext (by
      change (T i p).1 - _ = g i (p.1, (p.2 : ℂ)) - _
      rw [hT])
    have e2 : G.comp (smallSphere hr hrpi) = F := ContinuousMap.ext fun u => Subtype.ext (hF u).symm
    rw [← hcomp, e1, hcomp, ← hs, ← hcomp, e2]
    exact hhtpy hFh s
  have hother : ∀ i k, k ≠ i →
      (H.map (TopCat.ofHom (J i))).hom ((H.map (TopCat.ofHom (T k))).hom e₀) = 0 := by
    intro i k hki
    let G : C(Circle × ℂ, {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) :=
      ⟨fun y => ⟨g k y - g i (1, 0), sub_ne_zero.2 fun h =>
        Set.disjoint_left.1 (hd hki) (mem_range_self y) (h ▸ mem_range_self _)⟩,
        ((g k).continuous.sub continuous_const).subtype_mk _⟩
    let ν : C(Circle × Circle, Circle × ℂ) := ⟨fun p => (p.1, (p.2 : ℂ)), by fun_prop⟩
    have e1 : (J i).comp (T k) = G.comp ν := ContinuousMap.ext fun p => Subtype.ext (by
      change (T k p).1 - _ = g k (p.1, (p.2 : ℂ)) - _
      rw [hT])
    have : Subsingleton (H.obj (TopCat.of (Circle × ℂ))) := by
      obtain ⟨w⟩ := ContractibleSpace.hequiv_unit ℂ
      have := subsingleton_singularHomology_circle (n := 2) le_rfl
      exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr w).trans
          (Homeomorph.prodPUnit Circle).toHomotopyEquiv)).toEquiv.subsingleton
    rw [← hcomp, e1, hcomp, Subsingleton.elim ((H.map (TopCat.ofHom ν)).hom e₀) 0, map_zero]
  -- a large sphere
  obtain ⟨B, hB⟩ := (isCompact_iUnion hK).isBounded.subset_closedBall 0
  obtain ⟨R, hR, hR1, hnull⟩ : ∃ R, B < R ∧ 1 ≤ R ∧ ∀ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ↥(⋃ i, K i)ᶜ), (∀ u, (F u).1 = R • u.1) → (j.comp F).Nullhomotopic := by
    obtain ⟨R, ⟨hR, hR1⟩, hn⟩ :=
      ((eventually_gt_atTop B).and (eventually_ge_atTop 1) |>.and hout).exists
    exact ⟨R, hR, hR1, hn⟩
  let S : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ↥(⋃ i, K i)ᶜ) :=
    ⟨fun u => ⟨R • u.1, fun h => by
      have := mem_closedBall_zero_iff.1 (hB h)
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)] at this
      linarith⟩, (by fun_prop : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        R • u.1).subtype_mk _⟩
  have hbig : ∀ i, ((J i).comp S).Homotopic incl := by
    intro i
    have hai := mem_closedBall_zero_iff.1 (hB (ha i))
    refine ⟨⟨⟨fun q => ⟨((1 - (q.1 : ℝ)) * R + q.1) • q.2.1 - (1 - (q.1 : ℝ)) • g i (1, 0),
      fun h => ?_⟩, ?_⟩, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
    · have h' := congrArg norm (sub_eq_zero.1 h)
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by nlinarith [q.1.2.1, q.1.2.2]),
        Real.norm_of_nonneg (by linarith [q.1.2.2])] at h'
      rcases q.1.2.1.lt_or_eq with ht | ht
      · nlinarith [q.1.2.2]
      · rw [← ht] at h'
        linarith
    · exact (by fun_prop : Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((1 - (q.1 : ℝ)) * R + q.1) • q.2.1 - (1 - (q.1 : ℝ)) • g i (1, 0)).subtype_mk _
    · simp [J, S]
    · simp [incl]
  let u₀ := φ.symm 1
  obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (hspan ▸ Submodule.mem_top : (H.map (TopCat.ofHom S)).hom u₀ ∈
      ⨆ i, LinearMap.range (H.map (TopCat.ofHom (T i))).hom)
  choose y hy using hf
  choose n hn using fun i => he₀ (y i)
  have hS : (H.map (TopCat.ofHom S)).hom u₀ =
      ∑ i, n i • (H.map (TopCat.ofHom (T i))).hom e₀ := by
    rw [← hfsum, Finsupp.sum_fintype _ _ fun _ => rfl]
    exact Finset.sum_congr rfl fun i _ => by rw [← hy i, ← hn i, map_zsmul]
  -- all multiplicities are one sign
  let dir : C({v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun v => ⟨‖v.1‖⁻¹ • v.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)])⟩,
      ((Continuous.inv₀ (by fun_prop) fun v => norm_ne_zero_iff.2 v.2).smul
        (by fun_prop)).subtype_mk _⟩
  have hinv : ∀ z, (H.map (TopCat.ofHom dir)).hom ((H.map (TopCat.ofHom incl)).hom z) = z := by
    intro z
    rw [← hcomp, show dir.comp incl = ContinuousMap.id _ from
      ContinuousMap.ext fun u => Subtype.ext (by simp [dir, incl, norm_eq_of_mem_sphere u])]
    simp
  have hone : ∀ i, n i * φ s = 1 := by
    intro i
    have h1 := hhtpy (hbig i) u₀
    rw [hcomp, hS, map_sum, Finset.sum_eq_single i
      (fun k _ hk => by rw [map_zsmul, hother i k hk]; exact zsmul_zero (n k))
      (fun h => absurd (Finset.mem_univ i) h), map_zsmul, hself] at h1
    have h2 := congrArg (fun z => φ ((H.map (TopCat.ofHom dir)).hom z)) h1
    simp only [map_zsmul, hinv, u₀, φ.apply_symm_apply, smul_eq_mul] at h2
    exact h2
  have hz : ∀ (a : ℤ) (F : ι → H.obj (TopCat.of X)), ∑ i, a • F i = a • ∑ i, F i := fun a F =>
    (map_sum (zsmulAddGroupHom (α := H.obj (TopCat.of X)) a) F _).symm
  obtain ⟨m, rfl⟩ := he₀ e
  simp only [map_zsmul]
  suffices h : ∑ i, (H.map (TopCat.ofHom (j.comp (T i)))).hom e₀ = 0 by
    exact (hz m _).trans ((congrArg (m • ·) h).trans (zsmul_zero m))
  have h0 : (H.map (TopCat.ofHom j)).hom ((H.map (TopCat.ofHom S)).hom u₀) = 0 := by
    obtain ⟨x, hx⟩ := hnull S fun u => rfl
    rw [← hcomp, hhtpy hx, show ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x =
      (ContinuousMap.const Unit x).comp (ContinuousMap.const _ ()) from rfl, hcomp]
    have : Subsingleton (H.obj (TopCat.of Unit)) :=
      subsingleton_singularHomology_of_totallyDisconnectedSpace _ two_ne_zero _
    rw [Subsingleton.elim ((H.map _).hom u₀) 0, map_zero]
  have hn' : ∀ i, n i = φ s := fun i => by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (hone i) with h | h <;>
      have h' := hone i <;> rw [h] at h' <;> linarith
  rw [hS, map_sum] at h0
  simp only [map_zsmul, ← hcomp, hn'] at h0
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp
  · have h1 := (congrArg (n i • ·) ((hz _ _).symm.trans h0)).trans (zsmul_zero (n i))
    rwa [← mul_zsmul', mul_comm, hone i, one_zsmul] at h1

end SingularHomology
