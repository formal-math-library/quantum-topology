import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Knot.BoundarySlope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A surface that is a ray in every disc of a tube, cut down to the exterior

A closed set `S` that in every disc of a tube is the ray in the direction `u z`, and is flat off
the core, meets the exterior in a properly embedded surface whose trace on the boundary torus is
the graph of `u`. The rays give a retraction of `S` less the core onto that surface, so it is path
connected and injective on fundamental groups when `S` less the core is so in the complement of
the core.

## Main results

* `Canon.StateSurface.isProperlyEmbeddedSurface_exterior`
* `Canon.StateSurface.exists_exteriorChart`
* `Canon.StateSurface.exists_surfaceRetraction`
* `Canon.StateSurface.isPi1Injective_exterior`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.StateSurface

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) {S : Set X}
  {u : C(Circle, Circle)}
  (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 → (f (z, w) ∈ S ↔ w = ‖w‖ * (u z : ℂ)))

include hf hfτ in
private theorem mem_exterior_iff (y : Circle × ℂ) : f y ∈ knotExterior τ ↔ 1 ≤ ‖y.2‖ := by
  simp only [tubeExterior, iUnion_const, mem_compl_iff]
  constructor
  · intro h
    by_contra hy
    exact h ⟨(y.1, ⟨y.2, mem_closedBall_zero_iff.2 (not_le.1 hy).le⟩), not_le.1 hy, hfτ _⟩
  · rintro hy ⟨x, hx, e⟩
    rw [hfτ] at e
    rw [← hf.injective e] at hy
    exact not_lt.2 hy hx

include hfτ hray in
/-- The trace on the boundary torus is the graph. -/
theorem preimage_boundaryTorus_exterior (hτ : IsTube τ) :
    hτ.isTubeFamily.boundaryTorus () ⁻¹' (Subtype.val ⁻¹' S) = {p : Torus | p.2 = u p.1} := by
  ext p
  show τ (SolidTorus.boundaryMap p) ∈ S ↔ _
  rw [hfτ]
  refine (hray p.1 p.2 (by simp [Circle.norm_coe])).trans ?_
  simp [Circle.norm_coe, Circle.coe_inj]

include hf hfτ hray in
private theorem exists_tubeChart {y₀ : Circle × ℂ} (hy : f y₀ ∈ S) (h1 : 1 ≤ ‖y₀.2‖)
    (h2 : ‖y₀.2‖ < 2) :
    ∃ e : OpenPartialHomeomorph X ((ℝ × ℝ) × ℝ), f y₀ ∈ e.source ∧
      (∀ x ∈ e.source, x ∈ knotExterior τ ↔ 0 ≤ (e x).1.1) ∧
      ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, Circle.exp c = y₀.1 := ⟨_, Circle.exp_arg _⟩
  let turn : Circle → ℂ := fun z => ((z * (Circle.exp c)⁻¹ : Circle) : ℂ)
  have hdiv : ∀ (z : Circle) (w : ℂ), ‖w / (u z : ℂ)‖ = ‖w‖ := fun z w => by
    rw [norm_div, Circle.norm_coe, div_one]
  have htc : Continuous fun x : Circle × ℂ => turn x.1 :=
    continuous_subtype_val.comp (continuous_fst.mul continuous_const)
  have hdc : Continuous fun x : Circle × ℂ => x.2 / (u x.1 : ℂ) :=
    continuous_snd.div (continuous_subtype_val.comp (u.continuous.comp continuous_fst))
      fun x => Circle.coe_ne_zero _
  let pe : OpenPartialHomeomorph (Circle × ℂ) ((ℝ × ℝ) × ℝ) :=
    { toFun := fun x => ((‖x.2‖ - 1, c + Complex.arg (turn x.1)),
        Complex.arg (x.2 / (u x.1 : ℂ)))
      invFun := fun y => (Circle.exp y.1.2, ((1 + y.1.1 : ℝ) : ℂ) *
        ((u (Circle.exp y.1.2) * Circle.exp y.2 : Circle) : ℂ))
      source := {x | ‖x.2‖ < 2 ∧ turn x.1 ∈ Complex.slitPlane ∧
        x.2 / (u x.1 : ℂ) ∈ Complex.slitPlane}
      target := (Ioo (-1) 1 ×ˢ Ioo (c - π) (c + π)) ×ˢ Ioo (-π) π
      map_source' := by
        rintro ⟨z, w⟩ ⟨hw, hz, hs⟩
        have hz' := (Complex.mem_slitPlane_iff_arg.1 hz).1
        have hs' := (Complex.mem_slitPlane_iff_arg.1 hs).1
        have hw0 : 0 < ‖w‖ := by
          rw [← hdiv z]
          exact norm_pos_iff.2 (Complex.slitPlane_ne_zero hs)
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, Complex.neg_pi_lt_arg _,
          lt_of_le_of_ne (Complex.arg_le_pi _) hs'⟩
        · simp only
          linarith
        · simp only at hw ⊢
          linarith
        · linarith [Complex.neg_pi_lt_arg (turn z)]
        · linarith [lt_of_le_of_ne (Complex.arg_le_pi _) hz']
      map_target' := by
        rintro ⟨⟨a, b⟩, s⟩ ⟨⟨ha, hb⟩, hs⟩
        have ha' : 0 < 1 + a := by linarith [ha.1]
        refine ⟨?_, ?_, ?_⟩
        · rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg ha'.le]
          linarith [ha.2]
        · simp only [turn, ← Circle.exp_neg, ← Circle.exp_add]
          refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, Circle.coe_ne_zero _⟩
          rw [Circle.arg_exp (by linarith [hb.1]) (by linarith [hb.2])]
          linarith [hb.2]
        · rw [Circle.coe_mul, mul_left_comm, mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
          refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero
            (by exact_mod_cast ha'.ne') (Circle.coe_ne_zero _)⟩
          rw [Complex.arg_real_mul _ ha', Circle.arg_exp hs.1 hs.2.le]
          exact hs.2.ne
      left_inv' := by
        rintro ⟨z, w⟩ ⟨-, -, -⟩
        have hz : Circle.exp (c + Complex.arg (turn z)) = z := by
          rw [Circle.exp_add, Circle.exp_arg, mul_comm, inv_mul_cancel_right]
        refine Prod.ext hz ?_
        simp only [hz, add_sub_cancel, Circle.coe_mul, Circle.coe_exp]
        rw [← hdiv z, mul_left_comm, Complex.norm_mul_exp_arg_mul_I,
          mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
      right_inv' := by
        rintro ⟨⟨a, b⟩, s⟩ ⟨⟨ha, hb⟩, hs⟩
        have ha' : 0 < 1 + a := by linarith [ha.1]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg ha'.le]
          ring
        · simp only [turn, ← Circle.exp_neg, ← Circle.exp_add]
          rw [Circle.arg_exp (by linarith [hb.1]) (by linarith [hb.2])]
          ring
        · simp only
          rw [Circle.coe_mul, mul_left_comm, mul_div_cancel_left₀ _ (Circle.coe_ne_zero _),
            Complex.arg_real_mul _ ha', Circle.arg_exp hs.1 hs.2.le]
      open_source := (isOpen_lt continuous_snd.norm continuous_const).inter
        ((Complex.isOpen_slitPlane.preimage htc).inter (Complex.isOpen_slitPlane.preimage hdc))
      open_target := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
      continuousOn_toFun := by
        refine ((by fun_prop : Continuous fun x : Circle × ℂ => ‖x.2‖ - 1).continuousOn.prodMk
          (continuousOn_const.add fun x hx => ?_)).prodMk fun x hx => ?_
        · exact ((Complex.continuousAt_arg hx.2.1).comp (f := fun x : Circle × ℂ => turn x.1)
            htc.continuousAt).continuousWithinAt
        · exact ((Complex.continuousAt_arg hx.2.2).comp (f := fun x : Circle × ℂ => x.2 /
            (u x.1 : ℂ))
            hdc.continuousAt).continuousWithinAt
      continuousOn_invFun := by fun_prop }
  have hw : y₀.2 = ‖y₀.2‖ * (u y₀.1 : ℂ) := (hray _ _ h2).1 hy
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans pe, ⟨⟨y₀, mem_univ _, rfl⟩, ?_⟩, ?_, ?_⟩
  · show (hf.toOpenPartialHomeomorph f).symm (f y₀) ∈ pe.source
    rw [hf.toOpenPartialHomeomorph_left_inv]
    refine ⟨h2, ?_, ?_⟩
    · simp [turn, hc, Complex.one_mem_slitPlane]
    · rw [hw, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
      exact Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le one_pos h1)
  · rintro _ ⟨⟨y, -, rfl⟩, -⟩
    show _ ↔ 0 ≤ (pe ((hf.toOpenPartialHomeomorph f).symm (f y))).1.1
    rw [hf.toOpenPartialHomeomorph_left_inv, mem_exterior_iff hf hfτ]
    exact sub_nonneg.symm
  · rintro _ ⟨⟨⟨z, w⟩, -, rfl⟩, hsrc⟩
    have hsrc' : (z, w) ∈ pe.source := by
      simpa [hf.toOpenPartialHomeomorph_left_inv] using hsrc
    show _ ↔ (pe ((hf.toOpenPartialHomeomorph f).symm (f (z, w)))).2 = 0
    rw [hf.toOpenPartialHomeomorph_left_inv, hray z w hsrc'.1]
    show _ ↔ Complex.arg (w / (u z : ℂ)) = 0
    constructor
    · intro e
      rw [e, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
      exact Complex.arg_ofReal_of_nonneg (norm_nonneg _)
    · intro e
      have h := Complex.norm_mul_exp_arg_mul_I (w / (u z : ℂ))
      rw [e, hdiv, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
      rw [h, div_mul_cancel₀ _ (Circle.coe_ne_zero _)]

variable (hflat : ∀ p ∈ S, p ∉ tubeCore τ → ∃ e : OpenPartialHomeomorph X ((ℝ × ℝ) × ℝ),
  p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0)

include hf hfτ hray hflat in
/-- In the exterior the surface is the middle level of charts to a half-plane times the line. -/
theorem exists_exteriorChart [T2Space X] (p : knotExterior τ) (hp : (p : X) ∈ S) :
    ∃ c : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 2 × ℝ),
      p ∈ c.source ∧ ∀ x ∈ c.source, x ∈ Subtype.val ⁻¹' S ↔ (c x).2 = 0 := by
  have hτ : IsTube τ := ⟨f, hf, hfτ⟩
  by_cases hr : (p : X) ∈ range τ
  · obtain ⟨y, hy⟩ := hr
    rw [hfτ] at hy
    have h1 : 1 ≤ ‖(y.2 : ℂ)‖ := (mem_exterior_iff hf hfτ _).1 (hy.symm ▸ p.2)
    have h2 : ‖(y.2 : ℂ)‖ < 2 := (mem_closedBall_zero_iff.1 y.2.2).trans_lt one_lt_two
    obtain ⟨e, hsrc, hA, hS⟩ :=
      exists_tubeChart hf hfτ hray (y₀ := (y.1, (y.2 : ℂ))) (hy.symm ▸ hp) h1 h2
    exact exists_halfProdChart e hA hS p (hy ▸ hsrc)
  · obtain ⟨e₀, hsrc, hS⟩ := hflat p hp (IsTube.notMem_tubeCore_of_mem_knotExterior p.2)
    let shift : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      ((Homeomorph.addRight (1 - (e₀ p).1.1)).prodCongr (Homeomorph.refl ℝ)).prodCongr
        (Homeomorph.refl ℝ)
    have hopen : IsOpen {y : (ℝ × ℝ) × ℝ | 0 < y.1.1} := isOpen_lt continuous_const (by fun_prop)
    let e := (e₀.restrOpen (range τ)ᶜ
      (isCompact_range hτ.isEmbedding.continuous).isClosed.isOpen_compl).trans
      (shift.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet _ hopen))
    refine exists_halfProdChart e (fun x hx => ?_) (fun x hx => ?_) p ?_
    · obtain ⟨⟨-, hxr⟩, -, hpos⟩ := hx
      exact iff_of_true (((hτ.knotExterior_union_range ▸ mem_univ x :) :
        x ∈ knotExterior τ ∪ range τ).resolve_right hxr) (le_of_lt hpos)
    · exact hS x hx.1.1
    · refine ⟨⟨hsrc, hr⟩, mem_univ _, ?_⟩
      show 0 < (e₀ p).1.1 + (1 - (e₀ p).1.1)
      simp

include hf hfτ hray hflat in
/-- The part of the surface in the exterior is properly embedded. -/
theorem isProperlyEmbeddedSurface_exterior [T2Space X] [SecondCountableTopology X]
    (hS : IsClosed S) :
    IsProperlyEmbeddedSurface (Subtype.val ⁻¹' S : Set (knotExterior τ)) :=
  isProperlyEmbeddedSurface_of_charts (hS.preimage continuous_subtype_val)
    (exists_exteriorChart hf hfτ hray hflat)

include hf hfτ hray hflat in
/-- The part of the surface in the exterior is flat. -/
theorem isLocallyFlat_exterior [T2Space X] (p : knotExterior τ) (hp : p ∈ Subtype.val ⁻¹' S) :
    ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ Subtype.val ⁻¹' S ↔ (e x).1 2 = 0 :=
  exists_halfSpaceChart_of_charts (exists_exteriorChart hf hfτ hray hflat p hp)

/-- The surface in the exterior, in the surface less the core. -/
def toSdiffCore (τ : SolidTorus → X) (S : Set X) :
    C((Subtype.val ⁻¹' S : Set (knotExterior τ)), (S \ tubeCore τ : Set X)) :=
  ⟨fun x => ⟨x.1.1, x.2, IsTube.notMem_tubeCore_of_mem_knotExterior x.1.2⟩, by fun_prop⟩

include hf hfτ hray in
/-- Along the rays the surface less the core retracts to the surface in the exterior. -/
theorem exists_surfaceRetraction [T2Space X] :
    ∃ r : C((S \ tubeCore τ : Set X), (Subtype.val ⁻¹' S : Set (knotExterior τ))),
      ∀ x, r (toSdiffCore τ S x) = x := by
  classical
  have hτ : IsTube τ := ⟨f, hf, hfτ⟩
  let T := hτ.isTubeFamily.boundaryTorus ()
  have hg : ∀ z, T (z, u z) ∈ (Subtype.val ⁻¹' S : Set (knotExterior τ)) := fun z =>
    (preimage_boundaryTorus_exterior hfτ hray hτ).symm.subset (rfl : (z, u z).2 = u (z, u z).1)
  let r : (S \ tubeCore τ : Set X) → (Subtype.val ⁻¹' S : Set (knotExterior τ)) := fun x =>
    if h : (x : X) ∈ knotExterior τ then ⟨⟨x, h⟩, x.2.1⟩
    else ⟨T ((Function.invFun τ x).1, u (Function.invFun τ x).1), hg _⟩
  have hA : ∀ (x : (S \ tubeCore τ : Set X)) (h : (x : X) ∈ knotExterior τ),
      (r x : X) = x := fun x h => by simp [r, dif_pos h]
  have hB : ∀ (x : (S \ tubeCore τ : Set X)) (y : SolidTorus), τ y = x →
      (r x : X) = f (y.1, (u y.1 : ℂ)) := fun x y hy => by
    have hT : ∀ z, (T (z, u z) : X) = f (z, (u z : ℂ)) := fun z => hfτ _
    by_cases h : (x : X) ∈ knotExterior τ
    · rw [hA x h, ← hy, hfτ]
      refine congrArg f (Prod.ext rfl ?_)
      have h1 : ‖(y.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 y.2.2)
        ((mem_exterior_iff hf hfτ (y.1, (y.2 : ℂ))).1 (by rw [← hfτ, hy]; exact h))
      have := (hray y.1 y.2 (by linarith)).1 (by rw [← hfτ, hy]; exact x.2.1)
      simpa [h1] using this
    · simp only [r, dif_neg h, ← hy, Function.leftInverse_invFun hτ.isEmbedding.injective y]
      exact hT _
  refine ⟨⟨r, ?_⟩, fun x => Subtype.ext (Subtype.ext (hA _ x.1.2))⟩
  rw [IsEmbedding.subtypeVal.continuous_iff, IsEmbedding.subtypeVal.continuous_iff,
    ← continuousOn_univ]
  have hcl : IsClosed (range τ) := (isCompact_range hτ.isEmbedding.continuous).isClosed
  let A : Set (S \ tubeCore τ : Set X) := Subtype.val ⁻¹' knotExterior τ
  let B : Set (S \ tubeCore τ : Set X) := Subtype.val ⁻¹' range τ
  have hAB : A ∪ B = univ := by
    simp only [A, B, ← preimage_union, hτ.knotExterior_union_range, preimage_univ]
  rw [← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hτ.isClosed_knotExterior.preimage
    continuous_subtype_val) (hcl.preimage continuous_subtype_val)
  · exact continuous_subtype_val.continuousOn.congr fun x hx => hA x hx
  · rw [continuousOn_iff_continuous_domRestrict]
    have hinv : Continuous fun x : B => hτ.isEmbedding.toHomeomorph.symm ⟨x.1.1, x.2⟩ := by fun_prop
    refine (hf.continuous.comp (hinv.fst.prodMk
      (continuous_subtype_val.comp (u.continuous.comp hinv.fst)))).congr fun x => ?_
    exact (hB x.1 _ (congrArg Subtype.val
      (hτ.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1.1, x.2⟩))).symm

include hf hfτ hray in
/-- The surface in the exterior is path connected when the surface less the core is. -/
theorem isPathConnected_exterior [T2Space X] (h : IsPathConnected (S \ tubeCore τ)) :
    IsPathConnected (Subtype.val ⁻¹' S : Set (knotExterior τ)) := by
  obtain ⟨r, hr⟩ := exists_surfaceRetraction hf hfτ hray
  rw [isPathConnected_iff_pathConnectedSpace] at h ⊢
  exact Function.Surjective.pathConnectedSpace (f := r) (fun x => ⟨_, hr x⟩) r.continuous

include hf hfτ hray in
/-- The surface in the exterior is injective on fundamental groups when the surface less the core
is so in the complement of the core. -/
theorem isPi1Injective_exterior [T2Space X]
    (h : ∀ x : (S \ tubeCore τ : Set X), Function.Injective (FundamentalGroup.map
      (⟨fun y => ⟨y.1, y.2.2⟩, by fun_prop⟩ : C((S \ tubeCore τ : Set X), ↥(tubeCore τ)ᶜ)) x)) :
    IsPi1Injective (Subtype.val ⁻¹' S : Set (knotExterior τ)) := by
  obtain ⟨r, hr⟩ := exists_surfaceRetraction hf hfτ hray
  intro x a b hab
  induction a using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction b using Path.Homotopic.Quotient.ind with
  | mk δ =>
  have h1 := (Path.Homotopic.Quotient.eq.1 hab).map (knotExteriorToCompl τ)
  have h2 : (γ.map (toSdiffCore τ S).continuous).Homotopic
      (δ.map (toSdiffCore τ S).continuous) :=
    Path.Homotopic.Quotient.eq.1 (@h _ (Path.Homotopic.Quotient.mk _)
      (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.eq.2 h1))
  obtain ⟨H⟩ := h2.map r
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => H q
    continuous_toFun := map_continuous H
    map_zero_left := fun t => (H.apply_zero t).trans (hr _)
    map_one_left := fun t => (H.apply_one t).trans (hr _)
    prop' := fun s t ht => (H.prop' s t ht).trans (hr _) }⟩

end Canon.StateSurface

end
