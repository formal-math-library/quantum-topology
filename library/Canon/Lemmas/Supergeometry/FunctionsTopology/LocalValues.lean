/-
Functions of a supermanifold and their pullbacks, read in a trivialisation.
-/
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Coefficient
import Canon.Lemmas.Supergeometry.FunctionsTopology.TaylorValue

/-!
# Functions and pullbacks read in trivialisations

A trivialisation turns the functions on a set containing a coordinate patch into functions with
values in an exterior algebra. Along a morphism a pulled back function is, near each point, a
finite sum of derivatives of the coefficients of the function at the image point, times smooth
coefficients that do not depend on the function.

## Main results

* `Supermanifold.Trivialization.localHom`: the reading of functions.
* `Supermanifold.Hom.localPullback`: a morphism between two patches.
* `Supermanifold.Hom.repr_localHom_pullback`: the formula.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Supermanifold

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- The body of a function with values in an exterior algebra is smooth. -/
theorem contMDiff_algebraMapInv (g : grassmannFunctions p q W) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞
      fun z => ExteriorAlgebra.algebraMapInv (g.1 z) := by
  have e : (fun z => ExteriorAlgebra.algebraMapInv (g.1 z)) = fun z =>
      ∑ s, (grassmannBasis q).repr (g.1 z) s *
        ExteriorAlgebra.algebraMapInv (grassmannBasis q s) := funext fun z => by
    conv_lhs => rw [← (grassmannBasis q).sum_repr (g.1 z)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).trans (smul_eq_mul _ _)
  rw [e]
  exact contMDiff_finsetSum fun s _ => (g.2 s).mul contMDiff_const

/-- The smooth functions inside those with values in an exterior algebra. -/
def scalarFunctions (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] grassmannFunctions p q W where
  toFun g := ⟨fun z => algebraMap ℝ _ (g z), fun s => by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact g.contMDiff.mul contMDiff_const⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' _ := rfl

/-- The constants inside the functions with values in an exterior algebra. -/
def constFunctions (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] grassmannFunctions p q W where
  toFun e := ⟨fun _ => e, fun _ => contMDiff_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The coefficient of a product of generators, as a smooth function. -/
def coeffFunction (g : grassmannFunctions p q W) (s : Finset (Fin q)) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun z => (grassmannBasis q).repr (g.1 z) s, g.2 s⟩

/-- A function is the sum of its coefficients times the products of generators. -/
theorem eq_sum_coeffFunction (g : grassmannFunctions p q W) :
    g = ∑ s, scalarFunctions p q W (coeffFunction g s) *
      constFunctions p q W (grassmannBasis q s) := by
  refine Subtype.ext (funext fun z => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  conv_lhs => rw [← (grassmannBasis q).sum_repr (g.1 z)]
  exact Finset.sum_congr rfl fun s _ => Algebra.smul_def _ _

variable {S T : Supermanifold.{u}}

namespace Trivialization

variable (t : Trivialization S)

/-- The point with given coordinates. -/
def point {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image) (z : V) : S.space :=
  (t.chart.symm ⟨z.1, hV z.2⟩).1

theorem continuous_point {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image) :
    Continuous (t.point hV) :=
  continuous_subtype_val.comp (t.chart.symm.continuous.comp (continuous_inclusion hV))

theorem point_mem_chartPreimage {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
    (z : V) : t.point hV z ∈ chartPreimage t.chart V :=
  ⟨t.chart.symm ⟨z.1, hV z.2⟩, by simp, rfl⟩

variable {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
  (hU : chartPreimage t.chart V ≤ U)

/-- The functions on a set, read on a coordinate patch inside it. -/
def localHom : S.functions U →ₐ[ℝ] grassmannFunctions S.evenDim S.oddDim V :=
  (t.triv V hV).toAlgHom.comp (S.restrict hU).toAlgHom

/-- Reading commutes with restriction. -/
theorem localHom_restrict {U' : Opens S.space} {V' : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (h : U' ≤ U) (hV'V : V' ≤ V) (hV' : V' ≤ t.image) (hU' : chartPreimage t.chart V' ≤ U')
    (a : S.functions U) (z : V') :
    (t.localHom hV' hU' (S.restrict h a)).1 z = (t.localHom hV hU a).1 ⟨z.1, hV'V z.2⟩ := by
  change (t.triv V' hV' (S.restrict hU' (S.restrict h a))).1 z =
    (t.triv V hV (S.restrict hU a)).1 _
  rw [← t.triv_restrict V' V hV'V hV, S.restrict_restrict, S.restrict_restrict]

/-- The coefficient of a function is that of its reading. -/
theorem coefficient_eq_extendZero (s : Finset (Fin S.oddDim)) (a : S.functions U) :
    t.coefficient hV hU s a =
      NilpotentTaylor.extendZero (coeffFunction (t.localHom hV hU a) s) := by
  funext z
  by_cases hz : z ∈ V
  · rw [coefficient, dif_pos hz]
    exact (NilpotentTaylor.extendZero_apply (coeffFunction (t.localHom hV hU a) s) ⟨z, hz⟩).symm
  · rw [coefficient, dif_neg hz, NilpotentTaylor.extendZero,
      Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hz (hw ▸ w.2), Pi.zero_apply]

/-- Coefficients on a smaller patch. -/
theorem eqOn_coefficient {V' : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV'V : V' ≤ V)
    (s : Finset (Fin S.oddDim)) (a : S.functions U) :
    EqOn (t.coefficient (hV'V.trans hV) ((chartPreimage_mono t.chart hV'V).trans hU) s a)
      (t.coefficient hV hU s a) V' := fun z hz => by
  rw [coefficient, coefficient, dif_pos (show z ∈ V' from hz), dif_pos (hV'V hz)]
  refine congrArg (fun e => (grassmannBasis S.oddDim).repr e s) ?_
  have h := t.localHom_restrict hV hU (le_refl U) hV'V (hV'V.trans hV)
    ((chartPreimage_mono t.chart hV'V).trans hU) a ⟨z, hz⟩
  rwa [S.restrict_refl] at h

end Trivialization

namespace Hom

variable (f : Hom T S) (t : Trivialization T) (t' : Trivialization S)
  {W : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hW : W ≤ t'.image)
  {V : Opens (EuclideanSpace ℝ (Fin T.evenDim))} (hV : V ≤ t.image)
  (hfV : chartPreimage t.chart V ≤ Opens.comap f.toContinuousMap (chartPreimage t'.chart W))

/-- A morphism between two coordinate patches, as a homomorphism of algebras. -/
def localPullback :
    grassmannFunctions S.evenDim S.oddDim W →ₐ[ℝ] grassmannFunctions T.evenDim T.oddDim V :=
  (t.localHom hV hfV).comp ((f.pullback (chartPreimage t'.chart W)).toAlgHom.comp
    (t'.triv W hW).symm.toAlgHom)

/-- The image of a coordinate. -/
def coordPullback (i : Fin S.evenDim) : grassmannFunctions T.evenDim T.oddDim V :=
  f.localPullback t t' hW hV hfV (scalarFunctions _ _ W (NilpotentTaylor.coord W i))

include hfV in
theorem mem_domain (z : V) : f.toContinuousMap (t.point hV z) ∈ t'.domain := by
  obtain ⟨x, -, hx⟩ := hfV (t.point_mem_chartPreimage hV z)
  exact hx ▸ x.2

/-- The reduced map between two coordinate patches. -/
def bodyMap (z : V) : EuclideanSpace ℝ (Fin S.evenDim) :=
  (t'.chart ⟨f.toContinuousMap (t.point hV z), f.mem_domain t t' hV hfV z⟩).1

theorem bodyMap_mem (z : V) : f.bodyMap t t' hV hfV z ∈ W := by
  obtain ⟨x, hxW, hx⟩ := hfV (t.point_mem_chartPreimage hV z)
  have e : (⟨f.toContinuousMap (t.point hV z), f.mem_domain t t' hV hfV z⟩ : t'.domain) = x :=
    Subtype.ext hx.symm
  rw [bodyMap, e]
  exact hxW

theorem continuous_bodyMap : Continuous (f.bodyMap t t' hV hfV) :=
  continuous_subtype_val.comp (t'.chart.continuous.comp
    ((f.toContinuousMap.continuous.comp (t.continuous_point hV)).subtype_mk _))

/-- The homomorphism at a point, on smooth functions. -/
def pointPullback (z : V) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)), W; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ]
      ExteriorAlgebra ℝ (Fin T.oddDim → ℝ) :=
  (Pi.evalAlgHom ℝ (fun _ : V => ExteriorAlgebra ℝ (Fin T.oddDim → ℝ)) z).comp
    ((Subalgebra.val _).comp ((f.localPullback t t' hW hV hfV).comp (scalarFunctions _ _ W)))

/-- **The body of the pullback of a function is its value at the image point.** -/
theorem algebraMapInv_pointPullback (z : V)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin S.evenDim)), W; 𝓘(ℝ), ℝ⟯) :
    ExteriorAlgebra.algebraMapInv (f.pointPullback t t' hW hV hfV z g) =
      g ⟨f.bodyMap t t' hV hfV z, f.bodyMap_mem t t' hV hfV z⟩ := by
  by_contra hne
  let r := ExteriorAlgebra.algebraMapInv (f.pointPullback t t' hW hV hfV z g)
  let h := g - algebraMap ℝ _ r
  have hh : h ⟨_, f.bodyMap_mem t t' hV hfV z⟩ ≠ 0 := sub_ne_zero.mpr fun e => hne e.symm
  have hr : ExteriorAlgebra.algebraMapInv (f.pointPullback t t' hW hV hfV z h) = 0 := by
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact sub_self _
  let W' : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
    ⟨Subtype.val '' {w : W | h w ≠ 0},
      W.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun h.contMDiff.continuous continuous_const)⟩
  have hW'W : W' ≤ W := by rintro _ ⟨w, -, rfl⟩; exact w.2
  let V' : Opens (EuclideanSpace ℝ (Fin T.evenDim)) :=
    ⟨Subtype.val '' {w : V | f.bodyMap t t' hV hfV w ∈ W'},
      V.isOpen.isOpenMap_subtype_val _ (W'.isOpen.preimage (f.continuous_bodyMap t t' hV hfV))⟩
  have hV'V : V' ≤ V := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hzV' : z.1 ∈ V' := ⟨z, ⟨⟨_, f.bodyMap_mem t t' hV hfV z⟩, hh, rfl⟩, rfl⟩
  have hf' : chartPreimage t.chart V' ≤
      Opens.comap f.toContinuousMap (chartPreimage t'.chart W') := by
    rintro _ ⟨x, ⟨w, hw, hwx⟩, rfl⟩
    have e : t.point hV w = x.1 := by
      rw [Trivialization.point, show (⟨w.1, hV w.2⟩ : t.image) = t.chart x from Subtype.ext hwx,
        Homeomorph.symm_apply_apply]
    exact e ▸ ⟨⟨_, f.mem_domain t t' hV hfV w⟩, hw, rfl⟩
  -- the restriction of the function is a unit
  let a : S.functions (chartPreimage t'.chart W) := (t'.triv W hW).symm (scalarFunctions _ _ W h)
  have hWW' := chartPreimage_mono t'.chart hW'W
  have hu : IsUnit (t'.triv W' (hW'W.trans hW) (S.restrict hWW' a)) := by
    have hne : ∀ w : W', h ⟨w.1, hW'W w.2⟩ ≠ 0 := fun w => by
      obtain ⟨w', hw', e⟩ := w.2
      rwa [show (⟨w.1, hW'W w.2⟩ : W) = w' from Subtype.ext e.symm]
    have hv : t'.triv W' (hW'W.trans hW) (S.restrict hWW' a) =
        scalarFunctions _ _ W' ⟨fun w => h ⟨w.1, hW'W w.2⟩,
          h.contMDiff.comp (contMDiff_inclusion hW'W)⟩ := by
      refine Subtype.ext (funext fun w => ?_)
      rw [t'.triv_restrict W' W hW'W hW, AlgEquiv.apply_symm_apply]
      rfl
    rw [hv]
    refine IsUnit.map _ (IsUnit.of_mul_eq_one ⟨fun w => (h ⟨w.1, hW'W w.2⟩)⁻¹,
      (h.contMDiff.comp (contMDiff_inclusion hW'W)).inv₀ hne⟩ ?_)
    ext w
    exact mul_inv_cancel₀ (hne w)
  have hu' : IsUnit (S.restrict hWW' a) := by
    simpa using hu.map (t'.triv W' (hW'W.trans hW)).symm
  have hz := hu'.map ((Pi.evalAlgHom ℝ (fun _ : V' => ExteriorAlgebra ℝ (Fin T.oddDim → ℝ))
    ⟨z.1, hzV'⟩).comp ((Subalgebra.val _).comp ((t.localHom (hV'V.trans hV) hf').comp
      (f.pullback (chartPreimage t'.chart W')).toAlgHom)))
  have he : (t.localHom (hV'V.trans hV) hf'
      (f.pullback (chartPreimage t'.chart W') (S.restrict hWW' a))).1 ⟨z.1, hzV'⟩ =
      f.pointPullback t t' hW hV hfV z h := by
    rw [f.pullback_restrict, t.localHom_restrict hV hfV _ hV'V]
    rfl
  exact (hz.map ExteriorAlgebra.algebraMapInv).ne_zero ((congrArg _ he).trans hr)

/-- The body of the image of a coordinate is the coordinate of the image point. -/
theorem algebraMapInv_coordPullback (i : Fin S.evenDim) (z : V) :
    ExteriorAlgebra.algebraMapInv ((f.coordPullback t t' hW hV hfV i).1 z) =
      f.bodyMap t t' hV hfV z i :=
  f.algebraMapInv_pointPullback t t' hW hV hfV z (NilpotentTaylor.coord W i)

include hW in
/-- The reduced map is smooth. -/
theorem contDiffOn_bodyMap :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val (f.bodyMap t t' hV hfV)
      (0 : EuclideanSpace ℝ (Fin T.evenDim) → EuclideanSpace ℝ (Fin S.evenDim))) V := by
  rw [contDiffOn_piLp]
  intro i
  refine (NilpotentTaylor.contDiffOn_extend
    (contMDiff_algebraMapInv (f.coordPullback t t' hW hV hfV i))).congr fun z hz => ?_
  lift z to V using hz
  rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply,
    algebraMapInv_coordPullback]

/-- The nilpotent part of the image of a coordinate. -/
def nilPullback (i : Fin S.evenDim) : grassmannFunctions T.evenDim T.oddDim V :=
  f.coordPullback t t' hW hV hfV i -
    scalarFunctions _ _ V ⟨_, contMDiff_algebraMapInv (f.coordPullback t t' hW hV hfV i)⟩

/-- The smooth coefficient of a derivative along a word. -/
def pullbackWeight (s : Finset (Fin T.oddDim)) (I : Finset (Fin S.oddDim)) {m : ℕ}
    (w : Fin m → Fin S.evenDim) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin T.evenDim)), V; 𝓘(ℝ), ℝ⟯ :=
  (m.factorial : ℝ)⁻¹ •
    coeffFunction (NilpotentTaylor.wordProd (fun i => f.nilPullback t t' hW hV hfV i) w *
    f.localPullback t t' hW hV hfV (constFunctions _ _ W (grassmannBasis _ I))) s

/-- **A pulled back function, near a point.** -/
theorem repr_localHom_pullback {U : Opens S.space} (hU : chartPreimage t'.chart W ≤ U)
    (hfU : chartPreimage t.chart V ≤ Opens.comap f.toContinuousMap U) (a : S.functions U)
    (s : Finset (Fin T.oddDim)) (z : V) :
    (grassmannBasis T.oddDim).repr ((t.localHom hV hfU (f.pullback U a)).1 z) s =
      ∑ I, ∑ m ∈ Finset.range (T.oddDim + 1), ∑ w : Fin m → Fin S.evenDim,
        f.pullbackWeight t t' hW hV hfV s I w z *
          iteratedFDeriv ℝ m (t'.coefficient hW hU I a) (f.bodyMap t t' hV hfV z)
            (fun j => NilpotentTaylor.axis (w j)) := by
  have h₁ : (t.localHom hV hfU (f.pullback U a)).1 z =
      (f.localPullback t t' hW hV hfV (t'.localHom hW hU a)).1 z := by
    have e : (t'.triv W hW).symm (t'.localHom hW hU a) = S.restrict hU a :=
      AlgEquiv.symm_apply_apply _ _
    change _ = (t.localHom hV hfV
      (f.pullback (chartPreimage t'.chart W) ((t'.triv W hW).symm (t'.localHom hW hU a)))).1 z
    rw [e, f.pullback_restrict, t.localHom_restrict hV hfU _ le_rfl]
  let ev : grassmannFunctions T.evenDim T.oddDim V →ₐ[ℝ] ExteriorAlgebra ℝ (Fin T.oddDim → ℝ) :=
    (Pi.evalAlgHom ℝ (fun _ : V => ExteriorAlgebra ℝ (Fin T.oddDim → ℝ)) z).comp (Subalgebra.val _)
  have hn : (fun i => f.pointPullback t t' hW hV hfV z (NilpotentTaylor.coord W i) -
      algebraMap ℝ _ (f.bodyMap t t' hV hfV z i)) =
        fun i => ev (f.nilPullback t t' hW hV hfV i) := by
    funext i
    rw [nilPullback, map_sub, ← algebraMapInv_coordPullback f t t' hW hV hfV]
    rfl
  rw [h₁, eq_sum_coeffFunction (t'.localHom hW hU a)]
  simp only [map_sum, map_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    MulMemClass.coe_mul,
    Pi.mul_apply, Finsupp.coe_finsetSum]
  refine Finset.sum_congr rfl fun I _ => ?_
  change (grassmannBasis T.oddDim).repr (f.pointPullback t t' hW hV hfV z _ * _) s = _
  rw [NilpotentTaylor.apply_eq_sum _ _ (f.bodyMap_mem t t' hV hfV z)
    (f.algebraMapInv_pointPullback t t' hW hV hfV z), Finset.sum_mul]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hn, ← NilpotentTaylor.map_wordProd ev, ← t'.coefficient_eq_extendZero hW hU I a,
    smul_mul_assoc, map_smul, Finsupp.smul_apply,
    smul_eq_mul, pullbackWeight]
  show _ = ((m.factorial : ℝ)⁻¹ * _) * _
  rw [mul_right_comm]
  rfl

end Hom

end Supermanifold

end
