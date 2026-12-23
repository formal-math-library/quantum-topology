import Canon.Lemmas.Quasicategory.CoreNerve
import Canon.Lemmas.Topology.HomotopyAutAction
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The core of the discrete category on two objects

The core `SSet.twoPointCore` of the nerve of the discrete category on `Fin 2`, with the two
points `pt 0`, `pt 1` of its realisation, a continuous map `sep` to `Fin 2` that tells them
apart, and the swap of the two objects: an involution `swap` of the core, the homeomorphism
`swapTop` of the realisation and the element `swapAut` of its monoid of
self-homotopy-equivalences, which the continuous map `sepAut` tells apart from the identity.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace SSet

/-- The core of the nerve of the discrete category on `Fin 2`. -/
abbrev twoPointCore : SSet.{0} := (coherentCore (nerve (Discrete (Fin 2)))).toSSet

namespace twoPointCore

/-- The swap of the two objects of the discrete category on `Fin 2`. -/
def swapFun : Discrete (Fin 2) ⥤ Discrete (Fin 2) :=
  Discrete.functor fun i => Discrete.mk (Equiv.swap (0 : Fin 2) 1 i)

/-- The swap on the core: the nerve of `swapFun`, which keeps the core. -/
def swap : twoPointCore ⟶ twoPointCore :=
  Subcomplex.lift ((coherentCore (nerve (Discrete (Fin 2)))).ι ≫ nerveMap swapFun)
    (by
      rintro m _ ⟨τ, rfl⟩
      exact coherentCoreNerve.mem_of_isoEdges _ (fun _ _ _ => inferInstance))

/-- The swap on the core is an involution. -/
theorem swap_swap : swap ≫ swap = 𝟙 twoPointCore := by
  ext m σ
  apply Subtype.ext
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  show swapFun.obj (swapFun.obj (σ.1.obj i)) = σ.1.obj i
  generalize σ.1.obj i = x
  exact Discrete.ext (Equiv.swap_apply_self _ _ _)

/-- The vertex `a` of the core. -/
def vtx (a : Fin 2) : twoPointCore _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (Discrete.mk a),
    coherentCoreNerve.mem_of_isoEdges _ (fun _ _ _ => inferInstance)⟩

/-- The point of the realisation at the vertex `a`. -/
def pt (a : Fin 2) : toTop.obj twoPointCore :=
  toTop.map (yonedaEquiv.symm (vtx a)) default

/-- The swap sends the vertex `a` to the vertex `swap a`. -/
theorem swap_vtx (a : Fin 2) : swap.app _ (vtx a) = vtx (Equiv.swap (0 : Fin 2) 1 a) :=
  Subtype.ext (ComposableArrows.ext₀ rfl)

/-- The component of a simplex of the core: its first object (all its objects agree). -/
def sepK : twoPointCore ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of (Fin 2)) where
  app _ := TypeCat.ofHom fun σ => (σ.1.obj 0).as
  naturality m m' f := by
    ext σ
    show (σ.1.obj (f.unop.toOrderHom 0)).as = (σ.1.obj 0).as
    exact (Discrete.eq_of_hom (σ.1.map (homOfLE (Fin.zero_le _)))).symm

/-- The continuous map from the realisation to `Fin 2` adjoint to `sepK`. -/
def sep : toTop.obj twoPointCore ⟶ TopCat.of (Fin 2) :=
  (sSetTopAdj.homEquiv twoPointCore _).symm
    (sepK ≫ (TopCat.toSSetIsoConst (TopCat.of (Fin 2))).inv)

/-- The separating map sends the point of the vertex `a` to `a`: the two points of the
realisation are distinct. -/
theorem sep_pt (a : Fin 2) : sep (pt a) = a := by
  have h1 : toTop.map (yonedaEquiv.symm (vtx a)) ≫ sep =
      (sSetTopAdj.homEquiv _ _).symm (yonedaEquiv.symm (vtx a) ≫ sepK ≫
        (TopCat.toSSetIsoConst (TopCat.of (Fin 2))).inv) :=
    (Adjunction.homEquiv_naturality_left_symm _ _ _).symm
  have h2 := sSetTopAdj_homEquiv_stdSimplex_zero ((sSetTopAdj.homEquiv _ _).symm
    (yonedaEquiv.symm (vtx a) ≫ sepK ≫ (TopCat.toSSetIsoConst (TopCat.of (Fin 2))).inv))
  rw [Equiv.apply_symm_apply] at h2
  have h4 : (toTop.map (yonedaEquiv.symm (vtx a)) ≫ sep) default = a := by
    rw [h1]
    generalize (sSetTopAdj.homEquiv _ _).symm (yonedaEquiv.symm (vtx a) ≫ sepK ≫
        (TopCat.toSSetIsoConst (TopCat.of (Fin 2))).inv) = H at h2 ⊢
    have h3 := congrArg yonedaEquiv h2
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
    have h5 := congrArg TopCat.toSSetObj₀Equiv h3
    rw [yonedaEquiv_const, Equiv.apply_symm_apply] at h5
    exact h5.symm
  exact h4

/-- The swap of the realisation, a homeomorphism: the realisation of the involution `swap`. -/
def swapTop : toTop.obj twoPointCore ≃ₜ toTop.obj twoPointCore :=
  TopCat.homeoOfIso (toTop.mapIso ⟨swap, swap, swap_swap, swap_swap⟩)

/-- The swap of the realisation exchanges the points of the two vertices. -/
theorem swapTop_pt (a : Fin 2) : swapTop (pt a) = pt (Equiv.swap (0 : Fin 2) 1 a) := by
  have e : yonedaEquiv.symm (vtx a) ≫ swap =
      yonedaEquiv.symm (vtx (Equiv.swap (0 : Fin 2) 1 a)) :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, swap_vtx])
  change (toTop.map (yonedaEquiv.symm (vtx a)) ≫ toTop.map swap) default = _
  rw [← Functor.map_comp, e]
  rfl

/-- The swap of the realisation is an involution. -/
theorem swapTop_swapTop (x : toTop.obj twoPointCore) : swapTop (swapTop x) = x := by
  change (toTop.map swap ≫ toTop.map swap) x = x
  rw [← Functor.map_comp, swap_swap, CategoryTheory.Functor.map_id]
  rfl

/-- The swap, as an element of the monoid of self-homotopy-equivalences of the realisation. -/
def swapAut : ContinuousMap.HomotopyAut (toTop.obj twoPointCore) :=
  ContinuousMap.HomotopyAut.ofHomeomorph swapTop

/-- The swap is its own inverse in the monoid of self-homotopy-equivalences. -/
theorem swapAut_mul_self : swapAut * swapAut = 1 :=
  Subtype.ext (ContinuousMap.ext swapTop_swapTop)

/-- The component of the image of the first point under a self-map: a continuous map from the
monoid of self-homotopy-equivalences to the discrete space `Fin 2`. -/
def sepAut (f : ContinuousMap.HomotopyAut (toTop.obj twoPointCore)) : Fin 2 :=
  sep (f.1 (pt 0))

/-- The map `sepAut` is continuous. -/
theorem continuous_sepAut : Continuous sepAut :=
  sep.hom.continuous.comp (ContinuousMap.HomotopyAut.continuous_eval (pt 0))

/-- The map `sepAut` has the value `0` at the identity. -/
theorem sepAut_one : sepAut 1 = 0 :=
  sep_pt 0

/-- The map `sepAut` has the value `1` at the swap. -/
theorem sepAut_swapAut : sepAut swapAut = 1 := by
  have h : swapAut.1 (pt 0) = pt 1 := (swapTop_pt 0).trans (by rw [Equiv.swap_apply_left])
  exact (congrArg sep h).trans (sep_pt 1)

/-- The swap is not the identity of the monoid of self-homotopy-equivalences. -/
theorem swapAut_ne_one : swapAut ≠ 1 := fun h =>
  absurd ((sepAut_swapAut.symm.trans (congrArg sepAut h)).trans sepAut_one) (by decide)

/-- The continuous real function on the monoid of self-homotopy-equivalences with value `0` at
the identity and `1` at the swap. -/
def sepReal : C(ContinuousMap.HomotopyAut (toTop.obj twoPointCore), ℝ) :=
  ⟨fun f => ((sepAut f : Fin 2) : ℝ),
    (continuous_of_discreteTopology (f := fun a : Fin 2 => (a : ℝ))).comp continuous_sepAut⟩

/-- The function `sepReal` has the value `0` at the identity. -/
theorem sepReal_one : sepReal 1 = 0 := by
  show ((sepAut 1 : Fin 2) : ℝ) = 0
  rw [sepAut_one]
  simp

/-- The function `sepReal` has the value `1` at the swap. -/
theorem sepReal_swapAut : sepReal swapAut = 1 := by
  show ((sepAut swapAut : Fin 2) : ℝ) = 1
  rw [sepAut_swapAut]
  simp

end twoPointCore

end SSet

end
