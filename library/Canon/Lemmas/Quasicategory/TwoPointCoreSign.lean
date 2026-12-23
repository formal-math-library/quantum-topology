import Canon.Lemmas.Quasicategory.TwoPointCore

/-!
# The sign of a self-equivalence of the core with two points

A continuous self-map of the realisation of `SSet.twoPointCore` acts on the two components:
`SSet.twoPointCore.sep_apply` says that the component of the image of a point depends only on
the component of the point. For a self-homotopy-equivalence the action is a permutation, and
`SSet.twoPointCore.signHom` is its sign: a continuous homomorphism from the monoid of
self-homotopy-equivalences to the group `{1, -1}`, with the value `-1` on the swap.
-/

universe u

noncomputable section

open CategoryTheory Opposite Simplicial

namespace SSet

/-- Two maps out of the realisation of a simplicial set that agree on every simplex are
equal. -/
theorem toTop_hom_ext {X : SSet.{u}} {T : TopCat.{u}} {F G : toTop.obj X ⟶ T}
    (h : ∀ (n : SimplexCategory) (σ : X.obj (op n)),
      toTop.map (yonedaEquiv.symm σ) ≫ F = toTop.map (yonedaEquiv.symm σ) ≫ G) : F = G := by
  apply (sSetTopAdj.homEquiv X T).injective
  ext n σ
  induction n using Opposite.rec with
  | op n =>
    have h' := congrArg (sSetTopAdj.homEquiv _ T) (h n σ)
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left] at h'
    have h2 := congrArg yonedaEquiv h'
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h2

/-- The realisation of a standard simplex is path-connected. -/
instance (n : SimplexCategory) : PathConnectedSpace (toTop.obj (stdSimplex.{u}.obj n)) :=
  (TopCat.homeoOfIso (toTopSimplex.{u}.app n)).symm.surjective.pathConnectedSpace
    (TopCat.homeoOfIso (toTopSimplex.{u}.app n)).symm.continuous

namespace twoPointCore

/-- Every vertex of the core is one of the two. -/
theorem eq_vtx (v : twoPointCore _⦋0⦌) : v = vtx (v.1.obj 0).as :=
  Subtype.ext (ComposableArrows.ext₀ rfl)

/-- The component of the image of a point under a continuous self-map of the realisation
depends only on the component of the point. -/
theorem sep_apply (f : toTop.obj twoPointCore ⟶ toTop.obj twoPointCore)
    (x : toTop.obj twoPointCore) : sep (f x) = sep (f (pt (sep x))) := by
  have key : f ≫ sep = sep ≫ TopCat.ofHom
      (⟨fun a => sep (f (pt a)), continuous_of_discreteTopology⟩ : C(Fin 2, Fin 2)) := by
    refine toTop_hom_ext fun n σ => ConcreteCategory.hom_ext _ _ fun y => ?_
    let y₀ : toTop.obj (stdSimplex.{0}.obj n) :=
      toTop.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ n 0)) default
    have hy₀ : toTop.map (yonedaEquiv.symm σ) y₀ = pt (σ.1.obj 0).as := by
      have e : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ n 0) ≫ yonedaEquiv.symm σ =
          yonedaEquiv.symm (vtx (σ.1.obj 0).as) := by
        rw [SSet.yonedaEquiv_symm_naturality_left]
        exact congrArg _ (eq_vtx _)
      change (toTop.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ n 0)) ≫
        toTop.map (yonedaEquiv.symm σ)) default = _
      rw [← Functor.map_comp, e]
      rfl
    have h1 : sep (f (toTop.map (yonedaEquiv.symm σ) y)) =
        sep (f (toTop.map (yonedaEquiv.symm σ) y₀)) :=
      PreconnectedSpace.constant inferInstance
        (sep.hom.continuous.comp (f.hom.continuous.comp
          (toTop.map (yonedaEquiv.symm σ)).hom.continuous))
    have h2 : sep (toTop.map (yonedaEquiv.symm σ) y) =
        sep (toTop.map (yonedaEquiv.symm σ) y₀) :=
      PreconnectedSpace.constant inferInstance
        (sep.hom.continuous.comp (toTop.map (yonedaEquiv.symm σ)).hom.continuous)
    show sep (f (toTop.map (yonedaEquiv.symm σ) y)) =
      sep (f (pt (sep (toTop.map (yonedaEquiv.symm σ) y))))
    rw [h1, h2, hy₀, sep_pt]
  exact ConcreteCategory.congr_hom key x


/-- The action of a self-equivalence on the two components: the component of the image of the
point `pt a`. -/
def perm (f : ContinuousMap.HomotopyAut (toTop.obj twoPointCore)) (a : Fin 2) : Fin 2 :=
  sep (f.1 (pt a))

/-- The action on the two components of a product of self-equivalences is the composite of the
actions. -/
theorem perm_mul (f g : ContinuousMap.HomotopyAut (toTop.obj twoPointCore)) (a : Fin 2) :
    perm (f * g) a = perm f (perm g a) :=
  sep_apply (TopCat.ofHom f.1) (g.1 (pt a))

/-- A self-equivalence permutes the two components. -/
theorem perm_injective (f : ContinuousMap.HomotopyAut (toTop.obj twoPointCore)) :
    Function.Injective (perm f) := by
  obtain ⟨e, he⟩ := f.2
  obtain ⟨F⟩ := e.left_inv
  have key : ∀ a : Fin 2, sep (e.invFun (pt (perm f a))) = a := fun a => by
    have hc : Continuous fun t : unitInterval => sep (F (t, pt a)) :=
      sep.hom.continuous.comp
        (F.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
    simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one,
      ContinuousMap.comp_apply, ContinuousMap.id_apply] at h
    have h2 : e.toFun (pt a) = f.1 (pt a) := by rw [he]
    rw [h2, sep_pt] at h
    exact (sep_apply (TopCat.ofHom e.invFun) (f.1 (pt a))).symm.trans h
  intro a b hab
  rw [← key a, ← key b, hab]

/-- For two distinct elements `x`, `y` of `Fin 2` and an element `b`, the sign of the choice of `x`
for `b = 0` and of `y` otherwise is the sign of `x` times the sign of `b`, where `0` has the sign
`1` and `1` the sign `-1`. -/
theorem sign_mul_aux (x y b : Fin 2) (hxy : x ≠ y) :
    (if (if b = 0 then x else y) = 0 then (1 : ℤˣ) else -1) =
      (if x = 0 then 1 else -1) * if b = 0 then 1 else -1 := by
  revert x y b
  decide

/-- The sign of a self-equivalence of the core with two points: `1` if it keeps the two
components and `-1` if it exchanges them. It is a homomorphism to the group `{1, -1}`. -/
def signHom : ContinuousMap.HomotopyAut (toTop.obj twoPointCore) →* ℤˣ where
  toFun f := if sepAut f = 0 then 1 else -1
  map_one' := by rw [sepAut_one]; rfl
  map_mul' f g := by
    have h : sepAut (f * g) = perm f (sepAut g) := perm_mul f g 0
    have h01 : perm f 0 ≠ perm f 1 := fun h => absurd (perm_injective f h) (by decide)
    have hb : perm f (sepAut g) = if sepAut g = 0 then perm f 0 else perm f 1 := by
      rcases Fin.exists_fin_two.1 ⟨sepAut g, rfl⟩ with hb | hb <;> rw [hb] <;> simp
    rw [h, hb]
    exact sign_mul_aux _ _ _ h01

/-- The sign of a self-equivalence `f` is `1` if `sepAut f = 0` and `-1` otherwise. -/
theorem signHom_apply (f : ContinuousMap.HomotopyAut (toTop.obj twoPointCore)) :
    signHom f = if sepAut f = 0 then 1 else -1 :=
  rfl

/-- The sign is continuous. -/
theorem continuous_signHom : Continuous signHom :=
  (continuous_of_discreteTopology (f := fun a : Fin 2 => if a = 0 then (1 : ℤˣ) else -1)).comp
    continuous_sepAut

/-- The sign of the swap is `-1`. -/
theorem signHom_swapAut : signHom swapAut = -1 := by
  rw [signHom_apply, sepAut_swapAut]
  rfl

end twoPointCore

end SSet

end
