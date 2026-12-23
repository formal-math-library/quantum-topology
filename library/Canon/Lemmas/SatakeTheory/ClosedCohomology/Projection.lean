import Canon.Lemmas.SatakeTheory.ClosedCohomology.Restriction

/-!
# The projection formula for classes of closed subsets

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties with a fundamental class, and let a
class `x` on a closed subset of `X` be the restriction of a class `x'` on one of `Y`. The Gysin map
takes cup products by `x` to cup products by `x'`.

## Main results

* `SatakeTheory.IsRestriction.eq_gysinMap`: the projection formula.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

section Generic

variable {C D : Type*} [Category C] [Abelian C] [HasExt C] [HasDerivedCategory C] [Category D]
  [Abelian D] [HasExt D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {d : ℕ}

/-- A class into an image composed with the image of a class, in the derived category. -/
theorem comp_mapExactFunctor_eq {A M : C} {B : D} (c : Ext B (F.obj A) d) {i j : ℤ} {l m : ℕ}
    (hl : (l : ℤ) = i) (hm : (m : ℤ) = j) (h : i + d = j) (h' : d + l = m)
    (φ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj M) i) :
    c.comp ((Ext.homEquiv.symm (hl.symm ▸ φ) : Ext A M l).mapExactFunctor F) h' =
      Ext.homEquiv.symm (hm.symm ▸ (ShiftedHom.comp (c.hom ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦(d : ℤ)⟧' )
          (φ.map F.mapDerivedCategory) h ≫
            ((F.mapDerivedCategorySingleFunctor 0).hom.app M)⟦j⟧' )) := by
  subst hl hm
  obtain ⟨x, rfl⟩ := (Ext.homEquiv (X := A) (Y := M) (n := l)).surjective φ
  refine Ext.homEquiv.injective (Eq.trans ?_ (Ext.homEquiv.apply_symm_apply _).symm)
  change (c.comp ((Ext.homEquiv.symm (Ext.homEquiv x)).mapExactFunctor F) h').hom = _
  rw [Equiv.symm_apply_apply, Ext.comp_hom, Ext.mapExactFunctor_hom]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  congr 3
  exact ((shiftFunctorAdd' (DerivedCategory _) (l : ℤ) (d : ℤ) (m : ℤ) (by omega)).inv.naturality
    ((F.mapDerivedCategorySingleFunctor 0).hom.app M))

/-- Composition of a class with the image of another one, when the first restricts. -/
theorem comp_comp_map_of_eq {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {K N : C} {K' Q : D} {d a b b' c c' s : ℤ}
    {x' : ShiftedHom K' K' a} {x : ShiftedHom K K a} {r : ShiftedHom K' (G.obj K) d}
    (hs : d + a = s) (hx : x'.comp r hs = r.comp (x.map G) ((add_comm a d).trans hs))
    (f : ShiftedHom K N b) (q : G.obj N ⟶ Q) (h₁ : b + d = c) (h₂ : c + a = c') (h₃ : b + a = b')
    (h₄ : b' + d = c') :
    x'.comp (r.comp (f.map G) h₁ ≫ q⟦c⟧' ) h₂ = r.comp ((x.comp f h₃).map G) h₄ ≫ q⟦c'⟧' := by
  have h₅ : x'.comp (r.comp (f.map G) h₁ ≫ q⟦c⟧' ) h₂ =
      x'.comp (r.comp (f.map G) h₁) h₂ ≫ q⟦c'⟧' := by
    simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
    congr 4
    exact (shiftFunctorAdd' D c a c' h₂).inv.naturality q
  rw [h₅, ← ShiftedHom.comp_assoc x' r (f.map G) hs h₁ (by omega), hx, ShiftedHom.map_comp,
    ShiftedHom.comp_assoc r (x.map G) (f.map G) _ h₃ (by omega)]

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left] {Z : Set X.left} {hZ : IsClosed Z} {Z' : Set Y.left}
  {hZ' : IsClosed Z'} {d : ℕ}
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}

/-- The class on `Z'` with coefficients in the image of a module given by a class on `Z`. -/
def imageClass (r : ShiftedHom (constantComplex Y hZ')
      ((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ)) (d : ℤ))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {i : ℤ}
    (f : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i) {j : ℤ} (h : i + d = j) :
    ShiftedHom (constantComplex Y hZ') ((singleFunctor _ 0).obj ((pushforwardDModule g).obj M)) j :=
  ShiftedHom.comp r (f.map (pushforwardDModule g).mapDerivedCategory) h ≫
    (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).hom.app M)⟦j⟧'

/-- The Gysin map takes the class of a class on `Z` to that of its image. -/
theorem gysinMap_eq_ambientClass
    (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))
    (hγ : IsFundamentalClass γ) {r : ShiftedHom (constantComplex Y hZ')
      ((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ)) (d : ℤ)}
    (hr : toConstantComplex Y hZ' ≫ r = γ.hom ≫
      (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).inv.app _ ≫
        (pushforwardDModule g).mapDerivedCategory.map (toConstantComplex X hZ))⟦(d : ℤ)⟧' )
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}
    {h : (pointPushforward X e).obj M}
    {n : ℕ} {f : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) ((n : ℤ) + e)}
    (hf : ambientClass n f = h n) :
    ((gysinMap γ e).app M).hom h (n + d) =
      ambientClass (n + d) (imageClass r f (show _ = ((n + d : ℕ) : ℤ) + e by omega)) := by
  have hdeg : (n : ℤ) + e + d = ((n + d : ℕ) : ℤ) + e := by omega
  refine funext fun ⟨m, hm⟩ => ?_
  by_cases hd : d ≤ m
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hl : (l : ℤ) = (n : ℤ) + e := by omega
    refine (gysinMap_apply_part g γ h n _ ⟨l, hl⟩ rfl).trans ?_
    rw [← hf]
    refine (comp_mapExactFunctor_eq (pushforwardDModule g) (gysinClassPart γ (n + d) n) hl hm
      hdeg rfl _).trans (congrArg (fun z => extOfHom k
        (structureModuleOfDim Y (n + d)) ((pushforwardDModule g).obj M) _ z ⟨d + l, hm⟩) ?_)
    have h₁ := toConstantComplex_comp_map hZ hZ' hr f hdeg
    have h₂ := comp_shiftedHom_map _ (ι_comp_shiftedClass hc (γ := γ) n)
      (toConstantComplex X hZ ≫ f) hdeg
    refine (congrArg (· ≫ _) (h₂.symm.trans (congrArg (_ ≫ ·) h₁.symm))).trans ?_
    simp only [imageClass, Category.assoc]
  · have := CupTransfer.subsingleton_ext_of_lt hγ n M (not_le.1 hd)
    exact Subsingleton.elim _ _

/-- **The projection formula**: the Gysin map takes the cup product by the restriction of a class
to the cup product by the class. -/
theorem IsRestriction.eq_gysinMap [IsAlgClosed k] (hsub : ∀ x ∈ Z, g.left x ∈ Z')
    (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))
    (hγ : IsFundamentalClass γ) {a : ℕ} {x' : closedCohomology Y hZ' a}
    {x : closedCohomology X hZ a} (hx : IsRestriction γ x' x)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}
    {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} (hh : IsCupProduct x h h')
    {w : (pointPushforward Y (e + a)).obj ((pushforwardDModule g).obj M)}
    (hw : IsCupProduct x' (((gysinMap γ e).app M).hom h) w) :
    w = ((gysinMap γ (e + a)).app M).hom h' := by
  obtain ⟨hN, hN'⟩ := image_constantComplex (g := g) hZ hZ' hsub (d : ℤ)
  obtain ⟨r, hr⟩ := (bijective_toConstantComplex_comp hN hN').2 _
  refine funext fun p => ?_
  by_cases hp : p < d
  · have hM : IsZeroOn M (g.left ⁻¹ᵁ dimensionLocus Y p) := isZeroOn_of_isZero_stalkAb
      fun x hx => ((preimage_dimensionLocus_eq_bot hc hp).le hx).elim
    exact funext fun m => (subsingleton_ext_pushforward_of_isZeroOn g hM m.1).elim _ _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hp)
    obtain ⟨f, hf⟩ := (hh n).1
    refine ((hw (n + d)).2 _ (gysinMap_eq_ambientClass hc hγ hr hf).symm).symm.trans
      (Eq.trans ?_ (gysinMap_eq_ambientClass hc hγ hr ((hh n).2 f hf)).symm)
    refine congrArg (ambientClass (n + d)) ?_
    exact comp_comp_map_of_eq (pushforwardDModule g).mapDerivedCategory rfl (hx r hr) f _ _ _ _ _

end SatakeTheory

end
