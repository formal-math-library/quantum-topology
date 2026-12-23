import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Restriction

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

open ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

section Generic

variable {C D : Type*} [Category C] [Abelian C] [HasExt C] [HasDerivedCategory C] [Category D]
  [Abelian D] [HasExt D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {d : ℕ}

/-- The image of a map to a module, after a map to an image. -/
def compImage {K : DerivedCategory C} {K' : DerivedCategory D} {M : C} {p i j : ℤ}
    (r : ShiftedHom K' (F.mapDerivedCategory.obj K) p)
    (f : ShiftedHom K ((singleFunctor C 0).obj M) i) (h : i + p = j) :
    ShiftedHom K' ((singleFunctor D 0).obj (F.obj M)) j :=
  r.comp (f.map F.mapDerivedCategory) h ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app M)⟦j⟧'

/-- A class into an image composed with the image of a class, in the derived category. -/
theorem comp_mapExactFunctor_eq {A M : C} {B : D} (c : Ext B (F.obj A) d) {i j : ℤ} {l m : ℕ}
    (hl : (l : ℤ) = i) (hm : (m : ℤ) = j) (h : i + d = j) (h' : d + l = m)
    (φ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj M) i) :
    c.comp ((Ext.homEquiv.symm (hl.symm ▸ φ) : Ext A M l).mapExactFunctor F) h' =
      Ext.homEquiv.symm (hm.symm ▸ compImage F (CupTransfer.overImage F c) φ h) := by
  subst hl hm
  obtain ⟨x, rfl⟩ := (Ext.homEquiv (X := A) (Y := M) (n := l)).surjective φ
  refine Ext.homEquiv.injective (Eq.trans ?_ (Ext.homEquiv.apply_symm_apply _).symm)
  change (c.comp ((Ext.homEquiv.symm (Ext.homEquiv x)).mapExactFunctor F) h').hom = _
  rw [Equiv.symm_apply_apply]
  exact (CupTransfer.overImage_comp_map F h' c x).symm

/-- The image of a class that comes from a complex, on a part. -/
theorem comp_mapExactFunctor_eq_of_eq_extendedClass {A A' M : C} {B B' : D}
    {γ : Ext B (F.obj A) d} {γ' : Ext B' (F.obj A') d} {i : A' ⟶ A} {j : B' ⟶ B}
    (hs : (singleFunctor D 0).map j ≫ CupTransfer.overImage F γ = CupTransfer.overImage F γ' ≫
      (F.mapDerivedCategory.map ((singleFunctor C 0).map i))⟦(d : ℤ)⟧' )
    {K : DerivedCategory C} {K' : DerivedCategory D} {t : (singleFunctor C 0).obj A ⟶ K}
    {t' : (singleFunctor D 0).obj B ⟶ K'} {r : ShiftedHom K' (F.mapDerivedCategory.obj K) (d : ℤ)}
    (hr : t' ≫ r = extendedClass F γ t) {p q : ℤ} {l m : ℕ} (hl : (l : ℤ) = p) (hm : (m : ℤ) = q)
    (h : p + d = q) (h' : d + l = m) (f : ShiftedHom K ((singleFunctor C 0).obj M) p) :
    γ'.comp ((Ext.homEquiv.symm (hl.symm ▸ (singleFunctor C 0).map i ≫ t ≫ f) :
        Ext A' M l).mapExactFunctor F) h' =
      Ext.homEquiv.symm (hm.symm ▸ (singleFunctor D 0).map j ≫ t' ≫ compImage F r f h) := by
  subst hl hm
  refine (comp_mapExactFunctor_eq F γ' rfl rfl h h' _).trans (congrArg Ext.homEquiv.symm ?_)
  have h₁ := comp_comp_map_of_eq_extendedClass hr f h
  have h₂ := comp_shiftedHom_map _ hs (t ≫ f) h
  refine (congrArg (· ≫ _) (h₂.symm.trans (congrArg (_ ≫ ·) h₁.symm))).trans ?_
  simp only [compImage, Category.assoc]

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
  compImage (pushforwardDModule g) r f h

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
    have hs := ι_comp_shiftedClass (γ := γ) hc n
    have hr' := eq_extendedClass_iff.2 hr
    have key := comp_mapExactFunctor_eq_of_eq_extendedClass (pushforwardDModule g) (γ := γ)
      (γ' := gysinClassPart γ (n + d) n) hs hr' hl hm hdeg rfl f
    have h₀ := gysinMap_apply_part g γ h n ⟨d + l, hm⟩ ⟨l, hl⟩ rfl
    exact h₀.trans ((congrArg (fun z : IntExt (structureModuleOfDim X n) M (n + e) =>
      (gysinClassPart γ (n + d) n).comp ((z ⟨l, hl⟩).mapExactFunctor _) rfl) hf.symm).trans key)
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
    have h₁ := gysinMap_eq_ambientClass hc hγ hr hf
    have h₂ := gysinMap_eq_ambientClass (e := e + a) (h := h') hc hγ hr ((hh n).2 f hf)
    refine ((hw (n + d)).2 _ h₁.symm).symm.trans (Eq.trans ?_ h₂.symm)
    refine congrArg (ambientClass (n + d)) ?_
    have hr' := eq_extendedClass_iff.2 hr
    have hx' := forall_eq_extendedClass hx
    exact comp_comp_map_of_eq (pushforwardDModule g).mapDerivedCategory rfl (hx' r hr') f _ _ _ _ _

end SatakePackage.SatakeTheory

end
