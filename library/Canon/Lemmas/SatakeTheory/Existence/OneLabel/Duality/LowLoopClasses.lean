import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LowClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopSpaces
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.OrbitLineRestrict

/-!
# No low classes on the spaces of graphs of loops

Vanishing of the classes out of an external product that lives on open parts of two spaces passes to
these parts.  So on the components of the graphs of loops too there are no classes from a product of
two lifts to an inverse image along the composition in degrees below the relative dimension less
that of the jets.

## Main results

* `SatakeTheory.subsingleton_ext_pull_product`: vanishing passes to open parts.
* `SatakeTheory.IsSelfDual.subsingleton_ext_loopPair`: no low classes on the components.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsSatake LanglandsStatement

namespace SatakeTheory

/-- Vanishing of classes depends on the two objects up to isomorphism. -/
theorem subsingleton_ext_congr {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A A' B B' : C} (e : A ≅ A') (f : B ≅ B') {n : ℕ} [Subsingleton (Ext A B n)] :
    Subsingleton (Ext A' B' n) := by
  refine Function.Surjective.subsingleton (f := fun x : Ext A B n =>
    (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n)) fun y =>
      ⟨(Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ f.inv) (add_zero n)) (zero_add n), ?_⟩
  simp [Ext.comp_assoc_of_third_deg_zero]

attribute [local instance] SheafOfModules.hasExt

section Open

variable {k : Type u} [Field k] [CharZero k] {P P' Q Q' U U' : SmoothSpace k} {i : P' ⟶ P}
  {j : Q' ⟶ Q} {u : U' ⟶ U} {A : P.Modules} {B : Q.Modules} {K : U.Modules} {q : ℕ}

/-- Vanishing of the classes out of a module that lives on an open part passes to this part. -/
theorem subsingleton_ext_pull (i : P' ⟶ P) [IsOpenImmersion i.map.left] {A K : P.Modules}
    (hA : ∀ x, x ∉ Set.range i.map.left →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf P.toOver) x).obj A))
    [Subsingleton (Ext A K q)] : Subsingleton (Ext (((smoothPullbackSystem k).pull i).obj A)
      (((smoothPullbackSystem k).pull i).obj K) q) := by
  have : Subsingleton (Ext ((restrictDModules i.map).obj A) ((restrictDModules i.map).obj K) q) :=
    (bijective_mapExtAddHom_restrictDModules i.map A hA K q).2.subsingleton
  exact subsingleton_ext_congr ((sheafTensorTransferIso i.map).app A).symm
    ((sheafTensorTransferIso i.map).app K).symm

variable (i j) in
/-- The underlying map of a product of maps. -/
theorem map_tmap : ((smoothExternalSystem k).tmap i j).map = prod.map i.map j.map :=
  congrArg SmoothSpace.Hom.map (tmap_eq_prodMap i j)

variable (i j) in
/-- Products of open immersions are open immersions. -/
theorem isOpenImmersion_tmap [IsOpenImmersion i.map.left] [IsOpenImmersion j.map.left] :
    IsOpenImmersion ((smoothExternalSystem k).tmap i j).map.left := by
  rw [map_tmap]
  exact prop_prod_map_left @IsOpenImmersion.{u} _ _ inferInstance inferInstance

omit [CharZero k] in
/-- Vanishing of classes on equal spaces. -/
theorem subsingleton_ext_of_heq {X : Over (Spec (CommRingCat.of k))} (e : X = P.toOver)
    {A K : SheafOfModules.{u} (differentialOperatorSheaf X)} {A' K' : P.Modules} (hA : HEq A A')
    (hK : HEq K K') (h : Subsingleton (Ext A K q)) : Subsingleton (Ext A' K' q) := by
  subst e
  cases hA
  cases hK
  exact h

/-- Vanishing of classes out of an external product, in the system. -/
theorem subsingleton_ext_of_externalProduct {X Y : Over (Spec (CommRingCat.of k))}
    (hX : X = P.toOver) (hY : Y = Q.toOver)
    {A' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {B' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hA : HEq A' A) (hB : HEq B' B)
    {μ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
    (hK : HEq K' (((smoothPullbackSystem k).pull μ).obj K))
    (h : Subsingleton (Ext (((externalProduct X Y).obj A').obj B') K' q)) :
    Subsingleton (Ext ((((smoothExternalSystem k).ext P Q).obj A).obj B)
      (((smoothPullbackSystem k).pull μ).obj K) q) := by
  subst hX hY
  cases hA
  cases hB
  exact subsingleton_ext_of_heq (X := P.toOver ⨯ Q.toOver) rfl .rfl hK h

variable (hA : ∀ x, x ∉ Set.range i.map.left →
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf P.toOver) x).obj A))
  (hB : ∀ x, x ∉ Set.range j.map.left →
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Q.toOver) x).obj B))

include hA hB

/-- A product of modules that live on the ranges of two maps lives on that of their product. -/
theorem isZero_stalkAb_ext {x} (hx : x ∉ Set.range ((smoothExternalSystem k).tmap i j).map.left) :
    IsZero ((SheafOfModules.stalkAb _ x).obj
      ((((smoothExternalSystem k).ext P Q).obj A).obj B)) := by
  rcases not_and_or.1 fun h' => hx ((congrArg (fun f => x ∈ Set.range f.left) (map_tmap i j)).mpr
    ((range_prod_map_left i.map j.map).ge h')) with h | h
  · exact isZero_stalkAb_externalProduct_apply _ _ (.inl (hA _ h))
  · exact isZero_stalkAb_externalProduct_apply _ _ (.inr (hB _ h))

/-- **Vanishing of the classes out of a product that lives on open parts passes to these parts.** -/
theorem subsingleton_ext_pull_product [IsOpenImmersion i.map.left] [IsOpenImmersion j.map.left]
    {μ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U}
    {μ' : ((smoothExternalSystem k).tensor.obj P').obj Q' ⟶ U'}
    (hμ : (smoothExternalSystem k).tmap i j ≫ μ = μ' ≫ u)
    (h : Subsingleton (Ext ((((smoothExternalSystem k).ext P Q).obj A).obj B)
      (((smoothPullbackSystem k).pull μ).obj K) q)) :
    Subsingleton (Ext ((((smoothExternalSystem k).ext P' Q').obj
        (((smoothPullbackSystem k).pull i).obj A)).obj (((smoothPullbackSystem k).pull j).obj B))
      (((smoothPullbackSystem k).pull μ').obj (((smoothPullbackSystem k).pull u).obj K)) q) := by
  have := isOpenImmersion_tmap i j
  have h := subsingleton_ext_pull ((smoothExternalSystem k).tmap i j)
    (K := ((smoothPullbackSystem k).pull μ).obj K) (q := q) fun _ => isZero_stalkAb_ext hA hB
  have h₁ := isIso_theta i j A B
  have h₂ := isIso_compMap_app ((smoothExternalSystem k).tmap i j) μ hμ K
  have h₃ := isIso_compMap_app μ' u rfl K
  exact @subsingleton_ext_congr _ _ _ _ _ _ _ _ (@asIso _ _ _ _ _ h₁)
    ((@asIso _ _ _ _ _ h₂).symm ≪≫ @asIso _ _ _ _ _ h₃) q h

end Open

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a b c : ℕ}

/-- The lifts live on the component of the graphs of loops. -/
theorem IsSelfDual.isZero_stalkAb_graphLift (hρ : IsSelfDual ρ) (hab : a ≤ b)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    {x : (graphAmbient ρ a b).left} (hx : x ∉ Set.range (loopι ρ a b).map.left) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf (graphAmbient ρ a b)) x).obj
      ((graphLift ρ a b).obj A)) :=
  Semipurity.isZero_stalkAb_of_isZeroOn
    (isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b A)) fun h =>
      hx ((loopPart ρ a b).range_ι.ge ((hρ.loopPart_spec hab).2.2 h))

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}

variable (hρ : IsSelfDual ρ) (hG : HopfAlgebra.IsReductive k H)
  (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) (hab : a ≤ b) (hbc : b ≤ c)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : windowModules ρ P b c A) (hB : windowModules ρ P a b B)
  {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))}
  (hK : IsHolonomicDModule K) {q : ℕ}
  (hq : q < 2 * (b ^ 2 + a * b + (b - a) * c) * ∑ j, ρ.size j ^ 2 - jetsDimension k H (2 * b))

include hρ hG hdec hab hbc hA hB hK hq

attribute [local instance] smooth_graphAmbient smooth_prod smooth_graphComp in
/-- No low classes on the graph ambients. -/
theorem IsSelfDual.subsingleton_ext_liftProduct :
    Subsingleton (Ext (liftProduct ρ a b c A B) (transferPullback (graphComp ρ a b c) K) q) := by
  let (Y : Over (Spec (CommRingCat.of k))) := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have h (x : Ext (liftProduct ρ a b c A B) (transferPullback (graphComp ρ a b c) K) q) :
      x.hom = 0 := by
    refine hρ.eq_zero_of_windowModules hG hdec hab hbc hA hB hK ?_ x.hom
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h := Nat.add_lt_of_lt_sub hq
    rw [Nat.add_sub_cancel_left] at h
    zify at h
    push_cast
    linear_combination h
  exact ⟨fun x y => Ext.ext ((h x).trans (h y).symm)⟩

/-- **No low classes on the components of the graphs of loops.** -/
theorem IsSelfDual.subsingleton_ext_loopPair :
    Subsingleton (Ext ((((smoothExternalSystem k).ext _ _).obj
        (((smoothPullbackSystem k).pull (loopι ρ b c)).obj ((graphLift ρ b c).obj A))).obj
          (((smoothPullbackSystem k).pull (loopι ρ a b)).obj ((graphLift ρ a b).obj B)))
      (((smoothPullbackSystem k).pull (loopMult hρ hab hbc)).obj
        (((smoothPullbackSystem k).pull (loopι ρ a c)).obj K)) q) :=
  subsingleton_ext_pull_product (fun _ => hρ.isZero_stalkAb_graphLift hbc A)
    (fun _ => hρ.isZero_stalkAb_graphLift hab B)
    ((congrArg (· ≫ _) (tmap_eq_prodMap _ _)).trans (loopMult_loopι hρ hab hbc).symm)
    (subsingleton_ext_of_externalProduct (X := graphAmbient ρ b c) (Y := graphAmbient ρ a b) rfl rfl
      .rfl .rfl .rfl (hρ.subsingleton_ext_liftProduct hG hdec hab hbc hA hB hK hq))

end SatakeTheory

end
