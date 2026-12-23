import Canon.Lemmas.MainEquivalence.Isogeny.FullOnFunctions
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointShifts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.UnitEndomorphisms

/-!
# Functions of degree one

The functions of degree one on a prestack are the maps from its structure sheaf to the constant
sheaf in degree one.  They form a vector space over the endomorphisms of the structure sheaf of the
point, which is spanned by the generators if the functions are generated in degree one.  On the
local systems of rank one it is not zero: these contain a derived point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.DegreeOneFunctions W`: the functions of degree one.
* `SatakeTheory.MainEquivalence.pullDegreeOne f`: their restriction along `f`.
* `SatakeTheory.MainEquivalence.exists_span_eq_top`: they are spanned by the generators.
* `SatakeTheory.MainEquivalence.nontrivial_degreeOneFunctions_localSystems`: rank one.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, p. 13.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat InfinityFoundations
  MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RK1 LanglandsSpectral.RankOne SatakeTheory.Tori InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (IsZero comp_zero zero_comp)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W V U : Prestack k}

section

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

/-- The functions of degree one on a prestack, for the homological grading: the classes in
`H⁻¹(W, 𝒪)`.  They belong to the derived structure; on a classical prestack there is only zero. -/
abbrev DegreeOneFunctions (W : Prestack k) : Type _ :=
  unitSheaf W ⟶ (hoPullback (toPoint W)).obj ((unitSheaf (point k))⟦(-1 : ℤ)⟧)

variable (k) in
/-- The endomorphisms of the structure sheaf of the point. -/
abbrev Scalars : Type _ := (End (unitSheaf (point k)))ᵐᵒᵖ

/-- Scalars act on functions. -/
@[reducible] def moduleDegreeOne (W : Prestack k) : Module (Scalars k) (DegreeOneFunctions W) where
  smul c e := RK1.scalarEnd W c.unop ≫ e
  one_smul e := by
    change RK1.scalarEnd W (𝟙 _) ≫ e = e
    simp [RK1.scalarEnd]
  mul_smul a b e := by
    change RK1.scalarEnd W (a.unop ≫ b.unop) ≫ e =
      RK1.scalarEnd W a.unop ≫ RK1.scalarEnd W b.unop ≫ e
    simp [RK1.scalarEnd]
  smul_zero _ := comp_zero
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  add_smul a b e := by
    have := additive_hoPullback (toPoint W)
    have h (v w : unitSheaf (point k) ⟶ unitSheaf (point k)) :
        RK1.scalarEnd W (v + w) ≫ e = RK1.scalarEnd W v ≫ e + RK1.scalarEnd W w ≫ e := by
      simp [RK1.scalarEnd, Functor.map_add]
    exact h a.unop b.unop
  zero_smul e := by
    have := additive_hoPullback (toPoint W)
    change RK1.scalarEnd W 0 ≫ e = 0
    simp [RK1.scalarEnd]

variable (k) in
/-- The scalars are a field. -/
@[reducible] def divisionRingScalars : DivisionRing (Scalars k) :=
  have : Nontrivial (Scalars k) :=
    ⟨1, 0, fun h => id_unit_ne_zero_point k (congrArg MulOpposite.unop h)⟩
  DivisionRing.ofIsUnitOrEqZero fun a => by
    by_cases ha : a.unop = 0
    · exact .inr (MulOpposite.unop_injective ha)
    · have := isIso_of_ne_zero_point k a.unop ha
      exact .inl ((isUnit_iff_isIso a.unop).2 this).op

attribute [local instance] moduleDegreeOne divisionRingScalars

variable (k) in
/-- The scalars are of characteristic zero. -/
theorem natCast_scalars_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : Scalars k) ≠ 0 := fun h => by
  have h' : n • 𝟙 (unitSheaf (point k)) = 0 := by
    have := congrArg MulOpposite.unop h
    rw [MulOpposite.unop_natCast, ← nsmul_one] at this
    exact this
  have := isIso_nsmul_id_point (k := k) hn
  exact id_unit_ne_zero_point k ((cancel_epi (n • 𝟙 (unitSheaf (point k)))).1
    (by rw [h', zero_comp, zero_comp]))

/-- **Restriction** of functions of degree one. -/
def pullDegreeOne (f : W ⟶ V) : DegreeOneFunctions V →ₗ[Scalars k] DegreeOneFunctions W where
  toFun := pointClassPullback f
  map_add' := pointClassPullback_add f
  map_smul' c e := pointClassPullback_scalarEnd_comp f c.unop e

/-- Restrictions compose. -/
theorem pullDegreeOne_comp (f : W ⟶ V) (g : V ⟶ U) :
    pullDegreeOne (f ≫ g) = pullDegreeOne f ∘ₗ pullDegreeOne g :=
  LinearMap.ext fun e => (pointClassPullback_comp f g e).symm

variable (V) in
/-- Restriction along the identity. -/
theorem pullDegreeOne_id : pullDegreeOne (𝟙 V) = .id :=
  LinearMap.ext fun e => pointClassPullback_id e

/-- Restriction along a retraction is injective. -/
theorem injective_pullDegreeOne {f : W ⟶ V} {s : V ⟶ W} (h : s ≫ f = 𝟙 V) :
    Function.Injective (pullDegreeOne f) :=
  Function.LeftInverse.injective (g := pullDegreeOne s) fun e => by
    rw [← LinearMap.comp_apply, ← pullDegreeOne_comp, h, pullDegreeOne_id, LinearMap.id_apply]

/-- Restriction along a map with a full pullback is onto. -/
theorem surjective_pullDegreeOne (f : W ⟶ V) [(hoPullback f).Full] :
    Function.Surjective (pullDegreeOne f) := fun y => by
  obtain ⟨x, hx⟩ := (hoPullback f).map_surjective (eqToHom (hoPullback_obj_unitSheaf f) ≫ y ≫
    eqToHom (hoPullback_obj_base (toPoint_ext (f ≫ toPoint V) (toPoint W)) _).symm)
  refine ⟨x, ?_⟩
  change eqToHom (hoPullback_obj_unitSheaf f).symm ≫ (hoPullback f).map x ≫
    eqToHom (hoPullback_obj_base (toPoint_ext (f ≫ toPoint V) (toPoint W)) _) = y
  rw [hx]
  simp

/-- Functions of degree one as maps from the suspension of the structure sheaf. -/
theorem exists_degreeOneEquiv (W : Prestack k) : ∃ θ : DegreeOneFunctions W →+
    (((hoPullback (toPoint W)).obj (unitSheaf (point k)))⟦(1 : ℤ)⟧ ⟶
      (hoPullback (toPoint W)).obj (unitSheaf (point k))), Function.Bijective θ ∧
    ∀ (a : Scalars k) x, θ (a • x) = ((hoPullback (toPoint W)).map a.unop)⟦(1 : ℤ)⟧' ≫ θ x := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback (toPoint W)
  obtain ⟨θ, h, hs⟩ := exists_shiftEquiv (hoPullback (toPoint W)) (unitSheaf (point k))
    (hoPullback_obj_unitSheaf (toPoint W))
  exact ⟨θ, h, fun a x => hs a.unop x⟩

/-- **Functions of degree one are combinations of the generators.** -/
theorem exists_span_eq_top {r : ℕ} (h : FunctionsInDegreeOne W r) :
    ∃ v : Fin r → DegreeOneFunctions W, Submodule.span (Scalars k) (Set.range v) = ⊤ := by
  obtain ⟨θ, hθ, hs⟩ := exists_degreeOneEquiv W
  obtain ⟨v, hv⟩ := h.exists_sum
  choose w hw using fun j => hθ.2 (v j)
  refine ⟨w, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨b, hb⟩ := hv 1 one_pos (θ x)
  choose β hβ using fun j => (shiftFunctor _ (1 : ℤ)).map_surjective (b j)
  choose a ha using fun j => h.map_surjective (β j)
  have hx : x = ∑ j, (MulOpposite.op (a j) : Scalars k) • w j := hθ.1 (by
    rw [hb, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hs, hw, ← hβ, ← ha]; rfl)
  exact hx ▸ Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A map of degree one between structure sheaves gives functions. -/
theorem nontrivial_degreeOneFunctions (p : W ⟶ V)
    (h : ∃ v : (hoPullback p).obj ((unitSheaf V)⟦(1 : ℤ)⟧) ⟶ (hoPullback p).obj (unitSheaf V),
      v ≠ 0) : Nontrivial (DegreeOneFunctions W) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback p
  obtain ⟨θ, hθ, -⟩ := exists_degreeOneEquiv W
  have e : (hoPullback p).obj (unitSheaf V) =
      (hoPullback (toPoint W)).obj (unitSheaf (point k)) := by
    rw [← hoPullback_obj_unitSheaf (toPoint V), ← toPoint_ext (p ≫ toPoint V) (toPoint W),
      hoPullback_comp]
    rfl
  have key : ∀ {A B : hoFunctor.obj (QCoh W : SSet.{u + 1})}, A = B →
      (∃ v : A⟦(1 : ℤ)⟧ ⟶ A, v ≠ 0) → ∃ v : B⟦(1 : ℤ)⟧ ⟶ B, v ≠ 0 := by
    rintro A _ rfl h
    exact h
  obtain ⟨z, hz⟩ := key e ⟨((hoPullback p).commShiftIso (1 : ℤ)).inv.app _ ≫ v, fun h =>
    hv ((cancel_epi _).1 (h.trans comp_zero.symm))⟩
  obtain ⟨y, rfl⟩ := hθ.2 z
  exact ⟨y, 0, fun h => hz (by rw [h, map_zero])⟩

end

section DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours

/-- **The derived point** has a function of degree one that is not zero. -/
theorem nontrivial_degreeOneFunctions_derivedPoint [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (P : DerivedPoint hm O)
    {D : Prestack k} (hD : ¬ IsZero (unitSheaf D)) :
    Nontrivial (DegreeOneFunctions (prod O D)) := by
  let L := hoToColours hm D
  let : L.CommShift ℤ := (chosenColours hm D).commShift
  have : L.IsTriangulated := (chosenColours hm D).isTriangulated
  obtain ⟨Γ, adj, q, w, hS⟩ := exists_splitting_colours_of_isPullback hm (prod.snd O D)
    (prod.fst O D) (IsPullback.of_hasPullback O.proj D.proj).flip P.affine P.splits L rfl
    (suspensionHoQCoh hm D) fun _ => Iff.rfl
  obtain ⟨S⟩ := hS (𝟙_ _)
  let L' := hoToColours hm (Prestack.prod O D)
  let : L'.CommShift ℤ := (chosenColours hm (Prestack.prod O D)).commShift
  have : L'.IsTriangulated := (chosenColours hm (Prestack.prod O D)).isTriangulated
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  have : L'.IsEquivalence := isEquivalence_underlyingToColours _
  let : (pullbackColourMap hm (prod.snd O D)).CommShift ℤ := commShiftPullback hm _
  have : (pullbackColourMap hm (prod.snd O D)).IsTriangulated :=
    isTriangulated_pullbackColourMap hm _
  obtain ⟨uD⟩ := nonempty_objColour_structureSheaf_iso hm D
  let j := (L.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso uD ≪≫ (ρ_ _).symm
  refine nontrivial_degreeOneFunctions (prod.snd O D) (exists_ne_zero_of_comp_iso L L'
    (underlyingToColoursIso (C := qcohMonoidal hm D) (D := qcohMonoidal hm (Prestack.prod O D))
      (isSymMonFunctor_pullback hm (prod.snd O D))).symm uD j
    (exists_ne_zero_of_splitting adj S fun h => hD ?_))
  exact IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ (1 : ℤ) ⋙ L) _
    (((IsZero.iff_id_eq_zero _).2 h).of_iso j)

end DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

/-- **The local systems of rank one** have a function of degree one that is not zero. -/
theorem nontrivial_degreeOneFunctions_localSystems [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) :
    Nontrivial (DegreeOneFunctions (localSystems X Z)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨J, O, Ψ, hΨ, ⟨P⟩, hJ, _, _⟩ :=
    exists_constantFunctions_model (isCoCartesianFamily_moduleFamilyProj k) X hζ
  have : Nontrivial (DegreeOneFunctions (prod O J)) :=
    nontrivial_degreeOneFunctions_derivedPoint P fun h => id_unit_ne_zero_point k
      ((IsZero.iff_id_eq_zero _).1 (IsZero.of_full_of_faithful_of_isZero
        (hoPullback (toPoint J)) _ (by rwa [hoPullback_obj_unitSheaf])))
  obtain ⟨z, hz⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated k) ζ
  have hs : prod.lift (prod.lift (prod.snd O J) (prod.fst O J)) (toPoint _ ≫ z) ≫
      prod.fst (prod J O) Z ≫ prod.lift (prod.snd J O) (prod.fst J O) = 𝟙 (prod O J) :=
    prod.hom_ext (by rw [Category.assoc, Category.assoc, prod.lift_fst, ← Category.assoc,
        prod.lift_fst, prod.lift_snd, Category.id_comp])
      (by rw [Category.assoc, Category.assoc, prod.lift_snd, ← Category.assoc, prod.lift_fst,
        prod.lift_fst, Category.id_comp])
  have : Nontrivial (DegreeOneFunctions (prod (prod J O) Z)) :=
    (injective_pullDegreeOne hs).nontrivial
  have := isEquivalence_hoPullback (isWeakEquivalence_fibre_of_isEquivalence Ψ hΨ)
  exact (surjective_pullDegreeOne Ψ).nontrivial

end SatakeTheory.MainEquivalence
