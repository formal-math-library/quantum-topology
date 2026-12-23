import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.AlgebraicGeometry.Adic.ValuedSpace.Sanity
import Canon.AlgebraicGeometry.Adic.ValuedSpace.TopRinged
import Canon.Lemmas.AdicSpace.StalkGerm

/-!
# The one-point object of `(V)` is an affinoid adic space

Let `K` be a complete nonarchimedean extension field of `k` and `(K, K⁺)` a sheafy Huber pair on
`K`. If the adic spectrum `Spa(K, K⁺)` is a single point whose valuation is the norm of `K`, the
map `K → 𝒪(Spa(K, K⁺))` is bijective and open, and `𝒪(∅)` is the zero ring, then the one-point
object of `(V)` over `k` with ring of sections `K` and valuation `c ↦ ‖c‖` is isomorphic in `(V)`
to `Spa(K, K⁺)`.

## Main results

* `TopCommRingCat.isIso_of_bijective_of_isOpenMap`: a continuous homomorphism of topological
  rings that is bijective and open is an isomorphism of topological rings.
* `Spa.sectionValue`: on a one-point adic spectrum with `A → 𝒪(Spa(A, A⁺))` bijective, the
  element of `A` that gives a section over an open set containing the point.
* `AlgebraicGeometry.ValuedSpaceOver.Test.nonempty_spaIso_point`: the isomorphism in `(V)`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ValuedSpaceOver

universe u

/-- A continuous homomorphism of topological rings that is bijective and open is an isomorphism
of topological rings. -/
theorem TopCommRingCat.isIso_of_bijective_of_isOpenMap {R S : TopCommRingCat.{u}} (f : R ⟶ S)
    (hb : Function.Bijective f) (ho : IsOpenMap f) : IsIso f :=
  haveI : IsIso ((forget₂ TopCommRingCat TopCat).map f) :=
    TopCat.isIso_of_bijective_of_isOpenMap _ hb ho
  isIso_of_reflects_iso f (forget₂ TopCommRingCat TopCat)

namespace Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}

/-- The restriction `𝒪_X(W) → 𝒪_X(W')` is continuous. -/
theorem structureSections.continuous_restrict {W W' : Set (Spa P)} (h : W' ⊆ W) :
    Continuous (structureSections.restrict P h) := by
  refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
  have hc := (continuous_apply (⟨p.1, p.2.trans h⟩ :
    {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W})).comp
      (continuous_subtype_val (p := (· ∈ structureSections P W)))
  exact hc

variable {x₀ : Spa P} (hx₀ : ∀ x : Spa P, x = x₀)

include hx₀ in
/-- On an adic spectrum with the single point `x₀`, the ring of sections over a set that does not
contain `x₀` is the ring of sections over the empty set: it is the zero ring if that one is. -/
theorem subsingleton_structureSections_of_notMem (hempty : (0 : structureSections P ∅) = 1)
    {W : Set (Spa P)} (h : x₀ ∉ W) : Subsingleton (structureSections P W) := by
  obtain rfl : W = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => h (hx₀ x ▸ hx)
  exact subsingleton_of_zero_eq_one hempty

variable (hbij : Function.Bijective (toStructureSections P (Set.univ : Set (Spa P))))

/-- On an adic spectrum with the single point `x₀` and `A → 𝒪(Spa(A, A⁺))` bijective: the element
of `A` that gives a section over a set containing `x₀`. -/
def sectionValue {W : Set (Spa P)} (h : x₀ ∈ W) : structureSections P W →+* A :=
  ((RingEquiv.ofBijective _ hbij).symm : structureSections P Set.univ →+* A).comp
    (structureSections.restrict P fun x _ => hx₀ x ▸ h)

/-- The element of `A` that gives the section `(a)_{(T,s)}` is `a`. -/
theorem sectionValue_toStructureSections {W : Set (Spa P)} (h : x₀ ∈ W) (a : A) :
    sectionValue hx₀ hbij h (toStructureSections P W a) = a :=
  (RingEquiv.ofBijective _ hbij).symm_apply_apply a

/-- A section over a set containing `x₀` is the section `(a)_{(T,s)}` given by its element `a` of
`A`. -/
theorem toStructureSections_sectionValue {W : Set (Spa P)} (h : x₀ ∈ W)
    (f : structureSections P W) :
    toStructureSections P W (sectionValue hx₀ hbij h f) = f := by
  have hf : toStructureSections P Set.univ (sectionValue hx₀ hbij h f) =
      structureSections.restrict P (fun x _ => hx₀ x ▸ h) f :=
    (RingEquiv.ofBijective _ hbij).apply_symm_apply _
  exact Subtype.ext (funext fun p =>
    congrArg (fun g : structureSections P Set.univ => g.1 ⟨p.1, Set.subset_univ _⟩) hf)

/-- If `A → 𝒪(Spa(A, A⁺))` is moreover open, the element of `A` that gives a section depends
continuously on the section. -/
theorem continuous_sectionValue
    (hopen : IsOpenMap (toStructureSections P (Set.univ : Set (Spa P)))) {W : Set (Spa P)}
    (h : x₀ ∈ W) : Continuous (sectionValue hx₀ hbij h) :=
  ((Equiv.ofBijective _ hbij).continuous_symm_iff.2 hopen).comp
    (structureSections.continuous_restrict _)

end Spa

variable (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra k K]

namespace AlgebraicGeometry.ValuedSpaceOver.Test

variable {K} (P : HuberPair K) (hP : P.IsSheafy) {x₀ : Spa P} (hx₀ : ∀ x : Spa P, x = x₀)
  (hbij : Function.Bijective (Spa.toStructureSections P (Set.univ : Set (Spa P))))
  (hopen : IsOpenMap (Spa.toStructureSections P (Set.univ : Set (Spa P))))

/-- The map of spaces with sheaves of topological rings from the one-point object of `(V)` with
ring of sections `K` to a one-point adic spectrum `Spa(K, K⁺)` whose ring of global sections is
`K`: a section over an open set goes to the constant function with its value in `K`. -/
def pointToSpa :
    (Test.point k K).toTopPresheafedSpace ⟶ (Spa.valuedSpace P hP).toPresheafedSpace where
  base := TopCat.ofHom ⟨fun _ => x₀, continuous_const⟩
  c :=
    { app := fun U => ⟨RingHom.pi fun y => Spa.sectionValue hx₀ hbij (W := U.unop.1) y.2,
        continuous_pi fun y => Spa.continuous_sectionValue hx₀ hbij hopen y.2⟩
      naturality := fun _ _ _ => rfl }

/-- The map `pointToSpa` is an isomorphism of spaces with sheaves of topological rings, when the
ring of sections of `Spa P` over the empty set is the zero ring. -/
theorem isIso_pointToSpa (hempty : (0 : Spa.structureSections P ∅) = 1) :
    IsIso (pointToSpa k P hP hx₀ hbij hopen) := by
  let H : PUnit.{u + 1} ≃ₜ Spa P :=
    { toFun := fun _ => x₀
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun x => (hx₀ x).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have : IsIso (pointToSpa k P hP hx₀ hbij hopen).base :=
    (TopCat.isoOfHomeo (X := TopCat.of PUnit.{u + 1}) (Y := TopCat.of (Spa P)) H).isIso_hom
  have : ∀ U, IsIso ((pointToSpa k P hP hx₀ hbij hopen).c.app U) := fun U => by
    obtain ⟨φ, hφ, h1, h2⟩ : ∃ φ : ((Opens.map (pointToSpa k P hP hx₀ hbij hopen).base).obj
        U.unop → K) → Spa.structureSections P U.unop.1, Continuous φ ∧
        Function.LeftInverse φ ((pointToSpa k P hP hx₀ hbij hopen).c.app U) ∧
        Function.RightInverse φ ((pointToSpa k P hP hx₀ hbij hopen).c.app U) := by
      by_cases h : x₀ ∈ U.unop.1
      · exact ⟨fun g => Spa.toStructureSections P U.unop.1 (g ⟨PUnit.unit, h⟩),
          (Spa.continuous_toStructureSections P _).comp (continuous_apply _),
          fun f => Spa.toStructureSections_sectionValue hx₀ hbij h f,
          fun g => funext fun y => (Spa.sectionValue_toStructureSections hx₀ hbij y.2 _).trans
            (congrArg g (Subtype.ext rfl))⟩
      · have := Spa.subsingleton_structureSections_of_notMem hx₀ hempty h
        exact ⟨fun _ => 0, continuous_const, fun f => Subsingleton.elim _ _,
          fun g => funext fun y => (h y.2).elim⟩
    exact TopCommRingCat.isIso_of_bijective_of_isOpenMap _ ⟨h1.injective, h2.surjective⟩
      (IsOpenMap.of_inverse hφ h2 h1)
  have : IsIso (pointToSpa k P hP hx₀ hbij hopen).c := NatIso.isIso_of_isIso_app _
  exact PresheafedSpace.isIso_of_components _

end AlgebraicGeometry.ValuedSpaceOver.Test

/-- On a one-point adic spectrum `Spa(K, K⁺)` with ring of global sections `K` whose point is the
norm of `K`, the valuation of the stalk compares two sections over an open set containing the
point as the norm compares their elements of `K`. -/
theorem Spa.valuation_sectionValue_le_iff {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {P : HuberPair K} {x₀ : Spa P} (hx₀ : ∀ x : Spa P, x = x₀)
    (hbij : Function.Bijective (Spa.toStructureSections P (Set.univ : Set (Spa P))))
    (hvle : ∀ a b : K, x₀.1.vle a b ↔ ‖a‖ ≤ ‖b‖) (U : Opens (TopCat.of (Spa P)))
    (h : x₀ ∈ U.1) (a b : Spa.structureSections P U.1) :
    NormedField.valuation (Spa.sectionValue hx₀ hbij h a) ≤
        NormedField.valuation (Spa.sectionValue hx₀ hbij h b) ↔
      StalkValuation.stalkRel x₀ (StalkValuation.germ U x₀ h a)
        (StalkValuation.germ U x₀ h b) := by
  have hr : ∀ f : Spa.structureSections P U.1, StalkValuation.germ U x₀ h f =
      StalkValuation.germ ⊤ x₀ trivial
        (Spa.toStructureSections P _ (Spa.sectionValue hx₀ hbij h f)) := fun f =>
    (congrArg (StalkValuation.germ U x₀ h)
      (Spa.toStructureSections_sectionValue hx₀ hbij h f).symm).trans
      (TopCat.Presheaf.germ_res_apply
        (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
        (homOfLE fun y _ => hx₀ y ▸ h : (⊤ : Opens (TopCat.of (Spa P))) ⟶ U) x₀ trivial
        (Spa.toStructureSections P U.1 (Spa.sectionValue hx₀ hbij h f))).symm
  rw [hr a, hr b, StalkValuation.stalkRel_germ_toStructureSections_iff, hvle,
    NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, coe_nnnorm]

/-- If the adic spectrum of the Huber pair `P` on `K` is the single point `x₀`, the valuation
`x₀` is the norm of `K`, the map `K → 𝒪(Spa P)` is bijective and open (it is always continuous)
and `𝒪(∅)` is the zero ring, then the one-point object of `(V)` with ring of sections `K` and
valuation `c ↦ ‖c‖` is isomorphic in `(V)` to the affinoid adic space `Spa P`: there is an
isomorphism `e` of the spaces with their sheaves of topological rings whose maps of sections
commute with the maps from `k` and which matches the valuations of the stalks,
`|e^♯ a(x)| ≤ |e^♯ b(x)|` exactly when `|a(e(x))| ≤ |b(e(x))|`. -/
theorem AlgebraicGeometry.ValuedSpaceOver.Test.nonempty_spaIso_point (P : HuberPair K)
    (hP : P.IsSheafy) (x₀ : Spa P) (hx₀ : ∀ x : Spa P, x = x₀)
    (hvle : ∀ a b : K, x₀.1.vle a b ↔ ‖a‖ ≤ ‖b‖)
    (hbij : Function.Bijective (Spa.toStructureSections P (Set.univ : Set (Spa P))))
    (hopen : IsOpenMap (Spa.toStructureSections P (Set.univ : Set (Spa P))))
    (hempty : (0 : Spa.structureSections P ∅) = 1) :
    ∃ e : (Test.point k K).toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace,
      (∀ (U : Opens (Spa.valuedSpace P hP).carrier) (c : k),
        e.hom.c.app (op U) (Spa.toStructureSections P U.1 (algebraMap k K c)) =
          algebraMap k ((Test.point k K).presheaf.obj (op ((Opens.map e.hom.base).obj U))) c) ∧
      ∀ (x : (Test.point k K).carrier) (U : Opens (Spa.valuedSpace P hP).carrier)
        (hx : e.hom.base x ∈ U) (a b : (Spa.valuedSpace P hP).presheaf.obj (op U)),
        (Test.point k K).valuation x ((Test.point k K).presheaf.germ
            ((Opens.map e.hom.base).obj U) x hx (e.hom.c.app (op U) a)) ≤
          (Test.point k K).valuation x ((Test.point k K).presheaf.germ
            ((Opens.map e.hom.base).obj U) x hx (e.hom.c.app (op U) b)) ↔
        ((Spa.valuedSpace P hP).valuation (e.hom.base x)).vle
          (TopCat.Presheaf.germ
            ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
            U (e.hom.base x) hx a)
          (TopCat.Presheaf.germ
            ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
            U (e.hom.base x) hx b) := by
  have := Test.isIso_pointToSpa k P hP hx₀ hbij hopen hempty
  refine ⟨asIso (Test.pointToSpa k P hP hx₀ hbij hopen), fun U c => ?_, fun x U hx a b => ?_⟩
  · exact funext fun y => Spa.sectionValue_toStructureSections hx₀ hbij y.2 _
  · have hx' : x₀ ∈ U.1 := hx
    have hl : ∀ f : Spa.structureSections P U.1,
        (Test.point k K).valuation x ((Test.point k K).presheaf.germ
          ((Opens.map (asIso (Test.pointToSpa k P hP hx₀ hbij hopen)).hom.base).obj U) x hx
          ((asIso (Test.pointToSpa k P hP hx₀ hbij hopen)).hom.c.app (op U) f)) =
          NormedField.valuation (Spa.sectionValue hx₀ hbij hx' f) := fun f =>
      Test.ofFunctions_valuation_germ k PUnit.{u + 1} K _ _ _ x _ hx _
    rw [hl a, hl b]
    exact Spa.valuation_sectionValue_le_iff hx₀ hbij hvle U hx' a b
