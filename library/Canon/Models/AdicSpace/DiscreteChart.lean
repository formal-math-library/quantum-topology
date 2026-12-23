import Canon.Models.AdicSpace.PointSpaIso

/-!
# Charts of a discrete union of points

Let `K` be a complete nonarchimedean extension field of `k` and `X` a discrete space. The object
of `(V)` over `k` on `X` whose sections are the functions with values in `K`, with the valuation
`f ↦ ‖f x‖` at each point `x`, is the disjoint union of copies of the one-point object of `K`.
If the adic spectrum `Spa(K, K⁺)` of a sheafy Huber pair on `K` is a single point whose
valuation is the norm of `K`, with ring of global sections `K`, then every one-point open set
`{x}` of `X` carries a chart with `Spa(K, K⁺)`.

## Main results

* `AlgebraicGeometry.ValuedSpaceOver.Test.points`: the object of `(V)` on a discrete space.
* `AlgebraicGeometry.ValuedSpaceOver.Test.nonempty_spaChart_points`: the chart on `{x}`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ValuedSpaceOver

universe u

variable (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra k K]

namespace AlgebraicGeometry.ValuedSpaceOver.Test

variable (X : Type u) [TopologicalSpace X] [DiscreteTopology X]

/-- The discrete space `X` with the functions into a complete nonarchimedean extension field `K`
of `k` as sections and the valuation `f ↦ ‖f x‖` at each point `x`: the disjoint union of
copies, one for each point of `X`, of the one-point object of `K`. -/
def points : ValuedSpaceOver.{u, 0} k :=
  ofFunctions k X K
    (by rw [IsUniformAddGroup.rightUniformSpace_eq (G := K)]; infer_instance)
    (NormedField.valuation (K := K)) fun γ => isOpen_lt continuous_nnnorm continuous_const

variable {X}

/-- The open set `{x}` of the discrete union of points. -/
def singletonOpens (x : X) : Opens (points k K X).carrier :=
  ⟨{x}, (isOpen_discrete ({x} : Set X) :)⟩

variable {K} (P : HuberPair K) (hP : P.IsSheafy) {x₀ : Spa P} (hx₀ : ∀ x : Spa P, x = x₀)
  (hbij : Function.Bijective (Spa.toStructureSections P (Set.univ : Set (Spa P))))
  (hopen : IsOpenMap (Spa.toStructureSections P (Set.univ : Set (Spa P))))

/-- The map of spaces with sheaves of topological rings from the one-point open set `{x}` of the
discrete union of points to a one-point adic spectrum `Spa(K, K⁺)` whose ring of global sections
is `K`: a section over an open set goes to the constant function with its value in `K`. -/
def singletonToSpa (x : X) :
    (points k K X).toTopPresheafedSpace.restrict (singletonOpens k K x).isOpenEmbedding ⟶
      (Spa.valuedSpace P hP).toPresheafedSpace where
  base := TopCat.ofHom ⟨fun _ => x₀, continuous_const⟩
  c :=
    { app := fun U => ⟨RingHom.pi fun y => Spa.sectionValue hx₀ hbij (W := U.unop.1)
          (Exists.elim y.2 fun _ hu => hu.1),
        continuous_pi fun y => Spa.continuous_sectionValue hx₀ hbij hopen
          (Exists.elim y.2 fun _ hu => hu.1)⟩
      naturality := fun _ _ _ => rfl }

/-- A point of the image in `X` of an open set of the one-point open set `{x}` is `x`. -/
theorem eq_of_mem_functor_singletonOpens {x : X} {W : Opens ↥(singletonOpens k K x)} {y : X}
    (hy : y ∈ (singletonOpens k K x).isOpenEmbedding.isOpenMap.functor.obj W) : y = x := by
  obtain ⟨u, -, rfl⟩ := hy
  exact u.2

/-- The map `singletonToSpa` is an isomorphism of spaces with sheaves of topological rings, when
the ring of sections of `Spa P` over the empty set is the zero ring. -/
theorem isIso_singletonToSpa (x : X) (hempty : (0 : Spa.structureSections P ∅) = 1) :
    IsIso (singletonToSpa k P hP hx₀ hbij hopen x) := by
  let H : ↥(singletonOpens k K x) ≃ₜ Spa P :=
    { toFun := fun _ => x₀
      invFun := fun _ => ⟨x, rfl⟩
      left_inv := fun u => Subtype.ext u.2.symm
      right_inv := fun z => (hx₀ z).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have : IsIso (singletonToSpa k P hP hx₀ hbij hopen x).base :=
    (TopCat.isoOfHomeo (X := TopCat.of ↥(singletonOpens k K x)) (Y := TopCat.of (Spa P))
      H).isIso_hom
  have : ∀ U, IsIso ((singletonToSpa k P hP hx₀ hbij hopen x).c.app U) := fun U => by
    obtain ⟨φ, hφ, h1, h2⟩ : ∃ φ : (↥((singletonOpens k K x).isOpenEmbedding.isOpenMap.functor.obj
        ((Opens.map (singletonToSpa k P hP hx₀ hbij hopen x).base).obj U.unop)) → K) →
        Spa.structureSections P U.unop.1, Continuous φ ∧
        Function.LeftInverse φ ((singletonToSpa k P hP hx₀ hbij hopen x).c.app U) ∧
        Function.RightInverse φ ((singletonToSpa k P hP hx₀ hbij hopen x).c.app U) := by
      by_cases h : x₀ ∈ U.unop.1
      · exact ⟨fun g => Spa.toStructureSections P U.unop.1 (g ⟨x, ⟨x, rfl⟩, h, rfl⟩),
          (Spa.continuous_toStructureSections P _).comp (continuous_apply _),
          fun f => Spa.toStructureSections_sectionValue hx₀ hbij h f,
          fun g => funext fun y => (Spa.sectionValue_toStructureSections hx₀ hbij h _).trans
            (congrArg g (Subtype.ext (eq_of_mem_functor_singletonOpens k y.2).symm))⟩
      · have := Spa.subsingleton_structureSections_of_notMem hx₀ hempty h
        exact ⟨fun _ => 0, continuous_const, fun f => Subsingleton.elim _ _,
          fun g => funext fun y => (h (Exists.elim y.2 fun _ hu => hu.1)).elim⟩
    exact TopCommRingCat.isIso_of_bijective_of_isOpenMap _ ⟨h1.injective, h2.surjective⟩
      (IsOpenMap.of_inverse hφ h2 h1)
  have : IsIso (singletonToSpa k P hP hx₀ hbij hopen x).c := NatIso.isIso_of_isIso_app _
  exact PresheafedSpace.isIso_of_components _

end AlgebraicGeometry.ValuedSpaceOver.Test

/-- If the adic spectrum of the Huber pair `P` on `K` is the single point `x₀`, the valuation
`x₀` is the norm of `K`, the map `K → 𝒪(Spa P)` is bijective and open and `𝒪(∅)` is the zero
ring, then every one-point open set `{x}` of the discrete union of points carries a chart with
the affinoid adic space `Spa P`: an isomorphism `e` of the restriction to `{x}` of the space
with its sheaf of topological rings with `Spa P` whose maps of sections commute with the maps
from `k` and which matches the valuations of the stalks. -/
theorem AlgebraicGeometry.ValuedSpaceOver.Test.nonempty_spaChart_points {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] (x : X) (P : HuberPair K) (hP : P.IsSheafy)
    (x₀ : Spa P) (hx₀ : ∀ x : Spa P, x = x₀) (hvle : ∀ a b : K, x₀.1.vle a b ↔ ‖a‖ ≤ ‖b‖)
    (hbij : Function.Bijective (Spa.toStructureSections P (Set.univ : Set (Spa P))))
    (hopen : IsOpenMap (Spa.toStructureSections P (Set.univ : Set (Spa P))))
    (hempty : (0 : Spa.structureSections P ∅) = 1) :
    ∃ e : (Test.points k K X).toTopPresheafedSpace.restrict
        (Test.singletonOpens k K x).isOpenEmbedding ≅ (Spa.valuedSpace P hP).toPresheafedSpace,
      (∀ (V : Opens (Spa.valuedSpace P hP).carrier) (c : k),
        e.hom.c.app (op V) (Spa.toStructureSections P V.1 (algebraMap k K c)) =
          algebraMap k ((Test.points k K X).presheaf.obj
            (op ((Test.singletonOpens k K x).isOpenEmbedding.isOpenMap.functor.obj
              ((Opens.map e.hom.base).obj V)))) c) ∧
      ∀ (y : ↥(Test.singletonOpens k K x)) (V : Opens (Spa.valuedSpace P hP).carrier)
        (hy : e.hom.base y ∈ V) (a b : (Spa.valuedSpace P hP).presheaf.obj (op V)),
        (Test.points k K X).valuation y.1 ((Test.points k K X).presheaf.germ
            ((Test.singletonOpens k K x).isOpenEmbedding.isOpenMap.functor.obj
              ((Opens.map e.hom.base).obj V)) y.1 ⟨y, hy, rfl⟩ (e.hom.c.app (op V) a)) ≤
          (Test.points k K X).valuation y.1 ((Test.points k K X).presheaf.germ
            ((Test.singletonOpens k K x).isOpenEmbedding.isOpenMap.functor.obj
              ((Opens.map e.hom.base).obj V)) y.1 ⟨y, hy, rfl⟩ (e.hom.c.app (op V) b)) ↔
        ((Spa.valuedSpace P hP).valuation (e.hom.base y)).vle
          (TopCat.Presheaf.germ
            ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
            V (e.hom.base y) hy a)
          (TopCat.Presheaf.germ
            ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
            V (e.hom.base y) hy b) := by
  have := Test.isIso_singletonToSpa k P hP hx₀ hbij hopen x hempty
  refine ⟨asIso (Test.singletonToSpa k P hP hx₀ hbij hopen x), fun V c => ?_,
    fun y V hy a b => ?_⟩
  · exact funext fun z => Spa.sectionValue_toStructureSections hx₀ hbij
      (Exists.elim z.2 fun _ hu => hu.1) _
  · have hy' : x₀ ∈ V.1 := hy
    have hl : ∀ f : Spa.structureSections P V.1,
        (Test.points k K X).valuation y.1 ((Test.points k K X).presheaf.germ
          ((Test.singletonOpens k K x).isOpenEmbedding.isOpenMap.functor.obj
            ((Opens.map (asIso (Test.singletonToSpa k P hP hx₀ hbij hopen x)).hom.base).obj V))
          y.1 ⟨y, hy, rfl⟩
          ((asIso (Test.singletonToSpa k P hP hx₀ hbij hopen x)).hom.c.app (op V) f)) =
          NormedField.valuation (Spa.sectionValue hx₀ hbij hy' f) := fun f =>
      Test.ofFunctions_valuation_germ k X K _ _ _ y.1 _ _ _
    rw [hl a, hl b]
    exact Spa.valuation_sectionValue_le_iff hx₀ hbij hvle V hy' a b
