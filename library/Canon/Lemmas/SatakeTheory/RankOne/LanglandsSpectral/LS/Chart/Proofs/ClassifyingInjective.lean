import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.SmoothEnds
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.SmoothLifting

/-!
# Torsors over a split extension are those over the algebra

The classifying stack of a smooth affine group has smooth paths, and `T ⊕ N[n] ⟶ T` is surjective
on `H₀` with square-zero kernel for every `n ≥ 0`.  So two points of the stack over `T ⊕ N[n]` that
lead to one component over `T` are joined.

## Main results

* `LanglandsSpectral.isSquareZeroSurjection_splitQuotient`: the map on `H₀`.
* `LanglandsSpectral.injectiveOnShift_classifyingStack`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- Maps that are surjective with square-zero kernel. -/
def IsSquareZeroSurjection {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  Function.Surjective f ∧ ∀ x y, f x = 0 → f y = 0 → x * y = 0

/-- Square-zero surjections respect isomorphisms. -/
theorem respectsIso_isSquareZeroSurjection :
    RingHom.RespectsIso @IsSquareZeroSurjection := by
  refine ⟨fun {R S T} _ _ _ f e h => ⟨e.surjective.comp h.1, fun x y hx hy => h.2 x y ?_ ?_⟩,
    fun {R S T} _ _ _ f e h => ⟨h.1.comp e.surjective, fun x y hx hy => e.injective ?_⟩⟩
  · exact e.injective (hx.trans (map_zero e).symm)
  · exact e.injective (hy.trans (map_zero e).symm)
  · rw [map_mul, map_zero]
    exact h.2 _ _ hx hy

/-- A property respecting isomorphisms passes along commutative squares with isomorphisms. -/
theorem respectsIso_of_equiv {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R S R' S' : Type u} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] {f : R →+* S} {g : R' →+* S'} (a : R ≃+* R') (b : S ≃+* S')
    (h : ∀ r, b (f r) = g (a r)) (hf : P f) : P g :=
  (congrArg P (RingHom.ext fun x =>
    (h (a.symm x)).trans (congrArg g (a.apply_symm_apply x)))).mp (hP.1 _ b (hP.2 _ a.symm hf))

section Quotient

open CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The values of the map on `π₀` of an edge. -/
theorem piZeroMap_apply (e : (animatedAlgebras k : SSet.{u + 1}) _⦋1⦌) (x) :
    animatedAlgebras.piZeroMap e x = ((animatedAlgebras.piZeroChain e).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom x :=
  rfl

variable [Algebra ℚ k]

/-- The property passes to resolutions. -/
theorem IsSquareZeroSurjection.resolutionMap (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (hB : ∀ i < 0, B.obj.deg i = ⊥) {g : A ⟶ B}
    (h : IsSquareZeroSurjection (R := A.homologyZero) (S := B.homologyZero) (homologyZeroMap g)) :
    IsSquareZeroSurjection (R := (semifreeResolution A).homologyZero) (S :=
        (semifreeResolution B).homologyZero)
      (homologyZeroMap (DerivedGeometry.resolutionMap g)) := by
  have hpA := bijective_homologyZeroMap_resolutionProj hA
  have hpB := bijective_homologyZeroMap_resolutionProj hB
  have hc : ∀ x, homologyZeroMap (DerivedGeometry.resolutionProj B)
      (homologyZeroMap (DerivedGeometry.resolutionMap g) x) =
        homologyZeroMap g (homologyZeroMap (DerivedGeometry.resolutionProj A) x) := fun x => by
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
    simp only [homologyZeroMap_zeroCycleClass]
    exact congrArg (zeroCycleClass B) (Subtype.ext
      (congrArg (fun t : _ ⟶ B => t.hom.toAlgHom c.1) (resolutionMap_proj g)))
  refine ⟨fun y => ?_, fun x y hx hy => hpA.1 ?_⟩
  · obtain ⟨x₀, hx₀⟩ := h.1 (homologyZeroMap (DerivedGeometry.resolutionProj B) y)
    obtain ⟨x, rfl⟩ := hpA.2 x₀
    exact ⟨x, hpB.1 ((hc x).trans hx₀)⟩
  · rw [map_mul, map_zero]
    exact h.2 _ _ (by rw [← hc, hx, map_zero]) (by rw [← hc, hy, map_zero])

/-- Along an edge of models, a property of ring maps respecting isomorphisms passes from `H₀`
to `π₀`. -/
theorem piZeroMap_toAnimated {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) (σ : (DGAlgebra k).obj (op ⦋1⦌))
    (h : P (R := (simplexAlgebra σ (0 : Fin 2)).1.homologyZero)
      (S := (simplexAlgebra σ (1 : Fin 2)).1.homologyZero)
      (homologyZeroMap (DerivedGeometry.simplexMap σ (Fin.zero_le (1 : Fin 2))))) :
    P (animatedAlgebras.piZeroMap ((toAnimated k).app (op ⦋1⦌) σ)) :=
  respectsIso_of_equiv hP (piZeroEquiv σ (0 : Fin 2)) (piZeroEquiv σ (1 : Fin 2)) (fun r =>
    (piZeroEquiv_map σ (Fin.zero_le (1 : Fin 2)) r).trans
      (piZeroMap_apply ((toAnimated k).app (op ⦋1⦌) σ) (piZeroEquiv σ (0 : Fin 2) r)).symm) h

/-- A property of ring maps respecting isomorphisms holds on `π₀` of the edge of a map of
resolutions when it holds on `H₀` of the map. -/
theorem piZeroMap_resolutionEdge {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A B : CommDGAlgCat.{u} k} (g : A ⟶ B)
    (h : P (R := (resolvedAlgebra A).1.homologyZero) (S := (resolvedAlgebra B).1.homologyZero)
      (homologyZeroMap (DerivedGeometry.resolutionMap g))) :
    P (animatedAlgebras.piZeroMap (resolutionEdge g).edge) := by
  let φ := DerivedGeometry.resolutionMap g
  let σ := ((algebraEdge (R := resolvedAlgebra A) (S := resolvedAlgebra B) φ).edge :
    (DGAlgebra k).obj (op ⦋1⦌))
  let Q (f : (resolvedAlgebra A).1 ⟶ (resolvedAlgebra B).1) : Prop :=
    P (R := (resolvedAlgebra A).1.homologyZero) (S := (resolvedAlgebra B).1.homologyZero)
      (homologyZeroMap f)
  have h₁ : Q (DerivedGeometry.simplexMap σ (Fin.zero_le (1 : Fin 2))) :=
    (congrArg Q (simplexMap_algebraEdge (R := resolvedAlgebra A) (S := resolvedAlgebra B) φ)).mpr h
  have he : (resolutionEdge g).edge = (toAnimated k).app (op ⦋1⦌) σ := rfl
  exact (congrArg (fun e => P (animatedAlgebras.piZeroMap e)) he).mpr
    (piZeroMap_toAnimated hP σ h₁)

variable (k) (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℤ)

omit [Algebra ℚ k] in
/-- On `H₀` the map `T ⊕ N[n] ⟶ T` is surjective with square-zero kernel. -/
theorem isSquareZeroSurjection_splitQuotient :
    IsSquareZeroSurjection (R := (squareZeroShift k T N n).homologyZero)
      (S := (commQuotient (splitSquareZero k T N n).isDGIdeal_ann).homologyZero)
      (homologyZeroMap (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) := by
  refine ⟨fun y => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨b, rfl⟩ := zeroCycleClass_surjective y
    refine ⟨zeroCycleClass (squareZeroShift k T N n) (zeroCyclesMap (splitSection k T N n) b), ?_⟩
    rw [homologyZeroMap_zeroCycleClass]
    exact congrArg (zeroCycleClass (commQuotient (splitSquareZero k T N n).isDGIdeal_ann))
      (Subtype.ext (congrArg (fun t : _ ⟶ commQuotient (splitSquareZero k T N n).isDGIdeal_ann =>
        t.hom.toAlgHom b.1) (splitSection_commQuotientMap k T N n)))
  · obtain ⟨a, rfl⟩ := zeroCycleClass_surjective x
    obtain ⟨b, rfl⟩ := zeroCycleClass_surjective y
    have key : ∀ c : zeroCycles (squareZeroShift k T N n),
        homologyZeroMap (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)
          (zeroCycleClass (squareZeroShift k T N n) c) = 0 → c.1 ∈ shiftIdeal k T N n :=
              fun c hc => by
      refine (DGQuotient.commQuotientMap_eq_zero_iff
        (h := (splitSquareZero k T N n).isDGIdeal_ann)).1 ?_
      rw [homologyZeroMap_zeroCycleClass] at hc
      obtain ⟨w, hw, hwd⟩ := (homologyClass_eq_zero_iff (homogeneousOfZero _)).1
        (congrArg Subtype.val hc)
      rw [(Submodule.eq_bot_iff _).1 (splitSquareZero_quotient_discrete k T N n (0 + 1) (by simp))
        w hw, map_zero] at hwd
      exact hwd.symm
    rw [← map_mul, show a * b = 0 from Subtype.ext
      ((splitSquareZero k T N n).mul_eq_zero _ (key a hx) _ (key b hy)), map_zero]

end Quotient

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- The classifying stack of a smooth affine group has smooth paths. -/
theorem isAffineMorphismWith_ends_classifyingStack [Algebra.Smooth k H]
    (hη : IsClassifyingStack k H η) :
    IsAffineMorphismWith (pullback.fst Z.obj.hom Z.obj.hom ≫ Z.obj.hom)
      {e | animatedAlgebras.IsSmooth e} (VerticalPath.ends Z.obj.hom) := by
  have := animatedAlgebras.quasicategory k
  let b := η.left.app _ (trivialTorsor k H)
  have hb : SSet.const b ≫ Z.obj.hom =
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) : Δ[0] ⟶ animatedAlgebras k) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl))))
  refine isAffineMorphismWith_ends_of_covering Z.property
    ((hasAffineDiagonal_of_isClassifyingStack hη).isAffineMorphism_ends Z.property) b ?_
    (isSmoothPoint_trivialTorsor hη)
    fun y => exists_covering_edge_trivialTorsor (isEquivalence_toAnimated k) hη y
  rw [← altSlice.postcomp_forget Z.obj.hom hb]
  exact trivialFibrations_comp (altSlice.trivialFibrations_postcomp_vertex Z.property b hb)
    (HomInitial.trivialFibrations_forget
      (isStronglyInitial_ofAlgebraFunctor_ground k).isHomInitial)

/-- The resolved map of a square-zero surjection on `H₀` is one on `π₀`. -/
theorem IsSquareZeroSurjection.homEquiv_resolutionEdge {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥) (g : A ⟶ B)
    (h : IsSquareZeroSurjection (R := A.homologyZero) (S := B.homologyZero)
      (CommDGAlgCat.homologyZeroMap g)) :
    IsSquareZeroSurjection
      (nerve.homEquiv ((resolutionEdge g).map (animatedAlgebras.piZero k))).hom.toRingHom := by
  exact (animatedAlgebras.homEquiv_map_piZero_iff (P := @IsSquareZeroSurjection)
    respectsIso_isSquareZeroSurjection (resolutionEdge g)).2
      (piZeroMap_resolutionEdge (P := @IsSquareZeroSurjection) respectsIso_isSquareZeroSurjection g
        (h.resolutionMap hA hB))

/-- **Points of `pt/H` over `T ⊕ N[n]` are determined by those over `T`**, for `n ≥ 0`. -/
theorem injectiveOnShift_classifyingStack [Algebra.Smooth k H]
    (hη : IsClassifyingStack k H η) {n : ℤ} (hn : 0 ≤ n) : InjectiveOnShift Z.obj n := by
  intro T _ _ N _ _ _ _ _ _ x x' y hx hy
  have hg := IsSquareZeroSurjection.homEquiv_resolutionEdge
    (squareZeroShift_connective k T N hn)
    (fun i hi => splitSquareZero_quotient_discrete k T N n i hi.ne)
    (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)
    (isSquareZeroSurjection_splitQuotient k T N n)
  exact π₀_mk_eq_of_smooth_ends Z.property (isAffineMorphismWith_ends_classifyingStack hη)
    (g := resolutionEdge (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) hg.1 hg.2 hx hy

end SatakeTheory.RankOne.LanglandsSpectral

end
