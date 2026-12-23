import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ImageProfiles
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductCohomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairCostalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairDegreeZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairProfile
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionGeometry

/-!
# The cohomology of a twisted product on pairs of lattices

Let a module `N` on `Amb M × Amb N` be invariant under the jets of both factors and vanish off a
product of finite unions of Schubert varieties, and let a module `E` have twisted charts of `N`
over `Amb M × Amb M'` that carry `(y Λ₀, h Λ₀)` to `(y Λ₀, y h Λ₀)`.  Then every cohomology module
of the direct image of `E`, and its dual, has the costalks of twisted pairs, so its direct image by
the second projection is in degree zero.

## Main results

* `LanglandsSatake.IsTwistedPoint`: the relation of the points of the charts.
* `LanglandsSatake.exists_profile_productHomology`
* `LanglandsSatake.exists_hasPairCostalks_pushHomology`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {M N M' : ℕ}

/-- The point `z = (y Λ₀, h Λ₀)` goes to `x = (y Λ₀, y h Λ₀)` for a loop `y` and all loops `h`. -/
def IsTwistedPoint (x : point ⟶ ambientPair ρ M M') (z : point ⟶ ambientPair ρ M N) : Prop :=
  ∃ y : LoopGroup k H k, ρ.IsBounded M y ∧
    (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (pointImage z) =
      ρ.loopClosedPoint M y ∧
    ∀ h : LoopGroup k H k, ρ.IsBounded N h →
      (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (pointImage z) =
        ρ.loopClosedPoint N h →
      ρ.IsBounded M' (y * h) ∧
        pointImage x = (prod.lift (ρ.loopPoint M y) (ρ.loopPoint M' (y * h))).left.base
          (IsLocalRing.closedPoint k)

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (B : HopfAlgebra.BorelTorus k H X)

include hG in
/-- A twisted point of a pair of loops over `Gr^l` and `Gr^m` is a twisted pair of these orbits. -/
theorem mem_pairPoints_of_isTwistedPoint {x : point ⟶ ambientPair ρ M M'}
    {z : point ⟶ ambientPair ρ M N} (hxz : IsTwistedPoint ρ x z) {l m : X →+ ℤ}
    (hz : pointImage z ∈ (fun q : LoopGroup k H k × LoopGroup k H k =>
        (prod.lift (ρ.loopPoint M q.1) (ρ.loopPoint N q.2)).left.base
          (IsLocalRing.closedPoint k)) ''
      {q | ρ.IsBounded M q.1 ∧ ρ.IsBounded N q.2 ∧
        loopQuotientPoint k H (CommAlgCat.of k k) q.1 ∈ B.arcOrbit l ∧
        loopQuotientPoint k H (CommAlgCat.of k k) q.2 ∈ B.arcOrbit m}) :
    pointImage x ∈ pairPoints ρ B M M' l m := by
  obtain ⟨⟨g, h⟩, ⟨hg, hh, hgl, hhm⟩, hq⟩ := hz
  obtain ⟨y, hy, hy₁, hy₂⟩ := hxz
  have h₁ : (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (pointImage z) =
      ρ.loopClosedPoint M g := by
    rw [← hq]
    exact congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
      (prod.lift_fst (ρ.loopPoint M g) (ρ.loopPoint N h))
  have h₂ : (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (pointImage z) =
      ρ.loopClosedPoint N h := by
    rw [← hq]
    exact congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
      (prod.lift_snd (ρ.loopPoint M g) (ρ.loopPoint N h))
  obtain ⟨hyh, hx⟩ := hy₂ h hh h₂
  refine ⟨(y, h), ⟨hy, hyh, ?_, hhm⟩, hx.symm⟩
  exact ((ρ.loopClosedPoint_eq_iff_class hG B hy hg).1 (hy₁.symm.trans h₁)).symm ▸ hgl

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

/-- The cohomology along a constant factor of a module invariant along `a` and `p` is that of a
module with the same properties. -/
private theorem exists_productHomology_iso (I : HolonomicInputs P) {V Y : SmoothVariety k}
    [Smooth V.obj.hom] (J : SmoothVariety k)
    {E : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hE : IsHolonomicDModule E)
    (a p : Y ⟶ V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom a)]
    [SmoothOfRelativeDimension d (toSchemeHom p)]
    (hinv : IsInvariantAlong a.hom p.hom E) (i : ℤ) :
    ∃ F : SheafOfModules.{u} (differentialOperatorSheaf V.obj), IsHolonomicDModule F ∧
      IsInvariantAlong a.hom p.hom F ∧ (∀ W, IsZeroOn E W → IsZeroOn F W) ∧
      Nonempty ((productHomology (P := P) J ⟨_, holonomicComplexes_single V.obj hE⟩ i).obj ≅
        (singleFunctor _ 0).obj F) := by
  let M : Hol.{w} V := ⟨_, holonomicComplexes_single V.obj hE⟩
  exact ⟨_, ((P.holPush (pullbackSnd (toPoint J) (toPoint V))).obj _).property.2 i,
    isInvariantAlong_productHomology I (M := M) (Iso.refl _) hE a p d hinv i,
    fun W hW => isZeroOn_productHomology I (M := M) (Iso.refl _) hE i hW, ⟨Iso.refl _⟩⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A complex isomorphic to a module stays so when its space is written differently. -/
private theorem nonempty_iso_single_of_eq {V : Over (Spec (CommRingCat.of k))}
    (hV : smoothSeparated k V) {X : SmoothVariety k} {K : Hol.{w} X}
    {F : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (e : K.obj ≅ (singleFunctor _ 0).obj F) (hX : X = ⟨V, hV⟩)
    {K' : Hol.{w} (⟨V, hV⟩ : SmoothVariety k)}
    {F' : SheafOfModules.{u} (differentialOperatorSheaf V)} (hK : HEq K K') (hF : HEq F F') :
    Nonempty (K'.obj ≅ (singleFunctor _ 0).obj F') := by
  subst hX
  cases hK
  cases hF
  exact ⟨e⟩

variable {E₀ : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k))}
  (hE₀ : haveI := (ambientPair ρ M N).property.1; IsHolonomicDModule E₀)
  (hinv : IsInvariantAlong (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
    (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
      (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E₀)
  (A A' : Finset (X →+ ℤ))
  (hsupp : ∀ V : (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left.Opens,
    Disjoint (V : Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left)
      ((prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
          (⋃ l ∈ A, ρ.schubertVariety B M l) ∩
        (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
          (⋃ m ∈ A', ρ.schubertVariety B N m)) → IsZeroOn E₀ V)

include hG hE₀ hinv hsupp in
/-- **The profile of the cohomology along a constant factor** of an invariant module on pairs. -/
theorem exists_profile_productHomology (J : SmoothVariety k) :
    ∃ S₀ : Finset ((X →+ ℤ) × (X →+ ℤ)), (∀ p ∈ S₀, B.IsDominant p.1 ∧ B.IsDominant p.2) ∧
      ∀ (i : ℤ) (z : point ⟶ ambientPair ρ M N),
        let K := productHomology (P := P) (X := ambientPair ρ M N) J
          ⟨_, haveI := (ambientPair ρ M N).property.1
            holonomicComplexes_single (ambientPair ρ M N).obj hE₀⟩ i
        let T := fun p : {p // p ∈ S₀} => (fun q : LoopGroup k H k × LoopGroup k H k =>
              (prod.lift (ρ.loopPoint M q.1) (ρ.loopPoint N q.2)).left.base
                (IsLocalRing.closedPoint k)) ''
            {q | ρ.IsBounded M q.1 ∧ ρ.IsBounded N q.2 ∧
              loopQuotientPoint k H (CommAlgCat.of k k) q.1 ∈ B.arcOrbit p.1.1 ∧
              loopQuotientPoint k H (CommAlgCat.of k k) q.2 ∈ B.arcOrbit p.1.2}
        (IsZero ((P.holPull z).obj K) ∨ ∃ p, pointImage z ∈ T p ∧
          ((P.holPull z).obj K).obj.IsGE (p.1.1 B.twoRho + p.1.2 B.twoRho)) ∧
        (IsZero ((P.holPull z).obj ((P.holDual _).obj (.op K))) ∨ ∃ p, pointImage z ∈ T p ∧
          ((P.holPull z).obj ((P.holDual _).obj (.op K))).obj.IsGE
            (p.1.1 B.twoRho + p.1.2 B.twoRho)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := (ambientPair ρ M N).property.1
  obtain ⟨S₀, hS₀, hprof⟩ := exists_pairProfile.{w} (M := M) (N := N) hG B ρ P
    (ambientPair ρ M N).property
  refine ⟨S₀, fun p hp => ⟨(hS₀ p hp).1, (hS₀ p hp).2.1⟩, fun i z => ?_⟩
  intro K T
  -- the jets of the two factors
  have := JetAlgebra.smooth k H (2 * M)
  have := JetAlgebra.smooth k H (2 * N)
  let Y : SmoothVariety k := ⟨familySource ρ (JetAlgebra k H (2 * M)) M ⨯
      familySource ρ (JetAlgebra k H (2 * N)) N, smoothSeparated_prod
    (smoothSeparated_familySource ρ (JetAlgebra k H (2 * M)) M)
    (smoothSeparated_familySource ρ (JetAlgebra k H (2 * N)) N)⟩
  let a : Y ⟶ ambientPair ρ M N :=
    ObjectProperty.homMk (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
  let p : Y ⟶ ambientPair ρ M N :=
    ObjectProperty.homMk (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))))
  obtain ⟨m, _, _⟩ := exists_smoothOfRelativeDimension_ambientAction ρ M
  obtain ⟨n, _, _⟩ := exists_smoothOfRelativeDimension_ambientAction ρ N
  have : SmoothOfRelativeDimension (m + n) (toSchemeHom a) :=
    smoothOfRelativeDimension_prod_map (ρ.ambientAction M) (ρ.ambientAction N) m n
  have : SmoothOfRelativeDimension (m + n) (toSchemeHom p) :=
    smoothOfRelativeDimension_prod_map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) m n
  obtain ⟨F, hFhol, hF, hFzero, ⟨e⟩⟩ := exists_productHomology_iso I J hE₀ a p (m + n) hinv i
  replace e : K.obj ≅ _ := e
  clear_value K
  obtain ⟨eK⟩ := nonempty_iso_single_of_eq (V := ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k)
    (ambientPair ρ M N).property e rfl (K' := K) (F' := F) HEq.rfl HEq.rfl
  obtain ⟨F', -, hinv', hzero, ⟨eK'⟩⟩ :=
    exists_holDual_pair hG ρ P (ambientPair ρ M N).property eK hF hFhol
  exact ⟨hprof K F eK A A' (fun V hV => hFzero V (hsupp V hV))
      (fun x l m g h hl hm hg hh hgl hhm hx => isGE_holPull_pair hG B ρ P
        (ambientPair ρ M N).property eK hF x hl hm hg hh hgl hhm hx) z,
    hprof _ F' eK' A A' (fun V hV => hzero V (hFzero V (hsupp V hV)))
      (fun x l m g h hl hm hg hh hgl hhm hx => isGE_holPull_pair hG B ρ P
        (ambientPair ρ M N).property eK' hinv' x hl hm hg hh hgl hhm hx) z⟩

variable {S : SmoothVariety k} {π : S ⟶ ambientPair ρ M M'} {J : SmoothVariety k} {d : ℕ}
  {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}

include hG hE₀ hinv hsupp in
/-- **The costalks of every cohomology module of a twisted product** and of its dual are those of
twisted pairs, for one finite set of pairs of dominant cocharacters. -/
theorem exists_hasPairCostalks_pushHomology
    (hc : HasTwistedCharts (X := ambientPair ρ M N) π J d E E₀ (IsTwistedPoint ρ))
    (hE : IsHolonomicDModule E) :
    ∃ S₀ : Finset ((X →+ ℤ) × (X →+ ℤ)), (∀ p ∈ S₀, B.IsDominant p.1 ∧ B.IsDominant p.2) ∧
      ∀ i : ℤ,
        let K := pushHomology (P := P) π
          ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩ i
        HasPairCostalks ρ B P S₀ K ∧ HasPairCostalks ρ B P S₀ ((P.holDual _).obj (.op K)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨S₀, hS₀, hprof⟩ := exists_profile_productHomology ρ hG B hE₀ hinv A A' hsupp J
  refine ⟨S₀, hS₀, fun i => ?_⟩
  intro K
  refine ⟨fun x => ?_, fun x => ?_⟩ <;>
  · have h := hc.costalkProfile I hE hE₀ _ _
      (fun p : {p // p ∈ S₀} => pairPoints ρ B M M' p.1.1 p.1.2)
      (fun p => p.1.1 B.twoRho + p.1.2 B.twoRho) id (fun _ => le_rfl)
      (fun x z hxz p hp => mem_pairPoints_of_isTwistedPoint ρ hG B hxz hp) hprof i x
    first
      | exact h.1.imp id fun ⟨p, hp, hge⟩ => ⟨p.1, p.2, hp, hge⟩
      | exact h.2.imp id fun ⟨p, hp, hge⟩ => ⟨p.1, p.2, hp, hge⟩

end SatakePackage.LanglandsSatake

end
