import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.FibreStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SemismallPieces

/-!
# The costalk profile of a module on pairs of lattices

On the product of the lattice ambients of levels `M` and `N` a module that vanishes off a product
of Schubert varieties has non-zero costalks only at pairs of points of bounded loops, over the
orbits of finitely many pairs of dominant cocharacters; so a bound for the costalks at these pairs
is a costalk profile.

## Main results

* `LanglandsSatake.exists_bounded_loop_of_mem_schubertVariety`
* `LanglandsSatake.exists_pair_of_mem_support`
* `LanglandsSatake.exists_pairProfile`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison Topology TopologicalSpace

open LanglandsStatement (MatrixRealisation)

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

section Points

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The image of a rational point of a variety is closed. -/
theorem pointImage_mem_closedPoints {Y : SmoothVariety k} (x : point ⟶ Y) :
    pointImage x ∈ closedPoints Y.obj.left := by
  have h := (toSchemeHom x).isClosedEmbedding.isClosed_range
  have hr : Set.range (toSchemeHom x) = {pointImage x} := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun p => ?_)
      (Set.singleton_subset_iff.2 ⟨_, rfl⟩)
    exact congrArg (toSchemeHom x) (Subsingleton.elim p default)
  rw [mem_closedPoints_iff, ← hr]
  exact h

/-- A rational point of a product whose projections have the closed points of two rational points
is their pair. -/
theorem pointImage_eq_prodLift {A B : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom] (hY : smoothSeparated k (A ⨯ B))
    (x : point ⟶ (⟨A ⨯ B, hY⟩ : SmoothVariety k)) (p : rationalPointObj ⟶ A)
    (q : rationalPointObj ⟶ B)
    (hp : (prod.fst : A ⨯ B ⟶ A).left (pointImage x) =
      p.left.base (IsLocalRing.closedPoint k))
    (hq : (prod.snd : A ⨯ B ⟶ B).left (pointImage x) =
      q.left.base (IsLocalRing.closedPoint k)) :
    pointImage x = (prod.lift p q).left.base (IsLocalRing.closedPoint k) := by
  let x' : rationalPointObj ⟶ A ⨯ B :=
    Over.homMk (toSchemeHom x) ((Over.w x.hom).trans rationalPointObj_hom.symm)
  have himage : x'.left.base (IsLocalRing.closedPoint k) = pointImage x :=
    congrArg (toSchemeHom x) (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)
  have h₁ : x' ≫ prod.fst = p :=
    eq_of_closedPoint_eq ((congrArg _ himage).trans hp)
  have h₂ : x' ≫ prod.snd = q :=
    eq_of_closedPoint_eq ((congrArg _ himage).trans hq)
  rw [← himage, ← h₁, ← h₂, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (B : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {M N : ℕ}

include hG

/-- A closed point of a Schubert variety is the point of a bounded loop, over the orbit of a
dominant cocharacter of that level. -/
theorem exists_bounded_loop_of_mem_schubertVariety {l : X →+ ℤ}
    {z : (ρ.latticeAmbient N k).left} (hz : z ∈ ρ.schubertVariety B N l)
    (hzc : z ∈ closedPoints (ρ.latticeAmbient N k).left) :
    ∃ (g : LoopGroup k H k) (ν : X →+ ℤ), ρ.IsBounded N g ∧ B.IsDominant ν ∧
      ρ.IsBounded N (B.loopPoint ν) ∧
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ B.arcOrbit ν ∧
      ρ.loopClosedPoint N g = z := by
  obtain ⟨g, ⟨hg, -⟩, he⟩ := (ρ.closure_levelPoints_inter_closedPoints_eq hG B
    (isClosed_closure (s := B.arcOrbit l))).subset
    ⟨ρ.schubertVariety_subset_closure_levelPoints B l hz, hzc⟩
  obtain ⟨ν, -, hν, hνb, -, hmem, -, -⟩ := exists_stratum B hG ρ hg
  exact ⟨g, ν, hg, hν, hνb, hmem, he⟩

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)
  (hY : smoothSeparated k (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k))

omit [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A rational point over two finite unions of Schubert varieties is the pair of two bounded
loops. -/
theorem exists_pair_of_mem_support (S T : Finset (X →+ ℤ))
    (x : point ⟶ (⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k, hY⟩ : SmoothVariety k))
    (hx₁ : (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (pointImage x) ∈
      ⋃ l ∈ S, ρ.schubertVariety B M l)
    (hx₂ : (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (pointImage x) ∈
      ⋃ m ∈ T, ρ.schubertVariety B N m) :
    ∃ (l m : X →+ ℤ) (g h : LoopGroup k H k), B.IsDominant l ∧ B.IsDominant m ∧
      ρ.IsBounded M (B.loopPoint l) ∧ ρ.IsBounded N (B.loopPoint m) ∧
      ρ.IsBounded M g ∧ ρ.IsBounded N h ∧
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ B.arcOrbit l ∧
      loopQuotientPoint k H (CommAlgCat.of k k) h ∈ B.arcOrbit m ∧
      pointImage x = (prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h)).left.base
        (IsLocalRing.closedPoint k) := by
  have hA : smoothSeparated k (ρ.latticeAmbient M k) := by
    have := ρ.isProper_latticeAmbient M k
    exact ⟨ρ.smooth_latticeAmbient M k, inferInstance, inferInstance⟩
  have hB : smoothSeparated k (ρ.latticeAmbient N k) := by
    have := ρ.isProper_latticeAmbient N k
    exact ⟨ρ.smooth_latticeAmbient N k, inferInstance, inferInstance⟩
  have := hA.1
  have := hB.1
  obtain ⟨l₀, -, hl₀⟩ := Set.mem_iUnion₂.1 hx₁
  obtain ⟨m₀, -, hm₀⟩ := Set.mem_iUnion₂.1 hx₂
  obtain ⟨g, l, hg, hl, hlb, hgl, hgx⟩ := exists_bounded_loop_of_mem_schubertVariety hG B ρ hl₀
    (pointImage_mem_closedPoints (x ≫ (ObjectProperty.homMk prod.fst :
      (⟨_, hY⟩ : SmoothVariety k) ⟶ ⟨ρ.latticeAmbient M k, hA⟩)))
  obtain ⟨h, m, hh, hm, hmb, hhm, hhx⟩ := exists_bounded_loop_of_mem_schubertVariety hG B ρ hm₀
    (pointImage_mem_closedPoints (x ≫ (ObjectProperty.homMk prod.snd :
      (⟨_, hY⟩ : SmoothVariety k) ⟶ ⟨ρ.latticeAmbient N k, hB⟩)))
  exact ⟨l, m, g, h, hl, hm, hlb, hmb, hg, hh, hgl, hhm,
    pointImage_eq_prodLift hY x _ _ hgx.symm hhx.symm⟩

/-- **The costalk profile of a module on pairs.** A holonomic complex that is a module vanishing off
a product of finite unions of Schubert varieties, with costalks in degrees at least
`⟨2ρ, l⟩ + ⟨2ρ, m⟩` at the pairs of loops over `Gr^l` and `Gr^m`, has a profile by finitely many
pairs of dominant cocharacters, the same for all such complexes of these levels. -/
theorem exists_pairProfile :
    ∃ S₀ : Finset ((X →+ ℤ) × (X →+ ℤ)),
      (∀ p ∈ S₀, B.IsDominant p.1 ∧ B.IsDominant p.2 ∧ ρ.IsBounded M (B.loopPoint p.1) ∧
        ρ.IsBounded N (B.loopPoint p.2)) ∧
      ∀ (K : Hol.{w} (⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k, hY⟩ : SmoothVariety k))
        (E : SheafOfModules.{u} (differentialOperatorSheaf
          (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k)))
        (_ : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj E) (S T : Finset (X →+ ℤ))
        (_ : ∀ V : (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left.Opens,
          Disjoint (V : Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left)
            ((prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
                (⋃ l ∈ S, ρ.schubertVariety B M l) ∩
              (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
                (⋃ m ∈ T, ρ.schubertVariety B N m)) → IsZeroOn E V)
        (_ : ∀ (x : point ⟶ (⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k, hY⟩ :
            SmoothVariety k)) (l m : X →+ ℤ) (g h : LoopGroup k H k),
          B.IsDominant l → B.IsDominant m → ρ.IsBounded M g → ρ.IsBounded N h →
          loopQuotientPoint k H (CommAlgCat.of k k) g ∈ B.arcOrbit l →
          loopQuotientPoint k H (CommAlgCat.of k k) h ∈ B.arcOrbit m →
          pointImage x = (prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h)).left.base
            (IsLocalRing.closedPoint k) →
          ((P.holPull x).obj K).obj.IsGE (l B.twoRho + m B.twoRho))
        (x : point ⟶ (⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k, hY⟩ : SmoothVariety k)),
        IsZero ((P.holPull x).obj K) ∨ ∃ p : {p // p ∈ S₀},
          pointImage x ∈ (fun q : LoopGroup k H k × LoopGroup k H k =>
              (prod.lift (ρ.loopPoint M q.1) (ρ.loopPoint N q.2)).left.base
                (IsLocalRing.closedPoint k)) ''
            {q | ρ.IsBounded M q.1 ∧ ρ.IsBounded N q.2 ∧
              loopQuotientPoint k H (CommAlgCat.of k k) q.1 ∈ B.arcOrbit p.1.1 ∧
              loopQuotientPoint k H (CommAlgCat.of k k) q.2 ∈ B.arcOrbit p.1.2} ∧
          ((P.holPull x).obj K).obj.IsGE (p.1.1 B.twoRho + p.1.2 B.twoRho) := by
  classical
  refine ⟨(finite_strata B hG ρ (M := M)).toFinset ×ˢ (finite_strata B hG ρ (M := N)).toFinset,
    fun p hp => ?_, fun K E e S T hE hcost x => ?_⟩
  · simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact ⟨hp.1.1, hp.2.1, hp.1.2, hp.2.2⟩
  let Z : Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left :=
    (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
        (⋃ l ∈ S, ρ.schubertVariety B M l) ∩
      (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
        (⋃ m ∈ T, ρ.schubertVariety B N m)
  have hZ : IsClosed Z :=
    ((S.finite_toSet.isClosed_biUnion fun l _ => isClosed_closure).preimage
      (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left.continuous).inter
      ((T.finite_toSet.isClosed_biUnion fun m _ => isClosed_closure).preimage
        (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left.continuous)
  by_cases hx : pointImage x ∈ Z
  · obtain ⟨l, m, g, h, hl, hm, hlb, hmb, hg, hh, hgl, hhm, heq⟩ :=
      exists_pair_of_mem_support hG B ρ hY S T x hx.1 hx.2
    exact Or.inr ⟨⟨(l, m), by simp [hl, hm, hlb, hmb]⟩, ⟨(g, h), ⟨hg, hh, hgl, hhm⟩, heq.symm⟩,
      hcost x l m g h hl hm hg hh hgl hhm heq⟩
  · exact Or.inl (isZero_holPull_of_isZeroOn P K e (W := ⟨Zᶜ, hZ.isOpen_compl⟩)
      (hE _ disjoint_compl_left) x hx)

end SatakePackage.LanglandsSatake

end
