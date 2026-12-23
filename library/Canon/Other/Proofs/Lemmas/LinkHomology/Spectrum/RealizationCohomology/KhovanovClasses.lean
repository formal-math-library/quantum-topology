import Canon.Other.Proofs.Lemmas.Algebra.Homology.ElementComplexCochains
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovCubeComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology

/-!
# Cochain classes of a realisation of a Khovanov functor

For a refinement of a Khovanov functor the cochains on the chains modulo those at the base point
of the realisation, with values in any commutative ring, have Khovanov homology as classes.
-/

noncomputable section

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex

/-- Below degree `k` the complex of a functor on the cube has no elements. -/
theorem isEmpty_vertexIndex {n k q : ℕ} {F : BurnsideCubeFunctor n} (h : q < k) :
    IsEmpty (VertexIndex F k q) :=
  ⟨fun z => absurd z.2 (by omega)⟩

theorem subsingleton_vertexIndex_finsupp {n k q : ℕ} {F : BurnsideCubeFunctor n} (h : q < k) :
    Subsingleton (VertexIndex F k q →₀ ℤ) :=
  have := isEmpty_vertexIndex (F := F) h
  inferInstance

section Realization

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The complex of a functor on the cube as chains of the realisation modulo the base point. -/
def realizationHom (hk : 0 < k) :
    Hom (vertexComplex (cubicalBoundary_cubicalBoundary r hk)) (offBaseComplex (base r)) :=
  (cubeHom r hk).comp (fundHom _)

theorem isHomologyIso_realizationHom (hk : 0 < k) : (realizationHom r hk).IsHomologyIso :=
  (isHomologyIso_cubeHom r hk).comp (isHomologyIso_fundHom _)

/-- The cochain classes of a realisation relative to its base point are those of the complex of
the functor on the cube. -/
def realizationClassesEquiv (hk : 0 < k) (G : Type) [AddCommGroup G] (q : ℕ) :
    (offBaseComplex (base r)).CochainClasses G q ≃+
      (vertexComplex (cubicalBoundary_cubicalBoundary r hk)).CochainClasses G q :=
  haveI : Subsingleton ((vertexComplex (cubicalBoundary_cubicalBoundary r hk)).X 0) :=
    subsingleton_vertexIndex_finsupp hk
  (isHomologyIso_realizationHom r hk).classesEquiv isFree_ofBasis isFree_ofBasis G q

end Realization

variable (R : Type) [CommRing R] {D : LinkDiagram} {j i : ℤ}

/-- There is no Khovanov homology in homological degrees below `-n₋`. -/
theorem subsingleton_khovanovHomology (h : i + D.numNegative < 0) :
    Subsingleton (khovanovHomology R D i j) := by
  have hbot : khovanovCycles R D i j = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc =>
    funext fun g => hc.1 g fun hg => by
      have := hg.1
      rw [KhovanovGenerator.homologicalDegree, KhovanovGenerator.bracketHeight] at this
      omega
  have : Subsingleton (khovanovCycles R D i j) := Submodule.subsingleton_iff_eq_bot.2 hbot
  exact (Submodule.mkQ_surjective _).subsingleton

variable {F : BurnsideCubeFunctor D.numCrossings} {k q : ℕ}
  {gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ ({j} : Set ℤ)}}
  (hdd : ∀ p x, cubicalBoundary F k p (cubicalBoundary F k (p + 1) x) = 0)

theorem comp_vertexBoundary_eq_zero {f : (VertexIndex F k q →₀ ℤ) →+ R}
    (hf : f ∈ (vertexComplex hdd).cocycles R q) : f.comp (vertexBoundary F k q) = 0 :=
  AddMonoidHom.ext fun x =>
    (congrArg f (ofBasis_d (hδ := vertexBoundary_vertexBoundary hdd) q x)).symm.trans
      (mem_cocycles.1 hf x)

/-- A cocycle of the complex on the cube as a class of Khovanov homology. -/
def khovanovClassMap (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k) :
    (vertexComplex hdd).cocycles R q →+ khovanovHomology R D i j :=
  (Submodule.mkQ _).toAddMonoidHom.comp
    ((((khovanovChains R D i j).subtype.toAddMonoidHom.comp
      (cubeCochainEquiv gen hq).toLinearMap.toAddMonoidHom).comp
        ((vertexComplex hdd).cocycles R q).subtype).codRestrict (khovanovCycles R D i j)
          fun f => (mem_khovanovCycles_cubeCochain_iff gen hD hedge hq _).2
            (comp_vertexBoundary_eq_zero R hdd f.2))

theorem khovanovClassMap_surjective (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k) :
    Function.Surjective (khovanovClassMap R hdd hD hedge hq) := fun c => by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨f, hf⟩ := (cubeCochainEquiv gen hq).surjective ⟨x, hx.1⟩
  have hfx : (cubeCochainEquiv gen hq f).1 = x := congrArg Subtype.val hf
  have h0 := (mem_khovanovCycles_cubeCochain_iff gen hD hedge hq f).1 (hfx ▸ hx)
  refine ⟨⟨f, mem_cocycles.2 fun b => ?_⟩, congrArg (Submodule.mkQ _) (Subtype.ext hfx)⟩
  exact (congrArg f (ofBasis_d (hδ := vertexBoundary_vertexBoundary hdd) q b)).trans
    (DFunLike.congr_fun h0 b)

theorem ker_khovanovClassMap (hk : 0 < k) (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k) :
    (khovanovClassMap R hdd hD hedge hq).ker =
      ((vertexComplex hdd).coboundaries R q).addSubgroupOf ((vertexComplex hdd).cocycles R q) := by
  rcases q with - | p
  · have : Subsingleton ((vertexComplex hdd).X 0) := subsingleton_vertexIndex_finsupp hk
    have : Subsingleton ((vertexComplex hdd).X 0 →+ R) :=
      ⟨fun f g => AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    refine AddSubgroup.ext fun f => ?_
    obtain rfl : f = 0 := Subsingleton.elim _ _
    exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  · refine AddSubgroup.ext fun f => ?_
    have hd : (vertexComplex hdd).d (p + 1) p = vertexBoundary F k p :=
      basedD_succ (vertexBoundary F k) p
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_coboundaries]
    refine ((Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_comap.trans
      (mem_khovanovBoundaries_cubeCochain_iff gen hD hedge hq f.1))).trans ?_
    show _ ↔ ∃ a, f.1 = AddMonoidHom.comp a ((vertexComplex hdd).d (p + 1) p)
    rw [hd]

/-- The classes of the complex on the cube are Khovanov homology. -/
def khovanovClassesEquiv (hk : 0 < k) (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k) :
    (vertexComplex hdd).CochainClasses R q ≃+ khovanovHomology R D i j :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_khovanovClassMap R hdd hk hD hedge hq).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (khovanovClassMap_surjective R hdd hD hedge hq))

/-- For a refinement of a Khovanov functor the cochain classes of the realisation relative to its
base point are the Khovanov homology. -/
theorem nonempty_classes_addEquiv {P : Bool} (hF : IsKhovanovFunctor D {j} F P)
    (hD : D.IsPlanar) (hk : 0 < k) (r : SpatialRefinement F k)
    (hq : (q : ℤ) = i + D.numNegative + k) :
    Nonempty ((offBaseComplex (base r)).CochainClasses R q ≃+ khovanovHomology R D i j) := by
  obtain ⟨gen, hedge, -⟩ := hF
  exact ⟨(realizationClassesEquiv r hk R q).trans
    (khovanovClassesEquiv R (gen := gen) _ hk hD hedge hq)⟩

end Canon.LinkHomology.RealizationCohomology

end
