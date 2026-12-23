import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorUnique
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CubicalComplex

/-!
# The cube complex of a Khovanov functor and the Khovanov complex

The cochains of the complex of a Khovanov functor on the cube, with values in any commutative
ring, are the chains of the Khovanov complex in the bidegrees of the functor, and the coboundary
is minus the Khovanov differential.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex KhovanovGenerator

variable {R : Type} [CommRing R] {D : LinkDiagram}

/-- The structure constants of Khovanov's algebra are `0` or `1`. -/
theorem frobeniusMul_zero_eq (a b c : KhovanovLabel) :
    frobeniusMul (0 : R) 0 a b c = if frobeniusMul (0 : ℤ) 0 a b c ≠ 0 then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> simp [frobeniusMul]

/-- The structure constants of Khovanov's coalgebra are `0` or `1`. -/
theorem frobeniusComul_zero_eq (a b c : KhovanovLabel) :
    frobeniusComul (0 : R) 0 a b c = if frobeniusComul (0 : ℤ) 0 a b c ≠ 0 then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> simp [frobeniusComul]

/-- The unsigned entries of the Khovanov differential are `0` or `1`. -/
theorem edgeCoeff_zero_eq {E : UnorientedDiagram} (a : Fin E.numCrossings)
    (g g' : KhovanovGenerator E) :
    edgeCoeff (0 : R) 0 a g g' = if edgeCoeff (0 : ℤ) 0 a g g' ≠ 0 then 1 else 0 := by
  unfold edgeCoeff
  split_ifs <;> simp_all [frobeniusMul_zero_eq (R := R), frobeniusComul_zero_eq (R := R)]

variable {j : ℤ} {F : BurnsideCubeFunctor D.numCrossings}
  (gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ ({j} : Set ℤ)})

/-- The generator of an element over a vertex. -/
def generatorOf {k q : ℕ} (z : VertexIndex F k q) : KhovanovGenerator D.toUnorientedDiagram :=
  (gen z.1.1 z.1.2).1

theorem generatorOf_state {k q : ℕ} (z : VertexIndex F k q) :
    (generatorOf gen z).state = vertexState z.1.1 :=
  (gen z.1.1 z.1.2).2.1

theorem generatorOf_injective {k q : ℕ} :
    Function.Injective (generatorOf gen (k := k) (q := q)) := by
  rintro ⟨⟨v, x⟩, hx⟩ ⟨⟨w, y⟩, hy⟩ h
  obtain rfl : v = w := vertexState_injective <| by
    rw [← (gen v x).2.1, ← (gen w y).2.1]
    exact congrArg KhovanovGenerator.state h
  obtain rfl : x = y := (gen v).injective (Subtype.ext h)
  rfl

variable {i : ℤ} {k q : ℕ}

theorem generatorOf_mem (hq : (q : ℤ) = i + D.numNegative + k) (z : VertexIndex F k q) :
    (generatorOf gen z).homologicalDegree = i ∧ (generatorOf gen z).quantumDegree = j := by
  refine ⟨?_, (gen z.1.1 z.1.2).2.2⟩
  have h := z.2
  rw [KhovanovGenerator.homologicalDegree, KhovanovGenerator.bracketHeight,
    generatorOf_state gen z]
  omega

/-- The vertices over a degree, with their elements, are the generators of a bidegree. -/
theorem exists_generatorOf_eq (hq : (q : ℤ) = i + D.numNegative + k)
    {g : KhovanovGenerator D.toUnorientedDiagram} (hi : g.homologicalDegree = i)
    (hj : g.quantumDegree = j) : ∃ z : VertexIndex F k q, generatorOf gen z = g := by
  obtain ⟨v, hv⟩ : ∃ v : CubeVertex D.numCrossings, vertexState v = g.state :=
    ⟨_, vertexState_vertexOfState g.state⟩
  rw [KhovanovGenerator.homologicalDegree, KhovanovGenerator.bracketHeight, ← hv] at hi
  refine ⟨⟨⟨v, (gen v).symm ⟨g, hv.symm, hj⟩⟩, show (vertexState v).card + k = q by omega⟩, ?_⟩
  show (gen v ((gen v).symm ⟨g, hv.symm, hj⟩)).1 = g
  rw [Equiv.apply_symm_apply]

/-- The vertices over a degree with their elements form the basis of a bidegree. -/
def vertexIndexEquiv (hq : (q : ℤ) = i + D.numNegative + k) :
    VertexIndex F k q ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
      g.homologicalDegree = i ∧ g.quantumDegree = j} :=
  Equiv.ofBijective (fun z => ⟨generatorOf gen z, generatorOf_mem gen hq z⟩)
    ⟨fun _ _ h => generatorOf_injective gen (congrArg Subtype.val h), fun g =>
      (exists_generatorOf_eq gen hq g.2.1 g.2.2).imp fun _ h => Subtype.ext h⟩

/-- A coefficient of the boundary of the cube complex is minus an entry of the differential. -/
theorem vertexBoundaryValue_apply (hedge : EdgeCondition gen) (z : VertexIndex F k (q + 1))
    (z' : VertexIndex F k q) :
    ((vertexBoundaryValue q z z' : ℤ) : R) =
      -khovanovDifferential R D (Pi.single (generatorOf gen z') 1) (generatorOf gen z) := by
  rw [khovanovDifferential, bracketDifferential_single, vertexBoundaryValue, Finsupp.neg_apply,
    Finsupp.finsetSum_apply, Int.cast_neg, Int.cast_sum, neg_inj]
  by_cases hzz : ∃ a, a ∈ vertexState z.1.1 ∧ vertexState z'.1.1 = (vertexState z.1.1).erase a
  · obtain ⟨a, ha, hz'⟩ := hzz
    have hv : z'.1.1 = clearBit z.1.1 a := vertexState_injective (by rw [vertexState_clearBit, hz'])
    have hc : a ∉ (generatorOf gen z').state := by
      rw [generatorOf_state, hz']
      exact Finset.notMem_erase a _
    have hk : (generatorOf gen z).state = insert a (generatorOf gen z').state := by
      rw [generatorOf_state, generatorOf_state, hz', Finset.insert_erase ha]
    rw [Finset.sum_eq_single ⟨a, ha⟩ ?_ (by simp), differentialCoeff_of_insert hc hk]
    · obtain ⟨⟨w, y⟩, hy⟩ := z'
      change w = _ at hv
      subst hv
      rw [Finsupp.smul_apply,
        Finsupp.mapDomain_apply (fun y₁ y₂ h => by simpa using h), edgeImage_apply,
        hedge z.1.1 _ (clearBit_lt ha)
          (by rw [vertexState_clearBit, Finset.card_erase_add_one ha]) z.1.2 y,
        khovanovDifferential, bracketDifferential_single]
      change ((edgeSign z.1.1 a • _ : ℤ) : R) = _
      rw [show (gen _ y).1 = generatorOf gen ⟨⟨_, y⟩, hy⟩ from rfl,
        show (gen z.1.1 z.1.2).1 = generatorOf gen z from rfl, differentialCoeff_of_insert hc hk,
        edgeCoeff_zero_eq (R := R), smul_eq_mul, Int.cast_mul, edgeSign]
      rw [generatorOf_state, vertexState_clearBit, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp)]
      simp
    · rintro ⟨b, hb⟩ - hba
      rw [Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range, smul_zero, Int.cast_zero]
      rintro ⟨y, rfl⟩
      refine hba (Subtype.ext ?_)
      by_contra hne
      have := hz'
      rw [show vertexState (clearBit z.1.1 b) = (vertexState z.1.1).erase b from
        vertexState_clearBit _ _] at this
      exact Finset.notMem_erase a (vertexState z.1.1)
        (this ▸ Finset.mem_erase.2 ⟨fun h => hne h.symm, ha⟩)
  · rw [differentialCoeff_eq_zero_of_forall]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range, smul_zero, Int.cast_zero]
      rintro ⟨y, rfl⟩
      exact hzz ⟨b, b.2, vertexState_clearBit _ _⟩
    · intro c hc hk
      rw [generatorOf_state] at hc
      rw [generatorOf_state, generatorOf_state] at hk
      exact hzz ⟨c, hk ▸ Finset.mem_insert_self _ _, by rw [hk, Finset.erase_insert hc]⟩

/-- The cochains of the cube complex in a degree are the Khovanov chains of a bidegree. -/
def cubeCochainEquiv (hq : (q : ℤ) = i + D.numNegative + k) :
    ((VertexIndex F k q →₀ ℤ) →+ R) ≃ₗ[R] khovanovChains R D i j where
  toFun f := ⟨fun g => if h : g.homologicalDegree = i ∧ g.quantumDegree = j then
      f (Finsupp.single ((vertexIndexEquiv gen hq).symm ⟨g, h⟩) 1) else 0,
    fun g hg => dif_neg hg⟩
  invFun c := ofValues fun z => c.1 (generatorOf gen z)
  map_add' f f' := by
    refine Subtype.ext (funext fun g => ?_)
    by_cases h : g.homologicalDegree = i ∧ g.quantumDegree = j <;> simp [h]
  map_smul' a f := by
    refine Subtype.ext (funext fun g => ?_)
    by_cases h : g.homologicalDegree = i ∧ g.quantumDegree = j <;> simp [h]
  left_inv f := by
    refine Finsupp.addHom_ext fun z t => ?_
    rw [ofValues_single]
    dsimp only
    rw [dif_pos (generatorOf_mem gen hq z), ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one,
      show (⟨generatorOf gen z, generatorOf_mem gen hq z⟩ : {g : KhovanovGenerator _ //
        g.homologicalDegree = i ∧ g.quantumDegree = j}) = vertexIndexEquiv gen hq z from rfl,
      Equiv.symm_apply_apply]
  right_inv c := by
    refine Subtype.ext (funext fun g => ?_)
    by_cases h : g.homologicalDegree = i ∧ g.quantumDegree = j
    · dsimp only
      rw [dif_pos h, ofValues_single, one_zsmul]
      exact congrArg (fun a => c.1 a.1) ((vertexIndexEquiv gen hq).apply_symm_apply ⟨g, h⟩)
    · dsimp only
      rw [dif_neg h, c.2 g h]

theorem cubeCochainEquiv_apply_generatorOf (hq : (q : ℤ) = i + D.numNegative + k)
    (f : (VertexIndex F k q →₀ ℤ) →+ R) (z : VertexIndex F k q) :
    (cubeCochainEquiv gen hq f).1 (generatorOf gen z) = f (Finsupp.single z 1) := by
  have := DFunLike.congr_fun ((cubeCochainEquiv gen hq).left_inv f) (Finsupp.single z 1)
  change ofValues _ _ = _ at this
  rwa [ofValues_single, one_zsmul] at this

/-- The coboundary of the cube complex is minus the Khovanov differential. -/
theorem khovanovDifferential_cubeCochainEquiv (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k) (f : (VertexIndex F k q →₀ ℤ) →+ R)
    (z : VertexIndex F k (q + 1)) :
    khovanovDifferential R D (cubeCochainEquiv gen hq f) (generatorOf gen z) =
      -f (vertexBoundary F k q (Finsupp.single z 1)) := by
  have : Fintype (VertexIndex F k q) := Fintype.ofEquiv _ (vertexIndexEquiv gen hq).symm
  have key : ∀ z', khovanovDifferential R D (Pi.single (generatorOf gen z') 1) (generatorOf gen z) *
      f (Finsupp.single z' 1) = -f (Finsupp.single z' (vertexBoundaryValue q z z')) := fun z' => by
    rw [show Finsupp.single z' (vertexBoundaryValue q z z') =
        vertexBoundaryValue q z z' • Finsupp.single z' (1 : ℤ) by simp, map_zsmul, zsmul_eq_mul,
      vertexBoundaryValue_apply gen hedge z z', neg_mul, neg_neg]
  rw [show vertexBoundary F k q (Finsupp.single z 1) = vertexBoundaryValue q z by
    rw [vertexBoundary, ofValues_single, one_zsmul],
    ← Finsupp.univ_sum_single (vertexBoundaryValue q z), map_sum, ← Finset.sum_neg_distrib]
  simp only [← key]
  conv_lhs => rw [← Finset.univ_sum_single ((cubeCochainEquiv gen hq f).1)]
  rw [map_sum, Finset.sum_apply]
  symm
  refine Finset.sum_of_injOn (generatorOf gen) (generatorOf_injective gen).injOn (by simp)
    (fun g _ hg => ?_) fun z' _ => ?_
  · rw [show (cubeCochainEquiv gen hq f).1 g = 0 from (cubeCochainEquiv gen hq f).2 g fun h => hg
      (by simpa using exists_generatorOf_eq gen hq h.1 h.2), Pi.single_zero, map_zero]
    rfl
  · rw [← cubeCochainEquiv_apply_generatorOf gen hq f z',
      show Pi.single (generatorOf gen z') ((cubeCochainEquiv gen hq f).1 (generatorOf gen z')) =
        (cubeCochainEquiv gen hq f).1 (generatorOf gen z') • Pi.single (generatorOf gen z') (1 : R)
        by rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm]

/-- The identification of cochains turns the coboundary into minus the differential. -/
theorem khovanovDifferential_cubeCochain (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k)
    (hq' : ((q + 1 : ℕ) : ℤ) = i + 1 + D.numNegative + k) (f : (VertexIndex F k q →₀ ℤ) →+ R) :
    khovanovDifferential R D (cubeCochainEquiv gen hq f) =
      -(cubeCochainEquiv gen hq' (f.comp (vertexBoundary F k q))).1 := by
  funext g
  rw [Pi.neg_apply]
  by_cases hg : g.homologicalDegree = i + 1 ∧ g.quantumDegree = j
  · obtain ⟨z, rfl⟩ := exists_generatorOf_eq gen hq' hg.1 hg.2
    rw [khovanovDifferential_cubeCochainEquiv gen hedge hq,
      cubeCochainEquiv_apply_generatorOf gen hq']
    rfl
  · rw [(cubeCochainEquiv gen hq' _).2 g hg, neg_zero]
    exact map_khovanovChains_le R hD i j
      (Submodule.mem_map_of_mem (cubeCochainEquiv gen hq f).2) g hg

/-- A cochain of the cube complex is a cocycle exactly when it names a Khovanov cycle. -/
theorem mem_khovanovCycles_cubeCochain_iff (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : (q : ℤ) = i + D.numNegative + k) (f : (VertexIndex F k q →₀ ℤ) →+ R) :
    (cubeCochainEquiv gen hq f).1 ∈ khovanovCycles R D i j ↔
      f.comp (vertexBoundary F k q) = 0 := by
  have hq' : ((q + 1 : ℕ) : ℤ) = i + 1 + D.numNegative + k := by omega
  rw [khovanovCycles, Submodule.mem_inf, LinearMap.mem_ker,
    khovanovDifferential_cubeCochain gen hD hedge hq hq', neg_eq_zero, ZeroMemClass.coe_eq_zero,
    LinearEquiv.map_eq_zero_iff]
  exact and_iff_right (cubeCochainEquiv gen hq f).2

/-- A cochain of the cube complex is a coboundary exactly when it names a Khovanov boundary. -/
theorem mem_khovanovBoundaries_cubeCochain_iff (hD : D.IsPlanar) (hedge : EdgeCondition gen)
    (hq : ((q + 1 : ℕ) : ℤ) = i + D.numNegative + k) (f : (VertexIndex F k (q + 1) →₀ ℤ) →+ R) :
    (cubeCochainEquiv gen hq f).1 ∈ khovanovBoundaries R D i j ↔
      ∃ a : (VertexIndex F k q →₀ ℤ) →+ R, f = a.comp (vertexBoundary F k q) := by
  have hqp : (q : ℤ) = i - 1 + D.numNegative + k := by omega
  have hq₁ : ((q + 1 : ℕ) : ℤ) = i - 1 + 1 + D.numNegative + k := by omega
  have key : ∀ a : (VertexIndex F k q →₀ ℤ) →+ R,
      khovanovDifferential R D (cubeCochainEquiv gen hqp a) =
        (cubeCochainEquiv gen hq ((-a).comp (vertexBoundary F k q))).1 := fun a => by
    funext g
    rw [khovanovDifferential_cubeCochain gen hD hedge hqp hq₁,
      show (-a).comp (vertexBoundary F k q) = -(a.comp (vertexBoundary F k q)) from rfl, map_neg,
      Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply]
    by_cases hg : g.homologicalDegree = i ∧ g.quantumDegree = j
    · obtain ⟨z, rfl⟩ := exists_generatorOf_eq gen hq hg.1 hg.2
      rw [cubeCochainEquiv_apply_generatorOf, cubeCochainEquiv_apply_generatorOf]
    · rw [(cubeCochainEquiv gen hq _).2 g hg,
        (cubeCochainEquiv gen hq₁ _).2 g fun h => hg ⟨by omega, h.2⟩]
  rw [khovanovBoundaries, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, e⟩
    refine ⟨-(cubeCochainEquiv gen hqp).symm ⟨c, hc⟩, (cubeCochainEquiv gen hq).injective
      (Subtype.ext ?_)⟩
    rw [← e, ← key, LinearEquiv.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    exact ⟨_, (cubeCochainEquiv gen hqp (-a)).2, by rw [key, neg_neg]⟩

end Canon.LinkHomology.RealizationCohomology
