import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagLocusCells
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationExchange

/-!
# Flag closures and direct sums of lattices

A change of slots that acts in the rows of the representation carries the sums of a lattice in
the flag closure of `l` and one in that of `m` into the flag closure of `l + m`.

## Main definitions

* `LanglandsSatake.IsRowwise`: a change of slots acts in each row in the same way.

## Main results

* `LanglandsSatake.mem_flagClosure_of_split`: the sum of two points, by their subspaces.
* `LanglandsSatake.familySumAmbient_fst_mem_flagClosure`: families of direct sums.
* `LanglandsSatake.isRowwise_slotRootSplit`: the splitting at two roots is rowwise.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement Module
  LanglandsStatement.MatrixRealisation Topology Grassmannian

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Rowwise

variable {R : Type u} [CommRing R] {n a b c : ℕ}

/-- A change of slots whose entries vanish between different rows and are the same in each. -/
def IsRowwise (P : Matrix (ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * c)))
    (ULift.{u} (Fin n × Fin (2 * b))) R) : Prop :=
  ∃ W : Matrix (Fin (2 * a) ⊕ Fin (2 * c)) (Fin (2 * b)) R,
    (∀ p q, P (Sum.inl p) q = if p.down.1 = q.down.1 then W (Sum.inl p.down.2) q.down.2 else 0) ∧
      ∀ p q, P (Sum.inr p) q = if p.down.1 = q.down.1 then W (Sum.inr p.down.2) q.down.2 else 0

variable {P : Matrix (ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * c)))
    (ULift.{u} (Fin n × Fin (2 * b))) R}

/-- A change of rings keeps rowwise changes of slots. -/
theorem IsRowwise.map (hP : IsRowwise P) {S : Type u} [CommRing S] (φ : R →+* S) :
    IsRowwise (P.map φ) := by
  obtain ⟨W, hl, hr⟩ := hP
  exact ⟨W.map φ, fun p q => by rw [Matrix.map_apply, hl]; split_ifs <;> simp,
    fun p q => by rw [Matrix.map_apply, hr]; split_ifs <;> simp⟩

/-- Summing over the slots of a row. -/
theorem sum_slots_ite {N : ℕ} (r : Fin n) (f : ULift.{u} (Fin n × Fin (2 * N)) → R) :
    (∑ p, if p.down.1 = r then f p else 0) = ∑ i, f ⟨(r, i)⟩ := by
  rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.ulift_symm_apply]
  rw [Finset.sum_eq_single r (fun x _ hx => Finset.sum_eq_zero fun i _ => if_neg hx)
    (fun h => absurd (Finset.mem_univ _) h)]
  exact Finset.sum_congr rfl fun i _ => if_pos rfl

/-- The value of a rowwise change of slots. -/
theorem IsRowwise.exists_vecMul_apply (hP : IsRowwise P) :
    ∃ W : Matrix (Fin (2 * a) ⊕ Fin (2 * c)) (Fin (2 * b)) R,
      ∀ (v : ULift.{u} (Fin n × Fin (2 * a)) → R) (w : ULift.{u} (Fin n × Fin (2 * c)) → R) q,
        (Sum.elim v w ᵥ* P) q = ∑ i, v ⟨(q.down.1, i)⟩ * W (Sum.inl i) q.down.2 +
          ∑ i, w ⟨(q.down.1, i)⟩ * W (Sum.inr i) q.down.2 := by
  obtain ⟨W, hl, hr⟩ := hP
  refine ⟨W, fun v w q => ?_⟩
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hl, hr, mul_ite, mul_zero]
  rw [sum_slots_ite q.down.1 fun p => v p * W (Sum.inl p.down.2) q.down.2,
    sum_slots_ite q.down.1 fun p => w p * W (Sum.inr p.down.2) q.down.2]

/-- A rowwise change of slots keeps the vectors of a set of rows. -/
theorem IsRowwise.vecMul_eq_zero (hP : IsRowwise P) {Q : Fin n → Prop}
    {v : ULift.{u} (Fin n × Fin (2 * a)) → R} {w : ULift.{u} (Fin n × Fin (2 * c)) → R}
    (hv : ∀ p, ¬ Q p.down.1 → v p = 0) (hw : ∀ p, ¬ Q p.down.1 → w p = 0)
    {q : ULift.{u} (Fin n × Fin (2 * b))} (hq : ¬ Q q.down.1) : (Sum.elim v w ᵥ* P) q = 0 := by
  obtain ⟨W, hW⟩ := hP.exists_vecMul_apply
  simp [hW, fun i => hv ⟨(q.down.1, i)⟩ hq, fun i => hw ⟨(q.down.1, i)⟩ hq]

/-- Linear changes of the rows commute with rowwise changes of slots. -/
theorem IsRowwise.vecMul_slotShift (hP : IsRowwise P) (B : Matrix (Fin n) (Fin n) R)
    (v : ULift.{u} (Fin n × Fin (2 * a)) → R) (w : ULift.{u} (Fin n × Fin (2 * c)) → R) :
    Sum.elim v w ᵥ* P ᵥ* LanglandsStatement.slotShift b B 0 =
      Sum.elim (v ᵥ* LanglandsStatement.slotShift a B 0)
        (w ᵥ* LanglandsStatement.slotShift c B 0) ᵥ* P := by
  obtain ⟨W, hW⟩ := hP.exists_vecMul_apply
  have hshift : ∀ {N : ℕ} (x : ULift.{u} (Fin n × Fin (2 * N)) → R)
      (q : ULift.{u} (Fin n × Fin (2 * N))),
      (x ᵥ* LanglandsStatement.slotShift N B 0) q = ∑ r, x ⟨(r, q.down.2)⟩ * B q.down.1 r := by
    intro N x q
    rw [Matrix.vecMul, dotProduct, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single q.down.2 (fun i _ hi => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · simp [LanglandsStatement.slotShift]
    · have hi' : (q.down.2 : ℕ) ≠ i := fun e => hi (Fin.ext e).symm
      simp [LanglandsStatement.slotShift, hi']
  funext q
  simp only [hW, hshift, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (γ := Fin (2 * a)), Finset.sum_comm (γ := Fin (2 * c))]
  congr 1 <;>
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => mul_right_comm _ _ _

end Rowwise

section Sums

variable {k : Type u} [Field k] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]

/-- The sum of two subspaces in the coordinates given by a matrix. -/
theorem splitEquations_orth (C : Matrix (ι ⊕ κ) ν k) (V₁ : Submodule k (ι → k))
    (V₂ : Submodule k (κ → k)) :
    splitEquations C (Grassmannian.orth V₁) (Grassmannian.orth V₂) =
      Grassmannian.orth ((V₁.prod V₂).map
        (C.vecMulLinear ∘ₗ (LinearEquiv.sumArrowLequivProdArrow ι κ k k).symm.toLinearMap)) := by
  have key : ∀ (v : ν → k) (x : ι → k) (y : κ → k), v ⬝ᵥ (Sum.elim x y ᵥ* C) =
      ((C *ᵥ v) ∘ Sum.inl) ⬝ᵥ x + ((C *ᵥ v) ∘ Sum.inr) ⬝ᵥ y := fun v x y => by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm, dotProduct,
      Fintype.sum_sum_type]
    rfl
  ext v
  rw [mem_splitEquations, Grassmannian.mem_orth]
  constructor
  · rintro ⟨h₁, h₂⟩ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [show (C.vecMulLinear ∘ₗ (LinearEquiv.sumArrowLequivProdArrow ι κ k k).symm.toLinearMap)
      (x, y) = Sum.elim x y ᵥ* C from rfl, key, h₁ x hx, h₂ y hy, add_zero]
  · refine fun h => ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have e := h _ ⟨(x, 0), ⟨hx, V₂.zero_mem⟩, rfl⟩
      rwa [show (C.vecMulLinear ∘ₗ (LinearEquiv.sumArrowLequivProdArrow ι κ k k).symm.toLinearMap)
        (x, 0) = Sum.elim x 0 ᵥ* C from rfl, key, dotProduct_zero, add_zero] at e
    · have e := h _ ⟨(0, y), ⟨V₁.zero_mem, hy⟩, rfl⟩
      rwa [show (C.vecMulLinear ∘ₗ (LinearEquiv.sumArrowLequivProdArrow ι κ k k).symm.toLinearMap)
        (0, y) = Sum.elim 0 y ᵥ* C from rfl, key, dotProduct_zero, zero_add] at e

omit [Fintype ν] in
/-- An injective image of a product of subspaces has the sum of the dimensions. -/
theorem finrank_map_prod {f : (ι → k) × (κ → k) →ₗ[k] (ν → k)} (hf : Function.Injective f)
    (V₁ : Submodule k (ι → k)) (V₂ : Submodule k (κ → k)) :
    finrank k ↥((V₁.prod V₂).map f) = finrank k V₁ + finrank k V₂ := by
  rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf _),
    LinearEquiv.finrank_eq (show ↥(V₁.prod V₂) ≃ₗ[k] V₁ × V₂ from
      { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
        invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }), finrank_prod]

end Sums

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ρ : MatrixRealisation k H}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}

/-- Dimensions of lattices add when levels and cocharacters do. -/
theorem flagDim_add (hab : a + c = b) (d e : X →+ ℤ) (i : Fin ρ.count)
    (R : Fin (ρ.size i) → Prop) [DecidablePred R] :
    flagDim F b (d + e) i R = flagDim F a d i R + flagDim F c e i R := by
  simp only [flagDim, ← Finset.sum_add_distrib, ← hab, Nat.cast_add, AddMonoidHom.add_apply]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Sums of points of flag loci**, by their subspaces. -/
theorem mem_flagLocus_of_split (hab : a + c = b)
    {C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k} (hC : ∀ j, IsRowwise (C j))
    (hinj : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) k, C j * D = 1)
        {d e : X →+ ℤ}
    {z₁ : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient a k).left}
    {z₂ : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient c k).left}
    {z : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient b k).left}
    (hz₁ : z₁ ≫ (ρ.latticeAmbient a k).hom = 𝟙 _) (hz₂ : z₂ ≫ (ρ.latticeAmbient c k).hom = 𝟙 _)
    (hz : z ≫ (ρ.latticeAmbient b k).hom = 𝟙 _)
    {V₁ : ∀ i, Submodule k (ρ.Slots i a → k)} {V₂ : ∀ i, Submodule k (ρ.Slots i c → k)}
    (h₁ : ∀ i, IsPointOf (z₁ ≫ ρ.ambientFactor a k i) (Grassmannian.orth (V₁ i)))
    (h₂ : ∀ i, IsPointOf (z₂ ≫ ρ.ambientFactor c k i) (Grassmannian.orth (V₂ i)))
    (h : ∀ i, IsPointOf (z ≫ ρ.ambientFactor b k i)
      (splitEquations (C i) (Grassmannian.orth (V₁ i)) (Grassmannian.orth (V₂ i))))
    (hm₁ : z₁.base (IsLocalRing.closedPoint k) ∈ flagLocus F a d)
    (hm₂ : z₂.base (IsLocalRing.closedPoint k) ∈ flagLocus F c e) :
    z.base (IsLocalRing.closedPoint k) ∈ flagLocus F b (d + e) := by
  classical
  simp only [splitEquations_orth] at h
  refine (mem_flagLocus_iff F hz h).2 fun i => ?_
  obtain ⟨d₁, f₁⟩ := (mem_flagLocus_iff F hz₁ h₁).1 hm₁ i
  obtain ⟨d₂, f₂⟩ := (mem_flagLocus_iff F hz₂ h₂).1 hm₂ i
  obtain ⟨D, hD⟩ := hinj i
  have hf : Function.Injective
      ((C i).vecMulLinear ∘ₗ
        (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.toLinearMap) :=
    (show Function.Injective (C i).vecMulLinear from
      Function.LeftInverse.injective (g := fun v => v ᵥ* D) fun v => by
        simp [Matrix.vecMul_vecMul, hD]).comp (LinearEquiv.injective _)
  refine ⟨?_, fun γ hγ r => ?_⟩
  · rw [finrank_map_prod hf, flagDim_add F hab, Nat.cast_add, d₁, d₂]
  rw [flagDim_add F hab]
  refine (add_le_add (f₁ γ hγ r) (f₂ γ hγ r)).trans ?_
  rw [← Nat.cast_add, ← finrank_map_prod hf]
  refine Int.ofNat_le.2 (Submodule.finrank_mono ?_)
  rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hx'⟩, hy, hy'⟩, rfl⟩
  refine ⟨⟨(x, y), ⟨hx, hy⟩, rfl⟩, fun q hq => ?_⟩
  change (Sum.elim x y ᵥ* C i ᵥ* LanglandsStatement.slotShift b (F i).inv 0) q = 0
  rw [(hC i).vecMul_slotShift]
  exact (hC i).vecMul_eq_zero (Q := fun t => γ ((F i).weight t) ≤ r) hx' hy' hq

/-- **Sums of points of flag closures**, by their subspaces. -/
theorem mem_flagClosure_of_split (hab : a + c = b)
    {C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k} (hC : ∀ j, IsRowwise (C j))
    (hinj : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) k, C j * D = 1)
        {l m : X →+ ℤ}
    {z₁ : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient a k).left}
    {z₂ : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient c k).left}
    {z : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient b k).left}
    (hz₁ : z₁ ≫ (ρ.latticeAmbient a k).hom = 𝟙 _) (hz₂ : z₂ ≫ (ρ.latticeAmbient c k).hom = 𝟙 _)
    (hz : z ≫ (ρ.latticeAmbient b k).hom = 𝟙 _)
    {V₁ : ∀ i, Submodule k (ρ.Slots i a → k)} {V₂ : ∀ i, Submodule k (ρ.Slots i c → k)}
    (h₁ : ∀ i, IsPointOf (z₁ ≫ ρ.ambientFactor a k i) (Grassmannian.orth (V₁ i)))
    (h₂ : ∀ i, IsPointOf (z₂ ≫ ρ.ambientFactor c k i) (Grassmannian.orth (V₂ i)))
    (h : ∀ i, IsPointOf (z ≫ ρ.ambientFactor b k i)
      (splitEquations (C i) (Grassmannian.orth (V₁ i)) (Grassmannian.orth (V₂ i))))
    (hm₁ : z₁.base (IsLocalRing.closedPoint k) ∈ flagClosure F a l)
    (hm₂ : z₂.base (IsLocalRing.closedPoint k) ∈ flagClosure F c m) :
    z.base (IsLocalRing.closedPoint k) ∈ flagClosure F b (l + m) := by
  obtain ⟨d, ⟨hd, hdl⟩, hd'⟩ := Set.mem_iUnion₂.1 hm₁
  obtain ⟨e, ⟨he, hem⟩, he'⟩ := Set.mem_iUnion₂.1 hm₂
  refine Set.mem_biUnion (x := d + e) ⟨?_, ?_⟩
    (mem_flagLocus_of_split F hab hC hinj hz₁ hz₂ hz h₁ h₂ h hd' he')
  · rw [P.loopPoint_add, ← hab]
    exact isBounded_mul ρ hd he
  · simp only [AddMonoidHom.add_apply]
    rcases hdl with rfl | hdl <;> rcases hem with rfl | hem
    · exact Or.inl rfl
    all_goals exact Or.inr (by omega)

omit [IsAlgClosed k] in
/-- A rational point of a union of Grassmannians has a subspace. -/
theorem exists_isPointOf_field {ι : Type u} [Fintype ι]
    (z : Spec (CommRingCat.of k) ⟶ (latticeFactor k ι).left)
    (hz : z ≫ (latticeFactor k ι).hom = 𝟙 _) :
    ∃ N : Submodule k (ι → k), IsPointOf z N := by
  obtain ⟨d, w, hw⟩ := exists_latticeFactorι k ι (z.base (IsLocalRing.closedPoint k))
  have hr : Set.range z.base ⊆ Set.range (latticeFactorι k ι d).base := by
    rintro _ ⟨x, rfl⟩
    exact ⟨w, hw.trans (congrArg z.base (Subsingleton.elim _ x))⟩
  have hfac := IsOpenImmersion.lift_fac (latticeFactorι k ι d) z hr
  refine ⟨_, d, ⟨IsOpenImmersion.lift (latticeFactorι k ι d) z hr, ?_⟩, rfl, hfac.symm⟩
  rw [← latticeFactorι_hom k ι d, ← Category.assoc]
  exact ((congrArg (· ≫ _) hfac).trans hz).trans (Spec.map_id _).symm

omit [IsAlgClosed k] in
/-- The values of a map to lattices at a point are those of its factors. -/
theorem isPointOf_comp_ambientFactor {T : Over (Spec (CommRingCat.of k))}
    {z : Spec (CommRingCat.of k) ⟶ T.left} {f : T ⟶ ρ.latticeAmbient a k} {j : Fin ρ.count}
    {V : Submodule k (ρ.Slots j a → k)} (h : IsPointOf (z ≫ (f ≫ latticeProj ρ a j).left) V) :
    IsPointOf ((z ≫ f.left) ≫ ρ.ambientFactor a k j) V := by
  rw [Category.assoc]
  exact h

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  (C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hC : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, C j * D = 1)

include hG in
/-- **Families of direct sums carry flag closures into the flag closure of the sum.** -/
theorem familySumAmbient_fst_mem_flagClosure (hab : a + c = b) (hrow : ∀ j, IsRowwise (C j))
    {l m : X →+ ℤ} (y : ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).left)
    (h₁ : (prod.fst ≫ prod.fst : _ ⟶ ρ.latticeAmbient a k).left.base y ∈ flagClosure F a l)
    (h₂ : (prod.fst ≫ prod.snd : _ ⟶ ρ.latticeAmbient c k).left.base y ∈ flagClosure F c m) :
    (familySumAmbient ρ C hC ≫ prod.fst).left.base y ∈ flagClosure F b (l + m) := by
  let T := (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R
  have : LocallyOfFiniteType T.hom := by
    have h := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k))
      @LocallyOfFiniteType
    refine ObjectProperty.prop_prod (MorphismProperty.overObj @LocallyOfFiniteType) _ _
      (ObjectProperty.prop_prod (MorphismProperty.overObj @LocallyOfFiniteType) _ _ ?_ ?_) ?_
    · have := ρ.smooth_latticeAmbient a k
      exact inferInstanceAs (LocallyOfFiniteType (ρ.latticeAmbient a k).hom)
    · have := ρ.smooth_latticeAmbient c k
      exact inferInstanceAs (LocallyOfFiniteType (ρ.latticeAmbient c k).hom)
    · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (RingHom.finiteType_algebraMap.2 ‹_›)
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  refine (IsLocallyClosed.subset_of_closedPoints
    (A := (prod.fst ≫ prod.fst : T ⟶ ρ.latticeAmbient a k).left.base ⁻¹' flagClosure F a l ∩
      (prod.fst ≫ prod.snd : T ⟶ ρ.latticeAmbient c k).left.base ⁻¹' flagClosure F c m)
    (B := (familySumAmbient ρ C hC ≫ prod.fst).left.base ⁻¹' flagClosure F b (l + m))
    (((isClosed_flagClosure F hG l).preimage (Scheme.Hom.continuous _)).inter
      ((isClosed_flagClosure F hG m).preimage (Scheme.Hom.continuous _))).isLocallyClosed
    ((isClosed_flagClosure F hG (l + m)).preimage (Scheme.Hom.continuous _)).isLocallyClosed
    ?_) ⟨h₁, h₂⟩
  rintro x ⟨⟨hx₁, hx₂⟩, hx⟩
  let z := pointOfClosedPoint T.hom x hx
  have hz : z ≫ T.hom = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hzx : z.base (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply _ _ _ _
  let φ : R →+* k := (Spec.preimage (z ≫ (prod.snd : T ⟶ baseOver k R).left)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = z ≫ (prod.snd : T ⟶ baseOver k R).left :=
    Spec.map_preimage _
  let _ : Algebra R k := φ.toAlgebra
  have : IsScalarTower k R k := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    have e : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap k R))) = Spec.map (𝟙 _) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hφ, Spec.map_id, Category.assoc]
      exact (congrArg (z ≫ ·) (Over.w _)).trans hz
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective e)).symm
  have hcomp : ∀ {Y : Over (Spec (CommRingCat.of k))} (f : T ⟶ Y),
      (z ≫ f.left) ≫ Y.hom = 𝟙 _ := fun f => by rw [Category.assoc, Over.w f, hz]
  have hev : ∀ {Y : Over (Spec (CommRingCat.of k))} (f : T ⟶ Y),
      (z ≫ f.left).base (IsLocalRing.closedPoint k) = f.left.base x := fun f =>
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg f.left.base hzx)
  choose N₁ hN₁ using fun j => exists_isPointOf_field _
    (hcomp ((prod.fst ≫ prod.fst : T ⟶ ρ.latticeAmbient a k) ≫ latticeProj ρ a j))
  choose N₂ hN₂ using fun j => exists_isPointOf_field _
    (hcomp ((prod.fst ≫ prod.snd : T ⟶ ρ.latticeAmbient c k) ≫ latticeProj ρ c j))
  have hsum : ∀ j, IsPointOf (z ≫ ((familySumAmbient ρ C hC ≫ prod.fst) ≫ latticeProj ρ b j).left)
      (splitEquations ((C j).map (algebraMap R k)) (N₁ j) (N₂ j)) := fun j => by
    simpa only [Category.id_comp, Category.assoc] using
      isPointOf_familySumAmbient ρ C hC j (g := 𝟙 T) (x := z)
        (by rw [Category.id_comp, ← hφ])
        (by simpa only [Category.id_comp, Category.assoc] using hN₁ j)
        (by simpa only [Category.id_comp, Category.assoc] using hN₂ j)
  have key := mem_flagClosure_of_split F hab (C := fun j => (C j).map (algebraMap R k))
    (l := l) (m := m) (fun j => (hrow j).map _) (fun j => ?_)
    (z₁ := z ≫ (prod.fst ≫ prod.fst : T ⟶ ρ.latticeAmbient a k).left)
    (z₂ := z ≫ (prod.fst ≫ prod.snd : T ⟶ ρ.latticeAmbient c k).left)
    (z := z ≫ (familySumAmbient ρ C hC ≫ prod.fst).left)
    (hcomp _) (hcomp _) (hcomp _) (V₁ := fun j => Grassmannian.orth (N₁ j))
    (V₂ := fun j => Grassmannian.orth (N₂ j))
    (fun j => by rw [orth_orth]; exact isPointOf_comp_ambientFactor (hN₁ j))
    (fun j => by rw [orth_orth]; exact isPointOf_comp_ambientFactor (hN₂ j))
    (fun j => by rw [orth_orth, orth_orth]; exact isPointOf_comp_ambientFactor (hsum j))
    (Set.mem_of_eq_of_mem (hev _) hx₁) (Set.mem_of_eq_of_mem (hev _) hx₂)
  · exact Set.mem_preimage.2 (Set.mem_of_eq_of_mem (hev _).symm key)
  · obtain ⟨D, hD⟩ := hC j
    exact ⟨D.map (algebraMap R k), by
      rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra k R]
  [Algebra.FiniteType k R] in
/-- The splitting at two roots is rowwise. -/
theorem isRowwise_slotRootSplit (s : R) (r q : Polynomial R) (j : Fin ρ.count) :
    IsRowwise (slotRootSplit ρ a c b s r q j) := by
  classical
  have hM : ∀ {M : ℕ} (G p : Polynomial R) (x : Fin (ρ.size j) × Fin M)
      (y : Fin (ρ.size j) × Fin (2 * b)),
      windowMatrix G M (2 * b) (p • (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (Polynomial R)))
        x y = if x.1 = y.1 then ((p * Polynomial.X ^ (x.2 : ℕ)) %ₘ G).coeff y.2 else 0 := by
    intro M G p x y
    change windowRemainder G _ _ _ y = _
    rw [windowRemainder_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    split_ifs with h h' h'
    · rfl
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · simp
  let G := (Polynomial.X ^ a) ^ 2 * ((Polynomial.X - Polynomial.C s) ^ c) ^ 2
  refine ⟨Matrix.of fun x y => Sum.elim
    (fun i : Fin (2 * a) => ((r * (Polynomial.X - Polynomial.C s) ^ c *
      ((Polynomial.X - Polynomial.C s) ^ c) ^ 2 * Polynomial.X ^ (i : ℕ)) %ₘ G).coeff y)
    (fun i : Fin (2 * c) => ∑ l : Fin (2 * c),
      (Polynomial.taylor (-s) (Polynomial.X ^ (i : ℕ))).coeff l *
      ((q * Polynomial.X ^ a * (Polynomial.X ^ a) ^ 2 * Polynomial.X ^ (l : ℕ)) %ₘ G).coeff y) x,
    fun p p' => ?_, fun p p' => ?_⟩
  · rw [slotRootSplit, Matrix.submatrix_apply, rootSplit, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [windowSplit, Matrix.one_apply, hM, G]
    rw [Finset.sum_eq_single p.down (fun x _ hx => by simp [Ne.symm hx])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rw [slotRootSplit, Matrix.submatrix_apply, rootSplit, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [windowSplit, windowTranslation, Matrix.of_apply, hM, G, ite_mul]

end SatakePackage.LanglandsSatake

end
