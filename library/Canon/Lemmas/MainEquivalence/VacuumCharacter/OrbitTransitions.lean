import Canon.Lemmas.MainEquivalence.VacuumCharacter.ChangedPoints
import Canon.Lemmas.MainEquivalence.VacuumCharacter.TransitionForms

/-!
# Transitions from the universal loop of an orbit

The universal loop of the Whittaker orbit of `1` at a point of a curve comes from a function on a
chart off the point. We compute the linear forms of the simple roots at this function: if each of
them has the value `1` at the function with a simple pole, their sum is the character of the orbit.

## Main results

* `LanglandsStatement.exists_orbitTransition`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open ClassicalLanglands BunUnipotent BunUnipotent.Cospan
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace HopfAlgebra.CellDatum

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- A simple root has one coordinate in the orbit of `1`, for the height. -/
def simpleIndex (i : b.support) : D.OrbitIndex b b.height 0 :=
  ⟨⟨i, b.isPos_of_mem_support i.2⟩, ⟨0, by
    rw [b.height_one_of_mem_support i.2]
    simp⟩⟩

/-- The character of the orbit of `1` is the sum of these coordinates. -/
theorem orbitCharacter_height (R : Type*) [CommRing R] :
    D.orbitCharacter b b.height 0 R = ∑ i, MvPolynomial.X (D.simpleIndex b i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orbitParameter, HahnSeries.coeff_sum]
  refine (Finset.sum_eq_single (D.simpleIndex b i).2 (fun j _ hj ↦ ?_) fun h ↦
    absurd (Finset.mem_univ _) h).trans ?_
  · have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [if_neg this, HahnSeries.coeff_zero]
  · simp [simpleIndex]

/-- The parameter of a simple root has one term, with a simple pole. -/
theorem unitParameter_simple {k H ι : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {D : CellDatum k H ι X Y} (b : D.P.Base) {A T : Type u} [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T] (α : MvPolynomial (D.OrbitIndex b b.height 0) A →ₐ[k] T) (s : Tˣ)
    (i : b.support) : D.unitParameter b α s (· = 0) i + D.unitParameter b α s (· ≠ 0) i =
      α (.X (D.simpleIndex b i)) * (s⁻¹ : Tˣ) := by
  refine (D.unitParameter_add b α s ⟨i, b.isPos_of_mem_support i.2⟩).trans
    ((Finset.sum_eq_single (D.simpleIndex b i).2 (fun j _ hj ↦ ?_) fun h ↦
      absurd (Finset.mem_univ _) h).trans ?_)
  · have h : (b.height i + D.P.root' i 0).toNat = 1 := by
      rw [b.height_one_of_mem_support i.2]
      simp
    exact absurd (Fin.ext (Nat.lt_one_iff.1 (j.2.trans_eq h))) hj
  · simp [simpleIndex, b.height_one_of_mem_support i.2]

end HopfAlgebra.CellDatum

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hG : IsReductive k H) {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} (hD : D.torus = P.torus)
  (hpos : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots)

include hG hD hpos

/-- Products of root elements of the positive roots lie in the radical. -/
theorem exists_subgroupPoints_map {R : Type u} [CommRing R] [Algebra k R] (r : ι → R) :
    ∃ n : Points k (H ⧸ P.radical) R,
      subgroupPoints P.radical n = (D.lpos.map fun i ↦ D.x i (r i)).prod := by
  have h (i : ι) : ∃ n : Points k (H ⧸ P.radical) R,
      i ∈ D.lpos → subgroupPoints P.radical n = D.x i (r i) := by
    by_cases hi : i ∈ D.lpos
    · obtain ⟨n, hn⟩ := exists_subgroupPoints_eq P.radical (g := D.x i (r i)) fun c hc ↦
        (congrArg (Polynomial.aeval _) (D.root_eq_zero_of_mem_radical hG hD (hpos i hi) hc)).trans
          (map_zero _)
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨1, fun h ↦ absurd h hi⟩
  choose N hN using h
  exact ⟨(D.lpos.map N).prod, by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left hN)⟩

/-- **The universal loop of an orbit over the radical**: a point of the radical that is trivial
where the coordinates vanish. The coordinate of a simple root at it has a simple pole. -/
theorem exists_radicalPoint_orbit {A T R : Type u} [CommRing A] [Algebra k A] [CommRing T]
    [Algebra k T] [CommRing R] [Algebra k R]
    (α : MvPolynomial (D.OrbitIndex b b.height 0) A →ₐ[k] T) (s : Tˣ) (ρ : T →ₐ[k] R) :
    ∃ n : Points k (H ⧸ P.radical) R,
      subgroupPoints P.radical n = pointsMap k H ρ
        ((D.lpos.map fun i ↦ D.x i (D.unitParameter b α s (· = 0) i)).prod *
          (D.lpos.map fun i ↦ D.x i (D.unitParameter b α s (· ≠ 0) i)).prod) ∧
      (∀ {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R'),
        (∀ p, f (ρ (α (.X p))) = 0) → pointsMap k _ f n = 1) ∧
      ∀ {β ξ a} (_ : IsSimpleRootCoordinate P β ξ a) {i : b.support} {κ},
        D.HasRootValue P a i κ → pointHom n (P.radicalRestriction a) =
          κ • ρ (α (.X (D.simpleIndex b i)) * (s⁻¹ : Tˣ)) := by
  have hx (p : ℕ → Prop) [DecidablePred p] :
      ∃ n : Points k (H ⧸ P.radical) R, subgroupPoints P.radical n =
        (D.lpos.map fun i ↦ D.x i (ρ (D.unitParameter b α s p i))).prod ∧
      ∀ {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R'),
        (∀ p, f (ρ (α (.X p))) = 0) → pointsMap k _ f n = 1 := by
    obtain ⟨n, hn⟩ := exists_subgroupPoints_map hG hD hpos
      fun i ↦ ρ (D.unitParameter b α s p i)
    refine ⟨n, hn, fun f hf ↦ subgroupPoints_injective P.radical ?_⟩
    rw [← pointsMap_subgroupPoints, hn, map_list_prod, List.map_map, map_one]
    refine List.prod_eq_one fun g hg ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    have : f (ρ (D.unitParameter b α s p i)) = 0 := by
      have h : Ideal.span (Set.range (α ∘ MvPolynomial.X)) ≤
          RingHom.ker (f.comp ρ).toRingHom := Ideal.span_le.2 (by
        rintro _ ⟨p, rfl⟩
        exact hf p)
      exact h (D.unitParameter_mem_span b α s p i)
    rw [Function.comp_apply, D.map_x, this, D.x_zero]
  obtain ⟨n₀, h₀, h₀'⟩ := hx (· = 0)
  obtain ⟨n₁, h₁, h₁'⟩ := hx (· ≠ 0)
  refine ⟨n₀ * n₁, ?_, fun f hf ↦ ?_, fun h i κ hκ ↦ ?_⟩
  · simp only [map_mul, h₀, h₁, map_list_prod, List.map_map, Function.comp_def, D.map_x]
  · rw [map_mul, h₀' f hf, h₁' f hf, one_mul]
  · rw [h.pointHom_radical_mul hG, hκ _ n₀ h₀, hκ _ n₁ h₁, ← smul_add, ← map_add,
      CellDatum.unitParameter_simple]

variable {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C}
  {t : C.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts Λ C F R₀ R₁ R a₀ a₁}
  {q : PointParameter ht c.chart₀ c.chart₁} {l : P.simpleRoots → Module.Dual k R}
  {ξ a : P.simpleRoots → H ⧸ P.borel} (ha : ∀ β, IsSimpleRootCoordinate P β.1 (ξ β) (a β))

include ha in
/-- **The transition of the universal loop of the orbit of `1`.** -/
theorem exists_orbitTransition (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (i : P.simpleRoots ≃ b.support)
    {κ : P.simpleRoots → k} (hκ : ∀ β, D.HasRootValue P (a β) (i β) (κ β))
    (hl : ∀ β, κ β * l β (c.point (ofAdd β.1) * ((c.isUnit_parameter q).unit⁻¹ : Rˣ)) = 1)
    {A : CommAlgCat.{u} k}
    (S : PunctureAlgebra c q (.of k (MvPolynomial (D.OrbitIndex b b.height 0) A))) :
    ∃ (u : Points k H S.algebra) (n : Points k (H ⧸ P.radical)
        ((chartFunctor R).obj (.of k (MvPolynomial (D.OrbitIndex b b.height 0) A)))),
      subgroupPoints P.radical n = pointsMap k H S.restrict.hom u ∧
      pointsMap k H S.laurent.hom u = D.orbitLoop b b.height 0 A ∧
      (∀ {A' : CommAlgCat.{u} k} (f : .of k (MvPolynomial (D.OrbitIndex b b.height 0) A) ⟶ A'),
        (∀ p, f (MvPolynomial.X p) = 0) → pointsMap k _ ((chartFunctor R).map f).hom n = 1) ∧
      transitionForm l a ((CharacterAction.conjugation P.isNormalised_radical).act
        (chartCharacter c.point _) n) = D.orbitCharacter b b.height 0 A := by
  obtain ⟨n, hn, hf, hv⟩ := exists_radicalPoint_orbit hG hD hpos S.const.hom S.parameter
    S.restrict.hom
  have hc (y) : S.restrict (S.const y) = 1 ⊗ₜ[k] y :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom S.const_restrict) y
  refine ⟨_, n, hn, D.map_unitProduct b S.laurent_const S.laurent_parameter hlpos, fun f h ↦ ?_, ?_⟩
  · refine hf _ fun p ↦ (congrArg ((chartFunctor R).map f).hom (hc _)).trans ?_
    exact (congrArg (_ ⊗ₜ[k] ·) (h p)).trans (TensorProduct.tmul_zero _ _)
  · let t₀ : Rˣ := (c.isUnit_parameter q).unit
    let B := MvPolynomial (D.OrbitIndex b b.height 0) A
    have hs : S.restrict (S.parameter⁻¹ : S.algebraˣ) = ((t₀⁻¹ : Rˣ) : R) ⊗ₜ[k] (1 : B) := by
      refine left_inv_eq_right_inv (a := (t₀ : R) ⊗ₜ[k] (1 : B)) ?_ ?_
      · refine (congrArg (_ * ·) S.restrict_parameter.symm).trans ?_
        refine (map_mul S.restrict.hom _ _).symm.trans ?_
        rw [Units.inv_mul]
        exact map_one S.restrict.hom
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul]
        rfl
    have hβ (β) : TensorProduct.lid k B ((l β).rTensor B (pointHom
        ((CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter c.point _) n)
          (P.radicalRestriction (a β)))) = .X (D.simpleIndex b (i β)) := by
      have e : S.restrict.hom (S.const.hom (.X (D.simpleIndex b (i β))) *
          (S.parameter⁻¹ : S.algebraˣ)) =
            ((t₀⁻¹ : Rˣ) : R) ⊗ₜ[k] (.X (D.simpleIndex b (i β)) : B) := by
        refine (map_mul S.restrict.hom _ _).trans ((congrArg₂ (· * ·) (hc _) hs).trans ?_)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have e' : chartCharacter c.point (.of k B) (ofAdd β.1) *
          (κ β • ((t₀⁻¹ : Rˣ) : R) ⊗ₜ[k] (.X (D.simpleIndex b (i β)) : B)) =
            (κ β • (c.point (ofAdd β.1) * (t₀⁻¹ : Rˣ))) ⊗ₜ[k] .X (D.simpleIndex b (i β)) := by
        rw [mul_smul_comm, ← TensorProduct.smul_tmul']
        refine congrArg (κ β • ·) ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_)
        rw [one_mul]
      rw [(ha β).pointHom_act hG, hv (ha β) (hκ β), e]
      refine (congrArg (fun z ↦ TensorProduct.lid k B ((l β).rTensor B z)) e').trans ?_
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul, hl, one_smul]
    rw [D.orbitCharacter_height]
    exact (finsum_congr hβ).trans ((finsum_comp_equiv i
      (f := fun i ↦ (MvPolynomial.X (D.simpleIndex b i) : B))).trans (finsum_eq_sum_of_fintype _))

end LanglandsStatement

end
