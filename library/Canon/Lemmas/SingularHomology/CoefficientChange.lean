/-
Change of coefficients in singular and relative singular homology.
-/
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# Change of coefficients in singular homology

A ring homomorphism `ρ : R → S` of commutative rings induces additive maps from the singular
chains, the relative singular chains and the (relative) singular homology with coefficients in
`R` to those with coefficients in `S`: on chains it applies `ρ` to the coefficient of every
singular simplex.  These maps commute with the maps induced by continuous maps, with the map from
absolute to relative homology and with the connecting map of a pair, and for injective `ρ` they
send the class of a singular simplex to the class of the same simplex.  In particular the
boundary matrix of the cellular chain complex of a CW complex with real coefficients is the
integral one.

## Main definitions

* `AlgebraicTopology.singularChainComplexB.changeCoeff ρ X n`,
  `AlgebraicTopology.relativeChainComplex.changeCoeff ρ A B h n`: change of coefficients on
  chains.
* `AlgebraicTopology.homologyAddMap θ hθ n`: the map induced on homology by additive maps, over
  possibly different rings, which commute with the differentials.
* `AlgebraicTopology.homologyChangeCoeff ρ X n`,
  `AlgebraicTopology.relativeHomology.changeCoeff ρ A B h n`: change of coefficients on homology.

## Main results

* `AlgebraicTopology.relativeHomology.changeCoeff_map`,
  `AlgebraicTopology.relativeHomology.changeCoeff_fromAbsolute`,
  `AlgebraicTopology.relativeHomology.changeCoeff_boundary`,
  `AlgebraicTopology.relativeHomology.changeCoeff_boundary_fromAbsolute`: naturality.
* `AlgebraicTopology.relativeHomology.changeCoeff_ofSimplex`: the class of a simplex.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v w

namespace AlgebraicTopology

variable {R : Type v} {S : Type w} [CommRing R] [CommRing S] (ρ : R →+* S)

section Chains

variable (X : Type u) [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y] (n : ℕ)

/-- **Change of coefficients on singular chains**: the additive map `S_n(X; R) → S_n(X; S)`
induced by a ring homomorphism `ρ : R → S`, which applies `ρ` to the coefficient of each
singular simplex. -/
noncomputable def singularChainComplexB.changeCoeff :
    (singularChainComplexB R X).X n →+ (singularChainComplexB S X).X n :=
  (singularChainLinearEquivFinsupp S X n).symm.toAddEquiv.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom).comp
      (singularChainLinearEquivFinsupp R X n).toAddEquiv.toAddMonoidHom)

variable {X n}

/-- Change of coefficients is semilinear: it multiplies by the image of the scalar. -/
theorem singularChainComplexB.changeCoeff_smul (r : R) (x : (singularChainComplexB R X).X n) :
    singularChainComplexB.changeCoeff ρ X n (r • x) =
      ρ r • singularChainComplexB.changeCoeff ρ X n x := by
  change (singularChainLinearEquivFinsupp S X n).symm (Finsupp.mapRange ρ (map_zero ρ)
    (singularChainLinearEquivFinsupp R X n (r • x))) =
    ρ r • (singularChainLinearEquivFinsupp S X n).symm (Finsupp.mapRange ρ (map_zero ρ)
      (singularChainLinearEquivFinsupp R X n x))
  rw [map_smul (singularChainLinearEquivFinsupp R X n) r x,
    ← map_smul (singularChainLinearEquivFinsupp S X n).symm (ρ r)]
  congr 1
  ext σ
  simp

/-- Change of coefficients sends the chain of a singular simplex to the chain of the same
simplex. -/
theorem singularChainComplexB.changeCoeff_ofSimplex (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainComplexB.changeCoeff ρ X n (singularChainComplexB.ofSimplex R n s) =
      singularChainComplexB.ofSimplex S n s := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain]
  change (singularChainLinearEquivFinsupp S X n).symm (Finsupp.mapRange ρ (map_zero ρ)
    (singularChainLinearEquivFinsupp R X n (singularSimplexChain R _))) = _
  rw [singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.symm_apply_eq,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.mapRange_single, map_one]

/-- Two additive maps on the singular chains which agree on the multiples of the chains of the
singular simplices are equal. -/
theorem singularChainComplexB.addMonoidHom_ext {M : Type*} [AddCommMonoid M]
    {f g : (singularChainComplexB R X).X n →+ M}
    (h : ∀ (r : R) (s : C(stdSimplex ℝ (Fin (n + 1)), X)),
      f (r • singularChainComplexB.ofSimplex R n s) =
        g (r • singularChainComplexB.ofSimplex R n s)) : f = g := by
  have key : f.comp (singularChainLinearEquivFinsupp R X n).symm.toAddEquiv.toAddMonoidHom =
      g.comp (singularChainLinearEquivFinsupp R X n).symm.toAddEquiv.toAddMonoidHom := by
    refine Finsupp.addHom_ext fun σ r => ?_
    have h1 : (singularChainLinearEquivFinsupp R X n).symm (Finsupp.single σ r) =
        r • singularChainComplexB.ofSimplex R n
          (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ) := by
      rw [LinearEquiv.symm_apply_eq, map_smul,
        singularChainComplexB.ofSimplex_eq_singularSimplexChain, Equiv.symm_apply_apply,
        singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    change f ((singularChainLinearEquivFinsupp R X n).symm (Finsupp.single σ r)) =
      g ((singularChainLinearEquivFinsupp R X n).symm (Finsupp.single σ r))
    rw [h1]
    exact h r _
  ext c
  have := congrArg (fun k => k (singularChainLinearEquivFinsupp R X n c)) key
  simpa using this

/-- Change of coefficients commutes with the boundary of singular chains. -/
theorem singularChainComplexB.changeCoeff_d (x : (singularChainComplexB R X).X (n + 1)) :
    singularChainComplexB.changeCoeff ρ X n (((singularChainComplexB R X).d (n + 1) n).hom x) =
      ((singularChainComplexB S X).d (n + 1) n).hom
        (singularChainComplexB.changeCoeff ρ X (n + 1) x) := by
  have key : (singularChainComplexB.changeCoeff ρ X n).comp
      ((singularChainComplexB R X).d (n + 1) n).hom.toAddMonoidHom =
      ((singularChainComplexB S X).d (n + 1) n).hom.toAddMonoidHom.comp
        (singularChainComplexB.changeCoeff ρ X (n + 1)) := by
    refine singularChainComplexB.addMonoidHom_ext fun r s => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      singularChainComplexB.changeCoeff_smul, singularChainComplexB.changeCoeff_ofSimplex,
      singularChainComplexB.d_ofSimplex, map_sum, map_zsmul]
  exact congrArg (fun k => k x) key

/-- Change of coefficients commutes with the chain maps induced by continuous maps. -/
theorem singularChainComplexB.changeCoeff_map (f : C(X, Y)) (x : (singularChainComplexB R X).X n) :
    singularChainComplexB.changeCoeff ρ Y n (((singularChainMap R f).f n).hom x) =
      ((singularChainMap S f).f n).hom (singularChainComplexB.changeCoeff ρ X n x) := by
  have key : (singularChainComplexB.changeCoeff ρ Y n).comp
      ((singularChainMap R f).f n).hom.toAddMonoidHom =
      ((singularChainMap S f).f n).hom.toAddMonoidHom.comp
        (singularChainComplexB.changeCoeff ρ X n) := by
    refine singularChainComplexB.addMonoidHom_ext fun r s => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      singularChainComplexB.changeCoeff_smul, singularChainComplexB.changeCoeff_ofSimplex,
      singularChainComplexB.map_ofSimplex]
  exact congrArg (fun k => k x) key

end Chains

section Homology

variable {K : ChainComplex (ModuleCat.{max u v} R) ℕ}

variable (R) in
/-- A cycle whose homology class vanishes is a boundary. -/
theorem exists_d_eq_of_cycleClass_eq_zero (n : ℕ) (x : K.X n) (hx : IsCycle R K n x)
    (h : cycleClass R K n x = 0) : ∃ y : K.X (n + 1), (K.d (n + 1) n).hom y = x := by
  rw [cycleClass_of_isCycle R n x hx] at h
  obtain ⟨b, hb⟩ := K.exists_toCycles_eq_of_homologyπ_eq_zero (n + 1) n (by simp) _ h
  refine ⟨b, ?_⟩
  have h1 := congrArg (K.iCycles n).hom hb
  rw [iCycles_moduleCatCyclesIso_inv] at h1
  rw [← h1]
  have h2 := congrArg (fun f => f.hom b) (K.toCycles_i (n + 1) n)
  exact h2.symm

variable {K' : ChainComplex (ModuleCat.{max u w} S) ℕ} (θ : ∀ n, K.X n →+ K'.X n)
  (hθ : ∀ (n : ℕ) (x : K.X (n + 1)),
    θ n ((K.d (n + 1) n).hom x) = (K'.d (n + 1) n).hom (θ (n + 1) x))

include hθ in
/-- A family of additive maps between the terms of two chain complexes, over possibly different
rings, which commutes with the differentials sends cycles to cycles. -/
theorem IsCycle.map_addMonoidHom {n : ℕ} {x : K.X n} (hx : IsCycle R K n x) :
    IsCycle S K' n (θ n x) := by
  cases n with
  | zero => exact isCycle_zero S _
  | succ n =>
    rw [isCycle_succ_iff] at hx ⊢
    rw [← hθ, hx, map_zero]

include hθ in
/-- Such a family sends homologous cycles to homologous cycles. -/
theorem cycleClass_map_eq_of_cycleClass_eq {n : ℕ} {x x' : K.X n} (hx : IsCycle R K n x)
    (hx' : IsCycle R K n x') (h : cycleClass R K n x = cycleClass R K n x') :
    cycleClass S K' n (θ n x) = cycleClass S K' n (θ n x') := by
  have h0 : cycleClass R K n (x - x') = 0 := by
    rw [cycleClass_sub R n x x' hx hx', h, sub_self]
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero R n _ (hx.sub R n hx') h0
  have h1 : θ n x - θ n x' = (K'.d (n + 1) n).hom (θ (n + 1) y) := by
    rw [← hθ, hy, map_sub]
  have h2 := cycleClass_sub S n (θ n x) (θ n x') (hx.map_addMonoidHom θ hθ)
    (hx'.map_addMonoidHom θ hθ)
  rw [h1, cycleClass_d] at h2
  exact sub_eq_zero.1 h2.symm

/-- The map induced on homology by a family of additive maps between the terms of two chain
complexes, over possibly different rings, which commutes with the differentials: the class of a
cycle `x` is sent to the class of the image of `x`. -/
noncomputable def homologyAddMap (n : ℕ) : K.homology n →+ K'.homology n where
  toFun z := cycleClass S K' n (θ n (exists_cycleClass R n z).choose)
  map_zero' := by
    have h := (exists_cycleClass R n (0 : K.homology n)).choose_spec
    rw [cycleClass_map_eq_of_cycleClass_eq θ hθ h.1 (IsCycle.zero R n)
      (h.2.trans (cycleClass_zero R n).symm), map_zero, cycleClass_zero]
  map_add' z w := by
    have hz := (exists_cycleClass R n z).choose_spec
    have hw := (exists_cycleClass R n w).choose_spec
    have hzw := (exists_cycleClass R n (z + w)).choose_spec
    rw [cycleClass_map_eq_of_cycleClass_eq θ hθ hzw.1 (hz.1.add R n hw.1)
      (hzw.2.trans (by rw [cycleClass_add R n _ _ hz.1 hw.1, hz.2, hw.2])), map_add,
      cycleClass_add S n _ _ (hz.1.map_addMonoidHom θ hθ) (hw.1.map_addMonoidHom θ hθ)]

/-- The induced map on homology sends the class of a cycle to the class of its image. -/
theorem homologyAddMap_cycleClass (n : ℕ) (x : K.X n) (hx : IsCycle R K n x) :
    homologyAddMap θ hθ n (cycleClass R K n x) = cycleClass S K' n (θ n x) :=
  cycleClass_map_eq_of_cycleClass_eq θ hθ (exists_cycleClass R n _).choose_spec.1 hx
    (exists_cycleClass R n _).choose_spec.2

end Homology

section Relative

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (A B : Set X) (h : B ⊆ A)
  (n : ℕ)

/-- The quotient map onto the relative chains is surjective. -/
theorem toRelativeChainComplex_f_surjective (R : Type v) [CommRing R] :
    Function.Surjective ((toRelativeChainComplex R A B h).f n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **Change of coefficients on relative singular chains**: the additive map
`S_n(A, B; R) → S_n(A, B; S)` induced by a ring homomorphism `ρ : R → S`. -/
noncomputable def relativeChainComplex.changeCoeff :
    (relativeChainComplex R A B h).X n →+ (relativeChainComplex S A B h).X n :=
  AddMonoidHom.liftOfSurjective ((toRelativeChainComplex R A B h).f n).hom.toAddMonoidHom
    (toRelativeChainComplex_f_surjective A B h n R)
    ⟨((toRelativeChainComplex S A B h).f n).hom.toAddMonoidHom.comp
      (singularChainComplexB.changeCoeff ρ A n), by
      intro x hx
      have hx' : x ∈ LinearMap.ker ((toRelativeChainComplex R A B h).f n).hom := hx
      rw [← range_inclusionChainMap_f] at hx'
      obtain ⟨y, rfl⟩ := hx'
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      unfold inclusionChainMap
      rw [singularChainComplexB.changeCoeff_map]
      exact toRelativeChainComplex_inclusionChainMap_apply S A B h n _⟩

variable {A B n}

/-- Change of coefficients on relative chains is induced by that on the chains of `A`. -/
theorem relativeChainComplex.changeCoeff_toRelativeChainComplex
    (x : (singularChainComplexB R A).X n) :
    relativeChainComplex.changeCoeff ρ A B h n (((toRelativeChainComplex R A B h).f n).hom x) =
      ((toRelativeChainComplex S A B h).f n).hom (singularChainComplexB.changeCoeff ρ A n x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- Change of coefficients commutes with the boundary of relative chains. -/
theorem relativeChainComplex.changeCoeff_d (x : (relativeChainComplex R A B h).X (n + 1)) :
    relativeChainComplex.changeCoeff ρ A B h n
        (((relativeChainComplex R A B h).d (n + 1) n).hom x) =
      ((relativeChainComplex S A B h).d (n + 1) n).hom
        (relativeChainComplex.changeCoeff ρ A B h (n + 1) x) := by
  obtain ⟨y, rfl⟩ := toRelativeChainComplex_f_surjective A B h (n + 1) R x
  have hR := congrArg (fun f => f.hom y) ((toRelativeChainComplex R A B h).comm (n + 1) n)
  have hS := congrArg (fun f => f.hom (singularChainComplexB.changeCoeff ρ A (n + 1) y))
    ((toRelativeChainComplex S A B h).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hR hS
  rw [hR, relativeChainComplex.changeCoeff_toRelativeChainComplex,
    relativeChainComplex.changeCoeff_toRelativeChainComplex,
    singularChainComplexB.changeCoeff_d]
  exact hS.symm

/-- Change of coefficients on relative chains is semilinear. -/
theorem relativeChainComplex.changeCoeff_smul (r : R) (x : (relativeChainComplex R A B h).X n) :
    relativeChainComplex.changeCoeff ρ A B h n (r • x) =
      ρ r • relativeChainComplex.changeCoeff ρ A B h n x := by
  obtain ⟨y, rfl⟩ := toRelativeChainComplex_f_surjective A B h n R x
  rw [← map_smul, relativeChainComplex.changeCoeff_toRelativeChainComplex,
    relativeChainComplex.changeCoeff_toRelativeChainComplex,
    singularChainComplexB.changeCoeff_smul, map_smul]

/-- Change of coefficients along an injective ring homomorphism is injective on relative
chains. -/
theorem relativeChainComplex.changeCoeff_injective (hρ : Function.Injective ρ) :
    Function.Injective (relativeChainComplex.changeCoeff ρ A B h n) := by
  obtain ⟨bR, hbR⟩ := relativeChainComplex.exists_basis R A B h n
  obtain ⟨bS, hbS⟩ := relativeChainComplex.exists_basis S A B h n
  have key : (relativeChainComplex.changeCoeff ρ A B h n).comp
      bR.repr.symm.toAddEquiv.toAddMonoidHom =
      bS.repr.symm.toAddEquiv.toAddMonoidHom.comp
        (Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom) := by
    refine Finsupp.addHom_ext fun s r => ?_
    change relativeChainComplex.changeCoeff ρ A B h n (bR.repr.symm (Finsupp.single s r)) =
      bS.repr.symm (Finsupp.mapRange ρ (map_zero ρ) (Finsupp.single s r))
    rw [Finsupp.mapRange_single, Module.Basis.repr_symm_single, Module.Basis.repr_symm_single,
      relativeChainComplex.changeCoeff_smul, hbR, hbS,
      relativeChainComplex.changeCoeff_toRelativeChainComplex,
      singularChainComplexB.changeCoeff_ofSimplex]
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 := congrArg (fun k => k (bR.repr w)) key
  simp only [AddMonoidHom.comp_apply] at h1
  have h2 : bS.repr.symm (Finsupp.mapRange ρ (map_zero ρ) (bR.repr w)) = 0 := by
    refine Eq.trans ?_ hw
    refine h1.symm.trans ?_
    change relativeChainComplex.changeCoeff ρ A B h n (bR.repr.symm (bR.repr w)) = _
    rw [LinearEquiv.symm_apply_apply]
  have h3 : Finsupp.mapRange ρ (map_zero ρ) (bR.repr w) = 0 :=
    bS.repr.symm.injective (h2.trans (map_zero _).symm)
  have h4 : bR.repr w = 0 :=
    Finsupp.mapRange_injective ρ (map_zero ρ) hρ (h3.trans Finsupp.mapRange_zero.symm)
  exact bR.repr.injective (h4.trans (map_zero _).symm)

end Relative

section RelativeHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Change of coefficients on singular homology**: the additive map
`H_n(X; R) → H_n(X; S)` induced by a ring homomorphism `ρ : R → S`. -/
noncomputable def homologyChangeCoeff (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (singularChainComplexB R X).homology n →+ (singularChainComplexB S X).homology n :=
  homologyAddMap (singularChainComplexB.changeCoeff ρ X)
    (fun _ x => singularChainComplexB.changeCoeff_d ρ x) n

/-- Change of coefficients sends the class of a cycle to the class of the cycle with changed
coefficients. -/
theorem homologyChangeCoeff_cycleClass {n : ℕ} (x : (singularChainComplexB R X).X n)
    (hx : IsCycle R (singularChainComplexB R X) n x) :
    homologyChangeCoeff ρ X n (cycleClass R (singularChainComplexB R X) n x) =
      cycleClass S (singularChainComplexB S X) n (singularChainComplexB.changeCoeff ρ X n x) :=
  homologyAddMap_cycleClass _ _ n x hx

variable (A B : Set X) (h : B ⊆ A) (n : ℕ)

/-- **Change of coefficients on relative singular homology**: the additive map
`H_n(A, B; R) → H_n(A, B; S)` induced by a ring homomorphism `ρ : R → S`. -/
noncomputable def relativeHomology.changeCoeff :
    relativeHomology R A B h n →+ relativeHomology S A B h n :=
  homologyAddMap (relativeChainComplex.changeCoeff ρ A B h)
    (fun _ x => relativeChainComplex.changeCoeff_d ρ h x) n

variable {A B n}

/-- Change of coefficients sends the class of a relative cycle to the class of the chain with
changed coefficients. -/
theorem relativeHomology.changeCoeff_cycleClass (x : (singularChainComplexB R A).X n)
    (hx : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom x)) :
    relativeHomology.changeCoeff ρ A B h n
        (cycleClass R (relativeChainComplex R A B h) n
          (((toRelativeChainComplex R A B h).f n).hom x)) =
      cycleClass S (relativeChainComplex S A B h) n
        (((toRelativeChainComplex S A B h).f n).hom
          (singularChainComplexB.changeCoeff ρ A n x)) := by
  rw [← relativeChainComplex.changeCoeff_toRelativeChainComplex]
  exact homologyAddMap_cycleClass _ _ n _ hx

/-- Every class of relative homology is the class of a chain of `A` that is a cycle modulo
`B`. -/
theorem relativeHomology.exists_cycleClass_toRelativeChainComplex (R : Type v) [CommRing R]
    (z : relativeHomology R A B h n) :
    ∃ x : (singularChainComplexB R A).X n,
      IsCycle R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom x) ∧
      cycleClass R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom x) = z := by
  obtain ⟨w, hw, rfl⟩ := exists_cycleClass R n z
  obtain ⟨x, rfl⟩ := toRelativeChainComplex_f_surjective A B h n R w
  exact ⟨x, hw, rfl⟩

variable {A' B' : Set Y}

/-- **Change of coefficients commutes with the maps induced by continuous maps of pairs.** -/
theorem relativeHomology.changeCoeff_map (f : C(X, Y)) (h' : B' ⊆ A') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (z : relativeHomology R A B h n) :
    relativeHomology.changeCoeff ρ A' B' h' n ((relativeHomology.map R f h h' hA hB n).hom z) =
      (relativeHomology.map S f h h' hA hB n).hom (relativeHomology.changeCoeff ρ A B h n z) := by
  obtain ⟨x, hx, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex h R z
  have hx' : IsCycle S (relativeChainComplex S A B h) n
      (((toRelativeChainComplex S A B h).f n).hom (singularChainComplexB.changeCoeff ρ A n x)) := by
    rw [← relativeChainComplex.changeCoeff_toRelativeChainComplex]
    exact hx.map_addMonoidHom _ (fun _ x => relativeChainComplex.changeCoeff_d ρ h x)
  have hy : IsCycle R (relativeChainComplex R A' B' h') n
      (((toRelativeChainComplex R A' B' h').f n).hom
        (((singularChainMap R (restrictPair f hA)).f n).hom x)) := by
    have h1 := congrArg (fun g => (g.f n).hom x)
      (toRelativeChainComplex_relativeChainMap R f h h' hA hB)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [← h1]
    exact isCycle_map R (relativeChainMap R f h h' hA hB) n _ hx
  rw [relativeHomology.map_cycleClass R h n f h' hA hB x hx,
    relativeHomology.changeCoeff_cycleClass ρ h' _ hy,
    relativeHomology.changeCoeff_cycleClass ρ h x hx,
    relativeHomology.map_cycleClass S h n f h' hA hB _ hx',
    singularChainComplexB.changeCoeff_map]

/-- **Change of coefficients commutes with the map from absolute to relative homology.** -/
theorem relativeHomology.changeCoeff_fromAbsolute
    (z : (singularChainComplexB R A).homology n) :
    relativeHomology.changeCoeff ρ A B h n ((relativeHomology.fromAbsolute R A B h n).hom z) =
      (relativeHomology.fromAbsolute S A B h n).hom (homologyChangeCoeff ρ A n z) := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass R n z
  have hx' : IsCycle S (singularChainComplexB S A) n (singularChainComplexB.changeCoeff ρ A n x) :=
    hx.map_addMonoidHom _ (fun _ x => singularChainComplexB.changeCoeff_d ρ x)
  rw [relativeHomology.fromAbsolute_cycleClass R A B h n x hx,
    relativeHomology.changeCoeff_cycleClass ρ h x
      (isCycle_map R (toRelativeChainComplex R A B h) n x hx),
    homologyChangeCoeff_cycleClass ρ x hx,
    relativeHomology.fromAbsolute_cycleClass S A B h n _ hx']

/-- **Change of coefficients commutes with the connecting map of a pair.** -/
theorem relativeHomology.changeCoeff_boundary (z : relativeHomology R A B h (n + 1)) :
    homologyChangeCoeff ρ B n ((relativeHomology.boundary R A B h n).hom z) =
      (relativeHomology.boundary S A B h n).hom
        (relativeHomology.changeCoeff ρ A B h (n + 1) z) := by
  obtain ⟨x₂, hx₂, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex h R z
  have h1 : ((singularChainComplexB R A).d (n + 1) n).hom x₂ ∈
      LinearMap.range ((inclusionChainMap R A B h).f n).hom := by
    rw [range_inclusionChainMap_f, LinearMap.mem_ker]
    have h2 := congrArg (fun f => f.hom x₂) ((toRelativeChainComplex R A B h).comm (n + 1) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    rw [← h2]
    exact (isCycle_succ_iff R n _).1 hx₂
  obtain ⟨x₁, hx₁⟩ := h1
  have hx₁' : ((inclusionChainMap S A B h).f n).hom (singularChainComplexB.changeCoeff ρ B n x₁) =
      ((singularChainComplexB S A).d (n + 1) n).hom
        (singularChainComplexB.changeCoeff ρ A (n + 1) x₂) := by
    unfold inclusionChainMap at hx₁ ⊢
    rw [← singularChainComplexB.changeCoeff_map, hx₁, singularChainComplexB.changeCoeff_d]
  rw [relativeHomology.boundary_cycleClass R A B h n x₂ x₁ hx₁,
    homologyChangeCoeff_cycleClass ρ x₁
      (isCycle_of_map_eq_d R (pairShortComplex_shortExact R A B h) n x₂ x₁ hx₁),
    relativeHomology.changeCoeff_cycleClass ρ h x₂ hx₂,
    relativeHomology.boundary_cycleClass S A B h n _ _ hx₁']

/-- **Change of coefficients along an injective ring homomorphism sends the class of a singular
simplex to the class of the same simplex.**  Injectivity makes the simplex a cycle modulo `B`
for the coefficients `R` as soon as it is one for the coefficients `S`. -/
theorem relativeHomology.changeCoeff_ofSimplex (hρ : Function.Injective ρ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    relativeHomology.changeCoeff ρ A B h n (relativeHomology.ofSimplex R A B h n s) =
      relativeHomology.ofSimplex S A B h n s := by
  by_cases hs : ∀ x, s x ∈ A
  · by_cases hc : IsCycle R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom
          (singularChainComplexB.ofSimplex R n (corestrict s A hs)))
    · rw [relativeHomology.ofSimplex_of_mem R A B h n s hs,
        relativeHomology.ofSimplex_of_mem S A B h n s hs,
        relativeHomology.changeCoeff_cycleClass ρ h _ hc,
        singularChainComplexB.changeCoeff_ofSimplex]
    · have hc' : ¬ IsCycle S (relativeChainComplex S A B h) n
          (((toRelativeChainComplex S A B h).f n).hom
            (singularChainComplexB.ofSimplex S n (corestrict s A hs))) := by
        intro hc'
        apply hc
        cases n with
        | zero => exact isCycle_zero R _
        | succ n =>
          rw [isCycle_succ_iff] at hc' ⊢
          apply relativeChainComplex.changeCoeff_injective ρ h hρ
          rw [map_zero, relativeChainComplex.changeCoeff_d,
            relativeChainComplex.changeCoeff_toRelativeChainComplex,
            singularChainComplexB.changeCoeff_ofSimplex]
          exact hc'
      have hR0 : relativeHomology.ofSimplex R A B h n s = 0 :=
        (relativeHomology.ofSimplex_of_mem R A B h n s hs).trans
          (cycleClass_of_not_isCycle R n _ hc)
      have hS0 : relativeHomology.ofSimplex S A B h n s = 0 :=
        (relativeHomology.ofSimplex_of_mem S A B h n s hs).trans
          (cycleClass_of_not_isCycle S n _ hc')
      rw [hR0, hS0, map_zero]
  · rw [relativeHomology.ofSimplex_of_not_mem R A B h n s hs,
      relativeHomology.ofSimplex_of_not_mem S A B h n s hs, map_zero]

/-- **Change of coefficients commutes with the boundary map of a triple**: the connecting map
`H_{n+1}(A, B) → H_n(B)` followed by the map `H_n(B) → H_n(B, B')`. -/
theorem relativeHomology.changeCoeff_boundary_fromAbsolute {B' : Set X} (h' : B' ⊆ B)
    (z : relativeHomology R A B h (n + 1)) :
    relativeHomology.changeCoeff ρ B B' h' n
        ((relativeHomology.boundary R A B h n ≫ relativeHomology.fromAbsolute R B B' h' n).hom z) =
      (relativeHomology.boundary S A B h n ≫ relativeHomology.fromAbsolute S B B' h' n).hom
        (relativeHomology.changeCoeff ρ A B h (n + 1) z) :=
  (relativeHomology.changeCoeff_fromAbsolute ρ h' _).trans
    (congrArg (relativeHomology.fromAbsolute S B B' h' n).hom
      (relativeHomology.changeCoeff_boundary ρ h z))

end RelativeHomology

end AlgebraicTopology
