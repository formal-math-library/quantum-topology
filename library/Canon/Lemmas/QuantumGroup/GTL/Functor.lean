/-
The functor from modules over the Yangian to modules over the quantum loop algebra.
-/
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.Regular
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The functor

`GTL.gtlFunctor` sends a module to its space with the action `GTL.gtlHom` and a map to itself.
When the zeros and poles of the eigenvalues of each node lie in the non-congruent set of the node
it is full.
-/

noncomputable section

open Finset CategoryTheory
open scoped Real Matrix.Norms.Operator ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {U : Type v} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
  [IsScalarTower ℂ (Yangian C ħ) U] [FiniteDimensional ℂ U]
  {S : I → Set ℂ} {c : Bool → I → ℂ}

/-- An irrational parameter is not zero. -/
theorem ne_zero_of_irrational (hħ : ∀ r : ℚ, ħ ≠ r) : ħ ≠ 0 := by
  simpa using hħ 0

/-- A pole of a current is a pole of the module. -/
theorem mem_poleSet_of_mem_poles {W : Type v} [AddCommGroup W] [Module ℂ W]
    [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W] (hħ : ħ ≠ 0) (i : I) {z : ℂ}
    (hz : z ∈ RationalSeries.poles (xiOp C ħ W i) ∪ ⋃ s, RationalSeries.poles (xOp C ħ W s i)) :
    z ∈ poleSet C ħ W := by
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  simp only [xiPoles, xPoles, RationalSeries.poles_const_smul hħ]
  rcases hz with hz | hz
  · exact Or.inl (Or.inl hz)
  · exact Or.inr hz

/-- With the zeros and poles of the eigenvalues the poles of the currents lie in the set. -/
theorem hasBoundIn_of_eigenvalueZerosPoles [Fintype I] (hħ : ħ ≠ 0)
    (h : ∀ i, eigenvalueZerosPoles C ħ V ⊆ S i) : HasBoundIn C ħ V S := by
  obtain ⟨P, K, hP, -⟩ := exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  exact hasBoundIn fun s i =>
    (hP.poles_xSeq_subset_eigenSet hħ s i).trans
      ((eigenSet_subset_eigenvalueZerosPoles hħ i).trans (h i))

/-- The spectral sets of a module with poles and zeros in `S` lie in `S`. -/
theorem eigenSet_subset_of_poleSet [Fintype I] (hħ : ħ ≠ 0) {S₀ : Set ℂ}
    (h : poleSet C ħ V ⊆ S₀) (i : I) :
    eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i ⊆ S₀ := by
  obtain ⟨P, K, hP, he⟩ := exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  refine (eigenSet_subset_poleSet hP (fun j => ?_) i).trans h
  rw [he]
  exact fun z hz => mem_poleSet_of_mem_poles hħ j (Or.inr hz)

variable (hS : ∀ i, Complex.IsNonCongruent (S i)) (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
  (hħ : ∀ r : ℚ, ħ ≠ r) (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
  (hV : HasBoundIn C ħ V S) (hU : HasBoundIn C ħ U S)

include hS hq hħ hc hV hU

/-- **The operators of the Yangian are operators of the loop algebra** when the zeros and poles
of the eigenvalues lie in `S`. -/
theorem exists_gtlHom_eq
    (hV' : ∀ i, eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i ⊆ S i)
    (hU' : ∀ i, eigenSet (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] Module.End ℂ U) i ⊆ S i)
    (y : Yangian C ħ) :
    ∃ a, gtlHom hS hq hħ hc hV a = Algebra.lsmul ℂ ℂ V y ∧
      gtlHom hS hq hħ hc hU a = Algebra.lsmul ℂ ℂ U y := by
  classical
  obtain ⟨n, m, ρ, π₁, π₂, P, K, h, hPS, hnc, h₁, h₂⟩ := exists_common hS hV hU
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ)
  set p₁ := π₁.toAlgHom.comp
    (AlgHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin m) (Fin m) ℂ))
  set p₂ := π₂.toAlgHom.comp
    (AlgHom.snd ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin m) (Fin m) ℂ))
  have hE : ∀ i, eigenSet ρ i ⊆ S i := by
    intro i z hz
    obtain ⟨γ, a, ha, hγ, hz'⟩ := hz
    by_cases h1 : p₁ a = 0
    · refine hU' i (mem_eigenSet_of_map p₂ (AlgHom.ext h₂) (fun h2 => ha ?_) hγ hz')
      exact Prod.ext (π₁.injective (by simpa [p₁] using h1)) (π₂.injective (by simpa [p₂] using h2))
    · exact hV' i (mem_eigenSet_of_map p₁ (AlgHom.ext h₁) h1 hγ hz')
  set Q : I → Finset ℂ := fun i => P i ∪ (h.finite_not_isUnit i).toFinset
  have hQ : ∀ i, (Q i : Set ℂ) ⊆ S i := fun i z hz => by
    simp only [Q, coe_union, Set.mem_union, mem_coe, Set.Finite.mem_toFinset] at hz
    rcases hz with hz | ⟨hz, hu⟩
    · exact hPS i hz
    · by_contra hnot
      exact hu (h.isUnit_xiCartan hz fun hmem => hnot (hE i hmem))
  have hunit : ∀ i, ∀ u ∉ Q i, IsUnit (xiCartan ρ P K i u) := fun i u hu => by
    simp only [Q, Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hu
    by_contra hnot
    exact hu.2 ⟨hu.1, hnot⟩
  have hr := range_loopHom hq hħ hc h hnc (fun i => isNonCongruent_mono (hS i) (hQ i))
    (fun i => subset_union_left) hunit
  obtain ⟨a, ha⟩ : ρ y ∈ (loopHom h hnc hq hħ hc).range := hr ▸ ⟨y, rfl⟩
  exact ⟨a, by rw [← map_loopHom hS hq hħ hc hV h hnc (π' := p₁) h₁, ← h₁]; exact congrArg p₁ ha,
    by rw [← map_loopHom hS hq hħ hc hU h hnc (π' := p₂) h₂, ← h₂]; exact congrArg p₂ ha⟩

/-- **Maps commuting with the loop algebra commute with the Yangian.** -/
theorem map_smul_of_gtlHom
    (hV' : ∀ i, eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i ⊆ S i)
    (hU' : ∀ i, eigenSet (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] Module.End ℂ U) i ⊆ S i)
    {g : V →ₗ[ℂ] U}
    (hg : ∀ a v, g (gtlHom hS hq hħ hc hV a v) = gtlHom hS hq hħ hc hU a (g v))
    (y : Yangian C ħ) (v : V) : g (y • v) = y • g v := by
  obtain ⟨a, h1, h2⟩ := exists_gtlHom_eq hS hq hħ hc hV hU hV' hU' y
  simpa [h1, h2] using hg a v

omit hU in
/-- **Simplicity is kept.** -/
theorem isSimpleModule_twist [hsimple : IsSimpleModule (Yangian C ħ) V]
    (hV' : ∀ i, eigenSet (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i ⊆ S i) :
    IsSimpleModule (QuantumAffine C q) (twist (gtlHom hS hq hħ hc hV)) := by
  set f := gtlHom hS hq hħ hc hV
  have hne : Nontrivial V := IsSimpleModule.nontrivial (Yangian C ħ) V
  have := (twistEquiv f).symm.toEquiv.nontrivial
  refine { eq_bot_or_eq_top := fun W => ?_ }
  let W' : Submodule (Yangian C ħ) V :=
    { carrier := {v | twistEquiv f v ∈ W}
      add_mem' := fun {a b} ha hb => by
        change twistEquiv f (a + b) ∈ W
        rw [map_add]
        exact W.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun y v hv => by
        obtain ⟨a, ha, -⟩ := exists_gtlHom_eq hS hq hħ hc hV hV hV' hV' y
        have e : twistEquiv f (y • v) = a • twistEquiv f v := (twistEquiv f).symm.injective (by
          rw [twistEquiv_symm_smul, LinearEquiv.symm_apply_apply, ha]; rfl)
        change twistEquiv f (y • v) ∈ W
        rw [e]
        exact W.smul_mem a hv }
  rcases eq_bot_or_eq_top W' with h | h
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    have : (twistEquiv f).symm w ∈ W' := by simpa [W'] using hw
    rw [h, Submodule.mem_bot] at this
    simpa using this
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    have : (twistEquiv f).symm w ∈ W' := h ▸ Submodule.mem_top
    simpa [W'] using this

end QuantumGroup.GTL

namespace QuantumGroup.GTL

section

open scoped ModuleCat

universe u' v'

variable {I : Type u'} {C : CartanDatum I} {q : ℂˣ}
  {V : Type v'} [AddCommGroup V] [Module ℂ V] {U : Type v'} [AddCommGroup U] [Module ℂ U]
  {f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V} {f' : QuantumAffine C q →ₐ[ℂ] Module.End ℂ U}

/-- A map commuting with two actions, between the twisted spaces. -/
def twistMap (g : V →ₗ[ℂ] U) (hg : ∀ a v, g (f a v) = f' a (g v)) : twist f ⟶ twist f' :=
  ModuleCat.ofHom (X := (twist f : Type v')) (Y := (twist f' : Type v'))
    { toFun := fun w => twistEquiv f' (g ((twistEquiv f).symm w))
      map_add' := fun a b => by simp
      map_smul' := fun a w => by
        obtain ⟨v, rfl⟩ := (twistEquiv f).surjective w
        refine (twistEquiv f').symm.injective ?_
        simp only [RingHom.id_apply, LinearEquiv.symm_apply_apply]
        exact hg a v }

end

end QuantumGroup.GTL

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {S : I → Set ℂ} {c : Bool → I → ℂ}
  {P : ObjectProperty (ModuleCat.{v} (Yangian C ħ))}
  (hS : ∀ i, Complex.IsNonCongruent (S i)) (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
  (hħ : ∀ r : ℚ, ħ ≠ r) (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
  (hfd : ∀ M : P.FullSubcategory, FiniteDimensional ℂ M.obj)
  (hb : ∀ M : P.FullSubcategory, HasBoundIn C ħ M.obj S)

/-- The action on a module of the category. -/
def objHom (M : P.FullSubcategory) : QuantumAffine C q →ₐ[ℂ] Module.End ℂ M.obj :=
  haveI := hfd M
  gtlHom hS hq hħ hc (hb M)

/-- **The functor.** -/
def gtlFunctor : P.FullSubcategory ⥤ ModuleCat.{v} (QuantumAffine C q) where
  obj M := twist (objHom hS hq hħ hc hfd hb M)
  map {M N} f := twistMap (f.hom.hom.restrictScalars ℂ) fun a v =>
    haveI := hfd M
    haveI := hfd N
    gtlHom_natural hS hq hħ hc (hb M) (hb N) (g := f.hom.hom.restrictScalars ℂ)
      (fun y v => f.hom.hom.map_smul y v) a v
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identification of the space of a module with that of its image. -/
def gtlEquiv (M : P.FullSubcategory) :
    M.obj ≃ₗ[ℂ] (gtlFunctor hS hq hħ hc hfd hb).obj M :=
  twistEquiv _

/-- The functor is the identity on maps. -/
theorem gtlFunctor_map_apply (M N : P.FullSubcategory) (f : M ⟶ N) (v : M.obj) :
    (gtlFunctor hS hq hħ hc hfd hb).map f (gtlEquiv hS hq hħ hc hfd hb M v) =
      gtlEquiv hS hq hħ hc hfd hb N (f.hom v) :=
  rfl

/-- It is linear on maps. -/
theorem gtlFunctor_map_linear (M N : P.FullSubcategory) (f g : M ⟶ N) (r : ℂ) :
    (gtlFunctor hS hq hħ hc hfd hb).map (f + g) =
        (gtlFunctor hS hq hħ hc hfd hb).map f + (gtlFunctor hS hq hħ hc hfd hb).map g ∧
      (gtlFunctor hS hq hħ hc hfd hb).map (r • f) =
        r • (gtlFunctor hS hq hħ hc hfd hb).map f := by
  constructor
  · ext w; exact map_add (gtlEquiv hS hq hħ hc hfd hb N) _ _
  · ext w; exact map_smul (gtlEquiv hS hq hħ hc hfd hb N) r _

/-- It is faithful. -/
theorem gtlFunctor_faithful : (gtlFunctor hS hq hħ hc hfd hb).Faithful where
  map_injective {M N} f g h := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    exact (gtlEquiv hS hq hħ hc hfd hb N).injective
      (congrArg (fun φ => φ (gtlEquiv hS hq hħ hc hfd hb M v)) h)

/-- It is exact. -/
theorem gtlFunctor_exact (L M N : P.FullSubcategory) (f : L ⟶ M) (g : M ⟶ N) :
    (Function.Injective f.hom → Function.Injective ((gtlFunctor hS hq hħ hc hfd hb).map f)) ∧
      (Function.Exact f.hom g.hom → Function.Exact ((gtlFunctor hS hq hħ hc hfd hb).map f)
        ((gtlFunctor hS hq hħ hc hfd hb).map g)) ∧
      (Function.Surjective g.hom →
        Function.Surjective ((gtlFunctor hS hq hħ hc hfd hb).map g)) :=
  ⟨fun h => h, fun h => h, fun h => h⟩

/-- It is full when the zeros and poles of the eigenvalues lie in `S`. -/
theorem gtlFunctor_full
    (he : ∀ (M : P.FullSubcategory) (i : I),
      eigenSet (Algebra.lsmul ℂ ℂ M.obj : Yangian C ħ →ₐ[ℂ] Module.End ℂ M.obj) i ⊆ S i) :
    (gtlFunctor hS hq hħ hc hfd hb).Full where
  map_surjective {M N} h := by
    have := hfd M
    have := hfd N
    set g : M.obj →ₗ[ℂ] N.obj := (gtlEquiv hS hq hħ hc hfd hb N).symm.toLinearMap ∘ₗ
      (h.hom.restrictScalars ℂ) ∘ₗ (gtlEquiv hS hq hħ hc hfd hb M).toLinearMap
    have hg : ∀ (y : Yangian C ħ) v, g (y • v) = y • g v :=
      map_smul_of_gtlHom hS hq hħ hc (hb M) (hb N) (he M) (he N) fun a v =>
        congrArg (gtlEquiv hS hq hħ hc hfd hb N).symm
          (h.hom.map_smul a (gtlEquiv hS hq hħ hc hfd hb M v))
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := g, map_add' := g.map_add, map_smul' := hg }), rfl⟩

end QuantumGroup.GTL
