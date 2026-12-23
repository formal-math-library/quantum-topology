import Canon.AlgebraicTopology.SingularCohomology
import Canon.AlgebraicTopology.SingularHomology.ReducedCohomology
import Canon.Lemmas.SharedLemmasB.ShortComplexHomology
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularHomology.DualAugmented

/-!
# Singular cohomology and reduced singular cohomology

`AlgebraicTopology.singularCohomologyB` is built from the functions on the singular simplices of a
space, `TopCat.reducedCohomology` from the linear maps on its augmented singular chain complex. The
second is the quotient of the first by the cohomology of a point.

## Main results

* `exists_surjective_ker_eq_range`: the reduced cohomology group in a degree `n ≥ 0` is the quotient
  of the cohomology group by the classes that come from a point.
* `nonempty_linearEquiv`: in positive degrees the two groups are isomorphic.
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicTopology

namespace SharedLemmasB.ReducedSingularCohomology

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (X : TopCat.{u})

/-- The value of a map from the singular chains on a simplex. -/
noncomputable def value (n : ℕ) :
    (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ M) →ₗ[R]
      ((TopCat.toSSet.obj X) _⦋n⦌ → M) where
  toFun f σ := ((TopCat.toSSet.obj X).ιChainComplex σ ≫ f).hom (1 : R)
  map_add' f g := by
    ext σ
    simp [Preadditive.comp_add]
  map_smul' r f := by
    ext σ
    simp

/-- The value on a simplex is the value at the generator of the simplex. -/
theorem value_apply (n : ℕ)
    (f : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ M)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    value M X n f σ = ((TopCat.toSSet.obj X).ιChainComplex σ ≫ f).hom (1 : R) :=
  rfl

/-- The maps from the singular chains to a module are the functions on the singular simplices. -/
theorem value_bijective (n : ℕ) : Function.Bijective (value M X n) := by
  refine ⟨fun f g h => SSet.chainComplex_hom_ext fun σ => ModuleCat.hom_ext
    (LinearMap.ext_ring (congrFun h σ)), fun φ => ⟨Cofan.IsColimit.desc
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) n)
      fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R M (φ σ)), funext fun σ => ?_⟩⟩
  have h := Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) n)
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R M (φ σ))) σ
  exact (congrArg (fun f : ModuleCat.of R R ⟶ M => f.hom (1 : R)) h).trans (one_smul R (φ σ))

/-- Composition with the boundary of chains is the coboundary. -/
theorem value_d (n : ℕ) (f : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ M) :
    value M X (n + 1) (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d (n + 1) n ≫ f) =
      singularCoboundary R X M n (value M X n f) := by
  ext σ
  rw [value_apply, SSet.ιChainComplex_d_assoc]
  rw [Preadditive.sum_comp, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul]
  rfl

/-- Composition with the augmentation gives the constant functions. -/
theorem value_augmentation (g : ModuleCat.of R R ⟶ M) :
    value M X 0 (TopCat.singularAugmentation R X ≫ g) = fun _ => g.hom (1 : R) := by
  ext σ
  rw [value_apply, TopCat.ιChainComplex_singularAugmentation_assoc]

/-- A cochain comes from the term before it in the augmented complex exactly when its class comes
from a point. -/
theorem mem_range_d_iff (X : Type u) [TopologicalSpace X] (n : ℕ)
    (f : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R R)).X n ⟶ M)
    (φ : singularCocyclesB R X M n) (hf : value M (TopCat.of X) n f = φ)
    (c : singularCohomologyB R X M n) (hc : Submodule.Quotient.mk φ = c) :
    f ∈ LinearMap.range ((TopCat.dualAugmentedSingularComplex R M (TopCat.of X)).d n (n + 1)).hom ↔
      c ∈ LinearMap.range
        (singularCohomologyB.map R M n (ContinuousMap.const X PUnit.unit.{u + 1})) := by
  cases n with
  | zero =>
    have key : c ∈ LinearMap.range
        (singularCohomologyB.map R M 0 (ContinuousMap.const X PUnit.unit.{u + 1})) ↔
          ∃ m : M, (fun _ => m) = (φ : singularCochain X M 0) := by
      constructor
      · rintro ⟨d, rfl⟩
        obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq d
        have h := mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 hc)
        have := TopCat.subsingleton_toSSet_obj (X := PUnit.{u + 1}) (Opposite.op ⦋0⦌)
        refine ⟨ψ.1 (TopCat.toSSetObj₀Equiv.symm PUnit.unit), ?_⟩
        rw [sub_eq_zero.1 h]
        exact funext fun σ => congrArg ψ.1 (this.elim _ _)
      · rintro ⟨m, hm⟩
        refine ⟨Submodule.Quotient.mk ⟨fun _ => m, mem_singularCocycles_iff.2 (funext fun σ => by
          rw [singularCoboundary_zero_apply, sub_self]; rfl)⟩, ?_⟩
        refine (singularCohomologyB.mk_eq_mk_iff.2 ?_).trans hc
        rw [← hm]
        exact (Submodule.mem_bot R).2 (sub_self _)
    refine Iff.trans ⟨?_, ?_⟩ key.symm
    · rintro ⟨g, rfl⟩
      exact ⟨_, (value_augmentation M (TopCat.of X) g).symm.trans hf⟩
    · rintro ⟨m, hm⟩
      exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R M m),
        (value_bijective M (TopCat.of X) 0).1 ((value_augmentation M (TopCat.of X) _).trans
          (Eq.trans (funext fun _ => one_smul R m) (hm.trans hf.symm)))⟩
  | succ m =>
    have key : c ∈ LinearMap.range
        (singularCohomologyB.map R M (m + 1) (ContinuousMap.const X PUnit.unit.{u + 1})) ↔
          ∃ ψ, singularCoboundary R X M m ψ = φ := by
      rw [singularCohomologyB.map_const R M m.succ_ne_zero, LinearMap.range_zero,
        Submodule.mem_bot, ← hc, singularCohomologyB.mk_eq_zero_iff,
        mem_singularCoboundaries_succ_iff]
    refine Iff.trans ⟨?_, ?_⟩ key.symm
    · rintro ⟨g, rfl⟩
      exact ⟨value M (TopCat.of X) m g, (value_d M (TopCat.of X) m g).symm.trans hf⟩
    · rintro ⟨ψ, hψ⟩
      obtain ⟨g, rfl⟩ := (value_bijective M (TopCat.of X) m).2 ψ
      exact ⟨g, (value_bijective M (TopCat.of X) (m + 1)).1
        ((value_d M (TopCat.of X) m g).trans (hψ.trans hf.symm))⟩

/-- **Reduced cohomology is cohomology modulo that of a point.** In every degree `n ≥ 0` the classes
of singular cocycles map onto the reduced cohomology group, and the classes that become zero are
those pulled back from a point. -/
theorem exists_surjective_ker_eq_range (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ∃ f : singularCohomologyB R X M n →ₗ[R] TopCat.reducedCohomology R M (TopCat.of X) n,
      Function.Surjective f ∧ LinearMap.ker f = LinearMap.range
        (singularCohomologyB.map R M n (ContinuousMap.const X PUnit.unit.{u + 1})) := by
  let K := TopCat.dualAugmentedSingularComplex R M (TopCat.of X)
  let S := K.sc' n (n + 1) (n + 2)
  obtain ⟨e⟩ : Nonempty (S.homology ≃ₗ[R] TopCat.reducedCohomology R M (TopCat.of X) n) :=
    ⟨((K.homologyIsoSc' _ _ _ (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).symm ≪≫
      (HomologicalComplex.extendHomologyIso K (ComplexShape.embeddingUpIntGE (-1)) (j := n + 1)
        (by simp)).symm).toLinearEquiv⟩
  obtain ⟨π, hπ, hπ0⟩ := ShortComplexHomology.exists_surjective S
  let v := LinearEquiv.ofBijective _ (value_bijective M (TopCat.of X) n)
  have hv : ∀ φ, value M (TopCat.of X) n (v.symm φ) = φ := v.apply_symm_apply
  have hg : ∀ f : S.X₂, S.g.hom f = 0 ↔ v f ∈ singularCocyclesB R X M n := fun f => by
    rw [mem_singularCocycles_iff]
    constructor
    · intro h
      refine (value_d M (TopCat.of X) n f).symm.trans ?_
      exact (congrArg (value M (TopCat.of X) (n + 1)) h).trans (map_zero _)
    · intro h
      refine (value_bijective M (TopCat.of X) (n + 1)).1 ?_
      exact ((value_d M (TopCat.of X) n f).trans h).trans (map_zero _).symm
  let F₀ : singularCocyclesB R X M n →ₗ[R] TopCat.reducedCohomology R M (TopCat.of X) n :=
    e.toLinearMap ∘ₗ π ∘ₗ LinearMap.codRestrict (LinearMap.ker S.g.hom)
      (v.symm.toLinearMap ∘ₗ (singularCocyclesB R X M n).subtype) fun φ =>
        (hg _).2 ((hv φ).symm ▸ φ.2)
  have hF₀ : ∀ (φ : singularCocyclesB R X M n) (c : singularCohomologyB R X M n),
      Submodule.Quotient.mk φ = c → (F₀ φ = 0 ↔ c ∈ LinearMap.range
        (singularCohomologyB.map R M n (ContinuousMap.const X PUnit.unit.{u + 1}))) :=
    fun φ c hc => (e.map_eq_zero_iff.trans (hπ0 _)).trans
      (mem_range_d_iff M X n (v.symm φ) φ (hv φ) c hc)
  obtain ⟨F, hF⟩ : ∃ F : singularCohomologyB R X M n →ₗ[R]
      TopCat.reducedCohomology R M (TopCat.of X) n, ∀ (φ : singularCocyclesB R X M n)
        (c : singularCohomologyB R X M n), Submodule.Quotient.mk φ = c → F c = F₀ φ :=
    ⟨Submodule.liftQ _ F₀ fun φ hφ =>
      (hF₀ φ 0 (singularCohomologyB.mk_eq_zero_iff.2 hφ)).2 (zero_mem _), fun φ c hc => hc ▸ rfl⟩
  refine ⟨F, fun y => ?_, Submodule.ext fun c => ?_⟩
  · obtain ⟨x, hx⟩ := hπ (e.symm y)
    refine ⟨_, (hF ⟨v x.1, (hg x.1).1 x.2⟩ _ rfl).trans (e.eq_symm_apply.1 (hx ▸ ?_))⟩
    exact congrArg π (Subtype.ext (v.symm_apply_apply x.1))
  · obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq c
    rw [LinearMap.mem_ker, hF φ c hφ, hF₀ φ c hφ]

/-- In positive degrees singular cohomology and reduced singular cohomology are isomorphic. -/
theorem nonempty_linearEquiv (X : Type u) [TopologicalSpace X] {n : ℕ} (hn : n ≠ 0) :
    Nonempty (singularCohomologyB R X M n ≃ₗ[R]
      TopCat.reducedCohomology R M (TopCat.of X) n) := by
  obtain ⟨f, hf, hker⟩ := exists_surjective_ker_eq_range M X n
  rw [singularCohomologyB.map_const R M hn, LinearMap.range_zero, LinearMap.ker_eq_bot] at hker
  exact ⟨LinearEquiv.ofBijective f ⟨hker, hf⟩⟩

end SharedLemmasB.ReducedSingularCohomology
