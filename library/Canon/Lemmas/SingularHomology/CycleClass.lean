import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Lemmas.SingularHomology.PathChain
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Classes of cycles and chains of simplices

The homology of a chain complex of modules is handled in Mathlib through the categorical
notions of cycles and homology.  This file gives the calculus of elements that computations
need: the class `AlgebraicTopology.cycleClass R K n x` of a cycle `x`, its linearity, its
behaviour under chain maps and under the connecting map of a short exact sequence of complexes,
and the boundary of `AlgebraicTopology.singularChainComplexB.ofSimplex`, the singular chain
carried by one simplex. Nothing here depends on relative homology.

## Main results

* `AlgebraicTopology.exists_cycleClass`: every homology class is the class of a cycle.
* `AlgebraicTopology.cycleClass_d`: the class of a boundary is zero.
* `AlgebraicTopology.cycleClass_add`, `cycleClass_sub`, `cycleClass_smul`: linearity on cycles.
* `AlgebraicTopology.homologyMap_cycleClass`: a chain map sends the class of `x` to the class
  of the image of `x`.
* `AlgebraicTopology.homologyDesc`: a map on chains that vanishes on boundaries descends to
  homology.
* `AlgebraicTopology.δ_cycleClass`: the connecting map of a short exact sequence of chain
  complexes on the class of a cycle.
* `AlgebraicTopology.singularChainComplexB.d_ofSimplex`: the boundary of the chain of a simplex
  is the alternating sum of its faces.
-/

open CategoryTheory Limits Hurewicz Opposite Simplicial

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

/-- The identification with `R` of the coefficient module `ULift R` of singular chains; the
morphisms `gen (coeffEquiv R) x` from the coefficient module play the role of elements `x`. -/
noncomputable def coeffEquiv : ↑(ModuleCat.of R (ULift.{u} R)) ≃ₗ[R] R := ULift.moduleEquiv

section CycleClass

variable (K L : ChainComplex (ModuleCat.{max u v} R) ℕ)

/-- An element `x` of the `n`-th term of a chain complex is a cycle: the differential that
leaves the `n`-th term vanishes on it.  In degree `0` every element is a cycle. -/
def IsCycle (n : ℕ) (x : K.X n) : Prop := (K.sc n).g.hom x = 0

variable {K}

/-- An element is a cycle exactly when the morphism that picks it is killed by the
differential. -/
theorem isCycle_iff_gen (n : ℕ) (x : K.X n) :
    IsCycle R K n x ↔
      gen (coeffEquiv.{u} R) x ≫ K.d n ((ComplexShape.down ℕ).next n) = 0 := by
  rw [gen_comp]
  constructor
  · intro h
    have : (K.d n ((ComplexShape.down ℕ).next n)).hom x = 0 := h
    rw [this]
    exact gen_ext _ (by rw [gen_apply, ModuleCat.hom_zero, LinearMap.zero_apply])
  · intro h
    have h2 := congrArg (fun f => f.hom ((coeffEquiv.{u} R).symm 1)) h
    exact (gen_apply (coeffEquiv.{u} R) _).symm.trans h2

/-- An element of positive degree `n + 1` is a cycle exactly when its boundary in degree `n`
vanishes. -/
theorem isCycle_succ_iff (n : ℕ) (x : K.X (n + 1)) :
    IsCycle R K (n + 1) x ↔ (K.d (n + 1) n).hom x = 0 := by
  have h : (ComplexShape.down ℕ).next (n + 1) = n := by simp
  unfold IsCycle
  change (K.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom x = 0 ↔ _
  rw [h]

/-- Every element of degree `0` is a cycle. -/
theorem isCycle_zero (x : K.X 0) : IsCycle R K 0 x := by
  have h : K.d 0 ((ComplexShape.down ℕ).next 0) = 0 := K.shape _ _ (by simp)
  unfold IsCycle
  change (K.d 0 ((ComplexShape.down ℕ).next 0)).hom x = 0
  rw [h]
  rfl

/-- The class of a cycle `x` is the image in homology of the element of the module of cycles
given by `x`. -/
theorem cycleClass_of_isCycle (n : ℕ) (x : K.X n) (hx : IsCycle R K n x) :
    cycleClass R K n x =
      (K.homologyπ n).hom ((K.sc n).moduleCatCyclesIso.inv.hom ⟨x, hx⟩) :=
  dif_pos hx

/-- The element of the module of cycles given by a cycle `x` is sent to `x` by the inclusion of
the cycles into the chains. -/
theorem iCycles_moduleCatCyclesIso_inv (n : ℕ) (x : K.X n) (hx : IsCycle R K n x) :
    (K.iCycles n).hom ((K.sc n).moduleCatCyclesIso.inv.hom ⟨x, hx⟩) = x := by
  have h := (K.sc n).moduleCatCyclesIso_inv_iCycles
  have h2 := congrArg (fun f => f.hom ⟨x, hx⟩) h
  exact h2

/-- The class of a cycle `x`, in terms of morphisms: the morphism that picks the class of `x`
is the lift to the cycles of the morphism that picks `x`, followed by the projection to
homology. -/
theorem gen_cycleClass (n : ℕ) (x : K.X n) (j : ℕ) (hj : (ComplexShape.down ℕ).next n = j)
    (hk : gen (coeffEquiv.{u} R) x ≫ K.d n j = 0) :
    gen (coeffEquiv.{u} R) (cycleClass R K n x) =
      K.liftCycles (gen (coeffEquiv.{u} R) x) j hj hk ≫ K.homologyπ n := by
  subst hj
  have hx : IsCycle R K n x := (isCycle_iff_gen R n x).2 hk
  apply gen_ext (coeffEquiv.{u} R)
  rw [gen_apply, ModuleCat.hom_comp, LinearMap.comp_apply, cycleClass_of_isCycle R n x hx]
  congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]
  have h := K.liftCycles_i (gen (coeffEquiv.{u} R) x) _ rfl hk
  have h2 := congrArg (fun f => f.hom ((coeffEquiv.{u} R).symm 1)) h
  exact ((gen_apply (coeffEquiv.{u} R) x).symm.trans h2.symm)

/-- Every homology class of a chain complex of modules is the class of a cycle. -/
theorem exists_cycleClass (n : ℕ) (z : K.homology n) :
    ∃ x, IsCycle R K n x ∧ cycleClass R K n x = z := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance z
  have hx : IsCycle R K n ((K.iCycles n).hom c) := by
    have h := K.iCycles_d n ((ComplexShape.down ℕ).next n)
    exact congrArg (fun f => f.hom c) h
  refine ⟨(K.iCycles n).hom c, hx, ?_⟩
  rw [cycleClass_of_isCycle R n _ hx]
  congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]

variable {L}

/-- A chain map sends cycles to cycles. -/
theorem isCycle_map (f : K ⟶ L) (n : ℕ) (x : K.X n) (hx : IsCycle R K n x) :
    IsCycle R L n ((f.f n).hom x) := by
  have h := f.comm n ((ComplexShape.down ℕ).next n)
  have h2 := congrArg (fun g => g.hom x) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  change (L.d n ((ComplexShape.down ℕ).next n)).hom ((f.f n).hom x) = 0
  rw [h2]
  have h3 : (K.d n ((ComplexShape.down ℕ).next n)).hom x = 0 := hx
  rw [h3, map_zero]

/-- The map induced on homology by a chain map `f` sends the class of a cycle `x` to the class
of `f x`. -/
theorem homologyMap_cycleClass (f : K ⟶ L) (n : ℕ) (x : K.X n) (hx : IsCycle R K n x) :
    (HomologicalComplex.homologyMap f n).hom (cycleClass R K n x) =
      cycleClass R L n ((f.f n).hom x) := by
  apply gen_injective (coeffEquiv.{u} R)
  rw [← gen_comp, gen_cycleClass R n x _ rfl ((isCycle_iff_gen R n x).1 hx),
    gen_cycleClass R n _ _ rfl ((isCycle_iff_gen R n _).1 (isCycle_map R f n x hx)),
    Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  congr 1
  simp only [gen_comp]

/-- A boundary is a cycle. -/
theorem isCycle_d (n : ℕ) (y : K.X (n + 1)) : IsCycle R K n ((K.d (n + 1) n).hom y) := by
  have h := K.d_comp_d (n + 1) n ((ComplexShape.down ℕ).next n)
  exact congrArg (fun f => f.hom y) h

/-- The homology class of a boundary is zero. -/
theorem cycleClass_d (n : ℕ) (y : K.X (n + 1)) :
    cycleClass R K n ((K.d (n + 1) n).hom y) = 0 := by
  apply gen_injective (coeffEquiv.{u} R)
  rw [gen_cycleClass R n _ _ rfl ((isCycle_iff_gen R n _).1 (isCycle_d R n y))]
  have h1 : K.liftCycles (gen (coeffEquiv.{u} R) ((K.d (n + 1) n).hom y)) _ rfl
      ((isCycle_iff_gen R n _).1 (isCycle_d R n y)) =
        gen (coeffEquiv.{u} R) y ≫ K.toCycles (n + 1) n := by
    rw [← cancel_mono (K.iCycles n), HomologicalComplex.liftCycles_i, Category.assoc,
      HomologicalComplex.toCycles_i, gen_comp]
  rw [h1, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
  exact gen_ext _ (by rw [gen_apply, ModuleCat.hom_zero, LinearMap.zero_apply])

/-- A morphism `f` from the `n`-chains of a chain complex to a module that vanishes on the
boundaries induces a morphism from the `n`-th homology. -/
noncomputable def homologyDesc {M : ModuleCat.{max u v} R} (n : ℕ) (f : K.X n ⟶ M)
    (hf : K.d (n + 1) n ≫ f = 0) : K.homology n ⟶ M :=
  K.homologyι n ≫ K.descOpcycles f (n + 1) (by simp) hf

/-- The morphism induced on homology by a map `f` on chains takes the value `f x` on the class
of a cycle `x`. -/
theorem homologyDesc_cycleClass {M : ModuleCat.{max u v} R} (n : ℕ) (f : K.X n ⟶ M)
    (hf : K.d (n + 1) n ≫ f = 0) (x : K.X n) (hx : IsCycle R K n x) :
    (homologyDesc R n f hf).hom (cycleClass R K n x) = f.hom x := by
  apply gen_injective (coeffEquiv.{u} R)
  rw [← gen_comp, gen_cycleClass R n x _ rfl ((isCycle_iff_gen R n x).1 hx), homologyDesc,
    Category.assoc, HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles,
    HomologicalComplex.liftCycles_i_assoc, gen_comp]

end CycleClass

section Delta

variable {S : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ)} (hS : S.ShortExact)

include hS in
/-- In a short exact sequence `0 → S₁ → S₂ → S₃ → 0` of chain complexes, if the boundary of a
chain `x₂` of `S₂` is the image of a chain `x₁` of `S₁`, then `x₁` is a cycle. -/
theorem isCycle_of_map_eq_d (n : ℕ) (x₂ : S.X₂.X (n + 1)) (x₁ : S.X₁.X n)
    (h : (S.f.f n).hom x₁ = (S.X₂.d (n + 1) n).hom x₂) : IsCycle R S.X₁ n x₁ := by
  have hmono := hS.mono_f
  have hinj : Function.Injective (S.f.f ((ComplexShape.down ℕ).next n)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h2 := S.f.comm n ((ComplexShape.down ℕ).next n)
  have h3 := congrArg (fun g => g.hom x₁) h2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  have h4 : (S.f.f ((ComplexShape.down ℕ).next n)).hom
      ((S.X₁.d n ((ComplexShape.down ℕ).next n)).hom x₁) = 0 := by
    rw [← h3, h]
    exact isCycle_d R n x₂
  exact hinj (h4.trans (map_zero _).symm)

/-- In a short exact sequence `0 → S₁ → S₂ → S₃ → 0` of chain complexes, the image in `S₃` of
a chain `x₂` of `S₂` whose boundary comes from `S₁` is a cycle. -/
theorem isCycle_map_of_map_eq_d (n : ℕ) (x₂ : S.X₂.X (n + 1)) (x₁ : S.X₁.X n)
    (h : (S.f.f n).hom x₁ = (S.X₂.d (n + 1) n).hom x₂) :
    IsCycle R S.X₃ (n + 1) ((S.g.f (n + 1)).hom x₂) := by
  rw [isCycle_succ_iff]
  have h1 := S.g.comm (n + 1) n
  have h2 := congrArg (fun f => f.hom x₂) h1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [h2, ← h]
  have h3 := congrArg (fun f => (f.f n).hom x₁) S.zero
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply] at h3
  exact h3

/-- The connecting map of a short exact sequence `0 → S₁ → S₂ → S₃ → 0` of chain complexes of
modules, on elements: if the boundary of a chain `x₂` of `S₂` is the image of a chain `x₁` of
`S₁`, the connecting map sends the class of the image of `x₂` in `S₃` to the class of `x₁`. -/
theorem δ_cycleClass (n : ℕ) (x₂ : S.X₂.X (n + 1)) (x₁ : S.X₁.X n)
    (h : (S.f.f n).hom x₁ = (S.X₂.d (n + 1) n).hom x₂) :
    (hS.δ (n + 1) n rfl).hom (cycleClass R S.X₃ (n + 1) ((S.g.f (n + 1)).hom x₂)) =
      cycleClass R S.X₁ n x₁ := by
  have hx₃ : gen (coeffEquiv.{u} R) ((S.g.f (n + 1)).hom x₂) ≫ S.X₃.d (n + 1) n = 0 := by
    rw [gen_comp, (isCycle_succ_iff R n _).1 (isCycle_map_of_map_eq_d R n x₂ x₁ h)]
    exact gen_ext _ (by rw [gen_apply, ModuleCat.hom_zero, LinearMap.zero_apply])
  have hx₁ : gen (coeffEquiv.{u} R) x₁ ≫ S.f.f n =
      gen (coeffEquiv.{u} R) x₂ ≫ S.X₂.d (n + 1) n := by
    rw [gen_comp, gen_comp, h]
  have key := hS.δ_eq (n + 1) n rfl (gen (coeffEquiv.{u} R) ((S.g.f (n + 1)).hom x₂)) hx₃
    (gen (coeffEquiv.{u} R) x₂) (gen_comp _ x₂ (S.g.f (n + 1))) (gen (coeffEquiv.{u} R) x₁)
    hx₁ _ rfl
  apply gen_injective (coeffEquiv.{u} R)
  rw [← gen_comp, gen_cycleClass R (n + 1) _ n (by simp) hx₃, Category.assoc, key]
  exact (gen_cycleClass R n x₁ _ rfl _).symm

end Delta

section Linearity

variable {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (n : ℕ)

/-- The value of `cycleClass` on an element that is not a cycle. -/
theorem cycleClass_of_not_isCycle (x : K.X n) (hx : ¬ IsCycle R K n x) :
    cycleClass R K n x = 0 :=
  dif_neg hx

/-- The zero chain is a cycle. -/
theorem IsCycle.zero : IsCycle R K n 0 :=
  (K.sc n).g.hom.map_zero

/-- The sum of two cycles is a cycle. -/
theorem IsCycle.add {x y : K.X n} (hx : IsCycle R K n x) (hy : IsCycle R K n y) :
    IsCycle R K n (x + y) :=
  ((K.sc n).g.hom.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))

/-- The negative of a cycle is a cycle. -/
theorem IsCycle.neg {x : K.X n} (hx : IsCycle R K n x) : IsCycle R K n (-x) :=
  ((K.sc n).g.hom.map_neg x).trans ((congrArg Neg.neg hx).trans neg_zero)

/-- The difference of two cycles is a cycle. -/
theorem IsCycle.sub {x y : K.X n} (hx : IsCycle R K n x) (hy : IsCycle R K n y) :
    IsCycle R K n (x - y) :=
  ((K.sc n).g.hom.map_sub x y).trans ((congrArg₂ (· - ·) hx hy).trans (sub_zero 0))

/-- A scalar multiple of a cycle is a cycle. -/
theorem IsCycle.smul (r : R) {x : K.X n} (hx : IsCycle R K n x) : IsCycle R K n (r • x) :=
  ((K.sc n).g.hom.map_smul r x).trans ((congrArg (r • ·) hx).trans (smul_zero r))

variable (K) in
/-- The linear map from the cycles of degree `n`, as a submodule of the chains, to the
homology. -/
noncomputable def cycleClassHom : LinearMap.ker (K.sc n).g.hom →ₗ[R] K.homology n :=
  (K.homologyπ n).hom ∘ₗ (K.sc n).moduleCatCyclesIso.inv.hom

/-- `cycleClass` on a cycle is the value of the linear map `cycleClassHom`. -/
theorem cycleClass_eq_cycleClassHom (x : K.X n) (hx : IsCycle R K n x) :
    cycleClass R K n x = cycleClassHom R K n ⟨x, hx⟩ :=
  cycleClass_of_isCycle R n x hx

/-- The class of the zero chain is zero. -/
theorem cycleClass_zero : cycleClass R K n 0 = 0 := by
  rw [cycleClass_eq_cycleClassHom R n 0 (IsCycle.zero R n)]
  exact map_zero (cycleClassHom R K n)

/-- The class of a sum of two cycles is the sum of their classes. -/
theorem cycleClass_add (x y : K.X n) (hx : IsCycle R K n x) (hy : IsCycle R K n y) :
    cycleClass R K n (x + y) = cycleClass R K n x + cycleClass R K n y := by
  rw [cycleClass_eq_cycleClassHom R n _ (hx.add R n hy), cycleClass_eq_cycleClassHom R n _ hx,
    cycleClass_eq_cycleClassHom R n _ hy, ← map_add]
  rfl

/-- The class of the negative of a cycle is the negative of its class. -/
theorem cycleClass_neg (x : K.X n) (hx : IsCycle R K n x) :
    cycleClass R K n (-x) = -cycleClass R K n x := by
  rw [cycleClass_eq_cycleClassHom R n _ (hx.neg R n), cycleClass_eq_cycleClassHom R n _ hx,
    ← map_neg]
  rfl

/-- The class of a difference of two cycles is the difference of their classes. -/
theorem cycleClass_sub (x y : K.X n) (hx : IsCycle R K n x) (hy : IsCycle R K n y) :
    cycleClass R K n (x - y) = cycleClass R K n x - cycleClass R K n y := by
  rw [cycleClass_eq_cycleClassHom R n _ (hx.sub R n hy), cycleClass_eq_cycleClassHom R n _ hx,
    cycleClass_eq_cycleClassHom R n _ hy, ← map_sub]
  rfl

/-- The class of a scalar multiple of a cycle is the multiple of its class. -/
theorem cycleClass_smul (r : R) (x : K.X n) (hx : IsCycle R K n x) :
    cycleClass R K n (r • x) = r • cycleClass R K n x := by
  rw [cycleClass_eq_cycleClassHom R n _ (hx.smul R n r), cycleClass_eq_cycleClassHom R n _ hx,
    ← map_smul]
  rfl

end Linearity

section OfSimplex

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- For integer coefficients the chain of a singular simplex is the integral simplex chain. -/
theorem singularChainComplexB.ofSimplex_int {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainComplexB.ofSimplex ℤ n σ = simplexChain σ :=
  rfl

/-- The boundary of the chain of a singular simplex is the alternating sum of the chains of its
faces. -/
theorem singularChainComplexB.d_ofSimplex {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    ((singularChainComplexB R X).d (n + 1) n).hom (singularChainComplexB.ofSimplex R (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularChainComplexB.ofSimplex R n (σ.comp (stdFace i)) := by
  unfold singularChainComplexB.ofSimplex
  have := SSet.ιChainComplex_d (C := ModuleCat.{max u v} R) (R := ModuleCat.of R (ULift.{u} R))
    (TopCat.toSSet.obj (TopCat.of X)) ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n + 1⦌)).symm σ)
  have h2 := congrArg (fun f => f.hom (ULift.up 1 : ULift.{u} R)) this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h2
  exact h2

/-- The chain map induced by a continuous map `f` sends the chain of a singular simplex `σ` to
the chain of `f ∘ σ`. -/
theorem singularChainComplexB.map_ofSimplex {n : ℕ} (f : C(X, Y))
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((singularChainMap R f).f n).hom (singularChainComplexB.ofSimplex R n σ) =
      singularChainComplexB.ofSimplex R n (f.comp σ) := by
  unfold singularChainComplexB.ofSimplex
  have := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of R (ULift.{u} R)) ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ)
  have h2 := congrArg (fun g => g.hom (ULift.up 1 : ULift.{u} R)) this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

/-- A face of the standard `1`-simplex is a vertex: the `i`-th face is the vertex opposite to
the vertex `i`. -/
theorem stdFace_zero_apply (i : Fin 2) (x : stdSimplex ℝ (Fin 1)) :
    stdFace i x = stdSimplex.vertex (i.succAbove 0) := by
  rw [Subsingleton.elim x (stdSimplex.vertex 0)]
  exact stdSimplex.map_vertex _ _

end OfSimplex

end AlgebraicTopology
