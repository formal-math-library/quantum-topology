import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.VertexClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.EigenvalueBounds

/-!
# The relation between Koszul cycles and their classes

Let `P` be a cube in an abelian category as in `Closing.VertexClasses`: its complex is exact in
positive degrees, and an endomorphism acts on the extension groups of the vertices by scalars. Let
the extension groups of the cycles of degree zero be isomorphic to some vector space. Here the pairs
of a Koszul cycle and its class in this space are a linear relation.

## Main definitions

* `StatementNotions.WebsterWilliamson.vertexClasses`: the relation.

## Main results

* `StatementNotions.WebsterWilliamson.exists_mem_vertexClasses`: every Koszul cycle has a class.
* `StatementNotions.WebsterWilliamson.exists_cycle_mem_vertexClasses`: every element of a generalised
  eigenspace is the class of a Koszul cycle.
* `StatementNotions.WebsterWilliamson.zero_mem_vertexClasses_iff`: the cycles with class zero.
* `StatementNotions.WebsterWilliamson.exists_aeval_eq_zero`: the eigenvalues on the classes.
-/

universe w w' v u

open CategoryTheory Abelian Limits TensorProduct Polynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] {K : Type} [Field K] [Algebra R K]

section Relation

variable {C : CochainComplex A ℤ} {hC : ∀ p : ℤ, 0 < p → C.ExactAt p} {t : C ⟶ C} {L : A} {α : K}
  {j n a : ℕ} {h : j + n = a} {x x' : K ⊗[R] Ext (C.X j) L a}
  {y y' : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n}

theorem IsCycleClass.zero : IsCycleClass (R := R) hC t α h (0 : K ⊗[R] Ext (C.X j) L a) 0 :=
  ⟨zero_mem _, (map_zero _).trans (map_zero _).symm⟩

theorem IsCycleClass.add (hy : IsCycleClass hC t α h x y) (hy' : IsCycleClass hC t α h x' y') :
    IsCycleClass hC t α h (x + x') (y + y') :=
  ⟨add_mem hy.1 hy'.1, by rw [map_add, map_add, hy.2, hy'.2]⟩

theorem IsCycleClass.smul (r : K) (hy : IsCycleClass hC t α h x y) :
    IsCycleClass hC t α h (r • x) (r • y) :=
  ⟨Submodule.smul_mem _ r hy.1, by rw [map_smul, map_smul, hy.2]⟩

end Relation

section Classes

variable [HasFiniteBiproducts A] {N : ℕ} {P : Finset (Fin N) ⥤ A}
  (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p) (t : P ⟶ P) {L : A} (α : K) {n j a : ℕ}
  (h : j + n = a) {Z : Type*} [AddCommGroup Z] [Module K Z]
  (ρ : K ⊗[R] Ext ((cubeComplex.obj P).cycles (0 : ℕ)) L n →ₗ[K] Z)

/-- The pairs of a Koszul cycle of a cube and its class. -/
def vertexClasses : Submodule K ((∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a) × Z) where
  carrier := {x | ∃ y, IsCycleClass hP (cubeComplex.map t) α h (vertexSum R K P L a j x.1) y ∧
    ρ y = x.2}
  add_mem' := by
    rintro _ _ ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
    refine ⟨y + z, ?_, by rw [map_add, hy', hz', Prod.snd_add]⟩
    rw [Prod.fst_add, map_add]
    exact hy.add hz
  zero_mem' := ⟨0, by rw [Prod.fst_zero, map_zero]; exact .zero, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨y, hy, hy'⟩
    refine ⟨r • y, ?_, by rw [map_smul, hy', Prod.smul_snd]⟩
    rw [Prod.smul_fst, map_smul]
    exact hy.smul r

variable {hP t α h ρ}

theorem mem_vertexClasses {v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a} {z : Z} :
    (v, z) ∈ vertexClasses hP t α h ρ ↔ ∃ y,
      IsCycleClass hP (cubeComplex.map t) α h (vertexSum R K P L a j v) y ∧ ρ y = z :=
  Iff.rfl

omit [HasFiniteBiproducts A] in
theorem vertexDiff_eq_zero {v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a}
    {B : Finset (Fin N)} (hv : ∀ s ∉ B, v (insert s B) = 0) : vertexDiff R K P L a v B = 0 := by
  rw [vertexDiff, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    hv s (Finset.mem_compl.1 hs), map_zero, smul_zero]

variable {μ : ℤ → K} (hμ : Function.Injective μ)
  (ht : ∀ (B : Finset (Fin N)) (a : ℕ) (x : K ⊗[R] Ext (P.obj B) L a),
    extRestrict R K (t.app B) L a x = μ a • x) [Module.Flat R K]

include hμ ht in
/-- A family without values of the degree of the classes has the class zero. -/
theorem eq_zero_of_mem_vertexClasses {v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a} {z : Z}
    (hz : (v, z) ∈ vertexClasses hP t (μ a) h ρ)
    (hv : ∀ B : Finset (Fin N), B.card = j → v B = 0) : z = 0 := by
  obtain ⟨y, hy, rfl⟩ := hz
  have hv' : vertexSum R K P L a j v = 0 := (vertexSum_eq_iff.2 fun B hB =>
    hv B (Nat.cast_inj.1 hB)).trans (map_zero (vertexSum R K P L a j))
  rw [hv'] at hy
  rw [hy.unique hP (isZero_cubeComplex P) hμ (fun j a x => extRestrict_cubeComplex_map ht j a x)
    .zero, map_zero]

variable {F : Module.End K Z} (hF : ∀ y, ρ (extOperator (cubeComplex.obj P) R K
  (cubeComplex.map t) L n y) = F (ρ y))

include hμ ht hF in
/-- Every Koszul cycle has a class. -/
theorem exists_mem_vertexClasses (v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a)
    (hv : ∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a v B = 0) :
    ∃ z ∈ F.maxGenEigenspace (μ a), (v, z) ∈ vertexClasses hP t (μ a) h ρ := by
  obtain ⟨y, hy⟩ := exists_vertexClass hP hμ ht h v hv
  exact ⟨ρ y, map_mem_maxGenEigenspace ρ hF hy.1, y, hy, rfl⟩

variable (hρ : Function.Bijective ρ)

include hμ ht hF hρ in
/-- Every element of the generalised eigenspace is the class of a Koszul cycle. -/
theorem exists_cycle_mem_vertexClasses {z : Z} (hz : z ∈ F.maxGenEigenspace (μ a)) :
    ∃ v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a,
      (∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a v B = 0) ∧
      (v, z) ∈ vertexClasses hP t (μ a) h ρ := by
  let e := LinearEquiv.ofBijective ρ hρ
  have he (z) : e.symm (F z) = extOperator (cubeComplex.obj P) R K (cubeComplex.map t) L n
      (e.symm z) :=
    e.symm_apply_eq.2 ((congrArg F (e.apply_symm_apply z)).symm.trans (hF _).symm)
  obtain ⟨v, hv, hv'⟩ := exists_isCycleClass_vertexSum hP hμ ht h
    (map_mem_maxGenEigenspace e.symm.toLinearMap he hz)
  exact ⟨v, hv, _, hv', e.apply_symm_apply z⟩

include hμ ht hρ in
/-- The Koszul cycles with class zero are the boundaries. -/
theorem zero_mem_vertexClasses_iff {v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a}
    (hv : ∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a v B = 0) :
    (v, 0) ∈ vertexClasses hP t (μ a) h ρ ↔
      ∃ w, ∀ B : Finset (Fin N), B.card = j → vertexDiff R K P L a w B = v B := by
  refine Iff.trans ⟨fun ⟨y, hy, hy'⟩ => ?_, fun hy => ⟨0, hy, map_zero ρ⟩⟩
    (isCycleClass_vertexSum_zero_iff hP hμ ht h hv)
  rwa [(map_eq_zero_iff ρ hρ.1).1 hy'] at hy

include hP hμ ht hF hρ in
/-- The eigenvalues on the classes are scalars of degrees that are not smaller. -/
theorem exists_aeval_eq_zero : ∃ m : ℕ, ∀ z,
    aeval F (∏ i ∈ Finset.range m, (X - C (μ (n + i)))) z = 0 := by
  let := HasDerivedCategory.standard A
  let e := extMaps R K ((cubeComplex.obj P).cycles (0 : ℕ)) L n
  let T := extTower hP (isZero_cubeComplex P) hμ fun j a x => extRestrict_cubeComplex_map ht j a x
  obtain ⟨m, hm⟩ := T.exists_aeval_eq_zero 0 n
  refine ⟨m, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hρ.2 z
  have h₁ := WebsterWilliamson.comp_aeval_eq (LinearMap.ext hF : ρ ∘ₗ _ = F ∘ₗ ρ)
  have h₂ := WebsterWilliamson.comp_aeval_eq (f := extOperator (cubeComplex.obj P) R K
    (cubeComplex.map t) L n) (g := T.op 0 n) (h := e.toLinearMap)
      (LinearMap.ext fun y => extMaps_extPre K _ L n y)
  refine (congr($(h₁ _) y)).symm.trans ((congrArg ρ (e.injective ?_)).trans (map_zero ρ))
  exact congr($(h₂ _) y).trans ((hm _).trans (map_zero e).symm)

end Classes

end StatementNotions.WebsterWilliamson
