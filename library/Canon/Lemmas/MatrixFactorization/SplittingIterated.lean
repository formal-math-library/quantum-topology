/-
The homology of the complex of cohomologies of a split complex of closed factorizations, as an
iterated homology on the product of the modules of the summands.
-/
import Canon.Lemmas.Homology.IteratedTransport
import Canon.Lemmas.MatrixFactorization.SplittingHomology
import Canon.Lemmas.MatrixFactorization.Closed

/-!
# The homology of the cohomologies of a split complex of closed factorizations

Let `X` be a cochain complex of graded factorizations whose potential involves no variable, split
into finitely many summands. Taking the cohomology of every term, in a parity `e` and a degree
`j`, gives a complex of rational vector spaces. Its homology is computed on the product of the
modules of the summands: with `D` the differentials of the summands and `E` the matrix of the
differential of the complex, it is the iterated homology `iterHomology D E P₀ P` at the families
of homogeneous elements concentrated in the summands of one cohomological degree
(`MatrixFactorization.Splitting.nonempty_homology_linearEquiv_iterHomology`).

## Main definitions

* `MatrixFactorization.Splitting.carrierD`, `MatrixFactorization.Splitting.carrierE`: the two
  endomorphisms of the product of the modules of the summands.
* `MatrixFactorization.Splitting.carrierPiece`: the families of homogeneous elements of given
  parity and degree concentrated in the summands of one cohomological degree.
* `MatrixFactorization.Splitting.classes`: the family of the classes of a family of homogeneous
  cocycles.
-/

open CategoryTheory

namespace MatrixFactorization

namespace GradedFactorization

/-- A finite sum of homogeneous elements of the same parity and degree is homogeneous. -/
theorem IsHomogeneous.sum {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {M : GradedFactorization ι n w} {ε : ZMod 2} {j : ℤ} {α : Type} (s : Finset α)
    (x : α → M.carrier) (hx : ∀ a ∈ s, M.IsHomogeneous ε j (x a)) :
    M.IsHomogeneous ε j (∑ a ∈ s, x a) :=
  Finset.sum_induction x (M.IsHomogeneous ε j) (fun _ _ => IsHomogeneous.add)
    (IsHomogeneous.zero M ε j) hx

section closed

variable {ι κ : Type} [IsEmpty κ] {n : ℕ} {f : κ → ι} {hf : Function.Injective f}
  {w : MvPolynomial κ ℚ} {M : GradedFactorization ι n (MvPolynomial.rename f w)}

/-- Equal homogeneous cocycles have the same class. -/
theorem closedClass_congr {ε : ZMod 2} {j : ℤ} {x y : M.carrier} (h : x = y)
    (hx : M.IsHomogeneous ε j x) (hd : M.d x = 0) (hy : M.IsHomogeneous ε j y)
    (hd' : M.d y = 0) :
    (closedClass x hx hd : (M.restrict f hf).cohomology ε j) = closedClass y hy hd' := by
  subst h
  rfl

/-- The class of a finite sum of homogeneous cocycles is the sum of their classes. -/
theorem closedClass_sum {ε : ZMod 2} {j : ℤ} {α : Type} (s : Finset α) (x : α → M.carrier)
    (hx : ∀ a, M.IsHomogeneous ε j (x a)) (hd : ∀ a, M.d (x a) = 0)
    (hs : M.IsHomogeneous ε j (∑ a ∈ s, x a)) (hds : M.d (∑ a ∈ s, x a) = 0) :
    (closedClass (∑ a ∈ s, x a) hs hds : (M.restrict f hf).cohomology ε j)
      = ∑ a ∈ s, closedClass (x a) (hx a) (hd a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((closedClass_eq_zero_iff _ hs hds).2 ⟨0, by rw [map_zero, Finset.sum_empty]⟩).trans
      Finset.sum_empty.symm
  | insert a s ha ih =>
    have hs' : M.IsHomogeneous ε j (∑ a ∈ s, x a) := IsHomogeneous.sum s x fun a _ => hx a
    have hds' : M.d (∑ a ∈ s, x a) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun a _ => hd a
    refine ((closedClass_congr (Finset.sum_insert ha) hs hds ((hx a).add hs')
      (by rw [map_add, hd a, hds', add_zero])).trans
      (closedClass_add _ _ (hx a) hs' (hd a) hds')).trans ?_
    rw [ih hs' hds', Finset.sum_insert ha]

end closed

end GradedFactorization

/-- On a module over a polynomial ring over `ℚ` with a compatible action of `ℚ`, a rational
number acts as the constant polynomial. -/
theorem rat_smul_eq_C_smul {ι : Type} {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [Module ℚ M] [IsScalarTower ℚ (MvPolynomial ι ℚ) M] (q : ℚ) (x : M) :
    q • x = (MvPolynomial.C q : MvPolynomial ι ℚ) • x := by
  rw [← one_smul (MvPolynomial ι ℚ) x, ← smul_assoc, ← smul_assoc, MvPolynomial.smul_eq_C_mul,
    smul_eq_mul]

namespace Splitting

variable {ι κ : Type} [IsEmpty κ] {n : ℕ} {f : κ → ι} {pot : MvPolynomial κ ℚ}
  {X : CochainComplex (GradedFactorization ι n (MvPolynomial.rename f pot)) ℤ}
  {T : Type} [Fintype T] (S : Splitting X T)
  [∀ t, Module ℚ (S.obj t).carrier] [∀ t, IsScalarTower ℚ (MvPolynomial ι ℚ) (S.obj t).carrier]

/-- The differentials of the summands, on the product of their modules. -/
noncomputable def carrierD : (∀ t, (S.obj t).carrier) →ₗ[ℚ] (∀ t, (S.obj t).carrier) :=
  LinearMap.pi fun t => ((S.obj t).d.restrictScalars ℚ) ∘ₗ LinearMap.proj t

/-- The matrix of the differential of the complex, on the product of the modules of the
summands. -/
noncomputable def carrierE : (∀ t, (S.obj t).carrier) →ₗ[ℚ] (∀ t, (S.obj t).carrier) :=
  LinearMap.pi fun t' => ∑ t, ((S.mat t t').1.restrictScalars ℚ) ∘ₗ LinearMap.proj t

/-- The families of elements of the summands that are homogeneous of parity `e` and degree `j`
and vanish outside the summands of cohomological degree `k`. -/
noncomputable def carrierPiece (e : ZMod 2) (j k : ℤ) : Submodule ℚ (∀ t, (S.obj t).carrier) where
  carrier := {v | ∀ t, (S.obj t).IsHomogeneous e j (v t) ∧ (S.deg t ≠ k → v t = 0)}
  add_mem' := fun {v w} hv hw t => ⟨(hv t).1.add (hw t).1, fun ht => by
    rw [Pi.add_apply, (hv t).2 ht, (hw t).2 ht, add_zero]⟩
  zero_mem' := fun t => ⟨GradedFactorization.IsHomogeneous.zero _ e j, fun _ => rfl⟩
  smul_mem' := fun q v hv t => ⟨by
    rw [Pi.smul_apply, rat_smul_eq_C_smul (ι := ι)]
    simpa using (hv t).1.smul (HasDegree.C q), fun ht => by
    rw [Pi.smul_apply, (hv t).2 ht, smul_zero]⟩

omit [IsEmpty κ] in
/-- The coordinates of the image of a family under the differentials of the summands. -/
theorem carrierD_apply (v : ∀ t, (S.obj t).carrier) (t : T) :
    S.carrierD v t = (S.obj t).d (v t) :=
  rfl

omit [IsEmpty κ] in
/-- The coordinates of the image of a family under the matrix of the differential. -/
theorem carrierE_apply (v : ∀ t, (S.obj t).carrier) (t' : T) :
    S.carrierE v t' = ∑ t, (S.mat t t').1 (v t) := by
  simp [carrierE]

omit [IsEmpty κ] in
/-- The matrix of the differential commutes with the differentials of the summands. -/
theorem carrierD_carrierE (v : ∀ t, (S.obj t).carrier) :
    S.carrierD (S.carrierE v) = S.carrierE (S.carrierD v) := by
  funext t'
  rw [carrierD_apply, carrierE_apply, carrierE_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [carrierD_apply]
  exact (LinearMap.congr_fun (S.mat t t').2.2 (v t)).symm

omit [IsEmpty κ] in
/-- The matrix of the differential takes the families of homogeneous cocycles concentrated in
the cohomological degree `k` to such families concentrated in the degree `k + 1`. -/
theorem carrierE_mem (e : ZMod 2) (j : ℤ) {k k' : ℤ} (hk : k' = k + 1)
    {v : ∀ t, (S.obj t).carrier} (hv : v ∈ S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD) :
    S.carrierE v ∈ S.carrierPiece e j k' ⊓ LinearMap.ker S.carrierD := by
  refine ⟨fun t' => ⟨?_, fun ht' => ?_⟩, ?_⟩
  · rw [carrierE_apply]
    refine GradedFactorization.IsHomogeneous.sum _ _ fun t _ => ?_
    simpa using (hv.1 t).1.map (S.mat t t').2.1
  · rw [carrierE_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : S.deg t = k
    · rw [S.mat_eq_zero (by omega), GradedFactorization.zero_val, LinearMap.zero_apply]
    · rw [(hv.1 t).2 ht, map_zero]
  · exact LinearMap.mem_ker.2 (by rw [carrierD_carrierE, LinearMap.mem_ker.1 hv.2, map_zero])

/-- The splitting of the complex of rational vector spaces that the cohomology in the parity `e`
and the degree `j` makes of a split complex of graded factorizations without boundary
variables. -/
noncomputable def cohomologySplitting (hf : Function.Injective f) (e : ZMod 2) (j : ℤ) :
    Splitting (((restrictFunctor f hf n pot ⋙ toHmfAll κ n pot ⋙
      cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) T :=
  S.map (restrictFunctor f hf n pot ⋙ toHmfAll κ n pot ⋙ cohomologyFunctor e j)

omit [IsEmpty κ] [∀ t, Module ℚ (S.obj t).carrier]
  [∀ t, IsScalarTower ℚ (MvPolynomial ι ℚ) (S.obj t).carrier] in
/-- The matrix of the differential of the complex of cohomologies consists of the maps that the
matrix entries of the differential induce on cohomology. -/
theorem cohomologySplitting_mat (hf : Function.Injective f) (e : ZMod 2) (j : ℤ) (t t' : T) :
    (S.cohomologySplitting hf e j).mat t t' = ModuleCat.ofHom
      (GradedFactorization.cohomologyMap (GradedFactorization.restrictMap f hf (S.mat t t')) e j) :=
  Splitting.map_mat _ _ _ _

/-- The family of the classes, in the cohomology of the summands regarded over the polynomial
ring without variables, of a family of homogeneous cocycles of the summands. -/
noncomputable def classes (hf : Function.Injective f) (e : ZMod 2) (j k : ℤ) :
    ↥(S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD) →ₗ[ℚ]
      (∀ t, (S.cohomologySplitting hf e j).obj t) where
  toFun v t := (GradedFactorization.closedClass (v.1 t) (v.2.1 t).1
    (congrFun (LinearMap.mem_ker.1 v.2.2) t) : ((S.obj t).restrict f hf).cohomology e j)
  map_add' _ _ := funext fun _ => GradedFactorization.closedClass_add _ _ _ _ _ _
  map_smul' q v := funext fun t =>
    (GradedFactorization.closedClass_congr (rat_smul_eq_C_smul (ι := ι) q (v.1 t)) _ _ _ _).trans
      (GradedFactorization.closedClass_smul q (v.1 t) (v.2.1 t).1
        (congrFun (LinearMap.mem_ker.1 v.2.2) t))

/-- The family of classes of a family of cocycles vanishes exactly when the family consists of
coboundaries. -/
theorem classes_eq_zero_iff (hf : Function.Injective f) (e : ZMod 2) (j k : ℤ)
    (v : ↥(S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD)) :
    S.classes hf e j k v = 0 ↔ ∃ y, S.carrierD y = v.1 := by
  constructor
  · intro h
    have h' : ∀ t, ∃ y, (S.obj t).d y = v.1 t := fun t =>
      (GradedFactorization.closedClass_eq_zero_iff (f := f) (hf := hf) (v.1 t) (v.2.1 t).1
        (congrFun (LinearMap.mem_ker.1 v.2.2) t)).1 (congrFun h t)
    choose y hy using h'
    exact ⟨y, funext hy⟩
  · rintro ⟨y, hy⟩
    funext t
    exact (GradedFactorization.closedClass_eq_zero_iff (f := f) (hf := hf) (v.1 t) (v.2.1 t).1
      (congrFun (LinearMap.mem_ker.1 v.2.2) t)).2 ⟨y t, congrFun hy t⟩

/-- Two families of cocycles have the same family of classes exactly when they differ by a
family of coboundaries. -/
theorem classes_eq_iff (hf : Function.Injective f) (e : ZMod 2) (j k : ℤ)
    (v v' : ↥(S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD)) :
    S.classes hf e j k v = S.classes hf e j k v' ↔ ∃ y, S.carrierD y = v.1 - v'.1 := by
  rw [← sub_eq_zero, ← map_sub, classes_eq_zero_iff]
  rfl

/-- The class of a family of cocycles vanishes at the summands outside the cohomological
degree `k`. -/
theorem classes_apply_of_ne (hf : Function.Injective f) (e : ZMod 2) (j k : ℤ)
    (v : ↥(S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD)) {t : T} (ht : S.deg t ≠ k) :
    S.classes hf e j k v t = 0 :=
  (GradedFactorization.closedClass_eq_zero_iff (f := f) (hf := hf) (v.1 t) (v.2.1 t).1
    (congrFun (LinearMap.mem_ker.1 v.2.2) t)).2 ⟨0, by rw [map_zero, (v.2.1 t).2 ht]⟩

/-- Every family of cohomology classes of the summands that vanishes outside the cohomological
degree `k` is the family of the classes of a family of homogeneous cocycles concentrated in the
degree `k`. -/
theorem exists_classes_eq (hf : Function.Injective f) (e : ZMod 2) (j k : ℤ)
    (c : ∀ t, (S.cohomologySplitting hf e j).obj t) (hc : ∀ t, S.deg t ≠ k → c t = 0) :
    ∃ v, S.classes hf e j k v = c := by
  classical
  choose x hx hd hxc using fun t =>
    GradedFactorization.exists_closedClass_eq (f := f) (hf := hf)
      (M := S.obj t) (ε := e) (j := j) (c t)
  have hv : (fun t => if S.deg t = k then x t else 0) ∈
      S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD := by
    refine ⟨fun t => ⟨?_, fun ht => if_neg ht⟩, LinearMap.mem_ker.2 (funext fun t => ?_)⟩
    · show (S.obj t).IsHomogeneous e j (if S.deg t = k then x t else 0)
      split_ifs
      · exact hx t
      · exact GradedFactorization.IsHomogeneous.zero _ e j
    · show (S.obj t).d (if S.deg t = k then x t else 0) = 0
      split_ifs
      · exact hd t
      · exact map_zero _
  refine ⟨⟨_, hv⟩, funext fun t => ?_⟩
  by_cases ht : S.deg t = k
  · exact (GradedFactorization.closedClass_congr (x := if S.deg t = k then x t else 0)
      (if_pos ht) (hv.1 t).1 (congrFun (LinearMap.mem_ker.1 hv.2) t) (hx t) (hd t)).trans (hxc t)
  · rw [classes_apply_of_ne S hf e j k _ ht, hc t ht]

/-- The matrix of the differential of the complex of cohomologies takes the classes of a family
of homogeneous cocycles to the classes of its image under the matrix of the differential. -/
theorem total_classes (hf : Function.Injective f) (e : ZMod 2) (j : ℤ) {k k' : ℤ}
    (v : ↥(S.carrierPiece e j k ⊓ LinearMap.ker S.carrierD))
    (hv : S.carrierE v.1 ∈ S.carrierPiece e j k' ⊓ LinearMap.ker S.carrierD) :
    (S.cohomologySplitting hf e j).total (S.classes hf e j k v)
      = S.classes hf e j k' ⟨S.carrierE v.1, hv⟩ := by
  funext t'
  refine (total_apply _ _ _).trans ?_
  have hx : ∀ t, (S.obj t').IsHomogeneous e j ((S.mat t t').1 (v.1 t)) := fun t => by
    simpa using (v.2.1 t).1.map (S.mat t t').2.1
  have hd : ∀ t, (S.obj t').d ((S.mat t t').1 (v.1 t)) = 0 := fun t => by
    rw [← LinearMap.comp_apply, ← (S.mat t t').2.2, LinearMap.comp_apply]
    exact (congrArg _ (congrFun (LinearMap.mem_ker.1 v.2.2) t)).trans (map_zero _)
  have hs : (S.obj t').IsHomogeneous e j (∑ t, (S.mat t t').1 (v.1 t)) := by
    rw [← carrierE_apply]
    exact (hv.1 t').1
  have hds : (S.obj t').d (∑ t, (S.mat t t').1 (v.1 t)) = 0 := by
    rw [← carrierE_apply]
    exact congrFun (LinearMap.mem_ker.1 hv.2) t'
  have h1 : ∀ t, ((S.cohomologySplitting hf e j).mat t t').hom (S.classes hf e j k v t)
      = (GradedFactorization.closedClass ((S.mat t t').1 (v.1 t)) (hx t) (hd t) :
          ((S.obj t').restrict f hf).cohomology e j) := fun t =>
    (congrArg (fun φ : (S.cohomologySplitting hf e j).obj t ⟶
        (S.cohomologySplitting hf e j).obj t' => φ.hom (S.classes hf e j k v t))
      (S.cohomologySplitting_mat hf e j t t')).trans
      (GradedFactorization.cohomologyMap_closedClass (S.mat t t') (v.1 t) (v.2.1 t).1
        (congrFun (LinearMap.mem_ker.1 v.2.2) t))
  exact ((Finset.sum_congr rfl fun t _ => h1 t).trans
    (GradedFactorization.closedClass_sum Finset.univ (fun t => (S.mat t t').1 (v.1 t)) hx hd
      hs hds).symm).trans
    (GradedFactorization.closedClass_congr (S.carrierE_apply v.1 t').symm hs hds (hv.1 t').1
      (congrFun (LinearMap.mem_ker.1 hv.2) t'))

/-- The classes of the cycles of the iterated homology: families of classes concentrated in the
cohomological degree `i` that the matrix of the differential of the complex of cohomologies
kills. -/
noncomputable def cycleClasses (hf : Function.Injective f) (e : ZMod 2) (i j : ℤ) :
    ↥(iterCycles S.carrierD S.carrierE (S.carrierPiece e j i)) →ₗ[ℚ]
      ↥(LinearMap.ker (S.cohomologySplitting hf e j).total ⊓
        (S.cohomologySplitting hf e j).piece i) :=
  LinearMap.codRestrict _
    (S.classes hf e j i ∘ₗ Submodule.inclusion
      (show iterCycles S.carrierD S.carrierE (S.carrierPiece e j i)
        ≤ S.carrierPiece e j i ⊓ LinearMap.ker S.carrierD from inf_le_left))
    (fun v => by
      have hv : v.1 ∈ S.carrierPiece e j i ⊓ LinearMap.ker S.carrierD :=
        (show iterCycles S.carrierD S.carrierE (S.carrierPiece e j i)
          ≤ S.carrierPiece e j i ⊓ LinearMap.ker S.carrierD from inf_le_left) v.2
      refine ⟨LinearMap.mem_ker.2 ?_, fun t ht => S.classes_apply_of_ne hf e j i ⟨v.1, hv⟩ ht⟩
      refine (S.total_classes hf e j ⟨v.1, hv⟩ (S.carrierE_mem e j rfl hv)).trans ?_
      exact (S.classes_eq_zero_iff hf e j (i + 1) _).2 (mem_iterCycles.1 v.2).2.2)

/-- The underlying family of the classes of a cycle of the iterated homology. -/
theorem cycleClasses_coe (hf : Function.Injective f) (e : ZMod 2) (i j : ℤ)
    (v : ↥(iterCycles S.carrierD S.carrierE (S.carrierPiece e j i)))
    (hv : v.1 ∈ S.carrierPiece e j i ⊓ LinearMap.ker S.carrierD) :
    (S.cycleClasses hf e i j v).1 = S.classes hf e j i ⟨v.1, hv⟩ :=
  rfl

/-- Every family of classes concentrated in the cohomological degree `i` that the matrix of the
differential of the complex of cohomologies kills comes from a cycle of the iterated homology. -/
theorem cycleClasses_surjective (hf : Function.Injective f) (e : ZMod 2) (i j : ℤ) :
    Function.Surjective (S.cycleClasses hf e i j) := by
  rintro ⟨c, hc⟩
  obtain ⟨v, hv⟩ := S.exists_classes_eq hf e j i c hc.2
  have hE := S.carrierE_mem e j (k' := i + 1) rfl v.2
  have h0 : S.classes hf e j (i + 1) ⟨S.carrierE v.1, hE⟩ = 0 := by
    rw [← S.total_classes hf e j v hE, hv]
    exact LinearMap.mem_ker.1 hc.1
  refine ⟨⟨v.1, mem_iterCycles.2 ⟨v.2.1, LinearMap.mem_ker.1 v.2.2,
    (S.classes_eq_zero_iff hf e j (i + 1) _).1 h0⟩⟩, Subtype.ext ?_⟩
  exact (S.cycleClasses_coe hf e i j _ v.2).trans hv

/-- The classes of a cycle of the iterated homology are the image, under the matrix of the
differential of the complex of cohomologies, of a family of classes concentrated in the
cohomological degree `i - 1` exactly when the cycle is a boundary of the iterated homology. -/
theorem cycleClasses_mem_map_iff (hf : Function.Injective f) (e : ZMod 2) (i j : ℤ)
    (v : ↥(iterCycles S.carrierD S.carrierE (S.carrierPiece e j i))) :
    (S.cycleClasses hf e i j v).1 ∈
        ((S.cohomologySplitting hf e j).piece (i - 1)).map (S.cohomologySplitting hf e j).total
      ↔ v.1 ∈ iterBoundaries S.carrierD S.carrierE (S.carrierPiece e j (i - 1))
          (S.carrierPiece e j i) := by
  have hv : v.1 ∈ S.carrierPiece e j i ⊓ LinearMap.ker S.carrierD :=
    ⟨(mem_iterCycles.1 v.2).1, LinearMap.mem_ker.2 (mem_iterCycles.1 v.2).2.1⟩
  rw [S.cycleClasses_coe hf e i j v hv]
  constructor
  · rintro ⟨c, hc, hcv⟩
    obtain ⟨w, rfl⟩ := S.exists_classes_eq hf e j (i - 1) c hc
    have hE := S.carrierE_mem e j (k := i - 1) (k' := i) (by omega) w.2
    obtain ⟨y, hy⟩ := (S.classes_eq_iff hf e j i ⟨v.1, hv⟩ ⟨S.carrierE w.1, hE⟩).1
      (hcv.symm.trans (S.total_classes hf e j w hE))
    refine mem_iterBoundaries.2 ⟨y, w.1, ?_, w.2.1, LinearMap.mem_ker.1 w.2.2, ?_⟩
    · rw [hy]
      exact Submodule.sub_mem _ hv.1 hE.1
    · rw [hy]
      exact (sub_add_cancel _ _).symm
  · intro h
    obtain ⟨u, w, -, hw, hDw, hvw⟩ := mem_iterBoundaries.1 h
    have hw' : w ∈ S.carrierPiece e j (i - 1) ⊓ LinearMap.ker S.carrierD :=
      ⟨hw, LinearMap.mem_ker.2 hDw⟩
    have hE := S.carrierE_mem e j (k := i - 1) (k' := i) (by omega) hw'
    refine ⟨S.classes hf e j (i - 1) ⟨w, hw'⟩,
      fun t ht => S.classes_apply_of_ne hf e j (i - 1) ⟨w, hw'⟩ ht, ?_⟩
    refine (S.total_classes hf e j ⟨w, hw'⟩ hE).trans ?_
    refine ((S.classes_eq_iff hf e j i ⟨v.1, hv⟩ ⟨S.carrierE w, hE⟩).2 ⟨u, ?_⟩).symm
    rw [hvw]
    exact (add_sub_cancel_right _ _).symm

/-- The homology of the complex of rational vector spaces obtained from a split complex of
graded factorizations without boundary variables, by the cohomology in the parity `e` and the
degree `j`: the iterated homology, on the product of the modules of the summands, of the
differentials of the summands and the matrix of the differential of the complex. -/
theorem nonempty_homology_linearEquiv_iterHomology (hf : Function.Injective f) (e : ZMod 2)
    (i j : ℤ) :
    Nonempty ((((restrictFunctor f hf n pot ⋙ toHmfAll κ n pot ⋙
        cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj X).homology i ≃ₗ[ℚ]
      iterHomology S.carrierD S.carrierE (S.carrierPiece e j (i - 1)) (S.carrierPiece e j i)) := by
  let h := (Submodule.mkQ ((((S.cohomologySplitting hf e j).piece (i - 1)).map
    (S.cohomologySplitting hf e j).total).comap (LinearMap.ker (S.cohomologySplitting hf e j).total
      ⊓ (S.cohomologySplitting hf e j).piece i).subtype)) ∘ₗ S.cycleClasses hf e i j
  have hsurj : Function.Surjective h :=
    (Submodule.mkQ_surjective _).comp (S.cycleClasses_surjective hf e i j)
  have hker : LinearMap.ker h = (iterBoundaries S.carrierD S.carrierE
      (S.carrierPiece e j (i - 1)) (S.carrierPiece e j i)).submoduleOf
        (iterCycles S.carrierD S.carrierE (S.carrierPiece e j i)) := by
    ext v
    exact (Submodule.Quotient.mk_eq_zero _).trans (S.cycleClasses_mem_map_iff hf e i j v)
  exact ⟨((S.cohomologySplitting hf e j).homologyEquiv i).trans
    ((h.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker))⟩

end Splitting

end MatrixFactorization
