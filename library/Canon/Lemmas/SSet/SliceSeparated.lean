import Canon.Lemmas.SSet.HomSpaceNerveCat
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.Comma
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Simplicial sets in which a map out of a product is determined by its slices

A simplicial set `X` is separated by slices (`SSet.SliceSeparated`) when two maps `P ⊗ Q ⟶ X`
that agree on all slices `{p} ⊗ Q` and `P ⊗ {q}` are equal. The nerve of a category has this
property, and it passes to function complexes, products and comma objects. In such a simplicial
set a mapping space is a point as soon as there is exactly one edge between its two vertices.

Squares with two constant sides at the greater end are also considered: in a nerve, and in a
function complex into a nerve, their other two sides are equal (`SSet.SquareRigid`).

## Main results

* `SSet.sliceSeparated_nerve`, `SSet.SliceSeparated.ihom`, `SSet.SliceSeparated.comma`.
* `SSet.SliceSeparated.trivialFibrations_toUnit_homSpace`: a unique edge gives a point.
* `SSet.squareRigid_nerve`, `SSet.SquareRigid.ihom`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace SSet

/-- Two maps into `X` out of a product that agree on all slices are equal. -/
def SliceSeparated (X : SSet.{u}) : Prop :=
  ∀ ⦃P Q : SSet.{u}⦄ (f g : P ⊗ Q ⟶ X),
    (∀ p : P _⦋0⦌, lift (const p) (𝟙 Q) ≫ f = lift (const p) (𝟙 Q) ≫ g) →
    (∀ q : Q _⦋0⦌, lift (𝟙 P) (const q) ≫ f = lift (𝟙 P) (const q) ≫ g) → f = g

/-- In a square `Δ¹ ⊗ Δ¹ ⟶ X` that is constant on both sides through the vertex `(1, 1)`, the
two sides through `(0, 0)` are equal. -/
def SquareRigid (X : SSet.{u}) : Prop :=
  ∀ (S : Δ[1] ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = const y →
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = const y →
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S =
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ S

variable {X Y : SSet.{u}}

/-- The value of a constant map on an edge is the degenerate edge. -/
theorem const_app_one (x : X _⦋0⦌) (z : Y _⦋1⦌) :
    (const x : Y ⟶ X).app (op ⦋1⦌) z = X.σ 0 x :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op x) (Subsingleton.elim _ _)

/-- The value of a constant map on a vertex. -/
theorem const_app_vertex_zero (x : X _⦋0⦌) (z : Y _⦋0⦌) :
    (const x : Y ⟶ X).app (op ⦋0⦌) z = x := by
  change X.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) x = x
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, X.map_id]
  rfl

/-- Two maps out of `Δ¹` are equal when they agree on its nondegenerate edge. -/
theorem hom_ext_edge {f g : (Δ[1] : SSet.{u}) ⟶ X}
    (h : f.app _ (yonedaEquiv (𝟙 _)) = g.app _ (yonedaEquiv (𝟙 _))) : f = g :=
  SSet.yonedaEquiv.injective (by
    rw [← Category.id_comp f, ← Category.id_comp g, yonedaEquiv_comp, yonedaEquiv_comp]
    exact h)

section Nerve

variable {A : Type u} [SmallCategory A]

/-- A triangle in a nerve is determined by its first and last edges. -/
theorem nerve_two_simplex_ext {σ τ : (nerve A) _⦋2⦌} (h₀ : (nerve A).δ 0 σ = (nerve A).δ 0 τ)
    (h₂ : (nerve A).δ 2 σ = (nerve A).δ 2 τ) : σ = τ := by
  apply (Nerve.strictSegal A).spineInjective
  refine Path.ext' fun i => ?_
  fin_cases i
  · have e : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by
      ext j : 3; fin_cases j <;> rfl
    change (nerve A).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op σ =
      (nerve A).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op τ
    rw [e]
    exact h₂
  · have e : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by
      ext j : 3; fin_cases j <;> rfl
    change (nerve A).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op σ =
      (nerve A).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op τ
    rw [e]
    exact h₀

/-- The nerve of a category is separated by slices. -/
theorem sliceSeparated_nerve : SliceSeparated (nerve A) := by
  intro P Q f g hp hq
  refine nerve_hom_ext_of_edges fun z => ?_
  obtain ⟨a, b⟩ := z
  let σ : (P ⊗ Q : SSet.{u}) _⦋2⦌ := (P.σ 1 a, Q.σ 0 b)
  have d0 : (P ⊗ Q : SSet.{u}).δ 0 σ = (P.σ 0 (P.δ 0 a), b) :=
    Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) a) (δ_comp_σ_self_apply (i := 0) b)
  have d1 : (P ⊗ Q : SSet.{u}).δ 1 σ = (a, b) :=
    Prod.ext (δ_comp_σ_self_apply (i := 1) a) (δ_comp_σ_succ_apply (i := 0) b)
  have d2 : (P ⊗ Q : SSet.{u}).δ 2 σ = (a, Q.σ 0 (Q.δ 1 b)) :=
    Prod.ext (δ_comp_σ_succ_apply (i := 1) a)
      (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) b)
  have key : f.app _ σ = g.app _ σ := by
    refine nerve_two_simplex_ext ?_ ?_
    · rw [← δ_naturality_apply, ← δ_naturality_apply, d0, ← const_app_one (Y := Q) (P.δ 0 a) b]
      exact congrArg (fun k => k.app (op ⦋1⦌) b) (hp (P.δ 0 a))
    · rw [← δ_naturality_apply, ← δ_naturality_apply, d2, ← const_app_one (Y := P) (Q.δ 1 b) a]
      exact congrArg (fun k => k.app (op ⦋1⦌) a) (hq (Q.δ 1 b))
  have := congrArg ((nerve A).δ 1) key
  rwa [← δ_naturality_apply, ← δ_naturality_apply, d1] at this

/-- A triangle in a nerve with degenerate last edge has equal first and long edges. -/
theorem nerve_δ_one_eq_δ_two {σ : (nerve A) _⦋2⦌} {y : (nerve A) _⦋0⦌}
    (h : (nerve A).δ 0 σ = (nerve A).σ 0 y) : (nerve A).δ 1 σ = (nerve A).δ 2 σ := by
  have hy : (nerve A).δ 0 ((nerve A).δ 2 σ) = y := by
    rw [show (nerve A).δ 0 ((nerve A).δ 2 σ) = (nerve A).δ 1 ((nerve A).δ 0 σ) from
      δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ, h]
    exact δ_comp_σ_succ_apply (i := 0) y
  have e : σ = (nerve A).σ 1 ((nerve A).δ 2 σ) := by
    refine nerve_two_simplex_ext ?_ (δ_comp_σ_succ_apply (i := 1) _).symm
    rw [h, ← hy]
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) _).symm
  exact (congrArg ((nerve A).δ 1) e).trans (δ_comp_σ_self_apply (i := 1) _)

/-- Squares in the nerve of a category are rigid. -/
theorem squareRigid_nerve : SquareRigid (nerve A) := by
  intro S y h1 h2
  refine hom_ext_edge ?_
  set ι : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 _)
  have hι0 : (Δ[1] : SSet.{u}).δ 0 ι = stdSimplex.obj₀Equiv.symm 1 :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have hι1 : (Δ[1] : SSet.{u}).δ 1 ι = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  let v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋1⦌ :=
    (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)
  have hv (i : Fin 2) : v i = (const (stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]).app _ ι :=
    (const_app_one _ _).symm
  let a : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := ((Δ[1] : SSet.{u}).σ 0 ι, (Δ[1] : SSet.{u}).σ 1 ι)
  let b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := ((Δ[1] : SSet.{u}).σ 1 ι, (Δ[1] : SSet.{u}).σ 0 ι)
  have a0 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 a = (ι, v 1) := Prod.ext
    (δ_comp_σ_self_apply (i := 0) ι) ((δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) ι).trans
      (congrArg _ hι0))
  have b0 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 b = (v 1, ι) := Prod.ext
    ((δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) ι).trans (congrArg _ hι0))
    (δ_comp_σ_self_apply (i := 0) ι)
  have a1 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 a = (ι, ι) := Prod.ext
    (δ_comp_σ_succ_apply (i := 0) ι) (δ_comp_σ_self_apply (i := 1) ι)
  have b1 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 b = (ι, ι) := Prod.ext
    (δ_comp_σ_self_apply (i := 1) ι) (δ_comp_σ_succ_apply (i := 0) ι)
  have a2 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 2 a = (v 0, ι) := Prod.ext
    ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι).trans (congrArg _ hι1))
    (δ_comp_σ_succ_apply (i := 1) ι)
  have b2 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 2 b = (ι, v 0) := Prod.ext
    (δ_comp_σ_succ_apply (i := 1) ι)
    ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι).trans (congrArg _ hι1))
  have ca : (nerve A).δ 0 (S.app _ a) = (nerve A).σ 0 y := by
    rw [← δ_naturality_apply, a0, hv, ← const_app_one (Y := Δ[1]) y ι]
    exact congrArg (fun k => k.app (op ⦋1⦌) ι) h2
  have cb : (nerve A).δ 0 (S.app _ b) = (nerve A).σ 0 y := by
    rw [← δ_naturality_apply, b0, hv, ← const_app_one (Y := Δ[1]) y ι]
    exact congrArg (fun k => k.app (op ⦋1⦌) ι) h1
  change S.app _ ((const _ : Δ[1] ⟶ Δ[1]).app _ ι, ι) = S.app _ (ι, (const _ : Δ[1] ⟶ Δ[1]).app _ ι)
  rw [← hv, ← a2, ← b2, δ_naturality_apply, δ_naturality_apply, ← nerve_δ_one_eq_δ_two ca,
    ← nerve_δ_one_eq_δ_two cb, ← δ_naturality_apply, ← δ_naturality_apply, a1, b1]

/-- A triangle in a nerve with degenerate first edge has equal last and long edges. -/
theorem nerve_δ_one_eq_δ_zero {σ : (nerve A) _⦋2⦌} {x : (nerve A) _⦋0⦌}
    (h : (nerve A).δ 2 σ = (nerve A).σ 0 x) : (nerve A).δ 1 σ = (nerve A).δ 0 σ := by
  have hx : (nerve A).δ 1 ((nerve A).δ 0 σ) = x := by
    rw [show (nerve A).δ 1 ((nerve A).δ 0 σ) = (nerve A).δ 0 ((nerve A).δ 2 σ) from
      (δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm, h]
    exact δ_comp_σ_self_apply (i := 0) x
  have e : σ = (nerve A).σ 0 ((nerve A).δ 0 σ) := by
    refine nerve_two_simplex_ext (δ_comp_σ_self_apply (i := 0) _).symm ?_
    rw [h, ← hx]
    exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).symm
  exact (congrArg ((nerve A).δ 1) e).trans (δ_comp_σ_succ_apply (i := 0) _)

/-- A square in a nerve that is constant over both ends of the first coordinate has equal
remaining sides. -/
theorem nerve_slices_eq (S : Δ[1] ⊗ Δ[1] ⟶ nerve A) (x y : (nerve A) _⦋0⦌)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = const x)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = const y) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ S =
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ S := by
  refine hom_ext_edge ?_
  set ι : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 _)
  have hι0 : (Δ[1] : SSet.{u}).δ 0 ι = stdSimplex.obj₀Equiv.symm 1 :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have hι1 : (Δ[1] : SSet.{u}).δ 1 ι = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  let v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋1⦌ :=
    (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)
  have hv (i : Fin 2) : v i = (const (stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]).app _ ι :=
    (const_app_one _ _).symm
  let a : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := ((Δ[1] : SSet.{u}).σ 0 ι, (Δ[1] : SSet.{u}).σ 1 ι)
  let b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := ((Δ[1] : SSet.{u}).σ 1 ι, (Δ[1] : SSet.{u}).σ 0 ι)
  have a0 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 a = (ι, v 1) := Prod.ext
    (δ_comp_σ_self_apply (i := 0) ι) ((δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) ι).trans
      (congrArg _ hι0))
  have b0 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 b = (v 1, ι) := Prod.ext
    ((δ_comp_σ_of_le_apply (i := 0) (j := 0) (le_refl _) ι).trans (congrArg _ hι0))
    (δ_comp_σ_self_apply (i := 0) ι)
  have a1 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 a = (ι, ι) := Prod.ext
    (δ_comp_σ_succ_apply (i := 0) ι) (δ_comp_σ_self_apply (i := 1) ι)
  have b1 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 b = (ι, ι) := Prod.ext
    (δ_comp_σ_self_apply (i := 1) ι) (δ_comp_σ_succ_apply (i := 0) ι)
  have a2 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 2 a = (v 0, ι) := Prod.ext
    ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι).trans (congrArg _ hι1))
    (δ_comp_σ_succ_apply (i := 1) ι)
  have b2 : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 2 b = (ι, v 0) := Prod.ext
    (δ_comp_σ_succ_apply (i := 1) ι)
    ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι).trans (congrArg _ hι1))
  have ca : (nerve A).δ 2 (S.app _ a) = (nerve A).σ 0 x := by
    rw [← δ_naturality_apply, a2, hv, ← const_app_one (Y := Δ[1]) x ι]
    exact congrArg (fun k => k.app (op ⦋1⦌) ι) h0
  have cb : (nerve A).δ 0 (S.app _ b) = (nerve A).σ 0 y := by
    rw [← δ_naturality_apply, b0, hv, ← const_app_one (Y := Δ[1]) y ι]
    exact congrArg (fun k => k.app (op ⦋1⦌) ι) h1
  change S.app _ (ι, (const _ : Δ[1] ⟶ Δ[1]).app _ ι) = S.app _ (ι, (const _ : Δ[1] ⟶ Δ[1]).app _ ι)
  rw [← hv, ← hv, ← b2, ← a0, δ_naturality_apply, δ_naturality_apply, ← nerve_δ_one_eq_δ_zero ca,
    ← nerve_δ_one_eq_δ_two cb, ← δ_naturality_apply, ← δ_naturality_apply, a1, b1]

/-- When the mapping space between two vertices is contractible, two edges between them have the
same image in the nerve of a category. -/
theorem comp_eq_of_trivialFibrations_toUnit_homSpace {X : SSet.{u}} {w v : X _⦋0⦌}
    (h : trivialFibrations (toUnit (homSpace X w v))) (π : X ⟶ nerve A) (e e' : Δ[1] ⟶ X)
    (e0 : e.app _ (stdSimplex.obj₀Equiv.symm 0) = w)
    (e1 : e.app _ (stdSimplex.obj₀Equiv.symm 1) = v)
    (e0' : e'.app _ (stdSimplex.obj₀Equiv.symm 0) = w)
    (e1' : e'.app _ (stdSimplex.obj₀Equiv.symm 1) = v) : e ≫ π = e' ≫ π := by
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (fst _ Δ[0] ≫ e)
    (by rw [lift_fst_assoc, const_comp, e0]) (by rw [lift_fst_assoc, const_comp, e1])
  obtain ⟨k', hk'⟩ := exists_homSpaceCylinder_eq (fst _ Δ[0] ≫ e')
    (by rw [lift_fst_assoc, const_comp, e0']) (by rw [lift_fst_assoc, const_comp, e1'])
  obtain ⟨p⟩ := nonempty_edge_of_trivialFibrations_toUnit h (yonedaEquiv k) (yonedaEquiv k')
  set d := yonedaEquiv.symm p.edge
  have hd (i : Fin 2) (j : (Δ[0] : SSet.{u}) ⟶ homSpace X w v) (f : Δ[1] ⟶ X)
      (hv : d.app _ (stdSimplex.obj₀Equiv.symm i) = yonedaEquiv j)
      (hj : homSpaceCylinder j = fst _ _ ≫ f) :
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ homSpaceCylinder d ≫ π = f ≫ π := by
    have hl : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
          Δ[1] ◁ (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) := by
      rw [lift_whiskerLeft, comp_const]
    have hj' : (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ d = j := by
      rw [const_comp, hv, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hl, Category.assoc, ← Category.assoc (Δ[1] ◁ _), ← homSpaceCylinder_comp, hj', hj,
      Category.assoc, lift_fst_assoc, Category.id_comp]
  rw [← hd 0 k e (Edge.yonedaEquiv_symm_app_zero p) hk,
    ← hd 1 k' e' (Edge.yonedaEquiv_symm_app_one p) hk']
  refine nerve_slices_eq _ (π.app _ w) (π.app _ v) ?_ ?_
  · rw [← Category.assoc, lift_const_zero_homSpaceCylinder, const_comp]
  · rw [← Category.assoc, lift_const_one_homSpaceCylinder, const_comp]

end Nerve

/-- A slice of an uncurried map is the composite with an evaluation. -/
theorem lift_const_uncurry_eq {K Z : SSet.{u}} (k : K _⦋0⦌) (f : Z ⟶ (ihom K).obj X) :
    lift (const k) (𝟙 Z) ≫ uncurry f = f ≫ evalAt X k := by
  rw [uncurry_eq, evalAt, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The slice at a vertex of a map out of a product, evaluated at a vertex. -/
theorem app_lift_const {P Q : SSet.{u}} (f : P ⊗ Q ⟶ X) (p : P _⦋0⦌) (q : Q _⦋0⦌) :
    (lift (const p) (𝟙 Q) ≫ f).app _ q = f.app _ (p, q) :=
  congrArg (fun t => f.app (op ⦋0⦌) (t, q)) (const_app_vertex_zero p q)

/-- The slice at a vertex of the second factor of a map out of a product, at a vertex. -/
theorem app_const_lift {P Q : SSet.{u}} (f : P ⊗ Q ⟶ X) (p : P _⦋0⦌) (q : Q _⦋0⦌) :
    (lift (𝟙 P) (const q) ≫ f).app _ p = f.app _ (p, q) :=
  congrArg (fun t => f.app (op ⦋0⦌) (p, t)) (const_app_vertex_zero q p)

/-- A simplicial set with only one map into it from each simplicial set is separated by slices. -/
theorem SliceSeparated.of_isTerminal (h : IsTerminal X) : SliceSeparated X :=
  fun _ _ _ _ _ _ => h.hom_ext _ _

/-- Function complexes into a simplicial set separated by slices are separated by slices. -/
theorem SliceSeparated.ihom (h : SliceSeparated X) (K : SSet.{u}) :
    SliceSeparated ((ihom K).obj X) := by
  intro P Q f g hp hq
  refine uncurry_injective (h _ _ (fun k => ?_) fun z => ?_)
  · rw [lift_const_uncurry_eq, lift_const_uncurry_eq]
    exact h _ _ (fun p => by rw [reassoc_of% hp p]) (fun q => by rw [reassoc_of% hq q])
  · have e : ∀ f : P ⊗ Q ⟶ (CategoryTheory.ihom K).obj X, lift (𝟙 K) (const z) ≫ uncurry f =
        lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (const (f.app _ z)) := by
      intro f
      rw [← const_comp z f, uncurry_natural_left, lift_whiskerLeft_assoc, comp_const]
    rw [e, e]
    refine congrArg (fun t => lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (const t)) ?_
    obtain ⟨p, q⟩ := z
    rw [← app_lift_const f, ← app_lift_const g, hp p]

/-- A product of two simplicial sets separated by slices is separated by slices. -/
theorem SliceSeparated.tensor (hX : SliceSeparated X) (hY : SliceSeparated Y) :
    SliceSeparated (X ⊗ Y) := by
  intro P Q f g hp hq
  refine CartesianMonoidalCategory.hom_ext _ _
    (hX _ _ (fun p => by rw [reassoc_of% hp p]) (fun q => by rw [reassoc_of% hq q]))
    (hY _ _ (fun p => by rw [reassoc_of% hp p]) (fun q => by rw [reassoc_of% hq q]))

/-- A comma object of simplicial sets separated by slices is separated by slices. -/
theorem SliceSeparated.comma {E F B : SSet.{u}} (hE : SliceSeparated E) (hF : SliceSeparated F)
    (hB : SliceSeparated B) (p : E ⟶ B) (q : F ⟶ B) : SliceSeparated (comma p q) := by
  intro P Q f g hp hq
  refine pullback.hom_ext ?_ ?_
  · exact hB.ihom Δ[1] _ _ (fun a => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ comma.toArrow p q) (hp a)).trans (Category.assoc _ _ _)))
      (fun b => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ comma.toArrow p q) (hq b)).trans (Category.assoc _ _ _)))
  · exact hE.tensor hF _ _ (fun a => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ comma.toProd p q) (hp a)).trans (Category.assoc _ _ _)))
      (fun b => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ comma.toProd p q) (hq b)).trans (Category.assoc _ _ _)))

/-- Function complexes into a rigid simplicial set separated by slices are rigid. -/
theorem SquareRigid.ihom (hX : SquareRigid X) (h : SliceSeparated X) (K : SSet.{u}) :
    SquareRigid ((ihom K).obj X) := by
  intro S y h1 h2
  refine uncurry_injective (h _ _ (fun k => ?_) fun t => ?_)
  · rw [lift_const_uncurry_eq, lift_const_uncurry_eq, Category.assoc, Category.assoc]
    refine hX _ ((evalAt X k).app _ y) ?_ ?_
    · rw [reassoc_of% h1, const_comp]
    · rw [reassoc_of% h2, const_comp]
  · have e : ∀ f : Δ[1] ⟶ (CategoryTheory.ihom K).obj X, lift (𝟙 K) (const t) ≫ uncurry f =
        lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (const (f.app _ t)) := by
      intro f
      rw [← const_comp t f, uncurry_natural_left, lift_whiskerLeft_assoc, comp_const]
    rw [e, e]
    refine congrArg (fun z => lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (const z)) ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have c1 := congrArg (fun k => k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
    have c2 := congrArg (fun k => k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h2
    simp only [app_lift_const, app_const_lift, const_app_vertex_zero] at c1 c2
    rw [app_lift_const, app_const_lift]
    fin_cases i
    · rfl
    · exact c2.trans c1.symm

/-- In a simplicial set separated by slices the mapping space between two vertices joined by
exactly one edge is a point. -/
theorem SliceSeparated.trivialFibrations_toUnit_homSpace (hX : SliceSeparated X) {w v : X _⦋0⦌}
    (e : Δ[1] ⟶ X) (h0 : e.app _ (stdSimplex.obj₀Equiv.symm 0) = w)
    (h1 : e.app _ (stdSimplex.obj₀Equiv.symm 1) = v)
    (huniq : ∀ e' : Δ[1] ⟶ X, e'.app _ (stdSimplex.obj₀Equiv.symm 0) = w →
      e'.app _ (stdSimplex.obj₀Equiv.symm 1) = v → e' = e) :
    trivialFibrations (toUnit (homSpace X w v)) := by
  have hc : ∀ (Z : SSet.{u}) (k : Z ⟶ homSpace X w v), homSpaceCylinder k = fst _ Z ≫ e := by
    intro Z k
    refine hX _ _ (fun t => ?_) fun z => ?_
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rw [lift_fst_assoc, const_comp]
      fin_cases i
      · exact (lift_const_zero_homSpaceCylinder k).trans (congrArg const h0.symm)
      · exact (lift_const_one_homSpaceCylinder k).trans (congrArg const h1.symm)
    · rw [lift_fst_assoc, Category.id_comp]
      have hv (i : Fin 2) : (lift (𝟙 _) (const z) ≫ homSpaceCylinder k).app _
          (stdSimplex.obj₀Equiv.symm i) = if i = 0 then w else v :=
        (app_const_lift _ _ _).trans (homSpaceCylinder_app_vertex k i z)
      exact huniq _ (hv 0) (hv 1)
  have ht : IsTerminal (homSpace X w v) := IsTerminal.ofUniqueHom
    (fun Z => (exists_homSpaceCylinder_eq (fst _ Z ≫ e)
      (by rw [lift_fst_assoc, const_comp, h0]) (by rw [lift_fst_assoc, const_comp, h1])).choose)
    fun Z k => homSpaceCylinder_injective ((hc Z k).trans (hc Z _).symm)
  have := isIso_of_isTerminal ht isTerminalTensorUnit (toUnit _)
  exact MorphismProperty.rlp_of_isIso _ _

end SSet

end
