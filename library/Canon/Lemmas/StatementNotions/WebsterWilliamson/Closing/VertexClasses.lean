import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CycleMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeHomology

/-!
# The classes of the Koszul cycles of a cube

Let `P` be a cube in an abelian category whose complex is exact in positive degrees, and let an
endomorphism of `P` act on the extension groups of degree `a` of every vertex by the scalar `μ a`.
The families of extension classes of the vertices have a Koszul differential, and its homology is
the generalised eigenspace of `μ a` on the extension groups of the cycles of degree zero. Exact
functors, maps of cubes and products with classes respect the classes of the Koszul cycles.

## Main definitions

* `StatementNotions.WebsterWilliamson.vertexDiff`: the Koszul differential.
* `StatementNotions.WebsterWilliamson.vertexSum`: a family of classes of the vertices as a class of a
  term of the complex.
* `StatementNotions.WebsterWilliamson.vertexMap`: a map from the vertices of a cube to the values of a
  functor on another one.

## Main results

* `StatementNotions.WebsterWilliamson.exists_vertexClass`: every Koszul cycle has a class.
* `StatementNotions.WebsterWilliamson.exists_isCycleClass_vertexSum`: every element of the eigenspace
  is the class of a Koszul cycle.
* `StatementNotions.WebsterWilliamson.isCycleClass_vertexSum_zero_iff`: the boundaries are the cycles
  with class zero.
* `StatementNotions.WebsterWilliamson.IsCycleClass.pull_vertexSum`: naturality.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge

section Vertices

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A] {N : ℕ}
  (P : Finset (Fin N) ⥤ A) {c : ℤ}

/-- A vertex as part of the complex of a cube. -/
def vertexIn {B : Finset (Fin N)} (hB : (B.card : ℤ) = c) : P.obj B ⟶ (cubeComplex.obj P).X c :=
  biproduct.ι (fun B : Layer N c => P.obj B.1) ⟨B, hB⟩

/-- The complex of a cube on one of the vertices. -/
def vertexOut {B : Finset (Fin N)} (hB : (B.card : ℤ) = c) : (cubeComplex.obj P).X c ⟶ P.obj B :=
  biproduct.π (fun B : Layer N c => P.obj B.1) ⟨B, hB⟩

theorem vertexIn_vertexOut {B : Finset (Fin N)} (hB : (B.card : ℤ) = c) :
    vertexIn P hB ≫ vertexOut P hB = 𝟙 _ :=
  biproduct.ι_π_self _ _

theorem vertexIn_vertexOut_ne {B B' : Layer N c} (h : B ≠ B') :
    vertexIn P B.2 ≫ vertexOut P B'.2 = 0 :=
  biproduct.ι_π_ne _ h

theorem sum_vertexOut_vertexIn : ∑ B : Layer N c, vertexOut P B.2 ≫ vertexIn P B.2 = 𝟙 _ :=
  biproduct.total

theorem vertexIn_d {c' : ℤ} (h : c + 1 = c') {B : Finset (Fin N)} (hB : (B.card : ℤ) = c) :
    vertexIn P hB ≫ (cubeComplex.obj P).d c c' = ∑ s, if hs : s ∉ B then
      edgeSign s B • P.map (homOfLE (Finset.subset_insert s B)) ≫
        vertexIn P (h ▸ card_insert_layer ⟨B, hB⟩ hs) else 0 := by
  refine (congrArg (· ≫ cubeD P c c') (toLayer_le_refl P ⟨B, hB⟩).symm).trans ?_
  exact toLayer_cubeD P le_rfl hB h

theorem vertexIn_map {Q : Finset (Fin N) ⥤ A} (α : P ⟶ Q) {B : Finset (Fin N)}
    (hB : (B.card : ℤ) = c) :
    vertexIn P hB ≫ (cubeComplex.map α).f c = α.app B ≫ vertexIn Q hB :=
  biproduct.ι_map (fun B : Layer N c => α.app B.1) ⟨B, hB⟩

theorem map_vertexOut {Q : Finset (Fin N) ⥤ A} (α : P ⟶ Q) {B : Finset (Fin N)}
    (hB : (B.card : ℤ) = c) :
    (cubeComplex.map α).f c ≫ vertexOut Q hB = vertexOut P hB ≫ α.app B :=
  biproduct.map_π (fun B : Layer N c => α.app B.1) ⟨B, hB⟩

end Vertices

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] {K : Type} [CommRing K] [Algebra R K]

section Maps

variable {X Y Z : A} {n : ℕ}

variable (R K) in
/-- The restriction of classes along a map. -/
def extRestrict (f : X ⟶ Y) (Z : A) (n : ℕ) : K ⊗[R] Ext Y Z n →ₗ[K] K ⊗[R] Ext X Z n :=
  extPre R K (Ext.mk₀ f) Z (zero_add n)

theorem extRestrict_comp (f : X ⟶ Y) {W : A} (g : Y ⟶ Z) (x : K ⊗[R] Ext Z W n) :
    extRestrict R K (f ≫ g) W n x = extRestrict R K f W n (extRestrict R K g W n x) := by
  rw [extRestrict, ← Ext.mk₀_comp_mk₀]
  exact (extPre_extPre _ _ _ _ _ _ _).symm

theorem extRestrict_id (x : K ⊗[R] Ext X Z n) : extRestrict R K (𝟙 X) Z n x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul c x => exact congrArg (c ⊗ₜ ·) (Ext.mk₀_id_comp x)

/-- The restriction of a class, as an additive map. -/
def extRestrictHom (x : K ⊗[R] Ext Y Z n) : (X ⟶ Y) →+ K ⊗[R] Ext X Z n where
  toFun f := extRestrict R K f Z n x
  map_zero' := by
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul c x =>
      refine (congrArg (c ⊗ₜ ·) ?_).trans (tmul_zero _ _)
      change (Ext.mk₀ 0).comp x (zero_add n) = 0
      simp
  map_add' f g := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, add_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_add_add_comm]
    | tmul c x =>
      refine (congrArg (c ⊗ₜ ·) ?_).trans (tmul_add _ _ _)
      change (Ext.mk₀ (f + g)).comp x (zero_add n) = _
      rw [Ext.mk₀_add, Ext.add_comp]
      rfl

theorem extRestrict_zero (x : K ⊗[R] Ext Y Z n) : extRestrict R K (0 : X ⟶ Y) Z n x = 0 :=
  map_zero (extRestrictHom x)

theorem extRestrict_zsmul (m : ℤ) (f : X ⟶ Y) (x : K ⊗[R] Ext Y Z n) :
    extRestrict R K (m • f) Z n x = m • extRestrict R K f Z n x :=
  map_zsmul (extRestrictHom x) m f

theorem extRestrict_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : K ⊗[R] Ext Y Z n) :
    extRestrict R K (∑ i ∈ s, f i) Z n x = ∑ i ∈ s, extRestrict R K (f i) Z n x :=
  map_sum (extRestrictHom x) f s

end Maps

section Cube

variable [HasFiniteBiproducts A] {N : ℕ} (P : Finset (Fin N) ⥤ A) (L : A) (a : ℕ)

variable (R K) in
/-- The Koszul differential on the families of classes of the vertices of a cube. -/
def vertexDiff : Module.End K (∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a) :=
  LinearMap.pi fun B => ∑ s ∈ Bᶜ, edgeSign s B •
    extRestrict R K (P.map (homOfLE (Finset.subset_insert s B))) L a ∘ₗ LinearMap.proj (insert s B)

variable (R K) in
/-- The class of a term of the complex of a cube that is given by classes of the vertices. -/
def vertexSum (c : ℤ) : (∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a) →ₗ[K]
    K ⊗[R] Ext ((cubeComplex.obj P).X c) L a :=
  ∑ B : Layer N c, extRestrict R K (vertexOut P B.2) L a ∘ₗ LinearMap.proj B.1

variable {P L a} {c : ℤ}

theorem extRestrict_vertexSum (x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a)
    {B : Finset (Fin N)} (hB : (B.card : ℤ) = c) :
    extRestrict R K (vertexIn P hB) L a (vertexSum R K P L a c x) = x B := by
  classical
  rw [vertexSum, LinearMap.sum_apply, map_sum]
  refine (Finset.sum_eq_single_of_mem (⟨B, hB⟩ : Layer N c) (Finset.mem_univ _)
    fun B' _ h => ?_).trans ?_
  · refine (extRestrict_comp _ _ _).symm.trans ?_
    rw [vertexIn_vertexOut_ne P h.symm, extRestrict_zero]
  · refine (extRestrict_comp _ _ _).symm.trans ?_
    rw [vertexIn_vertexOut, extRestrict_id]
    rfl

theorem vertexSum_restrict (x : K ⊗[R] Ext ((cubeComplex.obj P).X c) L a) :
    ∑ B : Layer N c, extRestrict R K (vertexOut P B.2) L a
      (extRestrict R K (vertexIn P B.2) L a x) = x := by
  refine (Finset.sum_congr rfl fun B _ => (extRestrict_comp _ _ x).symm).trans ?_
  rw [← extRestrict_sum, sum_vertexOut_vertexIn, extRestrict_id]

theorem vertex_ext {x y : K ⊗[R] Ext ((cubeComplex.obj P).X c) L a}
    (h : ∀ (B : Finset (Fin N)) (hB : (B.card : ℤ) = c),
      extRestrict R K (vertexIn P hB) L a x = extRestrict R K (vertexIn P hB) L a y) : x = y := by
  rw [← vertexSum_restrict x, ← vertexSum_restrict y]
  exact Finset.sum_congr rfl fun B _ => congrArg _ (h B.1 B.2)

theorem vertexSum_eq_iff {x y : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a} :
    vertexSum R K P L a c x = vertexSum R K P L a c y ↔
      ∀ B : Finset (Fin N), (B.card : ℤ) = c → x B = y B := by
  refine ⟨fun h B hB => ?_, fun h => vertex_ext fun B hB => ?_⟩
  · rw [← extRestrict_vertexSum x hB, h, extRestrict_vertexSum]
  · rw [extRestrict_vertexSum, extRestrict_vertexSum, h B hB]

theorem surjective_vertexSum : Function.Surjective (vertexSum R K P L a c) := by
  intro x
  refine ⟨fun B => if hB : (B.card : ℤ) = c then extRestrict R K (vertexIn P hB) L a x else 0,
    vertex_ext fun B hB => ?_⟩
  rw [extRestrict_vertexSum, dif_pos hB]

/-- The differential of the complex gives the Koszul differential. -/
theorem extRestrict_d_vertexSum {c' : ℤ} (h : c + 1 = c')
    (x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a) :
    extRestrict R K ((cubeComplex.obj P).d c c') L a (vertexSum R K P L a c' x) =
      vertexSum R K P L a c (vertexDiff R K P L a x) := by
  refine vertex_ext fun B hB => ?_
  rw [extRestrict_vertexSum, ← extRestrict_comp, vertexIn_d P h, extRestrict_sum, vertexDiff,
    LinearMap.pi_apply, LinearMap.sum_apply]
  refine (Finset.sum_subset (Finset.subset_univ Bᶜ) fun s _ hs => ?_).symm.trans
    (Finset.sum_congr rfl fun s hs => ?_)
  · rw [dif_neg (by simpa using hs), extRestrict_zero]
  · have hs := Finset.mem_compl.1 hs
    rw [dif_pos hs, extRestrict_zsmul, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, extRestrict_comp, extRestrict_vertexSum]

end Cube

section Functor

variable [HasFiniteBiproducts A] {N : ℕ} {P : Finset (Fin N) ⥤ A} {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasFiniteBiproducts B] (F : A ⥤ B) [F.Additive] {Q : Finset (Fin N) ⥤ B}
  (φ : Q ⟶ P ⋙ F)

/-- A map of the vertices of a cube to the values of an exact functor, as a map of complexes. -/
def vertexMap : cubeComplex.obj Q ⟶ (F.mapHomologicalComplex _).obj (cubeComplex.obj P) :=
  cubeComplex.map φ ≫ (mapCubeComplexIso F P).hom

omit [HasExt.{w} A] in
theorem vertexMap_vertexOut {c : ℤ} {S : Finset (Fin N)} (hS : (S.card : ℤ) = c) :
    (vertexMap F φ).f c ≫ F.map (vertexOut P hS) = vertexOut Q hS ≫ φ.app S := by
  have h₁ : (mapLayerIso F P c).hom ≫ F.map (vertexOut P hS) = vertexOut (P ⋙ F) hS :=
    (Iso.inv_comp_eq _).2 (biproduct.lift_π (fun S : Layer N c => F.map (biproduct.π
      (fun S : Layer N c => P.obj S.1) S)) ⟨S, hS⟩).symm
  refine (Category.assoc _ _ _).trans ((congrArg _ h₁).trans ?_)
  exact biproduct.map_π (fun S : Layer N c => φ.app S.1) ⟨S, hS⟩

omit [HasExt.{w} A] [HasFiniteBiproducts B] in
theorem vertexOut_ext {c : ℤ} {X : B} {f g : X ⟶ F.obj ((cubeComplex.obj P).X c)}
    (h : ∀ (S : Finset (Fin N)) (hS : (S.card : ℤ) = c),
      f ≫ F.map (vertexOut P hS) = g ≫ F.map (vertexOut P hS)) : f = g := by
  have key (f : X ⟶ F.obj ((cubeComplex.obj P).X c)) : f = ∑ S : Layer N c,
      (f ≫ F.map (vertexOut P S.2)) ≫ F.map (vertexIn P S.2) := by
    simp_rw [Category.assoc, ← F.map_comp, ← Preadditive.comp_sum, ← F.map_sum,
      sum_vertexOut_vertexIn, F.map_id, Category.comp_id]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun S _ => congrArg (· ≫ _) (h S.1 S.2)

omit [HasExt.{w} A] in
theorem cubeComplex_map_vertexMap {t : P ⟶ P} {s : Q ⟶ Q}
    (h : s ≫ φ = φ ≫ Functor.whiskerRight t F) : cubeComplex.map s ≫ vertexMap F φ =
      vertexMap F φ ≫ (F.mapHomologicalComplex _).map (cubeComplex.map t) := by
  refine HomologicalComplex.hom_ext _ _ fun c => vertexOut_ext F fun S hS => ?_
  have h₁ : ((cubeComplex.map s).f c ≫ (vertexMap F φ).f c) ≫ F.map (vertexOut P hS) =
      vertexOut Q hS ≫ s.app S ≫ φ.app S := by
    refine (Category.assoc _ _ _).trans ((congrArg _ (vertexMap_vertexOut F φ hS)).trans ?_)
    rw [← Category.assoc, map_vertexOut, Category.assoc]
  have h₂ : ((vertexMap F φ).f c ≫ F.map ((cubeComplex.map t).f c)) ≫ F.map (vertexOut P hS) =
      vertexOut Q hS ≫ φ.app S ≫ F.map (t.app S) := by
    have h₃ : F.map ((cubeComplex.map t).f c) ≫ F.map (vertexOut P hS) =
        F.map (vertexOut P hS) ≫ F.map (t.app S) := by
      rw [← F.map_comp, map_vertexOut, F.map_comp]
    exact (Category.assoc _ _ _).trans ((congrArg _ h₃).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (vertexMap_vertexOut F φ hS)).trans (Category.assoc _ _ _))))
  exact h₁.trans ((congrArg (vertexOut Q hS ≫ ·) congr(($h).app S)).trans h₂.symm)

variable [HasExt.{w'} B] [Linear R B] [F.Linear R] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {K : Type} [Field K] [Algebra R K] {L : A} {L' : B} {m : ℕ}
  (u : Ext (F.obj L) L' m)

theorem extPull_vertexSum (c : ℤ) {a a' : ℕ} (ha : a + m = a')
    (x : ∀ S : Finset (Fin N), K ⊗[R] Ext (P.obj S) L a) :
    extPull F R K u ((vertexMap F φ).f c) ha (vertexSum R K P L a c x) =
      vertexSum R K Q L' a' c fun S => extPull F R K u (φ.app S) ha (x S) := by
  rw [vertexSum, vertexSum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine extPull_extPre F u ?_ (zero_add a) ha ha (zero_add a') (x S.1)
  rw [Ext.mk₀_comp_mk₀, Ext.mapExactFunctor_mk₀]
  exact (congrArg Ext.mk₀ (vertexMap_vertexOut F φ S.2)).symm.trans (Ext.mk₀_comp_mk₀ _ _).symm

/-- The classes of Koszul cycles are natural. -/
theorem IsCycleClass.pull_vertexSum (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p)
    (hQ : ∀ p : ℤ, 0 < p → (cubeComplex.obj Q).ExactAt p) {t : P ⟶ P} {s : Q ⟶ Q}
    (h : s ≫ φ = φ ≫ Functor.whiskerRight t F) {α : K} {j n a n' a' : ℕ} {ha : j + n = a}
    (hn : n + m = n') (ha' : a + m = a') (ha'' : j + n' = a')
    {x : ∀ S : Finset (Fin N), K ⊗[R] Ext (P.obj S) L a}
    {y : K ⊗[R] Ext ((cubeComplex.obj P).cycles (0 : ℕ)) L n}
    (hxy : IsCycleClass hP (cubeComplex.map t) α ha (vertexSum R K P L a j x) y) :
    IsCycleClass hQ (cubeComplex.map s) α ha''
      (vertexSum R K Q L' a' j fun S => extPull F R K u (φ.app S) ha' (x S))
      (extPull F R K u (functorCyclesMap F (vertexMap F φ) (0 : ℕ)) hn y) := by
  rw [← extPull_vertexSum]
  exact hxy.pull F _ hP hQ u (cubeComplex_map_vertexMap F φ h) hn ha' ha''

end Functor

section Classes

variable [HasFiniteBiproducts A] {N : ℕ} {P : Finset (Fin N) ⥤ A} {K : Type} [Field K] [Algebra R K]
  (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p) {t : P ⟶ P} {L : A} {μ : ℤ → K}
  (hμ : Function.Injective μ)
  (ht : ∀ (B : Finset (Fin N)) (a : ℕ) (x : K ⊗[R] Ext (P.obj B) L a),
    extRestrict R K (t.app B) L a x = μ a • x)

include ht in
theorem extRestrict_cubeComplex_map (c : ℤ) (a : ℕ)
    (x : K ⊗[R] Ext ((cubeComplex.obj P).X c) L a) :
    extRestrict R K ((cubeComplex.map t).f c) L a x = μ a • x :=
  vertex_ext fun B hB => by
    rw [← extRestrict_comp, vertexIn_map, extRestrict_comp, ht, map_smul]

omit [HasExt.{w} A] in
theorem isZero_cubeComplex (P : Finset (Fin N) ⥤ A) (j : ℕ) (hj : N + 1 ≤ j) :
    IsZero ((cubeComplex.obj P).X j) := by
  refine (IsZero.iff_id_eq_zero _).2 ((sum_vertexOut_vertexIn P).symm.trans
    (Finset.sum_eq_zero fun B _ => ?_))
  have h := B.1.card_le_univ
  have h' := B.2
  simp at h
  omega

variable {n j a : ℕ} (h : j + n = a)

theorem vertexSum_mem_extCycles {x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a} :
    vertexSum R K P L a j x ∈ extCycles (cubeComplex.obj P) R K L j a ↔
      ∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a x B = 0 := by
  rw [mem_extCycles]
  have key (i : ℕ) (hi : i + 1 = j) : extPre R K (Ext.mk₀ ((cubeComplex.obj P).d i j)) L
      (zero_add a) (vertexSum R K P L a j x) = vertexSum R K P L a i (vertexDiff R K P L a x) :=
    extRestrict_d_vertexSum (by rw [← hi, Nat.cast_add, Nat.cast_one]) x
  refine ⟨fun hx B hB => ?_, fun hx i hi => (key i hi).trans (vertex_ext fun B hB => ?_)⟩
  · exact (extRestrict_vertexSum _ rfl).symm.trans
      ((congrArg _ ((key _ hB).symm.trans (hx _ hB))).trans (map_zero _))
  · rw [extRestrict_vertexSum, hx B (by rwa [Nat.cast_inj.1 hB]), map_zero]

variable [Module.Flat R K]

include hμ ht in
/-- Every Koszul cycle has a class. -/
theorem exists_vertexClass (x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a)
    (hx : ∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a x B = 0) :
    ∃ y, IsCycleClass hP (cubeComplex.map t) (μ a) h (vertexSum R K P L a j x) y := by
  obtain ⟨z, -, hz, -⟩ := exists_isCycleClass hP (isZero_cubeComplex P) hμ
    (fun j a x => extRestrict_cubeComplex_map ht j a x) h
  exact ⟨_, hz ⟨_, vertexSum_mem_extCycles.2 hx⟩⟩

include hμ ht in
/-- Every element of the eigenspace is the class of a Koszul cycle. -/
theorem exists_isCycleClass_vertexSum {y : K ⊗[R] Ext ((cubeComplex.obj P).cycles (0 : ℕ)) L n}
    (hy : y ∈ (extOperator (cubeComplex.obj P) R K (cubeComplex.map t) L n).maxGenEigenspace
      (μ a)) : ∃ x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a,
        (∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a x B = 0) ∧
        IsCycleClass hP (cubeComplex.map t) (μ a) h (vertexSum R K P L a j x) y := by
  obtain ⟨z, hz₁, hz₂, -⟩ := exists_isCycleClass hP (isZero_cubeComplex P) hμ
    (fun j a x => extRestrict_cubeComplex_map ht j a x) h
  obtain ⟨⟨x, hx⟩, hxy⟩ := hz₁ ⟨y, hy⟩
  obtain ⟨x, rfl⟩ : ∃ x', vertexSum R K P L a j x' = x := surjective_vertexSum x
  refine ⟨x, vertexSum_mem_extCycles.1 hx, ?_⟩
  have := hz₂ ⟨_, hx⟩
  rwa [hxy] at this

include hμ ht in
/-- The class of a Koszul cycle is zero if and only if it is a boundary. -/
theorem isCycleClass_vertexSum_zero_iff {x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a}
    (hx : ∀ B : Finset (Fin N), B.card + 1 = j → vertexDiff R K P L a x B = 0) :
    IsCycleClass hP (cubeComplex.map t) (μ a) h (vertexSum R K P L a j x) 0 ↔
      ∃ y, ∀ B : Finset (Fin N), B.card = j → vertexDiff R K P L a y B = x B := by
  have hm := isZero_cubeComplex P
  have ht' (j a x) := extRestrict_cubeComplex_map ht (j : ℕ) a x
  obtain ⟨z, -, hz, hz'⟩ := exists_isCycleClass hP hm hμ ht' h
  let x' : extCycles (cubeComplex.obj P) R K L j a := ⟨_, vertexSum_mem_extCycles.2 hx⟩
  have h₁ : IsCycleClass hP (cubeComplex.map t) (μ a) h (vertexSum R K P L a j x) 0 ↔ z x' = 0 :=
    ⟨fun h' => Subtype.ext ((hz x').unique hP hm hμ ht' h'), fun h' => by
      have := hz x'
      rwa [h'] at this⟩
  refine h₁.trans ((hz' x').trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩)
  · obtain ⟨y, rfl⟩ := surjective_vertexSum y
    refine ⟨y, fun B hB => ?_⟩
    have := (extRestrict_d_vertexSum (by simp) y).symm.trans hy
    exact vertexSum_eq_iff.1 this B (by rw [hB])
  · refine ⟨vertexSum R K P L a (j + 1 : ℕ) y, ?_⟩
    exact (extRestrict_d_vertexSum (by simp) y).trans
      (vertexSum_eq_iff.2 fun B hB => hy B (Nat.cast_inj.1 hB))

end Classes

end StatementNotions.WebsterWilliamson
