import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChainClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CycleImages

/-!
# Maps of the classes of Koszul cycles

Products with classes, inverse images and direct images respect the Koszul cycles of commuting
operators and their classes.

## Main results

* `StatementNotions.WebsterWilliamson.compLeft_mem_chainClasses_of_extPost`: products.
* `StatementNotions.WebsterWilliamson.compLeft_mem_chainClasses_of_extPull`: inverse images.
* `StatementNotions.WebsterWilliamson.compLeft_mem_chainClasses_of_extImage`: direct images.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits TensorProduct WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] {K : Type} [Field K] [Algebra R K] {L : A}

section Post

variable {L' : A} {d : ℕ} (u : Ext L L' d)

/-- Products with a class respect the classes of the cycles. -/
theorem IsCycleClass.post {C : CochainComplex A ℤ} {hC : ∀ p : ℤ, 0 < p → C.ExactAt p} {t : C ⟶ C}
    {α : K} {j n a n' a' : ℕ} {ha : j + n = a} (hn : n + d = n') (ha' : a + d = a')
    (ha'' : j + n' = a') {x : K ⊗[R] Ext (C.X j) L a} {y : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n}
    (hxy : IsCycleClass hC t α ha x y) :
    IsCycleClass hC t α ha'' (extPost R K _ u ha' x) (extPost R K _ u hn y) where
  mem_eigenspace := map_mem_maxGenEigenspace (f := extOperator C R K t L n) _
    (extPost_extPre _ u (zero_add n) hn hn (zero_add n')) hxy.1
  eq := by
    rw [← extPost_extPre _ u ha ha' hn, hxy.2, extPost_extPre _ u (zero_add a) ha' ha']

variable [HasFiniteBiproducts A] {N : ℕ} {P : Finset (Fin N) ⥤ A}

theorem extPost_vertexSum (c : ℤ) {a a' : ℕ} (ha : a + d = a')
    (x : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a) :
    extPost R K _ u ha (vertexSum R K P L a c x) =
      vertexSum R K P L' a' c fun B ↦ extPost R K _ u ha (x B) := by
  rw [vertexSum, vertexSum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun B _ ↦ extPost_extPre _ u (zero_add a) ha ha (zero_add a') _

/-- Products with a class respect the classes of Koszul cycles. -/
theorem compLeft_mem_chainClasses_of_extPost {hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p}
    {t : P ⟶ P} {j n a n' a' : ℕ} {ha : j + n = a} {Y : Type*} [AddCommGroup Y] [Module K Y]
    {τ : ∀ B : Finset (Fin N), Y →ₗ[K] K ⊗[R] Ext (P.obj B) L a}
    {τ' : ∀ B : Finset (Fin N), Y →ₗ[K] K ⊗[R] Ext (P.obj B) L' a'} {g : Module.End K Y} {α : K}
    (hn : n + d = n') (ha' : a + d = a') (ha'' : j + n' = a')
    (hτ : ∀ B y, τ' B (g y) = extPost R K _ u ha' (τ B y)) {x : Finset (Fin N) → Y}
    {z : K ⊗[R] Ext (cubeCycles P) L n} (h : (x, z) ∈ chainClasses hP t ha τ α) :
    (g.compLeft _ x, extPost R K _ u hn z) ∈ chainClasses hP t ha'' τ' α := by
  rw [mem_chainClasses] at h ⊢
  have := h.post u hn ha' ha''
  rw [extPost_vertexSum] at this
  exact (funext fun B ↦ hτ B (x B) : (fun B ↦ τ' B (g (x B))) = _) ▸ this

end Post

section Functor

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] [Linear R B]
  [HasFiniteBiproducts A] [HasFiniteBiproducts B] {N : ℕ} {P : Finset (Fin N) ⥤ A}
  {Q : Finset (Fin N) ⥤ B} (F : A ⥤ B) [F.Additive] [F.Linear R] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p}
  {hQ : ∀ p : ℤ, 0 < p → (cubeComplex.obj Q).ExactAt p} {t : P ⟶ P} {s : Q ⟶ Q} {L' : B}
  {j n a n' a' d : ℕ} {ha : j + n = a} {Y Y' : Type*} [AddCommGroup Y] [Module K Y]
  [AddCommGroup Y'] [Module K Y'] {α : K} (ha' : a + d = a') (hn : n + d = n') (ha'' : j + n' = a')

omit [HasExt.{w} A] [HasExt.{w'} B] in
/-- The maps of the cycles of degree zero respect the inclusion into the first vertex. -/
theorem functorCyclesMap_cyclesVertex (φ : Q ⟶ P ⋙ F) :
    functorCyclesMap F (vertexMap F φ) (0 : ℕ) ≫ F.map (cyclesVertex P) =
      cyclesVertex Q ≫ φ.app ∅ := by
  have h₁ : F.map (cyclesVertex P) = F.map ((cubeComplex.obj P).iCycles (0 : ℕ)) ≫
      F.map (vertexOut P card_empty_layer) := F.map_comp _ _
  rw [h₁, reassoc_of% functorCyclesMap_iCycles F (vertexMap F φ) (0 : ℕ)]
  refine (Category.assoc _ _ _).trans ((congrArg _ (vertexMap_vertexOut F φ _)).trans ?_)
  exact (Category.assoc _ _ _).symm

omit [HasFiniteBiproducts A] [HasFiniteBiproducts B] in
/-- The inverse image without a product. -/
theorem extPull_mk₀ (f : F.obj L ≅ L') {X : A} {X' : B} (g : X' ⟶ F.obj X) (n : ℕ) :
    extPull F R K (Ext.mk₀ f.hom) g (add_zero n) =
      ((Ext.mk₀ g).precompOfLinear R L' (zero_add n) ∘ₗ
        EtaleCohomology.extMap R F (.refl _) f n).baseChange K := by
  have h : (Ext.mk₀ f.hom).postcompOfLinear R X' (add_zero n) ∘ₗ
      (Ext.mk₀ g).precompOfLinear R (F.obj L) (zero_add n) ∘ₗ F.mapExtLinearMap R X L n =
        (Ext.mk₀ g).precompOfLinear R L' (zero_add n) ∘ₗ
          EtaleCohomology.extMap R F (.refl _) f n := by
    refine LinearMap.ext fun x ↦ ?_
    change ((Ext.mk₀ g).comp (x.mapExactFunctor F) (zero_add n)).comp (Ext.mk₀ f.hom) (add_zero n) =
      (Ext.mk₀ g).comp (EtaleCohomology.extMap R F (.refl _) f n x) (zero_add n)
    simp [EtaleCohomology.extMap_apply]
  rw [← h, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  rfl

/-- Inverse images respect the classes of Koszul cycles. -/
theorem compLeft_mem_chainClasses_of_extPull (φ : Q ⟶ P ⋙ F) (u : Ext (F.obj L) L' d)
    (h : s ≫ φ = φ ≫ Functor.whiskerRight t F)
    {τ : ∀ B : Finset (Fin N), Y →ₗ[K] K ⊗[R] Ext (P.obj B) L a}
    {τ' : ∀ B : Finset (Fin N), Y' →ₗ[K] K ⊗[R] Ext (Q.obj B) L' a'} {g : Y →ₗ[K] Y'}
    (hτ : ∀ B y, τ' B (g y) = extPull F R K u (φ.app B) ha' (τ B y)) {x : Finset (Fin N) → Y}
    {z : K ⊗[R] Ext (cubeCycles P) L n} (hxz : (x, z) ∈ chainClasses hP t ha τ α) :
    (g.compLeft _ x, extPull F R K u (functorCyclesMap F (vertexMap F φ) (0 : ℕ)) hn z) ∈
      chainClasses hQ s ha'' τ' α := by
  rw [mem_chainClasses] at hxz ⊢
  have := hxz.pull_vertexSum F φ u hP hQ h hn ha' ha''
  exact (funext fun B ↦ hτ B (x B) : (fun B ↦ τ' B (g (x B))) = _) ▸ this

/-- Direct images respect the classes of Koszul cycles. -/
theorem compLeft_mem_chainClasses_of_extImage (φ : Q ≅ P ⋙ F) {M L₂ : A} (f : F.obj L ≅ L')
    (r : L ⟶ M) (hM : ∀ X n, Function.Bijective (F.mapExtAddHom X M n)) (u : Ext M L₂ d)
    (h : s ≫ φ.hom = φ.hom ≫ Functor.whiskerRight t F)
    {τ : ∀ B : Finset (Fin N), Y →ₗ[K] K ⊗[R] Ext (Q.obj B) L' a}
    {τ' : ∀ B : Finset (Fin N), Y' →ₗ[K] K ⊗[R] Ext (P.obj B) L₂ a'} {g : Y →ₗ[K] Y'}
    (hτ : ∀ B y, τ' B (g y) = extImage R K F f r hM u (φ.app B).symm ha' (τ B y))
    {x : Finset (Fin N) → Y} {z : K ⊗[R] Ext (cubeCycles Q) L' n}
    (hxz : (x, z) ∈ chainClasses hQ s ha τ α) :
    (g.compLeft _ x, extImage R K F f r hM u
      (asIso (functorCyclesMap F (vertexMap F φ.hom) (0 : ℕ))).symm hn z) ∈
        chainClasses hP t ha'' τ' α := by
  rw [mem_chainClasses] at hxz ⊢
  have := hxz.image_vertexSum F f r hM u φ hP hQ h hn ha' ha''
  exact (funext fun B ↦ hτ B (x B) : (fun B ↦ τ' B (g (x B))) = _) ▸ this

end Functor

end StatementNotions.WebsterWilliamson
