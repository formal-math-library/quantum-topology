import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CubeClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.KoszulPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.UnitsPart

/-!
# The classes of Koszul cycles on an open part

The vertices of a cube in an abelian category are the values of functors on one object. An exact
functor sends the cycles of degree zero of its complex to its value on the first vertex, as the
inverse image to an open part does if the other vertices vanish there. So the classes of the Koszul
cycles of the cube are extensions of that value.

## Main definitions

* `StatementNotions.WebsterWilliamson.restrictedClasses`: the pairs of a Koszul cycle and its class.
* `StatementNotions.WebsterWilliamson.cycleRelation`: the same for all degrees of a module.

## Main results

* `StatementNotions.WebsterWilliamson.extPost_mem_restrictedClasses`: the classes are linear.
* `StatementNotions.WebsterWilliamson.extPull_mem_restrictedClasses`: the classes are natural.
* `StatementNotions.WebsterWilliamson.isKoszulHomology_cycleRelation`: the extensions are the
  Koszul homology of a module, if the extensions of the vertices are pieces of that module.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge EtaleCohomology

section Cycles

variable {A A₁ : Type*} [Category* A] [Abelian A] [Category* A₁] [Abelian A₁]
  [HasFiniteBiproducts A] [HasFiniteBiproducts A₁] (Φ : A ⥤ A₁) [Φ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {N : ℕ} {P : Finset (Fin N) ⥤ A}
  {P₁ : Finset (Fin N) ⥤ A₁} (q : P₁ ⟶ P ⋙ Φ)

theorem functorCyclesMap_cyclesVertex :
    functorCyclesMap Φ (vertexMap Φ q) (0 : ℕ) ≫ Φ.map (cyclesVertex P) =
      cyclesVertex P₁ ≫ q.app ∅ := by
  have h₁ := functorCyclesMap_iCycles Φ (vertexMap Φ q) (0 : ℕ)
  have h₂ := vertexMap_vertexOut Φ q card_empty_layer
  refine (congrArg _ (Φ.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg _ h₂).trans (Category.assoc _ _ _).symm

variable {B B₁ : Type*} [Category* B] [Category* B₁] {G : A ⥤ B} {G₁ : A₁ ⥤ B₁} (Ψ : B ⥤ B₁)
  (β : Φ ⋙ G₁ ⟶ G ⋙ Ψ)

/-- The values of a functor on the cycles of degree zero are natural. -/
theorem toCubeCycles_naturality (h : IsIso (G.map (cyclesVertex P)))
    (h₁ : IsIso (G₁.map (cyclesVertex P₁))) {X : A} {s : X ⟶ P.obj ∅} {X₁ : A₁}
    {s₁ : X₁ ⟶ P₁.obj ∅} {p : X₁ ⟶ Φ.obj X} (hp : s₁ ≫ q.app ∅ = p ≫ Φ.map s) {X' : B} {X₁' : B₁}
    {g : X' ⟶ G.obj X} {g₁ : X₁' ⟶ G₁.obj X₁} {k : X₁' ⟶ Ψ.obj X'}
    (hk : g₁ ≫ G₁.map p ≫ β.app X = k ≫ Ψ.map g) :
    (g₁ ≫ toCubeCycles P₁ s₁ h₁) ≫ G₁.map (functorCyclesMap Φ (vertexMap Φ q) (0 : ℕ)) ≫
      β.app (cubeCycles P) = k ≫ Ψ.map (g ≫ toCubeCycles P s h) := by
  refine (cancel_mono (Ψ.map (G.map (cyclesVertex P)))).1 ?_
  have hβ : β.app (cubeCycles P) ≫ Ψ.map (G.map (cyclesVertex P)) =
      G₁.map (Φ.map (cyclesVertex P)) ≫ β.app (P.obj ∅) := (β.naturality (cyclesVertex P)).symm
  have hβ' : G₁.map (Φ.map s) ≫ β.app (P.obj ∅) = β.app X ≫ Ψ.map (G.map s) := β.naturality s
  simp only [Category.assoc]
  rw [hβ, ← Category.assoc (G₁.map _), ← G₁.map_comp, functorCyclesMap_cyclesVertex, G₁.map_comp,
    Category.assoc, ← Category.assoc (toCubeCycles P₁ s₁ h₁), toCubeCycles_cyclesVertex,
    ← Category.assoc (G₁.map s₁), ← G₁.map_comp, hp, G₁.map_comp, Category.assoc, hβ',
    ← Ψ.map_comp, Category.assoc, toCubeCycles_cyclesVertex, Ψ.map_comp, ← Category.assoc k, ← hk]
  simp only [Category.assoc]

end Cycles

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {R : Type} [CommRing R] [Linear R A] [Linear R B] {K : Type} [Field K]
  [Algebra R K] (G : A ⥤ B) [G.Additive] [G.Linear R] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {N : ℕ} (Z : Finset (Fin N) ⥤ A ⥤ A) {Y : A} (t : Y ⟶ Y) {X L : A}
  (s : X ⟶ (Z.obj ∅).obj Y) {X' L' : B} (g : X' ⟶ G.obj X) (e : G.obj L ⟶ L') (α : K) (j n : ℕ)

variable (R) in
/-- The pairs of a Koszul cycle of a cube and its class, as extension of a value of an exact functor
on the first vertex. -/
def restrictedClasses : Submodule K
    ((∀ B : Finset (Fin N), K ⊗[R] Ext ((Z.obj B).obj Y) L (j + n)) × (K ⊗[R] Ext X' L' n)) :=
  have := Abelian.hasFiniteBiproducts (C := A)
  ⨅ (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj (Z.flip.obj Y)).ExactAt p)
    (h : IsIso (G.map (cyclesVertex (Z.flip.obj Y)))),
    vertexClasses hP (Z.flip.map t) α rfl
      (extPull G R K (Ext.mk₀ e) (g ≫ toCubeCycles (Z.flip.obj Y) s h) (add_zero n))

variable {G Z t s g e α j n}

theorem restrictedClasses_eq [HasFiniteBiproducts A]
    (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj (Z.flip.obj Y)).ExactAt p)
    (h : IsIso (G.map (cyclesVertex (Z.flip.obj Y)))) : restrictedClasses R G Z t s g e α j n =
      vertexClasses hP (Z.flip.map t) α rfl
        (extPull G R K (Ext.mk₀ e) (g ≫ toCubeCycles (Z.flip.obj Y) s h) (add_zero n)) :=
  le_antisymm (iInf₂_le hP h) (le_iInf₂ fun _ _ ↦ le_rfl)

section Operator

variable [HasFiniteBiproducts A] {P : Finset (Fin N) ⥤ A} {t : P ⟶ P} {s : X ⟶ P.obj ∅}

omit [HasExt.{w} A] in
theorem map_cyclesVertex :
    HomologicalComplex.cyclesMap (cubeComplex.map t) (0 : ℕ) ≫ cyclesVertex P =
      cyclesVertex P ≫ t.app ∅ :=
  toEmptyVertex.naturality t

/-- The restriction of classes commutes with endomorphisms. -/
theorem extPull_extOperator (h : IsIso (G.map (cyclesVertex P))) {f : X ⟶ X}
    (hs : f ≫ s = s ≫ t.app ∅) {f' : X' ⟶ X'} (hg : f' ≫ g = g ≫ G.map f)
    (y : K ⊗[R] Ext (cubeCycles P) L n) :
    extPull G R K (Ext.mk₀ e) (g ≫ toCubeCycles P s h) (add_zero n)
        (extOperator (cubeComplex.obj P) R K (cubeComplex.map t) L n y) =
      extRestrict R K f' L' n
        (extPull G R K (Ext.mk₀ e) (g ≫ toCubeCycles P s h) (add_zero n) y) := by
  refine extPull_extPre G _ ?_ (zero_add n) (add_zero n) (add_zero n) (zero_add n) y
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  refine congrArg Ext.mk₀ ((cancel_mono (G.map (cyclesVertex P))).1 ?_)
  simp only [Category.assoc]
  rw [toCubeCycles_cyclesVertex, ← G.map_comp, map_cyclesVertex, G.map_comp,
    ← Category.assoc (toCubeCycles P s h), toCubeCycles_cyclesVertex, ← G.map_comp, ← hs,
    G.map_comp, ← Category.assoc, hg, Category.assoc]

end Operator

section Products

variable {L₂ : A} {L₂' : B} {e₂ : G.obj L₂ ⟶ L₂'} {d n' : ℕ} {c : Ext L L₂ d} {c' : Ext L' L₂' d}
  (hc : (c.mapExactFunctor G).comp (Ext.mk₀ e₂) (add_zero d) = (Ext.mk₀ e).comp c' (zero_add d))
  (hn : n + d = n')

include hc in
/-- The restriction of classes is linear. -/
theorem extPull_extPost {Y : A} {Y' : B} (r : Y' ⟶ G.obj Y) (y : K ⊗[R] Ext Y L n) :
    extPull G R K (Ext.mk₀ e₂) r (add_zero n') (extPost R K Y c hn y) =
      extPost R K Y' c' hn (extPull G R K (Ext.mk₀ e) r (add_zero n) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    refine congrArg (a ⊗ₜ ·) ?_
    change ((Ext.mk₀ r).comp ((y.comp c hn).mapExactFunctor G) (zero_add n')).comp (Ext.mk₀ e₂)
      (add_zero n') = (((Ext.mk₀ r).comp (y.mapExactFunctor G) (zero_add n)).comp (Ext.mk₀ e)
        (add_zero n)).comp c' hn
    subst hn
    rw [Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, hc, ← Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc_of_third_deg_zero]
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm

include hc in
/-- The classes are linear. -/
theorem extPost_mem_restrictedClasses
    {v : ∀ B : Finset (Fin N), K ⊗[R] Ext ((Z.obj B).obj Y) L (j + n)} {z : K ⊗[R] Ext X' L' n}
    (hv : (v, z) ∈ restrictedClasses R G Z t s g e α j n) (hn' : j + n + d = j + n') :
    (fun B ↦ extPost R K ((Z.obj B).obj Y) c hn' (v B), extPost R K X' c' hn z) ∈
      restrictedClasses R G Z t s g e₂ α j n' := by
  have := Abelian.hasFiniteBiproducts (C := A)
  refine (Submodule.mem_iInf _).2 fun hP ↦ (Submodule.mem_iInf _).2 fun h ↦ ?_
  rw [restrictedClasses_eq hP h] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  refine ⟨extPost R K _ c hn y, ⟨?_, ?_⟩, extPull_extPost hc hn _ y⟩
  · exact map_mem_maxGenEigenspace _
      (fun y ↦ extPost_extPre _ _ (zero_add n) hn hn (zero_add n') y) hy.1
  · refine (extPost_extPre _ c rfl hn' hn rfl y).symm.trans ?_
    rw [hy.2, extPost_extPre _ _ (zero_add _) hn' hn' (zero_add _)]
    refine congrArg _ ?_
    rw [vertexSum, vertexSum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun B _ ↦ extPost_extPre _ _ (zero_add _) hn' hn' (zero_add _) _

end Products

section Pull

variable {A₁ : Type u} [Category.{v} A₁] [Abelian A₁] [HasExt.{w} A₁] {B₁ : Type u'}
  [Category.{v'} B₁] [Abelian B₁] [HasExt.{w'} B₁] [Linear R A₁] [Linear R B₁] {G₁ : A₁ ⥤ B₁}
  [G₁.Additive] [G₁.Linear R] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  (Φ : A ⥤ A₁) [Φ.Additive] [Φ.Linear R] [PreservesFiniteLimits Φ]
  [PreservesFiniteColimits Φ] (Ψ : B ⥤ B₁) [Ψ.Additive] [Ψ.Linear R] [PreservesFiniteLimits Ψ]
  [PreservesFiniteColimits Ψ] (β : Φ ⋙ G₁ ⟶ G ⋙ Ψ) {L₁ : A₁} {L₁' : B₁} {e₁ : G₁.obj L₁ ⟶ L₁'}
  {u : Φ.obj L ⟶ L₁} {u' : Ψ.obj L' ⟶ L₁'} (hu : G₁.map u ≫ e₁ = β.app L ≫ Ψ.map e ≫ u')

include hu in
/-- Two successive inverse images of classes agree for a commutative square of functors. -/
theorem extPull_extPull [EnoughInjectives A] {Y : A} {Y' : B} {Y₁ : A₁} {Y₁' : B₁}
    {r : Y' ⟶ G.obj Y} {r₁ : Y₁' ⟶ G₁.obj Y₁} {p : Y₁ ⟶ Φ.obj Y} {k : Y₁' ⟶ Ψ.obj Y'}
    (hr : r₁ ≫ G₁.map p ≫ β.app Y = k ≫ Ψ.map r) (y : K ⊗[R] Ext Y L n) :
    extPull G₁ R K (Ext.mk₀ e₁) r₁ (add_zero n) (extPull Φ R K (Ext.mk₀ u) p (add_zero n) y) =
      extPull Ψ R K (Ext.mk₀ u') k (add_zero n) (extPull G R K (Ext.mk₀ e) r (add_zero n) y) := by
  have := comp_preservesFiniteLimits Φ G₁
  have := comp_preservesFiniteColimits Φ G₁
  have := comp_preservesFiniteLimits G Ψ
  have := comp_preservesFiniteColimits G Ψ
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    refine congrArg (a ⊗ₜ ·) ?_
    change ((Ext.mk₀ r₁).comp ((((Ext.mk₀ p).comp (y.mapExactFunctor Φ) (zero_add n)).comp
      (Ext.mk₀ u) (add_zero n)).mapExactFunctor G₁) (zero_add n)).comp (Ext.mk₀ e₁) (add_zero n) =
      ((Ext.mk₀ k).comp ((((Ext.mk₀ r).comp (y.mapExactFunctor G) (zero_add n)).comp
      (Ext.mk₀ e) (add_zero n)).mapExactFunctor Ψ) (zero_add n)).comp (Ext.mk₀ u') (add_zero n)
    have h := mapExactFunctor_comp_mk₀_app β y
    rw [mapExactFunctor_functor_comp, mapExactFunctor_functor_comp] at h
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, hu]
    rw [← Ext.mk₀_comp_mk₀ (β.app L), ← Ext.comp_assoc_of_third_deg_zero (Ext.mapExactFunctor G₁ _),
      h]
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, hr]

variable {Z₁ : Finset (Fin N) ⥤ A₁ ⥤ A₁} {Y₁ : A₁} {t₁ : Y₁ ⟶ Y₁}
  {q : ∀ B : Finset (Fin N), (Z₁.obj B).obj Y₁ ⟶ Φ.obj ((Z.obj B).obj Y)}
  (hq : ∀ {B B' : Finset (Fin N)} (b : B ⟶ B'),
    (Z₁.map b).app Y₁ ≫ q B' = q B ≫ Φ.map ((Z.map b).app Y))
  (ht : ∀ B, (Z₁.obj B).map t₁ ≫ q B = q B ≫ Φ.map ((Z.obj B).map t)) {X₁ : A₁}
  {s₁ : X₁ ⟶ (Z₁.obj ∅).obj Y₁} {p : X₁ ⟶ Φ.obj X} (hp : s₁ ≫ q ∅ = p ≫ Φ.map s) {X₁' : B₁}
  {g₁ : X₁' ⟶ G₁.obj X₁} {k : X₁' ⟶ Ψ.obj X'} (hk : g₁ ≫ G₁.map p ≫ β.app X = k ≫ Ψ.map g)

include hu hq ht hp hk in
/-- The classes are natural. -/
theorem extPull_mem_restrictedClasses [EnoughInjectives A] [HasFiniteBiproducts A]
    (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj (Z.flip.obj Y)).ExactAt p)
    (h : IsIso (G.map (cyclesVertex (Z.flip.obj Y))))
    {v : ∀ B : Finset (Fin N), K ⊗[R] Ext ((Z.obj B).obj Y) L (j + n)} {z : K ⊗[R] Ext X' L' n}
    (hv : (v, z) ∈ restrictedClasses R G Z t s g e α j n) :
    (fun B ↦ extPull Φ R K (Ext.mk₀ u) (q B) (add_zero (j + n)) (v B),
      extPull Ψ R K (Ext.mk₀ u') k (add_zero n) z) ∈
        restrictedClasses R G₁ Z₁ t₁ s₁ g₁ e₁ α j n := by
  have := Abelian.hasFiniteBiproducts (C := A₁)
  rw [restrictedClasses_eq hP h] at hv
  refine (Submodule.mem_iInf _).2 fun hP₁ ↦ (Submodule.mem_iInf _).2 fun h₁ ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hv
  let P := Z.flip.obj Y
  let P₁ := Z₁.flip.obj Y₁
  let q' : P₁ ⟶ P ⋙ Φ := { app := q, naturality _ _ b := hq b }
  have hq' : Z₁.flip.map t₁ ≫ q' = q' ≫ Functor.whiskerRight (Z.flip.map t) Φ :=
    NatTrans.ext (funext ht)
  refine ⟨extPull Φ R K (Ext.mk₀ u) (functorCyclesMap Φ (vertexMap Φ q') (0 : ℕ)) (add_zero n) y,
    hy.pull_vertexSum Φ q' (Ext.mk₀ u) hP hP₁ hq' (add_zero n) (add_zero _) rfl,
    extPull_extPull Φ Ψ β hu (toCubeCycles_naturality Φ q' Ψ β h h₁ hp hk) y⟩

end Pull

section Homology

open _root_.WebsterWilliamson

variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {L : ℤ → A}
  {L' : ℤ → B} (e : ∀ m, G.obj (L m) ⟶ L' m) {b : ℤ} {l ε : ℕ}
  (τ : ∀ (n : ℕ) (B : Finset (Fin N)), V →ₗ[K]
    K ⊗[R] Ext ((Z.obj B).obj Y) (L (b + n)) (l + (2 * n + ε)))
  (σ : ∀ n : ℕ, V' →ₗ[K] K ⊗[R] Ext X' (L' (b + n)) (2 * n + ε))

variable (G t s g α) in
/-- The pairs of a family in a module and an element of a second module, such that their components
in each degree are a Koszul cycle and its class. -/
def cycleRelation : Submodule K ((Finset (Fin N) → V) × V') :=
  pieceClasses τ σ fun n ↦ restrictedClasses R G Z t s g (e (b + n)) α l (2 * n + ε)

variable {e τ σ}

theorem mem_cycleRelation {x : Finset (Fin N) → V} {y : V'} :
    (x, y) ∈ cycleRelation G t s g α e τ σ ↔
      ∀ n : ℕ, (fun B ↦ τ n B (x B), σ n y) ∈
        restrictedClasses R G Z t s g (e (b + n)) α l (2 * n + ε) :=
  mem_pieceClasses

variable [HasFiniteBiproducts A] {θ : Fin N → Module.End K V} {P : ℤ → Submodule K V}
  {Q : ℤ → Submodule K V'} {a : ℤ}
  (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj (Z.flip.obj Y)).ExactAt p)
  (h : IsIso (G.map (cyclesVertex (Z.flip.obj Y))))
  (hb : ∀ m n, Function.Bijective (extPull G R K (Ext.mk₀ (e m))
    (g ≫ toCubeCycles (Z.flip.obj Y) s h) (add_zero n))) {μ : ℤ → ℤ → K}
  (hμ : ∀ m, Function.Injective (μ m)) (hα : ∀ n : ℕ, μ (b + n) (l + (2 * n + ε) : ℕ) = α)
  (ht : ∀ m (B : Finset (Fin N)) (n : ℕ) (x : K ⊗[R] Ext ((Z.obj B).obj Y) (L m) n),
    extRestrict R K ((Z.obj B).map t) (L m) n x = μ m n • x)
  {f : X ⟶ X} (hs : f ≫ s = s ≫ (Z.obj ∅).map t) {f' : X' ⟶ X'} (hf : f' ≫ g = g ≫ G.map f)
  (hθ : ∀ s p, ∀ y ∈ P p, θ s y ∈ P (p + 2))
  (hτθ : ∀ (n : ℕ) s (B : Finset (Fin N)), s ∉ B → ∀ y,
    extRestrict R K ((Z.map (homOfLE (Finset.subset_insert s B))).app Y) (L (b + n)) _
      (τ n (insert s B) y) = τ n B (θ s y))
  (hτ : ∀ (n : ℕ) B, Set.BijOn (τ n B) (P (2 * n + a - 2 * B.card)) Set.univ)
  (hτ₀ : ∀ (n : ℕ) B p, ∀ y ∈ P p, p ≠ 2 * n + a - 2 * B.card → τ n B y = 0)
  (hP₀ : ∀ p, (∀ n : ℕ, 2 * n + a ≠ p) → P (p - 2 * l) = ⊥)
  (hσ₀ : ∀ (n : ℕ) p, ∀ y ∈ Q p, p ≠ 2 * n + a → σ n y = 0) (hσ : ∀ y, (∀ n, σ n y = 0) → y = 0)
  (hσf : ∀ (n : ℕ) z, z ∈ Module.End.maxGenEigenspace
    (extRestrict R K f' (L' (b + n)) (2 * n + ε)) α ↔ ∃ y ∈ Q (2 * n + a), σ n y = z)

include hP h hb hμ hα ht hs hf hθ hτθ hτ hτ₀ hP₀ hσ₀ hσ hσf in
/-- Let the extensions of the vertices be the pieces of a module, such that the restrictions to the
vertices with one element less are operators. Then the extensions of the value of the functor are
the Koszul homology of these operators. -/
theorem isKoszulHomology_cycleRelation [Module.Flat R K] :
    IsKoszulHomology θ P Q l (cycleRelation G t s g α e τ σ) := by
  have hF (m n) := extPull_extOperator (R := R) (K := K) (L := L m) (e := e m) (n := n)
    (t := Z.flip.map t) h hs hf
  have ht' (m) : ∀ (B : Finset (Fin N)) (n : ℕ) (x : K ⊗[R] Ext ((Z.flip.obj Y).obj B) (L m) n),
    extRestrict R K ((Z.flip.map t).app B) (L m) n x = μ m n • x := ht m
  have h₀ (m n) := restrictedClasses_eq (R := R) (K := K) (t := t) (s := s) (g := g) (e := e m)
    (α := α) (j := l) (n := n) hP h
  refine isKoszulHomology_pieceClasses
    (δ := fun n ↦ vertexDiff R K (Z.flip.obj Y) (L (b + n)) (l + (2 * n + ε)))
    (fun m n h ↦ by simpa using h) hθ (fun n v B hv ↦ vertexDiff_eq_zero hv) (fun n x ↦ ?_) hτ hτ₀
    hP₀ hσ₀ hσ (fun n v z hz hv ↦ ?_) (fun n v hv ↦ ?_) (fun n y hy ↦ ?_) fun n v hv ↦ ?_
  · funext B
    rw [koszulMap_apply, map_sum]
    refine (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun s hs ↦ ?_)
    rw [map_zsmul, ← hτθ n s B (Finset.mem_compl.1 hs), Finset.filter_insert, if_neg (lt_irrefl s)]
    rfl
  · rw [h₀, ← hα n] at hz
    exact eq_zero_of_mem_vertexClasses (hμ _) (ht' _) hz hv
  · obtain ⟨z, hz, hvz⟩ :=
      exists_mem_vertexClasses (hP := hP) (h := rfl) (hμ _) (ht' _) (hF _ _) v hv
    rw [hα n] at hz hvz
    obtain ⟨y, hy, rfl⟩ := (hσf n z).1 hz
    exact ⟨y, hy, (h₀ _ _).symm ▸ hvz⟩
  · obtain ⟨v, hv, hvy⟩ := exists_cycle_mem_vertexClasses (hP := hP) (h := rfl) (hμ _) (ht' _)
      (hF _ _) (hb _ _) (z := σ n y) (by rw [hα n]; exact (hσf n _).2 ⟨y, hy, rfl⟩)
    rw [hα n] at hvy
    exact ⟨v, hv, (h₀ _ _).symm ▸ hvy⟩
  · rw [h₀, ← hα n]
    exact zero_mem_vertexClasses_iff (hμ _) (ht' _) (hb _ _) hv

end Homology

end StatementNotions.WebsterWilliamson
