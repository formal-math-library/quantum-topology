/-
Reductions of prefactorization algebras and of the translations that act on them.
-/
import Canon.FieldTheory.TranslationAction

/-!
# Reduction of a translation action

A prefactorization algebra over a ring of formal series reduces to one over the real numbers when
the parameter is set to zero.  Linear maps of its values descend to the reduction, and so do chain
maps, derivations, translation actions and their trivialising homotopies.

## Main definitions

* `PrefactorizationAlgebra.IsReduction`: reductions modulo a scalar.
* `PrefactorizationAlgebra.IsReduction.linearMap`, `PrefactorizationAlgebra.IsReduction.chainMap`,
  `PrefactorizationAlgebra.IsReduction.derivation`: what linear maps, chain maps and derivations
  induce.
* `PrefactorizationAlgebra.IsReduction.translationAction`,
  `PrefactorizationAlgebra.IsReduction.trivialisingHomotopy`: the induced action and homotopy.
-/

open CategoryTheory TopologicalSpace Function

noncomputable section

universe u v w

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] [Algebra ℝ R]

/-- The maps `ρ` **reduce** `F` to the real algebra `F'` modulo the scalar `c`: they are onto, with
the multiples of `c` as kernels, and carry the operations of `F` to those of `F'`. -/
structure IsReduction {X : Type w} [TopologicalSpace X] (F : PrefactorizationAlgebra.{v} R X)
    (F' : PrefactorizationAlgebra.{v} ℝ X) (c : R) (ρ : ∀ U p, (F.obj U).X p →+ (F'.obj U).X p) :
    Prop where
  surjective : ∀ U p, Surjective (ρ U p)
  map_smul : ∀ U p (r : ℝ) a, ρ U p (algebraMap ℝ R r • a) = r • ρ U p a
  map_smul_eq_zero : ∀ U p a, ρ U p (c • a) = 0
  exists_eq_smul : ∀ U p a, ρ U p a = 0 → ∃ b, a = c • b
  map_d : ∀ U p a, ρ U (p + 1) ((F.obj U).d p (p + 1) a) = (F'.obj U).d p (p + 1) (ρ U p a)
  map_extend : ∀ {U W : Opens X} (h : U ≤ W) p a, ρ W p ((F.extend h).f p a) =
    (F'.extend h).f p (ρ U p a)
  map_mul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) a b, ρ W r (F.mul hU hV h hr a b) = F'.mul hU hV h hr (ρ U p a) (ρ V q b)
  map_one : ρ ⊥ 0 F.one = F'.one

namespace IsReduction

section General

variable {X : Type w} [TopologicalSpace X] {F : PrefactorizationAlgebra.{v} R X}
  {F' : PrefactorizationAlgebra.{v} ℝ X} {c : R} {ρ : ∀ U p, (F.obj U).X p →+ (F'.obj U).X p}
  (hρ : F.IsReduction F' c ρ)
include hρ

/-- Linear maps respect the kernels of the reduction. -/
theorem map_congr {U W : Opens X} {p q : ℤ} (f : (F.obj U).X p →ₗ[R] (F.obj W).X q)
    {a b : (F.obj U).X p} (h : ρ U p a = ρ U p b) : ρ W q (f a) = ρ W q (f b) := by
  obtain ⟨x, hx⟩ := hρ.exists_eq_smul U p (a - b) (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hx, LinearMap.map_smul, hρ.map_smul_eq_zero]

/-- The map that a linear map induces on the reductions. -/
def linearMap {U W : Opens X} {p q : ℤ} (f : (F.obj U).X p →ₗ[R] (F.obj W).X q) :
    (F'.obj U).X p →ₗ[ℝ] (F'.obj W).X q where
  toFun x := ρ W q (f (surjInv (hρ.surjective U p) x))
  map_add' x y := by
    rw [← map_add, ← map_add]
    refine hρ.map_congr f ?_
    simp only [map_add, surjInv_eq (hρ.surjective U p)]
  map_smul' r x := by
    rw [RingHom.id_apply, ← hρ.map_smul, ← LinearMap.map_smul]
    refine hρ.map_congr f ?_
    simp only [hρ.map_smul, surjInv_eq (hρ.surjective U p)]

/-- The induced map on the reduction of an element. -/
@[simp]
theorem linearMap_apply {U W : Opens X} {p q : ℤ} (f : (F.obj U).X p →ₗ[R] (F.obj W).X q)
    (a : (F.obj U).X p) : hρ.linearMap f (ρ U p a) = ρ W q (f a) :=
  hρ.map_congr f (surjInv_eq _ _)

/-- The differential between any two degrees is carried to that of the reduction. -/
theorem map_d' (U : Opens X) (p q : ℤ) (a : (F.obj U).X p) :
    ρ U q ((F.obj U).d p q a) = (F'.obj U).d p q (ρ U p a) := by
  by_cases h : p + 1 = q
  · subst h
    exact hρ.map_d U p a
  · rw [(F.obj U).shape p q h, (F'.obj U).shape p q h]
    exact map_zero _

/-- The chain map that a chain map induces on the reductions. -/
def chainMap {U W : Opens X} (f : F.obj U ⟶ F.obj W) : F'.obj U ⟶ F'.obj W where
  f p := ModuleCat.ofHom (hρ.linearMap (f.f p).hom)
  comm' p q _ := by
    ext x
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    have h := congr($(f.comm p q) a)
    simp only [ModuleCat.comp_apply, ModuleCat.hom_ofHom] at h ⊢
    erw [hρ.linearMap_apply, ← hρ.map_d', ← hρ.map_d', hρ.linearMap_apply]
    exact congrArg _ h

/-- The induced chain map on the reduction of an element. -/
@[simp]
theorem chainMap_apply {U W : Opens X} (f : F.obj U ⟶ F.obj W) (p : ℤ) (a : (F.obj U).X p) :
    (hρ.chainMap f).f p (ρ U p a) = ρ W p (f.f p a) :=
  hρ.linearMap_apply _ a

/-- Chain maps of the reduction that agree on the reductions of elements are equal. -/
theorem hom_ext {U W : Opens X} {f g : F'.obj U ⟶ F'.obj W}
    (h : ∀ p a, f.f p (ρ U p a) = g.f p (ρ U p a)) : f = g := by
  ext p x
  obtain ⟨a, rfl⟩ := hρ.surjective U p x
  exact h p a

/-- The derivation that a derivation induces on the reduction. -/
def derivation {k : ℤ} (D : F.Derivation k) : F'.Derivation k where
  app U _ _ h := hρ.linearMap (D.app U h)
  app_extend {U V} hUV p q h x := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    rw [hρ.linearMap_apply, ← hρ.map_extend, ← hρ.map_extend, hρ.linearMap_apply, D.app_extend]
  app_mul {U V W} hU hV hd p q r s hr hs x y := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    obtain ⟨b, rfl⟩ := hρ.surjective V q y
    rw [← hρ.map_mul, hρ.linearMap_apply, hρ.linearMap_apply, hρ.linearMap_apply, ← hρ.map_mul,
      ← hρ.map_mul, D.app_mul, map_add, Units.smul_def, Units.smul_def, map_zsmul]

/-- The induced derivation on the reduction of an element. -/
@[simp]
theorem derivation_apply {k : ℤ} (D : F.Derivation k) (U : Opens X) {p q : ℤ} (h : p + k = q)
    (a : (F.obj U).X p) : (hρ.derivation D).app U h (ρ U p a) = ρ U q (D.app U h a) :=
  hρ.linearMap_apply _ a

/-- The reduction carries products of finite families to such products. -/
theorem map_prod {k : ℕ} (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, (F.obj (U i)).X (p i)) :
    ρ W r (F.prod U hU h hr a) = F'.prod U hU h hr fun i => ρ (U i) (p i) (a i) := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : 0 = r := by simpa using hr
    have hone : ∀ G : PrefactorizationAlgebra.{v} R X,
        ((G.obj ⊥).XIsoOfEq (rfl : (0 : ℤ) = 0)).hom G.one = G.one := fun G => by simp
    have hone' : ∀ G : PrefactorizationAlgebra.{v} ℝ X,
        ((G.obj ⊥).XIsoOfEq (rfl : (0 : ℤ) = 0)).hom G.one = G.one := fun G => by simp
    show ρ W 0 ((F.extend bot_le).f 0 (((F.obj ⊥).XIsoOfEq _).hom F.one)) =
      (F'.extend bot_le).f 0 (((F'.obj ⊥).XIsoOfEq _).hom F'.one)
    rw [hone, hone', hρ.map_extend, hρ.map_one]
  | succ k ih =>
    show ρ W r (F.mul _ _ _ _ _ _) = F'.mul _ _ _ _ _ _
    exact (hρ.map_mul _ _ _ _ _ _).trans (congrArg _ (ih _ _ _ _ _))

end General

variable {n : ℕ} {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
  {F' : PrefactorizationAlgebra.{v} ℝ (EuclideanSpace ℝ (Fin n))} {c : R}
  {ρ : ∀ U p, (F.obj U).X p →+ (F'.obj U).X p} (hρ : F.IsReduction F' c ρ)
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
  {probe' : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F'.obj U).X p → ℝ)}
  (hprobe : ∀ U p, ∀ φ ∈ probe' U p, φ ∘ ρ U p ∈ probe U p)
  (hlift : ∀ U p (B : Set ((F'.obj U).X p)), IsScalarlyBounded (fun φ : probe' U p => φ.1) B →
    ∃ A, IsScalarlyBounded (fun φ : probe U p => φ.1) A ∧ ρ U p '' A = B)

omit [Algebra ℝ R] in
include hprobe in
/-- Bounded sets have bounded reductions. -/
theorem isScalarlyBounded_image {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ}
    {A : Set ((F.obj U).X p)} (hA : IsScalarlyBounded (fun φ : probe U p => φ.1) A) :
    IsScalarlyBounded (fun φ : probe' U p => φ.1) (ρ U p '' A) := fun φ => by
  obtain ⟨C, hC⟩ := hA ⟨_, hprobe U p φ.1 φ.2⟩
  exact ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact hC a ha⟩

omit [Algebra ℝ R] in
include hprobe hlift in
/-- A map of the reductions is bounded when it comes from a bounded map. -/
theorem isScalarlyBoundedMap_of_apply {U W : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℤ}
    {f : (F.obj U).X p → (F.obj W).X q} {f' : (F'.obj U).X p → (F'.obj W).X q}
    (hf' : ∀ a, f' (ρ U p a) = ρ W q (f a))
    (hf : IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe W q => φ.1) Set.univ f) :
    IsScalarlyBoundedMap (fun φ : probe' U p => φ.1) (fun φ : probe' W q => φ.1) Set.univ f' :=
  fun B _ hB => by
  obtain ⟨A, hA, rfl⟩ := hlift U p B hB
  have h := isScalarlyBounded_image hprobe (hf A (Set.subset_univ A) hA)
  rw [Set.image_image] at h ⊢
  simpa only [hf'] using h

/-- **The translation action that an action induces on the reduction.** -/
def translationAction
    (hconv : ∀ U p, letI := Module.compHom ((F'.obj U).X p) (algebraMap ℝ ℝ)
      IsConvenientOn (fun φ : probe' U p => φ.1) Set.univ)
    (τ : F.TranslationAction probe) : F'.TranslationAction probe' where
  isConvenientOn := hconv
  isScalarlyBoundedMap_d U p q := isScalarlyBoundedMap_of_apply hprobe hlift
    (fun a => (hρ.map_d' U p q a).symm) (τ.isScalarlyBoundedMap_d U p q)
  isScalarlyBounded_mul {U V W} hU hV hd p q r hr A' B' hA' hB' := by
    obtain ⟨A, hA, rfl⟩ := hlift U p A' hA'
    obtain ⟨B, hB, rfl⟩ := hlift V q B' hB'
    have h := isScalarlyBounded_image hprobe (τ.isScalarlyBounded_mul hU hV hd hr A B hA hB)
    rw [Set.image_image2] at h
    rw [Set.image2_image_left, Set.image2_image_right]
    simpa only [hρ.map_mul] using h
  translate h := hρ.chainMap (τ.translate h)
  isScalarlyBoundedMap_translate h p := isScalarlyBoundedMap_of_apply hprobe hlift
    (hρ.chainMap_apply _ p) (τ.isScalarlyBoundedMap_translate h p)
  translate_zero h := hρ.hom_ext fun p a => by
    rw [hρ.chainMap_apply, τ.translate_zero]
    rfl
  translate_add h h' h'' := hρ.hom_ext fun p a => by
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, hρ.chainMap_apply,
      ← τ.translate_add h h' h'']
  translate_extend h h' hU hV := hρ.hom_ext fun p a => by
    have e := congr($(τ.translate_extend h h' hU hV).f p a)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at e
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, hρ.chainMap_apply,
      ← hρ.map_extend, e]
  translate_mul {x U V W U' V' W'} hx hy hz hU hV hd hU' hV' hd' p q r hr x y := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    obtain ⟨b, rfl⟩ := hρ.surjective V q y
    rw [← hρ.map_mul, hρ.chainMap_apply, hρ.chainMap_apply, hρ.chainMap_apply, ← hρ.map_mul,
      τ.translate_mul hx hy hz hU hV hd hU' hV' hd']
  translate_one h := by
    rw [← hρ.map_one, hρ.chainMap_apply, τ.translate_one]
  deriv i := hρ.derivation (τ.deriv i)
  isScalarlyBoundedMap_deriv i U p := isScalarlyBoundedMap_of_apply hprobe hlift
    (hρ.derivation_apply _ U _) (τ.isScalarlyBoundedMap_deriv i U p)
  deriv_d i U p x := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    rw [← hρ.map_d, hρ.derivation_apply, hρ.derivation_apply, ← hρ.map_d, τ.deriv_d]
  deriv_comm i j U p x := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    simp only [hρ.derivation_apply, τ.deriv_comm i j]
  smooth {k} U W p r hr x φ hφ := by
    choose a ha using fun j => hρ.surjective (U j) (p j) (x j)
    obtain rfl : (fun j => ρ (U j) (p j) (a j)) = x := funext ha
    obtain ⟨g, hg, hgs, hgd⟩ := τ.smooth U W hr a (φ ∘ ρ W r) (hprobe W r φ hφ)
    refine ⟨g, fun y hy => ?_, hgs, fun y hy j i => ?_⟩
    · rw [hg y hy, Function.comp_apply, hρ.map_prod]
      simp only [hρ.chainMap_apply]
    · rw [hgd y hy j i, Function.comp_apply, hρ.map_prod]
      congr 2
      funext l
      rw [← hρ.chainMap_apply]
      congr 1
      rcases eq_or_ne l j with rfl | hl
      · rw [update_self, update_self, hρ.derivation_apply]
      · rw [update_of_ne hl, update_of_ne hl]

/-- **The homotopy that a trivialising homotopy induces on the reduction.** -/
def trivialisingHomotopy
    (hconv : ∀ U p, letI := Module.compHom ((F'.obj U).X p) (algebraMap ℝ ℝ)
      IsConvenientOn (fun φ : probe' U p => φ.1) Set.univ)
    {τ : F.TranslationAction probe} (H : τ.TrivialisingHomotopy) :
    (hρ.translationAction hprobe hlift hconv τ).TrivialisingHomotopy where
  η i := hρ.derivation (H.η i)
  isScalarlyBoundedMap_η i U _ _ h := isScalarlyBoundedMap_of_apply hprobe hlift
    (hρ.derivation_apply _ U h) (H.isScalarlyBoundedMap_η i U h)
  η_comm i j U p q r h h' x := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    simp only [hρ.derivation_apply, H.η_comm i j, map_neg]
  η_d i U p q r h h' x := by
    obtain ⟨a, rfl⟩ := hρ.surjective U p x
    show _ = (hρ.derivation (τ.deriv i)).app U (add_zero p) (ρ U p a)
    rw [hρ.derivation_apply, hρ.derivation_apply, ← H.η_d i U h h', map_add, ← hρ.map_d',
      ← hρ.map_d', hρ.derivation_apply]

end IsReduction

end PrefactorizationAlgebra
