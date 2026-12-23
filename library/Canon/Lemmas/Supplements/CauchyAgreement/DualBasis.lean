import Canon.CategoryTheory.Enriched.CauchyCompletion
import Canon.Lemmas.ComplementaryLemmas.CompactProjective.ModuleWeight
import Canon.Lemmas.CategoryTheory.Enriched.CowedgeHomExt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Presheaves of modules that have a right adjoint as profunctors

Let `D` be a small category enriched in modules over a commutative ring, and `P` a presheaf of
modules on `D`, that is, a profunctor from the point to `D`.  A finite dual basis of `P` is a finite
family of elements `x i` of `P` at objects `d i`, with natural maps `φ i` from `P` to the presheaf
represented by `d i`, such that every element `p` of `P` is the sum of the restrictions of the `x i`
along the `φ i p`.  In other words, `P` is a retract of a finite sum of representable presheaves.

* `Supplements.CauchyAgreement.hasProfunctorRightAdjoint_iff`: the profunctor `P` has a right
  adjoint exactly if it has a finite dual basis.

The unit of an adjunction is a finite sum of pairs, an element of the right adjoint and one of `P`,
and these give a dual basis.  Conversely, the right adjoint of a presheaf with a finite dual basis
consists of its natural maps to representable presheaves, and the coend of the two is the module of
its natural endomorphisms.
-/

universe u v

open CategoryTheory MonoidalCategory Opposite TensorProduct
open ComplementaryLemmas.CompactProjective (comp act comp_add comp_smul add_comp smul_comp act_add
  act_smul)

noncomputable section

namespace Supplements.CauchyAgreement

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {k : Type u} [CommRing k] {D : Type u} [EnrichedCategory (ModuleCat.{u} k) D]
  {P : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)}
  {E : Type v} [EnrichedCategory (ModuleCat.{u} k) E]

/-! ### Elements -/

theorem comp_assoc {w x y z : E} (f : w ⟶[ModuleCat.{u} k] x) (g : x ⟶[ModuleCat.{u} k] y)
    (h : y ⟶[ModuleCat.{u} k] z) : comp (comp f g) h = comp f (comp g h) :=
  ConcreteCategory.congr_hom (e_assoc (ModuleCat.{u} k) w x y z) (f ⊗ₜ (g ⊗ₜ h))

theorem comp_zero {x y z : E} (f : x ⟶[ModuleCat.{u} k] y) :
    comp f (0 : y ⟶[ModuleCat.{u} k] z) = 0 := by
  rw [comp, tmul_zero, map_zero]

theorem comp_id {x y : E} (f : x ⟶[ModuleCat.{u} k] y) :
    comp f ((eId (ModuleCat.{u} k) y).hom (1 : k)) = f :=
  ConcreteCategory.congr_hom (e_comp_id (ModuleCat.{u} k) x y) f

theorem act_comp {x y z : D} (f : x ⟶[ModuleCat.{u} k] y) (g : y ⟶[ModuleCat.{u} k] z)
    (w : P.obj (op z)) : act P (comp f g) w = act P f (act P g w) := by
  have h : (P.map (op z) (op x)).hom (comp f g : x ⟶[ModuleCat.{u} k] z) =
      ((P.map (op z) (op y)).hom g : P.obj (op z) ⟶ P.obj (op y)) ≫
        ((P.map (op y) (op x)).hom f : P.obj (op y) ⟶ P.obj (op x)) :=
    ConcreteCategory.congr_hom (P.map_comp (op z) (op y) (op x)) (g ⊗ₜ[k] f)
  exact congrArg (fun h : P.obj (op z) ⟶ P.obj (op x) => h.hom w) h

theorem act_add_right {x y : D} (f : x ⟶[ModuleCat.{u} k] y) (v w : P.obj (op y)) :
    act P f (v + w) = act P f v + act P f w :=
  map_add ((P.map (op y) (op x)).hom f : P.obj (op y) ⟶ P.obj (op x)).hom v w

theorem act_smul_right {x y : D} (f : x ⟶[ModuleCat.{u} k] y) (r : k) (w : P.obj (op y)) :
    act P f (r • w) = r • act P f w :=
  map_smul ((P.map (op y) (op x)).hom f : P.obj (op y) ⟶ P.obj (op x)).hom r w

/-! ### From a right adjoint to a dual basis -/

variable (P) in
/-- A finite dual basis of a presheaf of modules. -/
structure DualBasis where
  /-- The index set. -/
  ι : Type u
  /-- The index set is finite. -/
  fintype : Fintype ι
  /-- The object at which a basis element lies. -/
  obj : ι → D
  /-- The basis elements. -/
  elt (i : ι) : P.obj (op (obj i))
  /-- The coordinates of an element. -/
  coord (i : ι) (c : D) : P.obj (op c) →ₗ[k] (c ⟶[ModuleCat.{u} k] obj i)
  /-- The coordinates are natural. -/
  coord_act (i : ι) {c c' : D} (f : c ⟶[ModuleCat.{u} k] c') (p : P.obj (op c')) :
    coord i c (act P f p) = comp f (coord i c' p)
  /-- An element is the sum of the restrictions of the basis elements along its coordinates. -/
  sum_act (c : D) (p : P.obj (op c)) : ∑ i, act P (coord i c p) (elt i) = p

/-- A presheaf that has a right adjoint as a profunctor has a finite dual basis. -/
theorem nonempty_dualBasis (h : P.HasProfunctorRightAdjoint) : Nonempty (DualBasis P) := by
  obtain ⟨Q, E, unit, counit, hE, -, h₂, hP, -⟩ := h
  let leg (s : Σ c : D, Q.obj c × P.obj (op c)) : E.pt :=
    (MonoidalClosed.uncurry (E.ι s.1)).hom (s.2.1 ⊗ₜ[k] s.2.2)
  let S := Submodule.span k (Set.range leg)
  have hmem : unit.hom (1 : k) ∈ S := by
    have h : ModuleCat.ofHom S.mkQ = (0 : E.pt ⟶ ModuleCat.of k (E.pt ⧸ S)) :=
      hE.hom_ext fun d => ModuleCat.MonoidalCategory.tensor_ext fun q x =>
        (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨⟨d, q, x⟩, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero S).1 (ConcreteCategory.congr_hom h (unit.hom (1 : k)))
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  refine ⟨{
    ι := l.support
    fintype := inferInstance
    obj s := s.1.1
    elt s := l s.1 • s.1.2.2
    coord s c :=
      (counit c s.1.1).hom ∘ₗ (TensorProduct.mk k (P.obj (op c)) (Q.obj s.1.1)).flip s.1.2.1
    coord_act s c c' f p :=
      ConcreteCategory.congr_hom (h₂ c c' s.1.1) (f ⊗ₜ[k] (p ⊗ₜ[k] s.1.2.1))
    sum_act c p := ?_ }⟩
  obtain ⟨a, ha, hu⟩ := hP c
  have h₁ (s : Σ c : D, Q.obj c × P.obj (op c)) : a.hom (p ⊗ₜ[k] leg s) =
      act P ((counit c s.1).hom (p ⊗ₜ[k] s.2.1)) s.2.2 :=
    ConcreteCategory.congr_hom (ha s.1) (p ⊗ₜ[k] (s.2.1 ⊗ₜ[k] s.2.2))
  have h₃ : a.hom (p ⊗ₜ[k] unit.hom (1 : k)) = p := ConcreteCategory.congr_hom hu p
  have h₄ : a.hom (p ⊗ₜ[k] unit.hom (1 : k)) =
      ∑ s : l.support, l s.1 • a.hom (p ⊗ₜ[k] leg s.1) := by
    rw [← hl, Finsupp.sum, ← Finset.sum_coe_sort, tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [tmul_smul, map_smul]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (h₄.symm.trans h₃)
  exact (act_smul_right _ _ _).trans (congrArg (l s.1 • ·) (h₁ s.1).symm)

/-! ### The right adjoint of a presheaf with a dual basis -/

variable (P) in
/-- The module of the natural maps from a presheaf to the one represented by `c`. -/
def dualSubmodule (c : D) :
    Submodule k (∀ a : D, P.obj (op a) →ₗ[k] (a ⟶[ModuleCat.{u} k] c)) where
  carrier := {ψ | ∀ (a b : D) (f : a ⟶[ModuleCat.{u} k] b) (p : P.obj (op b)),
    ψ a (act P f p) = comp f (ψ b p)}
  add_mem' hψ hφ a b f p :=
    (congrArg₂ (· + ·) (hψ a b f p) (hφ a b f p)).trans (comp_add f _ _).symm
  zero_mem' _ _ f _ := (comp_zero f).symm
  smul_mem' r _ hψ a b f p := (congrArg (r • ·) (hψ a b f p)).trans (comp_smul f r _).symm

/-- The composition of a natural map to a representable presheaf with a morphism. -/
def postcomp {c d : D} (g : c ⟶[ModuleCat.{u} k] d) :
    dualSubmodule P c →ₗ[k] dualSubmodule P d where
  toFun ψ := ⟨fun a => {
      toFun p := comp (ψ.1 a p) g
      map_add' p q := by rw [map_add, add_comp]
      map_smul' r p := by rw [map_smul, smul_comp]; rfl },
    fun a b f p => (congrArg (comp · g) (ψ.2 a b f p)).trans (comp_assoc f _ g)⟩
  map_add' ψ φ := Subtype.ext (funext fun a => LinearMap.ext fun p =>
    add_comp (ψ.1 a p) (φ.1 a p) g)
  map_smul' r ψ := Subtype.ext (funext fun a => LinearMap.ext fun p => smul_comp r (ψ.1 a p) g)

variable (P) in
/-- The natural maps from a presheaf to the representable ones, as a copresheaf. -/
def dual : EnrichedFunctor (ModuleCat.{u} k) D (ModuleCat.{u} k) where
  obj c := ModuleCat.of k (dualSubmodule P c)
  map _ _ := ModuleCat.ofHom {
    toFun g := ModuleCat.ofHom (postcomp g)
    map_add' g h := ModuleCat.hom_ext (LinearMap.ext fun ψ => Subtype.ext (funext fun a =>
      LinearMap.ext fun p => comp_add (ψ.1 a p) g h))
    map_smul' r g := ModuleCat.hom_ext (LinearMap.ext fun ψ => Subtype.ext (funext fun a =>
      LinearMap.ext fun p => comp_smul (ψ.1 a p) r g)) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext_ring (ModuleCat.hom_ext (LinearMap.ext fun ψ =>
    Subtype.ext (funext fun a => LinearMap.ext fun p =>
      (comp_id (ψ.1 a p)).trans (one_smul k (ψ.1 a p)).symm))))
  map_comp _ _ _ := ModuleCat.MonoidalCategory.tensor_ext fun g h => ModuleCat.hom_ext
    (LinearMap.ext fun ψ => Subtype.ext (funext fun a => LinearMap.ext fun p =>
      (comp_assoc (ψ.1 a p) g h).symm))

variable (P) in
/-- The module of the natural endomorphisms of a presheaf. -/
def endSubmodule : Submodule k (∀ a : D, P.obj (op a) →ₗ[k] P.obj (op a)) where
  carrier := {θ | ∀ (a b : D) (f : a ⟶[ModuleCat.{u} k] b) (p : P.obj (op b)),
    θ a (act P f p) = act P f (θ b p)}
  add_mem' hθ hη a b f p :=
    (congrArg₂ (· + ·) (hθ a b f p) (hη a b f p)).trans (act_add_right f _ _).symm
  zero_mem' a b f _ :=
    (map_zero ((P.map (op b) (op a)).hom f : P.obj (op b) ⟶ P.obj (op a)).hom).symm
  smul_mem' r _ hθ a b f p := (congrArg (r • ·) (hθ a b f p)).trans (act_smul_right f r _).symm

/-- The natural endomorphism `p ↦ (ψ p)^* x` that an element `x` of a presheaf at `d` and a natural
map `ψ` to the presheaf represented by `d` give. -/
def pair {d : D} (x : P.obj (op d)) (ψ : dualSubmodule P d) : endSubmodule P :=
  ⟨fun a => {
      toFun p := act P (ψ.1 a p) x
      map_add' p q := by rw [map_add, act_add]
      map_smul' r p := by rw [map_smul, act_smul]; rfl },
    fun a b f p => (congrArg (act P · x) (ψ.2 a b f p)).trans (act_comp f _ x)⟩

variable (P) in
/-- The natural endomorphisms, as a cowedge under a presheaf and the copresheaf of its natural maps
to representable presheaves. -/
def dualCowedge : EnrichedCowedge P (dual P) where
  pt := ModuleCat.of k (endSubmodule P)
  ι _ := ModuleCat.ofHom {
    toFun x := ModuleCat.ofHom {
      toFun := pair x
      map_add' ψ φ := Subtype.ext (funext fun a => LinearMap.ext fun p =>
        act_add (ψ.1 a p) (φ.1 a p) x)
      map_smul' r ψ := Subtype.ext (funext fun a => LinearMap.ext fun p =>
        act_smul r (ψ.1 a p) x) }
    map_add' x y := ModuleCat.hom_ext (LinearMap.ext fun ψ => Subtype.ext (funext fun a =>
      LinearMap.ext fun p => act_add_right (ψ.1 a p) x y))
    map_smul' r x := ModuleCat.hom_ext (LinearMap.ext fun ψ => Subtype.ext (funext fun a =>
      LinearMap.ext fun p => act_smul_right (ψ.1 a p) r x)) }
  condition _ _ := ModuleCat.MonoidalCategory.tensor_ext fun f x => ModuleCat.hom_ext
    (LinearMap.ext fun ψ => Subtype.ext (funext fun a => LinearMap.ext fun p =>
      (act_comp (ψ.1 a p) f x).symm))

namespace DualBasis

variable (B : DualBasis P)

instance : Fintype B.ι := B.fintype

/-- A coordinate, as a natural map to a representable presheaf. -/
def coordElt (i : B.ι) : dualSubmodule P (B.obj i) :=
  ⟨B.coord i, fun _ _ f p => B.coord_act i f p⟩

/-- A natural map to a representable presheaf is a combination of the coordinates. -/
theorem sum_postcomp {c : D} (ψ : dualSubmodule P c) :
    ∑ i, postcomp (ψ.1 (B.obj i) (B.elt i)) (B.coordElt i) = ψ := by
  refine Subtype.ext (funext fun a => LinearMap.ext fun p => ?_)
  have h := congrArg (ψ.1 a) (B.sum_act a p)
  rw [map_sum] at h
  rw [Submodule.coe_sum, Finset.sum_apply, LinearMap.sum_apply, ← h]
  exact Finset.sum_congr rfl fun i _ => (ψ.2 a (B.obj i) (B.coord i a p) (B.elt i)).symm

/-- A natural endomorphism is a finite sum of those given by pairs. -/
theorem sum_pair (θ : endSubmodule P) :
    ∑ i, pair (θ.1 (B.obj i) (B.elt i)) (B.coordElt i) = θ := by
  refine Subtype.ext (funext fun a => LinearMap.ext fun p => ?_)
  have h := congrArg (θ.1 a) (B.sum_act a p)
  rw [map_sum] at h
  rw [Submodule.coe_sum, Finset.sum_apply, LinearMap.sum_apply, ← h]
  exact Finset.sum_congr rfl fun i _ => (θ.2 a (B.obj i) (B.coord i a p) (B.elt i)).symm

/-- The value of a natural endomorphism at a basis element. -/
def evalElt (i : B.ι) : endSubmodule P →ₗ[k] P.obj (op (B.obj i)) where
  toFun θ := θ.1 (B.obj i) (B.elt i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a linear map at a coordinate. -/
def evalCoord (i : B.ι) (m : ModuleCat.{u} k) :
    (ihom ((dual P).obj (B.obj i))).obj m →ₗ[k] m where
  toFun h := h.hom (B.coordElt i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include B in
/-- For a presheaf with a finite dual basis, the natural endomorphisms are the coend of the presheaf
and the copresheaf of its natural maps to representable presheaves. -/
theorem isUniversal_dualCowedge : (dualCowedge P).IsUniversal := by
  intro m A φ hφ
  let L : TensorProduct k (endSubmodule P) A →ₗ[k] m :=
    ∑ i, B.evalCoord i m ∘ₗ (φ (B.obj i)).hom ∘ₗ LinearMap.rTensor A (B.evalElt i)
  let g : A ⟶ (ihom (dualCowedge P).pt).obj m := MonoidalClosed.curry (ModuleCat.ofHom L)
  have hg (t : A) (θ : endSubmodule P) : (g.hom t).hom θ =
      ∑ i, ((φ (B.obj i)).hom (θ.1 (B.obj i) (B.elt i) ⊗ₜ[k] t)).hom (B.coordElt i) :=
    LinearMap.sum_apply _ _ _
  have hφ' {d d' : D} (f : d ⟶[ModuleCat.{u} k] d') (x : P.obj (op d')) (t : A)
      (ψ : dualSubmodule P d) : ((φ d).hom (act P f x ⊗ₜ[k] t)).hom ψ =
        ((φ d').hom (x ⊗ₜ[k] t)).hom (postcomp f ψ) :=
    congrArg (fun h : (dual P).obj d ⟶ m => h.hom ψ)
      (ConcreteCategory.congr_hom (hφ d d') (f ⊗ₜ[k] (x ⊗ₜ[k] t)))
  refine ⟨g, fun d => ?_, fun g' hg' => ?_⟩
  · refine ModuleCat.MonoidalCategory.tensor_ext fun x t => ModuleCat.hom_ext
      (LinearMap.ext fun ψ => (hg t (pair x ψ)).trans ?_)
    refine (Finset.sum_congr rfl fun i _ =>
      hφ' (ψ.1 (B.obj i) (B.elt i)) x t (B.coordElt i)).trans ?_
    exact (map_sum ((φ d).hom (x ⊗ₜ[k] t)).hom _ _).symm.trans
      (congrArg ((φ d).hom (x ⊗ₜ[k] t)).hom (B.sum_postcomp ψ))
  · refine ModuleCat.hom_ext (LinearMap.ext fun t => ModuleCat.hom_ext
      (LinearMap.ext fun θ => Eq.trans ?_ (hg t θ).symm))
    let h : endSubmodule P →ₗ[k] m := (g'.hom t).hom
    have h₁ : h θ = ∑ i, h (pair (θ.1 (B.obj i) (B.elt i)) (B.coordElt i)) := by
      rw [← map_sum, B.sum_pair θ]
    refine h₁.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun h : (dual P).obj (B.obj i) ⟶ m => h.hom (B.coordElt i))
      (ConcreteCategory.congr_hom (hg' (B.obj i)) (θ.1 (B.obj i) (B.elt i) ⊗ₜ[k] t))

include B in
/-- A presheaf with a finite dual basis has a right adjoint as a profunctor. -/
theorem hasProfunctorRightAdjoint : P.HasProfunctorRightAdjoint := by
  let counit (c' c : D) : P.obj (op c') ⊗ (dual P).obj c ⟶ (c' ⟶[ModuleCat.{u} k] c) :=
    ModuleCat.ofHom (TensorProduct.lift {
      toFun p := {
        toFun ψ := ψ.1 c' p
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      map_add' p q := LinearMap.ext fun ψ => map_add (ψ.1 c') p q
      map_smul' r p := LinearMap.ext fun ψ => map_smul (ψ.1 c') r p })
  refine ⟨dual P, dualCowedge P, ModuleCat.ofHom (LinearMap.toSpanSingleton k _
    (⟨fun _ => LinearMap.id, fun _ _ _ _ => rfl⟩ : endSubmodule P)), counit,
    B.isUniversal_dualCowedge, fun c' c₁ c₂ => ?_, fun c₁ c₂ c => ?_, fun c' => ?_, fun c => ?_⟩
  · exact ModuleCat.MonoidalCategory.tensor_ext₃' fun p ψ g => rfl
  · exact ModuleCat.MonoidalCategory.tensor_ext₃ fun f p ψ => ψ.2 c₁ c₂ f p
  · refine ⟨ModuleCat.ofHom (TensorProduct.lift {
      toFun p := {
        toFun θ := θ.1 c' p
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      map_add' p q := LinearMap.ext fun θ => map_add (θ.1 c') p q
      map_smul' r p := LinearMap.ext fun θ => map_smul (θ.1 c') r p }), fun c => ?_, ?_⟩
    · exact ModuleCat.MonoidalCategory.tensor_ext₃ fun p ψ x => rfl
    · exact ModuleCat.hom_ext (LinearMap.ext fun p => one_smul k p)
  · refine ⟨ModuleCat.ofHom (TensorProduct.lift {
      toFun θ := {
        toFun ψ := ⟨fun a => ψ.1 a ∘ₗ θ.1 a, fun a b f p =>
          (congrArg (ψ.1 a) (θ.2 a b f p)).trans (ψ.2 a b f (θ.1 b p))⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      map_add' θ η := LinearMap.ext fun ψ => Subtype.ext (funext fun a => LinearMap.ext fun p =>
        map_add (ψ.1 a) (θ.1 a p) (η.1 a p))
      map_smul' r θ := LinearMap.ext fun ψ => Subtype.ext (funext fun a => LinearMap.ext fun p =>
        map_smul (ψ.1 a) r (θ.1 a p)) }), fun c'' => ?_, ?_⟩
    · exact ModuleCat.MonoidalCategory.tensor_ext₃' fun χ x ψ => Subtype.ext (funext fun a =>
        LinearMap.ext fun p => ψ.2 a c'' (χ.1 a p) x)
    · exact ModuleCat.hom_ext (LinearMap.ext fun ψ => Subtype.ext (funext fun a =>
        LinearMap.ext fun p => congrArg (ψ.1 a) (one_smul k p)))

end DualBasis

/-- A presheaf of modules has a right adjoint as a profunctor exactly if it has a finite dual
basis. -/
theorem hasProfunctorRightAdjoint_iff : P.HasProfunctorRightAdjoint ↔ Nonempty (DualBasis P) :=
  ⟨nonempty_dualBasis, fun ⟨B⟩ => B.hasProfunctorRightAdjoint⟩

end Supplements.CauchyAgreement
