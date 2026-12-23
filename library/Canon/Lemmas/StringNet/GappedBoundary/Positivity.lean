/-
The vacuum coefficient of inserted plaquette loops is positive.
-/
import Canon.Lemmas.StringNet.GappedBoundary.VacuumState
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Positivity of the vacuum coefficient

For a colouring of the plaquettes by classes of simple objects the vacuum spins with the loops
inserted are the insertions of the colours at the unitors. With positive dimensions every term
of the resolved insertion has a nonnegative vacuum coefficient, and for the trivial colouring
some term a positive one.

* `StringNet.SurfaceLattice.colouredUnitor`, `colouredBoundaryUnitor`: a unitor with loops
  inserted.
* `StringNet.SurfaceLattice.vacuumFun_term_eq`: the coefficient of a term between vacuum labels.
* `StringNet.SurfaceLattice.vacuumFun_resolved_nonneg`,
  `StringNet.SurfaceLattice.vacuumFun_resolved_pos`: positivity.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat GappedBoundary
open PivotalCategoryB (scalarDim)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M]

section Vertex

/-- The unitor at a bulk vertex with loops of the colours of the three plaquettes inserted, the
colours being read from the edges. -/
def colouredUnitor (split : Bool) {lA rA lB rB lC rC a b c : C} (h1 : lA = lB) (h2 : rB = lC)
    (h3 : rA = rC) (xa : a ≅ 𝟙_ C) (xb : b ≅ 𝟙_ C) (xc : c ≅ 𝟙_ C) :
    bulkSpin k split (bulkEdge lA rA a) (bulkEdge lB rB b) (bulkEdge lC rC c) :=
  match split with
  | true => splitInsert lA lC rA (splitUnitor xa xb xc) ≫
      (bulkMap (eqToHom h1) (eqToHom h2) (𝟙 b) ⊗ₘ bulkMap (𝟙 lC) (eqToHom h3.symm) (𝟙 c))
  | false => (bulkMap (eqToHom h1.symm) (eqToHom h2.symm) (𝟙 b) ⊗ₘ
      bulkMap (𝟙 lC) (eqToHom h3) (𝟙 c)) ≫ mergeInsert lA lC rA (mergeUnitor xa xb xc)

/-- The unitor at a boundary vertex with loops of the colours of the two plaquettes inserted,
`B` before the vertex and `A` after it. -/
def colouredBoundaryUnitor (split : Bool) {l r A B a : C} (y : M)
    (hl : l = if split then B else A) (hr : r = if split then A else B) (xa : a ≅ 𝟙_ C) :
    boundarySpin k split (bulkEdge l r a) (B ⊙ₗ y) (A ⊙ₗ y) :=
  match split with
  | true => outInsert B A ((λₗ[C] y).inv ≫ xa.inv ⊵ₗ y) ≫
      (bulkMap (eqToHom (hl.trans (if_pos rfl)).symm) (eqToHom (hr.trans (if_pos rfl))) (𝟙 a)
        ⊙ₗₘ 𝟙 (A ⊙ₗ y))
  | false => (bulkMap (eqToHom (hl.trans (if_neg Bool.false_ne_true)))
      (eqToHom (hr.trans (if_neg Bool.false_ne_true)).symm) (𝟙 a) ⊙ₗₘ 𝟙 (B ⊙ₗ y)) ≫
        inInsert A B (xa.hom ⊵ₗ y ≫ (λₗ[C] y).hom)

variable (k) in
/-- The weight of a vertex: the inverse dimension of its colour where the edge splits. -/
def vertexWeight (split : Bool) (s : C) : k :=
  bif split then (scalarDim k s)⁻¹ else 1

variable (hu : UnitScalar k C)

omit [IsFusion k C] in
/-- **The coefficient of a bulk vertex with loops inserted and vacuum components.** -/
theorem unitorCoeff_colouredUnitor (split : Bool) {lA rA lB rB lC rC A B D a b c : C}
    (hA : lA = rA) (hB : lB = rB) (hC : lC = rC) (h1 : lA = lB) (h2 : rB = lC) (h3 : rA = rC)
    (hd : scalarDim k lA ≠ 0) (ua : A ≅ 𝟙_ C) (ub : B ≅ 𝟙_ C) (uc : D ≅ 𝟙_ C) (xa : a ≅ 𝟙_ C)
    (xb : b ≅ 𝟙_ C) (xc : c ≅ 𝟙_ C) {iA : A ⟶ bulkEdge lA rA a} {pA : bulkEdge lA rA a ⟶ A}
    {iB : B ⟶ bulkEdge lB rB b} {pB : bulkEdge lB rB b ⟶ B} {iC : D ⟶ bulkEdge lC rC c}
    {pC : bulkEdge lC rC c ⟶ D} {α₀ β₀ α₁ β₁ α₂ β₂ : k}
    (h₀ : iA = α₀ • vacIn ua xa hA) (h₀' : pA = β₀ • vacOut k ua xa hA)
    (h₁ : iB = α₁ • vacIn ub xb hB) (h₁' : pB = β₁ • vacOut k ub xb hB)
    (h₂ : iC = α₂ • vacIn uc xc hC) (h₂' : pC = β₂ • vacOut k uc xc hC) :
    unitorCoeff hu split ua ub uc
        (bulkSandwich k split (iA, pA) (iB, pB) (iC, pC)
          (colouredUnitor (k := k) split h1 h2 h3 xa xb xc)) =
      (bif !split then β₀ else α₀) * (bif split then β₁ else α₁) * (bif split then β₂ else α₂) *
        vertexWeight k split lA := by
  subst h₀ h₀' h₁ h₁' h₂ h₂'
  have hs₁ : ∀ {P Q P' Q' : C} (r : k) (f : P ⟶ Q) (g : P' ⟶ Q'),
      (r • f ⊗ₘ g) = r • (f ⊗ₘ g) := fun r f g => by simp [tensorHom_def]
  have hs₂ : ∀ {P Q P' Q' : C} (r : k) (f : P ⟶ Q) (g : P' ⟶ Q'),
      (f ⊗ₘ r • g) = r • (f ⊗ₘ g) := fun r f g => by simp [tensorHom_def]
  cases split
  · change mergeCoeff hu ua ub uc ((α₁ • vacIn ub xb hB ⊗ₘ α₂ • vacIn uc xc hC) ≫
      ((bulkMap (eqToHom h1.symm) (eqToHom h2.symm) (𝟙 b) ⊗ₘ bulkMap (𝟙 lC) (eqToHom h3) (𝟙 c)) ≫
        mergeInsert lA lC rA (mergeUnitor xa xb xc)) ≫ (β₀ • vacOut k ua xa hA)) = _
    simp only [hs₁, hs₂, Linear.comp_smul, Linear.smul_comp, map_smul,
      smul_eq_mul]
    rw [mergeCoeff_eq hu hA hB hC h1.symm h2.symm h3 hd]
    simp only [Bool.not_false, cond_true, cond_false, vertexWeight]
    ring
  · change splitCoeff hu ua ub uc ((α₀ • vacIn ua xa hA) ≫
      (splitInsert lA lC rA (splitUnitor xa xb xc) ≫
        (bulkMap (eqToHom h1) (eqToHom h2) (𝟙 b) ⊗ₘ bulkMap (𝟙 lC) (eqToHom h3.symm) (𝟙 c))) ≫
          (β₁ • vacOut k ub xb hB ⊗ₘ β₂ • vacOut k uc xc hC)) = _
    simp only [hs₁, hs₂, Linear.comp_smul, Linear.smul_comp, map_smul,
      smul_eq_mul]
    rw [splitCoeff_eq hu hA hB hC h1 h2 h3 hd]
    simp only [Bool.not_true, cond_true, cond_false, vertexWeight]
    ring

variable {y : M} (hy : Function.Bijective (algebraMap k (End y)))

omit [IsLocallyFinite k M] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- **The coefficient of a boundary vertex with loops inserted and a vacuum component.** -/
theorem unitorBoundaryCoeff_colouredBoundaryUnitor (split : Bool) {l r A B D a : C} {mb ma : M}
    (hlr : l = r) (hl : l = if split then B else A) (hr : r = if split then A else B) (hBA : B = A)
    (ua : D ≅ 𝟙_ C) (xa : a ≅ 𝟙_ C) (vb : mb ≅ y) (va : ma ≅ y) {i : D ⟶ bulkEdge l r a}
    {p : bulkEdge l r a ⟶ D} {α β : k} (hi : i = α • vacIn ua xa hlr)
    (hp : p = β • vacOut k ua xa hlr) (j : mb ⟶ B ⊙ₗ y) (p₁ : B ⊙ₗ y ⟶ mb) (j₂ : ma ⟶ A ⊙ₗ y)
    (q : A ⊙ₗ y ⟶ ma) :
    unitorBoundaryCoeff hy split ua vb va
        (boundarySandwich k split (i, p) (j, p₁) (j₂, q)
          (colouredBoundaryUnitor (k := k) split y hl hr xa)) =
      (bif split then β else α) * (vertexWeight k split l * bdryEntry k hBA vb va j q) := by
  subst hi hp
  have ht : ∀ {P Q : C} {m n : M} (r : k) (f : P ⟶ Q) (g : m ⟶ n),
      (r • f) ⊙ₗₘ g = r • (f ⊙ₗₘ g) := fun r f g => by
    simp [actionHom_def, ActionLinear.smul_actionHomLeft]
  cases split
  · change inCoeff hy ua vb va (((α • vacIn ua xa hlr) ⊙ₗₘ j) ≫
      ((bulkMap (eqToHom (hl.trans (if_neg Bool.false_ne_true)))
          (eqToHom (hr.trans (if_neg Bool.false_ne_true)).symm) (𝟙 a) ⊙ₗₘ 𝟙 (B ⊙ₗ y)) ≫
        inInsert A B (xa.hom ⊵ₗ y ≫ (λₗ[C] y).hom)) ≫ q) = _
    simp only [ht, Linear.smul_comp, map_smul, smul_eq_mul]
    rw [inCoeff_eq hy hlr]
    simp [vertexWeight]
  · change outCoeff hy ua vb va (j ≫ (outInsert B A ((λₗ[C] y).inv ≫ xa.inv ⊵ₗ y) ≫
      (bulkMap (eqToHom (hl.trans (if_pos rfl)).symm) (eqToHom (hr.trans (if_pos rfl))) (𝟙 a)
        ⊙ₗₘ 𝟙 (A ⊙ₗ y))) ≫ ((β • vacOut k ua xa hlr) ⊙ₗₘ q)) = _
    simp only [ht, Linear.comp_smul, map_smul, smul_eq_mul]
    rw [outCoeff_eq hy hlr]
    simp [vertexWeight]

end Vertex

section Lattice

variable {V W E : Type*} (L : SurfaceLattice V W E) (m₀ : SimpleClass M)
  (c : L.Plaquette → SimpleClass C)

/-- The object on a bulk edge labelled by the unit class between coloured plaquettes. -/
abbrev vacuumEdgeObj (e : E) : C :=
  bulkEdge (c (L.leftPlaquette e)).out (c (L.rightPlaquette e)).out (SimpleClass.unit k C).out

/-- The object on a boundary edge labelled `m₀` next to a coloured plaquette. -/
abbrev vacuumBdryObj (w : W) : M :=
  (c (L.sidePlaquette w)).out ⊙ₗ m₀.out

/-- The unitor at a bulk vertex of the lattice with the loops of a colouring inserted. -/
def colouredVacuumSpin (v : V) :
    bulkSpin k (L.split v) (L.vacuumEdgeObj (k := k) c (L.leg v 0))
      (L.vacuumEdgeObj (k := k) c (L.leg v 1)) (L.vacuumEdgeObj (k := k) c (L.leg v 2)) :=
  colouredUnitor (L.split v) (congrArg (fun p => (c p).out) (L.leftPlaquette_leg_one v).symm)
    (congrArg (fun p => (c p).out) (L.rightPlaquette_leg_one v))
    (congrArg (fun p => (c p).out) (L.rightPlaquette_leg_two v).symm) unitOutIso unitOutIso
    unitOutIso

/-- The unitor at a boundary vertex of the lattice with the loops of a colouring inserted. -/
def colouredVacuumBoundarySpin (w : W) :
    boundarySpin k (L.boundarySplit w) (L.vacuumEdgeObj (k := k) c (L.boundaryLeg w))
      (L.vacuumBdryObj m₀ c (L.next.symm w)) (L.vacuumBdryObj m₀ c w) :=
  colouredBoundaryUnitor (L.boundarySplit w) m₀.out
    ((congrArg (fun p => (c p).out) (L.leftPlaquette_boundaryLeg w)).trans
      (apply_ite (fun w' => (c (L.sidePlaquette w')).out) _ _ _))
    ((congrArg (fun p => (c p).out) (L.rightPlaquette_boundaryLeg w)).trans
      (apply_ite (fun w' => (c (L.sidePlaquette w')).out) _ _ _)) unitOutIso

variable [IsAlgClosed k] [Fintype V] [Fintype W] [Fintype E] {act : V → Prop} {actB : W → Prop}
  (hact : ∀ v, act v) (hactB : ∀ w, actB w)

variable
  (fV : ∀ v, bulkSpin k (L.split v) (SimpleClass.unit k C).out (SimpleClass.unit k C).out
      (SimpleClass.unit k C).out →ₗ[k]
    bulkSpin k (L.split v) (L.vacuumEdgeObj (k := k) c (L.leg v 0))
      (L.vacuumEdgeObj (k := k) c (L.leg v 1)) (L.vacuumEdgeObj (k := k) c (L.leg v 2)))
  (fB : ∀ w, boundarySpin k (L.boundarySplit w) (SimpleClass.unit k C).out m₀.out m₀.out →ₗ[k]
    boundarySpin k (L.boundarySplit w) (L.vacuumEdgeObj (k := k) c (L.boundaryLeg w))
      (L.vacuumBdryObj m₀ c (L.next.symm w)) (L.vacuumBdryObj m₀ c w))
  (gI : ∀ e (y : SimpleClass C), (y.out ⟶ L.vacuumEdgeObj (k := k) c e) →ₗ[k] k)
  (gO : ∀ e (y : SimpleClass C), (L.vacuumEdgeObj (k := k) c e ⟶ y.out) →ₗ[k] k)
  (hI : ∀ w (m : SimpleClass M), (m.out ⟶ L.vacuumBdryObj m₀ c w) →ₗ[k] k)
  (hO : ∀ w (m : SimpleClass M), (L.vacuumBdryObj m₀ c w ⟶ m.out) →ₗ[k] k)
  (hV : ∀ v, fV v (unitorSpin (L.split v) unitOutIso unitOutIso unitOutIso) =
    L.colouredVacuumSpin (k := k) c v)
  (hB : ∀ w, fB w (unitorBoundarySpin m₀.out (L.boundarySplit w) (unitOutIso (k := k))) =
    L.colouredVacuumBoundarySpin m₀ c w)
  (DC : ∀ X : C, Semisimple.Decomposition (fun a : SimpleClass C => a.out) X)
  (DM : ∀ X : M, Semisimple.Decomposition (fun a : SimpleClass M => a.out) X)
  (i : ∀ e, Fin (DC (L.vacuumEdgeObj (k := k) c e)).n)
  (j : ∀ w, Fin (DM (L.vacuumBdryObj m₀ c w)).n)

open Classical in
include hact hactB hV hB in
/-- **The coefficient of a term between vacuum labels**: a product of inverse dimensions and of
entries `0` or `1`. -/
theorem vacuumFun_term_eq (hd : ∀ x : SimpleClass C, scalarDim k x.out ≠ 0)
    (hc : ∀ e, c (L.leftPlaquette e) = c (L.rightPlaquette e))
    (hi : ∀ e, (DC (L.vacuumEdgeObj (k := k) c e)).idx (i e) = SimpleClass.unit k C)
    (hj : ∀ w, (DM (L.vacuumBdryObj m₀ c w)).idx (j w) = m₀) :
    vacuumFun k C L m₀
        (insertionTerm act actB
          (⟨_, _, fV, fB, gI, gO, hI, hO⟩ : L.Insertion k C M (vacuumLabels k C m₀))
          (fun e => (DC _).idx (i e), fun w => (DM _).idx (j w)) (fun e => (DC _).ι (i e))
          (fun e => (DC _).π (i e)) (fun w => (DM _).ι (j w)) (fun w => (DM _).π (j w))
          (vacuum k C L m₀)) =
      (∏ v, vertexWeight k (L.split v) (c (L.leftPlaquette (L.leg v 0))).out) *
        ∏ w, vertexWeight k (L.boundarySplit w) (c (L.leftPlaquette (L.boundaryLeg w))).out *
          if HEq (j (L.next.symm w)) (j w) then (1 : k) else 0 := by
  have := IsLocallyFinite.hasKernels k C
  choose a b hab ha hb using fun e => exists_smul_vac (l := (c (L.leftPlaquette e)).out)
    IsFusion.unit_end (unitOutIso (k := k)) (DC (L.vacuumEdgeObj (k := k) c e))
    (congrArg SimpleClass.out (hc e)) (hd _) (i e) (hi e)
  let end' : E → Bool → k := fun e s => bif s then b e else a e
  rw [vacuumFun_insertionTerm L m₀ hact hactB _ _ hi hj]
  refine (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun v _ => (?_ : _ = end' (L.leg v 0) (!L.split v) *
      end' (L.leg v 1) (L.split v) * end' (L.leg v 2) (L.split v) *
        vertexWeight k (L.split v) (c (L.leftPlaquette (L.leg v 0))).out))
    (Finset.prod_congr rfl fun w _ => (?_ : _ = end' (L.boundaryLeg w) (L.boundarySplit w) *
      (vertexWeight k (L.boundarySplit w) (c (L.leftPlaquette (L.boundaryLeg w))).out *
        if HEq (j (L.next.symm w)) (j w) then (1 : k) else 0)))).trans ?_
  · rw [hV]
    exact unitorCoeff_colouredUnitor IsFusion.unit_end _ (congrArg SimpleClass.out (hc _))
      (congrArg SimpleClass.out (hc _)) (congrArg SimpleClass.out (hc _)) _ _ _ (hd _) _ _ _ _ _ _
      (ha _) (hb _) (ha _) (hb _) (ha _) (hb _)
  · rw [hB]
    have hs : c (L.sidePlaquette (L.next.symm w)) = c (L.sidePlaquette w) := by
      have h := hc (L.boundaryLeg w)
      rw [leftPlaquette_boundaryLeg, rightPlaquette_boundaryLeg] at h
      cases hsp : L.boundarySplit w <;> simp [hsp] at h
      exacts [h.symm, h]
    refine (unitorBoundaryCoeff_colouredBoundaryUnitor _ _ (congrArg SimpleClass.out (hc _)) _ _
      (congrArg SimpleClass.out hs) _ _ _ _ (ha _) (hb _) _ _ _ _).trans ?_
    exact congrArg (fun t => end' _ _ * (vertexWeight k _ _ * t))
      (bdryEntry_decomp m₀ (IsLocallyFinite.bijective_algebraMap_end k m₀.out) DM _ _ _ (hj _)
        (hj _))
  · have h : (∏ v, end' (L.leg v 0) (!L.split v) * end' (L.leg v 1) (L.split v) *
        end' (L.leg v 2) (L.split v)) * ∏ w, end' (L.boundaryLeg w) (L.boundarySplit w) = 1 :=
      (L.prod_ends end').trans (Finset.prod_eq_one fun e _ => by simp [end', mul_comm, hab e])
    simp only [Finset.prod_mul_distrib] at h ⊢
    linear_combination ((∏ v, vertexWeight k (L.split v) (c (L.leftPlaquette (L.leg v 0))).out) *
      ((∏ w, vertexWeight k (L.boundarySplit w) (c (L.leftPlaquette (L.boundaryLeg w))).out) *
        ∏ w, if HEq (j (L.next.symm w)) (j w) then (1 : k) else 0)) * h

end Lattice

section Positive

open scoped ComplexOrder

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [ActionLinear ℂ C M] [IsLocallyFinite ℂ M] [IsSemisimple M]
  {V W E : Type*} (L : SurfaceLattice V W E) (m₀ : SimpleClass M)
  (c : L.Plaquette → SimpleClass C) [Fintype V] [Fintype W] [Fintype E] [DecidableEq W]
  [DecidableEq E] {act : V → Prop} {actB : W → Prop} (hact : ∀ v, act v) (hactB : ∀ w, actB w)
  (fV : ∀ v, bulkSpin ℂ (L.split v) (SimpleClass.unit ℂ C).out (SimpleClass.unit ℂ C).out
      (SimpleClass.unit ℂ C).out →ₗ[ℂ]
    bulkSpin ℂ (L.split v) (L.vacuumEdgeObj (k := ℂ) c (L.leg v 0))
      (L.vacuumEdgeObj (k := ℂ) c (L.leg v 1)) (L.vacuumEdgeObj (k := ℂ) c (L.leg v 2)))
  (fB : ∀ w, boundarySpin ℂ (L.boundarySplit w) (SimpleClass.unit ℂ C).out m₀.out m₀.out →ₗ[ℂ]
    boundarySpin ℂ (L.boundarySplit w) (L.vacuumEdgeObj (k := ℂ) c (L.boundaryLeg w))
      (L.vacuumBdryObj m₀ c (L.next.symm w)) (L.vacuumBdryObj m₀ c w))
  (gI : ∀ e (y : SimpleClass C), (y.out ⟶ L.vacuumEdgeObj (k := ℂ) c e) →ₗ[ℂ] ℂ)
  (gO : ∀ e (y : SimpleClass C), (L.vacuumEdgeObj (k := ℂ) c e ⟶ y.out) →ₗ[ℂ] ℂ)
  (hI : ∀ w (m : SimpleClass M), (m.out ⟶ L.vacuumBdryObj m₀ c w) →ₗ[ℂ] ℂ)
  (hO : ∀ w (m : SimpleClass M), (L.vacuumBdryObj m₀ c w ⟶ m.out) →ₗ[ℂ] ℂ)
  (hV : ∀ v, fV v (unitorSpin (L.split v) unitOutIso unitOutIso unitOutIso) =
    L.colouredVacuumSpin (k := ℂ) c v)
  (hB : ∀ w, fB w (unitorBoundarySpin m₀.out (L.boundarySplit w) (unitOutIso (k := ℂ))) =
    L.colouredVacuumBoundarySpin m₀ c w)

include hact hactB hV hB

omit [IsSemisimple M] [DecidableEq W] [DecidableEq E] in
/-- **The coefficient of every term is nonnegative.** -/
theorem vacuumFun_term_nonneg (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out)
    (DC : ∀ X : C, Semisimple.Decomposition (fun a : SimpleClass C => a.out) X)
    (DM : ∀ X : M, Semisimple.Decomposition (fun a : SimpleClass M => a.out) X)
    (i : ∀ e, Fin (DC (L.vacuumEdgeObj (k := ℂ) c e)).n)
    (j : ∀ w, Fin (DM (L.vacuumBdryObj m₀ c w)).n) :
    0 ≤ vacuumFun ℂ C L m₀
      (insertionTerm act actB
        (⟨_, _, fV, fB, gI, gO, hI, hO⟩ : L.Insertion ℂ C M (vacuumLabels ℂ C m₀))
        (fun e => (DC _).idx (i e), fun w => (DM _).idx (j w)) (fun e => (DC _).ι (i e))
        (fun e => (DC _).π (i e)) (fun w => (DM _).ι (j w)) (fun w => (DM _).π (j w))
        (vacuum ℂ C L m₀)) := by
  classical
  by_cases h : (∀ e, (DC (L.vacuumEdgeObj (k := ℂ) c e)).idx (i e) = SimpleClass.unit ℂ C) ∧
      ∀ w, (DM (L.vacuumBdryObj m₀ c w)).idx (j w) = m₀
  · have := IsLocallyFinite.hasKernels ℂ C
    have hc : ∀ e, c (L.leftPlaquette e) = c (L.rightPlaquette e) := fun e => by
      by_contra hne
      exact idx_ne_unit (unitOutIso (k := ℂ)) (DC _)
        ⟨fun t => hne (SimpleClass.eq_of_nonempty_out_iso ⟨t⟩).symm⟩ (i e) (h.1 e)
    rw [vacuumFun_term_eq L m₀ c hact hactB fV fB gI gO hI hO hV hB DC DM i j
      (fun x => (hd x).ne') hc h.1 h.2]
    have hw : ∀ (b : Bool) (x : SimpleClass C), 0 ≤ vertexWeight ℂ b x.out := fun b x => by
      cases b <;> simp [vertexWeight, inv_nonneg.2 (hd x).le]
    refine mul_nonneg (Finset.prod_nonneg fun v _ => hw _ _)
      (Finset.prod_nonneg fun w _ => mul_nonneg (hw _ _) ?_)
    split_ifs <;> simp
  · refine (vacuumFun_insertionTerm_eq_zero L m₀ _ _ _ _ _ _ (.inr fun h' => h ?_)).ge
    exact ⟨fun e => congrFun (congrArg Prod.fst h') e, fun w => congrFun (congrArg Prod.snd h') w⟩

/-- **The vacuum coefficient of resolved loops is nonnegative.** -/
theorem vacuumFun_resolved_nonneg (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out) :
    0 ≤ vacuumFun ℂ C L m₀
      (resolved act actB
        (⟨_, _, fV, fB, gI, gO, hI, hO⟩ : L.Insertion ℂ C M (vacuumLabels ℂ C m₀))
        (fun _ => 𝟙 _) (fun _ => 𝟙 _) (vacuum ℂ C L m₀)) := by
  simp only [resolved, sumTerm, Category.comp_id, Category.id_comp, LinearMap.sum_apply, map_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    vacuumFun_term_nonneg L m₀ c hact hactB fV fB gI gO hI hO hV hB hd
      (fun X => (nonempty_decomposition_out ℂ X).some)
      (fun X => (nonempty_decomposition_out ℂ X).some) i j

/-- **For the trivial colouring the vacuum coefficient is positive.** -/
theorem vacuumFun_resolved_pos (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out)
    (hc : ∀ p, c p = SimpleClass.unit ℂ C) :
    0 < vacuumFun ℂ C L m₀
      (resolved act actB
        (⟨_, _, fV, fB, gI, gO, hI, hO⟩ : L.Insertion ℂ C M (vacuumLabels ℂ C m₀))
        (fun _ => 𝟙 _) (fun _ => 𝟙 _) (vacuum ℂ C L m₀)) := by
  classical
  obtain rfl : c = fun _ => SimpleClass.unit ℂ C := funext hc
  have := IsLocallyFinite.hasKernels ℂ C
  have := IsLocallyFinite.hasKernels ℂ M
  let DC := fun X : C => (nonempty_decomposition_out ℂ X).some
  let DM := fun X : M => (nonempty_decomposition_out ℂ X).some
  let one := (SimpleClass.unit ℂ C).out
  obtain ⟨i₀, hi₀⟩ := exists_idx_eq_of_ne_zero (DC (bulkEdge one one one)) (SimpleClass.unit ℂ C)
    (vacIn unitOutIso unitOutIso rfl) (fun h => SimpleClass.id_out_ne_zero (SimpleClass.unit ℂ C)
      (by rw [← vacIn_comp_vacOut (k := ℂ) IsFusion.unit_end (unitOutIso (k := ℂ))
        (unitOutIso (k := ℂ)) (rfl : one = one) (hd _).ne', h, Limits.zero_comp]))
  let t : m₀.out ≅ one ⊙ₗ m₀.out :=
    (λₗ[C] m₀.out).symm ≪≫ ((curriedAction C M).mapIso (unitOutIso (k := ℂ)).symm).app m₀.out
  obtain ⟨j₀, hj₀⟩ := exists_idx_eq_of_ne_zero (DM (one ⊙ₗ m₀.out)) m₀ t.hom
    (fun h => SimpleClass.id_out_ne_zero m₀ (by rw [← t.hom_inv_id, h, Limits.zero_comp]))
  simp only [resolved, sumTerm, Category.comp_id, Category.id_comp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
    ⟨fun _ => i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => ?_)
      ⟨fun _ => j₀, Finset.mem_univ _, ?_⟩⟩
  · exact vacuumFun_term_nonneg L m₀ _ hact hactB fV fB gI gO hI hO hV hB hd DC DM i j
  · exact vacuumFun_term_nonneg L m₀ _ hact hactB fV fB gI gO hI hO hV hB hd DC DM (fun _ => i₀) j
  · refine lt_of_lt_of_eq ?_ (vacuumFun_term_eq L m₀ _ hact hactB fV fB gI gO hI hO hV hB DC DM
      (fun _ => i₀) (fun _ => j₀) (fun x => (hd x).ne') (fun _ => rfl) (fun _ => hi₀)
      fun _ => hj₀).symm
    have hw : ∀ (b : Bool) (x : SimpleClass C), 0 < vertexWeight ℂ b x.out := fun b x => by
      cases b <;> simp [vertexWeight, inv_pos.2 (hd x)]
    exact mul_pos (Finset.prod_pos fun v _ => hw _ _)
      (Finset.prod_pos fun w _ => mul_pos (hw _ _) (by simp))

end Positive

end StringNet.SurfaceLattice
