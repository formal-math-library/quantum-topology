/-
The operators of trivial and of isomorphic colourings.
-/
import Canon.Lemmas.StringNet.GappedBoundary.ColourMul
import Canon.Lemmas.StringNet.GappedBoundary.Local

/-!
# Trivial and isomorphic colourings

* `StringNet.SurfaceLattice.colourOperator_congr`: isomorphic colourings give one operator.
* `StringNet.bulkInsert_unitAt`, `boundaryInsert_unitAt`: trivial loops are the unitors.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open BoundaryLattice (endEdgeOf leavesOf)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- The sandwich between identities is the identity. -/
theorem bulkSandwich_id (b : Bool) (A B D : C) :
    bulkSandwich k b (𝟙 A, 𝟙 A) (𝟙 B, 𝟙 B) (𝟙 D, 𝟙 D) = LinearMap.id := by
  cases b
  · refine LinearMap.ext fun (φ : B ⊗ D ⟶ A) => ?_
    change (𝟙 B ⊗ₘ 𝟙 D) ≫ φ ≫ 𝟙 A = φ
    simp
  · refine LinearMap.ext fun (φ : A ⟶ B ⊗ D) => ?_
    change 𝟙 A ≫ φ ≫ (𝟙 B ⊗ₘ 𝟙 D) = φ
    simp

omit [Preadditive C] [Linear k C] in
/-- The sandwich between identities at a boundary vertex is the identity. -/
theorem boundarySandwich_id (b : Bool) (x : C) (m n : M) :
    boundarySandwich k b (𝟙 x, 𝟙 x) (𝟙 m, 𝟙 m) (𝟙 n, 𝟙 n) = LinearMap.id := by
  cases b
  · refine LinearMap.ext fun (φ : x ⊙ₗ m ⟶ n) => ?_
    change (𝟙 x ⊙ₗₘ 𝟙 m) ≫ φ ≫ 𝟙 n = φ
    simp
  · refine LinearMap.ext fun (φ : m ⟶ x ⊙ₗ n) => ?_
    change 𝟙 m ≫ φ ≫ (𝟙 x ⊙ₗₘ 𝟙 n) = φ
    simp

section Scalar

variable [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M] [MonoidalPreadditive C]
  [MonoidalLinear k C] [ActionLinear k C M]

omit [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M] [ActionLinear k C M] in
/-- A sandwich between scalars is a scalar. -/
theorem bulkSandwich_smul_id (b : Bool) (A B D : C) (a₀ c₀ a₁ c₁ a₂ c₂ : k) :
    bulkSandwich k b (a₀ • 𝟙 A, c₀ • 𝟙 A) (a₁ • 𝟙 B, c₁ • 𝟙 B) (a₂ • 𝟙 D, c₂ • 𝟙 D) =
      ((bif b then a₀ else c₀) * (bif b then c₁ else a₁) * (bif b then c₂ else a₂)) •
        LinearMap.id := by
  cases b
  · refine LinearMap.ext fun (φ : B ⊗ D ⟶ A) => ?_
    change ((a₁ • 𝟙 B) ⊗ₘ (a₂ • 𝟙 D)) ≫ φ ≫ (c₀ • 𝟙 A) = (c₀ * a₁ * a₂) • φ
    simp [tensorHom_def, smul_smul]
    ring_nf
  · refine LinearMap.ext fun (φ : A ⟶ B ⊗ D) => ?_
    change (a₀ • 𝟙 A) ≫ φ ≫ ((c₁ • 𝟙 B) ⊗ₘ (c₂ • 𝟙 D)) = (a₀ * c₁ * c₂) • φ
    simp [tensorHom_def, smul_smul]
    ring_nf

omit [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- A sandwich between scalars at a boundary vertex is a scalar. -/
theorem boundarySandwich_smul_id (b : Bool) (x : C) (m n : M) (a c a₁ c₁ a₂ c₂ : k) :
    boundarySandwich k b (a • 𝟙 x, c • 𝟙 x) (a₁ • 𝟙 m, c₁ • 𝟙 m) (a₂ • 𝟙 n, c₂ • 𝟙 n) =
      ((bif b then c else a) * a₁ * c₂) • LinearMap.id := by
  cases b
  · refine LinearMap.ext fun (φ : x ⊙ₗ m ⟶ n) => ?_
    change ((a • 𝟙 x) ⊙ₗₘ (a₁ • 𝟙 m)) ≫ φ ≫ (c₂ • 𝟙 n) = (a * a₁ * c₂) • φ
    simp [actionHom_def, smul_smul, ActionLinear.smul_actionHomLeft,
      ActionLinear.actionHomRight_smul]
    ring_nf
  · refine LinearMap.ext fun (φ : m ⟶ x ⊙ₗ n) => ?_
    change (a₁ • 𝟙 m) ≫ φ ≫ ((c • 𝟙 x) ⊙ₗₘ (c₂ • 𝟙 n)) = (c * a₁ * c₂) • φ
    simp [actionHom_def, smul_smul, ActionLinear.smul_actionHomLeft,
      ActionLinear.actionHomRight_smul]
    ring_nf

open Classical in
/-- A sandwich between representatives, put back among the spins, is the product of its
coefficients times the identification, and vanishes between different labels. -/
theorem single_comp_bulkSandwich (b : Bool) (t t' : Fin 3 → SimpleClass C)
    (f : ∀ i, (t' i).out ⟶ (t i).out) (g : ∀ i, (t i).out ⟶ (t' i).out) :
    (LinearMap.single k (fun t : Fin 3 → SimpleClass C => bulkSpin k b (t 0).out (t 1).out
        (t 2).out) t' ∘ₗ bulkSandwich k b (f 0, g 0) (f 1, g 1) (f 2, g 2) =
      ((bif b then homScalar k _ _ (f 0) else homScalar k _ _ (g 0)) *
        (bif b then homScalar k _ _ (g 1) else homScalar k _ _ (f 1)) *
        (bif b then homScalar k _ _ (g 2) else homScalar k _ _ (f 2))) •
        LinearMap.single k (fun t : Fin 3 → SimpleClass C => bulkSpin k b (t 0).out (t 1).out
          (t 2).out) t) ∧
    (t ≠ t' → (bif b then homScalar k _ _ (f 0) else homScalar k _ _ (g 0)) *
        (bif b then homScalar k _ _ (g 1) else homScalar k _ _ (f 1)) *
        (bif b then homScalar k _ _ (g 2) else homScalar k _ _ (f 2)) = 0) := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  by_cases h : t = t'
  · subst h
    refine ⟨?_, fun h => absurd rfl h⟩
    have e : ∀ i, (f i, g i) = (homScalar k _ _ (f i) • 𝟙 (t i).out,
        homScalar k _ _ (g i) • 𝟙 (t i).out) := fun i =>
      Prod.ext (eq_homScalar_smul k (f i)) (eq_homScalar_smul k (g i))
    rw [e 0, e 1, e 2, bulkSandwich_smul_id, LinearMap.comp_smul, LinearMap.comp_id]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hf : f i = 0 := SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hi) _
    have hg : g i = 0 := SimpleClass.homOrthogonal_out.eq_zero hi _
    have hc : (bif b then homScalar k _ _ (f 0) else homScalar k _ _ (g 0)) *
        (bif b then homScalar k _ _ (g 1) else homScalar k _ _ (f 1)) *
        (bif b then homScalar k _ _ (g 2) else homScalar k _ _ (f 2)) = 0 := by
      fin_cases i <;> cases b <;> simp at hf hg <;> simp [hf, hg]
    refine ⟨?_, fun _ => hc⟩
    rw [hc, zero_smul]
    suffices bulkSandwich k b (f 0, g 0) (f 1, g 1) (f 2, g 2) = 0 by
      rw [this, LinearMap.comp_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hf hg <;>
      rw [hf, hg] <;> cases b
    · exact (SurfaceLattice.isLinearMap_bulkSandwich₀' rfl _ _ _).map_zero
    · exact (SurfaceLattice.isLinearMap_bulkSandwich₀ rfl _ _ _).map_zero
    · exact (SurfaceLattice.isLinearMap_bulkSandwich₁ rfl _ _ _).map_zero
    · exact (SurfaceLattice.isLinearMap_bulkSandwich₁' rfl _ _ _).map_zero
    · exact (SurfaceLattice.isLinearMap_bulkSandwich₂ rfl _ _ _).map_zero
    · exact (SurfaceLattice.isLinearMap_bulkSandwich₂' rfl _ _ _).map_zero

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- The same at a boundary vertex. -/
theorem single_comp_boundarySandwich (b : Bool)
    (t t' : SimpleClass C × SimpleClass M × SimpleClass M)
    (f : t'.1.out ⟶ t.1.out) (g : t.1.out ⟶ t'.1.out) (f₁ : t'.2.1.out ⟶ t.2.1.out)
    (g₁ : t.2.1.out ⟶ t'.2.1.out) (f₂ : t'.2.2.out ⟶ t.2.2.out) (g₂ : t.2.2.out ⟶ t'.2.2.out) :
    (LinearMap.single k (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
        boundarySpin k b t.1.out t.2.1.out t.2.2.out) t' ∘ₗ
        boundarySandwich k b (f, g) (f₁, g₁) (f₂, g₂) =
      ((bif b then homScalar k _ _ g else homScalar k _ _ f) * homScalar k _ _ f₁ *
        homScalar k _ _ g₂) •
        LinearMap.single k (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin k b t.1.out t.2.1.out t.2.2.out) t) ∧
    (t ≠ t' → (bif b then homScalar k _ _ g else homScalar k _ _ f) * homScalar k _ _ f₁ *
        homScalar k _ _ g₂ = 0) := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have : Limits.HasKernels M := IsLocallyFinite.hasKernels k M
  by_cases h : t = t'
  · subst h
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [show (f, g) = (homScalar k _ _ f • 𝟙 t.1.out, homScalar k _ _ g • 𝟙 t.1.out) from
        Prod.ext (eq_homScalar_smul k f) (eq_homScalar_smul k g),
      show (f₁, g₁) = (homScalar k _ _ f₁ • 𝟙 t.2.1.out, homScalar k _ _ g₁ • 𝟙 t.2.1.out) from
        Prod.ext (eq_homScalar_smul k f₁) (eq_homScalar_smul k g₁),
      show (f₂, g₂) = (homScalar k _ _ f₂ • 𝟙 t.2.2.out, homScalar k _ _ g₂ • 𝟙 t.2.2.out) from
        Prod.ext (eq_homScalar_smul k f₂) (eq_homScalar_smul k g₂),
      boundarySandwich_smul_id, LinearMap.comp_smul, LinearMap.comp_id]
  · have h' : t.1 ≠ t'.1 ∨ t.2.1 ≠ t'.2.1 ∨ t.2.2 ≠ t'.2.2 := by
      by_contra hh
      push Not at hh
      exact h (Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2))
    have hc : (bif b then homScalar k _ _ g else homScalar k _ _ f) * homScalar k _ _ f₁ *
        homScalar k _ _ g₂ = 0 := by
      rcases h' with h' | h' | h'
      · cases b <;> simp [SimpleClass.homOrthogonal_out.eq_zero h' g,
          SimpleClass.homOrthogonal_out.eq_zero (Ne.symm h') f]
      · simp [SimpleClass.homOrthogonal_out.eq_zero (Ne.symm h') f₁]
      · simp [SimpleClass.homOrthogonal_out.eq_zero h' g₂]
    refine ⟨?_, fun _ => hc⟩
    rw [hc, zero_smul]
    suffices boundarySandwich k b (f, g) (f₁, g₁) (f₂, g₂) = 0 by
      rw [this, LinearMap.comp_zero]
    rcases h' with h' | h' | h'
    · rw [SimpleClass.homOrthogonal_out.eq_zero h' g,
        SimpleClass.homOrthogonal_out.eq_zero (Ne.symm h') f]
      cases b
      · exact (SurfaceLattice.isLinearMap_boundarySandwich_ι rfl _ _ _).map_zero
      · exact (SurfaceLattice.isLinearMap_boundarySandwich_π rfl _ _ _).map_zero
    · rw [SimpleClass.homOrthogonal_out.eq_zero (Ne.symm h') f₁]
      exact (SurfaceLattice.isLinearMap_boundarySandwich_κ _ _ _).map_zero
    · rw [SimpleClass.homOrthogonal_out.eq_zero h' g₂]
      exact (SurfaceLattice.isLinearMap_boundarySandwich_ρ _ _ _).map_zero

variable [RightRigidCategory C] [PivotalCategoryB C]

omit [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M] in
/-- Trivial loops at a bulk vertex are the unitors. -/
theorem bulkInsert_unitAt (split : Bool) {a b sM q r sR : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C)
    (hM : sM = 𝟙_ C) (hR : sR = 𝟙_ C) (hq : q = 𝟙_ C) (hr : r = 𝟙_ C) (e₁ : a = b) (e₂ : q = sM)
    (e₃ : r = sR) (A B D : C) :
    bulkInsert k split e₁ e₂ e₃ A B D =
      bulkSandwich k split ((bulkUnitAt ha hR A).hom, (bulkUnitAt ha hR A).inv)
        ((bulkUnitAt hb hq B).hom, (bulkUnitAt hb hq B).inv)
        ((bulkUnitAt hM hr D).hom, (bulkUnitAt hM hr D).inv) := by
  have h : bulkSandwich k split ((bulkUnitAt ha hR A).inv, (bulkUnitAt ha hR A).hom)
        ((bulkUnitAt hb hq B).inv, (bulkUnitAt hb hq B).hom)
        ((bulkUnitAt hM hr D).inv, (bulkUnitAt hM hr D).hom) ∘ₗ
      bulkInsert k split e₁ e₂ e₃ A B D = LinearMap.id := by
    cases split
    · exact LinearMap.ext fun φ => mergeAt_unitAt ha hb hM hR hq hr e₁.symm e₂.symm e₃.symm φ
    · exact LinearMap.ext fun φ => splitAt_unitAt ha hb hM hR hq hr e₁ e₂ e₃ φ
  have h' := congrArg (bulkSandwich k split ((bulkUnitAt ha hR A).hom, (bulkUnitAt ha hR A).inv)
    ((bulkUnitAt hb hq B).hom, (bulkUnitAt hb hq B).inv)
    ((bulkUnitAt hM hr D).hom, (bulkUnitAt hM hr D).inv) ∘ₗ ·) h
  simpa only [← LinearMap.comp_assoc, bulkSandwich_comp, pairComp, Iso.hom_inv_id,
    bulkSandwich_id, LinearMap.id_comp, LinearMap.comp_id] using h'

omit [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M] in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Trivial loops at a boundary vertex are the unitors. -/
theorem boundaryInsert_unitAt (split : Bool) {p q B A : C} (hp : p = 𝟙_ C) (hq : q = 𝟙_ C)
    (hB : B = 𝟙_ C) (hA : A = 𝟙_ C) (e₁ : p = bif split then B else A)
    (e₂ : q = bif split then A else B) (x : C) (m n : M) :
    boundaryInsert k split e₁ e₂ x m n =
      boundarySandwich k split ((bulkUnitAt hp hq x).hom, (bulkUnitAt hp hq x).inv)
        ((bdryUnitAt hB m).hom, (bdryUnitAt hB m).inv)
        ((bdryUnitAt hA n).hom, (bdryUnitAt hA n).inv) := by
  have h : boundarySandwich k split ((bulkUnitAt hp hq x).inv, (bulkUnitAt hp hq x).hom)
        ((bdryUnitAt hB m).inv, (bdryUnitAt hB m).hom)
        ((bdryUnitAt hA n).inv, (bdryUnitAt hA n).hom) ∘ₗ
      boundaryInsert k split e₁ e₂ x m n = LinearMap.id := by
    cases split
    · exact LinearMap.ext fun φ => inAt_unitAt hp hq hA hB e₁ e₂.symm φ
    · exact LinearMap.ext fun φ => outAt_unitAt hp hq hA hB e₁.symm e₂ φ
  have h' := congrArg (boundarySandwich k split ((bulkUnitAt hp hq x).hom, (bulkUnitAt hp hq x).inv)
    ((bdryUnitAt hB m).hom, (bdryUnitAt hB m).inv)
    ((bdryUnitAt hA n).hom, (bdryUnitAt hA n).inv) ∘ₗ ·) h
  simpa only [← LinearMap.comp_assoc, boundarySandwich_comp, pairComp, Iso.hom_inv_id,
    boundarySandwich_id, LinearMap.id_comp, LinearMap.comp_id] using h'

end Scalar

section Resolved

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [ActionLinear k C M] {P : Type*} {s u : P → C} (φ : ∀ p, s p ≅ u p)

/-- A resolved insertion of an isomorphic colouring at a bulk vertex. -/
theorem bulkSandwich_comp_bulkInsert_colour (split : Bool) {pa pb pM pq pr pR : P} (h₁ : pa = pb)
    (h₂ : pq = pM) (h₃ : pr = pR) {A B D A' B' D' : C}
    (r₀ : (A' ⟶ bulkEdge (s pa) (s pR) A) × (bulkEdge (s pa) (s pR) A ⟶ A'))
    (r₁ : (B' ⟶ bulkEdge (s pb) (s pq) B) × (bulkEdge (s pb) (s pq) B ⟶ B'))
    (r₂ : (D' ⟶ bulkEdge (s pM) (s pr) D) × (bulkEdge (s pM) (s pr) D ⟶ D')) :
    bulkSandwich k split r₀ r₁ r₂ ∘ₗ
        bulkInsert k split (congrArg s h₁) (congrArg s h₂) (congrArg s h₃) A B D =
      bulkSandwich k split (r₀.1 ≫ (colourIso φ pa pR A).hom, (colourIso φ pa pR A).inv ≫ r₀.2)
          (r₁.1 ≫ (colourIso φ pb pq B).hom, (colourIso φ pb pq B).inv ≫ r₁.2)
          (r₂.1 ≫ (colourIso φ pM pr D).hom, (colourIso φ pM pr D).inv ≫ r₂.2) ∘ₗ
        bulkInsert k split (congrArg u h₁) (congrArg u h₂) (congrArg u h₃) A B D := by
  rw [bulkInsert_colour φ split h₁ h₂ h₃, ← LinearMap.comp_assoc, bulkSandwich_comp]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A resolved insertion of an isomorphic colouring at a boundary vertex. -/
theorem boundarySandwich_comp_boundaryInsert_colour (split : Bool) {pl pr pB pA : P}
    (h₁ : pl = bif split then pB else pA) (h₂ : pr = bif split then pA else pB) {x x' : C}
    {m n m' n' : M} (r : (x' ⟶ bulkEdge (s pl) (s pr) x) × (bulkEdge (s pl) (s pr) x ⟶ x'))
    (r₁ : (m' ⟶ s pB ⊙ₗ m) × (s pB ⊙ₗ m ⟶ m')) (r₂ : (n' ⟶ s pA ⊙ₗ n) × (s pA ⊙ₗ n ⟶ n')) :
    boundarySandwich k split r r₁ r₂ ∘ₗ
        boundaryInsert k split (B := s pB) (A := s pA) (p := s pl) (q := s pr)
          (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) x m n =
      boundarySandwich k split (r.1 ≫ (colourIso φ pl pr x).hom, (colourIso φ pl pr x).inv ≫ r.2)
          (r₁.1 ≫ (φ pB).hom ⊵ₗ m, (φ pB).inv ⊵ₗ m ≫ r₁.2)
          (r₂.1 ≫ (φ pA).hom ⊵ₗ n, (φ pA).inv ⊵ₗ n ≫ r₂.2) ∘ₗ
        boundaryInsert k split (B := u pB) (A := u pA) (p := u pl) (q := u pr)
          (by rw [h₁]; cases split <;> rfl) (by rw [h₂]; cases split <;> rfl) x m n := by
  rw [boundaryInsert_colour φ split h₁ h₂, ← LinearMap.comp_assoc, boundarySandwich_comp]
  rfl

end Resolved

namespace SurfaceLattice

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [IsLocallyFinite k C] [IsLocallyFinite k M]
  {V W E : Type*} {L : SurfaceLattice V W E} {act : V → Prop} {actB : W → Prop}
  {s t : L.Plaquette → C}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [IsLocallyFinite k C] [IsLocallyFinite k M] in
/-- Two terms agree when their factors agree vertex by vertex. -/
theorem insertionTerm_eq_of_vertex {l l' : Labels C M (W := W) (E := E)}
    {I J : L.Insertion k C M l} {act : V → Prop} {actB : W → Prop}
    {ι : ∀ e, (l'.1 e).out ⟶ I.obj e} {π : ∀ e, I.obj e ⟶ (l'.1 e).out}
    {κ : ∀ w, (l'.2 w).out ⟶ I.bdryObj w} {ρ : ∀ w, I.bdryObj w ⟶ (l'.2 w).out}
    {ι' : ∀ e, (l'.1 e).out ⟶ J.obj e} {π' : ∀ e, J.obj e ⟶ (l'.1 e).out}
    {κ' : ∀ w, (l'.2 w).out ⟶ J.bdryObj w} {ρ' : ∀ w, J.bdryObj w ⟶ (l'.2 w).out}
    (hV : ∀ v, act v →
      bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
          (ι (L.leg v 2), π (L.leg v 2)) ∘ₗ I.bulk v =
      bulkSandwich k (L.split v) (ι' (L.leg v 0), π' (L.leg v 0))
        (ι' (L.leg v 1), π' (L.leg v 1)) (ι' (L.leg v 2), π' (L.leg v 2)) ∘ₗ J.bulk v)
    (hB : ∀ w, actB w →
      boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
          (κ (L.next.symm w), ρ (L.next.symm w)) (κ w, ρ w) ∘ₗ I.bdry w =
      boundarySandwich k (L.boundarySplit w) (ι' (L.boundaryLeg w), π' (L.boundaryLeg w))
        (κ' (L.next.symm w), ρ' (L.next.symm w)) (κ' w, ρ' w) ∘ₗ J.bdry w)
    (hx : ∀ v, ¬ act v → ∀ i,
      I.endWeight l' ι π (.inl (v, i)) = J.endWeight l' ι' π' (.inl (v, i)))
    (hW : ∀ w, ¬ actB w → I.endWeight l' ι π (.inr w) = J.endWeight l' ι' π' (.inr w) ∧
      I.bdryEndIn (L.next.symm w) _ (κ (L.next.symm w)) =
          J.bdryEndIn (L.next.symm w) _ (κ' (L.next.symm w)) ∧
        I.bdryEndOut w _ (ρ w) = J.bdryEndOut w _ (ρ' w)) :
    insertionTerm act actB I l' ι π κ ρ = insertionTerm act actB J l' ι' π' κ' ρ' := by
  classical
  unfold insertionTerm
  congr 1 <;> funext j
  · unfold bulkFactor
    split_ifs with h
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply]
      exact congrArg _ (LinearMap.congr_fun (hV j h) _)
    · rw [hx j h 0, hx j h 1, hx j h 2]
  · unfold bdryFactor
    split_ifs with h
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply]
      exact congrArg _ (LinearMap.congr_fun (hB j h) _)
    · rw [(hW j h).1, (hW j h).2.1, (hW j h).2.2]

variable [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- **Isomorphic colourings give one operator.** -/
theorem colourOperator_congr (hs : L.TrivialOutside act actB s) (ht : L.TrivialOutside act actB t)
    (hφ : ∀ p, Nonempty (s p ≅ t p)) :
    (L.colourOperator k C M s act actB : Module.End k (L.Space k C M)) =
      L.colourOperator k C M t act actB := by
  classical
  let φ : ∀ p, s p ≅ t p := fun p =>
    if h : L.Outside act actB p then eqToIso ((hs p h).trans (ht p h).symm) else (hφ p).some
  have φout : ∀ p (h : L.Outside act actB p), φ p = eqToIso ((hs p h).trans (ht p h).symm) :=
    fun p h => dif_pos h
  let J (e : E) (X : C) := colourIso φ (L.leftPlaquette e) (L.rightPlaquette e) X
  have hJ : ∀ e (X : C) (h : L.Outside act actB (L.leftPlaquette e))
      (h' : L.Outside act actB (L.rightPlaquette e)),
      (J e X).hom ≫ (bulkUnitAt (ht _ h) (ht _ h') X).hom =
        (bulkUnitAt (hs _ h) (hs _ h') X).hom := fun e X h h' => by
    have : ∀ {a b a' b' : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (ha' : a' = 𝟙_ C) (hb' : b' = 𝟙_ C),
        bulkMap (eqToIso (ha.trans ha'.symm)).hom (eqToIso (hb.trans hb'.symm)).inv (𝟙 X) ≫
          (bulkUnitAt ha' hb' X).hom = (bulkUnitAt ha hb X).hom := by
      intro a b a' b' ha hb ha' hb'
      subst ha hb ha' hb'
      simp [bulkMap_id]
    simp only [J, colourIso, φout _ h, φout _ h']
    exact this _ _ _ _
  have hJ' : ∀ w (m : M) (h : L.Outside act actB (L.sidePlaquette w)),
      (φ (L.sidePlaquette w)).hom ⊵ₗ m ≫ (bdryUnitAt (ht _ h) m).hom =
        (bdryUnitAt (hs _ h) m).hom := fun w m h => by
    have : ∀ {a a' : C} (ha : a = 𝟙_ C) (ha' : a' = 𝟙_ C),
        (eqToIso (ha.trans ha'.symm)).hom ⊵ₗ m ≫ (bdryUnitAt ha' m).hom =
          (bdryUnitAt ha m).hom := by
      intro a a' ha ha'
      subst ha ha'
      simp
    rw [φout _ h]
    exact this _ _
  refine Finset.sum_congr rfl fun l _ => ?_
  have key := sumTerm_eq_resolved act actB ((L.colourFamily k C M t).at l)
    (fun e => someResolution k (((L.colourFamily k C M s).at l).obj e))
    (fun w => someResolution k (((L.colourFamily k C M s).at l).bdryObj w))
    (fun e => (J e (l.1 e).out).hom) (fun e => (J e (l.1 e).out).inv)
    (fun w => (φ (L.sidePlaquette w)).hom ⊵ₗ (l.2 w).out)
    (fun w => (φ (L.sidePlaquette w)).inv ⊵ₗ (l.2 w).out)
  have e₁ : (fun e => (J e (l.1 e).out).inv ≫ (J e (l.1 e).out).hom) =
      fun e => 𝟙 (((L.colourFamily k C M t).at l).obj e) := funext fun e => Iso.inv_hom_id _
  have e₂ : (fun w => (φ (L.sidePlaquette w)).inv ⊵ₗ (l.2 w).out ≫
      (φ (L.sidePlaquette w)).hom ⊵ₗ (l.2 w).out) =
      fun w => 𝟙 (((L.colourFamily k C M t).at l).bdryObj w) :=
    funext fun w => inv_hom_actionHomLeft _ _
  replace key := key.trans (congrArg₂ (resolved act actB _) e₁ e₂)
  refine Eq.trans ?_ key
  unfold resolved sumTerm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Category.comp_id, Category.id_comp]
  refine insertionTerm_eq_of_vertex (fun v _ => ?_) (fun w _ => ?_) (fun v hv i => ?_)
    fun w hw => ?_
  · exact bulkSandwich_comp_bulkInsert_colour φ (L.split v) (L.leftPlaquette_leg_one v).symm
      (L.rightPlaquette_leg_one v) (L.rightPlaquette_leg_two v) _ _ _
  · exact boundarySandwich_comp_boundaryInsert_colour φ (L.boundarySplit w)
      (by cases h : L.boundarySplit w <;> simp [L.leftPlaquette_boundaryLeg w, h])
      (by cases h : L.boundarySplit w <;> simp [L.rightPlaquette_boundaryLeg w, h]) _ _ _
  · obtain ⟨h, h'⟩ := outside_leg (actB := actB) hv i
    unfold Insertion.endWeight
    cases leavesOf L.split L.boundarySplit (.inl (v, i))
    · simp only [cond_false, colourFamily, endEdgeOf, Sum.elim_inl]
      rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩]
      exact congrArg _ ((congrArg (_ ≫ ·) (hJ _ _ h h')).symm.trans (Category.assoc _ _ _).symm)
    · simp only [cond_true, colourFamily, endEdgeOf, Sum.elim_inl]
      rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩]
      refine congrArg _ (((Iso.inv_comp_eq _).2 ?_))
      rw [← hJ _ _ h h']
      simp [J]
  · obtain ⟨h, h', hB, hA⟩ := outside_boundary (act := act) hw
    refine ⟨?_, ?_, ?_⟩
    · unfold Insertion.endWeight
      cases leavesOf L.split L.boundarySplit (.inr w : V × Fin 3 ⊕ W)
      · simp only [cond_false, colourFamily, endEdgeOf, Sum.elim_inr]
        rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩]
        exact congrArg _ ((congrArg (_ ≫ ·) (hJ _ _ h h')).symm.trans (Category.assoc _ _ _).symm)
      · simp only [cond_true, colourFamily, endEdgeOf, Sum.elim_inr]
        rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩]
        refine congrArg _ (((Iso.inv_comp_eq _).2 ?_))
        rw [← hJ _ _ h h']
        simp [J]
    · simp only [colourFamily]
      rw [dif_pos (hs _ hB), dif_pos (ht _ hB)]
      exact congrArg _ ((congrArg (_ ≫ ·) (hJ' _ _ hB)).symm.trans (Category.assoc _ _ _).symm)
    · simp only [colourFamily]
      rw [dif_pos (hs _ hA), dif_pos (ht _ hA)]
      refine congrArg _ (((Iso.inv_comp_eq _).2 ?_))
      rw [← hJ' _ _ hA]
      simp

end SurfaceLattice

end StringNet
