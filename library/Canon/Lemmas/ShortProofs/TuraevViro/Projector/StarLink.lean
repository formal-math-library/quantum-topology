/-
The link of a vertex of a labelled triangulation as the data of a sweep.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipWeight
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarStates
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The states around a vertex are the data of a link

With the labels and states off a vertex `p` fixed, the colours of the edges at `p` and the states
of the triangles at `p` are the data of a link: completeness of the states expands a route across
a tetrahedron at `p`, by its weight, and the trace pairing closes a backtrack.

## Main definitions

* `starCovec`: the covectors dual to `starNode`.
* `starLink`: the data of the link.

## Main results

* `starNode_span`: the states of a triangle at `p` form a dual pair.
* `starNode_insert`: the insertion of a backtrack.
* `LinkData.linearIndependent_tree`: the trees of a route are independent.
-/

universe w v u uJ uI uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork
open ShortProofs.TuraevViroRelative (StateIndex)

section Congr

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

/-- Data along equal objects are the same data. -/
theorem heq_ofEq {A A' B B' : C} (h : A = B) (h' : A' = B') (D : TraceDual tr A A') :
    HEq (D.ofEq h h') D := by
  subst h h'
  rfl

omit [Preadditive C] in
/-- A vector along equal objects is the same vector. -/
theorem heq_conj_vector {P Q R P' Q' R' : C} (hP : P' = P) (hQ : Q = Q') (hR : R = R')
    (f : P ⟶ Q ⊗ R) : HEq (eqToHom hP ≫ f ≫ (eqToHom hQ ⊗ₘ eqToHom hR)) f := by
  subst hP hQ hR
  simp

omit [Preadditive C] in
/-- A covector along equal objects is the same covector. -/
theorem heq_conj_covector {P Q R P' Q' R' : C} (hP : P = P') (hQ : Q' = Q) (hR : R' = R)
    (f : Q ⊗ R ⟶ P) : HEq ((eqToHom hQ ⊗ₘ eqToHom hR) ≫ f ≫ eqToHom hP) f := by
  subst hP hQ hR
  simp

omit [Preadditive C] in
/-- A state and its two parts. -/
theorem heq_pair {P Q R P' Q' R' : C} (hP : P = P') (hQ : Q = Q') (hR : R = R')
    {t : (P ⟶ Q ⊗ R) × (Q ⊗ R ⟶ P)} {t' : (P' ⟶ Q' ⊗ R') × (Q' ⊗ R' ⟶ P')} :
    HEq t t' ↔ HEq t.1 t'.1 ∧ HEq t.2 t'.2 := by
  subst hP hQ hR
  simp [Prod.ext_iff]

/-- Bending the first factor respects equal data. -/
theorem heq_bendL {A A' Q R A₁ A₁' Q₁ R₁ : C} (hA : A = A₁) (hA' : A' = A₁') (hQ : Q = Q₁)
    (hR : R = R₁) {D : TraceDual tr A A'} {D₁ : TraceDual tr A₁ A₁'} (hD : HEq D D₁)
    {f : R ⟶ A' ⊗ Q} {f₁ : R₁ ⟶ A₁' ⊗ Q₁} (hf : HEq f f₁) : HEq (D.bendL f) (D₁.bendL f₁) := by
  subst hA hA' hQ hR
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hf
  rfl

/-- Unbending the first factor respects equal data. -/
theorem heq_unbendL {A A' Q R A₁ A₁' Q₁ R₁ : C} (hA : A = A₁) (hA' : A' = A₁') (hQ : Q = Q₁)
    (hR : R = R₁) {D : TraceDual tr A A'} {D₁ : TraceDual tr A₁ A₁'} (hD : HEq D D₁)
    {f : A' ⊗ Q ⟶ R} {f₁ : A₁' ⊗ Q₁ ⟶ R₁} (hf : HEq f f₁) :
    HEq (D.unbendL f) (D₁.unbendL f₁) := by
  subst hA hA' hQ hR
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hf
  rfl

/-- Bending the last factor of a state respects equal data. -/
theorem heq_bendR_pair {A A' P Q A₁ A₁' P₁ Q₁ : C} (hA : A = A₁) (hA' : A' = A₁') (hP : P = P₁)
    (hQ : Q = Q₁) {D : TraceDual tr A A'} {D₁ : TraceDual tr A₁ A₁'} (hD : HEq D D₁)
    {t : (P ⟶ Q ⊗ A') × (Q ⊗ A' ⟶ P)} {t₁ : (P₁ ⟶ Q₁ ⊗ A₁') × (Q₁ ⊗ A₁' ⟶ P₁)}
    (ht : HEq t t₁) : HEq (D.unbendR t.2, D.bendR t.1) (D₁.unbendR t₁.2, D₁.bendR t₁.1) := by
  subst hA hA' hP hQ
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq ht
  rfl

variable {V : Type*} {O O' : EdgeObjects tr V}

/-- An exchange of the first two corners respects equal data. -/
theorem swapFirst_heq {x y z : V} (h : x ≠ y) (e₁ : O.obj x y = O'.obj x y)
    (e₂ : O.obj y x = O'.obj y x) (e₃ : O.obj x z = O'.obj x z) (e₄ : O.obj y z = O'.obj y z)
    (hd : HEq (O.dual x y h) (O'.dual x y h)) {t : O.TriState y x z} {t' : O'.TriState y x z}
    (ht : HEq t t') : HEq (O.swapFirst h t) (O'.swapFirst h t') :=
  heq_bendR_pair e₁ e₂ e₄ e₃ hd ht

/-- An exchange of the last two corners respects equal data. -/
theorem swapLast_heq {x y z : V} (h : y ≠ z) (e₁ : O.obj y z = O'.obj y z)
    (e₂ : O.obj z y = O'.obj z y) (e₃ : O.obj x z = O'.obj x z) (e₄ : O.obj x y = O'.obj x y)
    (hd : HEq (O.dual y z h) (O'.dual y z h)) {t : O.TriState x z y} {t' : O'.TriState x z y}
    (ht : HEq t t') : HEq (O.swapLast h t) (O'.swapLast h t') :=
  have h' := (heq_pair e₄ e₂ e₃).1 ht
  (heq_pair e₃ e₁ e₄).2
    ⟨heq_unbendL e₁ e₂ e₃ e₄ hd h'.2, heq_bendL e₁ e₂ e₃ e₄ hd h'.1⟩

/-- Equal data have equal weights. -/
theorem negWeight_eq_of_heq {a b c d e f a' b' c' d' e' f' : C} (ha : a = a')
    (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') {x : e ⟶ d ⊗ c}
    {z : f ⟶ e ⊗ a} {y : d ⊗ b ⟶ f} {w : c ⊗ a ⟶ b} {x' : e' ⟶ d' ⊗ c'}
    {z' : f' ⟶ e' ⊗ a'} {y' : d' ⊗ b' ⟶ f'} {w' : c' ⊗ a' ⟶ b'} (hx : HEq x x')
    (hz : HEq z z') (hy : HEq y y') (hw : HEq w w') :
    negWeight tr a b c d e f x z y w = negWeight tr a' b' c' d' e' f' x' z' y' w' := by
  subst ha hb hc hd he hf
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hw
  rfl

/-- The form of a vector with a covector along equal objects. -/
theorem tr_conj {P Q R P' Q' R' : C} (hP : P' = P) (hQ : Q = Q')
    (hR : R = R') (f : P ⟶ Q ⊗ R) (g : Q ⊗ R ⟶ P) :
    tr P' ((eqToHom hP ≫ f ≫ (eqToHom hQ ⊗ₘ eqToHom hR)) ≫
      (eqToHom hQ.symm ⊗ₘ eqToHom hR.symm) ≫ g ≫ eqToHom hP.symm) = tr P (f ≫ g) := by
  subst hP hQ hR
  simp

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc in
/-- An exchange of the first two corners transposes the form. -/
private theorem tr_swapFirst {x y z : V} (h : x ≠ y) (t t' : O.TriState y x z) :
    tr _ ((O.swapFirst h t).1 ≫ (O.swapFirst h t').2) = tr _ (t'.1 ≫ t.2) := by
  simp only [EdgeObjects.swapFirst]
  rw [(O.dual x y h).tr_unbendR_comp hcyc, TraceDual.symm_unbendR_bendR]

include hcyc in
/-- An exchange of the last two corners transposes the form. -/
private theorem tr_swapLast {x y z : V} (h : y ≠ z) (t t' : O.TriState x z y) :
    tr _ ((O.swapLast h t).1 ≫ (O.swapLast h t').2) = tr _ (t'.1 ≫ t.2) := by
  simp only [EdgeObjects.swapLast]
  rw [(O.dual y z h).tr_unbendL_comp hcyc, TraceDual.symm_unbendL_bendL]

end Congr

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Model

variable {V : Type*} [LinearOrder V] {χ χ' : V → V → SimpleClass C}
  {s s' : V → V → V → StateIndex k C} {x y z : V}

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of an edge depends only on the label of the edge. -/
theorem modelObj_congr (e : χ x y = χ' x y) (e' : χ y x = χ' y x) :
    (modelEdges k χ).obj x y = (modelEdges k χ').obj x y := by
  show (if x < y then (χ x y).out else if y < x then ((χ y x).outᘁ : C) else 𝟙_ C) = _
  rw [e, congrArg (fun j : SimpleClass C => (j.outᘁ : C)) e']
  rfl

omit [IsAlgClosed k] [IsFusion k C] in
/-- The duality of an edge depends only on the label of the edge. -/
theorem modelDual_heq (h : x ≠ y) (e : χ x y = χ' x y) (e' : χ y x = χ' y x) :
    HEq ((modelEdges k χ).dual x y h) ((modelEdges k χ').dual x y h) := by
  simp only [modelEdges, labelledEdges]
  split_ifs
  · refine (heq_ofEq _ _ _).trans (HEq.trans ?_ (heq_ofEq _ _ _).symm)
    rw [e]
  · refine (heq_ofEq _ _ _).trans (HEq.trans ?_ (heq_ofEq _ _ _).symm)
    rw [e']

/-- **The states of a triangle depend only on the labels and states on it.** -/
theorem modelState_heq (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hχ : ∀ a ∈ ({x, y, z} : Set V), ∀ b ∈ ({x, y, z} : Set V), a ≠ b → χ a b = χ' a b)
    (hs : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} → s a b c = s' a b c) :
    HEq (modelState k χ s x y z hxy hxz hyz) (modelState k χ' s' x y z hxy hxz hyz) := by
  have ho : ∀ a ∈ ({x, y, z} : Set V), ∀ b ∈ ({x, y, z} : Set V), a ≠ b →
      (modelEdges k χ).obj a b = (modelEdges k χ').obj a b := fun a ha b hb h =>
    modelObj_congr k (hχ a ha b hb h) (hχ b hb a ha h.symm)
  have hd : ∀ a ∈ ({x, y, z} : Set V), ∀ b ∈ ({x, y, z} : Set V), ∀ h : a ≠ b,
      HEq ((modelEdges k χ).dual a b h) ((modelEdges k χ').dual a b h) := fun a ha b hb h =>
    modelDual_heq k h (hχ a ha b hb h) (hχ b hb a ha h.symm)
  have key : ∀ a b c (hab : a < b) (hbc : b < c), ({a, b, c} : Set V) = {x, y, z} →
      HEq (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
          (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
            (s a b c))
        (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
          (fun _ => traceDualOfIso k (Iso.refl _)) χ' (stateVec k) (stateCovec k) a b c hab hbc
            (s' a b c)) := fun a b c hab hbc hset => by
    have ha : a ∈ ({x, y, z} : Set V) := hset ▸ by simp
    have hb : b ∈ ({x, y, z} : Set V) := hset ▸ by simp
    have hc : c ∈ ({x, y, z} : Set V) := hset ▸ by simp
    refine (heq_pair (ho a ha c hc (hab.trans hbc).ne) (ho b hb c hc hbc.ne)
      (ho a ha b hb hab.ne)).2 ⟨?_, ?_⟩
    · refine (heq_conj_vector _ _ _ _).trans (HEq.trans ?_ (heq_conj_vector _ _ _ _).symm)
      rw [hχ b hb c hc hbc.ne, hχ a ha c hc (hab.trans hbc).ne, hχ a ha b hb hab.ne,
        hs a b c hab hbc hset]
    · refine (heq_conj_covector _ _ _ _).trans (HEq.trans ?_ (heq_conj_covector _ _ _ _).symm)
      rw [hχ b hb c hc hbc.ne, hχ a ha c hc (hab.trans hbc).ne, hχ a ha b hb hab.ne,
        hs a b c hab hbc hset]
  have sw₁ : ∀ a ∈ ({x, y, z} : Set V), ∀ b ∈ ({x, y, z} : Set V), ∀ c ∈ ({x, y, z} : Set V),
      ∀ (h : a ≠ b), a ≠ c → b ≠ c → ∀ {t : (modelEdges k χ).TriState b a c}
        {t' : (modelEdges k χ').TriState b a c}, HEq t t' →
        HEq ((modelEdges k χ).swapFirst h t) ((modelEdges k χ').swapFirst h t') :=
    fun a ha b hb c hc h h₁ h₂ _ _ ht => swapFirst_heq h (ho a ha b hb h) (ho b hb a ha h.symm)
      (ho a ha c hc h₁) (ho b hb c hc h₂) (hd a ha b hb h) ht
  have sw₂ : ∀ a ∈ ({x, y, z} : Set V), ∀ b ∈ ({x, y, z} : Set V), ∀ c ∈ ({x, y, z} : Set V),
      a ≠ b → a ≠ c → ∀ (h : b ≠ c) {t : (modelEdges k χ).TriState a c b}
        {t' : (modelEdges k χ').TriState a c b}, HEq t t' →
        HEq ((modelEdges k χ).swapLast h t) ((modelEdges k χ').swapLast h t') :=
    fun a ha b hb c hc h₁ h₂ h _ _ ht => swapLast_heq h (ho b hb c hc h) (ho c hc b hb h.symm)
      (ho a ha c hc h₂) (ho a ha b hb h₁) (hd b hb c hc h) ht
  have hx : x ∈ ({x, y, z} : Set V) := by simp
  have hy : y ∈ ({x, y, z} : Set V) := by simp
  have hz : z ∈ ({x, y, z} : Set V) := by simp
  unfold modelState labelledState EdgeObjects.toOrder
  split_ifs
  all_goals beta_reduce
  · exact key _ _ _ _ _ rfl
  · exact sw₂ x hx y hy z hz hxy hxz hyz (key _ _ _ _ _ (by ext; simp; tauto))
  · exact sw₂ x hx y hy z hz hxy hxz hyz (sw₁ x hx z hz y hy hxz hxy hyz.symm
      (key _ _ _ _ _ (by ext; simp; tauto)))
  · exact sw₁ x hx y hy z hz hxy hxz hyz (key _ _ _ _ _ (by ext; simp; tauto))
  · exact sw₁ x hx y hy z hz hxy hxz hyz (sw₂ y hy x hx z hz hxy.symm hyz hxz
      (key _ _ _ _ _ (by ext; simp; tauto)))
  · exact sw₁ x hx y hy z hz hxy hxz hyz (sw₂ y hy x hx z hz hxy.symm hyz hxz
      (sw₁ y hy z hz x hx hyz hxy.symm hxz.symm (key _ _ _ _ _ (by ext; simp; tauto))))

/-- Two states with the labels of their triangle pair to one exactly if they are equal. -/
private theorem scalarTraceForm_modelState_comp (i i' : StateIndex k C) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z)
    (h : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      s a b c = i ∧ s' a b c = i' ∧ i.labels = (χ b c, χ a c, χ a b) ∧
        i'.labels = (χ b c, χ a c, χ a b)) [Decidable (i = i')] :
    scalarTraceForm k _ ((modelState k χ s x y z hxy hxz hyz).1 ≫
        (modelState k χ s' x y z hxy hxz hyz).2) = if i = i' then 1 else 0 := by
  classical
  have key : ∀ a b c (hab : a < b) (hbc : b < c), ({a, b, c} : Set V) = {x, y, z} →
      ∀ l l' : StateIndex k C, (l = i ∨ l = i') → (l' = i ∨ l' = i') →
      scalarTraceForm k _
        ((increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
            (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
              l).1 ≫
          (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
            (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
              l').2) = if l = l' then 1 else 0 := by
    intro a b c hab hbc hset l l' hl hl'
    obtain ⟨-, -, hi, hi'⟩ := h a b c hab hbc hset
    have hlab : ∀ m : StateIndex k C, m = i ∨ m = i' → m.labels = (χ b c, χ a c, χ a b) := by
      rintro m (rfl | rfl)
      exacts [hi, hi']
    have e := hlab l hl
    have e' := hlab l' hl'
    obtain ⟨a₁, b₁, c₁, j⟩ := l
    obtain ⟨a₂, b₂, c₂, j'⟩ := l'
    simp only [StateIndex.labels, Prod.mk.injEq] at e e'
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := e'
    refine (tr_conj _ _ _ _ _).trans ?_
    rw [stateVec_mk, stateCovec_mk]
    refine (tracePairing_modelDualBasis k (TuraevViro.label k _) (TuraevViro.label k _)
      (TuraevViro.label k _) _ j').trans ?_
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    simp
  have hs : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      s a b c = i ∧ s' a b c = i' := fun a b c h₁ h₂ h₃ =>
    ⟨(h a b c h₁ h₂ h₃).1, (h a b c h₁ h₂ h₃).2.1⟩
  have key₁ : ∀ a b c (hab : a < b) (hbc : b < c), ({a, b, c} : Set V) = {x, y, z} →
      scalarTraceForm k _
        ((increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
            (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
              (s a b c)).1 ≫
          (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
            (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
              (s' a b c)).2) = if i = i' then 1 else 0 := fun a b c hab hbc hset => by
    rw [(hs a b c hab hbc hset).1, (hs a b c hab hbc hset).2,
      key a b c hab hbc hset i i' (.inl rfl) (.inr rfl)]
    simp
  have key₂ : ∀ a b c (hab : a < b) (hbc : b < c), ({a, b, c} : Set V) = {x, y, z} →
      scalarTraceForm k _
        ((increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
            (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
              (s' a b c)).1 ≫
          (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
            (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
              (s a b c)).2) = if i = i' then 1 else 0 := fun a b c hab hbc hset => by
    rw [(hs a b c hab hbc hset).1, (hs a b c hab hbc hset).2,
      key a b c hab hbc hset i' i (.inr rfl) (.inl rfl)]
    simp [eq_comm]
  have hc := scalarTraceForm_cyclic k (C := C)
  generalize (if i = i' then (1 : k) else 0) = r at key₁ key₂ ⊢
  unfold modelState labelledState EdgeObjects.toOrder
  split_ifs
  all_goals beta_reduce
  · exact key₁ _ _ _ _ _ rfl
  · exact (tr_swapLast hc hyz _ _).trans (key₂ _ _ _ _ _ (by ext; simp; tauto))
  · exact (tr_swapLast hc hyz _ _).trans ((tr_swapFirst hc _ _ _).trans
      (key₁ _ _ _ _ _ (by ext; simp; tauto)))
  · exact (tr_swapFirst hc hxy _ _).trans (key₂ _ _ _ _ _ (by ext; simp; tauto))
  · exact (tr_swapFirst hc hxy _ _).trans ((tr_swapLast hc _ _ _).trans
      (key₁ _ _ _ _ _ (by ext; simp; tauto)))
  · exact (tr_swapFirst hc hxy _ _).trans ((tr_swapLast hc _ _ _).trans
      ((tr_swapFirst hc _ _ _).trans (key₂ _ _ _ _ _ (by ext; simp; tauto))))

end Model

section Star

variable {V : Type} [LinearOrder V] (p : V) (χ₀ : V → V → SimpleClass C)
  (σ₀ : V → V → V → StateIndex k C)

/-- Three corners in increasing order, in terms of three given ones. -/
theorem sorted_cases {a b c x y z : V} (hab : a < b) (hbc : b < c) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h : ({a, b, c} : Set V) = {x, y, z}) :
    (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨ (a = y ∧ b = x ∧ c = z) ∨
      (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) := by
  have hx : x ∈ ({a, b, c} : Set V) := h ▸ by simp
  have hy : y ∈ ({a, b, c} : Set V) := h ▸ by simp
  have hz : z ∈ ({a, b, c} : Set V) := h ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | simp

/-- Three distinct corners have an increasing order. -/
theorem exists_sorted_corners {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c, a < b ∧ b < c ∧ ({a, b, c} : Set V) = {x, y, z} := by
  rcases hxy.lt_or_gt with h₁ | h₁ <;> rcases hxz.lt_or_gt with h₂ | h₂ <;>
    rcases hyz.lt_or_gt with h₃ | h₃
  all_goals first
    | exact ⟨x, y, z, h₁, h₃, rfl⟩
    | exact ⟨x, z, y, h₂, h₃, by ext; simp; tauto⟩
    | exact ⟨y, x, z, h₁, h₂, by ext; simp; tauto⟩
    | exact ⟨y, z, x, h₃, h₂, by ext; simp; tauto⟩
    | exact ⟨z, x, y, h₂, h₁, by ext; simp; tauto⟩
    | exact ⟨z, y, x, h₃, h₁, by ext; simp; tauto⟩

omit [IsAlgClosed k] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The labels of the sides of three corners in increasing order. -/
theorem sortedLabels_eq (χ : V → V → SimpleClass C) {a b c x y z : V} (hab : a < b)
    (hbc : b < c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ({a, b, c} : Set V) = {x, y, z}) :
    sortedLabels χ x y z = (χ b c, χ a c, χ a b) := by
  have hac := hab.trans hbc
  rcases sorted_cases hab hbc hxy hxz hyz h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp [sortedLabels, hab.le, hbc.le, hac.le]

omit [IsAlgClosed k] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- Off `p` the labels are the fixed ones. -/
theorem starLabels_off {x y : V} (hx : p ≠ x) (hy : p ≠ y) (g : V → SimpleClass C) :
    starLabels p χ₀ g x y = χ₀ x y := by
  rw [starLabels, if_neg hx.symm, if_neg hy.symm]

omit [IsAlgClosed k] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- On a triangle at `p` the labels see the colours of the other two corners. -/
theorem starLabels_congr {g g' : V → SimpleClass C} {u v a b : V} (eu : g u = g' u)
    (ev : g v = g' v) (ha : a ∈ ({p, u, v} : Set V)) (hb : b ∈ ({p, u, v} : Set V))
    (hab : a ≠ b) : starLabels p χ₀ g a b = starLabels p χ₀ g' a b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  unfold starLabels
  split_ifs with h₁ h₂
  · rcases hb with rfl | rfl | rfl
    exacts [absurd h₁ hab, eu, ev]
  · rcases ha with rfl | rfl | rfl
    exacts [absurd rfl h₁, eu, ev]
  · rfl

/-- The state of a triangle at `p` is the one of its other two corners. -/
theorem starStates_eq {u v a b c : V} (hu : p ≠ u) (hv : p ≠ v) (huv : u ≠ v) (hab : a < b)
    (hbc : b < c) (h : ({a, b, c} : Set V) = {p, u, v}) (s : Sym2 V → StateIndex k C) :
    starStates k p σ₀ s a b c = s s(u, v) := by
  have hba := hab.ne'
  have hcb := hbc.ne'
  rcases sorted_cases hab hbc hu hv huv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp [starStates, hu.symm, hv.symm, Sym2.eq_swap]

/-- Off `p` the states are the fixed ones. -/
theorem starStates_off {u w v a b c : V} (hu : p ≠ u) (hw : p ≠ w) (hv : p ≠ v)
    (h : ({a, b, c} : Set V) = {u, w, v}) (s : Sym2 V → StateIndex k C) :
    starStates k p σ₀ s a b c = σ₀ a b c := by
  have hp : ∀ x ∈ ({a, b, c} : Set V), x ≠ p := by
    rw [h]
    simp [hu.symm, hw.symm, hv.symm]
  simp [starStates, hp a (by simp), hp b (by simp), hp c (by simp)]

/-- The states of a triangle at `p` see only the colours and the state of its other corners. -/
theorem starState_heq {u v : V} (hu : p ≠ u) (hv : p ≠ v) (huv : u ≠ v)
    {g g' : V → SimpleClass C} {s s' : Sym2 V → StateIndex k C} (eu : g u = g' u)
    (ev : g v = g' v) (es : s s(u, v) = s' s(u, v)) :
    HEq (modelState k (starLabels p χ₀ g) (starStates k p σ₀ s) p u v hu hv huv)
      (modelState k (starLabels p χ₀ g') (starStates k p σ₀ s') p u v hu hv huv) :=
  modelState_heq k hu hv huv (fun _ ha _ hb => starLabels_congr p χ₀ eu ev ha hb)
    fun a b c hab hbc h => by
      rw [starStates_eq k p σ₀ hu hv huv hab hbc h, starStates_eq k p σ₀ hu hv huv hab hbc h, es]

/-- The covector of a state of the triangle on `p`, `u` and `v`. -/
def starCovec (u v : V) (a b : SimpleClass C) (i : StateIndex k C) :
    (modelEdges k χ₀).obj u v ⊗ starObj p u a ⟶ starObj p v b :=
  if h : p ≠ u ∧ p ≠ v ∧ u ≠ v then
    (eqToHom (modelObj_starLabels_off k p χ₀ h.1 h.2.1 (starColours v a b)).symm ⊗ₘ
        eqToHom ((modelObj_starLabels k p χ₀ h.1 (starColours v a b)).trans
          (congrArg (starObj p u) (if_neg h.2.2))).symm) ≫
      (modelState k (starLabels p χ₀ (starColours v a b)) (starStates k p σ₀ fun _ => i) p u v
        h.1 h.2.1 h.2.2).2 ≫
      eqToHom ((modelObj_starLabels k p χ₀ h.2.1 (starColours v a b)).trans
        (congrArg (starObj p v) (if_pos rfl)))
  else 0

variable {g : V → SimpleClass C} {s : Sym2 V → StateIndex k C} {u w v : V} {a b : SimpleClass C}
  {i : StateIndex k C}

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of an edge at `p` of given colour. -/
theorem modelObj_star (hu : p ≠ u) (ea : g u = a) :
    (modelEdges k (starLabels p χ₀ g)).obj p u = starObj p u a :=
  (modelObj_starLabels k p χ₀ hu g).trans (congrArg (starObj p u) ea)

/-- A vector is that of the states in any completed labels. -/
theorem starNode_heq (hu : p ≠ u) (hv : p ≠ v) (huv : u ≠ v) (ea : g u = a) (eb : g v = b)
    (es : s s(u, v) = i) :
    HEq (starNode k p χ₀ σ₀ u v a b i)
      (modelState k (starLabels p χ₀ g) (starStates k p σ₀ s) p u v hu hv huv).1 := by
  rw [starNode, dif_pos ⟨hu, hv, huv⟩]
  refine (heq_conj_vector _ _ _ _).trans ((heq_pair ?_ ?_ ?_).1
    (starState_heq k p χ₀ σ₀ hu hv huv (g := starColours v a b) (s := fun _ => i)
      (by simp [starColours, huv, ea]) (by simp [starColours, eb]) es.symm)).1
  · rw [modelObj_star k p χ₀ hv eb]
    exact modelObj_star k p χ₀ hv (if_pos rfl)
  · rw [modelObj_starLabels_off k p χ₀ hu hv, modelObj_starLabels_off k p χ₀ hu hv]
  · rw [modelObj_star k p χ₀ hu ea]
    exact modelObj_star k p χ₀ hu (if_neg huv)

/-- A covector is that of the states in any completed labels. -/
theorem starCovec_heq (hu : p ≠ u) (hv : p ≠ v) (huv : u ≠ v) (ea : g u = a) (eb : g v = b)
    (es : s s(u, v) = i) :
    HEq (starCovec k p χ₀ σ₀ u v a b i)
      (modelState k (starLabels p χ₀ g) (starStates k p σ₀ s) p u v hu hv huv).2 := by
  rw [starCovec, dif_pos ⟨hu, hv, huv⟩]
  refine (heq_conj_covector _ _ _ _).trans ((heq_pair ?_ ?_ ?_).1
    (starState_heq k p χ₀ σ₀ hu hv huv (g := starColours v a b) (s := fun _ => i)
      (by simp [starColours, huv, ea]) (by simp [starColours, eb]) es.symm)).2
  · rw [modelObj_star k p χ₀ hv eb]
    exact modelObj_star k p χ₀ hv (if_pos rfl)
  · rw [modelObj_starLabels_off k p χ₀ hu hv, modelObj_starLabels_off k p χ₀ hu hv]
  · rw [modelObj_star k p χ₀ hu ea]
    exact modelObj_star k p χ₀ hu (if_neg huv)

/-- The vector at the exchanged corners is the bent covector. -/
theorem starNode_swap (hu : p ≠ u) (hw : p ≠ w) (huw : u ≠ w) (a c : SimpleClass C)
    (i : StateIndex k C) :
    starNode k p χ₀ σ₀ w u c a i =
      ((modelEdges k χ₀).dual w u huw.symm).unbendL (starCovec k p χ₀ σ₀ u w a c i) := by
  let g := starColours w a c
  have ea : g u = a := if_neg huw
  have ec : g w = c := if_pos rfl
  let T := modelState k (starLabels p χ₀ g) (starStates k p σ₀ fun _ => i)
  have h := congrArg Prod.fst
    ((isEquivariant_modelState k (starLabels p χ₀ g) (starStates k p σ₀ fun _ => i)).last
      p w u hw hu huw.symm)
  refine eq_of_heq ((starNode_heq k p χ₀ σ₀ hw hu huw.symm ec ea
    (s := fun _ => i) rfl).trans ?_)
  rw [← h]
  exact heq_unbendL (modelObj_starLabels_off k p χ₀ hw hu g)
    (modelObj_starLabels_off k p χ₀ hu hw g) (modelObj_star k p χ₀ hu ea)
    (modelObj_star k p χ₀ hw ec)
    (modelDual_heq k huw.symm (starLabels_off p χ₀ hw hu g) (starLabels_off p χ₀ hu hw g))
    (starCovec_heq k p χ₀ σ₀ hu hw huw ea ec rfl).symm

/-- The covector at the exchanged corners is the bent vector. -/
theorem starCovec_swap (hu : p ≠ u) (hw : p ≠ w) (huw : u ≠ w) (a c : SimpleClass C)
    (i : StateIndex k C) :
    starCovec k p χ₀ σ₀ w u c a i =
      ((modelEdges k χ₀).dual w u huw.symm).bendL (starNode k p χ₀ σ₀ u w a c i) := by
  let g := starColours w a c
  have ea : g u = a := if_neg huw
  have ec : g w = c := if_pos rfl
  have h := congrArg Prod.snd
    ((isEquivariant_modelState k (starLabels p χ₀ g) (starStates k p σ₀ fun _ => i)).last
      p w u hw hu huw.symm)
  refine eq_of_heq ((starCovec_heq k p χ₀ σ₀ hw hu huw.symm ec ea
    (s := fun _ => i) rfl).trans ?_)
  rw [← h]
  exact heq_bendL (modelObj_starLabels_off k p χ₀ hw hu g)
    (modelObj_starLabels_off k p χ₀ hu hw g) (modelObj_star k p χ₀ hu ea)
    (modelObj_star k p χ₀ hw ec)
    (modelDual_heq k huw.symm (starLabels_off p χ₀ hw hu g) (starLabels_off p χ₀ hu hw g))
    (starNode_heq k p χ₀ σ₀ hu hw huw ea ec rfl).symm

/-- The states of the triangle on `p`, `u` and `v` are those recording its labels. -/
theorem mem_starStateSet [Fintype (SimpleClass C)] {a' b' c' : V} (hu : p ≠ u) (hv : p ≠ v)
    (huv : u ≠ v) (ea : g u = a) (eb : g v = b) (hab : a' < b') (hbc : b' < c')
    (h : ({a', b', c'} : Set V) = {p, u, v}) :
    i ∈ starStateSet k p χ₀ u v a b ↔
      i.labels = (starLabels p χ₀ g b' c', starLabels p χ₀ g a' c', starLabels p χ₀ g a' b') := by
  classical
  have hm : ∀ x, x ∈ ({a', b', c'} : Set V) → x ∈ ({p, u, v} : Set V) := fun x hx => h ▸ hx
  have e : ∀ x y, x ∈ ({a', b', c'} : Set V) → y ∈ ({a', b', c'} : Set V) → x ≠ y →
      starLabels p χ₀ (starColours v a b) x y = starLabels p χ₀ g x y := fun x y hx hy =>
    starLabels_congr p χ₀ (by simp [starColours, huv, ea]) (by simp [starColours, eb])
      (hm x hx) (hm y hy)
  rw [starStateSet, if_neg (by tauto), Finset.mem_filter,
    sortedLabels_eq _ hab hbc hu hv huv h, e b' c' (by simp) (by simp) hbc.ne,
    e a' c' (by simp) (by simp) (hab.trans hbc).ne, e a' b' (by simp) (by simp) hab.ne]
  simp

/-- The states of a triangle do not depend on the order of its corners. -/
theorem starStateSet_comm [Fintype (SimpleClass C)] (u v : V) (a b : SimpleClass C) :
    starStateSet k p χ₀ u v a b = starStateSet k p χ₀ v u b a := by
  by_cases h : p ≠ u ∧ p ≠ v ∧ u ≠ v
  · obtain ⟨a', b', c', hab, hbc, hs⟩ := exists_sorted_corners h.1 h.2.1 h.2.2
    ext i
    rw [mem_starStateSet k p χ₀ (g := starColours v a b) h.1 h.2.1 h.2.2 (if_neg h.2.2)
        (if_pos rfl) hab hbc hs,
      mem_starStateSet k p χ₀ (g := starColours v a b) h.2.1 h.1 h.2.2.symm (if_pos rfl)
        (if_neg h.2.2) hab hbc (hs.trans (by ext; simp; tauto))]
  · rw [starStateSet, starStateSet, if_pos (by tauto), if_pos (by tauto)]

/-- A state off the set has zero vector and covector. -/
theorem starNode_eq_zero [Fintype (SimpleClass C)] (hi : i ∉ starStateSet k p χ₀ u v a b) :
    starNode k p χ₀ σ₀ u v a b i = 0 ∧ starCovec k p χ₀ σ₀ u v a b i = 0 := by
  by_cases h : p ≠ u ∧ p ≠ v ∧ u ≠ v
  · have h0 : modelState k (starLabels p χ₀ (starColours v a b))
        (starStates k p σ₀ fun _ => i) p u v h.1 h.2.1 h.2.2 = 0 :=
      modelState_eq_zero k _ _ h.1 h.2.1 h.2.2 fun a' b' c' hab hbc hs hl => hi <| by
        rw [mem_starStateSet k p χ₀ (g := starColours v a b) h.1 h.2.1 h.2.2 (if_neg h.2.2)
          (if_pos rfl) hab hbc hs, ← hl, starStates_eq k p σ₀ h.1 h.2.1 h.2.2 hab hbc hs]
    rw [starNode, starCovec, dif_pos h, dif_pos h, h0]
    simp
  · rw [starNode, starCovec, dif_neg h, dif_neg h]
    exact ⟨rfl, rfl⟩

/-- **The states of a triangle at `p` form a dual pair for the trace form.** -/
theorem starNode_span [Fintype (SimpleClass C)] (hu : p ≠ u) (hv : p ≠ v) (huv : u ≠ v)
    (a b : SimpleClass C) :
    IsDualPair (tracePairing (scalarTraceForm k) (starObj p v b)
        ((modelEdges k χ₀).obj u v ⊗ starObj p u a))
      (fun i : starStateSet k p χ₀ u v a b => starNode k p χ₀ σ₀ u v a b i)
      fun i : starStateSet k p χ₀ u v a b => starCovec k p χ₀ σ₀ u v a b i := by
  classical
  have h := isDualPair_eqToHom
    (modelObj_starLabels_off k p χ₀ hu hv (starColours v a b)).symm
    (modelObj_star k p χ₀ (g := starColours v a b) hv (if_pos rfl)).symm
    (modelObj_star k p χ₀ (g := starColours v a b) hu (if_neg huv)).symm
    (isDualPair_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
      (fun _ => traceDualOfIso k (Iso.refl _)) (starLabels p χ₀ (starColours v a b))
      (stateVec k) (stateCovec k) (isDualPair_stateVec k) (scalarTraceForm_cyclic k)
      (fun i : StateIndex k C => starStates k p σ₀ fun _ => i) (x := p) (y := u) (z := v)
      hu hv huv fun a' b' c' hab hbc hs => ⟨Equiv.refl _, fun i =>
        (starStates_eq k p σ₀ hu hv huv hab hbc hs fun _ => i).symm⟩)
  have h' : IsDualPair (tracePairing (scalarTraceForm k) (starObj p v b)
        ((modelEdges k χ₀).obj u v ⊗ starObj p u a))
      (starNode k p χ₀ σ₀ u v a b) (starCovec k p χ₀ σ₀ u v a b) := by
    convert h using 1 <;> funext i
    · rw [starNode, dif_pos ⟨hu, hv, huv⟩]
    · rw [starCovec, dif_pos ⟨hu, hv, huv⟩]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine Eq.trans ?_ (h'.1 x)
    rw [Finset.sum_coe_sort _ fun i => tracePairing (scalarTraceForm k) _ _ x
      (starCovec k p χ₀ σ₀ u v a b i) • starNode k p χ₀ σ₀ u v a b i]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [(starNode_eq_zero k p χ₀ σ₀ hi).1, smul_zero]
  · refine Eq.trans ?_ (h'.2 y)
    rw [Finset.sum_coe_sort _ fun i => tracePairing (scalarTraceForm k) _ _
      (starNode k p χ₀ σ₀ u v a b i) y • starCovec k p χ₀ σ₀ u v a b i]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [(starNode_eq_zero k p χ₀ σ₀ hi).2, smul_zero]

/-- The states of a triangle at `p` pair to one exactly if they are equal. -/
theorem scalarTraceForm_starNode_comp [Fintype (SimpleClass C)] {i' : StateIndex k C}
    [Decidable (i = i')] (hi : i ∈ starStateSet k p χ₀ u v a b)
    (hi' : i' ∈ starStateSet k p χ₀ u v a b) :
    scalarTraceForm k _ (starNode k p χ₀ σ₀ u v a b i ≫ starCovec k p χ₀ σ₀ u v a b i') =
      if i = i' then 1 else 0 := by
  by_cases h : p ≠ u ∧ p ≠ v ∧ u ≠ v
  · rw [starNode, starCovec, dif_pos h, dif_pos h]
    refine (tr_conj _ _ _ _ _).trans (scalarTraceForm_modelState_comp k i i' _ _ _
      fun a' b' c' hab hbc hs => ⟨?_, ?_, ?_, ?_⟩)
    · rw [starStates_eq k p σ₀ h.1 h.2.1 h.2.2 hab hbc hs]
    · rw [starStates_eq k p σ₀ h.1 h.2.1 h.2.2 hab hbc hs]
    · exact (mem_starStateSet k p χ₀ h.1 h.2.1 h.2.2 (if_neg h.2.2) (if_pos rfl) hab hbc hs).1 hi
    · exact (mem_starStateSet k p χ₀ h.1 h.2.1 h.2.2 (if_neg h.2.2) (if_pos rfl) hab hbc hs).1 hi'
  · rw [starStateSet, if_pos (by tauto)] at hi
    exact absurd hi (Finset.notMem_empty i)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C] in
/-- The objects of the edges from `p` to one vertex split the category. -/
theorem isSplittingFamily_starObj (x : V) :
    IsSplittingFamily k fun a : SimpleClass C => starObj p x a := by
  by_cases h : p < x
  · simp only [starObj, if_pos h]
    exact isSplittingFamily_out k
  · simp only [starObj, if_neg h]
    exact isSplittingFamily_rightDual_out k

omit [IsAlgClosed k] in
/-- The dimension of a colour at either orientation of its edge. -/
theorem scalarTraceForm_id_starObj (x : V) (a : SimpleClass C) :
    scalarTraceForm k _ (𝟙 (starObj p x a)) = PivotalCategoryB.scalarDim k a.out := by
  have key : ∀ X Y : C, X = Y → scalarTraceForm k X (𝟙 X) = scalarTraceForm k Y (𝟙 Y) := by
    rintro X _ rfl
    rfl
  by_cases h : p < x
  · rw [key (starObj p x a) _ (if_pos h), 
      scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C))]
  · rw [key (starObj p x a) _ (if_neg h),
      scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C)),
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k
        (IsFusion.unit_end (k := k) (C := C))]

/-- The weight of a tetrahedron at `p` on the vectors of its faces. -/
theorem starWeight_eq (hu : p ≠ u) (hw : p ≠ w) (hv : p ≠ v) (huw : u ≠ w) (huv : u ≠ v)
    (hwv : w ≠ v) (g : (V → SimpleClass C) × (Sym2 V → StateIndex k C)) :
    starWeight k p χ₀ σ₀ ![u, w, v] g =
      negWeight (scalarTraceForm k) (starObj p u (g.1 u)) (starObj p w (g.1 w))
        ((modelEdges k χ₀).obj u w) ((modelEdges k χ₀).obj w v) ((modelEdges k χ₀).obj u v)
        (starObj p v (g.1 v)) (modelState k χ₀ σ₀ u w v huw huv hwv).1
        (starNode k p χ₀ σ₀ u v (g.1 u) (g.1 v) (g.2 s(u, v)))
        (starCovec k p χ₀ σ₀ w v (g.1 w) (g.1 v) (g.2 s(w, v)))
        (starCovec k p χ₀ σ₀ u w (g.1 u) (g.1 w) (g.2 s(u, w))) := by
  have hinj : Function.Injective ![p, u, w, v] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp_all
  refine (dif_pos hinj).trans ?_
  simp only [EdgeObjects.weightAt, EdgeObjects.tetWeight, Bool.false_eq_true, if_false]
  have hmem : ∀ x ∈ ({u, w, v} : Set V), p ≠ x := by simp [hu, hw, hv]
  refine negWeight_eq_of_heq (modelObj_starLabels k p χ₀ hu g.1)
    (modelObj_starLabels k p χ₀ hw g.1) (modelObj_starLabels_off k p χ₀ hu hw g.1)
    (modelObj_starLabels_off k p χ₀ hw hv g.1) (modelObj_starLabels_off k p χ₀ hu hv g.1)
    (modelObj_starLabels k p χ₀ hv g.1) ?_
    (starNode_heq k p χ₀ σ₀ hu hv huv rfl rfl rfl).symm
    (starCovec_heq k p χ₀ σ₀ hw hv hwv rfl rfl rfl).symm
    (starCovec_heq k p χ₀ σ₀ hu hw huw rfl rfl rfl).symm
  exact ((heq_pair (modelObj_starLabels_off k p χ₀ hu hv g.1)
    (modelObj_starLabels_off k p χ₀ hw hv g.1) (modelObj_starLabels_off k p χ₀ hu hw g.1)).1
      (modelState_heq k huw huv hwv
        (fun _ ha _ hb _ => starLabels_off p χ₀ (hmem _ ha) (hmem _ hb) g.1)
        fun _ _ _ _ _ h => starStates_off k p σ₀ hu hw hv h g.2)).1

/-- The weight does not see a rotation of the three other corners. -/
theorem starWeight_rotate (h : Function.Injective ![p, u, w, v])
    (g : (V → SimpleClass C) × (Sym2 V → StateIndex k C)) :
    starWeight k p χ₀ σ₀ ![w, v, u] g = starWeight k p χ₀ σ₀ ![u, w, v] g := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have he : (![p, u, w, v] ∘ τ : Fin 4 → V) = ![p, w, v, u] := by
    funext i
    fin_cases i <;> rfl
  have hs : Equiv.Perm.sign τ = 1 := by
    simp [τ, Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]
  have h' : Function.Injective ![p, w, v, u] := he ▸ h.comp τ.injective
  refine (dif_pos h').trans (Eq.trans ?_ (dif_pos h).symm)
  have key := (isEquivariant_modelState k (starLabels p χ₀ g.1)
    (starStates k p σ₀ g.2)).weightAt_perm
      (O := modelEdges k (starLabels p χ₀ g.1)) (scalarTraceForm_cyclic k) τ false ![p, u, w, v] h
  rw [hs] at key
  simp only [he] at key
  simpa using key

variable [Fintype (SimpleClass C)]

/-- The states of a triangle at `p` are complete. -/
theorem sum_starCovec_comp_starNode (hu : p ≠ u) (hw : p ≠ w) (huw : u ≠ w)
    (a : SimpleClass C) :
    ∑ c : SimpleClass C, PivotalCategoryB.scalarDim k c.out •
        ∑ i : starStateSet k p χ₀ u w a c,
          starCovec k p χ₀ σ₀ u w a c i ≫ starNode k p χ₀ σ₀ u w a c i =
      𝟙 ((modelEdges k χ₀).obj u w ⊗ starObj p u a) := by
  have h := sum_tr_id_smul_sum_comp (scalarTraceForm k) (isSplittingFamily_starObj k p w)
    ((modelEdges k χ₀).obj u w ⊗ starObj p u a)
    (fun c (i : starStateSet k p χ₀ u w a c) => starNode k p χ₀ σ₀ u w a c i)
    (fun c (i : starStateSet k p χ₀ u w a c) => starCovec k p χ₀ σ₀ u w a c i)
    fun c => starNode_span k p χ₀ σ₀ hu hw huw a c
  simpa only [scalarTraceForm_id_starObj] using h

/-- **A tree expands across a tetrahedron at `p` by its weights.** -/
theorem starNode_expand (hu : p ≠ u) (hw : p ≠ w) (hv : p ≠ v) (huw : u ≠ w) (huv : u ≠ v)
    (hwv : w ≠ v) (a b : SimpleClass C) (i : StateIndex k C) :
    starNode k p χ₀ σ₀ u v a b i ≫
        (modelState k χ₀ σ₀ u w v huw huv hwv).1 ▷ starObj p u a ≫ (α_ _ _ _).hom =
      ∑ c : SimpleClass C, PivotalCategoryB.scalarDim k c.out •
        ∑ i₁ ∈ starStateSet k p χ₀ u w a c, ∑ i₂ ∈ starStateSet k p χ₀ w v c b,
          negWeight (scalarTraceForm k) (starObj p u a) (starObj p w c)
              ((modelEdges k χ₀).obj u w) ((modelEdges k χ₀).obj w v)
              ((modelEdges k χ₀).obj u v) (starObj p v b)
              (modelState k χ₀ σ₀ u w v huw huv hwv).1 (starNode k p χ₀ σ₀ u v a b i)
              (starCovec k p χ₀ σ₀ w v c b i₂) (starCovec k p χ₀ σ₀ u w a c i₁) •
            (starNode k p χ₀ σ₀ w v c b i₂ ≫
              (modelEdges k χ₀).obj w v ◁ starNode k p χ₀ σ₀ u w a c i₁) := by
  have h := tree_eq_sum_negWeight (scalarTraceForm k) Finset.univ
    (b := fun c : SimpleClass C => starObj p w c)
    (fun c (i : starStateSet k p χ₀ w v c b) => starNode k p χ₀ σ₀ w v c b i)
    (fun c (i : starStateSet k p χ₀ w v c b) => starCovec k p χ₀ σ₀ w v c b i)
    (fun c (i : starStateSet k p χ₀ u w a c) => starNode k p χ₀ σ₀ u w a c i)
    (fun c (i : starStateSet k p χ₀ u w a c) => starCovec k p χ₀ σ₀ u w a c i)
    (by simpa only [scalarTraceForm_id_starObj] using
      sum_starCovec_comp_starNode k p χ₀ σ₀ hu hw huw a)
    (fun c _ => starNode_span k p χ₀ σ₀ hw hv hwv c b)
    (modelState k χ₀ σ₀ u w v huw huv hwv).1 (starNode k p χ₀ σ₀ u v a b i)
  refine h.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [scalarTraceForm_id_starObj]
  refine congrArg _ ?_
  rw [← Finset.sum_coe_sort (starStateSet k p χ₀ u w a c)]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [← Finset.sum_coe_sort (starStateSet k p χ₀ w v c b)]

/-- **A backtrack closes by the trace pairing.** -/
theorem starNode_backtrack (hu : p ≠ u) (hw : p ≠ w) (huw : u ≠ w) {a c b : SimpleClass C}
    {i i' : StateIndex k C} (hi : i ∈ starStateSet k p χ₀ u w a c)
    (hi' : i' ∈ starStateSet k p χ₀ w u c b) [Decidable (b = a ∧ i' = i)] :
    starNode k p χ₀ σ₀ w u c b i' ≫
        (modelEdges k χ₀).obj w u ◁ starNode k p χ₀ σ₀ u w a c i ≫ (α_ _ _ _).inv ≫
        ((modelEdges k χ₀).dual w u huw.symm).ε' ▷ starObj p u a ≫
          (λ_ (starObj p u a)).hom =
      if h : b = a ∧ i' = i then
        (PivotalCategoryB.scalarDim k a.out)⁻¹ • eqToHom (congrArg (starObj p u) h.1)
      else 0 := by
  classical
  have e : starNode k p χ₀ σ₀ w u c b i' ≫
      (modelEdges k χ₀).obj w u ◁ starNode k p χ₀ σ₀ u w a c i ≫ (α_ _ _ _).inv ≫
        ((modelEdges k χ₀).dual w u huw.symm).ε' ▷ starObj p u a ≫
          (λ_ (starObj p u a)).hom =
      starNode k p χ₀ σ₀ w u c b i' ≫ starCovec k p χ₀ σ₀ w u c a i := by
    rw [starCovec_swap k p χ₀ σ₀ hu hw huw]
    rfl
  rw [e]
  by_cases hb : b = a
  · subst hb
    obtain ⟨l, hl⟩ := (isSplittingFamily_starObj k p u).exists_smul_id_eq b
      (starNode k p χ₀ σ₀ w u c b i' ≫ starCovec k p χ₀ σ₀ w u c b i)
    have ht := congrArg (scalarTraceForm k (starObj p u b)) hl
    rw [map_smul, scalarTraceForm_id_starObj, smul_eq_mul,
      scalarTraceForm_starNode_comp k p χ₀ σ₀ hi' (starStateSet_comm k p χ₀ u w b c ▸ hi)] at ht
    have hd : PivotalCategoryB.scalarDim k b.out ≠ 0 :=
      scalarDim_ne_zero_of_simple k ‹IsFusion k C› b.out
    rw [← hl]
    by_cases h : i' = i
    · rw [dif_pos ⟨rfl, h⟩, eqToHom_refl]
      rw [if_pos h] at ht
      rw [eq_inv_of_mul_eq_one_left ht]
    · rw [dif_neg fun h' => h h'.2]
      rw [if_neg h] at ht
      rw [(mul_eq_zero.1 ht).resolve_right hd, zero_smul]
  · rw [dif_neg fun h => hb h.1]
    exact (isSplittingFamily_starObj k p u).eq_zero_of_ne hb _

/-- **The insertion of a backtrack.** -/
theorem starNode_insert (hu : p ≠ u) (hw : p ≠ w) (huw : u ≠ w) (a : SimpleClass C) :
    (λ_ (starObj p u a)).inv ≫ ((modelEdges k χ₀).dual w u huw.symm).η ▷ starObj p u a ≫
        (α_ _ _ _).hom =
      ∑ c : SimpleClass C, PivotalCategoryB.scalarDim k c.out •
        ∑ i ∈ starStateSet k p χ₀ u w a c, starNode k p χ₀ σ₀ w u c a i ≫
          (modelEdges k χ₀).obj w u ◁ starNode k p χ₀ σ₀ u w a c i := by
  have h : ∀ c i, starNode k p χ₀ σ₀ w u c a i ≫
      (modelEdges k χ₀).obj w u ◁ starNode k p χ₀ σ₀ u w a c i =
        ((λ_ (starObj p u a)).inv ≫ ((modelEdges k χ₀).dual w u huw.symm).η ▷ starObj p u a ≫
            (α_ _ _ _).hom) ≫
          (modelEdges k χ₀).obj w u ◁
            (starCovec k p χ₀ σ₀ u w a c i ≫ starNode k p χ₀ σ₀ u w a c i) := fun c i => by
    rw [starNode_swap k p χ₀ σ₀ hu hw huw, TraceDual.unbendL]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [h, ← Finset.sum_coe_sort (starStateSet k p χ₀ u w a _)]
  conv_lhs => rw [← Category.comp_id ((λ_ (starObj p u a)).inv ≫ _),
    ← MonoidalCategory.whiskerLeft_id, ← sum_starCovec_comp_starNode k p χ₀ σ₀ hu hw huw a]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Linear.comp_smul]

variable {T : Type uT} (corners : T → Fin 3 → V) (R : Finset T)
  (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])

open Classical in
/-- **The link of `p`**, for some tetrahedra at `p` given by their three other corners. -/
def starLink : LinkData k C V (SimpleClass C) (StateIndex k C) T where
  vertexObj := starObj p
  edgeObj := (modelEdges k χ₀).obj
  dim a := PivotalCategoryB.scalarDim k a.out
  dim_ne_zero a := scalarDim_ne_zero_of_simple k ‹IsFusion k C› a.out
  states := starStateSet k p χ₀
  states_comm := starStateSet_comm k p χ₀
  node := starNode k p χ₀ σ₀
  triVerts t := {corners t 0, corners t 1, corners t 2}
  triEdges t := {s(corners t 0, corners t 1), s(corners t 0, corners t 2),
    s(corners t 1, corners t 2)}
  weight t := starWeight k p χ₀ σ₀ (corners t)
  IsAcross t u w v := t ∈ R ∧
    (corners t = ![u, w, v] ∨ corners t = ![w, v, u] ∨ corners t = ![v, u, w])
  triVerts_eq := by
    rintro t u w v ⟨-, h | h | h⟩ <;> ext x <;> simp [h] <;> tauto
  triEdges_eq := by
    rintro t u w v ⟨-, h | h | h⟩ <;> ext x <;> simp [h, Sym2.eq_swap] <;> tauto
  expand := by
    rintro t u w v ⟨ht, h⟩
    have hinj : Function.Injective ![p, u, w, v] := by
      have := hR t ht
      rcases h with h | h | h <;> rw [h] at this <;>
        simp [Function.Injective, Fin.forall_fin_succ] at this ⊢ <;> tauto
    have hu : p ≠ u := hinj.ne (a₁ := 0) (a₂ := 1) (by decide)
    have hw : p ≠ w := hinj.ne (a₁ := 0) (a₂ := 2) (by decide)
    have hv : p ≠ v := hinj.ne (a₁ := 0) (a₂ := 3) (by decide)
    have huw : u ≠ w := hinj.ne (a₁ := 1) (a₂ := 2) (by decide)
    have huv : u ≠ v := hinj.ne (a₁ := 1) (a₂ := 3) (by decide)
    have hwv : w ≠ v := hinj.ne (a₁ := 2) (a₂ := 3) (by decide)
    refine ⟨(modelState k χ₀ σ₀ u w v huw huv hwv).1, fun a c b i i₁ i₂ =>
      negWeight (scalarTraceForm k) (starObj p u a) (starObj p w c)
        ((modelEdges k χ₀).obj u w) ((modelEdges k χ₀).obj w v) ((modelEdges k χ₀).obj u v)
        (starObj p v b) (modelState k χ₀ σ₀ u w v huw huv hwv).1
        (starNode k p χ₀ σ₀ u v a b i) (starCovec k p χ₀ σ₀ w v c b i₂)
        (starCovec k p χ₀ σ₀ u w a c i₁),
      fun g => Eq.trans ?_ (starWeight_eq k p χ₀ σ₀ hu hw hv huw huv hwv g),
      fun a b i _ => starNode_expand k p χ₀ σ₀ hu hw hv huw huv hwv a b i⟩
    rcases h with h | h | h <;> rw [h]
    · exact starWeight_rotate k p χ₀ σ₀ hinj g
    · have h' : Function.Injective ![p, v, u, w] := by
        simp [Function.Injective, Fin.forall_fin_succ] at hinj ⊢
        tauto
      exact (starWeight_rotate k p χ₀ σ₀ h' g).symm
  backtrack := by
    intro u w huw
    refine ⟨((modelEdges k χ₀).dual w u huw.symm).ε', fun a c b i hi i' hi' => ?_⟩
    by_cases h : p ≠ u ∧ p ≠ w
    · exact starNode_backtrack k p χ₀ σ₀ h.1 h.2 huw hi hi'
    · rw [starStateSet, if_pos (by tauto)] at hi
      exact absurd hi (Finset.notMem_empty i)

end Star

section Trees

namespace LinkData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I] [DecidableEq I]
  {T : Type uT} (D : LinkData k C U J I T)

/-- **The trees of a route without loops at its edges are linearly independent.** -/
theorem linearIndependent_tree (hX : ∀ u j, 𝟙 (D.vertexObj u j) ≠ 0) {p a : U} (γ : Route U p a)
    (hγ : ∀ e ∈ γ.edges, ¬e.IsDiag) (b a' : J) :
    LinearIndependent k fun x : D.Lab γ b a' => D.tree γ x := by
  classical
  induction γ generalizing b with
  | nil u =>
    rw [Fintype.linearIndependent_iff]
    intro K hK x
    have hsub : Subsingleton (D.Lab (.nil u) b a') := ⟨fun x y => by cases x; cases y; rfl⟩
    rw [Fintype.sum_subsingleton _ x] at hK
    cases x with | nil => ?_
    refine (smul_eq_zero.1 hK).resolve_right fun h => hX u a' ?_
    have := congrArg (· ≫ (λ_ (D.vertexObj u a')).hom) h
    simp [tree] at this
    exact this.trans Limits.zero_comp
  | @cons u a v γ ih =>
    have hne : u ≠ v := fun h => hγ s(u, v) List.mem_cons_self h
    obtain ⟨ε, hε⟩ := D.backtrack hne
    rw [Fintype.linearIndependent_iff]
    intro K hK x
    obtain ⟨⟨c₀, i₀, x₀⟩, rfl⟩ := (labConsEquiv γ b a').symm.surjective x
    let L : D.word (.cons v γ) ⊗ D.vertexObj a a' ⟶ _ := (α_ _ _ _).hom
    have key : ∀ (c : J) (i : D.states u v c b) (y : D.Lab γ c a'),
        D.node v u b c₀ i₀ ≫ D.edgeObj v u ◁ (D.tree (.cons v γ) (.cons c i y) ≫ L) ≫
            (α_ _ _ _).inv ≫ ε ▷ (D.word γ ⊗ D.vertexObj a a') ≫ (λ_ _).hom =
          (if h : c₀ = c ∧ i₀.1 = i.1 then
            (D.dim c)⁻¹ • eqToHom (congrArg (D.vertexObj u) h.1) else 0) ≫ D.tree γ y := by
      intro c i y
      rw [← hε c b c₀ i.1 i.2 i₀.1 (D.states_comm u v c₀ b ▸ i₀.2)]
      simp only [L, tree, word, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        MonoidalCategory.whiskerLeft_comp]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    have h := congrArg (fun f => D.node v u b c₀ i₀ ≫ D.edgeObj v u ◁ (f ≫ L) ≫
      (α_ _ _ _).inv ≫ ε ▷ (D.word γ ⊗ D.vertexObj a a') ≫ (λ_ _).hom) hK
    simp only [Preadditive.sum_comp, Linear.smul_comp, whiskerLeft_sum,
      MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul,
      Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h
    rw [← (labConsEquiv (D := D) γ b a').symm.sum_comp] at h
    simp only [labConsEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_sigma, Fintype.sum_prod_type,
      key] at h
    rw [Finset.sum_eq_single c₀ (fun c _ hc => ?_) (fun h' => absurd (Finset.mem_univ c₀) h'),
      Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h' => absurd (Finset.mem_univ i₀) h')] at h
    · have hind := Fintype.linearIndependent_iff.1
        (ih (fun e he => hγ e (List.mem_cons_of_mem _ he)) c₀)
        (fun y => K (.cons c₀ i₀ y) * (D.dim c₀)⁻¹) ?_ x₀
      · exact (mul_eq_zero.1 hind).resolve_right (inv_ne_zero (D.dim_ne_zero c₀))
      · simpa [smul_smul, Linear.smul_comp] using h
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [dif_neg fun h' => hi (Subtype.ext h'.2.symm), Limits.zero_comp, smul_zero]
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y _ => ?_
      rw [dif_neg fun h' => hc h'.1.symm, Limits.zero_comp, smul_zero]

end LinkData

end Trees

open Classical in
/-- **The trees at a vertex are linearly independent.** -/
theorem linearIndependent_starLink_tree [Fintype (SimpleClass C)] {V : Type} [LinearOrder V]
    (p : V) (χ₀ : V → V → SimpleClass C) (σ₀ : V → V → V → StateIndex k C) {T : Type uT}
    (corners : T → Fin 3 → V) (R : Finset T)
    (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2]) {q a : V}
    (γ : Route V q a) (hγ : ∀ e ∈ γ.edges, ¬e.IsDiag) (b a' : SimpleClass C) :
    LinearIndependent k fun x : (starLink k p χ₀ σ₀ corners R hR).Lab γ b a' =>
      (starLink k p χ₀ σ₀ corners R hR).tree γ x := by
  refine LinkData.linearIndependent_tree _ (fun u j h => ?_) γ hγ b a'
  refine scalarDim_ne_zero_of_simple k ‹IsFusion k C› j.out ?_
  rw [← scalarTraceForm_id_starObj k p u j]
  exact (congrArg (scalarTraceForm k _) h).trans (map_zero _)

end ShortProofs.TuraevViroExtended
