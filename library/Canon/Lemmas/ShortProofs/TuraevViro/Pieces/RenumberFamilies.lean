/-
The families of states of a triangle in any order of its corners.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipWeight
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberLabels

/-!
# States of triangles under a renumbering

The pairing of two states is kept by cyclic exchanges of the corners and changes the sides under
the others.  States of a labelled complex for every order give back the weights of its
tetrahedra, and along an edge isomorphism they keep them for both signs.

## Main definitions

* `edgeLabels`: the labels of a labelled complex on all pairs of vertices.
* `constState`: the states of one recorded state in every order.

## Main results

* `tr_rotate_states`, `tr_reverse_states`: the pairing in another order of the corners.
* `weightAt_eq_tetrahedronWeight`: the weight of a tetrahedron in any order of its vertices.
* `push_constState_of_lt`: a triangle that keeps its order keeps its states.
-/

universe w v u x y

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork
open ShortProofs.TuraevViroRelative (StateIndex stateIndex stateRank sum_stateIndex)
open TuraevViro (label modelBasis modelDualBasis)

namespace ShortProofs.TuraevViroExtended

section Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {V : Type x}
  {O : EdgeObjects tr V}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc

/-- An exchange of the first two corners changes the sides of a pairing. -/
theorem tr_swapFirst {a b c : V} (h : a ≠ b) (t t' : O.TriState b a c) :
    tr _ ((O.swapFirst h t).1 ≫ (O.swapFirst h t').2) = tr _ (t'.1 ≫ t.2) := by
  simp only [EdgeObjects.swapFirst]
  rw [(O.dual a b h).tr_comp_bendR hcyc, TraceDual.symm_bendR_unbendR]

/-- An exchange of the last two corners changes the sides of a pairing. -/
theorem tr_swapLast {a b c : V} (h : b ≠ c) (t t' : O.TriState a c b) :
    tr _ ((O.swapLast h t).1 ≫ (O.swapLast h t').2) = tr _ (t'.1 ≫ t.2) := by
  simp only [EdgeObjects.swapLast]
  rw [(O.dual b c h).tr_comp_bendL hcyc, TraceDual.symm_bendL_unbendL]

variable {T U : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z} (hT : O.IsEquivariant T)
  (hU : O.IsEquivariant U)

include hT hU

/-- A cyclic exchange of the corners keeps the pairing. -/
theorem tr_rotate_states {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tr _ ((T c a b hac.symm hbc.symm hab).1 ≫ (U c a b hac.symm hbc.symm hab).2) =
      tr _ ((T a b c hab hac hbc).1 ≫ (U a b c hab hac hbc).2) := by
  rw [← hT.first c a b hac.symm hbc.symm hab, ← hU.first c a b hac.symm hbc.symm hab,
    tr_swapFirst hcyc, ← hT.last a c b hac hab hbc.symm, ← hU.last a c b hac hab hbc.symm,
    tr_swapLast hcyc]

/-- The opposite order changes the sides of the pairing. -/
theorem tr_reverse_states {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tr _ ((T c b a hbc.symm hac.symm hab.symm).1 ≫ (U c b a hbc.symm hac.symm hab.symm).2) =
      tr _ ((U a b c hab hac hbc).1 ≫ (T a b c hab hac hbc).2) := by
  rw [← hT.last c b a hbc.symm hac.symm hab.symm, ← hU.last c b a hbc.symm hac.symm hab.symm,
    tr_swapLast hcyc, tr_rotate_states hcyc hU hT hab hac hbc]

end Pairing

namespace EdgeIso

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {V : Type x}
  {O' O : EdgeObjects tr V} (φ : EdgeIso O' O)
  {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O'.TriState x y z}

/-- The weights of both signs are kept by an edge isomorphism. -/
theorem weightAt_push_of_equivariant
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hT : O'.IsEquivariant T) (σ : Bool) (w : Fin 4 → V) (hw : Function.Injective w) :
    O.weightAt (fun x y z h₁ h₂ h₃ => φ.push (T x y z h₁ h₂ h₃)) σ w hw =
      O'.weightAt T σ w hw := by
  cases σ
  · exact φ.weightAt_push hcyc w hw
  · have hs : (true ^^ decide (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1)) = false := by
      decide
    rw [← (φ.isEquivariant_push hT).weightAt_perm _ hcyc (Equiv.swap 0 1) true w hw,
      ← hT.weightAt_perm _ hcyc (Equiv.swap 0 1) true w hw]
    simp only [hs]
    exact φ.weightAt_push hcyc _ _

/-- The zero state goes to zero. -/
theorem push_zero [MonoidalPreadditive C] {x y z : V} : φ.push (0 : O'.TriState x y z) = 0 := by
  simp [push, Prod.ext_iff]

end EdgeIso

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A dual pair on recorded states that vanishes on other labels, on the states with the given
labels. -/
theorem isDualPair_restrict [Fintype (SimpleClass C)] {a b c : SimpleClass C}
    {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {p : X →ₗ[k] Y →ₗ[k] k} {e : StateIndex k C → X} {e' : StateIndex k C → Y}
    (h : IsDualPair p e e') (he : ∀ i, i.labels ≠ (a, b, c) → e i = 0)
    (he' : ∀ i, i.labels ≠ (a, b, c) → e' i = 0) :
    IsDualPair p (fun i : Fin (stateRank k a b c) => e ⟨a, b, c, i⟩)
      fun i => e' ⟨a, b, c, i⟩ :=
  ⟨fun f => (sum_stateIndex k (fun i => p f (e' i) • e i)
      fun i hi => by rw [he i hi, smul_zero]).symm.trans (h.1 f),
    fun f => (sum_stateIndex k (fun i => p (e i) f • e' i)
      fun i hi => by rw [he' i hi, smul_zero]).symm.trans (h.2 f)⟩

section Labels

variable {V : Type} [LT V] [DecidableEq V] {L : PreAbstractSimplicialComplex V} [L.IsOrdered]

open Classical in
/-- The labels of a labelled complex on all pairs of vertices. -/
def edgeLabels (ℓ : L.OrdEdge → SimpleClass C) (a b : V) : SimpleClass C :=
  if h : a < b ∧ {a, b} ∈ L.faces then ℓ ⟨(a, b), h⟩ else SimpleClass.unit k C

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] in
omit [L.IsOrdered] in
/-- The label of an edge. -/
theorem edgeLabels_edge (ℓ : L.OrdEdge → SimpleClass C) (e : L.OrdEdge) :
    edgeLabels k ℓ e.1.1 e.1.2 = ℓ e :=
  dif_pos e.2

end Labels

/-- The states of one recorded state in every order of the corners. -/
abbrev constState {V : Type x} [LinearOrder V] (χ : V → V → SimpleClass C) (i : StateIndex k C) :
    ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → (modelEdges k χ).TriState x y z :=
  modelState k χ fun _ _ _ => i

section States

variable {V : Type x} [LinearOrder V] (χ : V → V → SimpleClass C)

/-- The states of a triangle depend only on its recorded state. -/
theorem modelState_congr {s s' : V → V → V → StateIndex k C} {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ p q r, p < q → q < r → ({p, q, r} : Set V) = {a, b, c} → s p q r = s' p q r) :
    modelState k χ s a b c hab hac hbc = modelState k χ s' a b c hab hac hbc := by
  simp only [modelState, labelledState, EdgeObjects.toOrder]
  split_ifs
  all_goals rw [h _ _ _ ?_ ?_ ?_]
  all_goals first | order | (ext; simp; tauto)

/-- The states of increasing corners are orthonormal on states with the labels of the sides. -/
theorem tr_constState [Fintype (SimpleClass C)] {a b c : V} (hab : a < b) (hbc : b < c)
    (i j : Fin (stateRank k (χ b c) (χ a c) (χ a b))) :
    scalarTraceForm k _
        ((constState k χ ⟨_, _, _, i⟩ a b c hab.ne (hab.trans hbc).ne hbc.ne).1 ≫
          (constState k χ ⟨_, _, _, j⟩ a b c hab.ne (hab.trans hbc).ne hbc.ne).2) =
      if i = j then 1 else 0 := by
  simp only [constState, modelState, labelledState, EdgeObjects.toOrder_of_lt _ _ hab hbc,
    increasingState, stateVec_mk, stateCovec_mk]
  have key : ∀ {A B D A' B' D' : C} (hA : A' = A) (hB : B' = B) (hD : D' = D) (g : B ⟶ A ⊗ D)
      (g' : A ⊗ D ⟶ B),
      scalarTraceForm k B' ((eqToHom hB ≫ g ≫ (eqToHom hA.symm ⊗ₘ eqToHom hD.symm)) ≫
        (eqToHom hA ⊗ₘ eqToHom hD) ≫ g' ≫ eqToHom hB.symm) = scalarTraceForm k B (g ≫ g') := by
    intro A B D A' B' D' hA hB hD g g'
    subst hA hB hD
    simp
  refine (key (modelObj_of_lt k χ hbc) (modelObj_of_lt k χ (hab.trans hbc))
    (modelObj_of_lt k χ hab) _ _).trans ?_
  have h := tracePairing_modelDualBasis k (label k (χ b c)) (label k (χ a c)) (label k (χ a b))
    (modelBasis k (label k _) (label k _) (label k _) i) j
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  exact h

variable {V' : Type y} [LinearOrder V'] (f : V ≃ V')

/-- **A triangle that keeps its order keeps its states.** -/
theorem push_constState_of_lt (i : StateIndex k C) {a b c : V} (hab : a < b) (hbc : b < c)
    (hab' : f a < f b) (hbc' : f b < f c) :
    (renumberIso k f χ).push
        (constState k (renumberLabels k f χ) i (f a) (f b) (f c) hab'.ne (hab'.trans hbc').ne
          hbc'.ne : (renumberEdges k f χ).TriState a b c) =
      constState k χ i a b c hab.ne (hab.trans hbc).ne hbc.ne := by
  simp only [EdgeIso.push, renumberIso,
    renumberObjIso_of_agree k (iff_of_true (hab.trans hbc) (hab'.trans hbc'))
      (renumberObj_lt_lt k (hab.trans hbc) (hab'.trans hbc')),
    renumberObjIso_of_agree k (iff_of_true hab hab') (renumberObj_lt_lt k hab hab'),
    renumberObjIso_of_agree k (iff_of_true hbc hbc') (renumberObj_lt_lt k hbc hbc'),
    constState, modelState, labelledState, EdgeObjects.toOrder_of_lt _ _ hab hbc,
    EdgeObjects.toOrder_of_lt _ _ hab' hbc', increasingState, eqToIso.hom, eqToIso.inv]
  have key : ∀ {j₀ j₁ j₂ j₀' j₁' j₂' : SimpleClass C} {A B D A' B' D' : C} (_ : j₀' = j₀)
      (_ : j₁' = j₁) (_ : j₂' = j₂) (pA : A' = A) (pB : B' = B) (pD : D' = D)
      (qA : A' = j₀'.out) (qB : B' = j₁'.out) (qD : D' = j₂'.out) (rA : A = j₀.out)
      (rB : B = j₁.out) (rD : D = j₂.out),
      ((eqToHom pB.symm ≫ (eqToHom qB ≫ stateVec k j₀' j₁' j₂' i ≫
          (eqToHom qA.symm ⊗ₘ eqToHom qD.symm)) ≫ (eqToHom pA ⊗ₘ eqToHom pD),
        (eqToHom pA.symm ⊗ₘ eqToHom pD.symm) ≫ ((eqToHom qA ⊗ₘ eqToHom qD) ≫
          stateCovec k j₀' j₁' j₂' i ≫ eqToHom qB.symm) ≫ eqToHom pB) :
        (B ⟶ A ⊗ D) × (A ⊗ D ⟶ B)) =
      (eqToHom rB ≫ stateVec k j₀ j₁ j₂ i ≫ (eqToHom rA.symm ⊗ₘ eqToHom rD.symm),
        (eqToHom rA ⊗ₘ eqToHom rD) ≫ stateCovec k j₀ j₁ j₂ i ≫ eqToHom rB.symm) := by
    intro j₀ j₁ j₂ j₀' j₁' j₂' A B D A' B' D' h₀ h₁ h₂ pA pB pD qA qB qD rA rB rD
    subst h₀ h₁ h₂ pA pB pD qA qB qD
    simp
  exact key (renumberLabels_apply_of_lt k hbc) (renumberLabels_apply_of_lt k (hab.trans hbc))
    (renumberLabels_apply_of_lt k hab) (renumberObj_lt_lt k hbc hbc')
    (renumberObj_lt_lt k (hab.trans hbc) (hab'.trans hbc')) (renumberObj_lt_lt k hab hab')
    _ _ _ _ _ _

end States

open Classical in
/-- **The weight of a tetrahedron in any order of its vertices**: `b` is true exactly when the
order lies in `P`. -/
theorem weightAt_eq_tetrahedronWeight [Fintype (SimpleClass C)] {m : ℕ}
    {L : PreAbstractSimplicialComplex (Fin m)} (P : Set (Fin 4 → Fin m))
    (z : TuraevViro.RelativeComplex.LabelledState k C L) (σ : L.OrdTetrahedron)
    (χ : Fin m → Fin m → SimpleClass C) (s : Fin m → Fin m → Fin m → StateIndex k C)
    (hχ : ∀ e : L.OrdEdge, χ e.1.1 e.1.2 = z.1 e)
    (hs : ∀ t : L.OrdTriangle, s t.1.1 t.1.2.1 t.1.2.2 = stateIndex k z.1 t (z.2 t))
    (τ : Equiv.Perm (Fin 4)) (b : Bool)
    (hb : σ.toFun ∈ P ↔ (b ^^ decide (Equiv.Perm.sign τ = -1)) = true) :
    (modelEdges k χ).weightAt (modelState k χ s) b (σ.toFun ∘ τ)
        (σ.toFun_injective.comp τ.injective) =
      (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) P
        (fun e => label k (z.1 e)) z.2 σ := by
  set b' := b ^^ decide (Equiv.Perm.sign τ = -1) with hb'
  have hbb : b = (b' ^^ decide (Equiv.Perm.sign τ = -1)) := by
    rw [hb']
    cases b <;> cases decide (Equiv.Perm.sign τ = -1) <;> rfl
  have hmono : StrictMono σ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]
  rw [hbb, (isEquivariant_modelState k χ s).weightAt_perm _ (scalarTraceForm_cyclic k) τ b'
      σ.toFun σ.toFun_injective, tetrahedronWeight_eq_tetScalar,
    weightAt_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
      (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k)
      (isDualPair_stateVec k) b' σ.toFun hmono]
  unfold tetScalar
  by_cases hP : σ.toFun ∈ P
  case' pos => rw [if_pos hP, if_pos (hb.1 hP)]
  case' neg => rw [if_neg hP, if_neg (hb.not.1 hP)]
  all_goals
    congr 1
    all_goals first
      | exact hχ σ.face3.edge2
      | exact hχ σ.face3.edge1
      | exact hχ σ.face3.edge0
      | exact hχ σ.face0.edge0
      | exact hχ σ.face0.edge1
      | exact hχ σ.face1.edge1
      | exact hs σ.face0
      | exact hs σ.face1
      | exact hs σ.face2
      | exact hs σ.face3

end ShortProofs.TuraevViroExtended
