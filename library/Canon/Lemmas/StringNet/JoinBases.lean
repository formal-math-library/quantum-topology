import Canon.Lemmas.StringNet.FaceDualityTurn
import Canon.Lemmas.StringNet.JoinedVertices
import Canon.Lemmas.StringNet.SphericalFusion

/-!
# Dual bases of joined vertices

Vertices of two faces that have a strand in common are joined along the strand. When the vertices
run through dual bases of the colours of the two faces and the strand runs through the simple
objects, weighted by the dimensions, the joined vertices make dual bases of the colours of the face
that the two faces make together.

## Main definitions

* `StringNet.IsDualFamily`: dual bases for a pairing.

## Main results

* `StringNet.isDualFamily_letterEval_iff`: dual bases of the colours of a face.
* `StringNet.sum_scalarDim_smul_joinVertices`: dual bases of joined vertices.
* `StringNet.isDualFamily_isJoined`: the same in terms of letters.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB TensorNetwork StateSum

section Caps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P P' Q Q' V W : C}

/-- Two nested caps, the inner one first. -/
theorem pairing_nestCap (ζ : 𝟙_ C ⟶ P ⊗ Q) (z : 𝟙_ C ⟶ Q' ⊗ V) (e : Q ⊗ Q' ⟶ 𝟙_ C)
    (g : P ⊗ V ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (ζ ⊗ₘ z) ≫ nestCap e g = ζ ≫ P ◁ contractLeg e z ≫ g := by
  simp only [nestCap, contractLeg, tensorHom_def]
  monoidal

/-- The pairing with a joined vertex. -/
theorem pairing_joinVertices (ζ : 𝟙_ C ⟶ P ⊗ Q) (z₂ : 𝟙_ C ⟶ Q' ⊗ V) (z₁ : 𝟙_ C ⟶ W ⊗ P')
    (e : V ⊗ W ⟶ 𝟙_ C) (e₁ : P ⊗ P' ⟶ 𝟙_ C) (e₂ : Q ⊗ Q' ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (ζ ⊗ₘ joinVertices e z₂ z₁) ≫ nestCap e₂ e₁ =
      (λ_ (𝟙_ C)).inv ≫ ((ζ ≫ P ◁ contractLeg e₂ z₂) ⊗ₘ z₁) ≫ nestCap e e₁ := by
  rw [pairing_nestCap, pairing_nestCap, joinVertices, contractLeg_comp_whiskerLeft,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

/-- The nested caps of a word of letters. -/
abbrev letterEval [RightRigidCategory C] [PivotalCategoryB C] (w : List (Bool × C)) :
    listObj (fun p : Bool × C => signed (!p.1) p.2) w.reverse ⊗
      listObj (fun p : Bool × C => signed p.1 p.2) w ⟶ 𝟙_ C :=
  wordEval (fun p => signed p.1 p.2) (fun p => signed (!p.1) p.2)
    (fun p => signedDuality p.1 p.2) w

variable [Preadditive C]

/-- The mate of a sum of vertices. -/
theorem contractLeg_sum [MonoidalPreadditive C] {J : Type*} (s : Finset J)
    (e : V ⊗ W ⟶ 𝟙_ C) (φ : J → (𝟙_ C ⟶ W ⊗ Q)) :
    contractLeg e (∑ b ∈ s, φ b) = ∑ b ∈ s, contractLeg e (φ b) := by
  simp only [contractLeg, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The vertices `x` and `z` make dual bases for the pairing `e`. -/
def IsDualFamily (e : Q ⊗ P ⟶ 𝟙_ C) {J : Type*} [Fintype J] (x : J → (𝟙_ C ⟶ Q))
    (z : J → (𝟙_ C ⟶ P)) : Prop :=
  ∀ ζ : 𝟙_ C ⟶ Q, ∑ a, ((λ_ (𝟙_ C)).inv ≫ (ζ ⊗ₘ z a) ≫ e) ≫ x a = ζ

/-- Dual bases are carried along isomorphisms. -/
theorem IsDualFamily.comp {e : Q ⊗ P ⟶ 𝟙_ C} {J : Type*} [Fintype J] {x : J → (𝟙_ C ⟶ Q)}
    {z : J → (𝟙_ C ⟶ P)} (h : IsDualFamily e x z) (α : Q ≅ Q') (β : P ≅ P')
    {e' : Q' ⊗ P' ⟶ 𝟙_ C} (he : (α.hom ⊗ₘ β.hom) ≫ e' = e) :
    IsDualFamily e' (fun a => x a ≫ α.hom) fun a => z a ≫ β.hom := fun ζ => by
  have h' := congrArg (· ≫ α.hom) (h (ζ ≫ α.inv))
  simp only [Preadditive.sum_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← he,
    tensorHom_comp_tensorHom_assoc] at h'
  simpa only [Category.assoc] using h'

/-- Dual bases for equal pairings. -/
theorem IsDualFamily.congr {e : Q ⊗ P ⟶ 𝟙_ C} {e' : Q' ⊗ P' ⟶ 𝟙_ C} {J : Type*} [Fintype J]
    {x : J → (𝟙_ C ⟶ Q)} {z : J → (𝟙_ C ⟶ P)} {x' : J → (𝟙_ C ⟶ Q')} {z' : J → (𝟙_ C ⟶ P')}
    (h : IsDualFamily e x z) (hQ : Q' = Q) (hP : P' = P) (he : HEq e' e)
    (hx : ∀ a, HEq (x' a) (x a)) (hz : ∀ a, HEq (z' a) (z a)) : IsDualFamily e' x' z' := by
  subst hQ hP
  obtain rfl := eq_of_heq he
  obtain rfl : x' = x := funext fun a => eq_of_heq (hx a)
  obtain rfl : z' = z := funext fun a => eq_of_heq (hz a)
  exact h

end Caps

section Face

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- Dual bases of the colours of a face. -/
theorem isDualFamily_wordDuality_iff {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {o : Orientation M} {X : E → C} {base : {b : F → D // ∀ f, M.face (b f) = f}} {f : F}
    {J : Type*} [Fintype J]
    {x : J → (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)}
    {z : J → (𝟙_ C ⟶ boundaryWord M o base.1 X f)} :
    IsDualFamily (wordDuality M o X base f).evaluation x z ↔
      ∀ ζ, ∑ a, faceDuality M o k X base f ζ (z a) • x a = ζ := by
  refine forall_congr' fun ζ => ?_
  simp only [faceDuality_spec _ _ k, Linear.smul_comp, Category.id_comp]

/-- Dual bases of the colours of a face, in terms of its letters. -/
theorem isDualFamily_letterEval_iff {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {o : Orientation M} {X : E → C} {base : {b : F → D // ∀ f, M.face (b f) = f}} {f : F}
    {w : List (Bool × C)} (hw : faceLetters M o X base.1 f = w) {J : Type*} [Fintype J]
    {x : J → (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)}
    {z : J → (𝟙_ C ⟶ boundaryWord M o base.1 X f)}
    {x' : J → (𝟙_ C ⟶ listObj (fun p : Bool × C => signed (!p.1) p.2) w.reverse)}
    {z' : J → (𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) w)}
    (hx : ∀ a, HEq (x' a) (x a)) (hz : ∀ a, HEq (z' a) (z a)) :
    IsDualFamily (letterEval w) x' z' ↔ ∀ ζ, ∑ a, faceDuality M o k X base f ζ (z a) • x a = ζ := by
  subst hw
  rw [← isDualFamily_wordDuality_iff]
  have hQ := boundaryWord_mirror_eq_letters M o X base f
  have hP := boundaryWord_eq_letters M o X base.1 f
  have he := heq_wordDuality_letters M o X base f
  exact ⟨fun h => h.congr hQ hP he (fun a => (hx a).symm) fun a => (hz a).symm,
    fun h => h.congr hQ.symm hP.symm he.symm hx hz⟩

end Face

section Bases

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C] {P P' Q Q' : C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The pairing with a vertex whose first leg is dual to its last leg is a trace. -/
theorem leftTrace_comp_contractLeg {X : C} (f : X ⟶ Q) (z : 𝟙_ C ⟶ Q' ⊗ X) (e : Q ⊗ Q' ⟶ 𝟙_ C) :
    leftTrace (f ≫ contractLeg e z) = (λ_ (𝟙_ C)).inv ≫
      ((pivotalCoevaluation X ≫ (Xᘁ : C) ◁ f) ⊗ₘ z) ≫ nestCap e (ε_ X (Xᘁ : C)) := by
  rw [pairing_nestCap, leftTrace, pivotalCoevaluation]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **Completeness** for dual bases of the vertices with one simple leg. -/
theorem sum_scalarDim_smul_contractLeg [Fintype (SimpleClass C)] (e : Q ⊗ Q' ⟶ 𝟙_ C)
    {J : SimpleClass C → Type*} [∀ i, Fintype (J i)]
    {x : ∀ i, J i → (𝟙_ C ⟶ (i.outᘁ : C) ⊗ Q)} {z : ∀ i, J i → (𝟙_ C ⟶ Q' ⊗ i.out)}
    (hx : ∀ i, IsDualFamily (nestCap e (ε_ i.out (i.outᘁ : C))) (x i) (z i)) :
    ∑ i, scalarDim k i.out • ∑ b, contractLeg e (z i b) ≫
      contractLeg (pivotalEvaluation i.out) (x i b) = 𝟙 Q := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  refine sum_scalarDim_smul_sum_comp k ‹_› Q
    (fun i b => contractLeg (pivotalEvaluation i.out) (x i b))
    (fun i b => contractLeg e (z i b)) fun i => ?_
  have h₁ (f : i.out ⟶ Q) : ∑ b, tracePairing (scalarTraceForm k) i.out Q f
      (contractLeg e (z i b)) • contractLeg (pivotalEvaluation i.out) (x i b) = f := by
    have h := congrArg (contractLeg (pivotalEvaluation i.out))
      (hx i (pivotalCoevaluation i.out ≫ (i.outᘁ : C) ◁ f))
    rw [contractLeg_comp_whiskerLeft, contractLeg_pivotalEvaluation_pivotalCoevaluation,
      Category.id_comp, contractLeg_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    rw [← leftTrace_comp_contractLeg, tracePairing_apply, scalarTraceForm_apply k hunit,
      scalarTrace, ← contractLeg_smul, ← Category.id_comp (x i b), ← Linear.smul_comp,
      endScalar_smul_id_eq hunit, Category.id_comp]
  refine ⟨h₁, fun g => sub_eq_zero.1 ?_⟩
  refine (isNonDegenerate_of_isFusion k ‹_› i.out Q).2 _ fun f => ?_
  rw [← endScalar_smul_id_eq (k := k) hunit (leftTrace _)]
  change scalarTrace k _ • _ = _
  rw [← scalarTraceForm_apply k hunit, ← tracePairing_apply, map_sub]
  nth_rw 2 [← h₁ f]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm,
    sub_self, zero_smul]

/-- **Dual bases of joined vertices.** Two vertices with the legs `P` and `Q` and one simple leg
each, in dual bases, make dual bases of the vertices with the legs `P ⊗ Q`. -/
theorem sum_scalarDim_smul_joinVertices [Fintype (SimpleClass C)] (e₁ : P ⊗ P' ⟶ 𝟙_ C)
    (e₂ : Q ⊗ Q' ⟶ 𝟙_ C) {J₁ J₂ : SimpleClass C → Type*} [∀ i, Fintype (J₁ i)]
    [∀ i, Fintype (J₂ i)] {x₁ : ∀ i, J₁ i → (𝟙_ C ⟶ P ⊗ i.out)}
    {z₁ : ∀ i, J₁ i → (𝟙_ C ⟶ (i.outᘁ : C) ⊗ P')} {x₂ : ∀ i, J₂ i → (𝟙_ C ⟶ (i.outᘁ : C) ⊗ Q)}
    {z₂ : ∀ i, J₂ i → (𝟙_ C ⟶ Q' ⊗ i.out)}
    (h₁ : ∀ i, IsDualFamily (nestCap (pivotalEvaluation i.out) e₁) (x₁ i) (z₁ i))
    (h₂ : ∀ i, IsDualFamily (nestCap e₂ (ε_ i.out (i.outᘁ : C))) (x₂ i) (z₂ i))
    (ζ : 𝟙_ C ⟶ P ⊗ Q) :
    ∑ i, scalarDim k i.out • ∑ b, ∑ a, ((λ_ (𝟙_ C)).inv ≫
        (ζ ⊗ₘ joinVertices (pivotalEvaluation i.out) (z₂ i b) (z₁ i a)) ≫ nestCap e₂ e₁) ≫
      joinVertices (pivotalEvaluation i.out) (x₁ i a) (x₂ i b) = ζ := by
  have h (i : SimpleClass C) (b : J₂ i) : ∑ a, ((λ_ (𝟙_ C)).inv ≫
        (ζ ⊗ₘ joinVertices (pivotalEvaluation i.out) (z₂ i b) (z₁ i a)) ≫ nestCap e₂ e₁) ≫
      joinVertices (pivotalEvaluation i.out) (x₁ i a) (x₂ i b) =
      ζ ≫ P ◁ (contractLeg e₂ (z₂ i b) ≫ contractLeg (pivotalEvaluation i.out) (x₂ i b)) := by
    have h := congrArg (· ≫ P ◁ contractLeg (pivotalEvaluation i.out) (x₂ i b))
      (h₁ i (ζ ≫ P ◁ contractLeg e₂ (z₂ i b)))
    simp only [Preadditive.sum_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pairing_joinVertices, joinVertices, Category.assoc, Category.assoc]
  have hQ := congrArg (fun f => ζ ≫ P ◁ f) (sum_scalarDim_smul_contractLeg k e₂ h₂)
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Linear.comp_smul, MonoidalCategory.whiskerLeft_id, Category.comp_id] at hQ
  simp only [h, hQ]

/-- **Dual bases of joined vertices, in terms of letters.** The word `A ++ B` is made of two words
that have one letter in common, the last letter of the first one and the first letter of the second
one. -/
theorem isDualFamily_isJoined [Fintype (SimpleClass C)] (A B : List (Bool × C))
    {J₁ J₂ : SimpleClass C → Type*} [∀ i, Fintype (J₁ i)] [∀ i, Fintype (J₂ i)]
    {x₁ : ∀ i, J₁ i → (𝟙_ C ⟶
      listObj (fun p : Bool × C => signed (!p.1) p.2) ((false, i.out) :: B).reverse)}
    {z₁ : ∀ i, J₁ i → (𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((false, i.out) :: B))}
    {x₂ : ∀ i, J₂ i → (𝟙_ C ⟶
      listObj (fun p : Bool × C => signed (!p.1) p.2) (A ++ [(true, i.out)]).reverse)}
    {z₂ : ∀ i, J₂ i → (𝟙_ C ⟶
      listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(true, i.out)]))}
    (h₁ : ∀ i, IsDualFamily (letterEval ((false, i.out) :: B)) (x₁ i) (z₁ i))
    (h₂ : ∀ i, IsDualFamily (letterEval (A ++ [(true, i.out)])) (x₂ i) (z₂ i))
    {x : ∀ i, J₁ i → J₂ i → (𝟙_ C ⟶
      listObj (fun p : Bool × C => signed (!p.1) p.2) (A ++ B).reverse)}
    {z : ∀ i, J₁ i → J₂ i → (𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ B))}
    (hx : ∀ i a b, IsJoined (((false, i.out) :: B).reverse.map fun p => (!p.1, p.2))
      ((A ++ [(true, i.out)]).reverse.map fun p => (!p.1, p.2)) (x₁ i a) (x₂ i b) (x i a b))
    (hz : ∀ i a b, IsJoined (A ++ [(true, i.out)]) ((false, i.out) :: B) (z₂ i b) (z₁ i a)
      (z i a b)) :
    IsDualFamily (letterEval (A ++ B))
      (fun j : Σ i, J₁ i × J₂ i => scalarDim k j.1.out • x j.1 j.2.1 j.2.2)
      fun j => z j.1 j.2.1 j.2.2 := by
  intro ζ
  simp only [Linear.comp_smul, Fintype.sum_sigma, Fintype.sum_prod_type_right, ← Finset.smul_sum]
  have hr (i : SimpleClass C) : (A ++ [(true, i.out)]).reverse = (true, i.out) :: A.reverse := by
    simp
  let Φ := castIso (fun p : Bool × C => signed (!p.1) p.2)
    (List.reverse_append (as := A) (bs := B)) ≪≫
    appIso (fun p : Bool × C => signed (!p.1) p.2) B.reverse A.reverse
  have hz' (i : SimpleClass C) (a : J₁ i) (b : J₂ i) : z i a b ≫ (appIso _ A B).hom =
      joinVertices (pivotalEvaluation i.out) (z₂ i b ≫ (appIso _ A [(true, i.out)] ≪≫
        whiskerLeftIso _ (ρ_ _)).hom) (z₁ i a ≫ (Iso.refl _).hom) := by
    have h := eq_of_heq ((hz i a b).heq
      ⟨true, i.out, A, B, z₂ i b, z₁ i a, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ HEq.rfl HEq.rfl)
    rw [h, joinLetters, joinWords, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (joinVertices _ _) (Category.comp_id _).symm
  have hx' (i : SimpleClass C) (a : J₁ i) (b : J₂ i) : x i a b ≫ Φ.hom =
      joinVertices (pivotalEvaluation i.out) (x₁ i a ≫ (listObjReverseCons _ (false, i.out) B).hom)
        (x₂ i b ≫ (castIso _ (hr i)).hom) := by
    have hc {l l' : List (Bool × C)} (e : l = l')
        (f : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed (!p.1) p.2) l) :
        HEq (f ≫ (castIso _ e).hom) f := comp_eqToHom_heq f (congrArg _ e)
    have hJ := isJoined_joinWords (fun p : Bool × C => (!p.1, p.2)) (x := (true, i.out))
      (y := (false, i.out)) rfl (e := pivotalEvaluation i.out) HEq.rfl
      (x₁ i a ≫ (castIso _ List.reverse_cons).hom) (x₂ i b ≫ (castIso _ (hr i)).hom)
    have h := eq_of_heq ((hc List.reverse_append (x i a b)).trans ((hx i a b).heq
      (hJ.congr (congrArg _ List.reverse_cons) (congrArg _ (hr i)) HEq.rfl HEq.rfl HEq.rfl)
        (hc _ _).symm (hc _ _).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      ((Category.comp_id _).trans (congrArg (joinVertices _ · _) (Category.assoc _ _ _))))
  have key := sum_scalarDim_smul_joinVertices k (letterEval B) (letterEval A)
    (fun i => (h₁ i).comp (listObjReverseCons _ (false, i.out) B) (Iso.refl _) (by
      rw [Iso.refl_hom, tensorHom_id]
      rfl))
    (fun i => (h₂ i).comp (castIso _ (hr i)) (appIso _ A [(true, i.out)] ≪≫
      whiskerLeftIso _ (ρ_ _)) (wordEval_append_singleton _ _ _ (true, i.out) A).symm)
    (ζ ≫ Φ.hom)
  rw [← cancel_mono Φ.hom]
  refine Eq.trans ?_ key
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => ?_)
  refine Eq.trans (Category.assoc _ _ _) (congrArg₂ (· ≫ ·) ?_ (hx' i a b))
  refine Eq.trans ?_ (congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ (ζ ≫ Φ.hom ⊗ₘ t) ≫
    nestCap (letterEval A) (letterEval B)) (hz' i a b))
  rw [← tensorHom_comp_tensorHom_assoc]
  exact congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ (ζ ⊗ₘ z i a b) ≫ t) (wordEval_append _ _ _ A B)

end Bases

end StringNet
