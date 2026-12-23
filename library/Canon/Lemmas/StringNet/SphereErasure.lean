import Canon.Lemmas.StringNet.EdgeMoveFlip
import Canon.Lemmas.StringNet.Planar.Rebase
import Canon.Lemmas.StringNet.SphereCompose
import Canon.Lemmas.StringNet.SphereRenaming

/-!
# The evaluation on the sphere and an erased edge

When an edge between two different faces of a cell decomposition of the sphere is erased, the two
vertices of a coloured graph dual to it that lie in these faces are joined along the strand across
the edge, and the evaluation of the graph does not change.

## Main definitions

* `StringNet.joinVertices`, `StringNet.joinWords`: two vertices joined along the last leg of the
  first one and the first leg of the second one.

## Main results

* `StringNet.graphEvaluation_eraseEdge`: the evaluation does not change.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Join

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two vertices joined along the last leg of the first one and the first leg of the second one. -/
def joinVertices {A Y X B : C} (e : Y ⊗ X ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ Y) (φ₂ : 𝟙_ C ⟶ X ⊗ B) :
    𝟙_ C ⟶ A ⊗ B :=
  φ₁ ≫ A ◁ contractLeg e φ₂

/-- Two vertices joined along the last leg of the first one and the first leg of the second one, for
words of legs. -/
def joinWords {D : Type t} (L : D → C) {x y : D} (e : L y ⊗ L x ⟶ 𝟙_ C) (A B : List D)
    (φ₁ : 𝟙_ C ⟶ listObj L (A ++ [y])) (φ₂ : 𝟙_ C ⟶ listObj L (x :: B)) :
    𝟙_ C ⟶ listObj L (A ++ B) :=
  joinVertices e (φ₁ ≫ (appIso L A [y]).hom ≫ _ ◁ (ρ_ (L y)).hom) φ₂ ≫ (appIso L A B).inv

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Two vertices joined along the first legs, after the first vertex is turned. -/
theorem contractLeg_turnEquiv {A P Q B : C} (e : Q ⊗ P ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ P)
    (φ₂ : 𝟙_ C ⟶ Q ⊗ B) :
    φ₂ ≫ contractLeg e (turnEquiv A P φ₁) ▷ B =
      joinVertices (((λ_ P).inv ≫ pivotalCoevaluation Q ▷ P ≫ (α_ (Qᘁ : C) Q P).hom ≫
        (Qᘁ : C) ◁ e ≫ (ρ_ (Qᘁ : C)).hom) ▷ Q ≫ ε_ Q (Qᘁ : C)) φ₁ φ₂ := by
  refine (turnEquiv A B).injective ?_
  rw [turnEquiv_contractLeg, joinVertices, ← id_tensorHom A, turnEquiv_comp_tensorHom,
    tensorHom_id]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- A vertex whose last leg becomes its first leg. -/
theorem turnWalk_last (L : D → C) {x d : D} {A : List D} (hA : walk M x = A ++ [d])
    (hd : walk M d = d :: A) (h : M.face x = M.face d) (ψ : 𝟙_ C ⟶ listObj L (walk M x)) :
    turnWalk M L h ψ ≫ (castIso L hd).hom =
      turnEquiv (listObj L A) (L d)
        (ψ ≫ (castIso L hA).hom ≫ (appIso L A [d]).hom ≫ _ ◁ (ρ_ (L d)).hom) := by
  have hn := nodup_walk M x
  rw [hA] at hn
  have hd' : d ∉ A := fun h => (List.disjoint_of_nodup_append hn) h (List.mem_singleton_self d)
  have hi : walkIndex M x d = A.length := by
    classical
    rw [walkIndex, hA, List.idxOf_append_of_notMem hd']
    simp
  have hlen := congrArg List.length hA
  rw [List.length_iterate, List.length_append, List.length_singleton] at hlen
  obtain ⟨h₁, h₂⟩ := List.append_inj ((walk_eq_append h).symm.trans hA) (by
    rw [List.length_iterate, hi])
  have h₃ : (appIso L [d] A).inv = (ρ_ (L d)).hom ▷ listObj L A := by
    rw [appIso_cons_inv]
    simp
  rw [turnWalk, turnList_congr L h₁ h₂ _ _ hA hd, turnList_apply, h₃]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc ψ, ← Category.assoc, ← Category.assoc, ← tensorHom_id,
    ← turnEquiv_comp_tensorHom, id_tensorHom]

/-- The sides of a face from a dart on and from the following dart on. -/
theorem walk_of_next {d : D} {A : List D} (hA : walk M ((M.rot⁻¹ * M.flip) d) = A ++ [d]) :
    walk M d = d :: A := by
  have hp := walk_period_pos M d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hw : walk M ((M.rot⁻¹ * M.flip) d) =
      List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) (n + 1) := by
    rw [walk, Function.minimalPeriod_apply ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d), hn]
  rw [List.iterate_add] at hw
  have h := List.append_inj_left' (hw.symm.trans hA) (by simp)
  rw [walk, hn, List.iterate, h]

end Join

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- **The evaluation on the sphere when an edge is erased**: the two vertices at the ends of the
strand across the edge are joined. -/
theorem graphEvaluation_eraseEdge (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = (M.rot⁻¹ * M.flip) d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x))) {A B : List D}
    (hA : walk M ((M.rot⁻¹ * M.flip) d) = A ++ [d]) (hB : walk M (M.flip d) = M.flip d :: B)
    {e : leg M o X d ⊗ leg M o X (M.flip d) ⟶ 𝟙_ C} (he : HEq e (legPairing o X (M.flip d)))
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f}
    {φ₁ : 𝟙_ C ⟶ listObj (leg M o X) (A ++ [d])} (h₁ : HEq φ₁ (ψ (M.face d)))
    {φ₂ : 𝟙_ C ⟶ listObj (leg M o X) (M.flip d :: B)} (h₂ : HEq φ₂ (ψ (M.face (M.flip d))))
    (hψ₀ : ∀ f, M.face (ι (base'.1 f)) = M.face d →
      HEq (ψ' f) (joinWords (leg M o X) e A B φ₁ φ₂))
    (hψ : ∀ f, M.face (ι (base'.1 f)) ≠ M.face d → HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M' hM' o' base' X' ψ' = graphEvaluation k M hM o base X ψ := by
  classical
  let base₂ : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨Function.update base.1 (M.face d) d, fun f => by
      obtain rfl | hf := eq_or_ne f (M.face d)
      · rw [Function.update_self]
      · rw [Function.update_of_ne hf, base.2]⟩
  have hd₂ : base₂.1 (M.face d) = d := Function.update_self (M.face d) d base.1
  have hne : M.face (M.flip d) ≠ M.face d := h.face_ne.symm
  have hd₂' : base₂.1 (M.face (M.flip d)) = M.flip d :=
    (Function.update_of_ne hne d base.1).trans hd'
  have hb₂ (f : F') : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base₂.1 (M.face (ι (base'.1 f))) = ι (base'.1 f) := by
    by_cases hf : M.face (ι (base'.1 f)) = M.face d
    · left
      rw [← hb f, hf, hd]
    · right
      exact (Function.update_of_ne hf d base.1).trans (hb f)
  have hf (f : F) : M.face (base.1 f) = M.face (base₂.1 f) := (base.2 f).trans (base₂.2 f).symm
  rw [← graphEvaluation_turnWalk k hM o base base₂]
  refine Eq.trans ?_ (sphereEvaluation_eraseEdgeNet k hM hM' h ho hd₂ hd₂' hb₂
    (mk k M o base₂.1 X fun f => turnWalk M (leg M o X) (hf f) (ψ f)))
  rw [eraseEdgeNet_mk]
  refine congrArg (fun x => sphereEvaluation k M' hM' o' base' (toClosed k C M' o' base'.1 x))
    (mk_congr k (funext fun e => ?_) fun f => ?_)
  · obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hX, h.edgeMap_edge]
  · have ht {x y : D} (hxy : M.face x = M.face y) (hx : x = y)
        (φ : 𝟙_ C ⟶ listObj (leg M o X) (walk M x)) : HEq (turnWalk M (leg M o X) hxy φ) φ := by
      subst hx
      exact heq_of_eq (turnWalk_self _ hxy φ)
    have hc {P Q : C} (hPQ : P = Q) (φ : 𝟙_ C ⟶ P) : HEq φ (φ ≫ eqToHom hPQ) :=
      (comp_eqToHom_heq φ hPQ).symm
    unfold eraseEdgeVertex
    split_ifs with hx
    · have hx' : M.face (ι (base'.1 f)) = M.face d := by
        rw [hx]
        exact (M.face_eq_iff _ _).2 ⟨-1, by simp⟩
      have key : ∀ (A' B' : List D), A' = A → B' = B →
          ∀ (p₁ : 𝟙_ C ⟶ leg M o X d ⊗ listObj (leg M o X) A')
            (p₂ : 𝟙_ C ⟶ leg M o X (M.flip d) ⊗ listObj (leg M o X) B'),
          HEq p₁ (turnEquiv (listObj (leg M o X) A) (leg M o X d)
            (φ₁ ≫ (appIso (leg M o X) A [d]).hom ≫ _ ◁ (ρ_ (leg M o X d)).hom)) → HEq p₂ φ₂ →
          joinWords (leg M o X) e A B φ₁ φ₂ ≍ p₂ ≫ contractLeg (legPairing o X d) p₁ ▷
            listObj (leg M o X) B' ≫ (appIso (leg M o X) A' B').inv := by
        rintro _ _ rfl rfl p₁ p₂ h₁ h₂
        rw [eq_of_heq h₁, eq_of_heq h₂, ← Category.assoc, contractLeg_turnEquiv]
        have he' : e = eqToHom (by rw [M.flip_flip]) ≫ legPairing o X (M.flip d) :=
          eq_of_heq (he.trans (eqToHom_comp_heq _ _).symm)
        exact heq_of_eq (congrArg (fun e => joinVertices e _ φ₂ ≫ _)
          (he'.trans (bend_legPairing o X d).symm))
      have hd₀ := walk_of_next hA
      have hA' : (walk M d).tail = A := by rw [hd₀, List.tail_cons]
      have hB' : (walk M (M.flip d)).tail = B := by rw [hB, List.tail_cons]
      have h₃ {x y : D} (hx : x = (M.rot⁻¹ * M.flip) d) (hy : y = d) (hxy : M.face x = M.face y)
          (ψ : 𝟙_ C ⟶ listObj (leg M o X) (walk M x)) (h₁ : HEq φ₁ ψ) :
          HEq (turnWalk M (leg M o X) hxy ψ) (turnEquiv (listObj (leg M o X) A) (leg M o X d)
            (φ₁ ≫ (appIso (leg M o X) A [d]).hom ≫ _ ◁ (ρ_ (leg M o X d)).hom)) := by
        subst hx hy
        rw [eq_of_heq (h₁.trans (hc (congrArg (listObj (leg M o X)) hA) ψ)), Category.assoc]
        exact (hc (congrArg (listObj (leg M o X)) hd₀) _).trans
          (heq_of_eq (turnWalk_last (leg M o X) hA hd₀ hxy ψ))
      refine (hψ₀ f hx').trans ((key _ _ hA' hB'
        (turnWalk M (leg M o X) (hf (M.face d)) (ψ (M.face d)) ≫
          eqToHom (boundaryWord_eq_tensor X hd₂))
        (turnWalk M (leg M o X) (hf (M.face (M.flip d))) (ψ (M.face (M.flip d))) ≫
          eqToHom (boundaryWord_eq_tensor X hd₂')) ((hc _ _).symm.trans (h₃ hd hd₂ _ _ h₁))
        ((hc _ _).symm.trans ((ht _ (hd'.trans hd₂'.symm) _).trans h₂.symm))).trans ?_)
      simp only [← Category.assoc]
      exact hc _ _
    · have hf' : M.face (ι (base'.1 f)) ≠ M.face d := fun h' => hx ((hb f).symm.trans
        ((congrArg base.1 h').trans hd))
      refine (hψ f hf').trans (HEq.trans (ht _ ?_ _).symm (hc _ _))
      exact (Function.update_of_ne hf' d base.1).symm

end Sphere

end StringNet
