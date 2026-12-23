import Canon.Lemmas.StringNet.JoinLetters
import Canon.Lemmas.StringNet.SphereErasure
import Canon.Lemmas.StringNet.WordPairing

/-!
# The evaluation on the sphere and two joined vertices, in terms of letters

When an edge of a cell decomposition of the sphere is erased, the two vertices at the ends of the
strand across it are joined, and the evaluation of a coloured graph does not change. The vertices
are written in terms of the letters of their faces, with the strand as the first or as the last leg
of both.

## Main results

* `StringNet.graphEvaluation_joinFirst`: the strand is the first leg of both vertices.
* `StringNet.graphEvaluation_joinLast`: the strand is the last leg of both vertices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

section Erase

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [PivotalCategoryB C] [RightRigidCategory C] in
/-- Two vertices joined along their first legs, up to equalities of the legs. -/
theorem heq_contractLeg {P P' Q Q' A A' B B' T T' : C} (hP : P = P') (hQ : Q = Q') (hA : A = A')
    (hB : B = B') (hT : T = T') {e : Q ⊗ P ⟶ 𝟙_ C} {e' : Q' ⊗ P' ⟶ 𝟙_ C} (he : HEq e e')
    {φ₁ : 𝟙_ C ⟶ P ⊗ A} {φ₁' : 𝟙_ C ⟶ P' ⊗ A'} (h₁ : HEq φ₁ φ₁') {φ₂ : 𝟙_ C ⟶ Q ⊗ B}
    {φ₂' : 𝟙_ C ⟶ Q' ⊗ B'} (h₂ : HEq φ₂ φ₂') {i : A ⊗ B ⟶ T} {i' : A' ⊗ B' ⟶ T'} (hi : HEq i i') :
    HEq (φ₂ ≫ contractLeg e φ₁ ▷ B ≫ i) (φ₂' ≫ contractLeg e' φ₁' ▷ B' ≫ i') := by
  subst hP hQ hA hB hT
  rw [eq_of_heq he, eq_of_heq h₁, eq_of_heq h₂, eq_of_heq hi]

omit [MonoidalCategory C] [PivotalCategoryB C] [RightRigidCategory C] in
/-- The inverses of isomorphisms that are equal up to equalities of the objects. -/
theorem heq_inv {Y Z Y' Z' : C} (hY : Y = Y') (hZ : Z = Z') {i : Y ≅ Z} {i' : Y' ≅ Z'}
    (h : HEq i.hom i'.hom) : HEq i'.inv i.inv := by
  subst hY hZ
  rw [Iso.ext (eq_of_heq h)]

omit [PivotalCategoryB C] in
/-- The legs along a list of darts, as a product of letters. -/
theorem listObj_leg (M : CombinatorialMapB D V E F) (o : Orientation M) (X : E → C) (l : List D) :
    listObj (leg M o X) l =
      listObj (fun p : Bool × C => signed p.1 p.2) (l.map fun d => (o.1 d, X (M.edge d))) :=
  (listObj_map (fun p : Bool × C => signed p.1 p.2) (fun d => (o.1 d, X (M.edge d))) l).symm

/-- Two vertices joined along their last legs are, after these legs have become the first ones,
joined along their first legs. -/
theorem turnEquiv_contractLeg_turnEquiv {A B P Q : C} (e : Q ⊗ P ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ Q)
    (φ₂ : 𝟙_ C ⟶ B ⊗ P) :
    turnEquiv A Q φ₁ ≫ contractLeg e (turnEquiv B P φ₂) ▷ A = joinLast e φ₁ φ₂ := by
  rw [contractLeg_turnEquiv, joinVertices, joinLast]
  refine congrArg (fun g => φ₂ ≫ B ◁ g) ?_
  have h := turnEquiv_turnEquiv A Q φ₁
  rw [turnEquiv_apply] at h
  rw [contractLeg_whiskerRight_comp]
  change _ ≫ Pivotal.bendLeft Q (Qᘁ : C) (turnEquiv A Q φ₁) = _
  generalize Pivotal.bendLeft Q (Qᘁ : C) (turnEquiv A Q φ₁) = g at h ⊢
  subst h
  simp only [Category.assoc, comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The sides of a face from a dart on and from the following dart on. -/
theorem walk_next (M : CombinatorialMapB D V E F) (d : D) :
    walk M ((M.rot⁻¹ * M.flip) d) = (walk M d).tail ++ [d] := by
  have hp := walk_period_pos M d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d)
  rw [hn, Function.iterate_succ_apply] at h
  have ht : (List.iterate (⇑(M.rot⁻¹ * M.flip)) d n.succ).tail =
      List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) n := rfl
  rw [walk, walk, Function.minimalPeriod_apply ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d), hn,
    ht, Nat.succ_eq_add_one, List.iterate_add, h]
  rfl

/-- Turned vertices, up to equalities of the legs. -/
theorem heq_turnEquiv {A A' W W' : C} (hA : A = A') (hW : W = W') {ψ : 𝟙_ C ⟶ A ⊗ W}
    {ψ' : 𝟙_ C ⟶ A' ⊗ W'} (h : HEq ψ ψ') : HEq (turnEquiv A W ψ) (turnEquiv A' W' ψ') := by
  subst hA hW
  rw [eq_of_heq h]

/-- A vertex whose last leg becomes its first leg, in terms of letters. -/
theorem heq_turnWalk_last {X : E → C} {x y : D} (hx : x = (M.rot⁻¹ * M.flip) d) (hy : y = d)
    (h : M.face x = M.face y) {p : Bool × C} (hp : p = (o.1 d, X (M.edge d)))
    {A : List (Bool × C)} (hA : (walk M x).map (fun d => (o.1 d, X (M.edge d))) = A ++ [p])
    {ψ : 𝟙_ C ⟶ listObj (leg M o X) (walk M x)}
    {φ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [p])} (hφ : HEq φ ψ) :
    HEq (turnWalk M (leg M o X) h ψ)
      (turnEquiv (listObj (fun p : Bool × C => signed p.1 p.2) A) (signed p.1 p.2)
        (φ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) A [p]).hom ≫ _ ◁ (ρ_ _).hom)) := by
  subst y x hp
  have hw := walk_next M d
  obtain rfl : _ = A := List.append_inj_left' (((congrArg (List.map _) hw).trans
    List.map_append).symm.trans hA) rfl
  have hd : walk M d = d :: (walk M d).tail :=
    iterate_eq_cons_tail _ _ (walk_period_pos M d)
  refine (comp_eqToHom_heq _ (congrArg (listObj (leg M o X)) hd)).symm.trans ?_
  refine (heq_of_eq (turnWalk_last (leg M o X) hw hd h ψ)).trans ?_
  have hl := listObj_leg M o X (walk M d).tail
  have key : ∀ {Y Y' : C} (_ : Y = Y') (Z : C), HEq (Y ◁ (ρ_ Z).hom) (Y' ◁ (ρ_ Z).hom) := by
    rintro Y _ rfl Z
    rfl
  refine heq_turnEquiv hl rfl ?_
  rw [← Category.assoc]
  exact heq_comp rfl ((listObj_leg M o X _).trans (congrArg (listObj _) List.map_append))
    (congrArg (fun Y : C => Y ⊗ leg M o X d) hl) 
    ((comp_eqToHom_heq ψ (congrArg (listObj (leg M o X)) hw)).trans hφ.symm)
    (heq_comp ((listObj_leg M o X _).trans (congrArg (listObj _) List.map_append))
      (congrArg (fun Y : C => Y ⊗ listObj (leg M o X) [d]) hl)
      (congrArg (fun Y : C => Y ⊗ leg M o X d) hl)
      (heq_appIso_map (fun d => (o.1 d, X (M.edge d))) (fun p : Bool × C => signed p.1 p.2) _
        [d]).symm (key hl _))

variable (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  {X : E → C}

/-- The vertex in the new face when an edge is erased. -/
theorem heq_eraseEdgeVertex_of_new {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f} {f : F'}
    (hf : ι (base' f) = (M.rot⁻¹ * M.flip) d) {A B : List (Bool × C)}
    (hA : faceLetters M o X base (M.face d) = (o.1 d, X (M.edge d)) :: A)
    (hB : faceLetters M o X base (M.face (M.flip d)) = (!o.1 d, X (M.edge d)) :: B)
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((o.1 d, X (M.edge d)) :: A)}
    (h₁ : HEq φ₁ (ψ (M.face d)))
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!o.1 d, X (M.edge d)) :: B)}
    (h₂ : HEq φ₂ (ψ (M.face (M.flip d)))) :
    HEq (eraseEdgeVertex h ho hd hd' hbase X ψ f)
      (joinFirstWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂) := by
  have hw : ∀ y, base (M.face y) = y → faceLetters M o X base (M.face y) =
      (o.1 y, X (M.edge y)) :: (walk M y).tail.map fun d => (o.1 d, X (M.edge d)) := by
    intro y hy
    rw [faceLetters, hy]
    exact congrArg (List.map _) (iterate_eq_cons_tail _ _ (walk_period_pos M y))
  obtain rfl : _ = A := List.tail_eq_of_cons_eq ((hw d hd).symm.trans hA)
  obtain rfl : _ = B := List.tail_eq_of_cons_eq ((hw _ hd').symm.trans hB)
  have hm : ∀ l : List D, listObj (leg M o X) l = listObj (fun p : Bool × C => signed p.1 p.2)
      (l.map fun d => (o.1 d, X (M.edge d))) := fun l =>
    (listObj_map (fun p : Bool × C => signed p.1 p.2) (fun d => (o.1 d, X (M.edge d))) l).symm
  have hq : leg M o X (M.flip d) = signed (!o.1 d) (X (M.edge d)) :=
    congrArg₂ signed (o.2 d) (congrArg X (M.edge_flip_eq d))
  unfold eraseEdgeVertex joinFirstWords
  rw [dif_pos hf]
  refine heq_contractLeg rfl hq (hm _) (hm _) ?_ (eqToHom_comp_heq _ _)
    ((comp_eqToHom_heq _ _).trans h₁.symm) ((comp_eqToHom_heq _ _).trans h₂.symm) ?_
  · rw [← boundaryWord_eraseEdge_merged h ho X hf, hm, List.map_append]
  · refine (comp_eqToHom_heq _ _).trans ?_
    exact heq_inv ((congrArg (listObj _) List.map_append).symm.trans (hm _).symm)
      (congrArg₂ (fun Y Z : C => Y ⊗ Z) (hm _) (hm _)).symm
      (heq_appIso_map (fun d => (o.1 d, X (M.edge d))) (fun p : Bool × C => signed p.1 p.2) _ _)

/-- The vertex in another face when an edge is erased. -/
theorem heq_eraseEdgeVertex_of_ne (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) {f : F'}
    (hf : ι (base' f) ≠ (M.rot⁻¹ * M.flip) d) :
    HEq (eraseEdgeVertex h ho hd hd' hbase X ψ f) (ψ (M.face (ι (base' f)))) := by
  unfold eraseEdgeVertex
  rw [dif_neg hf]
  exact comp_eqToHom_heq _ _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The first and the last letter of a face read from a side and from the following side. -/
theorem faceLetters_cons {X : E → C} {base base₂ : F → D}
    (h : base (M.face d) = (M.rot⁻¹ * M.flip) d) (h₂ : base₂ (M.face d) = d)
    {A : List (Bool × C)} {p : Bool × C}
    (hA : faceLetters M o X base (M.face d) = A ++ [p]) :
    faceLetters M o X base₂ (M.face d) = p :: A := by
  rw [faceLetters, h, walk_next, List.map_append] at hA
  obtain ⟨rfl, hp⟩ := List.append_inj' hA rfl
  obtain rfl := List.singleton_injective hp
  rw [faceLetters, h₂]
  exact congrArg (List.map _) (iterate_eq_cons_tail _ _ (walk_period_pos M d))

end Erase

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- **The evaluation on the sphere when an edge is erased**, the two vertices at the ends of the
strand across it being written with this strand as the first leg. -/
theorem graphEvaluation_joinFirst (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x))) {A B : List (Bool × C)}
    (hA : faceLetters M o X base.1 (M.face d) = (o.1 d, X (M.edge d)) :: A)
    (hB : faceLetters M o X base.1 (M.face (M.flip d)) = (!o.1 d, X (M.edge d)) :: B)
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f}
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((o.1 d, X (M.edge d)) :: A)}
    (h₁ : HEq φ₁ (ψ (M.face d)))
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!o.1 d, X (M.edge d)) :: B)}
    (h₂ : HEq φ₂ (ψ (M.face (M.flip d))))
    (hnew : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d →
      HEq (ψ' f) (joinFirstWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂))
    (hold : ∀ f, ι (base'.1 f) ≠ (M.rot⁻¹ * M.flip) d →
      HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M' hM' o' base' X' ψ' = graphEvaluation k M hM o base X ψ := by
  refine Eq.trans ?_ (sphereEvaluation_eraseEdgeNet k hM hM' h ho hd hd' hbase
    (mk k M o base.1 X ψ))
  rw [eraseEdgeNet_mk]
  refine congrArg (fun x => sphereEvaluation k M' hM' o' base' (toClosed k C M' o' base'.1 x))
    (mk_congr k (funext fun e => ?_) fun f => ?_)
  · obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hX, h.edgeMap_edge]
  · by_cases hf : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d
    · exact (hnew f hf).trans (heq_eraseEdgeVertex_of_new h ho hd hd' hbase hf hA hB h₁ h₂).symm
    · exact (hold f hf).trans (heq_eraseEdgeVertex_of_ne h ho hd hd' hbase ψ hf).symm

/-- **The evaluation on the sphere when an edge is erased**, the two vertices at the ends of the
strand across it being written with this strand as the last leg. -/
theorem graphEvaluation_joinLast (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = (M.rot⁻¹ * M.flip) d)
    (hd' : base.1 (M.face (M.flip d)) = (M.rot⁻¹ * M.flip) (M.flip d))
    (hbase : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      M.face (ι (base'.1 f)) ≠ M.face (M.flip d) ∧
        base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x))) {A B : List (Bool × C)}
    (hA : faceLetters M o X base.1 (M.face (M.flip d)) = A ++ [(!o.1 d, X (M.edge d))])
    (hB : faceLetters M o X base.1 (M.face d) = B ++ [(o.1 d, X (M.edge d))])
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f}
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(!o.1 d, X (M.edge d))])}
    (h₁ : HEq φ₁ (ψ (M.face (M.flip d))))
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ [(o.1 d, X (M.edge d))])}
    (h₂ : HEq φ₂ (ψ (M.face d)))
    (hnew : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d →
      HEq (ψ' f) (joinLastWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂))
    (hold : ∀ f, ι (base'.1 f) ≠ (M.rot⁻¹ * M.flip) d →
      HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M' hM' o' base' X' ψ' = graphEvaluation k M hM o base X ψ := by
  classical
  have hne : M.face (M.flip d) ≠ M.face d := h.face_ne.symm
  let base₂ : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨Function.update (Function.update base.1 (M.face (M.flip d)) (M.flip d)) (M.face d) d,
      fun f => by
        obtain rfl | hf := eq_or_ne f (M.face d)
        · rw [Function.update_self]
        · rw [Function.update_of_ne hf]
          obtain rfl | hf' := eq_or_ne f (M.face (M.flip d))
          · rw [Function.update_self]
          · rw [Function.update_of_ne hf', base.2]⟩
  have hd₂ : base₂.1 (M.face d) = d :=
    Function.update_self (M.face d) d (Function.update base.1 (M.face (M.flip d)) (M.flip d))
  have hd₂' : base₂.1 (M.face (M.flip d)) = M.flip d :=
    (Function.update_of_ne hne d _).trans (Function.update_self (M.face (M.flip d)) _ base.1)
  have hof (f : F) (h₁ : f ≠ M.face d) (h₂ : f ≠ M.face (M.flip d)) : base₂.1 f = base.1 f :=
    (Function.update_of_ne h₁ d _).trans (Function.update_of_ne h₂ _ base.1)
  have hold' (f : F') (hf : ι (base'.1 f) ≠ (M.rot⁻¹ * M.flip) d) :
      base₂.1 (M.face (ι (base'.1 f))) = base.1 (M.face (ι (base'.1 f))) :=
    hof _ (fun h => hf (((hbase f).resolve_left hf).2.symm.trans ((congrArg _ h).trans hd)))
      ((hbase f).resolve_left hf).1
  have hw (f : F) : M.face (base.1 f) = M.face (base₂.1 f) := (base.2 f).trans (base₂.2 f).symm
  have ht {x y : D} (hxy : M.face x = M.face y) (hx : x = y)
      (φ : 𝟙_ C ⟶ listObj (leg M o X) (walk M x)) : HEq (turnWalk M (leg M o X) hxy φ) φ := by
    subst hx
    exact heq_of_eq (turnWalk_self _ hxy φ)
  rw [← graphEvaluation_turnWalk k hM o base base₂]
  refine graphEvaluation_joinFirst k hM hM' h ho hd₂ hd₂' (fun f => ?_) hX
    (faceLetters_cons hd hd₂ hB) (faceLetters_cons hd' hd₂' hA)
    (heq_turnWalk_last hd hd₂ _ rfl hB h₂).symm
    (heq_turnWalk_last hd' hd₂' _ (Prod.ext (o.2 d).symm (congrArg X (M.edge_flip_eq d)).symm)
      hA h₁).symm (fun f hf => (hnew f hf).trans
      (heq_of_eq ?_)) fun f hf => (hold f hf).trans (ht _ (hold' f hf).symm _).symm
  · by_cases hf : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d
    · exact Or.inl hf
    · exact Or.inr ((hold' f hf).trans ((hbase f).resolve_left hf).2)
  · rw [joinFirstWords, joinLastWords, ← turnEquiv_contractLeg_turnEquiv, Category.assoc]

end Sphere

end StringNet
