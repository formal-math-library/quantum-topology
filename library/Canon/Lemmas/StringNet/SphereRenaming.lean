import Canon.Lemmas.CombinatorialMap.Renaming
import Canon.Lemmas.StringNet.FaceDualityUnit
import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.StringNet.SphereLoop

/-!
# The evaluation on the sphere and the names of the cells

An isomorphism of cell decompositions of the sphere carries coloured graphs to coloured graphs with
the same evaluation: it keeps the empty graph and carries a loop around a vertex to a loop around
the image of the vertex.

## Main results

* `StringNet.heq_cornerVertex`: the vertices with loops added correspond.
* `StringNet.graphEvaluation_renaming`: isomorphic coloured graphs have the same evaluation.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Thread

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One step of threading strands, for equal objects. -/
theorem heq_threadStep {P A S P' W W' P'' P₁ A₁ S₁ P₁' W₁ W₁' P₁'' : C} (hP : P = P₁)
    (hA : A = A₁) (hS : S = S₁) (hP' : P' = P₁') (hW : W = W₁) (hW' : W' = W₁')
    (hP'' : P'' = P₁'') {κ : 𝟙_ C ⟶ S ⊗ P'} {κ₁ : 𝟙_ C ⟶ S₁ ⊗ P₁'} (hκ : HEq κ κ₁)
    {t : P' ⊗ W ⟶ W' ⊗ P''} {t₁ : P₁' ⊗ W₁ ⟶ W₁' ⊗ P₁''} (ht : HEq t t₁) :
    HEq (threadStep (P := P) (A := A) κ t) (threadStep (P := P₁) (A := A₁) κ₁ t₁) := by
  subst hP hA hS hP' hW hW' hP''
  rw [eq_of_heq hκ, eq_of_heq ht]

variable {L : Type t} {L' : Type t'} (φ : L' → L)

/-- Strands threaded through legs that are named by another set. -/
theorem heq_thread {A P S : L → C} {A' P' S' : L' → C} (hA : ∀ x, A' x = A (φ x))
    (hP : ∀ x, P' x = P (φ x)) (hS : ∀ x, S' x = S (φ x)) {s : L → L} {s' : L' → L'}
    (hs : ∀ x, φ (s' x) = s (φ x)) {κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)}
    {κ' : ∀ i, 𝟙_ C ⟶ S' i ⊗ P' (s' i)} (hκ : ∀ x, HEq (κ' x) (κ (φ x))) (n : ℕ) : ∀ x : L',
    HEq (thread (A := A') s' κ' n x) (thread (A := A) s κ n (φ x)) := by
  obtain rfl : A' = fun x => A (φ x) := funext hA
  obtain rfl : P' = fun x => P (φ x) := funext hP
  obtain rfl : S' = fun x => S (φ x) := funext hS
  have hm : ∀ (n : ℕ) (x : L'), List.iterate s (φ x) n = (List.iterate s' x n).map φ := by
    intro n
    induction n with
    | zero => exact fun x => rfl
    | succ n ih =>
      intro x
      rw [List.iterate, List.iterate, List.map_cons, ← ih, hs]
  have hi : ∀ (n : ℕ) (x : L'), φ (s'^[n] x) = s^[n] (φ x) := fun n x =>
    (Function.Semiconj.iterate_right (f := φ) (ga := s') (gb := s) hs n) x
  induction n with
  | zero => exact fun x => HEq.rfl
  | succ n ih =>
    intro x
    have h := ih (s' x)
    rw [hs] at h
    refine heq_threadStep rfl rfl rfl (congrArg P (hs x)) ?_ ?_ ?_ (hκ x) h
    · rw [← hs, hm, listObj_map]
    · rw [← hs, hm, listObj_map]
    · exact congrArg P ((hi n (s' x)).trans (congrArg _ (hs x)))

/-- The strands around a vertex are closed, for equal objects. -/
theorem heq_dressStep {P W W' P'' Q P₁ W₁ W₁' P₁'' Q₁ : C} (hP : P = P₁) (hW : W = W₁)
    (hW' : W' = W₁') (hP'' : P'' = P₁'') (hQ : Q = Q₁) {cl : 𝟙_ C ⟶ P ⊗ Q} {cl₁ : 𝟙_ C ⟶ P₁ ⊗ Q₁}
    (hcl : HEq cl cl₁) {ev : P'' ⊗ Q ⟶ 𝟙_ C} {ev₁ : P₁'' ⊗ Q₁ ⟶ 𝟙_ C} (hev : HEq ev ev₁)
    {ψ : 𝟙_ C ⟶ W} {ψ₁ : 𝟙_ C ⟶ W₁} (hψ : HEq ψ ψ₁) {t : P ⊗ W ⟶ W' ⊗ P''}
    {t₁ : P₁ ⊗ W₁ ⟶ W₁' ⊗ P₁''} (ht : HEq t t₁) :
    HEq (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ W' P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ W').hom)
      (cl₁ ≫ ((ρ_ P₁).inv ≫ P₁ ◁ ψ₁ ≫ t₁) ▷ Q₁ ≫ (α_ W₁' P₁'' Q₁).hom ≫ W₁' ◁ ev₁ ≫
        (ρ_ W₁').hom) := by
  subst hP hW hW' hP'' hQ
  rw [eq_of_heq hcl, eq_of_heq hev, eq_of_heq hψ, eq_of_heq ht]

/-- Products over a word and over its image. -/
theorem heq_listMap_renaming {L : Type t} {L' : Type t'} (φ : L' → L) {T S : L → C}
    {T' S' : L' → C} (hT : ∀ x, T' x = T (φ x)) (hS : ∀ x, S' x = S (φ x)) {g : ∀ x, T x ⟶ S x}
    {g' : ∀ x, T' x ⟶ S' x} (hg : ∀ x, HEq (g' x) (g (φ x))) {w : List L'} {u : List L}
    (hu : w.map φ = u) : HEq (listMap g' w) (listMap g u) := by
  subst hu
  exact (heq_listMap_congr (funext hT) (funext hS) hg w).trans (heq_listMap_map φ g w).symm

end Thread

section Map

/-- The boundary walks of the faces correspond. -/
theorem map_walk_renaming {D V E F : Type t} {D' V' E' F' : Type t'} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
    (h : M.IsRenaming M' ι) (x : D') : (walk M' x).map ι = walk M (ι x) :=
  h.map_iterate_faceStep x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} {D' V' E' F' : Type t'} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  (h : M.IsRenaming M' ι) {o : Orientation M} {o' : Orientation M'} (ho : ∀ x, o'.1 x = o.1 (ι x))
include h ho

/-- The positive darts correspond. -/
theorem posDart_renaming (e : E') (x : D') (hx : M'.edge x = e) :
    ι (posDart M' o' e) = posDart M o (M.edge (ι x)) := by
  subst hx
  cases hb : o'.1 x
  · rw [posDart_edge_of_neg M' o' hb, posDart_edge_of_neg M o ((ho x).symm.trans hb),
      h.flip_apply]
  · rw [posDart_edge_of_pos M' o' hb, posDart_edge_of_pos M o ((ho x).symm.trans hb)]

variable {a : V → C} {a' : V' → C} (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) {X : E → C}
  {X' : E' → C} (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
include ha hX

/-- The colours of the strands after loops are added correspond. -/
theorem loopColour_renaming (x : D') :
    loopColour o' a' X' (M'.edge x) = loopColour o a X (M.edge (ι x)) := by
  rw [loopColour, loopColour, ha, ha, h.faceStep_apply, posDart_renaming h ho _ x rfl, hX]

omit h ha in
/-- The legs of the vertices correspond. -/
theorem leg_renaming (x : D') : leg M' o' X' x = leg M o X (ι x) :=
  congrArg₂ signed (ho x) (hX x)

variable [PivotalCategoryB C]

/-- The identifications of the legs with loops next to them correspond. -/
theorem heq_loopConv (x : D') : HEq (loopConv o' a' X' x) (loopConv o a X (ι x)) := by
  have key : ∀ (b b' : Bool) (hb : o'.1 x = b) (hb' : o.1 (ι x) = b'), b = b' →
      HEq (loopConvAux o' a' X' x b hb) (loopConvAux o a X (ι x) b' hb') := by
    rintro b _ hb hb' rfl
    have hc := loopColour_renaming h ho ha hX x
    have hs : a' (M'.vert ((M'.rot⁻¹ * M'.flip) x)) =
        a (M.vert ((M.rot⁻¹ * M.flip) (ι x))) := by rw [ha, h.faceStep_apply]
    cases b
    · refine heq_comp ?_ ?_ (congrArg _ hc) ?_ (heq_eqToHom ?_ (congrArg _ hc) _ _)
      · rw [hs, ha, hX]
      · rw [hs, ha, hX]
      · rw [hs, ha, hX]
        exact HEq.rfl
      · rw [hs, ha, hX]
    · rw [loopConvAux, loopConvAux]
      exact heq_eqToHom (by rw [hs, ha, hX]) (congrArg _ hc) _ _
  exact key _ _ rfl rfl (ho x)

variable {base : F → D} {base' : F' → D'}

omit [PivotalCategoryB C] ha in
/-- The words of the faces correspond. -/
theorem boundaryWord_renaming {f : F} {f' : F'} (hf : base f = ι (base' f')) :
    boundaryWord M' o' base' X' f' = boundaryWord M o base X f := by
  change listObj (leg M' o' X') (walk M' (base' f')) = listObj (leg M o X) (walk M (base f))
  rw [hf, ← map_walk_renaming h, listObj_map]
  exact congrArg (fun g => listObj g _) (funext (leg_renaming ho hX))

/-- A vertex dressed with loops corresponds to the dressed vertex. -/
theorem heq_dressWord (x' : D') {x : D} (hx : x = ι x')
    {ψ : 𝟙_ C ⟶ listObj (leg M o X) (walk M x)} {ψ' : 𝟙_ C ⟶ listObj (leg M' o' X') (walk M' x')}
    (hψ : HEq ψ' ψ) :
    HEq (dressWord (A := leg M' o' X') (P := fun d => (a' (M'.vert d))ᘁ)
        (S := fun d => a' (M'.vert ((M'.rot⁻¹ * M'.flip) d))) (⇑(M'.rot⁻¹ * M'.flip))
        (fun d => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) d))) _)
        (Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) x') x'
        (pivotalCoevaluation (a' (M'.vert x')))
        (eqToHom (congrArg (fun x => (a' (M'.vert x))ᘁ ⊗ a' (M'.vert x'))
          (Function.iterate_minimalPeriod (f := ⇑(M'.rot⁻¹ * M'.flip)) (x := x'))) ≫
            ε_ (a' (M'.vert x')) ((a' (M'.vert x'))ᘁ)) ψ')
      (dressWord (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
        (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
        (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x) x
        (pivotalCoevaluation (a (M.vert x)))
        (eqToHom (congrArg (fun y => (a (M.vert y))ᘁ ⊗ a (M.vert x))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := x))) ≫
            ε_ (a (M.vert x)) ((a (M.vert x))ᘁ)) ψ) := by
  subst hx
  have hw := map_walk_renaming h x'
  have hn : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) x' =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι x') := by
    have := congrArg List.length hw
    rwa [List.length_map, List.length_iterate, List.length_iterate] at this
  have hη : ∀ {A A' : C}, A = A' → HEq (η_ A (Aᘁ : C)) (η_ A' (A'ᘁ : C)) := by
    rintro A _ rfl
    rfl
  have hε : ∀ {A A' : C}, A = A' → HEq (ε_ A (Aᘁ : C)) (ε_ A' (A'ᘁ : C)) := by
    rintro A _ rfl
    rfl
  have hc : ∀ {A A' : C}, A = A' → HEq (pivotalCoevaluation A) (pivotalCoevaluation A') := by
    rintro A _ rfl
    rfl
  have hs : ∀ x, a' (M'.vert ((M'.rot⁻¹ * M'.flip) x)) =
      a (M.vert ((M.rot⁻¹ * M.flip) (ι x))) := fun x => by rw [ha, h.faceStep_apply]
  have hd : ∀ {A A' : C}, A = A' → (Aᘁ : C) = (A'ᘁ : C) := congrArg (fun A : C => (Aᘁ : C))
  have ht : ∀ n n' : ℕ, n' = n → HEq
      (thread (A := leg M' o' X') (P := fun d => ((a' (M'.vert d))ᘁ : C))
        (S := fun d => a' (M'.vert ((M'.rot⁻¹ * M'.flip) d))) (⇑(M'.rot⁻¹ * M'.flip))
        (fun d => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) d))) _) n' x')
      (thread (A := leg M o X) (P := fun d => ((a (M.vert d))ᘁ : C))
        (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
        (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) n (ι x')) := by
    rintro _ n rfl
    refine heq_thread ι (leg_renaming ho hX) (fun x => hd (ha x)) hs h.faceStep_apply
      (fun x => ?_) n x'
    exact hη (hs x)
  refine heq_dressStep (hd (ha x')) ?_ ?_ ?_ (ha x') (hc (ha x')) ?_ hψ (ht _ _ hn)
  · rw [← hw, listObj_map]
    exact congrArg (fun g => listObj g _) (funext (leg_renaming ho hX))
  · refine Eq.trans (congrArg (fun g => listObj g _) (funext fun x => ?_))
      ((listObj_map _ ι _).symm.trans (congrArg (listObj _) hw))
    change ((a' (M'.vert x))ᘁ ⊗ leg M' o' X' x) ⊗ a' (M'.vert ((M'.rot⁻¹ * M'.flip) x)) = _
    rw [hs, ha, leg_renaming ho hX]
  · rw [Function.iterate_minimalPeriod, Function.iterate_minimalPeriod, ha]
  · refine heq_comp ?_ ?_ rfl (heq_eqToHom ?_ ?_ _ _) (hε (ha x'))
    · rw [Function.iterate_minimalPeriod, Function.iterate_minimalPeriod, ha]
    · rw [ha]
    · rw [Function.iterate_minimalPeriod, Function.iterate_minimalPeriod, ha]
    · rw [ha]

/-- The vertices with loops added correspond. -/
theorem heq_cornerVertex {f : F} {f' : F'} (hf : base f = ι (base' f'))
    {ψ : 𝟙_ C ⟶ boundaryWord M o base X f} {ψ' : 𝟙_ C ⟶ boundaryWord M' o' base' X' f'}
    (hψ : HEq ψ' ψ) :
    HEq (cornerVertex o' base' a' (fun d => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) d))) _) X' f' ψ')
      (cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ) := by
  have hw := map_walk_renaming h (base' f')
  rw [← hf] at hw
  have hc := loopColour_renaming h ho ha hX
  have hs : ∀ x, a' (M'.vert ((M'.rot⁻¹ * M'.flip) x)) =
      a (M.vert ((M.rot⁻¹ * M.flip) (ι x))) := fun x => by rw [ha, h.faceStep_apply]
  have hl : ∀ x, ((a' (M'.vert x))ᘁ ⊗ leg M' o' X' x) ⊗ a' (M'.vert ((M'.rot⁻¹ * M'.flip) x)) =
      ((a (M.vert (ι x)))ᘁ ⊗ leg M o X (ι x)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) (ι x))) := by
    intro x
    rw [hs, ha, leg_renaming ho hX]
  refine heq_comp rfl ?_ (boundaryWord_renaming h ho hc hf) ?_ ?_
  · refine Eq.trans (congrArg (fun g => listObj g _) (funext hl)) ?_
    rw [← hw, listObj_map]
  · exact heq_dressWord h ho ha hX (base' f') hf hψ
  · exact heq_listMap_renaming ι hl (leg_renaming ho hc) (heq_loopConv h ho ha hX) hw

end Map

section Evaluation

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] in
/-- Coloured graphs with equal colours have the same class. -/
theorem mk_congr {X Y : E → C} (hX : X = Y) {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 Y f} (hψ : ∀ f, HEq (ψ f) (φ f)) :
    mk k M o base.1 X ψ = mk k M o base.1 Y φ := by
  subst hX
  exact congrArg _ (funext fun f => eq_of_heq (hψ f))

/-- **The evaluation on the sphere does not depend on the names of the darts and cells.** -/
theorem graphEvaluation_renaming (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsRenaming M' ι) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x))) {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f}
    (hψ : ∀ f, HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M' hM' o' base' X' ψ' = graphEvaluation k M hM o base X ψ := by
  have key : ∀ {T T' : C} (e : T = T') (a : 𝟙_ C ⟶ T), HEq (a ≫ eqToHom e) a := by
    rintro T _ rfl a
    simp
  let ε (e : E') : E := M.edge (ι (Function.surjInv M'.edge_surjective e))
  have hε (x : D') : ε (M'.edge x) = M.edge (ι x) :=
    (h.edge_eq_iff _ _).1 (Function.surjInv_eq M'.edge_surjective _)
  have hw (X : E → C) (f : F') : boundaryWord M o base.1 X (M.face (ι (base'.1 f))) =
      boundaryWord M' o' base'.1 (fun e => X (ε e)) f :=
    (boundaryWord_renaming h ho (fun x => congrArg X (hε x)) (hb f)).symm
  have hinj (f g : F') (hfg : M.face (ι (base'.1 f)) = M.face (ι (base'.1 g))) : f = g := by
    rw [← base'.2 f, ← base'.2 g]
    exact (h.face_eq_iff _ _).2 hfg
  have hsurj (f : F) : ∃ f', M.face (ι (base'.1 f')) = f := by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    obtain ⟨x, rfl⟩ := h.bijective.2 d
    exact ⟨M'.face x, (h.face_eq_iff _ _).1 (base'.2 _)⟩
  let T : space k C M o base.1 →ₗ[k] space k C M' o' base'.1 :=
    lift (fun X ψ => mk k M' o' base'.1 (fun e => X (ε e))
        fun f => ψ (M.face (ι (base'.1 f))) ≫ eqToHom (hw X f))
      (fun X ψ ψ₁ ψ₂ f hψ hf => by
        obtain ⟨f, rfl⟩ := hsurj f
        refine mk_add f (fun g hg => ?_) (by rw [hf, Preadditive.add_comp])
        have := hψ _ fun h' => hg (hinj _ _ h')
        exact ⟨congrArg (· ≫ _) this.1, congrArg (· ≫ _) this.2⟩)
      (fun X ψ ψ₁ f c hψ hf => by
        obtain ⟨f, rfl⟩ := hsurj f
        exact mk_smul f c (fun g hg => congrArg (· ≫ _) (hψ _ fun h' => hg (hinj _ _ h')))
          (by rw [hf, Linear.smul_comp]))
      (fun X Y g ψ => by
        have hx (f : F') : (walk M' (base'.1 f)).map ι =
            walk M (base.1 (M.face (ι (base'.1 f)))) := by
          rw [hb]
          exact map_walk_renaming h _
        have hs : ∀ {b b' : Bool} (_ : b = b') {e e' : E} (_ : e = e'),
            HEq (toSource b (g e)) (toSource b' (g e')) := by
          rintro b _ rfl e _ rfl
          rfl
        have ht : ∀ {b b' : Bool} (_ : b = b') {e e' : E} (_ : e = e'),
            HEq (toTarget b (g e)) (toTarget b' (g e')) := by
          rintro b _ rfl e _ rfl
          rfl
        have hl (X : E → C) (x : D') : leg M' o' (fun e => X (ε e)) x = leg M o X (ι x) :=
          leg_renaming ho (fun x => congrArg X (hε x)) x
        have hm (x : D') : mixed (o'.1 x) (X (ε (M'.edge x))) (Y (ε (M'.edge x))) =
            mixed (o.1 (ι x)) (X (M.edge (ι x))) (Y (M.edge (ι x))) := by rw [ho, hε]
        have hmw (f : F') : listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
              (walk M (base.1 (M.face (ι (base'.1 f))))) =
            listObj (fun d => mixed (o'.1 d) (X (ε (M'.edge d))) (Y (ε (M'.edge d))))
              (walk M' (base'.1 f)) := by
          rw [← hx, listObj_map]
          exact congrArg (fun g => listObj g _) (funext fun x => (hm x).symm)
        refine ((mk_congr k rfl fun f => ?_).trans (mk_slide (k := k) (o := o') (base := base'.1)
          (fun e => g (ε e)) fun f => ψ (M.face (ι (base'.1 f))) ≫ eqToHom (hmw f))).trans
          (mk_congr k rfl fun f => ?_)
        · refine (key _ _).trans (heq_comp rfl (hmw f) (hw X f) (key _ _).symm ?_)
          exact (heq_listMap_renaming ι hm (hl X) (fun x => hs (ho x) (hε x)) (hx f)).symm
        · refine HEq.trans (heq_comp rfl (hmw f).symm (hw Y f).symm (key _ _) ?_) (key _ _).symm
          exact heq_listMap_renaming ι hm (hl Y) (fun x => ht (ho x) (hε x)) (hx f))
  have hT (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
      T (mk k M o base.1 X ψ) = mk k M' o' base'.1 (fun e => X (ε e))
        fun f => ψ (M.face (ι (base'.1 f))) ≫ eqToHom (hw X f) := lift_mk _ _ _ _ X ψ
  have hempty : T (emptyNet k M o base.1) = emptyNet k M' o' base'.1 := by
    rw [emptyNet, hT]
    refine mk_congr k rfl fun f => (key _ _).trans (heq_unitWordIso_congr ?_)
    rw [hb, ← map_walk_renaming h, List.map_map]
    exact List.map_congr_left fun x _ => (ho x).symm
  have hloop (p : V) (A : C) (G : Graph C M o base.1) :
      toClosed k C M' o' base'.1 (T (mk k M o base.1 (graphWithLoops C o base.1 (loopAt p A) G).1
        (graphWithLoops C o base.1 (loopAt p A) G).2)) =
      PivotalCategoryB.scalarDim k A •
        toClosed k C M' o' base'.1 (T (mk k M o base.1 G.1 G.2)) := by
    obtain ⟨d, rfl⟩ := M.vert_surjective p
    obtain ⟨x, rfl⟩ := h.bijective.2 d
    have ha (y : D') : loopAt (M'.vert x) A (M'.vert y) =
        loopAt (M.vert (ι x)) A (M.vert (ι y)) := by
      classical
      unfold loopAt
      exact if_congr (h.vert_eq_iff y x) rfl rfl
    let G' : Graph C M' o' base'.1 := ⟨fun e => G.1 (ε e), fun f =>
      G.2 (M.face (ι (base'.1 f))) ≫ eqToHom (hw G.1 f)⟩
    have h1 : T (mk k M o base.1 (graphWithLoops C o base.1 (loopAt (M.vert (ι x)) A) G).1
        (graphWithLoops C o base.1 (loopAt (M.vert (ι x)) A) G).2) =
        mk k M' o' base'.1 (graphWithLoops C o' base'.1 (loopAt (M'.vert x) A) G').1
          (graphWithLoops C o' base'.1 (loopAt (M'.vert x) A) G').2 := by
      rw [hT]
      refine mk_congr k (funext fun e => ?_) fun f => (key _ _).trans ?_
      · obtain ⟨y, rfl⟩ := M'.edge_surjective e
        rw [hε]
        exact (loopColour_renaming h ho ha (fun x => congrArg G.1 (hε x)) y).symm
      · exact (heq_cornerVertex h ho ha (fun x => congrArg G.1 (hε x)) (hb f) (key _ _)).symm
    have h2 : mk k M' o' base'.1 (graphWithLoops C o' base'.1 (loopAt (M'.vert x) A) G').1
          (graphWithLoops C o' base'.1 (loopAt (M'.vert x) A) G').2 -
        PivotalCategoryB.scalarDim k A • mk k M' o' base'.1 G'.1 G'.2 ∈
        crossRelations k C M' o' base'.1 := by
      rw [crossRelations_eq_loopRelations k C M' o' base'.1 base'.2]
      exact Submodule.subset_span ⟨_, A, G', rfl⟩
    rw [← ker_toClosed, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h2
    rw [h1, h2, hT]
  have hker : crossRelations k C M o base.1 ≤
      LinearMap.ker (sphereEvaluation k M' hM' o' base' ∘ₗ toClosed k C M' o' base'.1 ∘ₗ T) := by
    rw [crossRelations_eq_loopRelations k C M o base.1 base.2]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, A, G, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    refine (congrArg (sphereEvaluation k M' hM' o' base') (hloop p A G)).trans ?_
    rw [map_smul]
    rfl
  have h1 := (existsUnique_sphereFunctional k hM
    (isTrivialNet_emptyNet k (C := C) M o base.1)).unique
      (y₁ := (crossRelations k C M o base.1).liftQ _ hker)
      (y₂ := sphereEvaluation k M hM o base)
      ((congrArg (fun x => sphereEvaluation k M' hM' o' base' (toClosed k C M' o' base'.1 x))
        hempty).trans (graphEvaluation_empty k M' hM' o' base'))
      (graphEvaluation_empty k M hM o base)
  have h2 : graphEvaluation k M hM o base X ψ =
      sphereEvaluation k M' hM' o' base' (toClosed k C M' o' base'.1 (T (mk k M o base.1 X ψ))) :=
    (LinearMap.congr_fun h1 (toClosed k C M o base.1 (mk k M o base.1 X ψ))).symm
  rw [h2, hT]
  refine congrArg (fun x => sphereEvaluation k M' hM' o' base' (toClosed k C M' o' base'.1 x))
    (mk_congr k (funext fun e => ?_) fun f => (hψ f).trans (key _ _).symm)
  obtain ⟨y, rfl⟩ := M'.edge_surjective e
  rw [hε]
  exact hX y

end Evaluation

end StringNet
