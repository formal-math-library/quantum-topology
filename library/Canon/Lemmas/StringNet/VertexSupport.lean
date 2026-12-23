import Canon.Lemmas.StringNet.ClosedFunctional
import Canon.Lemmas.StringNet.EdgeSupport
import Canon.Lemmas.StringNet.SideEquiv
import Canon.Lemmas.StringNet.VertexMoveUnitary
import Canon.Lemmas.CombinatorialMap.FaceSetInvariance
import Canon.Lemmas.StringNet.BlockMapIdentity

/-!
# Erasing a vertex on one side of a cut keeps the spectrum across the cut

The state-sum operator of the erasure of a vertex of valency two is, in the bases of local data
for an orthonormal frame, the identity away from the two faces at the vertex, and it does not
depend on the data away from them. So, when both faces lie on one side of a cut, the normalised
Schmidt spectrum of the amplitudes of a functional of string nets across the cut is that of the
functional pulled back by the map that fills in the erased vertex.

## Main results

* `StringNet.project_eq_smul_sum`: the change of colours that changes one strand only.
* `StringNet.cutSpectrumSum_eraseVertexNetOfCompatible`: the spectrum across the cut.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory TensorNetwork StateSum
open scoped ComplexConjugate TensorProduct

namespace StringNet

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type*} {L' : Type*}

/-- The splitting of a product commutes with identifications of the strands. -/
theorem eqToHom_comp_appIso_hom {A A₁ : L → C} :
    ∀ (s l : List L), (∀ y ∈ s ++ l, A y = A₁ y) →
      ∀ (e : listObj A (s ++ l) = listObj A₁ (s ++ l))
        (e' : listObj A s ⊗ listObj A l = listObj A₁ s ⊗ listObj A₁ l),
        eqToHom e ≫ (appIso A₁ s l).hom = (appIso A s l).hom ≫ eqToHom e'
  | [], l, h, e, e' => by
    have key : ∀ (T T₁ : C), T = T₁ → ∀ (e : T = T₁) (e' : 𝟙_ C ⊗ T = 𝟙_ C ⊗ T₁),
        eqToHom e ≫ (λ_ T₁).inv = (λ_ T).inv ≫ eqToHom e' := by
      intro T T₁ hT e e'
      subst hT
      simp
    exact key _ _ (listObj_congr h) e e'
  | x :: s, l, h, e, e' => by
    have key : ∀ (P P₁ R R₁ S S₁ T T₁ : C) (a : R ⟶ S ⊗ T) (a₁ : R₁ ⟶ S₁ ⊗ T₁),
        P = P₁ → S = S₁ → T = T₁ → ∀ hR : R = R₁,
        (∀ e, eqToHom hR ≫ a₁ = a ≫ eqToHom e) →
        ∀ (e : P ⊗ R = P₁ ⊗ R₁) (e' : (P ⊗ S) ⊗ T = (P₁ ⊗ S₁) ⊗ T₁),
          eqToHom e ≫ P₁ ◁ a₁ ≫ (α_ P₁ S₁ T₁).inv =
            (P ◁ a ≫ (α_ P S T).inv) ≫ eqToHom e' := by
      intro P P₁ R R₁ S S₁ T T₁ a a₁ hP hS hT hR h e e'
      subst hP hS hT hR
      obtain rfl : a₁ = a := by simpa using h rfl
      simp
    have h' : ∀ y ∈ s ++ l, A y = A₁ y := fun y hy => h y (List.mem_cons_of_mem x hy)
    exact key _ _ _ _ _ _ _ _ _ _ (h x List.mem_cons_self)
      (listObj_congr fun y hy => h' y (List.mem_append_left l hy))
      (listObj_congr fun y hy => h' y (List.mem_append_right s hy)) (listObj_congr h')
      (fun e'' => eqToHom_comp_appIso_hom s l h' _ e'') e e'

/-- A product of morphisms out of blocks followed by morphisms of the strands. -/
theorem blockMap_comp_listMap {A : L → C} {B B₁ : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) (φ : ∀ x, B x ⟶ B₁ x) (l : List L') :
    blockMap s g l ≫ listMap φ l = blockMap s (fun x => g x ≫ φ x) l := by
  induction l with
  | nil => exact Category.id_comp _
  | cons x l ih =>
    rw [blockMap_cons, blockMap_cons, listMap_cons, Category.assoc, tensorHom_comp_tensorHom, ih]

/-- A product of morphisms out of blocks depends only on the strands in the blocks. -/
theorem eqToHom_comp_blockMap {A A₁ : L → C} {B B₁ : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) (g₁ : ∀ x, listObj A₁ (s x) ⟶ B₁ x) :
    ∀ (l : List L'), (∀ x ∈ l, ∀ y ∈ s x, A y = A₁ y) → (∀ x ∈ l, B x = B₁ x) →
      (∀ x ∈ l, ∀ e e', eqToHom e ≫ g₁ x = g x ≫ eqToHom e') →
      ∀ (e : listObj A (l.flatMap s) = listObj A₁ (l.flatMap s))
        (e' : listObj B l = listObj B₁ l),
        eqToHom e ≫ blockMap s g₁ l = blockMap s g l ≫ eqToHom e'
  | [], _, _, _, _, _ => by simp
  | x :: l, hA, hB, hg, e, e' => by
    have hs : ∀ y ∈ s x, A y = A₁ y := hA x List.mem_cons_self
    have hl : ∀ z ∈ l, ∀ y ∈ s z, A y = A₁ y := fun z hz => hA z (List.mem_cons_of_mem x hz)
    have hl' : ∀ y ∈ l.flatMap s, A y = A₁ y := fun y hy => by
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      exact hl z hz y hy
    have hS := listObj_congr hs
    have hT := listObj_congr hl'
    have hB' : listObj B l = listObj B₁ l :=
      listObj_congr fun z hz => hB z (List.mem_cons_of_mem x hz)
    rw [blockMap_cons, blockMap_cons]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [eqToHom_comp_appIso_hom (A := A) (A₁ := A₁) (s x) (l.flatMap s)
      (fun y hy => (List.mem_append.1 hy).elim (hs y) (hl' y)) e
      (congrArg₂ (fun P Q : C => P ⊗ Q) hS hT), Category.assoc, Category.assoc]
    congr 1
    refine (congrArg (· ≫ _) (eqToHom_tensorObj hS hT)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (eqToHom_tensorObj (hB x List.mem_cons_self) hB')).symm
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hg x List.mem_cons_self hS (hB x List.mem_cons_self),
      eqToHom_comp_blockMap s g g₁ l hl (fun z hz => hB z (List.mem_cons_of_mem x hz))
        (fun z hz => hg z (List.mem_cons_of_mem x hz)) hT hB']

end Blocks

section Strands

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- A pair of identifications acts on a signed strand as an identification. -/
theorem signedMap_eqToHom (b : Bool) {X Y : C} (h : X = Y) (h' : Y = X)
    (e : signed b X = signed b Y) : signedMap b (eqToHom h) (eqToHom h') = eqToHom e := by
  subst h
  simp

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (e₀ : E) {X Y : E → C}

open Classical in
/-- The morphism of a strand when only the strand across `e₀` changes: a member of the chosen
dual pair there, and identifications elsewhere. -/
noncomputable def dartPair (hXY : ∀ e, e ≠ e₀ → X e = Y e)
    (i : Fin (Module.finrank k (X e₀ ⟶ Y e₀))) (d : D) :
    signed (o.1 d) (X (M.edge d)) ⟶ signed (o.1 d) (Y (M.edge d)) :=
  if h : M.edge d = e₀ then
    signedMap (o.1 d)
      (traceBasis k (X (M.edge d)) (Y (M.edge d)) (Fin.cast (by rw [h]) i))
      (traceDualBasis k (X (M.edge d)) (Y (M.edge d)) (Fin.cast (by rw [h]) i))
  else eqToHom (congrArg (signed (o.1 d)) (hXY _ h))

/-- Away from the changed strand the morphism is an identification. -/
theorem dartPair_of_ne (hXY : ∀ e, e ≠ e₀ → X e = Y e)
    (i : Fin (Module.finrank k (X e₀ ⟶ Y e₀))) {d : D} (h : M.edge d ≠ e₀) :
    dartPair k M o e₀ hXY i d = eqToHom (congrArg (signed (o.1 d)) (hXY _ h)) := by
  classical
  exact dif_neg h

/-- The morphism of a strand depends only on its two colours. -/
theorem eqToHom_comp_dartPair {X₁ Y₁ : E → C} (hXY : ∀ e, e ≠ e₀ → X e = Y e)
    (hXY₁ : ∀ e, e ≠ e₀ → X₁ e = Y₁ e) (i : Fin (Module.finrank k (X e₀ ⟶ Y e₀)))
    (i₁ : Fin (Module.finrank k (X₁ e₀ ⟶ Y₁ e₀))) (hi : (i : ℕ) = i₁) (d : D)
    (hX : X (M.edge d) = X₁ (M.edge d)) (hY : Y (M.edge d) = Y₁ (M.edge d))
    (e : signed (o.1 d) (X (M.edge d)) = signed (o.1 d) (X₁ (M.edge d)))
    (e' : signed (o.1 d) (Y (M.edge d)) = signed (o.1 d) (Y₁ (M.edge d))) :
    eqToHom e ≫ dartPair k M o e₀ hXY₁ i₁ d = dartPair k M o e₀ hXY i d ≫ eqToHom e' := by
  classical
  by_cases h : M.edge d = e₀
  · rw [dartPair, dartPair, dif_pos h, dif_pos h]
    have key : ∀ (b : Bool) (A A₁ A' A'₁ : C), A = A₁ → A' = A'₁ →
        ∀ (j : Fin (Module.finrank k (A ⟶ A'))) (j₁ : Fin (Module.finrank k (A₁ ⟶ A'₁))),
        (j : ℕ) = j₁ → ∀ (e : signed b A = signed b A₁) (e' : signed b A' = signed b A'₁),
        eqToHom e ≫ signedMap b (traceBasis k A₁ A'₁ j₁) (traceDualBasis k A₁ A'₁ j₁) =
          signedMap b (traceBasis k A A' j) (traceDualBasis k A A' j) ≫ eqToHom e' := by
      intro b A A₁ A' A'₁ hA hA' j j₁ hj e e'
      subst hA hA'
      obtain rfl : j = j₁ := Fin.ext hj
      simp
    exact key _ _ _ _ _ hX hY _ _ (by simpa using hi) e e'
  · rw [dartPair_of_ne k M o e₀ hXY₁ i₁ h, dartPair_of_ne k M o e₀ hXY i h, eqToHom_trans,
      eqToHom_trans]

variable (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- The change of colours when all strands but the one across `e₀` keep their simple colours. -/
theorem project_eq_smul_sum [Fintype E] [DecidableEq E] (hXY : ∀ e, e ≠ e₀ → X e = Y e)
    (hY : ∀ e, e ≠ e₀ → Simple (Y e)) :
    project k M o base X Y =
      (∏ e ∈ Finset.univ.erase e₀, (PivotalCategoryB.scalarDim k (Y e))⁻¹) •
        ∑ i : Fin (Module.finrank k (X e₀ ⟶ Y e₀)),
          PiTensorProduct.map fun f =>
            Linear.rightComp k (𝟙_ C) (listMap (dartPair k M o e₀ hXY i) (walk M (base f))) := by
  classical
  let n := Module.finrank k (X e₀ ⟶ Y e₀)
  let b : ∀ e, (PLift (e = e₀) → Fin n) → (X e ⟶ Y e) := fun e s =>
    if h : e = e₀ then traceBasis k (X e) (Y e) (Fin.cast (by rw [h]) (s ⟨h⟩))
    else eqToHom (hXY e h)
  let b' : ∀ e, (PLift (e = e₀) → Fin n) → (Y e ⟶ X e) := fun e s =>
    if h : e = e₀ then traceDualBasis k (X e) (Y e) (Fin.cast (by rw [h]) (s ⟨h⟩))
    else eqToHom (hXY e h).symm
  let c : E → k := fun e =>
    if e = e₀ then 1 else (PivotalCategoryB.scalarDim k (Y e))⁻¹
  have hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (X e) (Y e)) (b e)
      fun s => c e • b' e s := by
    intro e
    by_cases h : e = e₀
    · subst h
      let σ : (PLift (e = e) → Fin n) ≃ Fin n :=
        { toFun := fun s => s ⟨rfl⟩
          invFun := fun i _ => i
          left_inv := fun s => funext fun ⟨_⟩ => rfl
          right_inv := fun _ => rfl }
      have hd := isDualPair_traceBasis k (X e) (Y e)
      have hbσ : ∀ s, b e s = traceBasis k (X e) (Y e) (σ s) := fun s => dif_pos rfl
      have hb'σ : ∀ s, b' e s = traceDualBasis k (X e) (Y e) (σ s) := fun s => dif_pos rfl
      refine ⟨fun x => ?_, fun y => ?_⟩
      · simp only [c, if_pos, one_smul, hbσ, hb'σ]
        exact (σ.sum_comp fun i => tracePairing (scalarTraceForm k) (X e) (Y e) x
          (traceDualBasis k (X e) (Y e) i) • traceBasis k (X e) (Y e) i).trans (hd.1 x)
      · simp only [c, if_pos, one_smul, hbσ, hb'σ]
        exact (σ.sum_comp fun i => tracePairing (scalarTraceForm k) (X e) (Y e)
          (traceBasis k (X e) (Y e) i) y • traceDualBasis k (X e) (Y e) i).trans (hd.2 y)
    · have : Simple (X e) := by rw [hXY e h]; exact hY e h
      let σ : (PLift (e = e₀) → Fin n) ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ p => absurd p.down h
          left_inv := fun s => funext fun p => absurd p.down h
          right_inv := fun _ => rfl }
      have hd := isDualPair_iso_smul_inv k (eqToIso (hXY e h))
      have hbσ : ∀ s, b e s = (eqToIso (hXY e h)).hom := fun s => dif_neg h
      have hb'σ : ∀ s, c e • b' e s =
          (PivotalCategoryB.scalarDim k (X e))⁻¹ • (eqToIso (hXY e h)).inv := fun s => by
        simp only [c, b', if_neg h, dif_neg h, hXY e h]
        rfl
      refine ⟨fun x => ?_, fun y => ?_⟩
      · simp only [hbσ, hb'σ]
        exact (σ.sum_comp fun _ => _).trans (hd.1 x)
      · simp only [hbσ, hb'σ]
        exact (σ.sum_comp fun _ => _).trans (hd.2 y)
  have hc : ∏ e ∈ Finset.univ.erase e₀, (PivotalCategoryB.scalarDim k (Y e))⁻¹ = ∏ e, c e := by
    rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ e₀)]
    simp only [c, if_pos, one_mul]
    exact Finset.prod_congr rfl fun e he => (if_neg (Finset.ne_of_mem_erase he)).symm
  let π : (∀ e, PLift (e = e₀) → Fin n) ≃ Fin n :=
    { toFun := fun s => s e₀ ⟨rfl⟩
      invFun := fun i _ _ => i
      left_inv := fun s => funext fun e => funext fun ⟨h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
  rw [project_eq_sum_mixedSpaceMap k M o base hbase X Y b (fun e s => c e • b' e s) hb, hc,
    Finset.smul_sum]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [← π.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul := ((mixedSpaceMapMultilinear k M o base hbase X Y X Y)
    fun e => b e (π.symm i e)).map_smul_univ c fun e => b' e (π.symm i e)
  simp only [mixedSpaceMapMultilinear_apply] at hmul
  rw [hmul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
  congr 1
  have hpair : (fun f => Linear.rightComp k (𝟙_ C)
      (listMap (dartPair k M o e₀ hXY i) (walk M (base f)))) = fun f => Linear.rightComp k (𝟙_ C)
      (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (π.symm i (M.edge d)))
        (b' (M.edge d) (π.symm i (M.edge d)))) (walk M (base f))) := by
    funext f
    refine congrArg _ (listMap_congr fun d _ => ?_)
    by_cases h : M.edge d = e₀
    · simp only [dartPair, b, b', dif_pos h]
      rfl
    · rw [dartPair_of_ne k M o e₀ hXY i h]
      simp only [b, b', dif_neg h]
      exact (signedMap_eqToHom _ _ _ _).symm
  rw [hpair, map_rightComp_listMap_signedMap k M o base (fun e => b e (π.symm i e))
    fun e => b' e (π.symm i e)]
  rfl

/-- The change of colours is zero when some strand has no morphism to its new colour. -/
theorem project_eq_zero (e : E) (h : Module.finrank k (X e ⟶ Y e) = 0) :
    project k M o base X Y = 0 := by
  have : IsEmpty (∀ e, Fin (Module.finrank k (X e ⟶ Y e))) :=
    ⟨fun α => Fin.elim0 (Fin.cast h (α e))⟩
  unfold project
  exact finsum_of_isEmpty _

end Strands

section Combinatorics

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {base' : F' → D'} {R : Set F} {R' : Set F'}

/-- A dart is an end of the merged edge exactly when its edge is that edge. -/
theorem isMerged_iff_edge_eq (h : M.IsVertexErasure M' ι d) (x : D') :
    isMerged M ι d x = true ↔ M'.edge x = h.edgeMap (M.edge d) := by
  rw [isMerged_eq_true_iff, ← h.edgeMap_edge x, h.edgeMap_eq_iff]
  constructor
  · rintro (hx | hx) <;> rw [hx, M.edge_flip_eq]
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
  · intro hx
    have h' : M.edge d = M.edge (ι x) ∨ M.edge (M.rot d) = M.edge (ι x) := by
      rcases hx with hx | ⟨hx, -⟩
      · exact Or.inl hx.symm
      · exact hx
    rcases h' with h' | h' <;> rcases (M.edge_eq_iff _ _).1 h' with h'' | h''
    · exact absurd h'' (h.ne_left x)
    · exact Or.inl h''
    · exact absurd h'' (h.ne_right x)
    · exact Or.inr h''

/-- The face of an end of the merged edge is a face at the erased vertex. -/
theorem face_mem_of_isMerged (h : M.IsVertexErasure M' ι d) (hd : M.face d ∈ R)
    (hd' : M.face (M.rot d) ∈ R) {x : D'} (hx : isMerged M ι d x = true) : M.face (ι x) ∈ R := by
  rcases (isMerged_eq_true_iff x).1 hx with hx | hx <;> rw [hx]
  · rwa [h.face_flip_left]
  · rwa [h.face_flip_right]

/-- A face of the new map away from the chosen side has no end of the merged edge. -/
theorem isMerged_eq_false_of_notMem (h : M.IsVertexErasure M' ι d) (hd : M.face d ∈ R)
    (hd' : M.face (M.rot d) ∈ R) (hR' : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) {x : D'}
    (hx : M'.face x ∉ R') : isMerged M ι d x = false :=
  Bool.eq_false_iff.2 fun he => hx ((hR' x).2 (face_mem_of_isMerged h hd hd' he))

/-- The sides of a face of the new map are sides of that face of the old map. -/
theorem face_eq_of_mem_sides (h : M.IsVertexErasure M' ι d)
    {f : F'} {x : D'} (hx : x ∈ walk M' (base' f)) {y : D}
    (hy : y ∈ sides M (isMerged M ι d x) (ι x)) : M.face y = M.face (ι (base' f)) := by
  have hmem : y ∈ walk M (ι (base' f)) := by
    rw [walk_eq_flatMap_sides h (base' f)]
    exact List.mem_flatMap.2 ⟨x, hx, hy⟩
  exact (mem_walk_iff M _ _).1 hmem

end Combinatorics

section Local

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

omit [RightRigidCategory C] in
/-- The colour of an edge of the new map for colourings that agree on its sides. -/
theorem eraseVertexColour_congr (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (x : D')
    {X X₁ : E → C}
    (hX : ∀ y ∈ sides M (isMerged M ι d x) (ι x), X (M.edge y) = X₁ (M.edge y)) :
    eraseVertexColour M ι d o' X (M'.edge x) = eraseVertexColour M ι d o' X₁ (M'.edge x) := by
  cases ha : isMerged M ι d x with
  | false =>
    rw [eraseVertexColour_edge_of_isMerged_eq_false h X ha,
      eraseVertexColour_edge_of_isMerged_eq_false h X₁ ha]
    exact hX _ (by rw [ha]; exact List.mem_cons_self)
  | true =>
    have h1 := hX (ι x) (by rw [ha]; exact List.mem_cons_self)
    have h2 := hX ((M.rot⁻¹ * M.flip) (ι x))
      (by rw [ha]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    cases hb : o'.1 x with
    | true =>
      rw [eraseVertexColour_edge_of_pos X ha hb, eraseVertexColour_edge_of_pos X₁ ha hb, h1, h2]
    | false =>
      rw [eraseVertexColour_edge_of_neg h X ha hb, eraseVertexColour_edge_of_neg h X₁ ha hb,
        h1, h2]

/-- The regrouping of a leg depends only on the colours of its sides. -/
theorem eqToHom_comp_legIso_hom (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (x : D') {X X₁ : E → C}
    (hX : ∀ y ∈ sides M (isMerged M ι d x) (ι x), X (M.edge y) = X₁ (M.edge y))
    (e : listObj (leg M o X) (sides M (isMerged M ι d x) (ι x)) =
      listObj (leg M o X₁) (sides M (isMerged M ι d x) (ι x)))
    (e' : leg M' o' (eraseVertexColour M ι d o' X) x =
      leg M' o' (eraseVertexColour M ι d o' X₁) x) :
    eqToHom e ≫ (legIso h ho X₁ x).hom = (legIso h ho X x).hom ≫ eqToHom e' := by
  have hW := eraseVertexColour_congr h o' x hX
  have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b)
      (_ : ∀ y ∈ sides M a (ι x), X (M.edge y) = X₁ (M.edge y))
      (e : listObj (leg M o X) (sides M a (ι x)) = listObj (leg M o X₁) (sides M a (ι x)))
      (e' : signed b (eraseVertexColour M ι d o' X (M'.edge x)) =
        signed b (eraseVertexColour M ι d o' X₁ (M'.edge x))),
      eqToHom e ≫ (legIsoAux h ho X₁ x a b ha hb).hom =
        (legIsoAux h ho X x a b ha hb).hom ≫ eqToHom e' := by
    intro a b ha hb hX e e'
    cases a with
    | false =>
      have h0 : ∀ (P P₁ W W₁ : C), P = P₁ → W = W₁ → ∀ (e : P ⊗ 𝟙_ C = P₁ ⊗ 𝟙_ C) (q : P = W)
          (q₁ : P₁ = W₁) (e' : W = W₁),
          eqToHom e ≫ (ρ_ P₁).hom ≫ eqToHom q₁ = ((ρ_ P).hom ≫ eqToHom q) ≫ eqToHom e' := by
        intro P P₁ W W₁ hP hW e q q₁ e'
        subst hP hW
        simp
      simp only [legIsoAux]
      generalize_proofs
      exact h0 _ _ _ _ (congrArg (signed (o.1 (ι x))) (hX _ List.mem_cons_self))
        (congrArg (signed b) hW) e (by assumption) (by assumption) e'
    | true =>
      have h1 := hX (ι x) List.mem_cons_self
      have h2 := hX ((M.rot⁻¹ * M.flip) (ι x)) (List.mem_cons_of_mem _ List.mem_cons_self)
      cases b with
      | true =>
        have h0 : ∀ (P P₁ Q Q₁ W W₁ : C), P = P₁ → Q = Q₁ → W = W₁ →
            ∀ (e : P ⊗ (Q ⊗ 𝟙_ C) = P₁ ⊗ (Q₁ ⊗ 𝟙_ C)) (q : P ⊗ Q = W) (q₁ : P₁ ⊗ Q₁ = W₁)
              (e' : W = W₁),
            eqToHom e ≫ P₁ ◁ (ρ_ Q₁).hom ≫ eqToHom q₁ =
              (P ◁ (ρ_ Q).hom ≫ eqToHom q) ≫ eqToHom e' := by
          intro P P₁ Q Q₁ W W₁ hP hQ hW e q q₁ e'
          subst hP hQ hW
          simp
        simp only [legIsoAux]
        generalize_proofs
        exact h0 _ _ _ _ _ _ (congrArg (signed _) h1) (congrArg (signed _) h2)
          (congrArg (signed true) hW) e (by assumption) (by assumption) e'
      | false =>
        have h0 : ∀ (P P₁ Q Q₁ W W₁ A A₁ Z Z₁ : C), P = P₁ → Q = Q₁ → W = W₁ → A = A₁ → Z = Z₁ →
            ∀ (e : P ⊗ (Q ⊗ 𝟙_ C) = P₁ ⊗ (Q₁ ⊗ 𝟙_ C))
              (p : P ⊗ Q = (Aᘁ : C) ⊗ (Zᘁ : C)) (p₁ : P₁ ⊗ Q₁ = (A₁ᘁ : C) ⊗ (Z₁ᘁ : C))
              (q : ((Z ⊗ A)ᘁ : C) = W) (q₁ : ((Z₁ ⊗ A₁)ᘁ : C) = W₁) (e' : W = W₁),
            eqToHom e ≫ P₁ ◁ (ρ_ Q₁).hom ≫ eqToHom p₁ ≫ (rightDualTensorIso Z₁ A₁).inv ≫
                eqToHom q₁ =
              (P ◁ (ρ_ Q).hom ≫ eqToHom p ≫ (rightDualTensorIso Z A).inv ≫ eqToHom q) ≫
                eqToHom e' := by
          intro P P₁ Q Q₁ W W₁ A A₁ Z Z₁ hP hQ hW hA hZ e p p₁ q q₁ e'
          subst hP hQ hW hA hZ
          simp
        simp only [legIsoAux]
        generalize_proofs
        exact h0 _ _ _ _ _ _ _ _ _ _ (congrArg (signed _) h1) (congrArg (signed _) h2)
          (congrArg (signed false) hW) h1 h2 e (by assumption) (by assumption)
          (by assumption) (by assumption) e'
  exact key _ _ rfl rfl hX e e'

end Local

section Support

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hbaseM : ∀ f, M.face (base f) = f)
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [PivotalCategoryB C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  [Fintype F'] in
/-- The colours of the graph with the vertex erased and the labels of the new map agree away
from the merged edge when the labels do. -/
theorem eraseVertexColour_eq_out {l : E → SimpleClass C} {l' : E' → SimpleClass C}
    (hag : ∀ x, isMerged M ι d x = false → l' (M'.edge x) = l (M.edge (ι x))) (e : E')
    (he : e ≠ h.edgeMap (M.edge d)) :
    eraseVertexColour M ι d o' (fun e => (l e).out) e = (l' e).out := by
  have hx : isMerged M ι d (posDart M' o' e) = false :=
    Bool.eq_false_iff.2 fun hm =>
      he ((edge_posDart M' o' e).symm.trans ((isMerged_iff_edge_eq h _).1 hm))
  have h' := hag _ hx
  rw [edge_posDart] at h'
  rw [eraseVertexColour, hx, h']
  rfl

/-- The part at one face of the matrix of the operator of the erasure. -/
noncomputable def faceFactor (p : StateIndex C M o base) (q : StateIndex C M' o' base')
    (hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x)))
    (i : Fin (Module.finrank ℂ
      (eraseVertexColour M ι d o' (fun e => (p.1 e).out) (h.edgeMap (M.edge d)) ⟶
        (q.1 (h.edgeMap (M.edge d))).out))) (f : F') : ℂ :=
  daggerInner
    (B _ (p.2 (M.face (ι (base' f)))) ≫ (wordIso h ho hbase _ f).hom ≫
      listMap (dartPair ℂ M' o' (h.edgeMap (M.edge d)) (eraseVertexColour_eq_out h hag) i)
        (walk M' (base' f)))
    (B _ (q.2 f))

open Classical in
/-- The weight of the merged strand in the matrix of the operator of the erasure. -/
noncomputable def mergedWeight [Fintype E] (r : SimpleClass C → ℂ) (p : StateIndex C M o base)
    (q : StateIndex C M' o' base') : ℂ :=
  (∏ e ∈ Finset.univ.filter (fun e => h.edgeMap e = h.edgeMap (M.edge d)), r (p.1 e)) *
    r (q.1 (h.edgeMap (M.edge d)))

/-- The matrix of the operator of the erasure vanishes unless the labels agree away from the
merged edge. -/
theorem stateInner_weightedEraseVertex_of_not (r : SimpleClass C → ℂ) (Dg : ℂ)
    (p : StateIndex C M o base) (q : StateIndex C M' o' base')
    (hag : ¬ ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x))) :
    stateInner (weightedEraseVertex ℂ h ho hbase hbase' r Dg (stateVec B p)) (stateVec B q) =
      0 := by
  push Not at hag
  obtain ⟨x, hx, hne⟩ := hag
  have h0 : Module.finrank ℂ (eraseVertexColour M ι d o' (fun e => (p.1 e).out) (M'.edge x) ⟶
      (q.1 (M'.edge x)).out) = 0 := by
    rw [eraseVertexColour_edge_of_isMerged_eq_false h _ hx]
    have : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
    exact finrank_hom_simple_simple_eq_zero_of_not_iso ℂ fun e =>
      hne (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩).symm
  rw [stateVec, stateVec, stateInner_labelIncl_labelTprod, stateBra, LinearMap.comp_apply,
    labelProj_weightedEraseVertex_labelIncl]
  refine (map_smul _ _ _).trans (mul_eq_zero_of_right _ ?_)
  change tensorBra (fun f => B _ (q.2 f)) (project ℂ M' o' base' _ _ _) = 0
  rw [project_eq_zero ℂ M' o' base' _ h0, LinearMap.zero_apply, map_zero]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C]
  [IsCStarFusion C] [Fintype F'] in
open Classical in
/-- The weights of the strands away from the merged edge cancel against the dual bases. -/
theorem finprod_weights_eq [Fintype E] [Fintype E'] (r : SimpleClass C → ℂ)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out) (p : StateIndex C M o base)
    (q : StateIndex C M' o' base')
    (hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x))) :
    (∏ᶠ e, r (p.1 e)) * (∏ᶠ e, r (q.1 e)) *
        ∏ e ∈ Finset.univ.erase (h.edgeMap (M.edge d)),
          (PivotalCategoryB.scalarDim ℂ (q.1 e).out)⁻¹ =
      mergedWeight h r p q := by
  classical
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    ← Finset.prod_fiberwise Finset.univ h.edgeMap fun e => r (p.1 e), ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (h.edgeMap (M.edge d))), mul_assoc,
    ← Finset.prod_mul_distrib, mergedWeight]
  refine (congrArg _ (Finset.prod_eq_one fun e he => ?_)).trans ?_
  swap
  · rw [mul_one]
  have hne := Finset.ne_of_mem_erase he
  obtain ⟨x, rfl⟩ := M'.edge_surjective e
  have hx : isMerged M ι d x = false :=
    Bool.eq_false_iff.2 fun hm => hne ((isMerged_iff_edge_eq h x).1 hm)
  rw [Finset.prod_eq_single (M.edge (ι x))]
  · have hd0 : PivotalCategoryB.scalarDim ℂ (q.1 (M'.edge x)).out ≠ 0 :=
      scalarDim_ne_zero_of_simple ℂ ‹_› _
    rw [← hag x hx, ← pow_two, hr, mul_inv_cancel₀ hd0]
  · intro e' he' hne'
    rw [Finset.mem_filter, ← h.edgeMap_edge x, h.edgeMap_eq_iff] at he'
    rcases he'.2 with h1 | ⟨-, h2⟩
    · exact absurd h1 hne'
    · have h3 : h.edgeMap (M.edge (ι x)) = h.edgeMap (M.edge d) :=
        (h.edgeMap_eq_iff _ _).2 (Or.inr ⟨h2, Or.inl rfl⟩)
      exact absurd ((h.edgeMap_edge x).symm.trans h3) hne
  · intro hn
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (M.edge (ι x)), h.edgeMap_edge x⟩) hn

/-- **The matrix of the operator of the erasure** in the bases of local data. -/
theorem stateInner_weightedEraseVertex [Fintype E] (r : SimpleClass C → ℂ)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out) (Dg : ℂ)
    (p : StateIndex C M o base) (q : StateIndex C M' o' base')
    (hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x))) :
    stateInner (weightedEraseVertex ℂ h ho hbase hbase' r Dg (stateVec B p)) (stateVec B q) =
      Dg⁻¹ * mergedWeight h r p q * ∑ i, ∏ f, faceFactor h ho hbase B p q hag i f := by
  classical
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  let _ := Fintype.ofFinite E'
  rw [← finprod_weights_eq h r hr p q hag, stateVec, stateVec, stateInner_labelIncl_labelTprod,
    stateBra, LinearMap.comp_apply, labelProj_weightedEraseVertex_labelIncl]
  refine (map_smul _ _ _).trans ?_
  change _ * tensorBra (fun f => B _ (q.2 f)) (project ℂ M' o' base' _ _ _) = _
  rw [project_eq_smul_sum ℂ M' o' base' (h.edgeMap (M.edge d)) hbase'
      (eraseVertexColour_eq_out h hag) (fun e _ => inferInstance)]
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.sum_apply, map_sum, ← mul_assoc,
    mul_assoc Dg⁻¹]
  refine congrArg _ ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have htp : eraseVertexTensor ℂ h ho hbase hbase' (fun e => (p.1 e).out)
      (labelTprod ℂ M o base p.1 fun f => B _ (p.2 f)) =
      PiTensorProduct.tprod ℂ fun f =>
        B _ (p.2 (M.face (ι (base' f)))) ≫ (wordIso h ho hbase _ f).hom := by
    refine (congrArg (PiTensorProduct.map _) (PiTensorProduct.reindex_tprod _ _)).trans ?_
    exact PiTensorProduct.map_tprod _ _
  rw [htp, PiTensorProduct.map_tprod, tensorBra_tprod]
  refine Finset.prod_congr rfl fun f _ => ?_
  exact congrArg (daggerInner · (B _ (q.2 f))) (Category.assoc _ _ _)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [PivotalCategoryB C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  [Fintype F'] in
/-- The regrouping at a face followed by the change of colours is a product over its blocks. -/
theorem wordIso_comp_listMap (X : E → C) {Y : E' → C}
    (φ : ∀ x, leg M' o' (eraseVertexColour M ι d o' X) x ⟶ leg M' o' Y x) (f : F') :
    (wordIso h ho hbase X f).hom ≫ listMap φ (walk M' (base' f)) =
      eqToHom (congrArg (listObj (leg M o X))
          ((congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides h (base' f)))) ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y))
          (fun x => (legIso h ho X x).hom ≫ φ x) (walk M' (base' f)) := by
  rw [wordIso, Iso.trans_hom, blockIso_hom, Category.assoc, blockMap_comp_listMap]
  rfl

include hbase' in
omit [IsCStarFusion C] [Fintype F'] in
/-- The part at a face without an end of the merged edge is `1` for equal indices and `0`
otherwise. -/
theorem faceFactor_of_notMerged
    (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
    (p : StateIndex C M o base) (q : StateIndex C M' o' base')
    (hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x)))
    (i : Fin (Module.finrank ℂ
      (eraseVertexColour M ι d o' (fun e => (p.1 e).out) (h.edgeMap (M.edge d)) ⟶
        (q.1 (h.edgeMap (M.edge d))).out))) (f : F')
    (hf : ∀ x, M'.face x = f → isMerged M ι d x = false) :
    faceFactor h ho hbase B p q hag i f =
      if (p.2 (M.face (ι (base' f))) : ℕ) = q.2 f then 1 else 0 := by
  have hmem : ∀ x ∈ walk M' (base' f), isMerged M ι d x = false := fun x hx =>
    hf x ((mem_walk_base_iff M' hbase' f x).1 hx)
  have hobj : ∀ (L : List D'), (∀ x ∈ L, isMerged M ι d x = false) →
      listObj (leg M o fun e => (p.1 e).out)
          (L.flatMap fun y => sides M (isMerged M ι d y) (ι y)) =
        listObj (leg M' o' fun e => (q.1 e).out) L := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x L ih =>
      have hx := hL x List.mem_cons_self
      rw [List.flatMap_cons, hx]
      refine congrArg₂ (fun P Q : C => P ⊗ Q) ?_ (ih fun y hy => hL y (List.mem_cons_of_mem x hy))
      change signed _ (p.1 _).out = signed _ (q.1 _).out
      rw [ho, hag x hx]
  have hG : ∀ e, (wordIso h ho hbase (fun e => (p.1 e).out) f).hom ≫
      listMap (dartPair ℂ M' o' (h.edgeMap (M.edge d)) (eraseVertexColour_eq_out h hag) i)
        (walk M' (base' f)) = eqToHom e := fun e => by
    refine (wordIso_comp_listMap h ho hbase (fun e => (p.1 e).out)
      (dartPair ℂ M' o' _ (eraseVertexColour_eq_out h hag) i) f).trans ?_
    rw [blockMap_eq_eqToHom _ _ _ (fun x hx => ?_) (hobj _ hmem), eqToHom_trans]
    have hx' := hmem x hx
    refine ⟨ι x, by rw [hx']; rfl, ?_, ?_⟩
    · change signed _ (p.1 _).out = signed _ (q.1 _).out
      rw [ho, hag x hx']
    · rw [dartPair_of_ne ℂ M' o' _ (eraseVertexColour_eq_out h hag) i
        fun he => Bool.eq_false_iff.1 hx' ((isMerged_iff_edge_eq h x).2 he)]
      have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b) (Q : C)
          (q₁ : signed b (eraseVertexColour M ι d o' (fun e => (p.1 e).out) (M'.edge x)) = Q)
          (hs : sides M a (ι x) = [ι x]) (e : leg M o (fun e => (p.1 e).out) (ι x) = Q),
          a = false → (legIsoAux h ho _ x a b ha hb).hom ≫ eqToHom q₁ =
            eqToHom (congrArg (listObj (leg M o fun e => (p.1 e).out)) hs) ≫
              (ρ_ _).hom ≫ eqToHom e := by
        intro a b ha hb Q q₁ hs e ha'
        subst ha' q₁
        rw [eqToHom_refl _ rfl, Category.comp_id]
        exact (Category.id_comp _).symm
      exact key _ _ rfl rfl _ _ (by rw [hx']; rfl) _ hx'
  have hword : boundaryWord M o base (fun e => (p.1 e).out) (M.face (ι (base' f))) =
      boundaryWord M' o' base' (fun e => (q.1 e).out) f :=
    (congrArg (listObj (leg M o fun e => (p.1 e).out))
      ((congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides h (base' f)))).trans (hobj _ hmem)
  have key : ∀ (W W' : C) (e : W = W') (i : Fin (Module.finrank ℂ (𝟙_ C ⟶ W)))
      (j : Fin (Module.finrank ℂ (𝟙_ C ⟶ W'))),
      daggerInner (B W i ≫ eqToHom e) (B W' j) = if (i : ℕ) = j then 1 else 0 := by
    intro W W' e i j
    subst e
    simp [daggerInner_frame B hB, Fin.ext_iff]
  unfold faceFactor
  rw [hG hword]
  exact key _ _ hword _ _

include hbase' in
omit [IsCStarFusion C] [Fintype F'] in
/-- The part at a face depends only on the data at the face. -/
theorem faceFactor_congr {p p₁ : StateIndex C M o base} {q q₁ : StateIndex C M' o' base'}
    (hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x)))
    (hag₁ : ∀ x, isMerged M ι d x = false → q₁.1 (M'.edge x) = p₁.1 (M.edge (ι x)))
    (i : Fin (Module.finrank ℂ
      (eraseVertexColour M ι d o' (fun e => (p.1 e).out) (h.edgeMap (M.edge d)) ⟶
        (q.1 (h.edgeMap (M.edge d))).out)))
    (i₁ : Fin (Module.finrank ℂ
      (eraseVertexColour M ι d o' (fun e => (p₁.1 e).out) (h.edgeMap (M.edge d)) ⟶
        (q₁.1 (h.edgeMap (M.edge d))).out)))
    (hi : (i : ℕ) = i₁) (f : F')
    (hl : ∀ y, M.face y = M.face (ι (base' f)) → p.1 (M.edge y) = p₁.1 (M.edge y))
    (hl' : ∀ x, M'.face x = f → q.1 (M'.edge x) = q₁.1 (M'.edge x))
    (hp : (p.2 (M.face (ι (base' f))) : ℕ) = p₁.2 (M.face (ι (base' f))))
    (hq : (q.2 f : ℕ) = q₁.2 f) :
    faceFactor h ho hbase B p q hag i f = faceFactor h ho hbase B p₁ q₁ hag₁ i₁ f := by
  have hsides : ∀ x ∈ walk M' (base' f), ∀ y ∈ sides M (isMerged M ι d x) (ι x),
      (p.1 (M.edge y)).out = (p₁.1 (M.edge y)).out := fun x hx y hy =>
    congrArg SimpleClass.out (hl y (face_eq_of_mem_sides h hx hy))
  have hY : ∀ x ∈ walk M' (base' f), (q.1 (M'.edge x)).out = (q₁.1 (M'.edge x)).out := fun x hx =>
    congrArg SimpleClass.out (hl' x ((mem_walk_base_iff M' hbase' f x).1 hx))
  have hlist : ∀ z ∈ (walk M' (base' f)).flatMap fun y => sides M (isMerged M ι d y) (ι y),
      leg M o (fun e => (p.1 e).out) z = leg M o (fun e => (p₁.1 e).out) z := fun z hz => by
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
    exact congrArg (signed _) (hsides x hx z hz)
  have hwalk := (congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides h (base' f))
  have hW : boundaryWord M o base (fun e => (p.1 e).out) (M.face (ι (base' f))) =
      boundaryWord M o base (fun e => (p₁.1 e).out) (M.face (ι (base' f))) :=
    (congrArg (listObj _) hwalk).trans ((listObj_congr hlist).trans
      (congrArg (listObj _) hwalk).symm)
  have hV : boundaryWord M' o' base' (fun e => (q.1 e).out) f =
      boundaryWord M' o' base' (fun e => (q₁.1 e).out) f :=
    listObj_congr fun x hx => congrArg (signed _) (hY x hx)
  have hG : eqToHom hW ≫ (wordIso h ho hbase (fun e => (p₁.1 e).out) f).hom ≫
        listMap (dartPair ℂ M' o' (h.edgeMap (M.edge d)) (eraseVertexColour_eq_out h hag₁) i₁)
          (walk M' (base' f)) =
      ((wordIso h ho hbase (fun e => (p.1 e).out) f).hom ≫
        listMap (dartPair ℂ M' o' (h.edgeMap (M.edge d)) (eraseVertexColour_eq_out h hag) i)
          (walk M' (base' f))) ≫ eqToHom hV := by
    refine (congrArg (eqToHom hW ≫ ·) (wordIso_comp_listMap h ho hbase (fun e => (p₁.1 e).out)
      (dartPair ℂ M' o' _ (eraseVertexColour_eq_out h hag₁) i₁) f)).trans
      (Eq.trans ?_ (congrArg (· ≫ eqToHom hV) (wordIso_comp_listMap h ho hbase
        (fun e => (p.1 e).out) (dartPair ℂ M' o' _ (eraseVertexColour_eq_out h hag) i) f)).symm)
    rw [eqToHom_trans_assoc, Category.assoc,
      ← eqToHom_comp_blockMap (A := leg M o fun e => (p.1 e).out) _ _ _ _
        (fun x hx y hy => congrArg (signed _) (hsides x hx y hy))
        (fun x hx => congrArg (signed _) (hY x hx)) ?_ (listObj_congr hlist) hV,
      eqToHom_trans_assoc]
    intro x hx e e'
    have hX := eraseVertexColour_congr h o' x (X := fun e => (p.1 e).out)
      (X₁ := fun e => (p₁.1 e).out) (hsides x hx)
    rw [← Category.assoc, eqToHom_comp_legIso_hom h ho x (X := fun e => (p.1 e).out)
      (X₁ := fun e => (p₁.1 e).out) (hsides x hx) e
      (congrArg (signed _) hX), Category.assoc, Category.assoc]
    congr 1
    exact eqToHom_comp_dartPair ℂ M' o' _ (eraseVertexColour_eq_out h hag)
      (eraseVertexColour_eq_out h hag₁) i i₁ hi x hX (hY x hx) _ e'
  have key : ∀ (W W₁ V V₁ : C) (hW : W = W₁) (hV : V = V₁) (G : W ⟶ V) (G₁ : W₁ ⟶ V₁)
      (a : Fin (Module.finrank ℂ (𝟙_ C ⟶ W))) (a₁ : Fin (Module.finrank ℂ (𝟙_ C ⟶ W₁)))
      (b : Fin (Module.finrank ℂ (𝟙_ C ⟶ V))) (b₁ : Fin (Module.finrank ℂ (𝟙_ C ⟶ V₁))),
      (a : ℕ) = a₁ → (b : ℕ) = b₁ → eqToHom hW ≫ G₁ = G ≫ eqToHom hV →
      daggerInner (B W a ≫ G) (B V b) = daggerInner (B W₁ a₁ ≫ G₁) (B V₁ b₁) := by
    intro W W₁ V V₁ hW hV G G₁ a a₁ b b₁ ha hb hG
    subst hW hV
    obtain rfl := Fin.ext ha
    obtain rfl := Fin.ext hb
    obtain rfl : G₁ = G := by simpa using hG
    rfl
  exact key _ _ _ _ hW hV _ _ _ _ _ _ hp hq hG

end Support

section Transfer

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)
  {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)}
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  {r : SimpleClass C → ℂ} (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out)
  (hreal : ∀ i, conj (r i) = r i)
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hbaseM : ∀ f, M.face (base f) = f)

include hU hB hr hreal in
/-- Erasing a vertex on the side `R` of a cut keeps the normalised Schmidt spectrum. -/
theorem schmidtSum_sideAmplitude_weightedEraseVertex [Fintype F] [Fintype F'] [DecidableEq F]
    [DecidableEq F'] {R : Set F} {R' : Set F'} [Fintype R] [Fintype ↥Rᶜ] [Fintype R']
    [Fintype ↥R'ᶜ] (hd : M.face d ∈ R) (hd' : M.face (M.rot d) ∈ R)
    (hR' : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) (Dg : ℂ) (hDg : conj Dg = Dg)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)
    (φ : labelSumSpace ℂ C M o base →ₗ[ℂ] ℂ) (φ' : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hφ : ∀ x, φ x = c * φ' (weightedEraseVertex ℂ h ho hbase hbase' r Dg x))
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    Quantum.schmidtSum f₀ (sideAmplitude B hbaseM φ R) =
      Quantum.schmidtSum f₀ (sideAmplitude B hbase' φ' R') := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ := Fintype.ofFinite E
  have hmem : ∀ f, f ∈ R' ↔ M.face (ι (base' f)) ∈ R := fun f => by
    rw [← hR', hbase']
  -- the faces outside have the same walks
  let π : ↥R'ᶜ ≃ ↥Rᶜ := (firstSideFace h hbase').subtypeEquiv fun f => not_congr (hmem f)
  have hfree : ∀ (f : ↥R'ᶜ) (x : D'), M'.face x = f.1 → isMerged M ι d x = false :=
    fun f x hx => isMerged_eq_false_of_notMem h hd hd' hR' (hx ▸ f.2)
  have hwalk : ∀ f : ↥R'ᶜ, (walk M' (base' f.1)).map ι = walk M (base (π f).1) := fun f => by
    change _ = walk M (base (M.face (ι (base' f.1))))
    rw [hbase, walk_eq_flatMap_sides h]
    have hall : ∀ x ∈ walk M' (base' f.1), isMerged M ι d x = false := fun x hx =>
      hfree f x ((mem_walk_base_iff M' hbase' f.1 x).1 hx)
    generalize walk M' (base' f.1) = L at hall
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.flatMap_cons, hall x List.mem_cons_self,
        ih fun y hy => hall y (List.mem_cons_of_mem x hy)]
      rfl
  let σ := sideEquiv (C := C) hbaseM hbase' h.injective π hwalk ho
  have hσ : ∀ p q, σ (sideOf hbase' R'ᶜ q) = sideOf hbaseM Rᶜ p ↔ ∀ f : ↥R'ᶜ,
      (∀ x, M'.face x = f.1 → q.1 (M'.edge x) = p.1 (M.edge (ι x))) ∧
        (q.2 f.1 : ℕ) = p.2 (π f).1 :=
    sideEquiv_sideOf_eq_iff hbaseM hbase' h.injective π hwalk ho
  refine schmidtSum_sideAmplitude_eq_of_supported hbaseM hbase' B hB
    (weightedEraseVertex ℂ h ho hbase hbase' r Dg) (weightedAddVertex ℂ h ho hbase hbase' r Dg)
    (isStateAdjoint_weightedEraseVertex hU h ho hbase hbase' r hreal Dg hDg)
    (fun y => LinearMap.congr_fun
      (weightedEraseVertex_comp_weightedAddVertex ℂ h ho hbase hbase' r hr Dg hD) y)
    φ φ' c hc hφ R R' σ ?_ ?_ ?_ hf₀
  · -- the operator is the identity outside
    intro p q hm
    have hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x)) :=
      by_contra fun hn => hm (stateInner_weightedEraseVertex_of_not h ho hbase hbase' B r Dg p q hn)
    refine (hσ p q).2 fun f => ⟨fun x hx => hag x (hfree f x hx), by_contra fun hne => hm ?_⟩
    rw [stateInner_weightedEraseVertex h ho hbase hbase' B r hr Dg p q hag,
      Finset.sum_eq_zero, mul_zero]
    intro i _
    refine Finset.prod_eq_zero (Finset.mem_univ f.1) ?_
    rw [faceFactor_of_notMerged h ho hbase hbase' B hB p q hag i f.1 (hfree f)]
    exact if_neg (Ne.symm hne)
  · -- the operator does not depend on the data outside
    intro p q p₁ q₁ hpq hpq₁ hp hq
    have hlp := (sideOf_eq_iff hbaseM R p p₁).1 hp
    have hlq := (sideOf_eq_iff hbase' R' q q₁).1 hq
    have hmove : ∀ {p p₁ : StateIndex C M o base} {q q₁ : StateIndex C M' o' base'},
        σ (sideOf hbase' R'ᶜ q₁) = sideOf hbaseM Rᶜ p₁ →
        sideOf hbaseM R p = sideOf hbaseM R p₁ → sideOf hbase' R' q = sideOf hbase' R' q₁ →
        (∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x))) →
        ∀ x, isMerged M ι d x = false → q₁.1 (M'.edge x) = p₁.1 (M.edge (ι x)) := by
      intro p p₁ q q₁ h1 hp hq hag x hx
      by_cases hR : M'.face x ∈ R'
      · rw [← ((sideOf_eq_iff hbase' R' q q₁).1 hq _ hR).1 x rfl,
          ← ((sideOf_eq_iff hbaseM R p p₁).1 hp _ ((hR' x).1 hR)).1 (ι x) rfl]
        exact hag x hx
      · exact ((hσ p₁ q₁).1 h1 ⟨_, hR⟩).1 x rfl
    by_cases hag : ∀ x, isMerged M ι d x = false → q.1 (M'.edge x) = p.1 (M.edge (ι x))
    swap
    · rw [stateInner_weightedEraseVertex_of_not h ho hbase hbase' B r Dg p q hag,
        stateInner_weightedEraseVertex_of_not h ho hbase hbase' B r Dg p₁ q₁
          fun hag₁ => hag (hmove hpq hp.symm hq.symm hag₁)]
    have hag₁ := hmove hpq₁ hp hq hag
    obtain ⟨x₀, hx₀⟩ := h.exists_eq_flip
    have hx₀' : isMerged M ι d x₀ = true := (isMerged_eq_true_iff x₀).2 (Or.inl hx₀)
    have he₀ : M'.edge x₀ = h.edgeMap (M.edge d) := (isMerged_iff_edge_eq h x₀).1 hx₀'
    have hR₀ : M.face (ι x₀) ∈ R := face_mem_of_isMerged h hd hd' hx₀'
    have hq₀ : q.1 (h.edgeMap (M.edge d)) = q₁.1 (h.edgeMap (M.edge d)) := by
      rw [← he₀]
      exact (hlq _ ((hR' x₀).2 hR₀)).1 x₀ rfl
    have hX₀ : eraseVertexColour M ι d o' (fun e => (p.1 e).out) (h.edgeMap (M.edge d)) =
        eraseVertexColour M ι d o' (fun e => (p₁.1 e).out) (h.edgeMap (M.edge d)) := by
      rw [← he₀]
      refine eraseVertexColour_congr h o' x₀ fun y hy => ?_
      have hy' : M.face y = M.face (ι (base' (M'.face x₀))) :=
        face_eq_of_mem_sides h ((mem_walk_base_iff M' hbase' _ x₀).2 rfl) hy
      exact congrArg SimpleClass.out
        ((hlp _ ((hmem _).1 ((hR' x₀).2 hR₀))).1 y hy')
    have hn : Module.finrank ℂ (eraseVertexColour M ι d o' (fun e => (p.1 e).out)
          (h.edgeMap (M.edge d)) ⟶ (q.1 (h.edgeMap (M.edge d))).out) =
        Module.finrank ℂ (eraseVertexColour M ι d o' (fun e => (p₁.1 e).out)
          (h.edgeMap (M.edge d)) ⟶ (q₁.1 (h.edgeMap (M.edge d))).out) := by
      rw [hX₀, hq₀]
    have hw : mergedWeight h r p q = mergedWeight h r p₁ q₁ := by
      refine congrArg₂ (fun a b : ℂ => a * b) (Finset.prod_congr rfl fun e he => ?_)
        (congrArg r hq₀)
      rcases (h.edgeMap_eq_iff _ _).1 (Finset.mem_filter.1 he).2 with rfl | ⟨he', -⟩
      · exact congrArg r ((hlp _ hd).1 d rfl)
      · rcases he' with rfl | rfl
        · exact congrArg r ((hlp _ hd).1 d rfl)
        · exact congrArg r ((hlp _ hd').1 (M.rot d) rfl)
    rw [stateInner_weightedEraseVertex h ho hbase hbase' B r hr Dg p q hag,
      stateInner_weightedEraseVertex h ho hbase hbase' B r hr Dg p₁ q₁ hag₁, hw,
      ← (finCongr hn).sum_comp fun i => ∏ f, faceFactor h ho hbase B p₁ q₁ hag₁ i f]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun f _ => ?_)
    by_cases hf : f ∈ R'
    · exact faceFactor_congr h ho hbase hbase' B hag hag₁ i (finCongr hn i) rfl f
        ((hlp _ ((hmem f).1 hf)).1) ((hlq f hf).1) ((hlp _ ((hmem f).1 hf)).2)
        ((hlq f hf).2)
    · rw [faceFactor_of_notMerged h ho hbase hbase' B hB p q hag i f (hfree ⟨f, hf⟩),
        faceFactor_of_notMerged h ho hbase hbase' B hB p₁ q₁ hag₁ _ f (hfree ⟨f, hf⟩)]
      have h1 : (q.2 f : ℕ) = p.2 (M.face (ι (base' f))) := ((hσ p q).1 hpq ⟨f, hf⟩).2
      have h2 : (q₁.2 f : ℕ) = p₁.2 (M.face (ι (base' f))) := ((hσ p₁ q₁).1 hpq₁ ⟨f, hf⟩).2
      rw [if_pos h1.symm, if_pos h2.symm]
  · -- data glued to the data outside come from labellings together
    intro p q hpq z
    refine exists_faceDataOf_glueSides_iff hbaseM hbase' h.injective ho π hwalk hR' (fun x hx => ?_)
      p q hpq z
    have hne := Bool.eq_false_iff.1 (isMerged_eq_false_of_notMem h hd hd' hR' hx)
    exact (h.flip_apply x (fun e => hne ((isMerged_eq_true_iff x).2 (Or.inl e)))
      fun e => hne ((isMerged_eq_true_iff x).2 (Or.inr e))).symm

include hU hB hr hreal in
/-- **Filling in an erased vertex keeps the spectrum across a cut** that has both faces at the
vertex on one side. -/
theorem cutSpectrumSum_eraseVertexNetOfCompatible {R : Set F} {R' : Set F'}
    (hR : M.face d ∈ R ↔ M.face (M.rot d) ∈ R)
    (hR' : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R)
    (φ' : space ℂ C M' o' base' →ₗ[ℂ] ℂ) {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    cutSpectrumSum B r f₀ hbaseM (φ' ∘ₗ eraseVertexNetOfCompatible ℂ h ho hbase hbase') R =
      cutSpectrumSum B r f₀ hbase' φ' R' := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite F'
  let _ := Fintype.ofFinite (SimpleClass C)
  obtain ⟨Dg, hDg, hD⟩ : ∃ Dg : ℂ, conj Dg = Dg ∧
      Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2 := by
    refine ⟨(Real.sqrt (∑ i : SimpleClass C, ((r i).re ^ 2) ^ 2) : ℂ), Complex.conj_ofReal _, ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Complex.ofReal_sum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.conj_eq_iff_re.1 (hreal i), hr]
  have hD0 : Dg ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact PivotalCategoryB.categoryDim_out_ne_zero ℂ (C := C) hD.symm
  rw [cutSpectrumSum_def, cutSpectrumSum_def]
  have hφ : ∀ x, ((φ' ∘ₗ eraseVertexNetOfCompatible ℂ h ho hbase hbase') ∘ₗ
        weightedDualGraphMap ℂ M o base r) x =
      Dg * (φ' ∘ₗ weightedDualGraphMap ℂ M' o' base' r)
        (weightedEraseVertex ℂ h ho hbase hbase' r Dg x) := fun x => by
    have h1 := congrArg φ' (LinearMap.congr_fun
      (weightedDualGraphMap_comp_weightedEraseVertex ℂ h ho hbase hbase' r hr Dg) x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul] at h1
    change φ' _ = Dg * φ' _
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hD0, one_mul]
  by_cases hd : M.face d ∈ R
  · exact schmidtSum_sideAmplitude_weightedEraseVertex hU hB hr hreal h ho hbase hbase' hbaseM
      hd (hR.1 hd) hR' Dg hDg hD _ _ Dg hD0 hφ hf₀
  · rw [← schmidtSum_sideAmplitude_compl hbaseM B _ R hf₀,
      ← schmidtSum_sideAmplitude_compl hbase' B _ R' hf₀]
    exact schmidtSum_sideAmplitude_weightedEraseVertex hU hB hr hreal h ho hbase hbase' hbaseM
      (R := Rᶜ) (R' := R'ᶜ) hd (fun h' => hd (hR.2 h')) (fun x => not_congr (hR' x)) Dg hDg hD
      _ _ Dg hD0 hφ hf₀

end Transfer

end StringNet
