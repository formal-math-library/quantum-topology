/-
The state sum map of a relative complex as a sum of maps of rank one up to the discs.
-/
import Canon.Lemmas.TuraevViro.Extended.Composition.StateBasis
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# The map of a relative complex, state by state

The summand of a labelled state in `TuraevViro.RelativeComplex.map` factors as the coordinate of
the source at the state, followed by the identification of the discs of the two ends, followed by
the vector of the target at the state.  Both halves only see the restrictions of the labelling
and of the state to the end, and the coordinate at one restriction of the vector at another is
zero or the identity of the discs.  This gives the composite of two summands.

## Main definitions

* `TuraevViro.discTransport`: the discs with equal words identified.
* `TuraevViro.DiscClosure.stateInsert`, `stateExtract`: the two halves of a summand.
* `TuraevViro.RelativeComplex.LabelledState`, `stateWeight`, `stateTerm`: the summands.

## Main results

* `TuraevViro.RelativeComplex.map_eq_sum`: the map is the sum of the weighted summands.
* `TuraevViro.RelativeComplex.stateTerm_comp`, `stateTerm_comp_eq_zero`: the composite of two
  summands.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open StringNet (boundaryWord)
open scoped TensorProduct

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The identification of the spaces of the discs whose words are equal. -/
def discTransport {ι : Type} {a b : ι → C} (h : ∀ j, a j = b j) :
    (⨂[k] j : ι, (𝟙_ C ⟶ a j)) →ₗ[k] ⨂[k] j : ι, (𝟙_ C ⟶ b j) :=
  PiTensorProduct.map fun j => Linear.rightComp k (𝟙_ C) (eqToHom (h j))

theorem discTransport_refl {ι : Type} {a : ι → C} (h : ∀ j, a j = a j) :
    discTransport k h = LinearMap.id := by
  rw [discTransport, ← PiTensorProduct.map_id]
  congr 1
  funext j
  ext f
  simp

theorem discTransport_comp {ι : Type} {a b c : ι → C} (h : ∀ j, a j = b j)
    (h' : ∀ j, b j = c j) :
    discTransport k h' ∘ₗ discTransport k h =
      discTransport k fun j => (h j).trans (h' j) := by
  rw [discTransport, discTransport, discTransport, ← PiTensorProduct.map_comp]
  congr 1
  funext j
  ext f
  simp

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] in
/-- A map of rank one tensored with a linear map, through the scalars. -/
theorem map_toSpanSingleton_comp {A B B' M : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup B'] [Module k B'] [AddCommGroup M] [Module k M] (φ : A →ₗ[k] k)
    (x : M) (g : B →ₗ[k] B') :
    TensorProduct.map (LinearMap.toSpanSingleton k M x ∘ₗ φ) g =
      TensorProduct.mk k M B' x ∘ₗ g ∘ₗ (TensorProduct.lid k B).toLinearMap ∘ₗ
        TensorProduct.map φ LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  simp [TensorProduct.smul_tmul]

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

namespace DiscClosure

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C)

/-- The word of a disc under a labelling, with the colour of the disc. -/
abbrev discSides (l : K.OrdEdge → SimpleClass C) (j : ι) : C :=
  StringNet.discWord (S.colours Y (Sum.inr j))
    (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inr j))

/-- The space of the discs of a labelled surface. -/
abbrev discsSpace (l : K.OrdEdge → SimpleClass C) :=
  ⨂[k] j : ι, (𝟙_ C ⟶ S.discSides Y l j)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
theorem discSides_congr {l l' : K.OrdEdge → SimpleClass C} (h : l = l') :
    ∀ j, S.discSides Y l j = S.discSides Y l' j :=
  fun _ => by rw [h]

/-- The state space of a labelled surface, a tensor product over the triangles and the discs. -/
abbrev labelledSpace (l : K.OrdEdge → SimpleClass C) : ModuleCat.{max w v} k :=
  StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
    fun e => (l e).out

open Classical in
/-- The summand of a labelling of a vector of the state space. -/
abbrev labelComponent (l : K.OrdEdge → SimpleClass C) :
    S.space k Y →ₗ[k] S.labelledSpace k Y l :=
  DirectSum.component k (K.OrdEdge → SimpleClass C)
    (fun l => StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base
      (S.colours Y) fun e => (l e).out) l

open Classical in
/-- Vectors on the discs, completed on every triangle by the vector of the state `σ`. -/
def labelledInsert (l : K.OrdEdge → SimpleClass C) (σ : ∀ t : K.OrdTriangle, State k l t) :
    S.discsSpace k Y l →ₗ[k] S.labelledSpace k Y l :=
  (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
        S.base.1 (fun e => (l e).out) f))).toLinearMap ∘ₗ
    TensorProduct.mk k _ _ (PiTensorProduct.tprod k fun t => S.triangleStateVector k l t (σ t))

open Classical in
/-- A vector of the labelled surface evaluated on every triangle at the coordinate of the state
`σ`. -/
def labelledExtract (l : K.OrdEdge → SimpleClass C) (σ : ∀ t : K.OrdTriangle, State k l t) :
    S.labelledSpace k Y l →ₗ[k] S.discsSpace k Y l :=
  haveI : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  (TensorProduct.lid k _).toLinearMap ∘ₗ
    TensorProduct.map
      (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
        fun t => LinearMap.proj (σ t) ∘ₗ S.triangleCoordinates k l t))
      LinearMap.id ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
        S.base.1 (fun e => (l e).out) f))).symm.toLinearMap

open Classical in
/-- Vectors on the discs, completed on every triangle by the vector of the state `σ`, in the
state space of the surface. -/
def stateInsert (l : K.OrdEdge → SimpleClass C) (σ : ∀ t : K.OrdTriangle, State k l t) :
    S.discsSpace k Y l →ₗ[k] S.space k Y :=
  S.include_ k Y l ∘ₗ S.labelledInsert k Y l σ

/-- The summand of a labelling in the state space of the surface, evaluated on every triangle at
the coordinate of the state `σ`. -/
def stateExtract (l : K.OrdEdge → SimpleClass C) (σ : ∀ t : K.OrdTriangle, State k l t) :
    S.space k Y →ₗ[k] S.discsSpace k Y l :=
  S.labelledExtract k Y l σ ∘ₗ S.labelComponent k Y l

open Classical in
/-- The coordinate at a state of the vector of a state of the same labelling. -/
theorem stateExtract_comp_stateInsert_self (l : K.OrdEdge → SimpleClass C)
    (σ τ : ∀ t : K.OrdTriangle, State k l t) :
    S.stateExtract k Y l τ ∘ₗ S.stateInsert k Y l σ = if σ = τ then LinearMap.id else 0 := by
  let hfin : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  refine LinearMap.ext fun x => ?_
  have h0 : S.labelComponent k Y l (S.include_ k Y l (S.labelledInsert k Y l σ x)) =
      S.labelledInsert k Y l σ x := DirectSum.component.lof_self k l _
  refine (congrArg (S.labelledExtract k Y l τ) h0).trans ?_
  let e := PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
      S.base.1 (fun e => (l e).out) f))
  let c : (⨂[k] t : K.OrdTriangle, (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1
      (fun e => (l e).out) (Sum.inl t))) →ₗ[k] k :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
      fun t => LinearMap.proj (τ t) ∘ₗ S.triangleCoordinates k l t)
  let w := PiTensorProduct.tprod k fun t => S.triangleStateVector k l t (σ t)
  have hc : c w = if σ = τ then 1 else 0 := by
    simp only [c, w, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      triangleCoordinates_triangleStateVector, Pi.single_apply, Fintype.prod_boole]
    exact if_congr ⟨fun H => funext fun t => (H t).symm, fun H t => by rw [H]⟩ rfl rfl
  refine (congrArg (fun y => TensorProduct.lid k _ (TensorProduct.map c LinearMap.id y))
    (e.symm_apply_apply (w ⊗ₜ[k] x))).trans ?_
  show c w • x = _
  rw [hc]
  split_ifs <;> simp

open Classical in
/-- The coordinate at a labelling of the vector of another one is zero. -/
theorem stateExtract_comp_stateInsert_of_ne {l l' : K.OrdEdge → SimpleClass C} (h : l ≠ l')
    (σ : ∀ t : K.OrdTriangle, State k l t) (τ : ∀ t : K.OrdTriangle, State k l' t) :
    S.stateExtract k Y l' τ ∘ₗ S.stateInsert k Y l σ = 0 := by
  refine LinearMap.ext fun x => ?_
  have h0 : S.labelComponent k Y l' (S.include_ k Y l (S.labelledInsert k Y l σ x)) = 0 :=
    (DirectSum.component.of (R := k) l' l _).trans (dif_neg h)
  exact (congrArg (S.labelledExtract k Y l' τ) h0).trans (map_zero _)

/-- The coordinate at the same labelling and state is the identification of the discs. -/
theorem stateExtract_comp_stateInsert {l l' : K.OrdEdge → SimpleClass C}
    {σ : ∀ t : K.OrdTriangle, State k l t} {τ : ∀ t : K.OrdTriangle, State k l' t}
    (h : l = l') (hσ : ∀ t, (σ t).val = (τ t).val) :
    S.stateExtract k Y l' τ ∘ₗ S.stateInsert k Y l σ =
      discTransport k (S.discSides_congr Y h) := by
  subst h
  obtain rfl : σ = τ := funext fun t => Fin.ext (hσ t)
  rw [stateExtract_comp_stateInsert_self, if_pos rfl, discTransport_refl]

/-- The coordinate at another labelling or state is zero. -/
theorem stateExtract_comp_stateInsert_eq_zero {l l' : K.OrdEdge → SimpleClass C}
    {σ : ∀ t : K.OrdTriangle, State k l t} {τ : ∀ t : K.OrdTriangle, State k l' t}
    (h : ¬(l = l' ∧ ∀ t, (σ t).val = (τ t).val)) :
    S.stateExtract k Y l' τ ∘ₗ S.stateInsert k Y l σ = 0 := by
  by_cases hl : l = l'
  · subst hl
    rw [stateExtract_comp_stateInsert_self, if_neg fun hστ => h ⟨rfl, fun t => by rw [hστ]⟩]
  · exact S.stateExtract_comp_stateInsert_of_ne k Y hl σ τ

/-- The vector of a state depends only on the labelling and the state. -/
theorem stateInsert_congr {l l' : K.OrdEdge → SimpleClass C}
    {σ : ∀ t : K.OrdTriangle, State k l t} {τ : ∀ t : K.OrdTriangle, State k l' t}
    (h : l = l') (hσ : ∀ t, (σ t).val = (τ t).val) :
    S.stateInsert k Y l σ =
      S.stateInsert k Y l' τ ∘ₗ discTransport k (S.discSides_congr Y h) := by
  subst h
  obtain rfl : σ = τ := funext fun t => Fin.ext (hσ t)
  rw [discTransport_refl, LinearMap.comp_id]

/-- The coordinate of a state depends only on the labelling and the state. -/
theorem stateExtract_congr {l l' : K.OrdEdge → SimpleClass C}
    {σ : ∀ t : K.OrdTriangle, State k l t} {τ : ∀ t : K.OrdTriangle, State k l' t}
    (h : l = l') (hσ : ∀ t, (σ t).val = (τ t).val) :
    S.stateExtract k Y l' τ =
      discTransport k (S.discSides_congr Y h) ∘ₗ S.stateExtract k Y l σ := by
  subst h
  obtain rfl : σ = τ := funext fun t => Fin.ext (hσ t)
  rw [discTransport_refl, LinearMap.id_comp]

end DiscClosure

namespace RelativeComplex

variable {n n' n'' m m' m'' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι → Fin n''}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L' : PreAbstractSimplicialComplex (Fin m')} {Q' : Set (Fin 4 → Fin m')}
  {L'' : PreAbstractSimplicialComplex (Fin m'')} {Q'' : Set (Fin 4 → Fin m'')}

variable (L) (C) in
/-- A labelling of the edges together with a state of every triangle. -/
abbrev LabelledState : Type u :=
  Σ ℓ : L.OrdEdge → SimpleClass C, ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t

/-- A labelled state is determined by its labelling and the numbers of its states. -/
theorem LabelledState.ext' {x y : LabelledState k C L} (h : x.1 = y.1)
    (hσ : ∀ t, (x.2 t).val = (y.2 t).val) : x = y := by
  obtain ⟨ℓ, σ⟩ := x
  obtain ⟨ℓ', σ'⟩ := y
  subst h
  obtain rfl : σ = σ' := funext fun t => Fin.ext (hσ t)
  rfl

variable (W : RelativeComplex S S' L Q) (W' : RelativeComplex S' S'' L' Q')
  (W'' : RelativeComplex S S'' L'' Q'') (Y : ι → Center C)

/-- The state of a triangle of the source. -/
abbrev sourceState (x : LabelledState k C L) (t : K.OrdTriangle) :
    DiscClosure.State k (x.1 ∘ W.sourceEdge) t :=
  x.2 (mapTriangle W.source W.source_strictMono W.image_source_mem t)

/-- The state of a triangle of the target. -/
abbrev targetState (x : LabelledState k C L) (t : K'.OrdTriangle) :
    DiscClosure.State k (x.1 ∘ W.targetEdge) t :=
  x.2 (mapTriangle W.target W.target_strictMono W.image_target_mem t)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The discs of the two ends have the same words under every labelling. -/
theorem discSides_eq (ℓ : L.OrdEdge → SimpleClass C) (j : ι) :
    S.discSides Y (ℓ ∘ W.sourceEdge) j = S'.discSides Y (ℓ ∘ W.targetEdge) j :=
  congrArg (StringNet.discWord (some (Y j))) (W.boundaryWord_disc (fun e => (ℓ e).out) j)

/-- The map of a labelled state between the state spaces of the ends. -/
def stateTerm (x : LabelledState k C L) : S.space k Y →ₗ[k] S'.space k Y :=
  S'.stateInsert k Y (x.1 ∘ W.targetEdge) (W.targetState k x) ∘ₗ
    discTransport k (a := S.discSides Y (x.1 ∘ W.sourceEdge))
      (b := S'.discSides Y (x.1 ∘ W.targetEdge))
      (W.discSides_eq Y x.1) ∘ₗ
    S.stateExtract k Y (x.1 ∘ W.sourceEdge) (W.sourceState k x)

variable [Fintype ι]

open Classical in
/-- The weight of a labelled state: the factors of the cells times those of the tetrahedra. -/
def stateWeight
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (x : LabelledState k C L) : k :=
  W.cellWeight k r D x.1 * ∏ᶠ σ : L.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
    (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (x.1 e)) x.2 σ

omit [Fintype ι] in
open Classical in
/-- The component of a labelled state is its two halves, joined along the discs. -/
theorem stateMap_eq (ℓ : L.OrdEdge → SimpleClass C)
    (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t) :
    W.stateMap k Y ℓ s =
      S'.labelledInsert k Y (ℓ ∘ W.targetEdge) (W.targetState k ⟨ℓ, s⟩) ∘ₗ
        discTransport k (a := S.discSides Y (ℓ ∘ W.sourceEdge))
          (b := S'.discSides Y (ℓ ∘ W.targetEdge))
          (W.discSides_eq Y ℓ) ∘ₗ
        S.labelledExtract k Y (ℓ ∘ W.sourceEdge) (W.sourceState k ⟨ℓ, s⟩) := by
  simp only [stateMap, DiscClosure.labelledInsert, DiscClosure.labelledExtract,
    map_toSpanSingleton_comp]
  have hT : (PiTensorProduct.map fun j : ι => Linear.rightComp k (𝟙_ C)
      ((Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j))) =
      discTransport k (W.discSides_eq Y ℓ) := by
    refine congrArg PiTensorProduct.map (funext fun j => ?_)
    rw [whiskerLeft_eqToHom]
    rfl
  rw [← hT]
  rfl

variable [Fintype (LabelledState k C L)]

omit [Fintype ι] in
open Classical in
/-- **The map of a relative complex is the sum over the labelled states.** -/
theorem map_eq_sum
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W.map k Y r D =
      ∑ x : LabelledState k C L, W.stateWeight k ⟨r.1, r.2.1⟩ D x • W.stateTerm k Y x := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  let : Fintype L.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let : Fintype (L.OrdEdge → SimpleClass C) := Fintype.ofFinite _
  refine Eq.trans ?_ ((Fintype.sum_sigma
    (fun x => W.stateWeight k ⟨r.1, r.2.1⟩ D x • W.stateTerm k Y x)).symm.trans
    (Finset.sum_congr (Finset.ext fun x => by simp) fun _ _ => rfl))
  refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
  refine LinearMap.ext fun (z : S.space k Y) => ?_
  show W.cellWeight k ⟨r.1, r.2.1⟩ D ℓ •
    S'.include_ k Y (ℓ ∘ W.targetEdge)
      (W.labelledMap k Y ℓ (S.labelComponent k Y (ℓ ∘ W.sourceEdge) z)) = _
  rw [labelledMap, finsum_eq_sum_of_fintype]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  show _ = (∑ s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t,
    W.stateWeight k ⟨r.1, r.2.1⟩ D ⟨ℓ, s⟩ • W.stateTerm k Y ⟨ℓ, s⟩ :
      S.space k Y →ₗ[k] S'.space k Y) z
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, stateWeight]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [W.stateMap_eq k Y ℓ s]
  rfl

variable {W W' W''}

omit [Fintype ι] [Fintype (LabelledState k C L)] in
/-- **Two labelled states that agree on the middle surface compose to every labelled state with
their restrictions to the outer surfaces.** -/
theorem stateTerm_comp {x : LabelledState k C L} {y : LabelledState k C L'}
    {z : LabelledState k C L''} (hm : x.1 ∘ W.targetEdge = y.1 ∘ W'.sourceEdge)
    (hm' : ∀ t, (W.targetState k x t).val = (W'.sourceState k y t).val)
    (hs : z.1 ∘ W''.sourceEdge = x.1 ∘ W.sourceEdge)
    (hs' : ∀ t, (W''.sourceState k z t).val = (W.sourceState k x t).val)
    (ht : y.1 ∘ W'.targetEdge = z.1 ∘ W''.targetEdge)
    (ht' : ∀ t, (W'.targetState k y t).val = (W''.targetState k z t).val) :
    W'.stateTerm k Y y ∘ₗ W.stateTerm k Y x = W''.stateTerm k Y z := by
  have e₁ := S'.stateExtract_comp_stateInsert k Y hm hm'
  have e : ∀ {a b : ι → C} {c : ι → C} (h : ∀ j, a j = b j) (h' : ∀ j, b j = c j)
      (f : S.space k Y →ₗ[k] ⨂[k] j : ι, (𝟙_ C ⟶ a j)),
      discTransport k h' ∘ₗ discTransport k h ∘ₗ f =
        discTransport k (fun j => (h j).trans (h' j)) ∘ₗ f := fun h h' f => by
    rw [← LinearMap.comp_assoc, discTransport_comp]
  show S''.stateInsert k Y _ _ ∘ₗ discTransport k _ ∘ₗ
    (S'.stateExtract k Y (y.1 ∘ W'.sourceEdge) (W'.sourceState k y) ∘ₗ
      S'.stateInsert k Y (x.1 ∘ W.targetEdge) (W.targetState k x)) ∘ₗ
    discTransport k _ ∘ₗ S.stateExtract k Y _ _ = _
  rw [e₁, S''.stateInsert_congr k Y ht ht', S.stateExtract_congr k Y hs hs', stateTerm,
    LinearMap.comp_assoc, e, e, e, e]

omit [Fintype ι] [Fintype (LabelledState k C L)] in
/-- Two labelled states that differ on the middle surface compose to zero. -/
theorem stateTerm_comp_eq_zero {x : LabelledState k C L} {y : LabelledState k C L'}
    (h : ¬(x.1 ∘ W.targetEdge = y.1 ∘ W'.sourceEdge ∧
      ∀ t, (W.targetState k x t).val = (W'.sourceState k y t).val)) :
    W'.stateTerm k Y y ∘ₗ W.stateTerm k Y x = 0 := by
  show S''.stateInsert k Y _ _ ∘ₗ discTransport k _ ∘ₗ
    (S'.stateExtract k Y (y.1 ∘ W'.sourceEdge) (W'.sourceState k y) ∘ₗ
      S'.stateInsert k Y (x.1 ∘ W.targetEdge) (W.targetState k x)) ∘ₗ
    discTransport k _ ∘ₗ S.stateExtract k Y _ _ = 0
  rw [S'.stateExtract_comp_stateInsert_eq_zero k Y h]
  simp

end RelativeComplex

end TuraevViro
