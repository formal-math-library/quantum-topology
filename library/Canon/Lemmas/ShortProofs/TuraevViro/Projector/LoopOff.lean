/-
The entries of the operator of a loop off the vertex of the loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.PartSwap
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopEntries
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.MergeDress
import Canon.Lemmas.StringNet.VertexMoveFixed
import Canon.Lemmas.TensorCat.SimpleClassDecomposition

/-!
# The operator of a loop away from its vertex

When all colours of the loops but that at the vertex `q` are the unit object, the coordinates of
the operator of the loops vanish unless the labels of the edges and the states of the triangles
that do not contain `q` are kept; then only the edges and triangles at `q` contribute.

## Main definitions

* `ShortProofs.TuraevViroExtended.offLoopHom`, `offLoopInv`: the strand between two unit loops.

## Main results

* `ShortProofs.TuraevViroExtended.cornerVertex_offLoop`: a 2-cell with unit loops is unchanged.
* `ShortProofs.TuraevViroExtended.triangleEntry_offLoop`: its coordinate on a triangle.
* `ShortProofs.TuraevViroExtended.stateExtract_loopOperator_stateInsert_off`: the entries.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork StateSum

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (o : StringNet.Orientation M) (a : V → C) (X X' : E → C)

/-- Both loops at the ends of an edge are coloured by the unit and the two colours agree. -/
def IsOffLoop (e : E) : Prop :=
  a (M.vert (posDart M o e)) = 𝟙_ C ∧
    a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e))) = 𝟙_ C ∧ X e = X' e

open Classical in
/-- A strand between two unit loops as the strand itself, or zero. -/
def offLoopHom (e : E) : loopColour o a X e ⟶ X' e :=
  if h : IsOffLoop o a X X' e then
    eqToHom (show loopColour o a X e = ((unitDual C ⊗ X e) ⊗ 𝟙_ C) by
      rw [loopColour, h.1, h.2.1]) ≫ (unitLegIso C (X e)).inv ≫ eqToHom h.2.2
  else 0

open Classical in
/-- The strand itself as a strand between two unit loops, or zero. -/
def offLoopInv (e : E) : X' e ⟶ loopColour o a X e :=
  if h : IsOffLoop o a X X' e then
    eqToHom h.2.2.symm ≫ (unitLegIso C (X e)).hom ≫
      eqToHom (show ((unitDual C ⊗ X e) ⊗ 𝟙_ C) = loopColour o a X e by
        rw [loopColour, h.1, h.2.1])
  else 0

/-- The vertex of a 2-cell whose corners have unit loops is the vertex itself. -/
theorem cornerVertex_offLoop (base : F → D) (f : F)
    (ha : ∀ m, a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[m] (base f))) = 𝟙_ C)
    (hX : ∀ d ∈ walk M (base f), X (M.edge d) = X' (M.edge d))
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f)
    (hw : boundaryWord M o base X f = boundaryWord M o base X' f) :
    cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ ≫
        listMap (fun d => signedMap (o.1 d) (offLoopHom o a X X' (M.edge d))
          (offLoopInv o a X X' (M.edge d))) (walk M (base f)) =
      ψ ≫ eqToHom hw := by
  have hadj : ∀ {A B : C} (h : A = B), (eqToHom h)ᘁ = eqToHom (by rw [h]) := by
    rintro A B rfl
    exact rightAdjointMate_id
  have hneg : ∀ {T H : C} (hT : T = 𝟙_ C) (hH : H = 𝟙_ C) (Z : C),
      negConv T Z H = eqToHom (by rw [hT, hH]) ≫ negConv (𝟙_ C) Z (𝟙_ C) ≫
        eqToHom (by rw [hT, hH]) := by
    rintro T H rfl rfl Z
    simp
  -- one side
  have key : ∀ (d : D) (b : Bool) (hb : o.1 d = b), a (M.vert d) = 𝟙_ C →
      a (M.vert ((M.rot⁻¹ * M.flip) d)) = 𝟙_ C → X (M.edge d) = X' (M.edge d) →
      ∀ e e', loopConvAux o a X d b hb ≫ signedMap b (offLoopHom o a X X' (M.edge d))
          (offLoopInv o a X X' (M.edge d)) =
        eqToHom e ≫ (loopConvAux o (fun _ : V => 𝟙_ C) X d b hb ≫
          signedMap b (unitLegIso C (X (M.edge d))).inv (unitLegIso C (X (M.edge d))).hom) ≫
            eqToHom e' := by
    intro d b hb h1 h2 h3 e e'
    cases b with
    | true =>
      have hoff : IsOffLoop o a X X' (M.edge d) := by
        refine ⟨?_, ?_, h3⟩ <;> rw [posDart_edge_of_pos M o hb] <;> assumption
      simp only [loopConvAux, signedMap, offLoopHom, dif_pos hoff]
      exact chain_true _ _ _ _ _ _ _
    | false =>
      have hoff : IsOffLoop o a X X' (M.edge d) := by
        refine ⟨?_, ?_, h3⟩ <;> rw [posDart_edge_of_neg M o hb]
        exacts [(congrArg a (vert_flip_eq_vert_next M d)).trans h2,
          (congrArg a (vert_next_flip M d)).trans h1]
      simp only [loopConvAux]
      rw [hneg h1 h2]
      simp only [signedMap, offLoopInv, dif_pos hoff, comp_rightAdjointMate, hadj, Category.assoc]
      exact chain_false _ _ _ _ _ _ _ _ _ _
  have h0 : cornerVertex o base (fun _ : V => 𝟙_ C) (fun _ => η_ (𝟙_ C) (unitDual C)) X f ψ ≫
      listMap (fun d => signedMap (o.1 d) (unitLegIso C (X (M.edge d))).inv
        (unitLegIso C (X (M.edge d))).hom) (walk M (base f)) = ψ := by
    rw [cornerVertex_unit o base X f ψ]
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (ψ ≫ ·) ((listMap_comp _ _ _).symm.trans
      ((listMap_congr (g' := fun d => 𝟙 (leg M o X d)) fun d _ => ?_).trans (listMap_id _)))) ?_)
    swap
    · exact Category.comp_id ψ
    · show signedHom (o.1 d) _ ≫ signedMap (o.1 d) _ _ = 𝟙 (signed (o.1 d) _)
      generalize o.1 d = b
      cases b
      · exact (comp_rightAdjointMate).symm.trans (by rw [Iso.hom_inv_id, rightAdjointMate_id]; rfl)
      · exact (unitLegIso C _).hom_inv_id
  rw [cornerVertex] at h0
  replace h0 := (congrArg (_ ≫ ·) (listMap_comp _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans h0)
  dsimp only [cornerDress] at h0
  rw [eqToHom_refl, Category.id_comp] at h0
  rw [cornerVertex]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (listMap_comp _ _ _).symm).trans ?_)
  refine Eq.trans (dressWord_comp_listMap_eq_of_orbit
    (P₂ := fun _ => unitDual C) (S₂ := fun _ => 𝟙_ C)
    (A₂ := leg M o X) (B₂ := leg M o X) _ _ _ (fun _ => η_ (𝟙_ C) (unitDual C))
    _ (fun d => loopConv o (fun _ : V => 𝟙_ C) X d ≫ signedMap (o.1 d)
      (unitLegIso C (X (M.edge d))).inv (unitLegIso C (X (M.edge d))).hom) _ _ (base f) (fun m _ => rfl)
    (fun m _ => by rw [ha m]) (fun m _ => ?_) ?_ ?_ (Q₂ := 𝟙_ C) (ha 0) _
    (pivotalCoevaluation (𝟙_ C)) _
    (ε_ (𝟙_ C) (unitDual C)) _ ψ ?_ ?_
    (fun _ => Category.comp_id ψ) hw) (congrArg (· ≫ eqToHom hw) h0)
  · have h := ha (m + 1)
    rwa [Function.iterate_succ_apply'] at h
  · intro m _ h
    have hh := ha (m + 1)
    rw [Function.iterate_succ_apply'] at hh
    exact coevaluation_eqToHom hh h
  · intro m hm
    have hh := ha (m + 1)
    rw [Function.iterate_succ_apply'] at hh
    have h3 := hX _ (List.mem_iterate.2 ⟨m, hm, rfl⟩)
    refine ⟨by rw [ha m, hh], ?_, key _ _ rfl (ha m) hh h3 _ _⟩
    show signed _ _ = signed _ _
    rw [h3]
  · intro h
    exact pivotalCoevaluation_eqToHom (ha 0) h
  · intro h
    exact evaluation_eqToHom (ha 0) _ h
where
  chain_true {P Q A B R S : C} (g : A ⟶ B) (p : P = Q) (q : Q = A) (r : B = S) (e : P = R)
      (p' : R = A) (e' : B = S) :
      eqToHom p ≫ eqToHom q ≫ g ≫ eqToHom r = eqToHom e ≫ (eqToHom p' ≫ g) ≫ eqToHom e' := by
    subst p q r e
    simp
  chain_false {P R N' L A B S M' : C} (n : R ⟶ N') (g : A ⟶ B) (p : P = R) (q : N' = M')
      (r : M' = L) (s : L = A) (t : B = S) (e : P = R) (q' : N' = A) (e' : B = S) :
      ((eqToHom p ≫ n ≫ eqToHom q) ≫ eqToHom r) ≫ eqToHom s ≫ g ≫ eqToHom t =
        eqToHom e ≫ ((n ≫ eqToHom q') ≫ g) ≫ eqToHom e' := by
    subst p q r s t
    simp
  coevaluation_eqToHom {A B : C} (h : A = B) (h' : A ⊗ (Aᘁ : C) = B ⊗ (Bᘁ : C)) :
      η_ A (Aᘁ : C) ≫ eqToHom h' = η_ B (Bᘁ : C) := by
    subst h
    simp
  pivotalCoevaluation_eqToHom {A B : C} (h : A = B) (h' : (Aᘁ : C) ⊗ A = (Bᘁ : C) ⊗ B) :
      pivotalCoevaluation A ≫ eqToHom h' = pivotalCoevaluation B := by
    subst h
    simp
  evaluation_eqToHom {A B R : C} (h : A = B) (p : R = (Aᘁ : C) ⊗ A)
      (h' : R = (Bᘁ : C) ⊗ B) :
      eqToHom p ≫ ε_ A (Aᘁ : C) = eqToHom h' ≫ ε_ B (Bᘁ : C) := by
    subst h
    rfl

end General

open _root_.TuraevViro _root_.TuraevViro.Excision PreAbstractSimplicialComplex
open _root_.TuraevViro.DiscClosure (State triangleStateVector triangleCoordinates
  triangleCoordinates_triangleStateVector)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C) (a : Fin n → C)
  (l l' : K.OrdEdge → SimpleClass C)

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] in
/-- The loops at the two ends of an edge. -/
theorem colour_edge_ends (e : K.OrdEdge) {c : C} (h₁ : a e.1.1 = c) (h₂ : a e.1.2 = c) :
    a (S.toMap.vert (posDart S.toMap S.orientation e)) = c ∧
      a (S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) (posDart S.toMap S.orientation e))) = c := by
  let d : K.Dart := ⟨e.1, e.2.1.ne, e.2.2⟩
  have hd : S.orientation.1 d = false := decide_eq_false (not_lt.2 e.2.1.le)
  have he : S.toMap.edge d = e := by
    show Dart.edge d = e
    simp [Dart.edge, d, e.2.1]
    rfl
  have hp := posDart_edge_of_neg S.toMap S.orientation hd
  rw [he] at hp
  rw [hp]
  exact ⟨h₂, (congrArg a (vert_next_flip S.toMap d)).trans h₁⟩

omit [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- An edge with unit loops at both ends whose label is kept. -/
theorem isOffLoop_of_eq (e : K.OrdEdge) (h₁ : a e.1.1 = 𝟙_ C) (h₂ : a e.1.2 = 𝟙_ C)
    (h : l e = l' e) :
    IsOffLoop S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e :=
  ⟨(colour_edge_ends S a e h₁ h₂).1, (colour_edge_ends S a e h₁ h₂).2, congrArg _ h⟩

omit [IsSpherical C] in
/-- The one pair on an edge with unit loops whose label is kept. -/
theorem isDualPair_offLoop {e : K.OrdEdge}
    (h : IsOffLoop S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e) :
    IsDualPair (tracePairing (scalarTraceForm k)
        (loopColour S.orientation a (fun e => (l e).out) e) (l' e).out)
      (fun _ : Unit => offLoopHom S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e)
      (fun _ : Unit => (PivotalCategoryB.scalarDim k (l' e).out)⁻¹ •
        offLoopInv S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e) := by
  have h0 := isDualPair_conj_iso k (eqToIso (show loopColour S.orientation a (fun e => (l e).out) e
      = ((unitDual C ⊗ (l e).out) ⊗ 𝟙_ C) by rw [loopColour, h.1, h.2.1]) ≪≫
        (unitLegIso C (l e).out).symm ≪≫ eqToIso h.2.2) (Iso.refl (l' e).out)
    (isDualPair_id_smul_id k (l' e).out)
  simpa [offLoopHom, offLoopInv, h] using h0

open Classical in
/-- **A triangle with unit loops at its corners**: the same state. -/
theorem triangleEntry_offLoop (t : K.OrdTriangle)
    (ha : a t.1.1 = 𝟙_ C ∧ a t.1.2.1 = 𝟙_ C ∧ a t.1.2.2 = 𝟙_ C) (h₀ : l t.edge0 = l' t.edge0)
    (h₁ : l t.edge1 = l' t.edge1) (h₂ : l t.edge2 = l' t.edge2)
    (β : ∀ e, loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation a (fun e => (l e).out) e)
    (hβ : ∀ e, e = t.edge0 ∨ e = t.edge1 ∨ e = t.edge2 →
      β e = offLoopHom S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e ∧
        γ e = offLoopInv S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e)
    (i : State k l t) (j : State k l' t) :
    triangleEntry k S Y a l l' β γ t i j = if (i : ℕ) = j then 1 else 0 := by
  have hwalk := S.walk_triangle t
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  have hside : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inl t)), ∃ r, d = t.side b r := by
    rw [hwalk]
    simp
  have hedge : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inl t)),
      S.toMap.edge d = t.edge0 ∨ S.toMap.edge d = t.edge1 ∨ S.toMap.edge d = t.edge2 := by
    intro d hd
    obtain ⟨r, rfl⟩ := hside d hd
    have hxy : t.1.1 < t.1.2.1 := t.2.1
    have hyz : t.1.2.1 < t.1.2.2 := t.2.2.1
    have hxz : t.1.1 < t.1.2.2 := hxy.trans hyz
    cases b <;> fin_cases r <;>
      simp [DiscClosure.toMap, Dart.edge, OrdTriangle.side, Dart.swap, not_lt.2 hxy.le,
        not_lt.2 hyz.le, not_lt.2 hxz.le, hxy, hyz, hxz] <;>
      first | left; rfl | (right; left; rfl) | (right; right; rfl)
  have hiter : ∀ m, ∃ r, (⇑(S.toMap.rot⁻¹ * S.toMap.flip))^[m] (S.base.1 (Sum.inl t)) =
      t.side b r := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r + 1, by rw [Function.iterate_succ_apply', hr]; exact S.next_side t r⟩
  have hvert : ∀ m, a (S.toMap.vert ((⇑(S.toMap.rot⁻¹ * S.toMap.flip))^[m]
      (S.base.1 (Sum.inl t)))) = 𝟙_ C := by
    intro m
    obtain ⟨r, hr⟩ := hiter m
    rw [hr]
    cases b <;> fin_cases r
    exacts [ha.2.2, ha.2.1, ha.1, ha.1, ha.2.1, ha.2.2]
  have hX : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inl t)),
      (l (S.toMap.edge d)).out = (l' (S.toMap.edge d)).out := fun d hd => by
    rcases hedge d hd with h | h | h <;> rw [h]
    exacts [congrArg _ h₀, congrArg _ h₁, congrArg _ h₂]
  have hw : boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t) =
      boundaryWord S.toMap S.orientation S.base.1 (fun e => (l' e).out) (Sum.inl t) :=
    listObj_congr fun d hd => congrArg (signed _) (hX d hd)
  have key : dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a β γ (Sum.inl t)
      (S.triangleStateVector k l t i) = S.triangleStateVector k l' t (stateCast k h₀ h₁ h₂ i) := by
    rw [← triangleStateVector_congr k S S h₀ h₁ h₂ Iff.rfl (i' := stateCast k h₀ h₁ h₂ i) rfl hw,
      ← cornerVertex_offLoop S.orientation a _ _ S.base.1 (Sum.inl t) hvert hX _ hw,
      ← listMap_congr fun d hd => show signedMap (S.orientation.1 d) (β (S.toMap.edge d))
          (γ (S.toMap.edge d)) = _ by rw [(hβ _ (hedge d hd)).1, (hβ _ (hedge d hd)).2]]
    rfl
  rw [triangleEntry, key, triangleCoordinates_triangleStateVector, Pi.single_apply]
  exact if_congr (by rw [Fin.ext_iff, eq_comm]; rfl) rfl rfl

section Entries

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (q : Fin n) (ha : ∀ x, x ≠ q → a x = 𝟙_ C) (σ : ∀ t, State k l t) (τ : ∀ t, State k l' t)
  {κ : {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q} → Type*} [∀ e, Fintype (κ e)]
  (b : ∀ e, κ e → (loopColour S.orientation a (fun e => (l e).out) e.1 ⟶ (l' e.1).out))
  (b' : ∀ e, κ e → ((l' e.1).out ⟶ loopColour S.orientation a (fun e => (l e).out) e.1))

open Classical in
/-- Given morphisms on the edges at `q`, completed by the strands between unit loops. -/
def extendHom (s : ∀ e, κ e) (e : K.OrdEdge) :
    loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out :=
  if h : e.1.1 = q ∨ e.1.2 = q then b ⟨e, h⟩ (s ⟨e, h⟩)
  else offLoopHom S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e

open Classical in
/-- Given morphisms on the edges at `q`, completed by the strands between unit loops. -/
def extendInv (s : ∀ e, κ e) (e : K.OrdEdge) :
    (l' e).out ⟶ loopColour S.orientation a (fun e => (l e).out) e :=
  if h : e.1.1 = q ∨ e.1.2 = q then b' ⟨e, h⟩ (s ⟨e, h⟩)
  else offLoopInv S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e

include ha

open Classical in
/-- An edge off `q` with a changed label kills the entry. -/
theorem stateExtract_loopOperator_stateInsert_eq_zero [Fintype K.OrdTriangle] [Fintype K.OrdEdge]
    {e : K.OrdEdge} (he : ¬(e.1.1 = q ∨ e.1.2 = q)) (hne : l e ≠ l' e) :
    S.stateExtract k Y l' τ ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r a ∘ₗ
        S.stateInsert k Y l σ = 0 := by
  have hzero : ∀ f : loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out, f = 0 := by
    intro f
    have h := colour_edge_ends S a e (ha _ fun h => he (Or.inl h)) (ha _ fun h => he (Or.inr h))
    have hj : ((unitDual C ⊗ (l e).out) ⊗ 𝟙_ C) =
        loopColour S.orientation a (fun e => (l e).out) e := by rw [loopColour, h.1, h.2]
    have h0 : (unitLegIso C (l e).out).hom ≫ eqToHom hj ≫ f = 0 := hom_eq_zero_of_ne k hne _
    simpa using congrArg (fun g => eqToHom hj.symm ≫ (unitLegIso C (l e).out).inv ≫ g) h0
  have : Subsingleton (loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out) :=
    ⟨fun f g => (hzero f).trans (hzero g).symm⟩
  rw [stateExtract_loopOperator_stateInsert k S Y a l l' r σ τ
    (fun e => traceBasis k (loopColour S.orientation a (fun e => (l e).out) e) (l' e).out)
    (fun e => traceDualBasis k (loopColour S.orientation a (fun e => (l e).out) e) (l' e).out)
    fun e => isDualPair_traceBasis k _ _]
  have : IsEmpty (∀ e, Fin (Module.finrank k
      (loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out))) :=
    ⟨fun s => (Fin.cast Module.finrank_zero_of_subsingleton (s e)).elim0⟩
  exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => isEmptyElim s)

omit [IsSpherical C] in
open Classical in
/-- The pairs on the edges at `q`, completed to pairs on every edge. -/
theorem isDualPair_extend
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour S.orientation a (fun e => (l e).out) e.1) (l' e.1).out) (b e) (b' e))
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) → l e = l' e) (e : K.OrdEdge) :
    IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour S.orientation a (fun e => (l e).out) e) (l' e).out)
      (fun s : ∀ h : PLift (e.1.1 = q ∨ e.1.2 = q), κ ⟨e, h.down⟩ =>
        if h : e.1.1 = q ∨ e.1.2 = q then b ⟨e, h⟩ (s ⟨h⟩)
        else offLoopHom S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e)
      (fun s => (if e.1.1 = q ∨ e.1.2 = q then 1
          else (PivotalCategoryB.scalarDim k (l' e).out)⁻¹ : k) •
        if h : e.1.1 = q ∨ e.1.2 = q then b' ⟨e, h⟩ (s ⟨h⟩)
        else offLoopInv S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e) := by
  by_cases h : e.1.1 = q ∨ e.1.2 = q
  · let w : (∀ h : PLift (e.1.1 = q ∨ e.1.2 = q), κ ⟨e, h.down⟩) ≃ κ ⟨e, h⟩ :=
      { toFun := fun s => s ⟨h⟩, invFun := fun x _ => x
        left_inv := fun s => rfl, right_inv := fun x => rfl }
    simp only [dif_pos h, if_pos h, one_smul]
    exact ⟨fun x => (Equiv.sum_comp w
        (fun i => tracePairing (scalarTraceForm k) _ _ x (b' ⟨e, h⟩ i) • b ⟨e, h⟩ i)).trans
          ((hb ⟨e, h⟩).1 x),
      fun y => (Equiv.sum_comp w
        (fun i => tracePairing (scalarTraceForm k) _ _ (b ⟨e, h⟩ i) y • b' ⟨e, h⟩ i)).trans
          ((hb ⟨e, h⟩).2 y)⟩
  · have : IsEmpty (PLift (e.1.1 = q ∨ e.1.2 = q)) := ⟨fun x => h x.down⟩
    have h0 := isDualPair_offLoop k S a l l' (isOffLoop_of_eq S a l l' e
      (ha _ fun h' => h (Or.inl h')) (ha _ fun h' => h (Or.inr h')) (hl e h))
    simp only [dif_neg h, if_neg h]
    exact ⟨fun x => by simpa using h0.1 x, fun y => by simpa using h0.2 y⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] ha in
open Classical in
/-- The factors of the edges off `q` are one. -/
theorem prod_mul_prod_extend [Fintype K.OrdEdge]
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) → l e = l' e) :
    (∏ e, r.1 (l e) * r.1 (l' e)) * ((∏ _e : K.OrdEdge, (1 : k)) * ∏ e : K.OrdEdge,
        if e.1.1 = q ∨ e.1.2 = q then (1 : k) else (PivotalCategoryB.scalarDim k (l' e).out)⁻¹) =
      ∏ e : {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q}, r.1 (l e.1) * r.1 (l' e.1) := by
  have hr : ∀ i, r.1 i * r.1 i = PivotalCategoryB.scalarDim k i.out := fun i => by
    rw [← sq]
    exact sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  rw [Finset.prod_const_one, one_mul, ← Finset.prod_mul_distrib,
    ← Fintype.prod_subtype_mul_prod_subtype fun e : K.OrdEdge => e.1.1 = q ∨ e.1.2 = q]
  rw [Finset.prod_congr rfl fun (e : {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q}) _ => by
      rw [if_pos e.2, mul_one],
    Finset.prod_eq_one (s := Finset.univ)
      fun (e : {e : K.OrdEdge // ¬(e.1.1 = q ∨ e.1.2 = q)}) _ => ?_, mul_one]
  rw [if_neg e.2, hl e.1 e.2, hr,
    mul_inv_cancel₀ (scalarDim_ne_zero_of_simple k ‹_› _)]

open Classical in
/-- With all labels off `q` kept, only the pairs on the edges at `q` are summed over. -/
theorem stateExtract_loopOperator_stateInsert_of_eq [Fintype K.OrdTriangle] [Fintype K.OrdEdge]
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour S.orientation a (fun e => (l e).out) e.1) (l' e.1).out) (b e) (b' e))
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) → l e = l' e) :
    S.stateExtract k Y l' τ ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r a ∘ₗ
        S.stateInsert k Y l σ =
      (∏ e : {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q}, r.1 (l e.1) * r.1 (l' e.1)) •
        ∑ s : ∀ e, κ e, (∏ t, triangleEntry k S Y a l l' (extendHom S a l l' q b s)
            (extendInv S a l l' q b' s) t (σ t) (τ t)) •
          PiTensorProduct.map fun j => dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a
            (extendHom S a l l' q b s) (extendInv S a l l' q b' s) (Sum.inr j) := by
  let atq : K.OrdEdge → Prop := fun e => e.1.1 = q ∨ e.1.2 = q
  let κ' : K.OrdEdge → Type _ := fun e => ∀ h : PLift (atq e), κ ⟨e, h.down⟩
  let u : (∀ e : {e // atq e}, κ e) ≃ (∀ e, κ' e) :=
    { toFun := fun s e h => s ⟨e, h.down⟩, invFun := fun s e => s e.1 ⟨e.2⟩
      left_inv := fun s => rfl, right_inv := fun s => rfl }
  let B : ∀ e, κ' e → (loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out) :=
    fun e s => if h : atq e then b ⟨e, h⟩ (s ⟨h⟩)
      else offLoopHom S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e
  let B' : ∀ e, κ' e → ((l' e).out ⟶ loopColour S.orientation a (fun e => (l e).out) e) :=
    fun e s => if h : atq e then b' ⟨e, h⟩ (s ⟨h⟩)
      else offLoopInv S.orientation a (fun e => (l e).out) (fun e => (l' e).out) e
  let c : K.OrdEdge → k := fun e =>
    if atq e then 1 else (PivotalCategoryB.scalarDim k (l' e).out)⁻¹
  have hB := fun e => isDualPair_extend k S a l l' q ha b b' hb hl e
  have hscalar := prod_mul_prod_extend k l l' r q hl
  rw [stateExtract_loopOperator_stateInsert k S Y a l l' r σ τ B (fun e s => c e • B' e s) hB,
    ← Equiv.sum_comp u, ← hscalar, mul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← prod_triangleEntry_smul k S Y a l l' σ τ (fun _ => 1) c]
  simp only [one_smul]
  rfl

open Classical in
/-- **The entries of the operator of a loop**: they vanish unless everything off the vertex `q`
is kept; then they are a sum over the pairs on the edges at `q` of the entries at `q`. -/
theorem stateExtract_loopOperator_stateInsert_off [Fintype K.OrdTriangle] [Fintype K.OrdEdge]
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour S.orientation a (fun e => (l e).out) e.1) (l' e.1).out) (b e) (b' e)) :
    S.stateExtract k Y l' τ ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r a ∘ₗ
        S.stateInsert k Y l σ =
      if (∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) → l e = l' e) ∧
          ∀ t : K.OrdTriangle, ¬(t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q) → (σ t : ℕ) = τ t then
        (∏ e : {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q}, r.1 (l e.1) * r.1 (l' e.1)) •
          ∑ s : ∀ e, κ e,
            (∏ t : {t : K.OrdTriangle // t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q},
                triangleEntry k S Y a l l' (extendHom S a l l' q b s) (extendInv S a l l' q b' s)
                  t.1 (σ t.1) (τ t.1)) •
              PiTensorProduct.map fun j =>
                dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a
                  (extendHom S a l l' q b s) (extendInv S a l l' q b' s) (Sum.inr j)
      else 0 := by
  by_cases hl : ∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) → l e = l' e
  swap
  · rw [if_neg fun h => hl h.1]
    obtain ⟨e, he⟩ := not_forall.1 hl
    obtain ⟨he, hne⟩ := Classical.not_imp.1 he
    exact stateExtract_loopOperator_stateInsert_eq_zero k S Y a l l' r q ha σ τ he hne
  rw [stateExtract_loopOperator_stateInsert_of_eq k S Y a l l' r q ha σ τ b b' hb hl]
  have hoff : ∀ s t, ¬(t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q) →
      triangleEntry k S Y a l l' (extendHom S a l l' q b s) (extendInv S a l l' q b' s) t (σ t)
          (τ t) = if (σ t : ℕ) = τ t then 1 else 0 := by
    intro s t ht
    simp only [not_or] at ht
    have he : ∀ e, e = t.edge0 ∨ e = t.edge1 ∨ e = t.edge2 → ¬(e.1.1 = q ∨ e.1.2 = q) := by
      rintro e (rfl | rfl | rfl) <;> rintro (h | h)
      exacts [ht.2.1 h, ht.2.2 h, ht.1 h, ht.2.2 h, ht.1 h, ht.2.1 h]
    exact triangleEntry_offLoop k S Y a l l' t ⟨ha _ ht.1, ha _ ht.2.1, ha _ ht.2.2⟩
      (hl _ (he _ (Or.inl rfl))) (hl _ (he _ (Or.inr (Or.inl rfl))))
      (hl _ (he _ (Or.inr (Or.inr rfl)))) _ _
      (fun e h => ⟨dif_neg (he e h), dif_neg (he e h)⟩) _ _
  by_cases hσ : ∀ t : K.OrdTriangle, ¬(t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q) → (σ t : ℕ) = τ t
  · rw [if_pos ⟨hl, hσ⟩]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    have h1 : ∏ t : {t : K.OrdTriangle // ¬(t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q)},
        triangleEntry k S Y a l l' (extendHom S a l l' q b s) (extendInv S a l l' q b' s) t.1
          (σ t.1) (τ t.1) = 1 :=
      Finset.prod_eq_one fun t _ => by rw [hoff s t.1 t.2, if_pos (hσ t.1 t.2)]
    rw [← Fintype.prod_subtype_mul_prod_subtype
      (fun t : K.OrdTriangle => t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q), h1, mul_one]
  · rw [if_neg fun h => hσ h.2]
    obtain ⟨t, ht⟩ := not_forall.1 hσ
    obtain ⟨ht, hne⟩ := Classical.not_imp.1 ht
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hoff s t ht, if_neg hne]), zero_smul]

end Entries

end ShortProofs.TuraevViroExtended
