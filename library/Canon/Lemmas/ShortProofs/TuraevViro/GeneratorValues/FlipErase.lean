/-
The states of a triangulated surface with an edge erased.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Transfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTriangle
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingFlip

/-!
# A triangulated surface with the edge between two triangles erased

The states of a triangulated surface are read from the sides that an erasure of an edge asks
for, and the two vertices at the edge are contracted.  The quadrilateral gets the contraction of
the vertices of the corners of its two triangles, and the other 2-cells keep their vertices.

## Main definitions

* `eraseCut`: the states of the surface as states of the surface with the edge erased.
* `cutVertex`: its vertices on the vector of a labelled state.

## Main results

* `eraseCut_insertAt`: its value.
* `cutVertex_of_quad`: the vertex of the quadrilateral.
* `turnWalk_triangleStateVector_eq`: two surfaces see one triangle alike.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open TuraevViro (DiscClosure)
open TuraevViro.Excision (rebaseState rebaseState_tprod discWordTurn eraseEdgeState
  eraseEdgeState_tprod discEraseVertex discWord_of_eq_none discHollow insertAt)
open TuraevViro.RelativeComplex (LabelledState)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [PivotalCategoryB C] [RightRigidCategory C] in
/-- Two vertices with three legs contracted along their first ones. -/
theorem contract_three_three {J : Type t} (A : J → C) {a b : J} {L₁ L₂ : List J} {p r p' r' : J}
    (e₁ : L₁ = [p, r]) (e₂ : L₂ = [p', r']) {U V P R P' R' : C} (hU : U = A a) (hV : V = A b)
    (hP : P = A p) (hR : R = A r) (hP' : P' = A p') (hR' : R' = A r')
    (v : 𝟙_ C ⟶ U ⊗ (P ⊗ (R ⊗ 𝟙_ C))) (w : 𝟙_ C ⟶ V ⊗ (P' ⊗ (R' ⊗ 𝟙_ C)))
    (ev : V ⊗ U ⟶ 𝟙_ C) (ev' : A b ⊗ A a ⟶ 𝟙_ C)
    (hev : eqToHom (by rw [hV, hU]) ≫ ev' = ev)
    (e : U ⊗ (P ⊗ (R ⊗ 𝟙_ C)) = A a ⊗ listObj A L₁)
    (e' : V ⊗ (P' ⊗ (R' ⊗ 𝟙_ C)) = A b ⊗ listObj A L₂)
    (eq : P ⊗ (R ⊗ (P' ⊗ (R' ⊗ 𝟙_ C))) = listObj A (L₁ ++ L₂)) :
    (w ≫ eqToHom e') ≫ contractLeg ev' (v ≫ eqToHom e) ▷ listObj A L₂ ≫
        (appIso A L₁ L₂).inv =
      (w ≫ contractLeg ev v ▷ (P' ⊗ (R' ⊗ 𝟙_ C)) ≫ (α_ _ _ _).hom ≫
        P ◁ (ρ_ _).hom ▷ _) ≫ eqToHom eq := by
  subst e₁ e₂ hU hV hP hR hP' hR' hev
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, appIso_cons_inv, appIso_nil_inv]
  monoidal

end Lists

section Congr

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- Equal labellings with corresponding vertices give one state. -/
theorem discLabelIncl_tprod_congr {l l' : E → SimpleClass C} (h : l = l')
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
    (ψ' : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l' e).out) f))
    (hψ : ∀ f, ψ f ≫ eqToHom (by rw [h]) = ψ' f) :
    discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ) =
      discLabelIncl k M o base Y l' (PiTensorProduct.tprod k ψ') := by
  subst h
  rw [show ψ = ψ' from funext fun f => by simpa using hψ f]

end Congr

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v)

section Cycle

/-- The sides of a triangle of a surface. -/
theorem triangle_cycle {t : K.OrdTriangle} {d : K.Dart} (h : S.face d = Sum.inl t) :
    walk S.toMap d = [d, (S.rot⁻¹ * Dart.flip K) d,
        (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d)] ∧
      ((S.rot⁻¹ * Dart.flip K) d).1.1 = d.1.2 ∧
      ((S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d)).1 =
        (((S.rot⁻¹ * Dart.flip K) d).1.2, d.1.1) ∧
      d.1.1 ≠ ((S.rot⁻¹ * Dart.flip K) d).1.2 ∧
      ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n)) =
        {t.1.1, t.1.2.1, t.1.2.2} := by
  classical
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  have hnext : ∀ m, (S.rot⁻¹ * Dart.flip K) (t.side b m) = t.side b (m + 1) := S.next_side t
  obtain ⟨m, rfl⟩ : ∃ m, t.side b m = d := by
    have hmem : d ∈ walk S.toMap (S.base.1 (Sum.inl t)) :=
      (mem_walk_iff _ _ _).2 (h.trans (S.face_side t).symm)
    rw [S.walk_triangle t] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have h₁₂ : t.1.1 < t.1.2.1 := t.2.1
  have h₂₃ : t.1.2.1 < t.1.2.2 := t.2.2.1
  -- the sides by their ends
  obtain ⟨x, y, z, hxy, hxz, hset, g₀, g₁, g₂⟩ : ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧
      ({x, y, z} : Finset (Fin n)) = {t.1.1, t.1.2.1, t.1.2.2} ∧
      (t.side b 0).1 = (x, y) ∧ (t.side b 1).1 = (y, z) ∧ (t.side b 2).1 = (z, x) := by
    cases b
    · exact ⟨t.1.2.2, t.1.2.1, t.1.1, h₂₃.ne', (h₁₂.trans h₂₃).ne', by ext; simp; tauto,
        rfl, rfl, rfl⟩
    · exact ⟨t.1.1, t.1.2.1, t.1.2.2, h₁₂.ne, (h₁₂.trans h₂₃).ne, rfl, rfl, rfl, rfl⟩
  have hyz : y ≠ z := fun h => (t.side b 1).2.1 (by rw [g₁]; exact h)
  -- from the side `m`
  obtain ⟨x', y', z', hxy', hxz', hset', k₀, k₁, k₂⟩ : ∃ x' y' z' : Fin n, x' ≠ y' ∧ x' ≠ z' ∧
      ({x', y', z'} : Finset (Fin n)) = {t.1.1, t.1.2.1, t.1.2.2} ∧
      (t.side b m).1 = (x', y') ∧ (t.side b (m + 1)).1 = (y', z') ∧
      (t.side b (m + 1 + 1)).1 = (z', x') := by
    fin_cases m
    · exact ⟨x, y, z, hxy, hxz, hset, g₀, g₁, g₂⟩
    · exact ⟨y, z, x, hyz, hxy.symm, hset ▸ by ext; simp; tauto, g₁, g₂, g₀⟩
    · exact ⟨z, x, y, hxz.symm, hyz.symm, hset ▸ by ext; simp; tauto, g₂, g₀, g₁⟩
  have hne : t.side b (m + 1) ≠ t.side b m := fun he =>
    hxy' ((congrArg Prod.fst k₀).symm.trans
      ((congrArg (fun d : K.Dart => d.1.1) he).symm.trans (congrArg Prod.fst k₁)))
  rw [hnext, hnext]
  refine ⟨walk_eq_three S.toMap (hnext m) (hnext _) ?_ hne, ?_, ?_, ?_, ?_⟩
  · refine (hnext _).trans ?_
    rw [add_assoc, add_assoc, show (1 : Fin 3) + (1 + 1) = 0 from rfl, add_zero]
  · rw [k₀, k₁]
  · rw [k₂, k₁, k₀]
  · rw [k₀, k₁]
    exact hxz'
  · rw [k₀, k₁]
    exact hset'

end Cycle

section Ext

variable (Y : ι → Center C) {N : Type*} [AddCommGroup N] [Module k N]

/-- Linear maps that agree on the vectors of all labelled states are equal. -/
theorem hom_ext_insertAt {F G : S.space k Y →ₗ[k] N}
    (h : ∀ x : LabelledState k C K, F ∘ₗ insertAt k S Y x = G ∘ₗ insertAt k S Y x) : F = G := by
  classical
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base (S.colours Y) fun l y => ?_
  have : Finite (∀ t : K.OrdTriangle, DiscClosure.State k l t) :=
    have : Finite K.OrdTriangle := Subtype.finite
    inferInstance
  let _ : Fintype (∀ t : K.OrdTriangle, DiscClosure.State k l t) := Fintype.ofFinite _
  have hy := LinearMap.congr_fun
    (TuraevViro.Excision.sum_labelledInsert_labelledExtract k S Y l) y
  replace hy := (LinearMap.sum_apply _ _ _).symm.trans hy
  refine (congrArg (fun y => F (discLabelIncl k _ _ _ _ l y)) hy).symm.trans
    (Eq.trans ?_ (congrArg (fun y => G (discLabelIncl k _ _ _ _ l y)) hy))
  refine ((congrArg F (map_sum _ _ _)).trans (map_sum _ _ _)).trans
    (Eq.trans ?_ ((congrArg G (map_sum _ _ _)).trans (map_sum _ _ _)).symm)
  exact Finset.sum_congr rfl fun σ _ => LinearMap.congr_fun (h ⟨l, σ⟩) _

end Ext

section Compare

variable {n' mM : ℕ} {ι' : Type} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} (S' : DiscClosure K' P' v')

/-- Corresponding sides span triangles with the same corners. -/
theorem corners_eq_of_sides {q : Fin n → Fin mM} {q' : Fin n' → Fin mM} (hq : StrictMono q)
    (hq' : StrictMono q') {t : K.OrdTriangle} {t' : K'.OrdTriangle} {d : K.Dart} {d' : K'.Dart}
    (hf : S.face d = Sum.inl t) (hf' : S'.face d' = Sum.inl t')
    (hd : q d.1.1 = q' d'.1.1 ∧ q d.1.2 = q' d'.1.2)
    (hn : q ((S.rot⁻¹ * Dart.flip K) d).1.2 = q' ((S'.rot⁻¹ * Dart.flip K') d').1.2) :
    q t.1.1 = q' t'.1.1 ∧ q t.1.2.1 = q' t'.1.2.1 ∧ q t.1.2.2 = q' t'.1.2.2 := by
  classical
  obtain ⟨-, -, -, -, hset⟩ := triangle_cycle S hf
  obtain ⟨-, -, -, -, hset'⟩ := triangle_cycle S' hf'
  have hs : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)).image q =
      ({t'.1.1, t'.1.2.1, t'.1.2.2} : Finset (Fin n')).image q' := by
    rw [← hset, ← hset']
    simp only [Finset.image_insert, Finset.image_singleton, hd.1, hd.2, hn]
  simp only [Finset.image_insert, Finset.image_singleton] at hs
  have key : ∀ x y z x' y' z' : Fin mM, x < y → y < z → x' < y' → y' < z' →
      ({x, y, z} : Finset (Fin mM)) = {x', y', z'} → x = x' ∧ y = y' ∧ z = z' := by
    intro x y z x' y' z' hxy hyz hxy' hyz' he
    have m₁ := (Finset.ext_iff.1 he x).1 (by simp)
    have m₂ := (Finset.ext_iff.1 he y).1 (by simp)
    have m₃ := (Finset.ext_iff.1 he z).1 (by simp)
    have m₁' := (Finset.ext_iff.1 he x').2 (by simp)
    have m₃' := (Finset.ext_iff.1 he z').2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at m₁ m₂ m₃ m₁' m₃'
    have ex : x = x' := by clear m₂ m₃ m₃'; omega
    have ez : z = z' := by clear m₂ m₁ m₁'; omega
    refine ⟨ex, ?_, ez⟩
    clear m₁ m₃ m₁' m₃'
    omega
  exact key _ _ _ _ _ _ (hq t.2.1) (hq t.2.2.1) (hq' t'.2.1) (hq' t'.2.2.1) hs

/-- **Two surfaces see a triangle alike**: the vectors of one state read from corresponding sides
are equal. -/
theorem turnWalk_triangleStateVector_eq {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
    (hq : StrictMono q) (hq' : StrictMono q') (l : K.OrdEdge → SimpleClass C)
    (l' : K'.OrdEdge → SimpleClass C) (t : K.OrdTriangle) (t' : K'.OrdTriangle)
    (i : DiscClosure.State k l t) (i' : DiscClosure.State k l' t')
    (hi : stateIndex k l t i = stateIndex k l' t' i') {d : K.Dart} {d' : K'.Dart}
    (hf : S.face d = Sum.inl t) (hf' : S'.face d' = Sum.inl t')
    (hd : q d.1.1 = q' d'.1.1 ∧ q d.1.2 = q' d'.1.2)
    (hn : q ((S.rot⁻¹ * Dart.flip K) d).1.2 = q' ((S'.rot⁻¹ * Dart.flip K') d').1.2)
    (h : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face d)
    (h' : S'.toMap.face (S'.base.1 (Sum.inl t')) = S'.toMap.face d')
    (e : listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap d) =
      listObj (leg S'.toMap S'.orientation fun e => (l' e).out) (walk S'.toMap d')) :
    turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h
        (S.triangleStateVector k l t i) ≫ eqToHom e =
      turnWalk S'.toMap (leg S'.toMap S'.orientation fun e => (l' e).out) h'
        (S'.triangleStateVector k l' t' i') := by
  classical
  obtain ⟨hw, hn₁, -, hne, hset⟩ := triangle_cycle S hf
  obtain ⟨hw', hn₁', -, hne', -⟩ := triangle_cycle S' hf'
  have hT := corners_eq_of_sides S S' hq hq' hf hf' hd hn
  let f : Fin 3 → Fin n := ![t.1.1, t.1.2.1, t.1.2.2]
  let f' : Fin 3 → Fin n' := ![t'.1.1, t'.1.2.1, t'.1.2.2]
  have hf₀ : StrictMono f := Fin.strictMono_iff_lt_succ.2 fun j => by
    fin_cases j <;> simp [f, t.2.1, t.2.2.1]
  have hf₀' : StrictMono f' := Fin.strictMono_iff_lt_succ.2 fun j => by
    fin_cases j <;> simp [f', t'.2.1, t'.2.2.1]
  have hqf : ∀ x, q (f x) = q' (f' x) := fun x => by
    fin_cases x <;> simp [f, f', hT.1, hT.2.1, hT.2.2]
  have hlab : ∀ {A B D A' B' D' : SimpleClass C} {i : Fin _} {i' : Fin _},
      (⟨A, B, D, i⟩ : StateIndex k C) = ⟨A', B', D', i'⟩ → A = A' ∧ B = B' ∧ D = D' :=
    fun h => by cases h; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨l₀, l₁, l₂⟩ := hlab hi
  let χ : Fin 3 → Fin 3 → SimpleClass C := fun a b => ![l t.edge2, l t.edge1, l t.edge0] (a + b - 1)
  have sorted : ∀ a b : Fin 3, a < b → a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 := by decide
  have hχ : ∀ (e : K.OrdEdge) (a b : Fin 3), e.1 = (f a, f b) → l e = χ a b := fun e a b he => by
    rcases sorted a b (hf₀.lt_iff_lt.1 (by have := e.2.1; rwa [he] at this)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [congrArg l (Subtype.ext he), congrArg l (Subtype.ext he), congrArg l (Subtype.ext he)]
  have hχ' : ∀ (e : K'.OrdEdge) (a b : Fin 3), e.1 = (f' a, f' b) → l' e = χ a b :=
    fun e a b he => by
    rcases sorted a b (hf₀'.lt_iff_lt.1 (by have := e.2.1; rwa [he] at this)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(congrArg l' (Subtype.ext he)).trans l₂.symm,
      (congrArg l' (Subtype.ext he)).trans l₁.symm, (congrArg l' (Subtype.ext he)).trans l₀.symm]
  -- the corners of the sides
  have hin : ∀ u ∈ ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n)),
      ∃ a, f a = u := by
    rw [hset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro u (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨x, hx⟩ := hin d.1.1 (by simp)
  obtain ⟨y, hy⟩ := hin d.1.2 (by simp)
  obtain ⟨z, hz⟩ := hin ((S.rot⁻¹ * Dart.flip K) d).1.2 (by simp)
  have hxy : x ≠ y := fun h => d.2.1 (by rw [← hx, ← hy, h])
  have hxz : x ≠ z := fun h => hne (by rw [← hx, ← hz, h])
  have hyz : y ≠ z := fun h => ((S.rot⁻¹ * Dart.flip K) d).2.1 (by rw [hn₁, ← hy, ← hz, h])
  have hx' : f' x = d'.1.1 := hq'.injective (by rw [← hqf, hx, hd.1])
  have hy' : f' y = d'.1.2 := hq'.injective (by rw [← hqf, hy, hd.2])
  have hz' : f' z = ((S'.rot⁻¹ * Dart.flip K') d').1.2 := hq'.injective (by rw [← hqf, hz, hn])
  have hleg : ∀ {a b : Fin 3} {c : K.Dart}, c.1 = (f a, f b) →
      (modelEdges k χ).obj b a = leg S.toMap S.orientation (fun e => (l e).out) c :=
    fun h => modelObj_eq_leg k S l hf₀ χ hχ h
  have e₀ : ((modelEdges k χ).obj y x ⊗ ((modelEdges k χ).obj z y ⊗
      ((modelEdges k χ).obj x z ⊗ 𝟙_ C)) : C) =
      listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap d) := by
    obtain ⟨-, -, hn₂, -, -⟩ := triangle_cycle S hf
    rw [hw, hleg (Prod.ext hx.symm hy.symm), hleg (c := (S.rot⁻¹ * Dart.flip K) d)
      (Prod.ext (hn₁.trans hy.symm) hz.symm),
      hleg (c := (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d))
        (hn₂.trans (Prod.ext hz.symm hx.symm))]
  rw [turnWalk_triangleStateVector k S l hf₀ χ hχ (fun _ _ _ => stateIndex k l t i) t i hxy hxz
      hyz (Prod.ext hx.symm hy.symm) (Prod.ext (hn₁.trans hy.symm) hz.symm) hf
      (fun _ _ _ _ _ _ => rfl) h e₀,
    turnWalk_triangleStateVector k S' l' hf₀' χ hχ' (fun _ _ _ => stateIndex k l t i) t' i' hxy
      hxz hyz (Prod.ext hx'.symm hy'.symm) (Prod.ext (hn₁'.trans hy'.symm) hz'.symm) hf'
      (fun _ _ _ _ _ _ => hi) h' (e₀.trans e)]
  rw [Category.assoc, eqToHom_trans]

end Compare

variable (Y : ι → Center C)

/-- The vectors of the 2-cells of a labelled state and vertices in the discs. -/
def cellVector (z : LabelledState k C K) (a : ∀ j : ι, 𝟙_ C ⟶ S.discSides Y z.1 j) :
    ∀ f : K.OrdTriangle ⊕ ι, 𝟙_ C ⟶
      discWord (S.colours Y f) (boundaryWord S.toMap S.orientation S.base.1
        (fun e => (z.1 e).out) f)
  | Sum.inl t => S.triangleStateVector k z.1 t (z.2 t)
  | Sum.inr j => a j

/-- The vector of a labelled state on its 2-cells. -/
theorem insertAt_tprod (z : LabelledState k C K) (a : ∀ j : ι, 𝟙_ C ⟶ S.discSides Y z.1 j) :
    insertAt k S Y z (PiTensorProduct.tprod k a) =
      discLabelIncl k S.toMap S.orientation S.base (S.colours Y) z.1
        (PiTensorProduct.tprod k (cellVector k S Y z a)) := by
  refine congrArg (S.include_ k Y z.1) ?_
  refine (PiTensorProduct.tmulEquivDep_apply k
    (fun f => (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation S.base.1
      (fun e => (z.1 e).out) f))) (fun t => S.triangleStateVector k z.1 t (z.2 t)) a).trans ?_
  congr 1
  funext f
  cases f <;> rfl

section Erase

variable {D₀ V₀ E₀ F₀ : Type} [Finite D₀] {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {ι₀ : D₀ → K.Dart} {d : K.Dart} {o₀ : StringNet.Orientation M₀}
  {b₁ : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f}}
  {base₀ : F₀ → D₀} (hc : EraseCompatible S.toMap M₀ ι₀ d S.orientation o₀ b₁.1 base₀)
  (hb : ∀ j : ι, S.base.1 (Sum.inr j) = b₁.1 (Sum.inr j)) {Y₀ : F₀ → Option (Center C)}
  (hY₀ : ∀ f, S.colours Y f = Y₀ (hc.1.faceMap f))
  (hY : Y₀ (hc.1.faceMap (S.toMap.face d)) = none)

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
include hb in
/-- The discs keep their first sides. -/
theorem base_eq_of_colours_ne_none (f : K.OrdTriangle ⊕ ι) (hf : S.colours Y f ≠ none) :
    S.base.1 f = b₁.1 f := by
  rcases f with t | j
  · exact absurd rfl hf
  · exact hb j

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The states of a surface as states of the surface with an edge erased.** -/
def eraseCut : S.space k Y ≃ₗ[k]
    extendedStateSpace k C M₀ o₀ ⟨base₀, hc.2.2.2.2.1⟩ Y₀ :=
  (rebaseState k (base := S.base) (base' := b₁) S.orientation (S.colours Y)
    (base_eq_of_colours_ne_none S Y hb) r).trans
    ((colourCast k S.toMap S.orientation b₁ hY₀).trans (eraseEdgeState k hc Y₀ hY r))

/-- The vertices with the edge erased. -/
def cutVertex (z : LabelledState k C K) (a : ∀ j : ι, 𝟙_ C ⟶ S.discSides Y z.1 j) (f₀ : F₀) :
    𝟙_ C ⟶ discWord (Y₀ f₀)
      (boundaryWord M₀ o₀ base₀ (fun e => (z.1 (hc.1.edgeMap e)).out) f₀) :=
  discEraseVertex hc hY (fun b e => signed b (z.1 e).out)
    (legPairing S.orientation (fun e => (z.1 e).out) d)
    (fun f => discWordTurn (leg S.toMap S.orientation fun e => (z.1 e).out)
      ((S.base.2 f).trans (b₁.2 f).symm) (S.colours Y f) (base_eq_of_colours_ne_none S Y hb f)
      (cellVector k S Y z a f) ≫ eqToHom (by rw [hY₀ f])) f₀

/-- **The value on the vector of a labelled state.** -/
theorem eraseCut_insertAt (z : LabelledState k C K) (a : ∀ j : ι, 𝟙_ C ⟶ S.discSides Y z.1 j) :
    eraseCut k S Y hc hb hY₀ hY r (insertAt k S Y z (PiTensorProduct.tprod k a)) =
      r.1 (z.1 (S.toMap.edge d)) • discLabelIncl k M₀ o₀ ⟨base₀, hc.2.2.2.2.1⟩ Y₀
        (fun e => z.1 (hc.1.edgeMap e))
        (PiTensorProduct.tprod k (cutVertex k S Y hc hb hY₀ hY z a)) := by
  rw [insertAt_tprod, eraseCut, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    rebaseState_tprod, colourCast_tprod]
  exact eraseEdgeState_tprod k hc Y₀ hY r z.1 _

variable (z : LabelledState k C K) (a : ∀ j : ι, 𝟙_ C ⟶ S.discSides Y z.1 j)

/-- A kept triangle keeps its vertex. -/
theorem cutVertex_of_triangle {f₀ : F₀}
    (hx : ι₀ (base₀ f₀) ≠ (S.rot⁻¹ * Dart.flip K) d) {t : K.OrdTriangle}
    (hf : S.face (ι₀ (base₀ f₀)) = Sum.inl t)
    (h : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face (ι₀ (base₀ f₀))) :
    ∃ e, cutVertex k S Y hc hb hY₀ hY z a f₀ =
      turnWalk S.toMap (leg S.toMap S.orientation fun e => (z.1 e).out) h
        (S.triangleStateVector k z.1 t (z.2 t)) ≫ eqToHom e := by
  have hd : b₁.1 (Sum.inl t) = ι₀ (base₀ f₀) := hf ▸ hc.base_old f₀ hx
  have hYf : Y₀ f₀ = none := by
    rw [← hc.faceMap_face_base' f₀, ← hY₀]
    show S.colours Y (S.face _) = none
    rw [hf]
    rfl
  have e : listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap (ι₀ (base₀ f₀))) =
      discWord (Y₀ f₀)
        (boundaryWord M₀ o₀ base₀ (fun e => (z.1 (hc.1.edgeMap e)).out) f₀) := by
    rw [discWord_of_eq_none hYf]
    refine Eq.trans ?_ (hc.listObj_old (fun b e => signed b (z.1 e).out) f₀ hx).symm
    rw [show b₁.1 (S.toMap.face (ι₀ (base₀ f₀))) = ι₀ (base₀ f₀) from hc.base_old f₀ hx]
  refine ⟨e, ?_⟩
  unfold cutVertex discEraseVertex
  refine (dif_neg hx).trans ?_
  simp only [Category.assoc, eqToHom_trans]
  have key : ∀ {g : K.OrdTriangle ⊕ ι} (hg : g = Sum.inl t) {W : C}
      (p : S.colours Y g ≠ none → S.base.1 g = b₁.1 g)
      (e₁ : discWord (S.colours Y g)
        (listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap (b₁.1 g))) = W)
      {d' : K.Dart} (hd' : b₁.1 (Sum.inl t) = d')
      (h' : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face d')
      (e₂ : listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap d') = W),
      discWordTurn (leg S.toMap S.orientation fun e => (z.1 e).out)
          ((S.base.2 g).trans (b₁.2 g).symm) (S.colours Y g) p (cellVector k S Y z a g) ≫
          eqToHom e₁ =
        turnWalk S.toMap (leg S.toMap S.orientation fun e => (z.1 e).out) h'
          (S.triangleStateVector k z.1 t (z.2 t)) ≫ eqToHom e₂ := by
    intro g hg W p e₁ d' hd' h' e₂
    subst hg hd'
    rfl
  exact key hf _ _ hd h e

/-- A kept disc keeps its vertex. -/
theorem cutVertex_of_disc {f₀ : F₀} (hx : ι₀ (base₀ f₀) ≠ (S.rot⁻¹ * Dart.flip K) d) {j : ι}
    (hf : S.face (ι₀ (base₀ f₀)) = Sum.inr j) :
    ∃ e, cutVertex k S Y hc hb hY₀ hY z a f₀ = a j ≫ eqToHom e := by
  have hYf : Y₀ f₀ = some (Y j) := by
    rw [← hc.faceMap_face_base' f₀, ← hY₀]
    show S.colours Y (S.face _) = _
    rw [hf]
    rfl
  have e : S.discSides Y z.1 j = discWord (Y₀ f₀)
      (boundaryWord M₀ o₀ base₀ (fun e => (z.1 (hc.1.edgeMap e)).out) f₀) := by
    rw [hYf]
    refine congrArg (discWord (some (Y j))) (Eq.trans ?_
      (hc.listObj_old (fun b e => signed b (z.1 e).out) f₀ hx).symm)
    rw [show S.toMap.face (ι₀ (base₀ f₀)) = Sum.inr j from hf]
    exact congrArg (fun d => listObj _ (walk S.toMap d)) (hb j)
  refine ⟨e, ?_⟩
  unfold cutVertex discEraseVertex
  refine (dif_neg hx).trans ?_
  simp only [Category.assoc, eqToHom_trans]
  have key : ∀ {g : K.OrdTriangle ⊕ ι} (hg : g = Sum.inr j) {W : C}
      (p : S.colours Y g ≠ none → S.base.1 g = b₁.1 g)
      (e₁ : discWord (S.colours Y g)
        (listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap (b₁.1 g))) = W)
      (e₂ : S.discSides Y z.1 j = W),
      discWordTurn (leg S.toMap S.orientation fun e => (z.1 e).out)
          ((S.base.2 g).trans (b₁.2 g).symm) (S.colours Y g) p (cellVector k S Y z a g) ≫
          eqToHom e₁ = a j ≫ eqToHom e₂ := by
    intro g hg W p e₁ e₂
    subst hg
    show (a j ≫ eqToHom _) ≫ eqToHom e₁ = _
    exact (Category.assoc _ _ _).trans (congrArg (a j ≫ ·) (eqToHom_trans _ _))
  exact key hf _ _ e

variable {Vp : Type*} [LinearOrder Vp] {f : Vp → Fin n} (hf : StrictMono f)
  (χ : Vp → Vp → SimpleClass C)
  (hχ : ∀ (e : K.OrdEdge) (x y : Vp), e.1 = (f x, f y) → z.1 e = χ x y)

include hf hχ in
/-- The pairing of the legs of a dart between two corners. -/
theorem legPairing_eq_dual {x y : Vp} (hxy : x ≠ y) {c : K.Dart} (hc : c.1 = (f x, f y)) (e) :
    eqToHom e ≫ legPairing S.orientation (fun e => (z.1 e).out) c =
      ((modelEdges k χ).dual y x hxy.symm).ε := by
  have h12 : c.1.1 = f x ∧ c.1.2 = f y := Prod.ext_iff.1 hc
  rcases hxy.lt_or_gt with h | h
  · have he : c.edge.1 = (f x, f y) := by
      have hlt : c.1.1 < c.1.2 := by rw [h12.1, h12.2]; exact hf h
      rw [show c.edge = ⟨c.1, hlt, c.2.2⟩ from dif_pos hlt]
      exact hc
    have key : ∀ {A A' : C} (b : Bool) (Z : C) (hb' : b = false) (hZ : Z = (χ x y).out)
        (hA : ((χ x y).outᘁ : C) = A) (hA' : (χ x y).out = A') (e : A' ⊗ A = signed (!b) Z ⊗ _),
        eqToHom e ≫ signedPairing b Z =
          (((traceDualOfIso k (Iso.refl ((χ x y).outᘁ : C))).symm).ofEq hA hA').ε := by
      intro A A' b Z hb' hZ hA hA' e
      subst hb' hZ hA hA'
      simp [TraceDual.ofEq, TraceDual.symm, signedPairing, pivotalEvaluation]
      exact Category.id_comp _
    simp only [modelEdges, labelledEdges, dif_neg (lt_asymm h), legPairing]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))).trans ?_
    exact key _ _ (by simp [DiscClosure.orientation, h12.1, h12.2, (hf h).le])
      (congrArg (fun i : SimpleClass C => i.out) (hχ c.edge x y he)) _ _ _
  · have he : c.edge.1 = (f y, f x) := by
      have hlt : ¬c.1.1 < c.1.2 := by rw [h12.1, h12.2]; exact not_lt.2 (hf h).le
      rw [show c.edge = ⟨c.swap.1, lt_of_le_of_ne (not_lt.1 hlt) c.2.1.symm, c.swap.2.2⟩ from
        dif_neg hlt]
      exact Prod.ext h12.2 h12.1
    have key : ∀ {A A' : C} (b : Bool) (Z : C) (hb' : b = true) (hZ : Z = (χ y x).out)
        (hA : (χ y x).out = A) (hA' : ((χ y x).outᘁ : C) = A') (e : A' ⊗ A = signed (!b) Z ⊗ _),
        eqToHom e ≫ signedPairing b Z =
          ((traceDualOfIso k (Iso.refl ((χ y x).outᘁ : C))).ofEq hA hA').ε := by
      intro A A' b Z hb' hZ hA hA' e
      subst hb' hZ hA hA'
      simp [TraceDual.ofEq, signedPairing]
      exact Category.id_comp _
    simp only [modelEdges, labelledEdges, dif_pos h, legPairing]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))).trans ?_
    exact key _ _ (by simp [DiscClosure.orientation, h12.1, h12.2, hf h])
      (congrArg (fun i : SimpleClass C => i.out) (hχ c.edge y x he)) _ _ _

variable (s : Vp → Vp → Vp → StateIndex k C)
  (hs : ∀ (t : K.OrdTriangle) (a b c : Vp), t.1 = (f a, f b, f c) →
    s a b c = stateIndex k z.1 t (z.2 t))

include hf hχ hs in
/-- **The vertex of the quadrilateral**: the contraction of the vertices of the corners. -/
theorem cutVertex_of_quad {f₀ : F₀} (hx₀ : ι₀ (base₀ f₀) = (S.rot⁻¹ * Dart.flip K) d)
    {x y u w : Vp} (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hxw : x ≠ w) (hyw : y ≠ w)
    (hd : d.1 = (f x, f y)) (hdu : ((S.rot⁻¹ * Dart.flip K) d).1 = (f y, f u))
    (hdw : ((S.rot⁻¹ * Dart.flip K) (S.toMap.flip d)).1 = (f x, f w)) (e) :
    cutVertex k S Y hc hb hY₀ hY z a f₀ =
      (cornerVertex (modelEdges k χ) hyw.symm
          (modelState k χ s w x y hxw.symm hyw.symm hxy) ≫
        contractLeg ((modelEdges k χ).dual y x hxy.symm).ε
            (cornerVertex (modelEdges k χ) hxu.symm
              (modelState k χ s u y x hyu.symm hxu.symm hxy.symm)) ▷
          ((modelEdges k χ).obj w x ⊗ ((modelEdges k χ).obj y w ⊗ 𝟙_ C)) ≫
        (α_ _ _ _).hom ≫ (modelEdges k χ).obj u y ◁ (ρ_ _).hom ▷ _) ≫ eqToHom e := by
  have hnone : ∀ g : K.OrdTriangle ⊕ ι, S.colours Y g = none → ∃ t, g = Sum.inl t := by
    rintro (t | j) hg
    exacts [⟨t, rfl⟩, absurd hg (Option.some_ne_none _)]
  have hfd : Y₀ (hc.1.faceMap (S.toMap.face (S.toMap.flip d))) = none :=
    (congrArg Y₀ hc.faceMap_face_flip).trans hY
  obtain ⟨t, ht⟩ := hnone (S.face d) ((hY₀ _).trans hY)
  obtain ⟨t', ht'⟩ := hnone (S.face (S.toMap.flip d)) ((hY₀ _).trans hfd)
  have hd' : (S.toMap.flip d).1 = (f y, f x) := Prod.ext (Prod.ext_iff.1 hd).2 (Prod.ext_iff.1 hd).1
  -- the vertices at the edge
  have side : ∀ (c : K.Dart) (t : K.OrdTriangle) (ht : S.face c = Sum.inl t)
      (hbc : b₁.1 (S.toMap.face c) = c) (hnc : Y₀ (hc.1.faceMap (S.toMap.face c)) = none)
      {p q r : Vp} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (h₁ : c.1 = (f p, f q))
      (h₂ : ((S.rot⁻¹ * Dart.flip K) c).1 = (f q, f r)) (e₁) (e₂),
      discHollow (fun g => Y₀ (hc.1.faceMap g))
          (fun g => discWordTurn (leg S.toMap S.orientation fun e => (z.1 e).out)
            ((S.base.2 g).trans (b₁.2 g).symm) (S.colours Y g)
            (base_eq_of_colours_ne_none S Y hb g) (cellVector k S Y z a g) ≫
            eqToHom (by rw [hY₀ g])) (S.toMap.face c) ≫ eqToHom e₁ =
        cornerVertex (modelEdges k χ) hpr.symm
          (modelState k χ s r q p hqr.symm hpr.symm hpq.symm) ≫
          (eqToHom e₂ : _ ⟶ listObj (fun g => leg S.toMap S.orientation (fun e => (z.1 e).out) g)
            (c :: (walk S.toMap c).tail)) := by
    intro c t ht hbc hnc p q r hpq hpr hqr h₁ h₂ e₁ e₂
    simp only [discHollow, dif_pos hnc, Category.assoc, eqToHom_trans]
    obtain ⟨hwalk, -, h₃, -, hset⟩ := triangle_cycle S ht
    have hleg : ((modelEdges k χ).obj q p ⊗ ((modelEdges k χ).obj r q ⊗
        ((modelEdges k χ).obj p r ⊗ 𝟙_ C)) : C) =
        listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap c) := by
      rw [hwalk, modelObj_eq_leg k S z.1 hf χ hχ h₁, modelObj_eq_leg k S z.1 hf χ hχ h₂,
        modelObj_eq_leg k S z.1 hf χ hχ (d := (S.rot⁻¹ * Dart.flip K)
          ((S.rot⁻¹ * Dart.flip K) c)) (h₃.trans (Prod.ext (Prod.ext_iff.1 h₂).2
            (Prod.ext_iff.1 h₁).1))]
    have hst : ∀ a b c' : Vp, a < b → b < c' → ({a, b, c'} : Set Vp) = {p, q, r} →
        s a b c' = ⟨z.1 t.edge0, z.1 t.edge1, z.1 t.edge2, z.2 t⟩ := by
      intro a b c' hab hbc' he
      refine hs t a b c' ?_
      classical
      have hset' : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {f a, f b, f c'} := by
        rw [← hset, (Prod.ext_iff.1 h₁).1, (Prod.ext_iff.1 h₁).2, (Prod.ext_iff.1 h₂).2]
        refine Finset.coe_injective ?_
        simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_singleton] using (congrArg (f '' ·) he).symm
      have m₁ := (Finset.ext_iff.1 hset' t.1.1).1 (by simp)
      have m₂ := (Finset.ext_iff.1 hset' t.1.2.1).1 (by simp)
      have m₃ := (Finset.ext_iff.1 hset' t.1.2.2).1 (by simp)
      have u₁ : t.1.1 < t.1.2.1 := t.2.1
      have u₂ : t.1.2.1 < t.1.2.2 := t.2.2.1
      have v₁ := hf hab
      have v₂ := hf hbc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at m₁ m₂ m₃
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
    have key : ∀ {g : K.OrdTriangle ⊕ ι} (hg : g = Sum.inl t)
        (pf : S.colours Y g ≠ none → S.base.1 g = b₁.1 g)
        (hbg : b₁.1 g = c) (h' : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face c) {W : C}
        (e₃ : discWord (S.colours Y g)
          (listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap (b₁.1 g))) = W)
        (e₄ : listObj (leg S.toMap S.orientation fun e => (z.1 e).out) (walk S.toMap c) = W),
        discWordTurn (leg S.toMap S.orientation fun e => (z.1 e).out)
            ((S.base.2 g).trans (b₁.2 g).symm) (S.colours Y g) pf (cellVector k S Y z a g) ≫
            eqToHom e₃ =
          turnWalk S.toMap (leg S.toMap S.orientation fun e => (z.1 e).out) h'
            (S.triangleStateVector k z.1 t (z.2 t)) ≫
            eqToHom e₄ := by
      intro g hg pf hbg h' W e₃ e₄
      subst hg hbg
      rfl
    have h' : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face c :=
      (S.face_side t).trans ht.symm
    refine (key (g := S.toMap.face c) ht _ hbc h' _ (by rw [hwalk]; rfl)).trans ?_
    rw [turnWalk_triangleStateVector k S z.1 hf χ hχ s t (z.2 t) hpq hpr hqr h₁ h₂ ht hst h' hleg,
      Category.assoc, eqToHom_trans]
  obtain ⟨hwalk, hn₁, hn₂, -, -⟩ := triangle_cycle S ht
  obtain ⟨hwalk', hn₁', hn₂', -, -⟩ := triangle_cycle S ht'
  have hO := fun {p q : Vp} {c : K.Dart} (h : c.1 = (f p, f q)) =>
    modelObj_eq_leg k S z.1 hf χ hχ h
  unfold cutVertex discEraseVertex
  refine (dif_pos (show _ from hx₀)).trans ?_
  unfold eraseVertex
  rw [dif_pos (show ι₀ (base₀ f₀) = (S.toMap.rot⁻¹ * S.toMap.flip) d from hx₀)]
  simp only [castIso, eqToIso.hom, Category.assoc]
  have hA₂ := hO (c := (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d))
    (hn₂.trans (Prod.ext (Prod.ext_iff.1 hdu).2 (Prod.ext_iff.1 hd).1))
  have hA₂' := hO (c := (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) (S.toMap.flip d)))
    (hn₂'.trans (Prod.ext (Prod.ext_iff.1 hdw).2 (Prod.ext_iff.1 hd').1))
  rw [reassoc_of% side (S.toMap.flip d) t' ht' hc.2.2.2.1 hfd hxy.symm hyw hxw hd' hdw
      (congrArg (listObj _) hc.walk_face_flip)
      (by rw [hwalk', List.tail_cons, hO hd', hO hdw, hA₂']),
    side d t ht hc.2.2.1 hY hxy hxu hyu hd hdu (congrArg (listObj _) hc.walk_face)
      (by rw [hwalk, List.tail_cons, hO hd, hO hdu, hA₂])]
  have h := contract_three_three (leg S.toMap S.orientation fun e => (z.1 e).out) (a := d)
    (b := S.toMap.flip d) (congrArg List.tail hwalk) (congrArg List.tail hwalk') (hO hd) (hO hd')
    (hO hdu) hA₂ (hO hdw) hA₂'
    (cornerVertex (modelEdges k χ) hxu.symm
      (modelState k χ s u y x hyu.symm hxu.symm hxy.symm))
    (cornerVertex (modelEdges k χ) hyw.symm
      (modelState k χ s w x y hxw.symm hyw.symm hxy))
    ((modelEdges k χ).dual y x hxy.symm).ε (legPairing S.orientation (fun e => (z.1 e).out) d)
    (legPairing_eq_dual k S z hf χ hχ hxy hd _)
    (by rw [hwalk, List.tail_cons, hO hd, hO hdu, hA₂])
    (by rw [hwalk', List.tail_cons, hO hd', hO hdw, hA₂'])
    (by rw [hwalk, hwalk', List.tail_cons, List.tail_cons, hO hdu, hA₂, hO hdw, hA₂']; rfl)
  simp only [Category.assoc] at h
  rw [reassoc_of% h]
  simp only [eqToHom_trans]

end Erase

end ShortProofs.TuraevViroExtended
