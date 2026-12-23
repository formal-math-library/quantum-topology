/-
The vertex of a triangle of a surface read from any of its sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipStates
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.Walk

/-!
# Triangles of a surface read from their sides

Turning a vertex by one side moves its first leg to the end.  So the vector of a state of a
triangle of a surface, read from any side, is the vertex of its corners in that order.

## Main results

* `turnList_three`, `turnList_four`: turning by one side in a face with three or four
  sides.
* `turnWalk_triangleStateVector`: the vector of a state read from a side.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open TuraevViro (label modelBasis modelDualBasis)
open ShortProofs.TuraevViroRelative (StateIndex stateRank)

section Step

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type t}

/-- Turning one leg of three. -/
theorem turnList_three (A : ι → C) {K K' : List ι} {a b c : ι} (e₁ : K = [a] ++ [b, c])
    (e₂ : K' = [b, c] ++ [a]) {X Y Z : C} (hX : X = A a) (hY : Y = A b) (hZ : Z = A c)
    (e : (X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C)) : C) = listObj A K)
    (e' : (Y ⊗ (Z ⊗ (X ⊗ 𝟙_ C)) : C) = listObj A K') (ψ : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C))) :
    turnList A [a] [b, c] e₁ e₂ (ψ ≫ eqToHom e) =
      (turnEquiv X _ ψ ≫ (α_ _ _ _).hom ≫ Y ◁ ((ρ_ Z).hom ▷ X ≫ Z ◁ (ρ_ X).inv)) ≫
        eqToHom e' := by
  subst e₁ e₂ hX hY hZ
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id, eqToHom_refl]
  have hψ : ψ ≫ (appIso A [a] [b, c]).hom = ψ ≫ ((ρ_ (A a)).inv ⊗ₘ 𝟙 (listObj A [b, c])) := by
    simp only [appIso_cons_hom, appIso_nil_hom, tensorHom_id]
    monoidal
  rw [hψ, turnEquiv_comp_tensorHom]
  simp only [appIso_cons_inv, appIso_nil_inv, id_tensorHom]
  monoidal

/-- Turning one leg of four. -/
theorem turnList_four (A : ι → C) {K K' : List ι} {a b c d : ι} (e₁ : K = [a] ++ [b, c, d])
    (e₂ : K' = [b, c, d] ++ [a]) {X Y Z W : C} (hX : X = A a) (hY : Y = A b) (hZ : Z = A c)
    (hW : W = A d) (e : (X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C))) : C) = listObj A K)
    (e' : (Y ⊗ (Z ⊗ (W ⊗ (X ⊗ 𝟙_ C))) : C) = listObj A K')
    (ψ : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C)))) :
    turnList A [a] [b, c, d] e₁ e₂ (ψ ≫ eqToHom e) =
      (turnEquiv X _ ψ ≫ (α_ _ _ _).hom ≫ Y ◁ ((α_ _ _ _).hom ≫
        Z ◁ ((ρ_ W).hom ▷ X ≫ W ◁ (ρ_ X).inv))) ≫ eqToHom e' := by
  subst e₁ e₂ hX hY hZ hW
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id, eqToHom_refl]
  have hψ : ψ ≫ (appIso A [a] [b, c, d]).hom =
      ψ ≫ ((ρ_ (A a)).inv ⊗ₘ 𝟙 (listObj A [b, c, d])) := by
    simp only [appIso_cons_hom, appIso_nil_hom, tensorHom_id]
    monoidal
  rw [hψ, turnEquiv_comp_tensorHom]
  simp only [appIso_cons_inv, appIso_nil_inv, id_tensorHom]
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Identifications of three legs compose. -/
theorem eqToHom_three {A B D A' B' D' W : C} (h₁ : A = A') (h₂ : B = B') (h₃ : D = D')
    (e : (A' ⊗ (B' ⊗ (D' ⊗ 𝟙_ C)) : C) = W) :
    (eqToHom h₁ ⊗ₘ (eqToHom h₂ ⊗ₘ (eqToHom h₃ ⊗ₘ 𝟙 _))) ≫ eqToHom e =
      eqToHom (by rw [h₁, h₂, h₃]; exact e) := by
  subst h₁ h₂ h₃
  simp

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- Turning to the next side turns the first leg. -/
theorem turnWalk_eq_turnList_singleton (A : D → C) {d d' : D} (h : M.face d = M.face d')
    (hd : (M.rot⁻¹ * M.flip) d = d') (hne : d' ≠ d) {rest : List D}
    (e₁ : walk M d = [d] ++ rest) (e₂ : walk M d' = rest ++ [d]) :
    turnWalk M A h = turnList A [d] rest e₁ e₂ := by
  have h1 : walkIndex M d d' = 1 := by
    classical
    rw [walkIndex, e₁]
    have hrest : rest.head? = some d' := by
      have := congrArg (fun l => l[1]?) e₁
      simp only [walk] at this
      rcases rest with _ | ⟨x, rest⟩
      · exfalso
        have hl : (walk M d).length = 1 := by rw [e₁]; rfl
        rw [walk, List.length_iterate] at hl
        exact hne (hd ▸ Function.minimalPeriod_eq_one_iff_isFixedPt.1 hl)
      · have hl : 1 < Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
          have := congrArg List.length e₁
          rw [walk, List.length_iterate] at this
          simp only [List.singleton_append, List.length_cons] at this
          omega
        simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at this
        rw [List.getElem?_eq_getElem (by simpa using hl), List.getElem_iterate,
          Function.iterate_one, hd] at this
        simpa using this.symm
    rcases rest with _ | ⟨x, rest⟩
    · simp at hrest
    · obtain rfl : x = d' := by simpa using hrest
      simp [hne.symm]
  refine turnList_congr A ?_ ?_ _ _ _ _
  · rw [h1]; rfl
  · have := (walk_eq_append h).symm.trans e₁
    rw [h1] at this ⊢
    simpa using this

/-- A face that the walk leaves after three steps has three sides. -/
theorem walk_eq_three {a b c : D} (ha : (M.rot⁻¹ * M.flip) a = b) (hb : (M.rot⁻¹ * M.flip) b = c)
    (hc : (M.rot⁻¹ * M.flip) c = a) (hne : b ≠ a) : walk M a = [a, b, c] := by
  have hca : c ≠ a := fun h => hne (by rw [← ha, ← h, hc, h])
  rw [walk_eq_iterate (n := 3) M (by norm_num) ?_ ?_]
  · show [a, (M.rot⁻¹ * M.flip) a, (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) a)] = _
    rw [ha, hb]
  · show (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) a)) = a
    rw [ha, hb, hc]
  · intro m hm hpos
    interval_cases m
    · show (M.rot⁻¹ * M.flip) a ≠ a
      rw [ha]
      exact hne
    · show (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) a) ≠ a
      rw [ha, hb]
      exact hca

end Step

section Triangle

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : TuraevViro.DiscClosure K P v) (l : K.OrdEdge → SimpleClass C)
  {V : Type*} [LinearOrder V] {f : V → Fin n} (hf : StrictMono f)
  (χ : V → V → SimpleClass C)
  (hχ : ∀ (e : K.OrdEdge) (x y : V), e.1 = (f x, f y) → l e = χ x y)
  (s : V → V → V → StateIndex k C)

include hf hχ in
omit [IsAlgClosed k] [IsFusion k C] in
/-- The colour of a dart between two corners. -/
theorem modelObj_eq_leg {x y : V} {d : K.Dart} (hd : d.1 = (f x, f y)) :
    (modelEdges k χ).obj y x = leg S.toMap S.orientation (fun e => (l e).out) d := by
  have h12 : d.1.1 = f x ∧ d.1.2 = f y := Prod.ext_iff.1 hd
  have hxy : x ≠ y := fun h => d.2.1 (by rw [h12.1, h12.2, h])
  rcases hxy.lt_or_gt with h | h
  · have he : d.edge.1 = (f x, f y) := by
      have hlt : d.1.1 < d.1.2 := by rw [h12.1, h12.2]; exact hf h
      rw [show d.edge = ⟨d.1, hlt, d.2.2⟩ from dif_pos hlt]
      exact hd
    rw [modelObj_of_gt k χ h, ← hχ d.edge x y he]
    simp [leg, TuraevViro.DiscClosure.toMap, TuraevViro.DiscClosure.orientation, h12.1, h12.2,
      not_lt.2 (hf h).le, signed]
  · have he : d.edge.1 = (f y, f x) := by
      have hlt : ¬d.1.1 < d.1.2 := by rw [h12.1, h12.2]; exact not_lt.2 (hf h).le
      rw [show d.edge = ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 hlt) d.2.1.symm, d.swap.2.2⟩ from
        dif_neg hlt]
      exact Prod.ext h12.2 h12.1
    rw [modelObj_of_lt k χ h, ← hχ d.edge y x he]
    simp [leg, TuraevViro.DiscClosure.toMap, TuraevViro.DiscClosure.orientation, h12.1, h12.2,
      hf h, signed]

include hχ in
/-- The vector of a state of a triangle is the vertex of its corners from the first side. -/
theorem triangleStateVector_eq_cornerVertex (t : K.OrdTriangle)
    (i : TuraevViro.DiscClosure.State k l t) {a b c : V} (hab : a < b) (hbc : b < c)
    (ht : t.1 = (f a, f b, f c)) (hs : s a b c = ⟨l t.edge0, l t.edge1, l t.edge2, i⟩)
    (hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) (e) :
    S.triangleStateVector k l t i =
      cornerVertex (modelEdges k χ) (hab.trans hbc).ne'
        (modelState k χ s c b a hbc.ne' (hab.trans hbc).ne' hab.ne') ≫ eqToHom e := by
  have h0 : l t.edge0 = χ b c := hχ _ b c (by simp [OrdTriangle.edge0, ht])
  have h1 : l t.edge1 = χ a c := hχ _ a c (by simp [OrdTriangle.edge1, ht])
  have h2 : l t.edge2 = χ a b := hχ _ a b (by simp [OrdTriangle.edge2, ht])
  rw [TuraevViro.DiscClosure.triangleStateVector, dif_pos hP]
  have key : ∀ (A B Cc : SimpleClass C) (i : Fin (stateRank k A B Cc)), A = χ b c → B = χ a c →
      Cc = χ a b → s a b c = ⟨A, B, Cc, i⟩ →
      ∀ {W : C} (e₁ : ((Cc.outᘁ : C) ⊗ ((A.outᘁ : C) ⊗ (B.out ⊗ 𝟙_ C)) : C) = W) e',
      (pivotalCoevaluation Cc.out ≫ (Cc.outᘁ : C) ◁ ((λ_ Cc.out).inv ≫
          pivotalCoevaluation A.out ▷ Cc.out ≫ (α_ (A.outᘁ : C) A.out Cc.out).hom ≫
          (A.outᘁ : C) ◁ modelDualBasis k (label k A) (label k B) (label k Cc) i ≫
          (A.outᘁ : C) ◁ (ρ_ B.out).inv)) ≫ eqToHom e₁ =
        cornerVertex (modelEdges k χ) (hab.trans hbc).ne'
          (modelState k χ s c b a hbc.ne' (hab.trans hbc).ne' hab.ne') ≫ eqToHom e' := by
    intro A B Cc i hA hB hC hi W e₁ e'
    subst hA hB hC e₁
    rw [cornerVertex_modelState_of_gt k χ s hab hbc i hi]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_three _ _ _ _))).symm
  exact key _ _ _ i h0 h1 h2 hs _ e

include hχ in
/-- The same for a negatively ordered triangle. -/
theorem triangleStateVector_eq_cornerVertex_of_notMem (t : K.OrdTriangle)
    (i : TuraevViro.DiscClosure.State k l t) {a b c : V} (hab : a < b) (hbc : b < c)
    (ht : t.1 = (f a, f b, f c)) (hs : s a b c = ⟨l t.edge0, l t.edge1, l t.edge2, i⟩)
    (hP : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) (e) :
    S.triangleStateVector k l t i =
      cornerVertex (modelEdges k χ) (hab.trans hbc).ne
        (modelState k χ s a b c hab.ne (hab.trans hbc).ne hbc.ne) ≫ eqToHom e := by
  have h0 : l t.edge0 = χ b c := hχ _ b c (by simp [OrdTriangle.edge0, ht])
  have h1 : l t.edge1 = χ a c := hχ _ a c (by simp [OrdTriangle.edge1, ht])
  have h2 : l t.edge2 = χ a b := hχ _ a b (by simp [OrdTriangle.edge2, ht])
  rw [TuraevViro.DiscClosure.triangleStateVector, dif_neg hP]
  have key : ∀ (A B Cc : SimpleClass C) (i : Fin (stateRank k A B Cc)), A = χ b c → B = χ a c →
      Cc = χ a b → s a b c = ⟨A, B, Cc, i⟩ →
      ∀ {W : C} (e₁ : (A.out ⊗ (Cc.out ⊗ ((B.outᘁ : C) ⊗ 𝟙_ C)) : C) = W) e',
      (η_ B.out (B.outᘁ : C) ≫
          modelBasis k (label k A) (label k B) (label k Cc) i ▷ (B.outᘁ : C) ≫
          (α_ A.out Cc.out (B.outᘁ : C)).hom ≫ A.out ◁ Cc.out ◁ (ρ_ (B.outᘁ : C)).inv) ≫
          eqToHom e₁ =
        cornerVertex (modelEdges k χ) (hab.trans hbc).ne
          (modelState k χ s a b c hab.ne (hab.trans hbc).ne hbc.ne) ≫ eqToHom e' := by
    intro A B Cc i hA hB hC hi W e₁ e'
    subst hA hB hC e₁
    rw [cornerVertex_modelState_of_lt k χ s hab hbc i hi]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_three _ _ _ _))).symm
  exact key _ _ _ i h0 h1 h2 hs _ e

include hf hχ in
/-- Turning the vertex of three corners to the next side. -/
theorem turnWalk_cornerVertex {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {d₀ d₁ d₂ : K.Dart} (h₀ : d₀.1 = (f x, f y)) (h₁ : d₁.1 = (f y, f z))
    (h₂ : d₂.1 = (f z, f x)) (s₀ : (S.rot⁻¹ * Dart.flip K) d₀ = d₁)
    (s₁ : (S.rot⁻¹ * Dart.flip K) d₁ = d₂) (s₂ : (S.rot⁻¹ * Dart.flip K) d₂ = d₀)
    (hface : S.toMap.face d₀ = S.toMap.face d₁) (e) (e') :
    turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) hface
        (cornerVertex (modelEdges k χ) hxz.symm
          (modelState k χ s z y x hyz.symm hxz.symm hxy.symm) ≫ eqToHom e) =
      cornerVertex (modelEdges k χ) hxy (modelState k χ s x z y hxz hxy hyz.symm) ≫
        eqToHom e' := by
  have hne : d₁ ≠ d₀ := fun h => hxy (hf.injective
    ((Prod.ext_iff.1 h₁).1.symm.trans ((congrArg (fun d : K.Dart => d.1.1) h).trans
      (Prod.ext_iff.1 h₀).1))).symm
  have hne' : d₂ ≠ d₁ := fun h => hyz (hf.injective
    ((Prod.ext_iff.1 h₂).1.symm.trans ((congrArg (fun d : K.Dart => d.1.1) h).trans
      (Prod.ext_iff.1 h₁).1))).symm
  have w₀ := walk_eq_three S.toMap s₀ s₁ s₂ hne
  have w₁ := walk_eq_three S.toMap s₁ s₂ s₀ hne'
  have hl₀ := modelObj_eq_leg k S l hf χ hχ h₀
  have hl₁ := modelObj_eq_leg k S l hf χ hχ h₁
  have hl₂ := modelObj_eq_leg k S l hf χ hχ h₂
  have e₂ : (((modelEdges k χ).obj z y ⊗ ((modelEdges k χ).obj x z ⊗
      ((modelEdges k χ).obj y x ⊗ 𝟙_ C)))) =
      listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap d₁) := by
    rw [w₁, hl₀, hl₁, hl₂]
  rw [turnWalk_eq_turnList_singleton S.toMap _ hface s₀ hne (rest := [d₁, d₂]) w₀
      (by rw [w₁]; rfl),
    turnList_three _ _ _ hl₀ hl₁ hl₂ e e₂]
  exact congrArg (· ≫ eqToHom e') (turnEquiv_cornerVertex (isEquivariant_modelState k χ s)
    (hasPivotalTurns_modelEdges k χ) hyz.symm hxz.symm hxy.symm)

open Classical in
include hf hχ in
/-- **The vector of a state read from any side of its triangle** is the vertex of its corners in
that order. -/
theorem turnWalk_triangleStateVector (t : K.OrdTriangle)
    (i : TuraevViro.DiscClosure.State k l t) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {d : K.Dart} (hd : d.1 = (f x, f y)) (hd' : ((S.rot⁻¹ * Dart.flip K) d).1 = (f y, f z))
    (hface : S.face d = Sum.inl t)
    (hs : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      s a b c = ⟨l t.edge0, l t.edge1, l t.edge2, i⟩)
    (h : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face d) (e) :
    turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h
        (S.triangleStateVector k l t i) =
      cornerVertex (modelEdges k χ) hxz.symm
        (modelState k χ s z y x hyz.symm hxz.symm hxy.symm) ≫ eqToHom e := by
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  have hnext : ∀ m, (S.rot⁻¹ * Dart.flip K) (t.side b m) = t.side b (m + 1) := S.next_side t
  have hbase : S.base.1 (Sum.inl t) = t.side b 0 := rfl
  have hmem : d ∈ walk S.toMap (S.base.1 (Sum.inl t)) := (mem_walk_iff _ _ _).2 h.symm
  obtain ⟨m, rfl⟩ : ∃ m, t.side b m = d := by
    rw [S.walk_triangle t] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [hnext] at hd'
  -- the corners in increasing order
  obtain ⟨a, c, e₀, hac, hec, ht, hset, hside⟩ : ∃ a c e₀, a < c ∧ c < e₀ ∧
      t.1 = (f a, f c, f e₀) ∧ ({a, c, e₀} : Set V) = {x, y, z} ∧
      ((b = true ∧ (m = 0 ∧ x = a ∧ y = c ∧ z = e₀ ∨ m = 1 ∧ x = c ∧ y = e₀ ∧ z = a ∨
          m = 2 ∧ x = e₀ ∧ y = a ∧ z = c)) ∨
        (b = false ∧ (m = 0 ∧ x = e₀ ∧ y = c ∧ z = a ∨ m = 1 ∧ x = c ∧ y = a ∧ z = e₀ ∨
          m = 2 ∧ x = a ∧ y = e₀ ∧ z = c))) := by
    obtain ⟨⟨t₁, t₂, t₃⟩, h₁₂, h₂₃, hfa⟩ := t
    simp only at h₁₂ h₂₃
    rcases Bool.eq_false_or_eq_true b with hb' | hb' <;> simp only [hb'] at hd hd' <;>
      fin_cases m <;> obtain ⟨u₁, u₂⟩ := Prod.ext_iff.1 hd <;>
      obtain ⟨-, u₃⟩ := Prod.ext_iff.1 hd' <;>
      simp [OrdTriangle.side, Dart.swap] at u₁ u₂ u₃ <;> subst u₁ u₂ u₃
    · exact ⟨x, y, z, hf.lt_iff_lt.1 h₁₂, hf.lt_iff_lt.1 h₂₃, rfl, rfl, by simp [hb']⟩
    · exact ⟨z, x, y, hf.lt_iff_lt.1 h₁₂, hf.lt_iff_lt.1 h₂₃, rfl, by ext; simp; tauto,
        by simp [hb']⟩
    · exact ⟨y, z, x, hf.lt_iff_lt.1 h₁₂, hf.lt_iff_lt.1 h₂₃, rfl, by ext; simp; tauto,
        by simp [hb']⟩
    · exact ⟨z, y, x, hf.lt_iff_lt.1 h₁₂, hf.lt_iff_lt.1 h₂₃, rfl, by ext; simp; tauto,
        by simp [hb']⟩
    · exact ⟨y, x, z, hf.lt_iff_lt.1 h₁₂, hf.lt_iff_lt.1 h₂₃, rfl, by ext; simp; tauto,
        by simp [hb']⟩
    · exact ⟨x, z, y, hf.lt_iff_lt.1 h₁₂, hf.lt_iff_lt.1 h₂₃, rfl, by ext; simp; tauto,
        by simp [hb']⟩
  have hsort := hs a c e₀ hac hec hset
  have e0 : ∀ {p q r : V}, (t.side b 0).1 = (f p, f q) → (t.side b 1).1 = (f q, f r) →
      (t.side b 2).1 = (f r, f p) →
      ((modelEdges k χ).obj q p ⊗ ((modelEdges k χ).obj r q ⊗
        ((modelEdges k χ).obj p r ⊗ 𝟙_ C)) : C) =
        boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t) := by
    intro p q r h₀ h₁ h₂
    show _ = listObj _ _
    rw [S.walk_triangle t, modelObj_eq_leg k S l hf χ hχ h₀, modelObj_eq_leg k S l hf χ hχ h₁,
      modelObj_eq_leg k S l hf χ hχ h₂]
  have e1 : ∀ {p q r : V}, (t.side b 0).1 = (f p, f q) → (t.side b 1).1 = (f q, f r) →
      (t.side b 2).1 = (f r, f p) →
      ((modelEdges k χ).obj r q ⊗ ((modelEdges k χ).obj p r ⊗
        ((modelEdges k χ).obj q p ⊗ 𝟙_ C)) : C) =
        listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap (t.side b 1)) := by
    intro p q r h₀ h₁ h₂
    rw [walk_eq_three S.toMap (hnext 1) (hnext 2) (hnext 0) (fun hh => by
      have hrot := congrArg (fun d : K.Dart => d.1.1) hh
      have t12 : t.1.1 < t.1.2.1 := t.2.1
      have t23 : t.1.2.1 < t.1.2.2 := t.2.2.1
      rcases Bool.eq_false_or_eq_true b with hb' | hb' <;>
        simp [hb', OrdTriangle.side, Dart.swap] at hrot
      exacts [t23.ne hrot.symm, t12.ne hrot]),
      modelObj_eq_leg k S l hf χ hχ h₀, modelObj_eq_leg k S l hf χ hχ h₁,
      modelObj_eq_leg k S l hf χ hχ h₂]
    rfl
  have step : ∀ {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (v₀),
      (t.side b 0).1 = (f p, f q) → (t.side b 1).1 = (f q, f r) →
      (t.side b 2).1 = (f r, f p) →
      (S.triangleStateVector k l t i = cornerVertex (modelEdges k χ) hpr.symm
        (modelState k χ s r q p hqr.symm hpr.symm hpq.symm) ≫ eqToHom v₀) →
      ∀ (j : Fin 3) (h' : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face (t.side b j)),
        (j = 0 → ∀ e', turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h'
            (S.triangleStateVector k l t i) = cornerVertex (modelEdges k χ) hpr.symm
              (modelState k χ s r q p hqr.symm hpr.symm hpq.symm) ≫ eqToHom e') ∧
        (j = 1 → ∀ e', turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h'
            (S.triangleStateVector k l t i) = cornerVertex (modelEdges k χ) hpq
              (modelState k χ s p r q hpr hpq hqr.symm) ≫ eqToHom e') ∧
        (j = 2 → ∀ e', turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h'
            (S.triangleStateVector k l t i) = cornerVertex (modelEdges k χ) hqr
              (modelState k χ s q p r hpq.symm hqr hpr) ≫ eqToHom e') := by
    intro p q r hpq hpr hqr v₀ h₀ h₁ h₂ hv j h'
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl e'
    · exact (turnWalk_self (M := S.toMap) _ h' _).trans hv
    · rw [hv]
      exact turnWalk_cornerVertex k S l hf χ hχ s hpq hpr hqr h₀ h₁ h₂ (hnext 0) (hnext 1)
        (hnext 2) h' _ _
    · have h₀₁ : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face (t.side b 1) := by
        rw [hbase]
        exact (S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact hnext 0⟩
      have h₁₂ : S.toMap.face (t.side b 1) = S.toMap.face (t.side b 2) := h₀₁.symm.trans h'
      rw [← turnWalk_trans (M := S.toMap) _ h₀₁ h₁₂, hv]
      refine (congrArg (turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h₁₂)
        (turnWalk_cornerVertex k S l hf χ hχ s hpq hpr hqr h₀ h₁ h₂ (hnext 0) (hnext 1) (hnext 2)
          h₀₁ _ (e1 h₀ h₁ h₂))).trans ?_
      exact turnWalk_cornerVertex k S l hf χ hχ s hqr hpq.symm hpr.symm h₁ h₂ h₀ (hnext 1)
        (hnext 2) (hnext 0) h₁₂ _ _
  rcases hside with ⟨hb', hm⟩ | ⟨hb', hm⟩
  · have hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P := of_decide_eq_true (hb.symm.trans hb')
    have hside : (t.side b 0).1 = (f a, f c) ∧ (t.side b 1).1 = (f c, f e₀) ∧
        (t.side b 2).1 = (f e₀, f a) := by simp [hb', OrdTriangle.side, Dart.swap, ht]
    have key := step hac.ne (hac.trans hec).ne hec.ne _ hside.1 hside.2.1 hside.2.2
      (triangleStateVector_eq_cornerVertex k S l χ hχ s t i hac hec ht hsort hP
        (e0 hside.1 hside.2.1 hside.2.2)) m h
    rcases hm with ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩
    exacts [key.1 hm e, key.2.1 hm e, key.2.2 hm e]
  · have hP : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P := of_decide_eq_false (hb.symm.trans hb')
    have hside : (t.side b 0).1 = (f e₀, f c) ∧ (t.side b 1).1 = (f c, f a) ∧
        (t.side b 2).1 = (f a, f e₀) := by simp [hb', OrdTriangle.side, Dart.swap, ht]
    have key := step hec.ne' (hac.trans hec).ne' hac.ne' _ hside.1 hside.2.1 hside.2.2
      (triangleStateVector_eq_cornerVertex_of_notMem k S l χ hχ s t i hac hec ht hsort hP
        (e0 hside.1 hside.2.1 hside.2.2)) m h
    rcases hm with ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩
    exacts [key.1 hm e, key.2.1 hm e, key.2.2 hm e]

end Triangle

end ShortProofs.TuraevViroExtended
