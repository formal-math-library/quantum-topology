/-
The vectors of the triangles of a surface under a renumbering of its vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTriangle
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberWeight

/-!
# Triangles under a relabelling

A relabelled triangle has its legs re-oriented and is read from another side.  With the chosen
isomorphisms on the edges that turn round, the vector of a state goes to the combination of the
vectors of the new states with the pairings of the two dual bases as coefficients.

## Main definitions

* `comapIso`: labelled edges pulled back along an increasing map.
* `flipIso`: the isomorphisms of the representatives on the edges of a relabelled surface.

## Main results

* `vertexImage_triangleStateVector`: the image of the vector of a state.
-/

universe w v u x y

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet TensorNetwork
open PreAbstractSimplicialComplex
open ShortProofs.TuraevViroRelative (StateIndex stateIndex stateRank sum_stateIndex)

namespace ShortProofs.TuraevViroExtended

section Generic

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {V : Type x} [LinearOrder V]
  {O : EdgeObjects tr V} {T U : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z}

/-- States for all orders that agree on increasing corners agree everywhere. -/
theorem eq_of_isEquivariant (hT : O.IsEquivariant T) (hU : O.IsEquivariant U)
    (h : ∀ a b c (hab : a < b) (hbc : b < c), T a b c hab.ne (hab.trans hbc).ne hbc.ne =
      U a b c hab.ne (hab.trans hbc).ne hbc.ne) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : T x y z hxy hxz hyz = U x y z hxy hxz hyz := by
  rcases hxy.lt_or_gt with a | a <;> rcases hyz.lt_or_gt with b | b <;>
    rcases hxz.lt_or_gt with c | c
  · exact h x y z a b
  · exact absurd (a.trans b) (lt_asymm c)
  · rw [← hT.last x y z hxy hxz hyz, ← hU.last x y z hxy hxz hyz, h x z y c b]
  · rw [← hT.last x y z hxy hxz hyz, ← hT.first x z y hxz hxy hyz.symm,
      ← hU.last x y z hxy hxz hyz, ← hU.first x z y hxz hxy hyz.symm, h z x y c a]
  · rw [← hT.first x y z hxy hxz hyz, ← hU.first x y z hxy hxz hyz, h y x z a c]
  · rw [← hT.first x y z hxy hxz hyz, ← hT.last y x z hxy.symm hyz hxz,
      ← hU.first x y z hxy hxz hyz, ← hU.last y x z hxy.symm hyz hxz, h y z x b c]
  · exact absurd (b.trans a) (lt_asymm c)
  · rw [← hT.first x y z hxy hxz hyz, ← hT.last y x z hxy.symm hyz hxz,
      ← hT.first y z x hyz hxy.symm hxz.symm, ← hU.first x y z hxy hxz hyz,
      ← hU.last y x z hxy.symm hyz hxz, ← hU.first y z x hyz hxy.symm hxz.symm, h z y x b a]

omit [LinearOrder V] in
/-- The vertex is linear in the vector of a state. -/
theorem cornerVertex_sum_smul [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*}
    [Fintype ι] {a b c : V} (hac : a ≠ c) (r : ι → k) (t : ι → O.TriState a b c)
    (s : O.TriState a b c) (hs : ∑ i, r i • (t i).1 = s.1) :
    cornerVertex O hac s = ∑ i, r i • cornerVertex O hac (t i) := by
  simp only [cornerVertex, ← hs, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]

end Generic

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Comap

variable {V : Type x} [LinearOrder V] {W : Type y} [LinearOrder W] (χ : W → W → SimpleClass C)
  {g : V → W} (hg : StrictMono g)

omit [IsAlgClosed k] [IsFusion k C] in
include hg in
/-- An increasing map keeps the objects of the labelled edges. -/
theorem comapObj_eq (a b : V) :
    (edgesComap (modelEdges k χ) hg.injective).obj a b =
      (modelEdges k fun a b => χ (g a) (g b)).obj a b := by
  show (modelEdges k χ).obj (g a) (g b) = _
  rcases lt_trichotomy a b with h | rfl | h
  · rw [modelObj_of_lt k _ (hg h), modelObj_of_lt k _ h]
  · simp [modelEdges, labelledEdges, edgeObject]
  · rw [modelObj_of_gt k _ (hg h), modelObj_of_gt k _ h]

/-- Labelled edges pulled back along an increasing map are labelled edges. -/
def comapIso : EdgeIso (edgesComap (modelEdges k χ) hg.injective)
    (modelEdges k fun a b => χ (g a) (g b)) where
  iso a b := eqToIso (comapObj_eq k χ hg a b)
  η_comp a b hab := by
    show ((modelEdges k χ).dual (g a) (g b) (hg.injective.ne hab)).η ≫ _ = _
    rcases hab.lt_or_gt with h | h
    · rw [η_modelEdges_lt k _ (hg h), η_modelEdges_lt k _ h]
      exact conj_eqToHom _ _ _ _ (g := 𝟙 _) (g' := 𝟙 _) (by simp)
        ((eqToHom_trans _ (comapObj_eq k χ hg a b)).trans (Category.id_comp _).symm)
        ((eqToHom_trans _ (comapObj_eq k χ hg b a)).trans (Category.id_comp _).symm)
    · rw [η_modelEdges_gt k _ (hg h), η_modelEdges_gt k _ h]
      exact conj_eqToHom _ _ _ _ (g := 𝟙 _) (g' := 𝟙 _) (by simp)
        ((eqToHom_trans _ (comapObj_eq k χ hg a b)).trans (Category.id_comp _).symm)
        ((eqToHom_trans _ (comapObj_eq k χ hg b a)).trans (Category.id_comp _).symm)

/-- It carries the states to the states. -/
theorem push_comapIso (i : StateIndex k C) (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (comapIso k χ hg).push (statesComap _ hg.injective (constState k χ i) a b c hab hac hbc) =
      constState k (fun a b => χ (g a) (g b)) i a b c hab hac hbc := by
  refine eq_of_isEquivariant ((comapIso k χ hg).isEquivariant_push
    (isEquivariant_statesComap _ hg.injective _ (isEquivariant_modelState k _ _)))
    (isEquivariant_modelState k _ _) (fun a b c hab hbc => ?_) a b c hab hac hbc
  simp only [EdgeIso.push, comapIso, statesComap, modelState, labelledState,
    EdgeObjects.toOrder_of_lt _ _ hab hbc, EdgeObjects.toOrder_of_lt _ _ (hg hab) (hg hbc),
    increasingState, eqToIso.hom, eqToIso.inv]
  have key : ∀ {j₀ j₁ j₂ : SimpleClass C} {A B D A' B' D' : C} (pA : A' = A) (pB : B' = B)
      (pD : D' = D) (qA : A' = j₀.out) (qB : B' = j₁.out) (qD : D' = j₂.out) (rA : A = j₀.out)
      (rB : B = j₁.out) (rD : D = j₂.out),
      ((eqToHom pB.symm ≫ (eqToHom qB ≫ stateVec k j₀ j₁ j₂ i ≫
          (eqToHom qA.symm ⊗ₘ eqToHom qD.symm)) ≫ (eqToHom pA ⊗ₘ eqToHom pD),
        (eqToHom pA.symm ⊗ₘ eqToHom pD.symm) ≫ ((eqToHom qA ⊗ₘ eqToHom qD) ≫
          stateCovec k j₀ j₁ j₂ i ≫ eqToHom qB.symm) ≫ eqToHom pB) :
        (B ⟶ A ⊗ D) × (A ⊗ D ⟶ B)) =
      (eqToHom rB ≫ stateVec k j₀ j₁ j₂ i ≫ (eqToHom rA.symm ⊗ₘ eqToHom rD.symm),
        (eqToHom rA ⊗ₘ eqToHom rD) ≫ stateCovec k j₀ j₁ j₂ i ≫ eqToHom rB.symm) := by
    intro j₀ j₁ j₂ A B D A' B' D' pA pB pD qA qB qD rA rB rD
    subst pA pB pD qA qB qD
    simp
  exact key (comapObj_eq k χ hg b c) (comapObj_eq k χ hg a c) (comapObj_eq k χ hg a b) _ _ _ _ _ _

end Comap

section Read

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : TuraevViro.DiscClosure K P v) (l : K.OrdEdge → SimpleClass C)
  {W : Type} [LinearOrder W] (χ : W → W → SimpleClass C) {g : Fin n → W} (hg : StrictMono g)
  (hl : ∀ e : K.OrdEdge, l e = χ (g e.1.1) (g e.1.2))

include hg hl in
omit [IsAlgClosed k] [IsFusion k C] in
/-- The colour of a dart in the complex. -/
theorem obj_eq_leg {a b : Fin n} {d : K.Dart} (hd : d.1 = (a, b)) :
    (modelEdges k χ).obj (g b) (g a) = leg S.toMap S.orientation (fun e => (l e).out) d :=
  (comapObj_eq k χ hg b a).trans (modelObj_eq_leg k S l strictMono_id _
    (fun e x y he => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      rw [hl e, h1, h2]
      rfl) hd)

include hg hl in
/-- **The vector of a state read from a side**, in the complex. -/
theorem turnWalk_triangleStateVector_comap (t : K.OrdTriangle)
    (i : TuraevViro.DiscClosure.State k l t) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {d : K.Dart} (hd : d.1 = (x, y))
    (hd' : ((S.rot⁻¹ * Dart.flip K) d).1 = (y, z)) (hface : S.face d = Sum.inl t)
    (h : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face d) (e) :
    turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h
        (S.triangleStateVector k l t i) =
      cornerVertex (modelEdges k χ) (hg.injective.ne hxz.symm)
        (constState k χ (stateIndex k l t i) (g z) (g y) (g x) (hg.injective.ne hyz.symm)
          (hg.injective.ne hxz.symm) (hg.injective.ne hxy.symm)) ≫ eqToHom e := by
  have hl' : ∀ (e : K.OrdEdge) (x y : Fin n), e.1 = (id x, id y) → l e = χ (g x) (g y) :=
    fun e x y he => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      rw [hl e, h1, h2]
      rfl
  have e' : ((modelEdges k fun a b => χ (g a) (g b)).obj y x ⊗
      ((modelEdges k fun a b => χ (g a) (g b)).obj z y ⊗
        ((modelEdges k fun a b => χ (g a) (g b)).obj x z ⊗ 𝟙_ C)) : C) =
      listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap d) := by
    rw [← e, ← comapObj_eq k χ hg, ← comapObj_eq k χ hg, ← comapObj_eq k χ hg]
    rfl
  rw [turnWalk_triangleStateVector k S l strictMono_id (fun a b => χ (g a) (g b)) hl'
    (fun _ _ _ => stateIndex k l t i) t i hxy hxz hyz hd hd' hface (fun _ _ _ _ _ _ => rfl) h e',
    show modelState k (fun a b => χ (g a) (g b)) (fun _ _ _ => stateIndex k l t i) z y x hyz.symm
      hxz.symm hxy.symm = _ from (push_comapIso k χ hg _ z y x hyz.symm hxz.symm hxy.symm).symm,
    EdgeIso.cornerVertex_push, cornerVertex_statesComap]
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (eqToHom_three (comapObj_eq k χ hg y x) (comapObj_eq k χ hg z y)
    (comapObj_eq k χ hg x z) e')

end Read

section Flip

variable {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)
  (l : E → SimpleClass C)

/-- The isomorphisms of the representatives: chosen where the orientations differ. -/
def flipIso (e : E) :
    reverseColour M o o' (fun e => (l e).out) e ≅ (reverseLabel k M o o' l e).out :=
  if h : agree M o o' e = true then _root_.TuraevViro.Excision.outIso k o o' l e
  else eqToIso (by rw [reverseColour, Bool.eq_false_iff.2 h]; rfl) ≪≫ (dualOutIso k (l e)).symm ≪≫
    eqToIso (congrArg SimpleClass.out
      (reverseLabel_of_agree_eq_false k M o o' l (Bool.eq_false_iff.2 h)).symm)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- An edge turned from against to along the order, undone. -/
theorem flip_down {t : Bool} (ht : (true == false) = t) (j j₀ : SimpleClass C) {W A : C}
    (g : cond t j.out (j.outᘁ : C) ≅ W) (p : cond t j.out (j.outᘁ : C) = (j.outᘁ : C))
    (q : (SimpleClass.dual k j).out = W)
    (hg : g = eqToIso p ≪≫ (dualOutIso k j).symm ≪≫ eqToIso q) (hj : j₀ = j)
    (a : A = ((SimpleClass.dual k j₀).outᘁ : C)) (c : j₀.out = j.out)
    (z : A = signed false W) :
    eqToHom a ≫ (dualOutIso' k j₀).hom ≫ eqToHom c ≫ (reverseLeg true false t ht j.out).hom ≫
        signedHom false g = eqToHom z := by
  obtain rfl : t = false := ht.symm
  subst hg hj q a
  show 𝟙 _ ≫ ((dualOutIso k j₀).invᘁ ≫ (PivotalCategoryB.pivotalIso j₀.out).inv) ≫ 𝟙 _ ≫
    (PivotalCategoryB.pivotalIso j₀.out).hom ≫
      ((eqToIso p ≪≫ (dualOutIso k j₀).symm ≪≫ Iso.refl _).invᘁ) = 𝟙 _
  simp [← comp_rightAdjointMate]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- An edge turned from along to against the order, undone. -/
theorem flip_up {t : Bool} (ht : (false == true) = t) (j j₀ : SimpleClass C) {W A : C}
    (g : cond t j.out (j.outᘁ : C) ≅ W) (p : cond t j.out (j.outᘁ : C) = (j.outᘁ : C))
    (q : (SimpleClass.dual k j).out = W)
    (hg : g = eqToIso p ≪≫ (dualOutIso k j).symm ≪≫ eqToIso q) (hj : j₀ = j)
    (a : A = (SimpleClass.dual k j₀).out) (c : (j₀.outᘁ : C) = (j.outᘁ : C))
    (z : A = signed true W) :
    eqToHom a ≫ (dualOutIso k j₀).hom ≫ eqToHom c ≫ (reverseLeg false true t ht j.out).hom ≫
        signedHom true g = eqToHom z := by
  obtain rfl : t = false := ht.symm
  subst hg hj q a
  show 𝟙 _ ≫ (dualOutIso k j₀).hom ≫ 𝟙 _ ≫ 𝟙 _ ≫
    (eqToIso p ≪≫ (dualOutIso k j₀).symm ≪≫ Iso.refl _).hom = 𝟙 _
  simp

end Flip

section Relabel

open _root_.TuraevViro _root_.TuraevViro.Excision
open ShortProofs.TuraevViroExtended.Pieces

variable {n n' m m' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {T : DiscClosure K P v}
  {T' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} (h : IsRelabelling T T' σ (Equiv.refl ι))
  {g : Fin n → Fin m} (hg : StrictMono g) {g' : Fin n' → Fin m'} (hg' : StrictMono g')
  (f : Fin m ≃ Fin m') (hσ : ∀ a, g' (σ a) = f (g a)) (χ : Fin m → Fin m → SimpleClass C)
  (l : K.OrdEdge → SimpleClass C) (hl : ∀ e : K.OrdEdge, l e = χ (g e.1.1) (g e.1.2))

include hg hg' hσ hl in
omit [IsAlgClosed k] in
/-- The isomorphism of a dart undoes its re-orientation. -/
theorem renumber_leg (d : K.Dart)
    (H : (modelEdges k χ).obj (g d.1.2) (g d.1.1) =
      leg T.toMap T.orientation (fun e => (l e).out) d)
    (H' : (renumberEdges k f χ).obj (g d.1.2) (g d.1.1) =
      leg T.toMap (h.cells.pullOrientation T'.orientation)
        (fun e => (reverseLabel k T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
          l e).out) d) :
    ((renumberIso k f χ).iso (g d.1.2) (g d.1.1)).hom ≫ eqToHom H ≫
        (reverseLegIso T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
          (fun e => (l e).out) d).hom ≫
        signedHom ((h.cells.pullOrientation T'.orientation).1 d)
          (flipIso k T.toMap T.orientation (h.cells.pullOrientation T'.orientation) l
            (T.toMap.edge d)) = eqToHom H' := by
  set o := T.orientation
  set o' := h.cells.pullOrientation T'.orientation
  have ho : o.1 d = decide (d.1.2 < d.1.1) := rfl
  have ho' : o'.1 d = decide (σ d.1.2 < σ d.1.1) := rfl
  have hf : ∀ a b, f (g a) < f (g b) ↔ σ a < σ b := fun a b => by
    rw [← hσ, ← hσ, hg'.lt_iff_lt]
  by_cases hagree : (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)
  · have hd : o.1 d = o'.1 d := by
      rw [ho, ho']
      exact decide_eq_decide.2 hagree
    have hA : agree T.toMap o o' (T.toMap.edge d) = true := by
      rw [← beq_eq_agree, hd]
      exact beq_self_eq_true _
    have hobj : (renumberEdges k f χ).obj (g d.1.2) (g d.1.1) =
        (modelEdges k χ).obj (g d.1.2) (g d.1.1) := by
      rcases d.2.1.lt_or_gt with hlt | hlt
      · exact renumberObj_gt_gt k (hg hlt) ((hf _ _).2 (lt_of_le_of_ne
          (not_lt.1 fun h' => lt_asymm hlt (hagree.2 h')) (σ.injective.ne d.2.1)))
      · exact renumberObj_lt_lt k (hg hlt) ((hf _ _).2 (hagree.1 hlt))
    have e1 : ((renumberIso k f χ).iso (g d.1.2) (g d.1.1)).hom = eqToHom hobj :=
      (congrArg Iso.hom (renumberObjIso_of_agree k
        (by rw [hg.lt_iff_lt, hf]; exact hagree) hobj)).trans rfl
    rw [e1, flipIso, dif_pos hA, leg_of_agree k o o' l hd (Excision.outIso k o o' l)
      (fun H => outIso_of_agree k o o' l hA H) ((H.symm.trans hobj.symm).trans H'),
      eqToHom_trans, eqToHom_trans]
  · have hd : o.1 d ≠ o'.1 d := by
      rw [ho, ho']
      exact fun h' => hagree (decide_eq_decide.1 h')
    have hA : agree T.toMap o o' (T.toMap.edge d) = false := by
      rw [← beq_eq_agree]
      exact beq_eq_false_iff_ne.2 hd
    rcases d.2.1.lt_or_gt with hlt | hlt
    · have h' : σ d.1.2 < σ d.1.1 := by
        by_contra h'
        exact hagree (iff_of_false (lt_asymm hlt) h')
      have hb : o.1 d = false := decide_eq_false (lt_asymm hlt)
      have hb' : o'.1 d = true := decide_eq_true h'
      have hj : χ (g d.1.1) (g d.1.2) = l (T.toMap.edge d) := by
        rw [hl, show T.toMap.edge d = ⟨d.1, hlt, d.2.2⟩ from dif_pos hlt]
      rw [show ((renumberIso k f χ).iso (g d.1.2) (g d.1.1)).hom = _ from
        congrArg Iso.hom (renumberObjIso_gt_lt k (hg hlt) ((hf _ _).2 h'))]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
      have key : ∀ (b b' t : Bool) (hb : b = false) (hb' : b' = true) (ht : (b == b') = t)
          (j : SimpleClass C) {W A : C} (g : cond t j.out (j.outᘁ : C) ≅ W)
          (p : cond t j.out (j.outᘁ : C) = (j.outᘁ : C)) (q : (SimpleClass.dual k j).out = W)
          (_ : g = eqToIso p ≪≫ (dualOutIso k j).symm ≪≫ eqToIso q) (j₀ : SimpleClass C)
          (_ : j₀ = j) (a : A = (SimpleClass.dual k j₀).out)
          (c : (j₀.outᘁ : C) = signed b j.out) (z : A = signed b' W),
          eqToHom a ≫ (dualOutIso k j₀).hom ≫ eqToHom c ≫ (reverseLeg b b' t ht j.out).hom ≫
            signedHom b' g = eqToHom z := by
        rintro b b' t rfl rfl ht j W A g p q hg j₀ hj a c z
        exact flip_up k ht j j₀ g p q hg hj a c z
      exact key _ _ _ hb hb' (beq_eq_agree _ _ _ d) _ _ (by rw [hA]; rfl)
        (congrArg SimpleClass.out (reverseLabel_of_agree_eq_false k T.toMap o o' l hA).symm)
        (dif_neg (Bool.eq_false_iff.1 hA)) _ hj _ _ _
    · have h' : σ d.1.1 < σ d.1.2 := by
        refine lt_of_le_of_ne (not_lt.1 fun h' => hagree (iff_of_true hlt h'))
          (σ.injective.ne d.2.1)
      have hb : o.1 d = true := decide_eq_true hlt
      have hb' : o'.1 d = false := decide_eq_false (lt_asymm h')
      have hj : χ (g d.1.2) (g d.1.1) = l (T.toMap.edge d) := by
        rw [hl, show T.toMap.edge d = ⟨d.swap.1, hlt, d.swap.2.2⟩ from dif_neg (lt_asymm hlt)]
        rfl
      rw [show ((renumberIso k f χ).iso (g d.1.2) (g d.1.1)).hom = _ from
        congrArg Iso.hom (renumberObjIso_lt_gt k (hg hlt) ((hf _ _).2 h'))]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
      have key : ∀ (b b' t : Bool) (hb : b = true) (hb' : b' = false) (ht : (b == b') = t)
          (j : SimpleClass C) {W A : C} (g : cond t j.out (j.outᘁ : C) ≅ W)
          (p : cond t j.out (j.outᘁ : C) = (j.outᘁ : C)) (q : (SimpleClass.dual k j).out = W)
          (_ : g = eqToIso p ≪≫ (dualOutIso k j).symm ≪≫ eqToIso q) (j₀ : SimpleClass C)
          (_ : j₀ = j) (a : A = ((SimpleClass.dual k j₀).outᘁ : C))
          (c : j₀.out = signed b j.out) (z : A = signed b' W),
          eqToHom a ≫ (dualOutIso' k j₀).hom ≫ eqToHom c ≫ (reverseLeg b b' t ht j.out).hom ≫
            signedHom b' g = eqToHom z := by
        rintro b b' t rfl rfl ht j W A g p q hg j₀ hj a c z
        exact flip_down k ht j j₀ g p q hg hj a c z
      exact key _ _ _ hb hb' (beq_eq_agree _ _ _ d) _ _ (by rw [hA]; rfl)
        (congrArg SimpleClass.out (reverseLabel_of_agree_eq_false k T.toMap o o' l hA).symm)
        (dif_neg (Bool.eq_false_iff.1 hA)) _ hj _ _ _

variable [Fintype (SimpleClass C)] {L : K'.OrdEdge → SimpleClass C}
  (hL : ∀ e, reverseLabel k T.toMap T.orientation (h.cells.pullOrientation T'.orientation) l e =
    L (h.cells.edge e))

open Classical in
include hg hg' hσ hl in
/-- **The image of the vector of a state** of a triangle. -/
theorem vertexImage_triangleStateVector (Y : ι → Center C)
    (hL' : ∀ e : K'.OrdEdge, L e = renumberLabels k f χ (g' e.1.1) (g' e.1.2))
    (t : K.OrdTriangle) (t' : K'.OrdTriangle) (ht' : h.cells.face (Sum.inl t) = Sum.inl t')
    (i : DiscClosure.State k l t) (e) :
    h.cells.vertexImage k (h.colours_face Y) (h.base_face Y) hL
        (flipIso k T.toMap T.orientation (h.cells.pullOrientation T'.orientation) l) (Sum.inl t)
        (T.triangleStateVector k l t i) =
      ∑ j : DiscClosure.State k L t',
        (let cst := renumberedState k f χ (fun _ _ _ => stateIndex k L t' j) (g t.1.1) (g t.1.2.1)
            (g t.1.2.2) (hg t.2.1).ne (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne
          let s := constState k χ (stateIndex k l t i) (g t.1.1) (g t.1.2.1) (g t.1.2.2)
            (hg t.2.1).ne (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne
          if ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then scalarTraceForm k _ (cst.1 ≫ s.2)
          else scalarTraceForm k _ (s.1 ≫ cst.2)) •
          (T'.triangleStateVector k L t' j ≫ eqToHom e) := by
  set R := h.cells with hR
  set o := T.orientation
  set o' := R.pullOrientation T'.orientation
  set d := R.dart.symm (T'.base.1 (R.face (Sum.inl t))) with hd
  have hdd : R.dart d = T'.base.1 (Sum.inl t') := by
    rw [hd, R.dart.apply_symm_apply, ht']
  have hface : T.face d = Sum.inl t := R.face.injective (by
    refine (R.map_face d).trans ?_
    rw [hdd, ht']
    exact T'.base.2 _)
  set d₁ := (T.rot⁻¹ * Dart.flip K) d with hd₁
  set d₂ := (T.rot⁻¹ * Dart.flip K) d₁ with hd₂
  have hnext := T.next_side t
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  obtain ⟨p, hp⟩ : ∃ p, t.side b p = d := by
    have hmem : d ∈ walk T.toMap (T.base.1 (Sum.inl t)) :=
      (mem_walk_iff _ _ _).2 (hface.trans (T.face_side t).symm)
    rw [T.walk_triangle t] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h' | h' | h'
    exacts [⟨0, h'.symm⟩, ⟨1, h'.symm⟩, ⟨2, h'.symm⟩]
  have hp₁ : t.side b (p + 1) = d₁ := by rw [hd₁, ← hp]; exact (hnext p).symm
  have hp₂ : t.side b (p + 2) = d₂ := by
    rw [hd₂, ← hp₁, hnext (p + 1), add_assoc]
    rfl
  obtain ⟨x, y, z, hxy, hxz, hyz, hdx, hdy, hdz⟩ : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      d.1 = (x, y) ∧ d₁.1 = (y, z) ∧ d₂.1 = (z, x) := by
    have h12 := t.2.1.ne
    have h23 := t.2.2.1.ne
    have h13 := (t.2.1.trans t.2.2.1).ne
    rw [← hp, ← hp₁, ← hp₂]
    rcases Bool.eq_false_or_eq_true b with hb' | hb' <;> rw [hb'] <;> fin_cases p <;>
      refine ⟨_, _, _, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
      simp [h12, h23, h13, h12.symm, h23.symm, h13.symm]
  have hcyc : (T.rot⁻¹ * Dart.flip K) d₂ = d := by
    rw [← hp₂, hnext (p + 2), ← hp, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  have hwalk : walk T.toMap d = [d, d₁, d₂] :=
    walk_eq_three T.toMap hd₁.symm hd₂.symm hcyc fun he => hxy
      ((Prod.ext_iff.1 hdx).1.symm.trans ((congrArg (fun q : K.Dart => q.1.1) he.symm).trans
        (Prod.ext_iff.1 hdy).1))
  have hmap : ∀ (q : K.Dart) (a b), q.1 = (a, b) → (R.dart q).1 = (σ a, σ b) := fun q a b hq => by
    show (σ q.1.1, σ q.1.2) = _
    rw [hq]
  have hx' : (R.dart d).1 = (σ x, σ y) := hmap d x y hdx
  have hy' : ((T'.rot⁻¹ * Dart.flip K') (R.dart d)).1 = (σ y, σ z) :=
    (congrArg Subtype.val (h.mapDart_next d).symm).trans (hmap d₁ y z hdy)
  have hface' : T'.face (R.dart d) = Sum.inl t' := by
    rw [hdd]
    exact T'.base.2 _
  have hab := hg.injective.ne hxy
  have hac := hg.injective.ne hxz
  have hbc := hg.injective.ne hyz
  -- the objects of the legs
  have H : ∀ q : K.Dart, (modelEdges k χ).obj (g q.1.2) (g q.1.1) =
      leg T.toMap o (fun e => (l e).out) q := fun q => obj_eq_leg k T l χ hg hl rfl
  have H₀ : ∀ q : K.Dart, (renumberEdges k f χ).obj (g q.1.2) (g q.1.1) =
      leg T'.toMap T'.orientation (fun e => (L e).out) (R.dart q) := fun q => by
    show (modelEdges k (renumberLabels k f χ)).obj (f (g q.1.2)) (f (g q.1.1)) = _
    rw [← hσ, ← hσ]
    exact obj_eq_leg k T' L _ hg' hL' rfl
  have H' : ∀ q : K.Dart, (renumberEdges k f χ).obj (g q.1.2) (g q.1.1) =
      leg T.toMap o' (fun e => (reverseLabel k T.toMap o o' l e).out) q := fun q =>
    (H₀ q).trans ((R.embedding T'.orientation T'.base).leg_eq
      (fun e => congrArg (fun i : SimpleClass C => i.out) (hL e)) q).symm
  -- the three corners from the side d
  set O := modelEdges k χ
  set φ := renumberIso k f χ
  set S := constState k χ (stateIndex k l t i) with hS
  let U : StateIndex k C → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → O.TriState a b c :=
    fun j => renumberedState k f χ fun _ _ _ => j
  have hcoef : ∀ j, scalarTraceForm k _ ((S (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1 ≫
      (U j (g z) (g y) (g x) hbc.symm hac.symm hab.symm).2) =
      if ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then
        scalarTraceForm k _ ((U j (g t.1.1) (g t.1.2.1) (g t.1.2.2) (hg t.2.1).ne
          (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne).1 ≫ (S (g t.1.1) (g t.1.2.1) (g t.1.2.2)
          (hg t.2.1).ne (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne).2)
      else scalarTraceForm k _ ((S (g t.1.1) (g t.1.2.1) (g t.1.2.2) (hg t.2.1).ne
          (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne).1 ≫ (U j (g t.1.1) (g t.1.2.1)
          (g t.1.2.2) (hg t.2.1).ne (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne).2) := by
    intro j
    have hSe : O.IsEquivariant S := isEquivariant_modelState k _ _
    have hUe : O.IsEquivariant (U j) := isEquivariant_renumberedState k f χ _
    have hc := scalarTraceForm_cyclic (C := C) k
    rw [← hp] at hdx
    rw [← hp₁] at hdy
    obtain ⟨⟨t₁, t₂, t₃⟩, h₁₂, h₂₃, hfa⟩ := t
    simp only at h₁₂ h₂₃
    rcases Bool.eq_false_or_eq_true b with hb' | hb' <;> simp only [hb'] at hdx hdy <;>
      fin_cases p <;> obtain ⟨u₁, u₂⟩ := Prod.ext_iff.1 hdx <;>
      obtain ⟨-, u₃⟩ := Prod.ext_iff.1 hdy <;>
      simp [OrdTriangle.side, Dart.swap] at u₁ u₂ u₃ <;> subst u₁ u₂ u₃
    · rw [if_pos (of_decide_eq_true (hb.symm.trans hb'))]
      exact tr_reverse_states hc hSe hUe hab hac hbc
    · rw [if_pos (of_decide_eq_true (hb.symm.trans hb'))]
      exact (tr_rotate_states hc hSe hUe _ _ _).trans
        (tr_reverse_states hc hSe hUe (hg h₁₂).ne (hg (h₁₂.trans h₂₃)).ne (hg h₂₃).ne)
    · rw [if_pos (of_decide_eq_true (hb.symm.trans hb'))]
      exact ((tr_rotate_states hc hSe hUe _ _ _).trans (tr_rotate_states hc hSe hUe _ _ _)).trans
        (tr_reverse_states hc hSe hUe (hg h₁₂).ne (hg (h₁₂.trans h₂₃)).ne (hg h₂₃).ne)
    · rw [if_neg (of_decide_eq_false (hb.symm.trans hb'))]
    · rw [if_neg (of_decide_eq_false (hb.symm.trans hb'))]
      exact tr_rotate_states hc hSe hUe (hg h₁₂).ne (hg (h₁₂.trans h₂₃)).ne (hg h₂₃).ne
    · rw [if_neg (of_decide_eq_false (hb.symm.trans hb'))]
      exact (tr_rotate_states hc hSe hUe _ _ _).trans
        (tr_rotate_states hc hSe hUe (hg h₁₂).ne (hg (h₁₂.trans h₂₃)).ne (hg h₂₃).ne)
  -- the expansion of the state
  have hexp : ∑ j : DiscClosure.State k L t',
      scalarTraceForm k _ ((S (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1 ≫
        (U (stateIndex k L t' j) (g z) (g y) (g x) hbc.symm hac.symm hab.symm).2) •
        (U (stateIndex k L t' j) (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1 =
      (S (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1 := by
    have hdual := φ.isDualPair_push (scalarTraceForm_cyclic k) (isDualPair_labelledState
      (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
      (fun _ => traceDualOfIso k (Iso.refl _)) (renumberLabels k f χ) (stateVec k) (stateCovec k)
      (isDualPair_stateVec k) (scalarTraceForm_cyclic k) (fun (i : StateIndex k C) _ _ _ => i)
      (f.injective.ne hbc.symm) (f.injective.ne hac.symm) (f.injective.ne hab.symm)
      fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun _ => rfl⟩)
    have hset : ({f (g z), f (g y), f (g x)} : Set (Fin m')) =
        {g' t'.1.1, g' t'.1.2.1, g' t'.1.2.2} := by
      rw [← hσ, ← hσ, ← hσ]
      obtain ⟨u₁, u₂⟩ := Prod.ext_iff.1 (hdd ▸ hx' :
        (T'.base.1 (Sum.inl t')).1 = (σ x, σ y))
      obtain ⟨-, u₃⟩ := Prod.ext_iff.1 ((congrArg Subtype.val (T'.next_side t' 0)).symm.trans
        (hdd ▸ hy' : ((T'.rot⁻¹ * Dart.flip K') (T'.base.1 (Sum.inl t'))).1 = (σ y, σ z)))
      simp only at u₁ u₂ u₃
      rw [← u₁, ← u₂, ← u₃]
      show ({g' ((t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')) (0 + 1)).1.2),
        g' ((t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')) 0).1.2),
        g' ((t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')) 0).1.1)} : Set (Fin m')) = _
      generalize decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P') = b''
      cases b'' <;> simp only [OrdTriangle.side, Dart.swap, zero_add]
      all_goals ext; simp; tauto
    refine Eq.trans ?_ (hdual.1 _)
    refine (sum_stateIndex k (a := L t'.edge0) (b := L t'.edge1) (c := L t'.edge2)
      (fun j => scalarTraceForm k _ ((S (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1 ≫
        (U j (g z) (g y) (g x) hbc.symm hac.symm hab.symm).2) •
        (U j (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1) fun j hj => ?_).symm
    have hzero : U j (g z) (g y) (g x) hbc.symm hac.symm hab.symm = 0 := by
      refine (congrArg φ.push (modelState_eq_zero k _ _ _ _ _ fun a b c h₁ h₂ hs => ?_)).trans
        φ.push_zero
      obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_set_eq (hg' t'.2.1) (hg' t'.2.2.1) h₁ h₂
        (hs.trans hset)
      exact fun hl' => hj (hl'.trans (Prod.ext (hL' t'.edge0).symm
        (Prod.ext (hL' t'.edge1).symm (hL' t'.edge2).symm)))
    rw [hzero]
    exact smul_zero _
  -- the vertex of an old state from the side d
  have eS : (O.obj (g y) (g x) ⊗ (O.obj (g z) (g y) ⊗ (O.obj (g x) (g z) ⊗ 𝟙_ C)) : C) =
      listObj (leg T.toMap o fun e => (l e).out) (walk T.toMap d) := by
    rw [hwalk]
    obtain ⟨p1, p2⟩ := Prod.ext_iff.1 hdx
    obtain ⟨q1, q2⟩ := Prod.ext_iff.1 hdy
    obtain ⟨r1, r2⟩ := Prod.ext_iff.1 hdz
    simp only at p1 p2 q1 q2 r1 r2
    show _ = (_ ⊗ _ ⊗ _ ⊗ 𝟙_ C : C)
    rw [← H d, ← H d₁, ← H d₂, p1, p2, q1, q2, r1, r2]
  have hturn : T.toMap.face (T.base.1 (Sum.inl t)) = T.toMap.face d :=
    (T.base.2 _).trans hface.symm
  have hold := turnWalk_triangleStateVector_comap k T l χ hg hl t i hxy hxz hyz hdx hdy hface
    hturn eS
  -- the vertices of the new states
  have eU : ((renumberEdges k f χ).obj (g y) (g x) ⊗ ((renumberEdges k f χ).obj (g z) (g y) ⊗
      ((renumberEdges k f χ).obj (g x) (g z) ⊗ 𝟙_ C)) : C) =
      boundaryWord T'.toMap T'.orientation T'.base.1 (fun e => (L e).out) (Sum.inl t') := by
    show _ = listObj _ (walk T'.toMap (T'.base.1 (Sum.inl t')))
    rw [show T'.base.1 (Sum.inl t') = T'.base.1 (R.face (Sum.inl t)) by rw [ht']]
    refine Eq.trans ?_ (congrArg (listObj _)
      ((R.embedding T'.orientation T'.base).walk_map (Sum.inl t)))
    show _ = listObj _ ((walk T.toMap d).map R.dart)
    rw [hwalk]
    obtain ⟨p1, p2⟩ := Prod.ext_iff.1 hdx
    obtain ⟨q1, q2⟩ := Prod.ext_iff.1 hdy
    obtain ⟨r1, r2⟩ := Prod.ext_iff.1 hdz
    simp only at p1 p2 q1 q2 r1 r2
    show _ = (_ ⊗ _ ⊗ _ ⊗ 𝟙_ C : C)
    rw [← H₀ d, ← H₀ d₁, ← H₀ d₂, p1, p2, q1, q2, r1, r2]
  have hnew : ∀ j : DiscClosure.State k L t', T'.triangleStateVector k L t' j =
      cornerVertex (renumberEdges k f χ) hac.symm
        (constState k (renumberLabels k f χ) (stateIndex k L t' j) (f (g z)) (f (g y)) (f (g x))
          (f.injective.ne hbc.symm) (f.injective.ne hac.symm) (f.injective.ne hab.symm)) ≫
        eqToHom eU := by
    intro j
    have eU' : ((modelEdges k (renumberLabels k f χ)).obj (g' (σ y)) (g' (σ x)) ⊗
        ((modelEdges k (renumberLabels k f χ)).obj (g' (σ z)) (g' (σ y)) ⊗
          ((modelEdges k (renumberLabels k f χ)).obj (g' (σ x)) (g' (σ z)) ⊗ 𝟙_ C)) : C) =
        boundaryWord T'.toMap T'.orientation T'.base.1 (fun e => (L e).out) (Sum.inl t') := by
      rw [hσ, hσ, hσ]
      exact eU
    have key := turnWalk_triangleStateVector_comap k T' L (renumberLabels k f χ) hg' hL' t' j
      (σ.injective.ne hxy) (σ.injective.ne hxz) (σ.injective.ne hyz)
      (d := T'.base.1 (Sum.inl t')) (hdd ▸ hx') (hdd ▸ hy') (T'.base.2 _) rfl eU'
    rw [turnWalk_self] at key
    refine key.trans ?_
    have cast : ∀ {a a' b b' c c' : Fin m'} (ha : a = a') (hb : b = b') (hc : c = c')
        (n₁ : a ≠ b) (n₂ : a ≠ c) (n₃ : b ≠ c) (n₁' : a' ≠ b') (n₂' : a' ≠ c') (n₃' : b' ≠ c')
        {W : C} (e₁ : _ = W) (e₂ : _ = W),
        cornerVertex (modelEdges k (renumberLabels k f χ)) n₂
            (constState k (renumberLabels k f χ) (stateIndex k L t' j) a b c n₁ n₂ n₃) ≫
              eqToHom e₁ =
          cornerVertex (modelEdges k (renumberLabels k f χ)) n₂'
            (constState k (renumberLabels k f χ) (stateIndex k L t' j) a' b' c' n₁' n₂' n₃') ≫
              eqToHom e₂ := by
      rintro a a' b b' c c' rfl rfl rfl n₁ n₂ n₃ n₁' n₂' n₃' W e₁ e₂
      rfl
    exact cast (hσ z) (hσ y) (hσ x) _ _ _ _ _ _ _ _
  -- re-orient, turn, rename
  unfold CellRelabel.vertexImage ShortProofs.TuraevViro.CellEmbedding.factorMap
  simp only [Linear.rightComp_apply]
  show turnWalk T.toMap _ _ (T.triangleStateVector k l t i ≫ listMap _ _) ≫ _ = _
  rw [turnWalk_comp_listMap]
  refine (congrArg (· ≫ _) (congrArg (· ≫ _) hold)).trans ?_
  have hsum := cornerVertex_sum_smul (O := O) hac.symm
    (fun j : DiscClosure.State k L t' => scalarTraceForm k _
      ((S (g z) (g y) (g x) hbc.symm hac.symm hab.symm).1 ≫
        (U (stateIndex k L t' j) (g z) (g y) (g x) hbc.symm hac.symm hab.symm).2))
    (fun j : DiscClosure.State k L t' => U (stateIndex k L t' j) (g z) (g y) (g x) hbc.symm
      hac.symm hab.symm) (S (g z) (g y) (g x) hbc.symm hac.symm hab.symm) hexp
  have hlin : ∀ {X₁ Y₁ Z₁ W₁ U₁ : C} (r : DiscClosure.State k L t' → k)
      (u : DiscClosure.State k L t' → (X₁ ⟶ Y₁)) (a : Y₁ ⟶ Z₁) (b : Z₁ ⟶ W₁) (c : W₁ ⟶ U₁),
      (((∑ j, r j • u j) ≫ a) ≫ b) ≫ c = ∑ j, r j • (((u j ≫ a) ≫ b) ≫ c) := fun r u a b c => by
    simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine (congrArg (· ≫ _) (congrArg (· ≫ _) (congrArg (· ≫ _) hsum))).trans
    ((hlin _ _ _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcoef, hnew j]
  refine congrArg (_ • ·) ?_
  rw [show U (stateIndex k L t' j) (g z) (g y) (g x) hbc.symm hac.symm hab.symm = φ.push _ from rfl,
    EdgeIso.cornerVertex_push, cornerVertex_statesComap]
  have hassoc : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
      (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) (r : X₁ ⟶ X₅), b ≫ c ≫ d ≫ e = r →
      (((a ≫ b) ≫ c) ≫ d) ≫ e = a ≫ r := fun a b c d e r hr => by
    simp only [← hr, Category.assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine hassoc _ _ _ _ _ _ ?_
  refine Eq.trans ?_ (eqToHom_trans _ _).symm
  have hleg : ∀ q : K.Dart, (φ.iso (g q.1.2) (g q.1.1)).hom ≫ eqToHom (H q) ≫
      ((reverseLegIso T.toMap o o' (fun e => (l e).out) q).hom ≫
        signedHom (o'.1 q) (flipIso k T.toMap o o' l (T.toMap.edge q))) = eqToHom (H' q) :=
    fun q => renumber_leg k h hg hg' f hσ χ l hl q (H q) (H' q)
  have key : ∀ {ps : List K.Dart} (_ : ps = [d, d₁, d₂]) {W : C}
      (e₁ : (O.obj (g y) (g x) ⊗ (O.obj (g z) (g y) ⊗ (O.obj (g x) (g z) ⊗ 𝟙_ C)) : C) =
        listObj (leg T.toMap o fun e => (l e).out) ps)
      (e₂ : listObj (leg T.toMap o' fun e => (reverseLabel k T.toMap o o' l e).out) ps = W)
      (e₃ : ((renumberEdges k f χ).obj (g y) (g x) ⊗ ((renumberEdges k f χ).obj (g z) (g y) ⊗
        ((renumberEdges k f χ).obj (g x) (g z) ⊗ 𝟙_ C)) : C) = W),
      ((φ.iso (g y) (g x)).hom ⊗ₘ ((φ.iso (g z) (g y)).hom ⊗ₘ
          ((φ.iso (g x) (g z)).hom ⊗ₘ 𝟙 _))) ≫ eqToHom e₁ ≫
        listMap (fun q => (reverseLegIso T.toMap o o' (fun e => (l e).out) q).hom ≫
          signedHom (o'.1 q) (flipIso k T.toMap o o' l (T.toMap.edge q))) ps ≫ eqToHom e₂ =
      eqToHom e₃ := by
    rintro ps rfl W e₁ e₂ e₃
    have hleg' : ∀ (q : K.Dart) (a b : Fin n), q.1 = (a, b) → ∃ (p : O.obj (g b) (g a) =
        leg T.toMap o (fun e => (l e).out) q) (p' : (renumberEdges k f χ).obj (g b) (g a) =
          leg T.toMap o' (fun e => (reverseLabel k T.toMap o o' l e).out) q),
        (φ.iso (g b) (g a)).hom ≫ eqToHom p ≫
          ((reverseLegIso T.toMap o o' (fun e => (l e).out) q).hom ≫
            signedHom (o'.1 q) (flipIso k T.toMap o o' l (T.toMap.edge q))) = eqToHom p' := by
      intro q a b hq
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
      exact ⟨H q, H' q, hleg q⟩
    obtain ⟨pA, qA, ha⟩ := hleg' d x y hdx
    obtain ⟨pB, qB, hb⟩ := hleg' d₁ y z hdy
    obtain ⟨pD, qD, hc⟩ := hleg' d₂ z x hdz
    have three : ∀ {A B D A₁ B₁ D₁ A₂ B₂ D₂ A₃ B₃ D₃ W : C} (a : A ⟶ A₁) (b : B ⟶ B₁)
        (c : D ⟶ D₁) (pA : A₁ = A₂) (pB : B₁ = B₂) (pD : D₁ = D₂)
        (e₁ : (A₁ ⊗ (B₁ ⊗ (D₁ ⊗ 𝟙_ C)) : C) = A₂ ⊗ (B₂ ⊗ (D₂ ⊗ 𝟙_ C)))
        (l₀ : A₂ ⟶ A₃) (l₁ : B₂ ⟶ B₃) (l₂ : D₂ ⟶ D₃) (qA : A = A₃) (qB : B = B₃) (qD : D = D₃)
        (_ : a ≫ eqToHom pA ≫ l₀ = eqToHom qA) (_ : b ≫ eqToHom pB ≫ l₁ = eqToHom qB)
        (_ : c ≫ eqToHom pD ≫ l₂ = eqToHom qD) (e₂ : (A₃ ⊗ (B₃ ⊗ (D₃ ⊗ 𝟙_ C)) : C) = W)
        (e₃ : (A ⊗ (B ⊗ (D ⊗ 𝟙_ C)) : C) = W),
        (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ 𝟙 _))) ≫ eqToHom e₁ ≫ (l₀ ⊗ₘ (l₁ ⊗ₘ (l₂ ⊗ₘ 𝟙 _))) ≫ eqToHom e₂ =
          eqToHom e₃ := by
      intro A B D A₁ B₁ D₁ A₂ B₂ D₂ A₃ B₃ D₃ W a b c pA pB pD e₁ l₀ l₁ l₂ qA qB qD ha hb hc e₂ e₃
      subst pA pB pD qA qB qD e₂
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ha hb hc ⊢
      simp only [MonoidalCategory.tensorHom_comp_tensorHom, ha, hb, hc, Category.id_comp,
        MonoidalCategory.id_tensorHom_id]
    exact three _ _ _ pA pB pD e₁ _ _ _ qA qB qD ha hb hc e₂ e₃
  exact key hwalk _ _ _

end Relabel

end ShortProofs.TuraevViroExtended
