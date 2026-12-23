/-
The laws of triangulators in terms of the operations of a Gray category with duals.
-/
import Canon.Lemmas.FurtherTheory.Gray.TriangulatorLaws

/-!
# Triangulators of composites and the untwisting of folds

In a linear Gray category with duals the triangulator of a composite is that of its factors after
the two inner folds have been exchanged, and exchanging a fold with itself untwists it. Here both
laws are written in terms of the operations, without inverses: a cell whose ends are only equal to
those that are needed is replaced by an equal one with these ends.

## Main results

* `Supplements.DefectGray.triangulator_comp`: the triangulator of a composite.
* `Supplements.DefectGray.untwist`: the exchange of a fold with itself.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT DefectTQFT.Pasting DefectTQFT.GrayData

namespace Supplements.DefectGray

section Strict

variable {B : Type u} [Bicategory.{w, v} B]

/-- Whiskering with an identification of objects on the left does not change a 2-morphism. -/
theorem eqToHom_whiskerLeft_heq [Bicategory.Strict B] {x y z : B} (h : x = y) {f g : y ⟶ z}
    (η : f ⟶ g) : HEq (eqToHom h ◁ η) η := by
  subst h
  rw [eqToHom_refl, id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact conj_eqToHom_heq (Strict.id_comp f) η (Strict.id_comp g).symm

/-- Whiskering with an identification of objects on the right does not change a 2-morphism. -/
theorem whiskerRight_eqToHom_heq [Bicategory.Strict B] {x y z : B} {f g : x ⟶ y} (η : f ⟶ g)
    (h : y = z) : HEq (η ▷ eqToHom h) η := by
  subst h
  rw [eqToHom_refl, whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact conj_eqToHom_heq (Strict.comp_id f) η (Strict.comp_id g).symm

/-- A 2-morphism is equal to one with any ends that are equal to its own. -/
theorem exists_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : HEq f f') (hg : HEq g g') (η : f ⟶ g) : ∃ η' : f' ⟶ g', HEq η' η := by
  subst hx hy
  cases hf; cases hg
  exact ⟨η, HEq.rfl⟩

/-- A loop of three morphisms of which the outer two are invertible, solved for the middle one. -/
theorem heq_of_loop {C : Type*} [Category C] {x p q r s t y : C} {a : x = p} {i : p ⟶ q} {b : q = r}
    {m : r ⟶ s} {c : s = t} {j : t ⟶ y} {d : y = x} {i' : q ⟶ p} {j' : y ⟶ t} (hi : i' ≫ i = 𝟙 q)
    (hj : j ≫ j' = 𝟙 t)
    (h : eqToHom a ≫ i ≫ eqToHom b ≫ m ≫ eqToHom c ≫ j ≫ eqToHom d = 𝟙 x) :
    HEq m (i' ≫ eqToHom (a.symm.trans d.symm) ≫ j') := by
  subst a b c d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  refine heq_of_eq ?_
  calc m = (i' ≫ i) ≫ m ≫ j ≫ j' := by rw [hi, hj, Category.id_comp, Category.comp_id]
    _ = i' ≫ (i ≫ m ≫ j) ≫ j' := by simp only [Category.assoc]
    _ = i' ≫ j' := by rw [h, Category.id_comp]

/-- The dual of an inverse is inverse to the dual. -/
theorem mate_inv_hom (P : RightDuals B) {x y : B} {X Y : x ⟶ y} (t : X ≅ Y) :
    P.mate t.inv ≫ P.mate t.hom = 𝟙 _ :=
  Bicategory.conjugateEquiv_symm_comm _ _ t.hom_inv_id

end Strict

section Data

variable {G : GrayData.{w, v, u, u₀}} {a b c : G.Obj}

/-- Right whiskerings of equal 3-morphisms are equal. -/
theorem rmap₂_heq {f₁ f₁' f₂ f₂' : G.Hom a b} (h₁ : f₁ = f₂) (h₂ : f₁' = f₂') {X₁ X₁' : f₁ ⟶ f₁'}
    {X₂ X₂' : f₂ ⟶ f₂'} (hX : HEq X₁ X₂) (hX' : HEq X₁' X₂') {η₁ : X₁ ⟶ X₁'} {η₂ : X₂ ⟶ X₂'}
    (hη : HEq η₁ η₂) (g : G.Hom b c) : HEq (G.rmap₂ η₁ g) (G.rmap₂ η₂ g) := by
  subst h₁ h₂
  cases hX; cases hX'; cases hη
  rfl

/-- Left whiskerings of equal 3-morphisms are equal. -/
theorem lmap₂_heq (f : G.Hom a b) {g₁ g₁' g₂ g₂' : G.Hom b c} (h₁ : g₁ = g₂) (h₂ : g₁' = g₂')
    {Y₁ Y₁' : g₁ ⟶ g₁'} {Y₂ Y₂' : g₂ ⟶ g₂'} (hY : HEq Y₁ Y₂) (hY' : HEq Y₁' Y₂') {θ₁ : Y₁ ⟶ Y₁'}
    {θ₂ : Y₂ ⟶ Y₂'} (hθ : HEq θ₁ θ₂) : HEq (G.lmap₂ f θ₁) (G.lmap₂ f θ₂) := by
  subst h₁ h₂
  cases hY; cases hY'; cases hθ
  rfl

variable {D : G.FoldData} {tri : ∀ {a b : G.Obj} (f : G.Hom a b), D.zorro f ≅ straight f}

/-- Exchanging the inner folds in the Zs of two factors and then applying the triangulator of their
product is applying both triangulators. -/
theorem exists_exchange {f : G.Hom a b} {g : G.Hom b c}
    (h : (tri (G.obj f g)).hom = D.compTriangulator tri f g)
    {S : f ⟶ f} {σ : S ⟶ 𝟙 f} (hS : HEq S (D.zorro f)) (hσ : HEq σ (tri f).hom)
    {T : g ⟶ g} {τ : T ⟶ 𝟙 g} (hT : HEq T (D.zorro g)) (hτ : HEq τ (tri g).hom)
    {W : G.obj f g ⟶ G.obj f g} {ω : W ⟶ 𝟙 (G.obj f g)} (hW : HEq W (D.zorro (G.obj f g)))
    (hω : HEq ω (tri (G.obj f g)).hom)
    {g' : G.Hom b c} (hg₀ : g = g') {E : G.obj g' (D.sharp g) ⟶ G.id b} (hE : HEq E (D.ev g))
    {A : G.obj f g ⟶ G.obj (G.obj f (G.obj g' (D.sharp g))) (G.obj (G.id b) g)}
    {C : G.obj (G.obj f (G.id b)) (G.obj (G.obj (D.sharp f) f) g) ⟶ G.obj f g}
    (hA : HEq A (G.lmap (G.obj f g) (D.fold g))) (hC : HEq C (G.rmap (D.ev f) (G.obj f g))) :
    ∃ χ : G.lmap f T ≫ G.rmap S g ⟶ W,
      HEq χ (A ◁ (G.tens (G.lmap f E) (G.rmap (D.fold f) g)).hom ▷ C) ∧
        HEq (χ ≫ ω) (G.lmap₂ f τ ▷ G.rmap S g ≫ G.lmap f (𝟙 g) ◁ G.rmap₂ σ g) := by
  subst hg₀
  obtain rfl := eq_of_heq hE
  have h₁ : G.obj (G.obj f g) (G.id c) = G.obj f g := G.obj_id _
  have h₂ : G.obj (G.id a) (G.obj f g) = G.obj f g := G.id_obj _
  let P : G.obj (G.obj f g) (G.id c) ⟶
      G.obj (G.obj f (G.obj g (D.sharp g))) (G.obj (G.id b) g) :=
    eqToHom (G.obj_assoc f g (G.id c)) ≫ G.lmap f (G.lmap g (D.fold g)) ≫
      eqToHom (by rw [G.obj_assoc, G.obj_assoc, G.id_obj])
  let Q : G.obj (G.obj f (G.id b)) (G.obj (G.obj (D.sharp f) f) g) ⟶
      G.obj (G.id a) (G.obj f g) :=
    eqToHom (by rw [G.obj_id, G.obj_assoc, G.obj_assoc]) ≫ G.rmap (D.ev f) (G.obj f g)
  let R : G.obj f (G.obj (G.id b) g) ⟶ G.obj (G.id a) (G.obj f g) :=
    eqToHom (G.obj_assoc f (G.id b) g).symm ≫ G.rmap (D.zorro f) g ≫
      eqToHom (G.obj_assoc (G.id a) f g)
  have hP : HEq A P := hA.trans ((G.lmap_lmap f g (D.fold g)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
  have hQ : HEq C Q := hC.trans (eqToHom_comp_heq _ _).symm
  have hR : HEq R (G.rmap S g) := (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    (rmap_heq (G.obj_id f) (G.id_obj f) hS.symm rfl))
  have hg : G.obj f (G.obj g (G.id c)) = G.obj f g := congrArg (G.obj f) (G.obj_id g)
  have hg' : G.obj f (G.obj (G.id b) g) = G.obj f g := congrArg (G.obj f) (G.id_obj g)
  have hT' : HEq (G.lmap f (D.zorro g)) (G.lmap f T) :=
    lmap_heq rfl (G.obj_id g) (G.id_obj g) hT.symm
  have hTR : HEq (G.lmap f (D.zorro g) ≫ R) (G.lmap f T ≫ G.rmap S g) :=
    comp_heq hg hg' h₂ hT' hR
  have h1g : HEq (G.lmap f (straight g)) (G.lmap f (𝟙 g)) :=
    lmap_heq rfl (G.obj_id g) (G.id_obj g) (G.straight_heq g)
  let N := P ◁ (G.tens (G.lmap f (D.ev g)) (G.rmap (D.fold f) g)).hom ▷ Q
  have hsource : HEq (P ≫ (G.rmap (G.lmap f (D.ev g)) (G.obj (G.id b) g) ≫
      G.lmap (G.obj f (G.id b)) (G.rmap (D.fold f) g)) ≫ Q) (G.lmap f T ≫ G.rmap S g) :=
    (heq_of_eq (by simpa [P, Q] using D.zorro_exchange f g)).trans
      ((eqToHom_comp_heq (G.lmap f (D.zorro g) ≫ R) (G.obj_assoc f g (G.id c))).trans hTR)
  have htarget : P ≫ (G.lmap (G.obj f (G.obj g (D.sharp g))) (G.rmap (D.fold f) g) ≫
      G.rmap (G.lmap f (D.ev g)) (G.obj (G.obj (D.sharp f) f) g)) ≫ Q = D.zorro (G.obj f g) :=
    ((D.zorro_obj f g).trans (by simp [P, Q])).symm
  obtain ⟨χ, hχ⟩ := exists_heq h₁ h₂ hsource ((heq_of_eq htarget).trans hW.symm) N
  refine ⟨χ, hχ.trans (whiskerLeft_heq h₁ rfl h₂ hP.symm (comp_heq rfl rfl h₂ HEq.rfl hQ.symm)
    (comp_heq rfl rfl h₂ HEq.rfl hQ.symm)
    (whiskerRight_heq rfl rfl h₂ HEq.rfl HEq.rfl HEq.rfl hQ.symm)), ?_⟩
  have key : N ≫ eqToHom htarget ≫ (tri (G.obj f g)).hom =
      eqToHom (by simpa [P, Q, R] using D.zorro_exchange f g) ≫
        eqToHom (G.obj_assoc f g (G.id c)) ◁ G.lmap₂ f (tri g).hom ▷ R ≫
        eqToHom (G.obj_assoc f g (G.id c)) ◁ G.lmap f (straight g) ◁
          eqToHom (G.obj_assoc f (G.id b) g).symm ◁
            G.rmap₂ (tri f).hom g ▷ eqToHom (G.obj_assoc (G.id a) f g) ≫
        eqToHom (by simp [straight, lmap_eqToHom, rmap_eqToHom]) := by
    rw [h, FoldData.compTriangulator]
    simp only [N, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id]
    simp [R]
  refine (vcomp_heq h₁.symm h₂.symm hsource.symm (hW.trans (heq_of_eq htarget.symm))
    (G.straight_heq _).symm hχ (hω.trans (eqToHom_comp_heq _ _).symm)).trans
      ((heq_of_eq key).trans ((eqToHom_comp_heq _ _).trans (vcomp_heq h₁ h₂ ?_ ?_ ?_ ?_ ?_)))
  · exact (eqToHom_comp_heq _ _).trans hTR
  · exact (eqToHom_comp_heq _ _).trans (comp_heq hg hg' h₂ h1g hR)
  · refine (G.straight_heq _).trans (heq_of_eq ?_)
    rw [G.lmap_id, G.rmap_id, Strict.id_comp]
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerRight_heq hg hg' h₂ hT' h1g
      (lmap₂_heq f (G.obj_id g) (G.id_obj g) hT.symm (G.straight_heq g) hτ.symm) hR)
  · exact (comp_eqToHom_heq _ _).trans ((eqToHom_whiskerLeft_heq _ _).trans
      (whiskerLeft_heq hg hg' h₂ h1g hR ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
        (rmap_heq (G.obj_id f) (G.id_obj f) (G.straight_heq f) rfl)))
          ((eqToHom_whiskerLeft_heq _ _).trans ((whiskerRight_eqToHom_heq _ _).trans
            (rmap₂_heq (G.obj_id f) (G.id_obj f) hS.symm (G.straight_heq f) hσ.symm g)))))

/-- Exchanging a fold with itself and capping the inner sides pulls one leg straight and bends the
other. -/
theorem tens_fold {f : G.Hom a b} (h : D.twistLoop tri f = 𝟙 (D.fold f))
    {S : f ⟶ f} {σ : S ⟶ 𝟙 f} (hS : HEq S (D.zorro f)) (hσ : HEq σ (tri f).hom)
    {T : D.sharp f ⟶ D.sharp f} {τ : T ⟶ 𝟙 (D.sharp f)} (hT : HEq T (D.zorro (D.sharp f)))
    (hτ : HEq τ (tri (D.sharp f)).hom)
    {C : G.obj (G.obj (D.sharp f) f) (G.obj (D.sharp f) f) ⟶ G.obj (D.sharp f) f}
    (hC : HEq C (G.lmap (D.sharp f) (G.rmap (D.ev f) f))) :
    HEq ((G.tens (D.fold f) (D.fold f)).hom ▷ C) (D.fold f ◁ G.lmap₂ (D.sharp f) σ ≫
      eqToHom (by rw [G.lmap_id, (D.pivotal b a).dual_id, G.rmap_id]) ≫
        D.fold f ◁ G.rmap₂ ((D.pivotal b a).toRightDuals.mate τ) f) := by
  have h₁ : G.obj (D.sharp f) (G.obj f (G.id b)) = G.obj (D.sharp f) f :=
    congrArg (G.obj (D.sharp f)) (G.obj_id f)
  have h₂ : G.obj (D.sharp f) (G.obj (G.id a) f) = G.obj (D.sharp f) f :=
    congrArg (G.obj (D.sharp f)) (G.id_obj f)
  have h₃ : G.obj (G.obj (G.id b) (D.sharp f)) f = G.obj (D.sharp f) f :=
    congrArg (G.obj · f) (G.id_obj (D.sharp f))
  have h₄ : G.obj (G.obj (D.sharp f) (G.id a)) f = G.obj (D.sharp f) f :=
    congrArg (G.obj · f) (G.obj_id (D.sharp f))
  have key := heq_of_loop
    (i' := D.fold f ◁ eqToHom h₁.symm ◁ G.lmap₂ (D.sharp f) (tri f).hom ▷ eqToHom h₂)
    (j' := D.fold f ◁ eqToHom h₃.symm ◁
      G.rmap₂ ((D.pivotal b a).toRightDuals.mate (tri (D.sharp f)).hom) f ▷ eqToHom h₄) ?_ ?_ h
  · have conj {x x' y y' : G.Hom b b} (hx : x = x') (hy : y' = y) {X : x' ⟶ y'} {X' : x ⟶ y}
        (h : HEq X X') : HEq (eqToHom hx ≫ X ≫ eqToHom hy) X' :=
      (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans h)
    have hz : HEq (G.lmap (D.sharp f) (D.zorro f)) (G.lmap (D.sharp f) S) :=
      lmap_heq rfl (G.obj_id f) (G.id_obj f) hS.symm
    have hs : HEq (G.lmap (D.sharp f) (straight f)) (G.lmap (D.sharp f) (𝟙 f)) :=
      lmap_heq rfl (G.obj_id f) (G.id_obj f) (G.straight_heq f)
    have hd : HEq ((D.pivotal b a).dual (D.zorro (D.sharp f))) ((D.pivotal b a).dual T) :=
      D.dual_heq (G.obj_id _) (G.id_obj _) hT.symm
    have hd' : HEq ((D.pivotal b a).dual (straight (D.sharp f))) ((D.pivotal b a).dual (𝟙 _)) :=
      D.dual_heq (G.obj_id _) (G.id_obj _) (G.straight_heq _)
    have hrd := rmap_heq (G.id_obj _) (G.obj_id _) hd (rfl : f = f)
    have hrd' := rmap_heq (G.id_obj _) (G.obj_id _) hd' (rfl : f = f)
    refine ((whiskerRight_heq rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl (hC.trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)).trans
        (eqToHom_whiskerLeft_heq _ _).symm).trans (key.trans ?_)
    refine vcomp_heq rfl rfl (comp_heq rfl rfl rfl HEq.rfl (conj h₁.symm h₂ hz))
      (comp_heq rfl rfl rfl HEq.rfl (conj h₁.symm h₂ hs))
      (comp_heq rfl rfl rfl HEq.rfl (conj h₃.symm h₄ hrd)) ?_ ((eqToHom_comp_heq _ _).trans
      (HEq.trans ?_ (eqToHom_comp_heq _ _).symm))
    · exact whiskerLeft_heq rfl rfl rfl HEq.rfl (conj h₁.symm h₂ hz) (conj h₁.symm h₂ hs)
        ((eqToHom_whiskerLeft_heq _ _).trans ((whiskerRight_eqToHom_heq _ _).trans
          (lmap₂_heq _ (G.obj_id f) (G.id_obj f) hS.symm (G.straight_heq f) hσ.symm)))
    · exact whiskerLeft_heq rfl rfl rfl HEq.rfl (conj h₃.symm h₄ hrd') (conj h₃.symm h₄ hrd)
        ((eqToHom_whiskerLeft_heq _ _).trans ((whiskerRight_eqToHom_heq _ _).trans
          (rmap₂_heq (G.id_obj _) (G.obj_id _) hd' hd (FurtherTheory.GrayDuals.mate_congr _
            (G.obj_id _) (G.id_obj _) hT.symm (G.straight_heq _) hτ.symm) f)))
  · rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← G.lmap₂_comp, Iso.hom_inv_id,
      G.lmap₂_id]
    simp
  · rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← G.rmap₂_comp, mate_inv_hom,
      G.rmap₂_id]
    simp

end Data

section Operations

open GrayOperations.IsCoherent
open scoped GrayOperations.IsCoherent

variable {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False} {a b c : O.Obj}

/-- A 3-morphism to an identity is equal to one between 2-morphisms of a given 1-morphism. -/
theorem exists_loop {f f₁ f₂ : O.Hom₁ a b} (h₁ : f₁ = f) (h₂ : f₂ = f) {X Y : O.Hom₂ f₁ f₂}
    (hY : HEq Y (O.id₂ f)) (φ : O.Hom₃ X Y) :
    ∃ (S : O.Hom₂ f f) (σ : O.Hom₃ S (O.id₂ f)), HEq S X ∧ HEq σ φ := by
  subst h₁ h₂
  cases hY
  exact ⟨X, φ, HEq.rfl, HEq.rfl⟩

/-- A 2-morphism is equal to one with any ends that are equal to its own. -/
theorem exists_heq₂ {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g') (X : O.Hom₂ f g) :
    ∃ X' : O.Hom₂ f' g', HEq X' X := by
  subst hf hg
  exact ⟨X, HEq.rfl⟩

/-- **The triangulator of a composite.** Let `σ`, `τ` and `ω` be the triangulators of `f`, `g` and
their composite, each leading from a Z to an identity. Exchanging the two inner folds is a
3-morphism `χ` from the Zs of `g` and `f` in a row to the Z of the composite, and `χ` followed by
`ω` is the composite of `τ` and `σ`. -/
theorem triangulator_comp (h : O.IsLinearGrayCategoryWithDuals) (f : O.Hom₁ a b)
    (g : O.Hom₁ b c) :
    ∃ (S : O.Hom₂ f f) (σ : O.Hom₃ S (O.id₂ f)) (T : O.Hom₂ g g) (τ : O.Hom₃ T (O.id₂ g))
      (W : O.Hom₂ (O.comp₁ f g) (O.comp₁ f g)) (ω : O.Hom₃ W (O.id₂ (O.comp₁ f g)))
      (A : O.Hom₂ (O.comp₁ f g)
        (O.comp₁ (O.comp₁ f (O.comp₁ (O.sharp (O.sharp g)) (O.sharp g))) (O.comp₁ (O.id₁ b) g)))
      (C : O.Hom₂ (O.comp₁ (O.comp₁ f (O.id₁ b)) (O.comp₁ (O.comp₁ (O.sharp f) f) g))
        (O.comp₁ f g))
      (χ : O.Hom₃ (O.comp₂ (O.box₂ (O.id₂ f) T) (O.box₂ S (O.id₂ g))) W),
      (HEq S (O.zorro f) ∧ HEq σ (O.triangulator f)) ∧
      (HEq T (O.zorro g) ∧ HEq τ (O.triangulator g)) ∧
      (HEq W (O.zorro (O.comp₁ f g)) ∧ HEq ω (O.triangulator (O.comp₁ f g))) ∧
      HEq A (O.box₂ (O.id₂ (O.comp₁ f g)) (O.fold g)) ∧
      HEq C (O.box₂ (O.dagger (O.fold (O.sharp f))) (O.id₂ (O.comp₁ f g))) ∧
      HEq χ (O.hcomp₃ (O.id₃ A) (O.hcomp₃ (O.tensorator
        (O.box₂ (O.id₂ f) (O.dagger (O.fold (O.sharp g)))) (O.box₂ (O.fold f) (O.id₂ g)))
          (O.id₃ C))) ∧
      HEq (O.comp₃ χ ω) (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) τ) (O.box₃ σ (O.id₃ (O.id₂ g)))) := by
  obtain ⟨hO, hd, hT⟩ := FurtherTheory.GrayDuals.isLinearGrayCategoryWithDuals_iff.1 h
  let t {a b : O.Obj} (f : O.Hom₁ a b) := (hT.exists_iso f).choose
  have ht {a b : O.Obj} (f : O.Hom₁ a b) : HEq (t f).hom (O.triangulator f) :=
    (hT.exists_iso f).choose_spec
  have hs {a b : O.Obj} (f : O.Hom₁ a b) := exists_loop (hO.out.comp₁_id f) (hO.out.id_comp₁ f)
    ((heq_of_eq (hT.straight_eq f)).trans ((grayData O.toGrayOperations).straight_heq f))
    (O.triangulator f)
  obtain ⟨S, σ, hS, hσ⟩ := hs f
  obtain ⟨T, τ, hT', hτ⟩ := hs g
  obtain ⟨W, ω, hW, hω⟩ := hs (O.comp₁ f g)
  have hgs : O.sharp (O.sharp g) = g := hd.sharp_sharp g
  have hfs : O.sharp (O.sharp f) = f := hd.sharp_sharp f
  obtain ⟨A, hA⟩ := exists_heq₂ (f' := O.comp₁ f g)
    (g' := O.comp₁ (O.comp₁ f (O.comp₁ (O.sharp (O.sharp g)) (O.sharp g))) (O.comp₁ (O.id₁ b) g))
    (hO.out.comp₁_id _) (by simp only [hgs, hO.out.comp₁_assoc, hO.out.id_comp₁])
    (O.box₂ (O.id₂ (O.comp₁ f g)) (O.fold g))
  obtain ⟨C, hC⟩ := exists_heq₂
    (f' := O.comp₁ (O.comp₁ f (O.id₁ b)) (O.comp₁ (O.comp₁ (O.sharp f) f) g)) (g' := O.comp₁ f g)
    (by simp only [hfs, hO.out.comp₁_assoc, hO.out.comp₁_id]) (hO.out.id_comp₁ _)
    (O.box₂ (O.dagger (O.fold (O.sharp f))) (O.id₂ (O.comp₁ f g)))
  obtain ⟨χ, hχ, hχω⟩ := exists_exchange (D := hd.foldData) (tri := t)
    (hT.triangulator_comp t ht f g) (hS.trans (heq_of_eq (hT.zorro_eq f))) (hσ.trans (ht f).symm)
    (hT'.trans (heq_of_eq (hT.zorro_eq g))) (hτ.trans (ht g).symm)
    (hW.trans (heq_of_eq (hT.zorro_eq _))) (hω.trans (ht _).symm) hgs.symm
    (hd.foldData.ev_heq g).symm hA
    (hC.trans (rmap_heq (G := grayData O.toGrayOperations) (congrArg (O.comp₁ · (O.sharp f)) hfs)
      rfl (hd.foldData.ev_heq f).symm rfl))
  refine ⟨S, σ, T, τ, W, ω, A, C, χ, ⟨hS, hσ⟩, ⟨hT', hτ⟩, ⟨hW, hω⟩, hA, hC, hχ,
    hχω.trans (heq_of_eq ?_)⟩
  exact (hO.out.interchange _ _ _ _).symm.trans
    (congrArg₂ (fun x y => O.hcomp₃ x y) (hO.out.comp₃_id _) (hO.out.id_comp₃ _))

/-- **The untwisting of a fold.** Let `σ` and `τ` be the triangulators of `f` and of its dual, and
`τ'` the dual of `τ`. Exchanging the fold of `f` with itself and closing the inner sides is pulling
a Z in one leg of the fold straight by `σ` and then bending the other leg by `τ'`. -/
theorem untwist (h : O.IsLinearGrayCategoryWithDuals) (f : O.Hom₁ a b) :
    ∃ (S : O.Hom₂ f f) (σ : O.Hom₃ S (O.id₂ f)) (T : O.Hom₂ (O.sharp f) (O.sharp f))
      (τ : O.Hom₃ T (O.id₂ (O.sharp f))) (τ' : O.Hom₃ (O.id₂ (O.sharp f)) (O.dagger T))
      (C : O.Hom₂ (O.comp₁ (O.comp₁ (O.sharp f) f) (O.comp₁ (O.sharp f) f))
        (O.comp₁ (O.sharp f) f)),
      (HEq S (O.zorro f) ∧ HEq σ (O.triangulator f)) ∧
      (HEq T (O.zorro (O.sharp f)) ∧ HEq τ (O.triangulator (O.sharp f))) ∧
      HEq τ' (O.comp₃ (O.coev T) (O.hcomp₃ (O.id₃ (O.dagger T)) τ)) ∧
      HEq C (O.box₂ (O.id₂ (O.sharp f)) (O.box₂ (O.dagger (O.fold (O.sharp f))) (O.id₂ f))) ∧
      HEq (O.hcomp₃ (O.tensorator (O.fold f) (O.fold f)) (O.id₃ C))
        (O.hcomp₃ (O.id₃ (O.fold f)) (O.comp₃ (O.box₃ (O.id₃ (O.id₂ (O.sharp f))) σ)
          (O.box₃ τ' (O.id₃ (O.id₂ f))))) := by
  obtain ⟨hO, hd, hT⟩ := FurtherTheory.GrayDuals.isLinearGrayCategoryWithDuals_iff.1 h
  let t {a b : O.Obj} (f : O.Hom₁ a b) := (hT.exists_iso f).choose
  have ht {a b : O.Obj} (f : O.Hom₁ a b) : HEq (t f).hom (O.triangulator f) :=
    (hT.exists_iso f).choose_spec
  have hs {a b : O.Obj} (f : O.Hom₁ a b) := exists_loop (hO.out.comp₁_id f) (hO.out.id_comp₁ f)
    ((heq_of_eq (hT.straight_eq f)).trans ((grayData O.toGrayOperations).straight_heq f))
    (O.triangulator f)
  obtain ⟨S, σ, hS, hσ⟩ := hs f
  obtain ⟨T, τ, hT', hτ⟩ := hs (O.sharp f)
  have hfs : O.sharp (O.sharp f) = f := hd.sharp_sharp f
  obtain ⟨C, hC⟩ := exists_heq₂
    (f' := O.comp₁ (O.comp₁ (O.sharp f) f) (O.comp₁ (O.sharp f) f)) (g' := O.comp₁ (O.sharp f) f)
    (by simp only [hfs, hO.out.comp₁_assoc]) (by rw [hO.out.id_comp₁])
    (O.box₂ (O.id₂ (O.sharp f)) (O.box₂ (O.dagger (O.fold (O.sharp f))) (O.id₂ f)))
  have key := tens_fold (D := hd.foldData) (tri := t) (hT.untwist t ht f)
    (hS.trans (heq_of_eq (hT.zorro_eq f))) (hσ.trans (ht f).symm)
    (hT'.trans (heq_of_eq (hT.zorro_eq _))) (hτ.trans (ht _).symm)
    (hC.trans (lmap_heq (G := grayData O.toGrayOperations) rfl
      (congrArg (fun x => O.comp₁ (O.comp₁ x (O.sharp f)) f) hfs) rfl
      (rmap_heq (G := grayData O.toGrayOperations) (congrArg (O.comp₁ · (O.sharp f)) hfs) rfl
        (hd.foldData.ev_heq f).symm rfl)))
  have hid : O.dagger (O.id₂ (O.sharp f)) = O.id₂ (O.sharp f) := hd.dagger_id _
  let m := (hd.pivotal b a).toRightDuals.mate τ
  obtain ⟨τ', hτ'⟩ := exists_heq (f' := 𝟙 (O.sharp f)) (g' := O.daggerHom T) rfl rfl
    (heq_of_eq hid) HEq.rfl m
  refine ⟨S, σ, T, τ, τ', C, ⟨hS, hσ⟩, ⟨hT', hτ⟩, hτ'.trans ?_, hC, key.trans ?_⟩
  · have e := (unit_comp_eq_iff (hd.adjunction T) (hd.adjunction (𝟙 (O.sharp f))) m τ).2 rfl
    refine HEq.trans ?_ (heq_of_eq e.symm)
    have hu : HEq (hd.adjunction (𝟙 (O.sharp f))).unit
        (eqToHom hid.symm : 𝟙 (O.sharp f) ⟶ O.daggerHom (𝟙 (O.sharp f))) :=
      (hd.coev_id _).trans (eqToHom_heq_id₃ hid.symm).symm
    exact (eqToHom_comp_heq m hid.symm).symm.trans (vcomp_heq rfl rfl HEq.rfl
      (heq_of_eq (hO.out.comp₂_id _).symm) (heq_of_eq (hO.out.comp₂_id _).symm) hu.symm
      (hO.out.hcomp₃_id m).symm)
  · refine HEq.trans ?_ (heq_of_eq (whiskerLeft_comp (O.foldHom f)
      (O.box₃ (O.id₃ (O.id₂ (O.sharp f))) σ) (O.box₃ τ' (O.id₃ (O.id₂ f)))).symm)
    refine vcomp_heq (B := O.Hom₁ b b) rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      ((eqToHom_comp_heq _ _).trans ?_)
    exact whiskerLeft_heq (B := O.Hom₁ b b) rfl rfl rfl HEq.rfl
      (heq_of_eq (congrArg (fun X => O.box₂ X (O.id₂ f)) hid)) HEq.rfl
      (rmap₂_heq (G := grayData O.toGrayOperations) rfl rfl (heq_of_eq hid) HEq.rfl hτ'.symm f)

end Operations

end Supplements.DefectGray
