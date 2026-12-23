import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.Tangle.Coloured.NaturalityLower
import Canon.Lemmas.TensorCat.DualCoendTensor
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.Lyubashenko.LinkNumber

/-!
# Morphisms out of the tensor powers of the coend

Let the coend `F` of `X ⊗ X∨` over a rigid category `C` lie in a monoidal category `Ĉ` in which
tensoring with an object has a right adjoint on either side, as in a cocompletion of `C`.  Then the
legs `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` of `F^{⊗m}` are jointly epimorphic, and a family of morphisms of `C` on
`X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨` that is dinatural in every place factors through them.  The morphisms
of a tangle of a framed link form such a family.

## Main results

* `Lyubashenko.whiskerLeft_powLegs_hom_ext`: the legs are jointly epimorphic.
* `Lyubashenko.exists_powLegs_comp_map`: dinatural families factor through the legs.
* `Lyubashenko.IsCutTangle.existsUnique_isInducedMorphism_of_isLeftAdjoint`: a tangle of a framed
  link induces exactly one morphism of the tensor power of the coend.
* `Lyubashenko.IsCutTangle.existsUnique_isInducedMorphism`: the case that the coend lies in `C`.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory Autonomous TensorCat TangleB.RibbonCat

namespace TangleB.FramedHom

/-- If the labels at two neighbouring lower ends agree and occur at no other end, the two ends
are the ends of one string: admitted colours are equal at them. -/
theorem Admits.eq_of_not_mem {S L : Type} {v : List Bool} {f : FramedHom v []}
    {L₁ L₂ : List L} {x : L} (h : f.Admits (L₁ ++ x :: x :: L₂) ([] : List L))
    (h₁ : x ∉ L₁) (h₂ : x ∉ L₂) {α β : List S} {a b : S} (hl : α.length = L₁.length)
    (h' : f.Admits (α ++ a :: b :: β) ([] : List S)) : a = b := by
  obtain ⟨n, c, T, hT, hA⟩ := h
  obtain ⟨col, hb, ht⟩ := hA.exists_colWord
  obtain ⟨col', hb', -⟩ := (hT.admits_iff.1 h').exists_colWord
  rw [TangleB.colWord, List.map_map] at hb hb'
  rw [TangleB.colWord, List.map_map, List.map_eq_nil_iff] at ht
  obtain ⟨E₁, R, hR, hE₁, hR'⟩ := List.map_eq_append_iff.1 hb
  obtain ⟨e₁, R₁, rfl, he₁, hR₁⟩ := List.map_eq_cons_iff.1 hR'
  obtain ⟨e₂, E₂, rfl, he₂, hE₂⟩ := List.map_eq_cons_iff.1 hR₁
  rw [hR, List.map_append, List.map_cons, List.map_cons] at hb'
  obtain ⟨-, e'⟩ := List.append_inj hb' (by rw [List.length_map, hl, ← hE₁, List.length_map])
  obtain ⟨ha, e''⟩ := List.cons.inj e'
  obtain ⟨hb₂, -⟩ := List.cons.inj e''
  have hall : ∀ e, e ∈ T.toTangleB.faceEnds false := fun e => by
    by_contra hne
    have : e ∈ T.toTangleB.faceEnds true := by
      rw [TangleB.mem_faceEnds] at hne ⊢
      tauto
    simp [ht] at this
  simp only [Function.comp_apply] at he₁ he₂ ha hb₂
  have hmem : (e₁.1, !e₁.2) ∈ E₁ ++ e₁ :: e₂ :: E₂ := hR ▸ hall _
  suffices h : e₂.1 = e₁.1 by rw [← ha, ← hb₂, h]
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with hm | hm | hm | hm
  · exact absurd (hE₁ ▸ List.mem_map.2 ⟨_, hm, he₁⟩) h₁
  · exact absurd (congrArg Prod.snd hm) (by simp)
  · rw [← hm]
  · exact absurd (hE₂ ▸ List.mem_map.2 ⟨_, hm, he₁⟩) h₂

end TangleB.FramedHom

namespace Lyubashenko

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section Cocompletion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {ι : C ⥤ D}

/-- A morphism of `C` on a product of three factors, read in `Ĉ` with the first two and with the
last two factors multiplied first. -/
theorem whiskerLeft_δ_comp_μ_map [ι.Monoidal] {W : D} {W₀ : C} (p : W ⟶ ι.obj W₀) (Q V : C) {Z₀ : C}
    (s : W₀ ⊗ (Q ⊗ V) ⟶ Z₀) :
    W ◁ Functor.OplaxMonoidal.δ ι Q V ≫ (α_ W (ι.obj Q) (ι.obj V)).inv ≫
        (p ▷ ι.obj Q ≫ Functor.LaxMonoidal.μ ι W₀ Q) ▷ ι.obj V ≫
          Functor.LaxMonoidal.μ ι (W₀ ⊗ Q) V ≫ ι.map ((α_ W₀ Q V).hom ≫ s) =
      p ▷ ι.obj (Q ⊗ V) ≫ Functor.LaxMonoidal.μ ι W₀ (Q ⊗ V) ≫ ι.map s := by
  rw [ι.map_comp, comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity_assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [RigidCategory C] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- A morphism out of the coend, tensored on both sides, is found on the legs when tensoring has
right adjoints. -/
theorem existsUnique_whiskerLeft_whiskerRight_comp_of_isLeftAdjoint (hF : IsDualCoend ι F i)
    (W V : D) [(tensorLeft W).IsLeftAdjoint] [(tensorRight V).IsLeftAdjoint] {Z : D}
    (g : ∀ L : C, W ⊗ (ι.obj (L ⊗ (ᘁL : C)) ⊗ V) ⟶ Z)
    (hg : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      W ◁ (ι.map (f ▷ (ᘁB : C)) ▷ V) ≫ g B = W ◁ (ι.map (A ◁ (ᘁf)) ▷ V) ≫ g A) :
    ∃! k : W ⊗ (F ⊗ V) ⟶ Z, ∀ L : C, W ◁ (i L ▷ V) ≫ k = g L := by
  let adj := (Adjunction.ofIsLeftAdjoint (tensorRight V)).comp
    (Adjunction.ofIsLeftAdjoint (tensorLeft W))
  have key : ∀ {Y Y' : D} (p : Y ⟶ Y') (k : W ⊗ (Y' ⊗ V) ⟶ Z),
      adj.homEquiv Y Z (W ◁ (p ▷ V) ≫ k) = p ≫ adj.homEquiv Y' Z k :=
    fun p k => adj.homEquiv_naturality_left p k
  obtain ⟨k, hk, hu⟩ := hF.2 (fun L => adj.homEquiv _ Z (g L)) fun A B f =>
    (key _ _).symm.trans ((congrArg (adj.homEquiv _ Z) (hg f)).trans (key _ _))
  refine ⟨(adj.homEquiv F Z).symm k, fun L => (adj.homEquiv _ Z).injective ?_, fun k' hk' => ?_⟩
  · exact (key _ _).trans ((congrArg (i L ≫ ·) ((adj.homEquiv F Z).apply_symm_apply k)).trans
      (hk L))
  · refine (adj.homEquiv F Z).eq_symm_apply.2 (hu _ fun L => ?_)
    rw [← hk' L]
    exact (key _ _).symm

variable [ι.Monoidal]

/-- The legs of the next tensor power, in front of a further object. -/
theorem whiskerLeft_powLegs_succ_comp (W : D) {m : ℕ} (L : C) (X : Fin m → C) {Z : D}
    (k : W ⊗ (F ⊗ BraidRep.tensorPow F m) ⟶ Z) :
    W ◁ powLegs ι i (m + 1) (Fin.cons L X : Fin (m + 1) → C) ≫ k =
      W ◁ Functor.OplaxMonoidal.δ ι (L ⊗ (ᘁL : C)) (cutObj m X) ≫
        (α_ W (ι.obj (L ⊗ (ᘁL : C))) (ι.obj (cutObj m X))).inv ≫
          (W ⊗ ι.obj (L ⊗ (ᘁL : C))) ◁ powLegs ι i m X ≫
            (α_ W (ι.obj (L ⊗ (ᘁL : C))) (BraidRep.tensorPow F m)).hom ≫
              W ◁ (i L ▷ BraidRep.tensorPow F m) ≫ k := by
  change W ◁ (Functor.OplaxMonoidal.δ ι (L ⊗ (ᘁL : C)) (cutObj m X) ≫
    (i L ⊗ₘ powLegs ι i m X)) ≫ k = _
  rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc]
  simp

variable [∀ Z : D, (tensorLeft Z).IsLeftAdjoint] [∀ Z : D, (tensorRight Z).IsLeftAdjoint]

/-- The legs `W ⊗ (i_{X₁} ⊗ ⋯ ⊗ i_{X_m})` are jointly epimorphic when tensoring has right
adjoints. -/
theorem whiskerLeft_powLegs_hom_ext (hF : IsDualCoend ι F i) : ∀ (m : ℕ) (W : D) {Z : D}
    {k₁ k₂ : W ⊗ BraidRep.tensorPow F m ⟶ Z},
    (∀ X, W ◁ powLegs ι i m X ≫ k₁ = W ◁ powLegs ι i m X ≫ k₂) → k₁ = k₂
  | 0, W, Z, k₁, k₂, h => (cancel_epi (W ◁ Functor.OplaxMonoidal.η ι)).1 (h Fin.elim0)
  | m + 1, W, Z, (k₁ : W ⊗ (F ⊗ BraidRep.tensorPow F m) ⟶ Z), k₂, h => by
    have hd : ∀ ⦃A B : C⦄ (f : A ⟶ B),
        W ◁ (ι.map (f ▷ (ᘁB : C)) ▷ BraidRep.tensorPow F m) ≫ W ◁ (i B ▷ _) ≫ k₁ =
          W ◁ (ι.map (A ◁ (ᘁf)) ▷ BraidRep.tensorPow F m) ≫ W ◁ (i A ▷ _) ≫ k₁ := by
      intro A B f
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, hF.1 f]
    refine (existsUnique_whiskerLeft_whiskerRight_comp_of_isLeftAdjoint hF W _ _ hd).unique
      (fun L => rfl) fun L => ?_
    rw [← cancel_epi (α_ W (ι.obj (L ⊗ (ᘁL : C))) _).hom]
    refine whiskerLeft_powLegs_hom_ext hF m _ fun X => ?_
    rw [← cancel_epi (α_ W (ι.obj (L ⊗ (ᘁL : C))) (ι.obj (cutObj m X))).inv,
      ← cancel_epi (W ◁ Functor.OplaxMonoidal.δ ι (L ⊗ (ᘁL : C)) (cutObj m X))]
    exact ((whiskerLeft_powLegs_succ_comp W L X k₁).symm.trans ((h (Fin.cons L X)).trans
      (whiskerLeft_powLegs_succ_comp W L X k₂))).symm

/-- A family on `W ⊗ X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨` that is dinatural in every place. -/
def IsPlacewiseDinatural : (m : ℕ) → (W : C) → {Z : C} →
    (∀ X : Fin m → C, W ⊗ cutObj m X ⟶ Z) → Prop
  | 0, _, _, _ => True
  | m + 1, W, _, t =>
    (∀ (X : Fin m → C) ⦃A B : C⦄ (f : A ⟶ B),
      W ◁ ((f ▷ (ᘁB : C)) ▷ cutObj m X) ≫ t (Fin.cons B X) =
        W ◁ ((A ◁ (ᘁf)) ▷ cutObj m X) ≫ t (Fin.cons A X)) ∧
    ∀ L : C, IsPlacewiseDinatural m (W ⊗ (L ⊗ (ᘁL : C)))
      fun X => (α_ W (L ⊗ (ᘁL : C)) (cutObj m X)).hom ≫ t (Fin.cons L X)

/-- A family of morphisms of `C` on `W₀ ⊗ X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨` that is dinatural in every
place factors through the legs when tensoring has right adjoints. -/
theorem exists_powLegs_comp_map (hF : IsDualCoend ι F i) : ∀ (m : ℕ) (W₀ : C) {Z₀ : C}
    (t : ∀ X : Fin m → C, W₀ ⊗ cutObj m X ⟶ Z₀), IsPlacewiseDinatural m W₀ t →
    ∀ {W : D} (p : W ⟶ ι.obj W₀), ∃ k : W ⊗ BraidRep.tensorPow F m ⟶ ι.obj Z₀,
      ∀ X, W ◁ powLegs ι i m X ≫ k =
        p ▷ ι.obj (cutObj m X) ≫ Functor.LaxMonoidal.μ ι W₀ (cutObj m X) ≫ ι.map (t X)
  | 0, W₀, Z₀, t, _, W, p => by
    have e : ∀ q : W ⊗ ι.obj (𝟙_ C) ⟶ ι.obj Z₀,
        W ◁ Functor.OplaxMonoidal.η ι ≫ W ◁ Functor.LaxMonoidal.ε ι ≫ q = q := fun q => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.η_ε,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    refine ⟨W ◁ Functor.LaxMonoidal.ε ι ≫ p ▷ ι.obj (𝟙_ C) ≫ Functor.LaxMonoidal.μ ι W₀ (𝟙_ C) ≫
      ι.map (t Fin.elim0), fun X => ?_⟩
    obtain rfl : X = Fin.elim0 := funext fun j => j.elim0
    exact e _
  | m + 1, W₀, Z₀, t, ⟨h₀, h₁⟩, W, p => by
    choose k hk using fun L : C => exists_powLegs_comp_map hF m _ _ (h₁ L)
      (p ▷ ι.obj (L ⊗ (ᘁL : C)) ≫ Functor.LaxMonoidal.μ ι W₀ (L ⊗ (ᘁL : C)))
    have move : ∀ {P Q : C} (q : P ⟶ Q) (X : Fin m → C) (s : W₀ ⊗ (Q ⊗ cutObj m X) ⟶ Z₀)
        (K : (W ⊗ ι.obj Q) ⊗ BraidRep.tensorPow F m ⟶ ι.obj Z₀),
        (W ⊗ ι.obj Q) ◁ powLegs ι i m X ≫ K =
          (p ▷ ι.obj Q ≫ Functor.LaxMonoidal.μ ι W₀ Q) ▷ ι.obj (cutObj m X) ≫
            Functor.LaxMonoidal.μ ι (W₀ ⊗ Q) (cutObj m X) ≫ ι.map ((α_ _ _ _).hom ≫ s) →
        (W ⊗ ι.obj P) ◁ powLegs ι i m X ≫ (α_ W (ι.obj P) _).hom ≫
            W ◁ (ι.map q ▷ BraidRep.tensorPow F m) ≫ (α_ W (ι.obj Q) _).inv ≫ K =
          (p ▷ ι.obj P ≫ Functor.LaxMonoidal.μ ι W₀ P) ▷ ι.obj (cutObj m X) ≫
            Functor.LaxMonoidal.μ ι (W₀ ⊗ P) (cutObj m X) ≫
              ι.map ((α_ _ _ _).hom ≫ W₀ ◁ (q ▷ cutObj m X) ≫ s) := by
      intro P Q q X s K hK
      rw [← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc, hK,
        ← comp_whiskerRight_assoc, whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_right,
        ← associator_naturality_middle_assoc, ← Category.assoc (p ▷ _), comp_whiskerRight_assoc,
        ι.map_comp ((W₀ ◁ q) ▷ _), ← Functor.LaxMonoidal.μ_natural_left_assoc]
    obtain ⟨K, hK, -⟩ := existsUnique_whiskerLeft_whiskerRight_comp_of_isLeftAdjoint hF W
      (BraidRep.tensorPow F m) (fun L => (α_ W (ι.obj (L ⊗ (ᘁL : C))) _).inv ≫ k L)
      fun A B f => by
        rw [← cancel_epi (α_ W (ι.obj (A ⊗ (ᘁB : C))) _).hom]
        refine whiskerLeft_powLegs_hom_ext hF m _ fun X => ?_
        exact (move _ X _ _ (hk B X)).trans ((congrArg (fun s => _ ≫ _ ≫ ι.map ((α_ _ _ _).hom ≫ s))
          (h₀ X f)).trans (move _ X _ _ (hk A X)).symm)
    refine ⟨K, fun X => ?_⟩
    obtain ⟨L, X, rfl⟩ : ∃ L X', Fin.cons L X' = X := ⟨X 0, Fin.tail X, Fin.cons_self_tail X⟩
    refine (whiskerLeft_powLegs_succ_comp W L X K).trans ?_
    rw [hK, Iso.hom_inv_id_assoc, hk]
    exact whiskerLeft_δ_comp_μ_map p (L ⊗ (ᘁL : C)) (cutObj m X) (t (Fin.cons L X))

end Cocompletion

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- A morphism between two objects that are tensored on both sides is found on the legs. -/
theorem existsUnique_whiskerLeft_whiskerRight_comp (hF : IsDualCoend (𝟭 C) F i) (W V : C) {Z : C}
    (g : ∀ L : C, W ⊗ ((L ⊗ (ᘁL : C)) ⊗ V) ⟶ Z)
    (hg : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      W ◁ ((f ▷ (ᘁB : C)) ▷ V) ≫ g B = W ◁ ((A ◁ (ᘁf)) ▷ V) ≫ g A) :
    ∃! k : W ⊗ (F ⊗ V) ⟶ Z, ∀ L : C, W ◁ (i L ▷ V) ≫ k = g L :=
  have := (tensorLeftAdjunction (ᘁW : C) W).isLeftAdjoint
  have := (tensorRightAdjunction V (Vᘁ : C)).isLeftAdjoint
  existsUnique_whiskerLeft_whiskerRight_comp_of_isLeftAdjoint hF W V g hg

variable (i) in
/-- The legs `i_{X₁} ⊗ ⋯ ⊗ i_{X_m}` in `C` itself. -/
abbrev legs (m : ℕ) (X : Fin m → C) : cutObj m X ⟶ BraidRep.tensorPow F m :=
  powLegs (𝟭 C) i m X

/-- The identifications `X ≅ (X∨)ᘁ` are natural. -/
theorem comp_rightDualIso_hom {A B : C} (f : A ⟶ B) :
    f ≫ (rightDualIso (X := (ᘁB : C)) (Y₁ := B) inferInstance
        (RightRigidCategory.rightDual (ᘁB : C)).exact).hom =
      (rightDualIso (X := (ᘁA : C)) (Y₁ := A) inferInstance
        (RightRigidCategory.rightDual (ᘁA : C)).exact).hom ≫ ((ᘁf)ᘁ) := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (ᘁB : C))
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation,
    leftAdjointMate_comp_evaluation]

omit [RigidCategory C] in
/-- A morphism on the last factor past a regrouping. -/
theorem whiskerLeft_regroup_comp (W : C) {P A B s t Z : C} (q : P ⟶ A ⊗ B) (φ : s ⟶ t)
    (k : W ⊗ (A ⊗ (B ⊗ t)) ⟶ Z) :
    (W ⊗ P) ◁ φ ≫ ((α_ W P t).hom ≫ W ◁ (q ▷ t ≫ (α_ A B t).hom)) ≫ k =
      ((α_ W P s).hom ≫ W ◁ (q ▷ s ≫ (α_ A B s).hom)) ≫ W ◁ (A ◁ (B ◁ φ)) ≫ k := by
  simp only [Category.assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, associator_naturality_right]

omit [RigidCategory C] in
/-- An identity behind a further factor, moved along two squares. -/
theorem whiskerLeft_slide (W : C) {S M M' V U U' Z : C} {a : S ⟶ M} {a' : S ⟶ M'} {q : S ⟶ V}
    {p : M ⟶ U} {p' : M' ⟶ U'} {g : V ⟶ U} {g' : V ⟶ U'} {t : W ⊗ U ⟶ Z} {t' : W ⊗ U' ⟶ Z}
    (l : a ≫ p = q ≫ g) (r : a' ≫ p' = q ≫ g') (h : W ◁ q ≫ W ◁ g ≫ t = W ◁ q ≫ W ◁ g' ≫ t') :
    W ◁ a ≫ W ◁ p ≫ t = W ◁ a' ≫ W ◁ p' ≫ t' := by
  simpa only [← MonoidalCategory.whiskerLeft_comp_assoc, l, r] using h

/-- A family on lines of coloured ends, dinatural in every pair of neighbouring ends of the line
of a tangle of a link. -/
def IsPairDinatural (m : ℕ) {W Z : C}
    (T : ∀ s : List (C × Bool), W ⊗ listObj signedObj s ⟶ Z) : Prop :=
  ∀ (k j : ℕ) (Q : Fin k → C) (R : Fin j → C), k + (j + 1) = m → ∀ ⦃X Y : C⦄ (g : X ⟶ Y),
    W ◁ prefixMap signedObj (cutColours k Q) (s := (Y, false) :: (X, true) :: cutColours j R)
        (t := (X, false) :: (X, true) :: cutColours j R)
        ((gᘁ) ▷ (X ⊗ listObj signedObj (cutColours j R))) ≫
      T (cutColours k Q ++ (X, false) :: (X, true) :: cutColours j R) =
    W ◁ prefixMap signedObj (cutColours k Q) (s := (Y, false) :: (X, true) :: cutColours j R)
        (t := (Y, false) :: (Y, true) :: cutColours j R)
        ((Yᘁ : C) ◁ (g ▷ listObj signedObj (cutColours j R))) ≫
      T (cutColours k Q ++ (Y, false) :: (Y, true) :: cutColours j R)

/-- Read on the objects of the colours, such a family is dinatural in every place. -/
theorem IsPairDinatural.isPlacewiseDinatural : ∀ (m : ℕ) (W : C) {Z : C}
    (T : ∀ s : List (C × Bool), W ⊗ listObj signedObj s ⟶ Z), IsPairDinatural m T →
    IsPlacewiseDinatural m W fun X => W ◁ (cutObjIso m X).hom ≫ T (cutColours m X)
  | 0, _, _, _, _ => trivial
  | m + 1, W, Z, T, h => by
    let e := fun Y : C => rightDualIso (X := (ᘁY : C)) (Y₁ := Y) inferInstance
      (RightRigidCategory.rightDual (ᘁY : C)).exact
    refine ⟨fun X A B f => ?_, fun L => ?_⟩
    · have h0 := h 0 m Fin.elim0 X (Nat.zero_add _) (ᘁf)
      have h1 := congrArg (W ◁ (((e A).hom ▷ (ᘁB : C) ⊗ₘ (cutObjIso m X).hom) ≫
        (α_ _ _ _).hom) ≫ ·) h0
      have lhs : ((f ▷ (ᘁB : C)) ▷ cutObj m X) ≫
          ((e B).hom ▷ (ᘁB : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom =
          (((e A).hom ▷ (ᘁB : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom) ≫
            ((ᘁf)ᘁ) ▷ ((ᘁB : C) ⊗ listObj signedObj (cutColours m X)) := by
        rw [Category.assoc, ← associator_naturality_left, MonoidalCategory.tensorHom_def,
          MonoidalCategory.tensorHom_def,
          Category.assoc, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
          comp_rightDualIso_hom]
      have rhs : ((A ◁ (ᘁf)) ▷ cutObj m X) ≫
          ((e A).hom ▷ (ᘁA : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom =
          (((e A).hom ▷ (ᘁB : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom) ≫
            ((ᘁA : C)ᘁ : C) ◁ ((ᘁf) ▷ listObj signedObj (cutColours m X)) := by
        rw [Category.assoc, ← associator_naturality_middle, MonoidalCategory.tensorHom_def,
          MonoidalCategory.tensorHom_def,
          Category.assoc, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, whisker_exchange]
      change W ◁ _ ≫ W ◁ (((e B).hom ▷ (ᘁB : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom) ≫
          T (((ᘁB : C), false) :: ((ᘁB : C), true) :: cutColours m X) =
        W ◁ _ ≫ W ◁ (((e A).hom ▷ (ᘁA : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom) ≫
          T (((ᘁA : C), false) :: ((ᘁA : C), true) :: cutColours m X)
      exact whiskerLeft_slide W lhs rhs h1
    · let T' : ∀ s : List (C × Bool), (W ⊗ (L ⊗ (ᘁL : C))) ⊗ listObj signedObj s ⟶ Z := fun s =>
        ((α_ W (L ⊗ (ᘁL : C)) (listObj signedObj s)).hom ≫
          W ◁ (((e L).hom ▷ (ᘁL : C)) ▷ listObj signedObj s ≫ (α_ _ _ _).hom)) ≫
            T (((ᘁL : C), false) :: ((ᘁL : C), true) :: s)
      have nat : ∀ {s t : List (C × Bool)} (φ : listObj signedObj s ⟶ listObj signedObj t),
          (W ⊗ (L ⊗ (ᘁL : C))) ◁ φ ≫ T' t =
            ((α_ W (L ⊗ (ᘁL : C)) (listObj signedObj s)).hom ≫
              W ◁ (((e L).hom ▷ (ᘁL : C)) ▷ listObj signedObj s ≫ (α_ _ _ _).hom)) ≫
            W ◁ (((ᘁL : C)ᘁ : C) ◁ ((ᘁL : C) ◁ φ)) ≫
              T (((ᘁL : C), false) :: ((ᘁL : C), true) :: t) := by
        intro s t φ
        exact whiskerLeft_regroup_comp W ((e L).hom ▷ (ᘁL : C)) φ _
      have h' : IsPairDinatural m T' := by
        intro k j Q R hk X Y g
        rw [nat, nat]
        exact congrArg (_ ≫ ·) (h (k + 1) j (Fin.cons L Q) R (by omega) g)
      convert IsPairDinatural.isPlacewiseDinatural m _ T' h' using 2 with X
      refine Eq.trans ?_ (whiskerLeft_regroup_comp W ((e L).hom ▷ (ᘁL : C)) (cutObjIso m X).hom
        (T (((ᘁL : C), false) :: ((ᘁL : C), true) :: cutColours m X))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg ((α_ _ _ _).hom ≫ ·) ?_
      refine Eq.trans ?_ (MonoidalCategory.whiskerLeft_comp_assoc W _ _ _)
      refine congrArg (fun p => W ◁ p ≫ T _) ?_
      change ((e L).hom ▷ (ᘁL : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom = _
      rw [MonoidalCategory.tensorHom_def]
      simp

/-- The labels of the ends, as numbers. -/
theorem map_val_endLabels (m : ℕ) :
    (endLabels m).map Fin.val = (List.range m).flatMap fun a => [a, a] := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, endLabels, List.map_flatMap]
  rfl

/-- The colours of the ends, by the labels. -/
theorem cutColours_map_fst : ∀ (m : ℕ) (X : Fin m → C),
    (cutColours m X).map Prod.fst = (endLabels m).map fun a => (ᘁ(X a) : C)
  | 0, _ => rfl
  | m + 1, X => by
    simp [cutColours, endLabels, List.finRange_succ, cutColours_map_fst, List.flatMap_map,
      List.map_flatMap]

/-- The word of the ends, split at one pair. -/
theorem cutWord_add : ∀ k j : ℕ, cutWord (k + (j + 1)) =
    cutWord k ++ false :: true :: cutWord j
  | 0, j => by rw [Nat.zero_add]; rfl
  | k + 1, j => by
    rw [Nat.add_right_comm k 1]
    show false :: true :: cutWord (k + (j + 1)) = _
    rw [cutWord_add k j]
    rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The values of a tangle of a framed link are dinatural in every pair of ends. -/
theorem IsCutTangle.isPairDinatural (hθ : IsRibbon θ) {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (hf : IsCutTangle f L) :
    IsPairDinatural m (W := 𝟙_ C)
      fun s => (λ_ (listObj signedObj s)).hom ≫ TangleB.FramedHom.cval hθ f s [] := by
  intro k j Q R hk X Y g
  subst hk
  rw [id_whiskerLeft, id_whiskerLeft, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  have hl : ((endLabels (k + (j + 1))).map Fin.val) =
      ((endLabels k).map Fin.val) ++ k :: k :: (endLabels j).map fun a => k + (a.val + 1) := by
    rw [show (endLabels j).map (fun a => k + (a.val + 1)) =
        ((endLabels j).map Fin.val).map fun a => k + (a + 1) by rw [List.map_map]; rfl,
      map_val_endLabels, map_val_endLabels, map_val_endLabels, List.range_add]
    simp [List.range_succ_eq_map, List.flatMap_map, List.map_flatMap]
  have h₁ : k ∉ (endLabels k).map Fin.val := by
    simp only [List.mem_map, not_exists, not_and]
    exact fun a _ => a.isLt.ne
  have h₂ : k ∉ (endLabels j).map fun a => k + (a.val + 1) := by
    simp only [List.mem_map, not_exists, not_and]
    intro a _; omega
  have hA := hl ▸ hf.2.1
  have hlen : (endLabels k).length = (cutColours k Q).length := by
    simpa using (congrArg List.length (cutColours_map_fst k Q)).symm
  refine TangleB.FramedHom.prefixMap_comp_cval hθ hf.1 g ?_ ?_ ?_
  · simp [cutColours_map_snd, cutWord_add]
  · let lab : ℕ → Option C := fun a => if h : a < k then some (ᘁ(Q ⟨a, h⟩) : C)
      else if h : a - (k + 1) < j ∧ a ≠ k then some (ᘁ(R ⟨a - (k + 1), h.1⟩) : C) else none
    have := hA.map lab
    simp only [List.map_append, List.map_cons, List.map_map, List.map_nil] at this
    rw [cutColours_map_fst, cutColours_map_fst, List.map_map, List.map_map]
    convert this using 2
    · exact List.map_congr_left fun a _ => by simp [lab, a.isLt]
    · simp only [lab, lt_irrefl, ↓reduceDIte, ne_eq, not_true_eq_false, and_false]
      refine congrArg₂ _ rfl (congrArg₂ _ rfl (List.map_congr_left fun a _ => ?_))
      have e : k + (a.val + 1) - (k + 1) = a.val := by omega
      have e' : ¬ k + (a.val + 1) < k := by omega
      have e'' : k + (a.val + 1) ≠ k := by omega
      simp only [Function.comp_apply, e', e'', e, a.isLt, ↓reduceDIte, not_false_eq_true, and_self]
      exact congrArg some (congrArg (fun b => (ᘁ(R b) : C)) (Fin.ext e.symm))
  · intro S α β a b hα h
    exact hA.eq_of_not_mem h₁ h₂ (by rw [hα, List.length_map, hlen]) h

/-- The morphisms of a tangle of a framed link, one for each choice of colours, are dinatural in
every place. -/
theorem IsCutTangle.isPlacewiseDinatural (hθ : IsRibbon θ) {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (hf : IsCutTangle f L) :
    IsPlacewiseDinatural m (𝟙_ C)
      fun X => (λ_ (cutObj m X)).hom ≫ cTangleMorphism hθ hf X := by
  convert (hf.isPairDinatural hθ).isPlacewiseDinatural m _ using 2 with X
  rw [cTangleMorphism_eq_cval hθ hf X]
  simp

/-- **The induced morphism exists and is unique**: let the coend `F` of `X ⊗ X∨` lie in a monoidal
category `Ĉ` in which tensoring with an object has a right adjoint on either side, as in a
cocompletion of `C`. Then a tangle of a framed link with `m` components induces exactly one morphism
`F^{⊗m} ⟶ 𝟙`. -/
theorem IsCutTangle.existsUnique_isInducedMorphism_of_isLeftAdjoint {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] {ι : C ⥤ D} [ι.Monoidal] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} (hθ : IsRibbon θ) (hF : IsDualCoend ι F i) {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (hf : IsCutTangle f L) :
    ∃! Φ : BraidRep.tensorPow F m ⟶ 𝟙_ D, IsInducedMorphism hθ ι hF hf Φ := by
  obtain ⟨k, hk⟩ := exists_powLegs_comp_map hF m (𝟙_ C) _ (hf.isPlacewiseDinatural hθ)
    (Functor.LaxMonoidal.ε ι)
  have key (X : Fin m → C) : 𝟙_ D ◁ powLegs ι i m X ≫ k ≫ Functor.OplaxMonoidal.η ι =
      (λ_ _).hom ≫ ι.map (cTangleMorphism hθ hf X) ≫ Functor.OplaxMonoidal.η ι := by
    rw [reassoc_of% hk X, ι.map_comp, Category.assoc,
      Functor.LaxMonoidal.left_unitality, Category.assoc, Category.assoc]
  refine ⟨(λ_ _).inv ≫ k ≫ Functor.OplaxMonoidal.η ι, fun X => ?_, fun Φ hΦ => ?_⟩
  · rw [leftUnitor_inv_naturality_assoc, key, Iso.inv_hom_id_assoc]
  · rw [← cancel_epi (λ_ _).hom, Iso.hom_inv_id_assoc]
    refine whiskerLeft_powLegs_hom_ext hF m _ fun X => ?_
    rw [key, leftUnitor_naturality_assoc, hΦ X]

/-- A tangle of a framed link induces exactly one morphism `F^{⊗m} ⟶ 𝟙` of the coend of a rigid
category. -/
theorem IsCutTangle.existsUnique_isInducedMorphism (hθ : IsRibbon θ)
    (hF : IsDualCoend (𝟭 C) F i) {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {L : Knot.FramedLink (ℝ × ℝ × ℝ) m} (hf : IsCutTangle f L) :
    ∃! Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C, IsInducedMorphism hθ (𝟭 C) hF hf Φ :=
  have := fun Z : C => (tensorLeftAdjunction (ᘁZ : C) Z).isLeftAdjoint
  have := fun Z : C => (tensorRightAdjunction Z (Zᘁ : C)).isLeftAdjoint
  hf.existsUnique_isInducedMorphism_of_isLeftAdjoint hθ hF

end Rigid

end Lyubashenko
