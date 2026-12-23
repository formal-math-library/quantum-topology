/-
The maps of the discs under the loop at a vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DiscLoop
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DiscUnit
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOff
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarComap
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.TriangleLoop
import Canon.Lemmas.StringNet.LoopsReorient

/-!
# The maps of the discs under a loop at a vertex

A pair of morphisms that absorbs a loop acts at the two darts of its edge as its member and as
the mate of its partner, and the coevaluation of the edge determines the mate.  Hence in
`W : RelativeComplex S S' L Q` a loop at a vertex of the discs acts on the second surface as on
the first, when the two ends have the same labels and members on the sides of the discs, and a
loop at a vertex of no disc acts on the discs as the identity.

## Main results

* `ShortProofs.TuraevViroExtended.IsLoopPair.legMap_eq`: two pairs with the same members.
* `ShortProofs.TuraevViroExtended.discTransport_comp_map_dressedFace`: the discs at the loop.
* `ShortProofs.TuraevViroExtended.map_dressedFace_of_forall_ne`: the discs away from the loop.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork StateSum
  PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure RelativeComplex discTransport)

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coevaluation nested with that of a loop determines a morphism out of the nested duals. -/
theorem nestCorner_comp_injective {Z D κ E : C} (φ : (Zᘁ : C) ≅ D) :
    Function.Injective fun m : (κᘁ : C) ⊗ D ⟶ E =>
      nestCorner (η_ Z (Zᘁ : C) ≫ Z ◁ φ.hom) (η_ κ (κᘁ : C)) ≫ (Z ⊗ κ) ◁ m := by
  intro m m' h
  have hn : nestCorner (η_ Z (Zᘁ : C) ≫ Z ◁ φ.hom) (η_ κ (κᘁ : C)) =
      nestCorner (η_ Z (Zᘁ : C)) (η_ κ (κᘁ : C)) ≫ (Z ⊗ κ) ◁ ((κᘁ : C) ◁ φ.hom) := by
    dsimp only [nestCorner, insertCorner]
    simp only [Category.assoc]
    calc
      _ = η_ Z (Zᘁ : C) ⊗≫ Z ◁ (𝟙_ C ◁ φ.hom ≫ η_ κ (κᘁ : C) ▷ D) ⊗≫ 𝟙 _ := by monoidal
      _ = η_ Z (Zᘁ : C) ⊗≫ Z ◁ (η_ κ (κᘁ : C) ▷ (Zᘁ : C) ≫ (κ ⊗ (κᘁ : C)) ◁ φ.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  simp only [hn, ← coevaluation_comp_rightDualTensorIso, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp] at h
  have key : ∀ {W : C} {a b : (Wᘁ : C) ⟶ E},
      η_ W (Wᘁ : C) ≫ W ◁ a = η_ W (Wᘁ : C) ≫ W ◁ b → a = b := by
    intro W a b hab
    have := (tensorLeftHomEquiv (𝟙_ C) W (Wᘁ : C) E).injective
      (a₁ := (ρ_ _).hom ≫ a) (a₂ := (ρ_ _).hom ≫ b) (by
        show (λ_ (𝟙_ C)).inv ≫ η_ W (Wᘁ : C) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ W ◁ ((ρ_ _).hom ≫ a) =
          (λ_ (𝟙_ C)).inv ≫ η_ W (Wᘁ : C) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ W ◁ ((ρ_ _).hom ≫ b)
        have e : ∀ g : (Wᘁ : C) ⟶ E, (λ_ (𝟙_ C)).inv ≫ η_ W (Wᘁ : C) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
            W ◁ ((ρ_ _).hom ≫ g) = η_ W (Wᘁ : C) ≫ W ◁ g := fun g => by monoidal
        rw [e, e, hab])
    exact (cancel_epi _).1 this
  have := key h
  rw [cancel_epi, cancel_epi] at this
  exact this

/-- A coevaluation along equal objects is still one. -/
theorem exists_coevaluation_iso {A B Z D : C} (φ : (Aᘁ : C) ≅ B) (hA : A = Z) (hB : B = D) :
    ∃ ψ : (Zᘁ : C) ≅ D,
      (η_ A (Aᘁ : C) ≫ A ◁ φ.hom) ≫ (eqToHom hA ⊗ₘ eqToHom hB) = η_ Z (Zᘁ : C) ≫ Z ◁ ψ.hom := by
  subst hA hB
  exact ⟨φ, by simp⟩

end Mate

section Star

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- The coevaluation of an edge at a vertex is the coevaluation of a dual. -/
theorem exists_starEta_eq (p x : V) (c : SimpleClass C) :
    ∃ φ : ((starObj p x c)ᘁ : C) ≅ starDual p x c,
      starEta p x c = η_ _ _ ≫ starObj p x c ◁ φ.hom := by
  unfold starEta
  split_ifs with h
  · obtain ⟨φ, hφ⟩ := exists_coevaluation_iso (Iso.refl (c.outᘁ : C))
      (show c.out = starObj p x c from (if_pos h).symm)
      (show (c.outᘁ : C) = starDual p x c from (if_pos h).symm)
    exact ⟨φ, by simpa using hφ⟩
  · obtain ⟨φ, hφ⟩ := exists_coevaluation_iso (PivotalCategoryB.pivotalIso c.out).symm
      (show (c.outᘁ : C) = starObj p x c from (if_neg h).symm)
      (show c.out = starDual p x c from (if_neg h).symm)
    exact ⟨φ, hφ⟩

variable {f : V → V'} (hf : StrictMono f)

include hf in
omit [PivotalCategoryB C] in
/-- The other object of an edge at the vertex is that of its image. -/
theorem starDual_map (p x : V) (c : SimpleClass C) :
    starDual (f p) (f x) c = starDual p x c := by
  simp only [starDual, hf.lt_iff_lt]

include hf in
/-- The coevaluation of an edge at the vertex is that of its image. -/
theorem starEta_map (p x : V) (c : SimpleClass C)
    (e : starObj p x c = starObj (f p) (f x) c) (e' : starDual p x c = starDual (f p) (f x) c) :
    starEta p x c ≫ (eqToHom e ⊗ₘ eqToHom e') = starEta (f p) (f x) c := by
  unfold starEta
  by_cases h : p < x
  · rw [dif_pos h, dif_pos (hf.lt_iff_lt.2 h)]
    simp [tensorHom_comp_tensorHom]
  · rw [dif_neg h, dif_neg (mt hf.lt_iff_lt.1 h)]
    simp [tensorHom_comp_tensorHom]

end Star

section Pair

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {V : Type} [LinearOrder V] {n n' : ℕ} {ι ι' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {S : DiscClosure K P v}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {S' : DiscClosure K' P' v'} {q : Fin n} {q' : Fin n'} {κ : C}
  {l l₁ : K.OrdEdge → SimpleClass C} {l' l₁' : K'.OrdEdge → SimpleClass C}
  {β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l₁ e).out}
  {γ : ∀ e, (l₁ e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e}
  {β' : ∀ e, loopColour S'.orientation (loopAt q' κ) (fun e => (l' e).out) e ⟶ (l₁' e).out}
  {γ' : ∀ e, (l₁' e).out ⟶ loopColour S'.orientation (loopAt q' κ) (fun e => (l' e).out) e}

omit [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The two legs of an edge at `q`. -/
theorem leg_eq_starObj (L : K.OrdEdge → SimpleClass C) {x : Fin n} {d : K.Dart}
    (hd : d.1 = (x, q)) :
    leg S.toMap S.orientation (fun e => (L e).out) d = starObj q x (L (Dart.edge d)) ∧
      leg S.toMap S.orientation (fun e => (L e).out) d.swap = starDual q x (L (Dart.edge d)) := by
  have hds : d.swap.1 = (q, x) := congrArg Prod.swap hd
  have hx : x ≠ q := by
    have := d.2.1
    rwa [hd] at this
  have he : Dart.edge d.swap = Dart.edge d := S.toMap.edge_flip_eq d
  simp only [leg, DiscClosure.orientation, DiscClosure.toMap, hd, hds, he]
  rcases hx.lt_or_gt with h' | h'
  · simp [signed, starObj, starDual, h', h'.asymm]
  · simp [signed, starObj, starDual, h', h'.asymm]

omit [MonoidalPreadditive C] in
/-- **A loop pair with members carried along an increasing map**: at the dart away from the loop
it acts as a mate of the carried partner. -/
theorem IsLoopPair.exists_mate {f : Fin n → V} (hf : StrictMono f) {p u : V} (hp : f q = p)
    {x : Fin n} (hu : f x = u) {c c' : SimpleClass C}
    {inj : starObj q x c ⊗ κ ⟶ starObj q x c'} {proj : starObj p u c' ⟶ starObj p u c ⊗ κ}
    {d d' : K.Dart} (ex : starObj p u c = starObj q x c)
    (ex' : starObj p u c' = starObj q x c')
    (h : IsLoopPair S q κ l l₁ β γ (d := d) (d' := d') inj
      (eqToHom ex'.symm ≫ proj ≫ eqToHom ex ▷ κ)) :
    ∃ m : (κᘁ : C) ⊗ starDual p u c ⟶ starDual p u c',
      nestCorner (starEta p u c) (η_ κ (κᘁ : C)) ≫ (starObj p u c ⊗ κ) ◁ m =
        starEta p u c' ≫ proj ▷ starDual p u c' ∧
      ∀ hH hT (g : leg S.toMap S.orientation (fun e => (l e).out) d' = starDual p u c)
        (g' : starDual p u c' = leg S.toMap S.orientation (fun e => (l₁ e).out) d'),
        legMap S.orientation (loopAt q κ) β γ d' =
          (startLoopIso hH hT _).hom ≫ (κᘁ : C) ◁ eqToHom g ≫ m ≫ eqToHom g' := by
  subst hp hu
  obtain ⟨m, hm, hnest⟩ := h.2
  have eD : ∀ a : SimpleClass C, starDual q x a = starDual (f q) (f x) a :=
    fun a => (starDual_map hf q x a).symm
  refine ⟨(κᘁ : C) ◁ eqToHom (eD c).symm ≫ m ≫ eqToHom (eD c'), ?_, fun hH hT g g' => ?_⟩
  · have key : ∀ {A A' D D' B B' E E' : C} (hA : A = B) (hA' : A' = B') (hD : D = E) (hD' : D' = E')
        (η : 𝟙_ C ⟶ A ⊗ D) (η' : 𝟙_ C ⟶ A' ⊗ D') (η₂ : 𝟙_ C ⟶ B ⊗ E) (η₂' : 𝟙_ C ⟶ B' ⊗ E')
        (_ : η ≫ (eqToHom hA ⊗ₘ eqToHom hD) = η₂) (_ : η' ≫ (eqToHom hA' ⊗ₘ eqToHom hD') = η₂')
        (P : B' ⟶ B ⊗ κ) (m : (κᘁ : C) ⊗ D ⟶ D'),
        nestCorner η (η_ κ (κᘁ : C)) ≫ (A ⊗ κ) ◁ m =
            η' ≫ (eqToHom hA' ≫ P ≫ eqToHom hA.symm ▷ κ) ▷ D' →
          nestCorner η₂ (η_ κ (κᘁ : C)) ≫
              (B ⊗ κ) ◁ ((κᘁ : C) ◁ eqToHom hD.symm ≫ m ≫ eqToHom hD') =
            η₂' ≫ P ▷ E' := by
      intro A A' D D' B B' E E' hA hA' hD hD' η η' η₂ η₂' h₁ h₂ P m hPm
      subst hA hA' hD hD' h₁ h₂
      simpa using hPm
    exact key ex.symm ex'.symm (eD c) (eD c') _ _ _ _ (starEta_map hf q x c ex.symm (eD c))
      (starEta_map hf q x c' ex'.symm (eD c')) proj m hnest
  · rw [hm hH hT (g.trans (eD c).symm) ((eD c').trans g'), Category.assoc, Category.assoc,
      eqToHom_trans, ← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_trans]

omit [MonoidalPreadditive C] in
/-- **The members fix a loop pair at both darts.**  Two pairs, on any two surfaces mapped
increasingly into one order, with the same members act alike on the legs of their darts. -/
theorem IsLoopPair.legMap_eq {f : Fin n → V} {f' : Fin n' → V} (hf : StrictMono f)
    (hf' : StrictMono f') {p u : V} (hp : f q = p) (hp' : f' q' = p) {x : Fin n} {x' : Fin n'}
    (hu : f x = u) (hu' : f' x' = u) {d : K.Dart} {d' : K'.Dart} (hd : d.1 = (x, q))
    (hd' : d'.1 = (x', q')) {c c₁ : SimpleClass C} (hl : l (Dart.edge d) = c)
    (hl₁ : l₁ (Dart.edge d) = c₁) (hl' : l' (Dart.edge d') = c) (hl₁' : l₁' (Dart.edge d') = c₁)
    {inj : starObj p u c ⊗ κ ⟶ starObj p u c₁} {proj : starObj p u c₁ ⟶ starObj p u c ⊗ κ}
    (ex : starObj p u c = starObj q x c) (ex₁ : starObj p u c₁ = starObj q x c₁)
    (ey : starObj p u c = starObj q' x' c) (ey₁ : starObj p u c₁ = starObj q' x' c₁)
    (h : IsLoopPair S q κ l l₁ β γ (d := d) (d' := d.swap)
      (eqToHom ex.symm ▷ κ ≫ inj ≫ eqToHom ex₁) (eqToHom ex₁.symm ≫ proj ≫ eqToHom ex ▷ κ))
    (h' : IsLoopPair S' q' κ l' l₁' β' γ' (d := d') (d' := d'.swap)
      (eqToHom ey.symm ▷ κ ≫ inj ≫ eqToHom ey₁) (eqToHom ey₁.symm ≫ proj ≫ eqToHom ey ▷ κ)) :
    (∀ e₁ e₂, legMap S.orientation (loopAt q κ) β γ d ≫ eqToHom e₂ =
      eqToHom e₁ ≫ legMap S'.orientation (loopAt q' κ) β' γ' d') ∧
    ∀ e₁ e₂, legMap S.orientation (loopAt q κ) β γ d.swap ≫ eqToHom e₂ =
      eqToHom e₁ ≫ legMap S'.orientation (loopAt q' κ) β' γ' d'.swap := by
  obtain ⟨m, hmη, hm⟩ := h.exists_mate hf hp hu ex ex₁
  obtain ⟨m', hmη', hm'⟩ := h'.exists_mate hf' hp' hu' ey ey₁
  obtain ⟨φ, hφ⟩ := exists_starEta_eq p u c
  rw [hφ] at hmη hmη'
  obtain rfl : m = m' := nestCorner_comp_injective φ (hmη.trans hmη'.symm)
  subst hl hl₁
  have hx : x ≠ q := by have := d.2.1; rwa [hd] at this
  have hx' : x' ≠ q' := by have := d'.2.1; rwa [hd'] at this
  have hds : d.swap.1 = (q, x) := congrArg Prod.swap hd
  have hds' : d'.swap.1 = (q', x') := congrArg Prod.swap hd'
  have hat : loopAt q κ (S.toMap.vert d) = 𝟙_ C ∧
      loopAt q κ (S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) d)) = κ :=
    ⟨(congrArg (fun z : Fin n × Fin n => loopAt q κ z.1) hd).trans (loopAt_of_ne hx κ), by
      rw [show S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) d) = d.1.2 from next_dart_fst S d, hd]
      exact loopAt_of_eq rfl κ⟩
  have hat' : loopAt q' κ (S'.toMap.vert d') = 𝟙_ C ∧
      loopAt q' κ (S'.toMap.vert ((S'.toMap.rot⁻¹ * S'.toMap.flip) d')) = κ :=
    ⟨(congrArg (fun z : Fin n' × Fin n' => loopAt q' κ z.1) hd').trans (loopAt_of_ne hx' κ), by
      rw [show S'.toMap.vert ((S'.toMap.rot⁻¹ * S'.toMap.flip) d') = d'.1.2 from
        next_dart_fst S' d', hd']
      exact loopAt_of_eq rfl κ⟩
  obtain ⟨g, gs⟩ := leg_eq_starObj (S := S) l hd
  obtain ⟨g₁, gs₁⟩ := leg_eq_starObj (S := S) l₁ hd
  obtain ⟨g', gs'⟩ := leg_eq_starObj (S := S') l' hd'
  obtain ⟨g₁', gs₁'⟩ := leg_eq_starObj (S := S') l₁' hd'
  rw [hl'] at g' gs'
  rw [hl₁'] at g₁' gs₁'
  constructor
  · obtain ⟨hH, hT⟩ := hat
    obtain ⟨hH', hT'⟩ := hat'
    have key : ∀ {H T H₂ T₂ Z Z₂ Y Y₂ A B A₀ A₀' B₀ B₀' : C} (hH : H = 𝟙_ C) (hT : T = κ)
        (hH₂ : H₂ = 𝟙_ C) (hT₂ : T₂ = κ) (z : Z = A₀) (z₂ : Z₂ = A₀') (y : B₀ = Y) (y₂ : B₀' = Y₂)
        (a : A₀ = A) (a₂ : A₀' = A) (b : B = B₀) (b₂ : B = B₀') (i : A ⊗ κ ⟶ B)
        (e₁ : ((Hᘁ : C) ⊗ Z) ⊗ T = ((H₂ᘁ : C) ⊗ Z₂) ⊗ T₂) (e₂ : Y = Y₂),
        ((endLoopIso hH hT Z).hom ≫ eqToHom z ▷ κ ≫ (eqToHom a ▷ κ ≫ i ≫ eqToHom b) ≫
            eqToHom y) ≫ eqToHom e₂ =
          eqToHom e₁ ≫ (endLoopIso hH₂ hT₂ Z₂).hom ≫ eqToHom z₂ ▷ κ ≫
            (eqToHom a₂ ▷ κ ≫ i ≫ eqToHom b₂) ≫ eqToHom y₂ := by
      intros
      subst_vars
      simp
    intro e₁ e₂
    rw [h.1 hH hT g g₁.symm, h'.1 hH' hT' g' g₁'.symm]
    exact key hH hT hH' hT' g g' g₁.symm g₁'.symm ex.symm ey.symm ex₁ ey₁ inj e₁ e₂
  · have hH : loopAt q κ (S.toMap.vert d.swap) = κ :=
      (congrArg (fun z : Fin n × Fin n => loopAt q κ z.1) hds).trans (loopAt_of_eq rfl κ)
    have hT : loopAt q κ (S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) d.swap)) = 𝟙_ C := by
      rw [show S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) d.swap) = d.swap.1.2 from
        next_dart_fst S d.swap, hds]
      exact loopAt_of_ne hx κ
    have hH' : loopAt q' κ (S'.toMap.vert d'.swap) = κ :=
      (congrArg (fun z : Fin n' × Fin n' => loopAt q' κ z.1) hds').trans (loopAt_of_eq rfl κ)
    have hT' : loopAt q' κ (S'.toMap.vert ((S'.toMap.rot⁻¹ * S'.toMap.flip) d'.swap)) = 𝟙_ C := by
      rw [show S'.toMap.vert ((S'.toMap.rot⁻¹ * S'.toMap.flip) d'.swap) = d'.swap.1.2 from
        next_dart_fst S' d'.swap, hds']
      exact loopAt_of_ne hx' κ
    have hD : ∀ a : SimpleClass C, starDual q x a = starDual p u a := fun a => by
      rw [← hp, ← hu, starDual_map hf]
    have hD' : ∀ a : SimpleClass C, starDual q' x' a = starDual p u a := fun a => by
      rw [← hp', ← hu', starDual_map hf']
    have key : ∀ {H T H₂ T₂ Z Z₂ Y Y₂ A B : C} (hH : H = κ) (hT : T = 𝟙_ C) (hH₂ : H₂ = κ)
        (hT₂ : T₂ = 𝟙_ C) (z : Z = A) (z₂ : Z₂ = A) (y : B = Y) (y₂ : B = Y₂)
        (i : (κᘁ : C) ⊗ A ⟶ B) (e₁ : ((Hᘁ : C) ⊗ Z) ⊗ T = ((H₂ᘁ : C) ⊗ Z₂) ⊗ T₂) (e₂ : Y = Y₂),
        ((startLoopIso hH hT Z).hom ≫ (κᘁ : C) ◁ eqToHom z ≫ i ≫ eqToHom y) ≫ eqToHom e₂ =
          eqToHom e₁ ≫ (startLoopIso hH₂ hT₂ Z₂).hom ≫ (κᘁ : C) ◁ eqToHom z₂ ≫ i ≫
            eqToHom y₂ := by
      intros
      subst_vars
      simp
    intro e₁ e₂
    rw [hm hH hT (gs.trans (hD _)) ((hD _).symm.trans gs₁.symm),
      hm' hH' hT' (gs'.trans (hD' _)) ((hD' _).symm.trans gs₁'.symm)]
    exact key hH hT hH' hT' _ _ _ _ m e₁ e₂

end Pair

section Faces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂} {base₂ : F₂ → D₂}

/-- The identification of a leg with loops is an isomorphism. -/
theorem isIso_loopConv (a : V₁ → C) (X : E₁ → C) (d : D₁) : IsIso (loopConv o₁ a X d) := by
  have key : ∀ (b : Bool) (h : o₁.1 d = b), IsIso (loopConvAux o₁ a X d b h) := by
    rintro (_ | _) h <;> simp only [loopConvAux, ← negConvIso_hom]
    · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (negConvIso _ _ _).isIso_hom
        inferInstance
    · infer_instance
  exact key _ rfl

variable {f₁ : F₁} {f₂ : F₂}
  (hlen : Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁) =
    Function.minimalPeriod (⇑(M₂.rot⁻¹ * M₂.flip)) (base₂ f₂))
  {X₁ X₁' : E₁ → C} {X₂ X₂' : E₂ → C}
  (hsign : ∀ i, o₁.1 (faceSide M₁ (base₁ f₁) i) = o₂.1 (faceSide M₂ (base₂ f₂) i))
  (hX : ∀ i, X₁ (M₁.edge (faceSide M₁ (base₁ f₁) i)) =
    X₂ (M₂.edge (faceSide M₂ (base₂ f₂) i)))
  (hX' : ∀ i, X₁' (M₁.edge (faceSide M₁ (base₁ f₁) i)) =
    X₂' (M₂.edge (faceSide M₂ (base₂ f₂) i)))
  {a₁ : V₁ → C} {a₂ : V₂ → C}
  (ha : ∀ i, a₁ (M₁.vert (faceSide M₁ (base₁ f₁) i)) =
    a₂ (M₂.vert (faceSide M₂ (base₂ f₂) i)))

include hlen hsign hX hX' ha in
/-- **Faces whose legs are acted on alike** have the same dressed vertices with morphisms on
their sides. -/
theorem discCornerVertex_comp_discMap_faceSide (y : Option (Center C))
    (β₁ : ∀ e, loopColour o₁ a₁ X₁ e ⟶ X₁' e) (γ₁ : ∀ e, X₁' e ⟶ loopColour o₁ a₁ X₁ e)
    (β₂ : ∀ e, loopColour o₂ a₂ X₂ e ⟶ X₂' e) (γ₂ : ∀ e, X₂' e ⟶ loopColour o₂ a₂ X₂ e)
    (hleg : ∀ i e₁ e₂, legMap o₁ a₁ β₁ γ₁ (faceSide M₁ (base₁ f₁) i) ≫ eqToHom e₂ =
      eqToHom e₁ ≫ legMap o₂ a₂ β₂ γ₂ (faceSide M₂ (base₂ f₂) i))
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M₁ o₁ base₁ X₁ f₁))
    (h : discWord y (boundaryWord M₁ o₁ base₁ X₁ f₁) =
      discWord y (boundaryWord M₂ o₂ base₂ X₂ f₂))
    (h' : discWord y (boundaryWord M₁ o₁ base₁ X₁' f₁) =
      discWord y (boundaryWord M₂ o₂ base₂ X₂' f₂)) :
    (discCornerVertex o₁ base₁ a₁ X₁ f₁ y ψ ≫ discMap y (listMap
        (fun d => signedMap (o₁.1 d) (β₁ (M₁.edge d)) (γ₁ (M₁.edge d))) (walk M₁ (base₁ f₁)))) ≫
          eqToHom h' =
      discCornerVertex o₂ base₂ a₂ X₂ f₂ y (ψ ≫ eqToHom h) ≫ discMap y (listMap
        (fun d => signedMap (o₂.1 d) (β₂ (M₂.edge d)) (γ₂ (M₂.edge d)))
          (walk M₂ (base₂ f₂))) := by
  have hs : ∀ i (h₁ : leg M₁ o₁ (loopColour o₁ a₁ X₁) (faceSide M₁ (base₁ f₁) i) =
        leg M₂ o₂ (loopColour o₂ a₂ X₂) (faceSide M₂ (base₂ f₂) i))
      (h₂ : leg M₁ o₁ X₁' (faceSide M₁ (base₁ f₁) i) = leg M₂ o₂ X₂' (faceSide M₂ (base₂ f₂) i)),
      signedMap (o₁.1 (faceSide M₁ (base₁ f₁) i)) (β₁ _) (γ₁ _) ≫ eqToHom h₂ =
        eqToHom h₁ ≫ signedMap (o₂.1 (faceSide M₂ (base₂ f₂) i)) (β₂ _) (γ₂ _) := by
    intro i h₁ h₂
    have := isIso_loopConv (o₁ := o₁) a₁ X₁ (faceSide M₁ (base₁ f₁) i)
    rw [← cancel_epi (loopConv o₁ a₁ X₁ (faceSide M₁ (base₁ f₁) i))]
    refine ((Category.assoc _ _ _).symm.trans (hleg i
      (by rw [ha i, leg_faceSide_eq hsign hX i, vertNext_faceSide_eq ha i]) h₂)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (loopConv_faceSide hsign hX ha i).symm)).trans (Category.assoc _ _ _)
  have hmap := ShortProofs.TuraevViro.CellEmbedding.discMap_congr y _ _ _ _
    (listMap_faceSide hlen (leg_faceSide_eq hsign (loopColour_faceSide_eq hsign hX ha))
      (leg_faceSide_eq hsign hX')
      (fun d => signedMap (o₁.1 d) (β₁ (M₁.edge d)) (γ₁ (M₁.edge d)))
      (fun d => signedMap (o₂.1 d) (β₂ (M₂.edge d)) (γ₂ (M₂.edge d)))
      fun i => hs i _ _)
  rw [Category.assoc]
  refine (congrArg (discCornerVertex o₁ base₁ a₁ X₁ f₁ y ψ ≫ ·) hmap).trans ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (discCornerVertex_faceSide hlen hsign hX ha y ψ)

omit hlen hsign hX hX' ha in
omit [PivotalCategoryB C] in
/-- Strands between unit loops with the same colours are the same. -/
theorem offLoopHom_congr [Preadditive C] {e : E₁} {e' : E₂}
    (he : a₁ (M₁.vert (posDart M₁ o₁ e)) = 𝟙_ C ∧
      a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) (posDart M₁ o₁ e))) = 𝟙_ C)
    (he' : a₂ (M₂.vert (posDart M₂ o₂ e')) = 𝟙_ C ∧
      a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) (posDart M₂ o₂ e'))) = 𝟙_ C)
    (hz : X₁ e = X₂ e') (hz' : X₁' e = X₂' e') (u₁ u₂) :
    offLoopHom o₁ a₁ X₁ X₁' e ≫ eqToHom u₂ = eqToHom u₁ ≫ offLoopHom o₂ a₂ X₂ X₂' e' ∧
      offLoopInv o₁ a₁ X₁ X₁' e ≫ eqToHom u₁ = eqToHom u₂ ≫ offLoopInv o₂ a₂ X₂ X₂' e' := by
  by_cases h : X₁ e = X₁' e
  · have h' : X₂ e' = X₂' e' := by rw [← hz, ← hz', h]
    have h₁ : IsOffLoop o₁ a₁ X₁ X₁' e := ⟨he.1, he.2, h⟩
    have h₂ : IsOffLoop o₂ a₂ X₂ X₂' e' := ⟨he'.1, he'.2, h'⟩
    have key : ∀ {A A' Z Z' Y Y' : C} (hz : Z = Z') (p : A = (unitDual C ⊗ Z) ⊗ 𝟙_ C)
        (p' : A' = (unitDual C ⊗ Z') ⊗ 𝟙_ C) (r : Z = Y) (r' : Z' = Y') (u₁ : A = A') (u₂ : Y = Y'),
        (eqToHom p ≫ (unitLegIso C Z).inv ≫ eqToHom r) ≫ eqToHom u₂ =
            eqToHom u₁ ≫ eqToHom p' ≫ (unitLegIso C Z').inv ≫ eqToHom r' ∧
          (eqToHom r.symm ≫ (unitLegIso C Z).hom ≫ eqToHom p.symm) ≫ eqToHom u₁ =
            eqToHom u₂ ≫ eqToHom r'.symm ≫ (unitLegIso C Z').hom ≫ eqToHom p'.symm := by
      intros
      subst_vars
      simp
    simp only [offLoopHom, offLoopInv, dif_pos h₁, dif_pos h₂]
    exact key hz (by rw [loopColour, h₁.1, h₁.2.1]) (by rw [loopColour, h₂.1, h₂.2.1]) h h' u₁ u₂
  · have h₁ : ¬IsOffLoop o₁ a₁ X₁ X₁' e := fun h' => h h'.2.2
    have h₂ : ¬IsOffLoop o₂ a₂ X₂ X₂' e' := fun h' => h (by rw [hz, hz']; exact h'.2.2)
    simp [offLoopHom, offLoopInv, dif_neg h₁, dif_neg h₂]

end Faces

section Discs

/-- The ends of the edge of a dart are its ends. -/
theorem edge_ends_ne {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {d : K.Dart} {q : Fin n}
    (h₁ : d.1.1 ≠ q) (h₂ : d.1.2 ≠ q) :
    ¬((Dart.edge d).1.1 = q ∨ (Dart.edge d).1.2 = q) := by
  by_cases h : d.1.1 < d.1.2 <;> simp [Dart.edge, Dart.swap, h, h₁, h₂]

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q) (Y : ι → Center C) {q : Fin n}
  {q' : Fin n'} {κ : C}
  {l l₁ : K.OrdEdge → SimpleClass C} {l' l₁' : K'.OrdEdge → SimpleClass C}

omit [IsAlgClosed k] [IsFusion k C] [IsSpherical C] in
/-- The sides of a disc lie on the disc. -/
theorem face_faceSide_disc (S : DiscClosure K P v) (j : ι) (i : ℕ) :
    S.face (faceSide S.toMap (S.base.1 (Sum.inr j)) i) = Sum.inr j := by
  refine Eq.trans ((S.face_eq_iff _ _).2 ?_).symm (S.base.2 (Sum.inr j))
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  rfl

open Classical in
omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **A loop at a vertex of the two ends acts alike on the discs.**  The two pairs agree with one
family of members on the edges of the discs at the vertex and are strands between unit loops on
the others. -/
theorem discTransport_comp_map_dressedFace (hq : W.source q = W.target q')
    (hl : ∀ e e', W.sourceEdge e = W.targetEdge e' → l e = l' e')
    (hl₁ : ∀ e e', W.sourceEdge e = W.targetEdge e' → l₁ e = l₁' e')
    (g g₁ : Fin m → SimpleClass C)
    (hg : ∀ d : K.Dart, d.1.2 = q → l (Dart.edge d) = g (W.source d.1.1) ∧
      l₁ (Dart.edge d) = g₁ (W.source d.1.1))
    (inj : ∀ u, starObj (W.source q) u (g u) ⊗ κ ⟶ starObj (W.source q) u (g₁ u))
    (proj : ∀ u, starObj (W.source q) u (g₁ u) ⟶ starObj (W.source q) u (g u) ⊗ κ)
    {β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l₁ e).out}
    {γ : ∀ e, (l₁ e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e}
    {β' : ∀ e, loopColour S'.orientation (loopAt q' κ) (fun e => (l' e).out) e ⟶ (l₁' e).out}
    {γ' : ∀ e, (l₁' e).out ⟶ loopColour S'.orientation (loopAt q' κ) (fun e => (l' e).out) e}
    (hat : ∀ (d : K.Dart) (j : ι), d.1.2 = q → S.face d = Sum.inr j ∨ S.face d.swap = Sum.inr j →
      ∃ ex ex₁, IsLoopPair S q κ l l₁ β γ (d := d) (d' := d.swap) (x := d.1.1)
        (c := g (W.source d.1.1)) (c' := g₁ (W.source d.1.1))
        (eqToHom (Eq.symm ex) ▷ κ ≫ inj (W.source d.1.1) ≫ eqToHom ex₁)
        (eqToHom (Eq.symm ex₁) ≫ proj (W.source d.1.1) ≫ eqToHom ex ▷ κ))
    (hat' : ∀ (d : K'.Dart) (j : ι), d.1.2 = q' →
      S'.face d = Sum.inr j ∨ S'.face d.swap = Sum.inr j →
      ∃ ey ey₁, IsLoopPair S' q' κ l' l₁' β' γ' (d := d) (d' := d.swap) (x := d.1.1)
        (c := g (W.target d.1.1)) (c' := g₁ (W.target d.1.1))
        (eqToHom (Eq.symm ey) ▷ κ ≫ inj (W.target d.1.1) ≫ eqToHom ey₁)
        (eqToHom (Eq.symm ey₁) ≫ proj (W.target d.1.1) ≫ eqToHom ey ▷ κ))
    (hoff : ∀ e, ¬(e.1.1 = q ∨ e.1.2 = q) →
      β e = offLoopHom S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e ∧
        γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e)
    (hoff' : ∀ e, ¬(e.1.1 = q' ∨ e.1.2 = q') →
      β' e = offLoopHom S'.orientation (loopAt q' κ) (fun e => (l' e).out)
          (fun e => (l₁' e).out) e ∧
        γ' e = offLoopInv S'.orientation (loopAt q' κ) (fun e => (l' e).out)
          (fun e => (l₁' e).out) e)
    (h : ∀ j, S.discSides Y l₁ j = S'.discSides Y l₁' j)
    (h' : ∀ j, S.discSides Y l j = S'.discSides Y l' j) :
    discTransport k h ∘ₗ PiTensorProduct.map (fun j => dressedFace k S.toMap S.orientation
        S.base.1 (S.colours Y) (loopAt q κ) β γ (Sum.inr j)) =
      PiTensorProduct.map (fun j => dressedFace k S'.toMap S'.orientation S'.base.1 (S'.colours Y)
        (loopAt q' κ) β' γ' (Sum.inr j)) ∘ₗ discTransport k h' := by
  rw [TuraevViro.discTransport, TuraevViro.discTransport, ← PiTensorProduct.map_comp,
    ← PiTensorProduct.map_comp]
  congr 1
  funext j
  refine LinearMap.ext fun ψ => ?_
  have hsrc : ∀ z z', W.source z = W.target z' → (z = q ↔ z' = q') := fun z z' hz =>
    ⟨fun hzq => W.target_strictMono.injective (by rw [← hz, hzq, hq]),
      fun hzq => W.source_strictMono.injective (by rw [hz, hzq, hq])⟩
  have hX : ∀ i, (l (S.toMap.edge (faceSide S.toMap (S.base.1 (Sum.inr j)) i))).out =
      (l' (S'.toMap.edge (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i))).out :=
    fun i => congrArg (fun c : SimpleClass C => c.out) (hl _ _ (edge_disc W j i))
  have ha : ∀ i, loopAt q κ (S.toMap.vert (faceSide S.toMap (S.base.1 (Sum.inr j)) i)) =
      loopAt q' κ (S'.toMap.vert (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i)) := fun i => by
    obtain ⟨hs, -⟩ := faceSide_disc W j i
    by_cases hz : (faceSide S.toMap (S.base.1 (Sum.inr j)) i).1.1 = q
    · exact (loopAt_of_eq hz κ).trans (loopAt_of_eq ((hsrc _ _ hs).1 hz) κ).symm
    · exact (loopAt_of_ne hz κ).trans (loopAt_of_ne (mt (hsrc _ _ hs).2 hz) κ).symm
  refine discCornerVertex_comp_discMap_faceSide (minimalPeriod_disc W j) (sign_disc W j) hX
    (fun i => congrArg (fun c : SimpleClass C => c.out) (hl₁ _ _ (edge_disc W j i))) ha _ β γ β' γ'
    (fun i => ?_) ψ _ _
  obtain ⟨hs, ht⟩ := faceSide_disc W j i
  have hedge := edge_disc W j i
  have hface := face_faceSide_disc S j i
  have hface' := face_faceSide_disc S' j i
  have hsign := sign_disc W j i
  have hcol := loopColour_faceSide_eq (o₁ := S.orientation) (o₂ := S'.orientation)
    (base₁ := S.base.1) (base₂ := S'.base.1) (X₁ := fun e => (l e).out) (X₂ := fun e => (l' e).out)
    (a₁ := loopAt q κ) (a₂ := loopAt q' κ) (sign_disc W j) hX ha i
  have hconv := fun p₁ p₂ => (show loopConv S.orientation (loopAt q κ) (fun e => (l e).out)
      (faceSide S.toMap (S.base.1 (Sum.inr j)) i) ≫ eqToHom p₁ = eqToHom p₂ ≫
        loopConv S'.orientation (loopAt q' κ) (fun e => (l' e).out)
          (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i) from
    loopConv_faceSide (sign_disc W j) hX ha i)
  generalize faceSide S.toMap (S.base.1 (Sum.inr j)) i = d at hs ht hedge hface hsign hcol hconv
  generalize faceSide S'.toMap (S'.base.1 (Sum.inr j)) i = d' at hs ht hedge hface' hsign hcol hconv
  by_cases h₂ : d.1.2 = q
  · -- the loop at the end of the side
    obtain ⟨ex, ex₁, hp⟩ := hat d j h₂ (Or.inl hface)
    obtain ⟨ey, ey₁, hp'⟩ := hat' d' j ((hsrc _ _ ht).1 h₂) (Or.inl hface')
    obtain ⟨hgd, hgd₁⟩ := hg d h₂
    revert ey ey₁ hp'
    rw [← hs]
    intro ey ey₁ hp'
    exact (hp.legMap_eq W.source_strictMono W.target_strictMono rfl hq.symm rfl hs.symm
      (Prod.ext rfl h₂) (Prod.ext rfl ((hsrc _ _ ht).1 h₂)) hgd hgd₁
      ((hl _ _ hedge).symm.trans hgd) ((hl₁ _ _ hedge).symm.trans hgd₁) ex ex₁ ey ey₁ hp').1
  by_cases h₁ : d.1.1 = q
  · -- the loop at the start of the side
    have h₁' := (hsrc _ _ hs).1 h₁
    obtain ⟨ex, ex₁, hp⟩ := hat d.swap j h₁ (Or.inr (by rw [Dart.swap_swap]; exact hface))
    obtain ⟨ey, ey₁, hp'⟩ := hat' d'.swap j h₁' (Or.inr (by rw [Dart.swap_swap]; exact hface'))
    obtain ⟨hgd, hgd₁⟩ := hg d.swap h₁
    have he : Dart.edge d.swap = Dart.edge d := S.toMap.edge_flip_eq d
    have he' : Dart.edge d'.swap = Dart.edge d' := S'.toMap.edge_flip_eq d'
    have ht' : W.source d.swap.1.1 = W.target d'.swap.1.1 := ht
    revert ey ey₁ hp'
    rw [← ht']
    intro ey ey₁ hp'
    have key := (hp.legMap_eq W.source_strictMono W.target_strictMono rfl hq.symm rfl ht'.symm
      (Prod.ext rfl h₁) (Prod.ext rfl h₁') hgd hgd₁
      ((congrArg l' he').trans ((hl _ _ hedge).symm.trans ((congrArg l he).symm.trans hgd)))
      ((congrArg l₁' he').trans ((hl₁ _ _ hedge).symm.trans ((congrArg l₁ he).symm.trans hgd₁)))
      ex ex₁ ey ey₁ hp').2
    rw [Dart.swap_swap, Dart.swap_swap] at key
    exact key
  -- a side off the loop
  have h₁' := mt (hsrc _ _ hs).2 h₁
  have h₂' := mt (hsrc _ _ ht).2 h₂
  have hn := edge_ends_ne h₁ h₂
  have hn' := edge_ends_ne h₁' h₂'
  obtain ⟨hb, hc⟩ := hoff _ hn
  obtain ⟨hb', hc'⟩ := hoff' _ hn'
  simp only [not_or] at hn hn'
  intro e₁ e₂
  have hz : l₁ (Dart.edge d) = l₁' (Dart.edge d') := hl₁ _ _ hedge
  obtain ⟨hH, hI⟩ := offLoopHom_congr (o₁ := S.orientation) (o₂ := S'.orientation)
    (X₁ := fun e => (l e).out) (X₂ := fun e => (l' e).out) (X₁' := fun e => (l₁ e).out)
    (X₂' := fun e => (l₁' e).out) (a₁ := loopAt q κ) (a₂ := loopAt q' κ)
    (e := Dart.edge d) (e' := Dart.edge d')
    (colour_edge_ends S _ _ (loopAt_of_ne hn.1 κ) (loopAt_of_ne hn.2 κ))
    (colour_edge_ends S' _ _ (loopAt_of_ne hn'.1 κ) (loopAt_of_ne hn'.2 κ))
    (congrArg (fun c : SimpleClass C => c.out) (hl _ _ hedge))
    (congrArg (fun c : SimpleClass C => c.out) hz) hcol
    (congrArg (fun c : SimpleClass C => c.out) hz)
  have key : ∀ {b b' : Bool} (_ : b = b') {A A' B B' : C} (hA : A = A') (hB : B = B')
      (f : A ⟶ B) (g : B ⟶ A) (f' : A' ⟶ B') (g' : B' ⟶ A'),
      f ≫ eqToHom hB = eqToHom hA ≫ f' → g ≫ eqToHom hA = eqToHom hB ≫ g' →
      ∀ (hs : signed b A = signed b' A') (ht : signed b B = signed b' B'),
      signedMap b f g ≫ eqToHom ht = eqToHom hs ≫ signedMap b' f' g' := by
    rintro b _ rfl A _ B _ rfl rfl f g f' g' hf hg hs ht
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg ⊢
    rw [hf, hg]
  have hsm := key hsign hcol (congrArg (fun c : SimpleClass C => c.out) hz)
    (β (Dart.edge d)) (γ (Dart.edge d)) (β' (Dart.edge d')) (γ' (Dart.edge d'))
    (by rw [hb, hb']; exact hH) (by rw [hc, hc']; exact hI)
    (congrArg₂ signed hsign hcol) e₂
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsm).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hconv _ e₁))).trans
    (Category.assoc _ _ _)

open Classical in
omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **A loop at a vertex of no disc** leaves the discs as they are, if their labels are kept. -/
theorem map_dressedFace_of_forall_ne (S : DiscClosure K P v)
    (hq : ∀ (d : K.Dart) (j : ι), S.face d = Sum.inr j → d.1.1 ≠ q)
    (hl : ∀ (d : K.Dart) (j : ι), S.face d = Sum.inr j → l (Dart.edge d) = l₁ (Dart.edge d))
    {β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l₁ e).out}
    {γ : ∀ e, (l₁ e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e}
    (hoff : ∀ e, ¬(e.1.1 = q ∨ e.1.2 = q) →
      β e = offLoopHom S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e ∧
        γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e)
    (h : ∀ j, S.discSides Y l j = S.discSides Y l₁ j) :
    PiTensorProduct.map (fun j => dressedFace k S.toMap S.orientation S.base.1 (S.colours Y)
      (loopAt q κ) β γ (Sum.inr j)) = discTransport k h := by
  rw [TuraevViro.discTransport]
  congr 1
  funext j
  refine LinearMap.ext fun ψ => ?_
  have hw : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inr j)), S.face d = Sum.inr j := fun d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hd
    exact face_faceSide_disc S j i
  have hedge : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inr j)),
      ¬((Dart.edge d).1.1 = q ∨ (Dart.edge d).1.2 = q) := fun d hd => by
    have hn : S.face ((S.rot⁻¹ * Dart.flip K) d) = Sum.inr j :=
      Eq.trans ((S.face_eq_iff _ _).2 ⟨1, rfl⟩).symm (hw d hd)
    have h₁ := hq d j (hw d hd)
    exact edge_ends_ne h₁ (next_dart_fst S d ▸ hq _ j hn)
  have hmap : discMap (some (Y j)) (listMap (fun d => signedMap (S.orientation.1 d)
        (β (S.toMap.edge d)) (γ (S.toMap.edge d))) (walk S.toMap (S.base.1 (Sum.inr j)))) =
      discMap (some (Y j)) (listMap (fun d => signedMap (S.orientation.1 d)
        (offLoopHom S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out)
          (S.toMap.edge d))
        (offLoopInv S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out)
          (S.toMap.edge d))) (walk S.toMap (S.base.1 (Sum.inr j)))) :=
    congrArg _ (listMap_congr fun d hd =>
      congrArg₂ (signedMap _) (hoff _ (hedge d hd)).1 (hoff _ (hedge d hd)).2)
  refine (congrArg (discCornerVertex S.orientation S.base.1 (loopAt q κ) (fun e => (l e).out)
    (Sum.inr j) (some (Y j)) ψ ≫ ·) hmap).trans ?_
  exact discCornerVertex_offLoop S.orientation S.base.1 _ _ _ _
    (fun i => loopAt_of_ne (hq _ j (face_faceSide_disc S j i)) κ)
    (fun d hd => congrArg (fun c : SimpleClass C => c.out) (hl d j (hw d hd))) _ ψ
    (listObj_congr fun d hd =>
      congrArg (fun c : SimpleClass C => signed _ c.out) (hl d j (hw d hd)))

end Discs

end ShortProofs.TuraevViroExtended
