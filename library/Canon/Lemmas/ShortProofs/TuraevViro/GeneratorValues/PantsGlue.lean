/-
The tree value of pants glued to a part at a leg.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeTurn
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideRows
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeGlue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubePants

/-!
# Pants glued at a leg

Pants are read from the outer circle, the part glued at one of their legs from the circle at its
end of the tube.  The band on the tube is then the subdivided tree with the tree of the part at the
leg, and its value is the value of the pants followed at the leg by the value of the part bent.

## Main results

* `IsSubdividedRim.iterate_turn`, `IsPantsRim.subdivided_outer`: rims read from another segment.
* `IsBandIn.exists_orientation_signs`: an orientation with given signs along the sides.
* `IsBandIn.exists_value_tube_pants_right`, `IsBandIn.exists_value_tube_pants_left`: **pants glued
  at a leg.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Rim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ b : Rm} {T : TreeShape}
  {arcs segs X Y : List (List Rm)} {cs : List κ} {A : List Rm}

/-- **The rim read from the first side of a segment.** -/
theorem IsSubdividedRim.iterate_turn [Finite Rm] (h : IsSubdividedRim S pair b₀ T arcs cs segs)
    (he : segs = X ++ A :: Y) (hb : A.head? = some b) :
    List.iterate (⇑S.next⁻¹) b (Function.minimalPeriod (⇑S.next⁻¹) b) =
      (A :: Y ++ X).flatten := by
  set f := ⇑S.next⁻¹
  obtain ⟨u, rfl⟩ : ∃ u, A = b :: u := ⟨_, List.eq_cons_of_mem_head? hb⟩
  have hw : List.iterate f b₀ (Function.minimalPeriod f b₀) =
      X.flatten ++ (((b :: u) :: Y).flatten) := by rw [h.word, he, List.flatten_append]
  obtain ⟨m, hm⟩ : ∃ m, X.flatten.length = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, ((b :: u) :: Y).flatten.length = n := ⟨_, rfl⟩
  have hN : Function.minimalPeriod f b₀ = m + n := by
    have e := congrArg List.length hw
    rwa [List.length_iterate, List.length_append, hm, hn] at e
  rw [hN, List.iterate_add] at hw
  obtain ⟨hpre, hsuf⟩ := List.append_inj hw (by rw [List.length_iterate, hm])
  have hfm : f^[m] b₀ = b := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by rw [← hn]; simp)
    exact (List.cons.inj hsuf).1
  have hper : Function.minimalPeriod f b = n + m := by
    rw [← hfm, Function.minimalPeriod_apply_iterate ((S.next⁻¹).injective.mem_periodicPts _), hN,
      Nat.add_comm]
  rw [hper]
  conv_lhs => rw [← hfm, iterate_rotate (by rw [← hN]; exact Function.iterate_minimalPeriod),
    hsuf, hpre, ← List.flatten_append]

/-- **The rim of pants read from the outer circle.** -/
theorem IsPantsRim.subdivided_outer [Finite Rm] {A₁ A₂ CL CR CU : List Rm} {cL cR cU : κ}
    (h : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU) (hb : CU.head? = some b) :
    IsSubdividedRim S pair b (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) [A₁, A₂]
      [cU, cL, cR] [CU, A₁, CL, (A₁.map pair).reverse, A₂, CR, (A₂.map pair).reverse] := by
  have h₀ := h.subdivided
  obtain ⟨sL, sR, sU⟩ := h.side
  refine ⟨?_, fun A hA => h₀.ne_nil A (by simp at hA ⊢; tauto),
    (h₀.iterate_turn (X := [A₁, CL, (A₁.map pair).reverse, A₂, CR, (A₂.map pair).reverse]) rfl
      hb).trans (by simp),
    fun b' => ?_, h₀.pair_arc, h₀.pair_circle, fun c => by
      rcases h.covered c with rfl | rfl | rfl <;> simp⟩
  · simp only [List.map_cons, List.map_nil, sL, sR, sU, List.reverse_reverse]
    exact .leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))
  · have := h₀.cover b'
    simp at this ⊢
    rcases this with e | e | e | e | e | e | e <;> simp [e]

/-- **An orientation with given signs along the sides of a band.** -/
theorem IsBandIn.exists_orientation_signs {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Z : F → Option (Center C)} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (h : IsBandIn S M o base Z Γ j disc)
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Z (M.face (M.flip (j b))) ≠ none) {sgn : Rm → Bool}
    (hsgn : ∀ b, pair b ≠ b → sgn (pair b) = !sgn b) :
    ∃ q : Orientation M, ∀ b, q.1 (M.flip (j b)) = sgn b := by
  classical
  obtain ⟨q, hq⟩ := exists_orientation_of_set o
    {x | ∃ b, (sgn b = true ∧ x = M.flip (j b)) ∨ (sgn b = false ∧ x = j b)} (by
      have key : ∀ a b, M.flip (j a) = j b → sgn b = !sgn a := fun a b e => by
        have hne : pair a ≠ a := fun e' => hpair' a e' (by rw [e]; exact h.face_side b)
        rw [← h.cutRim.injective ((hpair a hne).symm.trans e), hsgn a hne]
      rintro _ ⟨a, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩ ⟨b, ⟨hb, e⟩ | ⟨hb, e⟩⟩
      · rw [M.flip_flip] at e
        simpa [ha, hb] using key b a e.symm
      · rw [M.flip_flip] at e
        rw [h.cutRim.injective e, hb] at ha
        exact Bool.false_ne_true ha
      · rw [h.cutRim.injective (M.flip.injective e), hb] at ha
        exact Bool.false_ne_true ha.symm
      · simpa [ha, hb] using key a b e)
  refine ⟨q, fun b => ?_⟩
  cases hb : sgn b
  · have e := hq _ ⟨b, Or.inr ⟨hb, rfl⟩⟩
    rw [q.2, e]
    rfl
  · exact hq _ ⟨b, Or.inl ⟨hb, rfl⟩⟩

end Rim

section Value

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] in
/-- A tree value at an equal object. -/
theorem IsBandTreeValue.cast {Rm κ : Type t} [Finite Rm] [Fintype κ]
    {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
    {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {l : List Rm}
    {T : TreeShape} {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    {B B' : DrinfeldCenter C} {g : 𝟙_ (DrinfeldCenter C) ⟶ B}
    (hg : IsBandTreeValue k r w S pair b₀ sgn l T Φ B ((DrinfeldCenter.forget C).map g))
    (e : B = B') : IsBandTreeValue k r w S pair b₀ sgn l T Φ B'
      ((DrinfeldCenter.forget C).map (g ≫ eqToHom e)) := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

omit [IsAlgClosed k] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A multiple of a composite moved along equal objects. -/
theorem smul_comp_eqToHom_comp {X₀ X₁ X₂ X₃ X₄ X₅ : DrinfeldCenter C} (c : k)
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (e : X₂ = X₃) (e' : X₃ = X₄) (L : X₄ ⟶ X₅) :
    ((c • (f ≫ g ≫ eqToHom e)) ≫ eqToHom e') ≫ L = c • (f ≫ g ≫ eqToHom (e.trans e') ≫ L) := by
  subst e e'
  simp [Linear.smul_comp]

omit [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A mate at the right leg, with every colour renamed. -/
private theorem glued_right {ι : Type t} (s : ι → ι) {wt zt : ι → DrinfeldCenter C}
    (η : ∀ y, wt y ⟶ zt y) (i : ι) {P P₀ c c₀ x A₀ E₀ Z₀ : DrinfeldCenter C}
    (eA : wt i = A₀) (eE : wt (s (s i)) = E₀) (eZ : wt (s (s (s (s (s i))))) = Z₀)
    (eP : P = P₀) (ec : c = c₀) (φ₀ : 𝟙_ (DrinfeldCenter C) ⟶ c₀ ⊗ P₀) (b₀ : c₀ ⟶ x)
    (a₀ : Z₀ ⟶ (xᘁ : DrinfeldCenter C))
    (e₀ : zt i = wt i) (h₀ : η i = eqToHom e₀.symm)
    (e₁ : zt (s (s i)) = wt (s (s i))) (h₁ : η (s (s i)) = eqToHom e₁.symm)
    (e₂ : zt (s (s (s (s (s i))))) = P)
    (h₂ : η (s (s (s (s (s i))))) = contractLeg (((eqToHom eZ ≫ a₀) ⊗ₘ (eqToHom ec ≫ b₀)) ≫
      ε_ x (xᘁ : DrinfeldCenter C)) (φ₀ ≫ eqToHom (congrArg₂ (· ⊗ ·) ec eP).symm) ≫
        eqToHom e₂.symm) :
    ∃ (F : A₀ ⊗ ((E₀ ⊗ 𝟙_ _) ⊗ ((Z₀ ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ 𝟙_ _)) =
        (TreeShape.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))).block s wt i)
      (E : (TreeShape.block s zt (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i :
        DrinfeldCenter C) = A₀ ⊗ ((E₀ ⊗ 𝟙_ _) ⊗ ((P₀ ⊗ 𝟙_ _) ⊗ 𝟙_ _))),
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶
          A₀ ⊗ ((E₀ ⊗ 𝟙_ _) ⊗ ((Z₀ ⊗ 𝟙_ _) ⊗ 𝟙_ _))) {A W V : DrinfeldCenter C}
        (j₀ : A₀ ⟶ A) (j₁ : E₀ ⟶ W) (u : P₀ ⟶ V),
        (f ≫ eqToHom F) ≫
            TreeShape.blockMap s (η : ∀ y, wt y ⟶ zt y)
              (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i ≫
              eqToHom E ≫ pantsLegs j₀ j₁ u =
          (f ≫ pantsLegs j₀ j₁ a₀) ≫
            A ◁ (W ◁ Pieces.bendEquiv k x V (φ₀ ≫ (b₀ ⊗ₘ u))) := by
  subst eA eE eZ eP ec
  refine ⟨rfl, by simp [TreeShape.block, TreeShape.last, e₀, e₁, e₂]; rfl,
    fun f A W V j₀ j₁ u => ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂ ⊢
  exact (congrArg (· ≫ _) (Category.comp_id f)).trans
    (blockMap_pantsLegs_right (k := k) s η i φ₀ b₀ u e₀ h₀ e₁ h₁ e₂ h₂ f j₀ j₁ _)

omit [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A mate at the left leg, with every colour renamed. -/
private theorem glued_left {ι : Type t} (s : ι → ι) {wt zt : ι → DrinfeldCenter C}
    (η : ∀ y, wt y ⟶ zt y) (i : ι) {P P₀ c c₀ x A₀ E₀ Z₀ : DrinfeldCenter C}
    (eA : wt i = A₀) (eE : wt (s (s (s (s (s i))))) = E₀) (eZ : wt (s (s i)) = Z₀)
    (eP : P = P₀) (ec : c = c₀) (φ₀ : 𝟙_ (DrinfeldCenter C) ⟶ c₀ ⊗ P₀) (b₀ : c₀ ⟶ x)
    (a₀ : Z₀ ⟶ (xᘁ : DrinfeldCenter C))
    (e₀ : zt i = wt i) (h₀ : η i = eqToHom e₀.symm)
    (e₁ : zt (s (s (s (s (s i))))) = wt (s (s (s (s (s i))))))
    (h₁ : η (s (s (s (s (s i))))) = eqToHom e₁.symm)
    (e₂ : zt (s (s i)) = P)
    (h₂ : η (s (s i)) = contractLeg (((eqToHom eZ ≫ a₀) ⊗ₘ (eqToHom ec ≫ b₀)) ≫
      ε_ x (xᘁ : DrinfeldCenter C)) (φ₀ ≫ eqToHom (congrArg₂ (· ⊗ ·) ec eP).symm) ≫
        eqToHom e₂.symm) :
    ∃ (F : A₀ ⊗ ((Z₀ ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ ((E₀ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) =
        (TreeShape.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))).block s wt i)
      (E : (TreeShape.block s zt (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i :
        DrinfeldCenter C) = A₀ ⊗ ((P₀ ⊗ 𝟙_ _) ⊗ ((E₀ ⊗ 𝟙_ _) ⊗ 𝟙_ _))),
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶
          A₀ ⊗ ((Z₀ ⊗ 𝟙_ _) ⊗ ((E₀ ⊗ 𝟙_ _) ⊗ 𝟙_ _))) {A W V : DrinfeldCenter C}
        (j₀ : A₀ ⟶ A) (j₁ : E₀ ⟶ W) (u : P₀ ⟶ V),
        (f ≫ eqToHom F) ≫
            TreeShape.blockMap s (η : ∀ y, wt y ⟶ zt y)
              (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i ≫
              eqToHom E ≫ pantsLegs j₀ u j₁ =
          (f ≫ pantsLegs j₀ a₀ j₁) ≫
            A ◁ (Pieces.bendEquiv k x V (φ₀ ≫ (b₀ ⊗ₘ u)) ▷ W) := by
  subst eA eE eZ eP ec
  refine ⟨rfl, by simp [TreeShape.block, TreeShape.last, e₀, e₁, e₂]; rfl,
    fun f A W V j₀ j₁ u => ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂ ⊢
  exact (congrArg (· ≫ _) (Category.comp_id f)).trans
    (blockMap_pantsLegs_left (k := k) s η i φ₀ b₀ u e₀ h₀ e₁ h₁ e₂ h₂ f j₀ j₁ _)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ c₀ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}
  {sgn₁ : Rm₁ → Bool} {TP : TreeShape}
  {arcs₁ segs₁ PU₁ PT₁ : List (List Rm₁)} {A₁ A₂ CL CR CU : List Rm₂}
  {cs₁ : List κ₁} {σ₁ p₁ : Rm₁ → Rm₁}
  {d₁ : Rm₁ → κ₁} {i₁ : κ₁} {cL cR cU : κ₂}

variable [Nonempty κ]
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {w : k} (hw : w ≠ 0)
  (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o₁ base₁)
  (hf₁ : IsFullSpine M₁ {f | Y₁ f = none} Γ₁)
  (hconn₁ : ∀ x y, M₁.component x = M₁.component y)
  (hχ₁ : ∀ x, M₁.componentEulerChar (M₁.component x) = 2)
  (hjoin₁ : ∀ u v, OnSpine M₁ Γ₁ u → OnSpine M₁ Γ₁ v → Relation.ReflTransGen
    (fun a b => ∃ d, M₁.edge d ∈ Γ₁ ∧ M₁.vert d = a ∧ M₁.vert (M₁.flip d) = b) u v)
  (hv₁ : M₁.vert (j₁ b₁) ≠ M₁.vert (M₁.flip (j₁ b₁)))
  (hpair₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b))
  (hpair₁' : ∀ b, pair₁ b = b → Y₁ (M₁.face (M₁.flip (j₁ b))) ≠ none)
  (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (.leaf TP) arcs₁ (i₁ :: cs₁) segs₁)
  (hPs₁ : (PU₁ ++ (S₁.side i₁).reverse :: PT₁).Perm (rimPaths S₁ arcs₁ (i₁ :: cs₁)))
  (hS₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁
    (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) b₁ (.leaf TP) σ₁ p₁ d₁)
  (hleaves₁ : ((TreeShape.leaf TP).leaves σ₁ b₁).map d₁ = i₁ :: cs₁) (hTP : TP ≠ .nil)
  (hsgn₁ : ∀ b, pair₁ b ≠ b → sgn₁ (pair₁ b) = !sgn₁ b) {P : DrinfeldCenter C}
  (hP : (TP.block σ₁ (fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b)))
    (σ₁ b₁) : DrinfeldCenter C) = P)
  (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o₂ base₂)
  (hf₂ : IsFullSpine M₂ {f | Y₂ f = none} Γ₂)
  (hconn₂ : ∀ x y, M₂.component x = M₂.component y)
  (hχ₂ : ∀ x, M₂.componentEulerChar (M₂.component x) = 2)
  (hjoin₂ : ∀ u v, OnSpine M₂ Γ₂ u → OnSpine M₂ Γ₂ v → Relation.ReflTransGen
    (fun a b => ∃ d, M₂.edge d ∈ Γ₂ ∧ M₂.vert d = a ∧ M₂.vert (M₂.flip d) = b) u v)
  (hv₂ : M₂.vert (j₂ b₂) ≠ M₂.vert (M₂.flip (j₂ b₂)))
  (hpair₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
  (hpair₂' : ∀ b, pair₂ b = b → Y₂ (M₂.face (M₂.flip (j₂ b))) ≠ none)
  (hR₂ : IsPantsRim S₂ pair₂ c₀ A₁ A₂ CL CR CU cL cR cU) (hb₂ : CU.head? = some b₂)
  (hCU : CU.tail ≠ [])

include hdim hr hw hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁' hrim₁ hPs₁ hS₁ hleaves₁ hTP hsgn₁
  hP hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hR₂ hb₂ hCU

open Classical in
/-- **Pants glued at the right leg.** -/
theorem IsBandIn.exists_value_tube_pants_right
    (π : S₂.colour cR ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {x : DrinfeldCenter C}
    (c₂ : S₂.colour cR ⟶ (xᘁ : DrinfeldCenter C)) (c₁ : S₁.colour i₁ ⟶ x)
    (hπ : π = (c₂ ⊗ₘ c₁) ≫ ε_ x (xᘁ : DrinfeldCenter C))
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ cR)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cR)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ cR)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ cR ∨ M₂.face (M₂.flip x) = disc₂ cR))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    let z : κ₂ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let z₁ : DrinfeldCenter C := treeColour (leftDualColours (fun i => some (S₁.colour i)) i₁)
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm)) (cs : List κ) (σ p : Rm → Rm)
      (d : Rm → κ) (sgn : Rm → Bool) (q₁ : Orientation M₁) (q₂ : Orientation M₂),
      IsSubdividedRim S pair b₀ (.leaf (.spike (.leaf .nil) (.spike (.spike TP .nil) .nil)))
        arcs cs segs ∧
      Ps.Perm (rimPaths S arcs cs) ∧
      Ps.map (·.map j) = (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
        [A₁, A₂, CL, CU].map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]] ∧
      cs.map (fun c => (disc c).1) =
        Sum.inr (disc₂ cU) :: Sum.inr (disc₂ cL) :: cs₁.map (fun c => Sum.inl (disc₁ c)) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀
        (.leaf (.spike (.leaf .nil) (.spike (.spike TP .nil) .nil))) σ p d ∧
      ((TreeShape.leaf (.spike (.leaf .nil) (.spike (.spike TP .nil) .nil))).leaves σ b₀).map d =
        cs ∧
      (∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b) ∧
      (∀ b, q₂.1 (M₂.flip (j₂ b)) = rimSign pair₂ [A₁, A₂] b) ∧
      (∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
        (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cR))).1
          ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
            (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cR))).flip (j b)) = sgn b) ∧
      j b₀ = Sum.inl (Sum.inr (j₂ b₂)) ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      (∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ cR)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cR))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none) ∧
      ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
      ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
      ∀ (φ : 𝟙_ (DrinfeldCenter C) ⟶ z₁ ⊗ P),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁
          (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) (TreeShape.leaf TP)
          (fun g θ => h₁.bandNet hs₁ g θ r w x₁) (z₁ ⊗ P)
          ((DrinfeldCenter.forget C).map φ) →
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶
          z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _))),
        IsBandTreeValue k r w S₂ pair₂ b₂ (rimSign pair₂ [A₁, A₂])
          (rimSides S₂ [A₁, A₂] [cL, cR, cU])
          (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)))
          (fun g θ => h₂.bandNet hs₂ g θ r w x₂)
          (z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map f) →
      ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)),
        IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps)
          (.leaf (.spike (.leaf .nil) (.spike (.spike TP .nil) .nil)))
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
              (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ cR)) (h₁.colour_eq i₁)
              (h₂.colour_eq cR) π r
              (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
          (z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map G) ∧
        ∀ {A W V : DrinfeldCenter C} (j₀ : z cU ⟶ A) (j₁ : z cL ⟶ W) (u : P ⟶ V),
          G ≫ pantsLegs j₀ j₁ u =
            (w ^ (CR.length - 1 + ((S₁.side i₁).length - 1)) *
              PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
            ((f ≫ pantsLegs j₀ j₁ ((leafColourIso (S₂.colour cR)).hom ≫ c₂)) ≫
              A ◁ (W ◁ Pieces.bendEquiv k x V
                (φ ≫ (((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ⊗ₘ u)))) := by
  intro z z₁
  have hne₂ : cU ≠ cR ∧ cL ≠ cR := by
    have := hR₂.subdivided.nodup_discs
    simp at this
    exact ⟨Ne.symm this.2, this.1.1⟩
  have : Nonempty κ₂ := ⟨cU⟩
  obtain ⟨sL, sR, sU⟩ := hR₂.side
  obtain ⟨hA₂, hL, hR, hU⟩ := hR₂.ne_nil
  obtain rfl : CL = (S₂.side cL).reverse := by rw [sL, List.reverse_reverse]
  obtain rfl : CR = (S₂.side cR).reverse := by rw [sR, List.reverse_reverse]
  obtain rfl : CU = (S₂.side cU).reverse := by rw [sU, List.reverse_reverse]
  obtain ⟨q₁, hq₁⟩ := h₁.exists_orientation_signs hpair₁ hpair₁' hsgn₁
  obtain ⟨q₂, hq₂⟩ := h₂.exists_orientation_signs hpair₂ hpair₂'
    (fun _ hb => hR₂.subdivided.rimSign_pair hb)
  have hrim₂ := hR₂.subdivided_outer hb₂
  obtain ⟨σ₂, p₂, d₂, hS₂, hleaves₂, -⟩ := hrim₂.exists_treePathShape_forall_perm
  have hPs₂ : ([A₁, A₂, (S₂.side cL).reverse] ++
      (S₂.side cR).reverse :: [(S₂.side cU).reverse]).Perm
      (rimPaths S₂ [A₁, A₂] [cU, cL, cR]) := by
    refine List.Perm.append_left [A₁, A₂] ?_
    exact (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_]))
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, (S₂.side cR).reverse.head? = some a₂ :=
    ⟨_, List.head?_eq_some_head hR⟩
  obtain ⟨ha₂', hd₂⟩ := hrim₂.disc_head hPs₂ (hS₂ _ hPs₂) hleaves₂ ha₂
  have hdl := hleaves₂
  simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq, and_true] at hdl
  obtain ⟨hdU, hdL, hdR⟩ := hdl
  have hU' : b₂ ≠ a₂ := fun e => hne₂.1 (by rw [← hdU, e, hd₂])
  have hL' : σ₂ (σ₂ b₂) ≠ a₂ := fun e => hne₂.2 (by rw [← hdL, e, hd₂])
  have hR' : σ₂ (σ₂ (σ₂ (σ₂ (σ₂ b₂)))) = a₂ := by
    simp only [TreeShape.leaves, TreeShape.last, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha₂'
    rcases ha₂' with e | e | e
    exacts [absurd e.symm hU', absurd e.symm hL', e.symm]
  have hgraft :
      TreeShape.graft σ₂ a₂ (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) TP b₂ =
      .leaf (.spike (.leaf .nil) (.spike (.spike TP .nil) .nil)) := by
    simp [TreeShape.graft, TreeShape.last, hU', hL', hR']
  obtain ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hPsj, hcs, hS, hl, hp, hj₀, hpair,
      hpair', hd₁, hd₂', hb, hval⟩ :=
    h₁.exists_bandTreeValue_tube_rims hdim r hr hw hs₁ hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁'
      hrim₁ hPs₁ hS₁ hleaves₁ hTP hq₁ h₂ hs₂ hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hrim₂ hPs₂
      (hS₂ _ hPs₂) hleaves₂
      (fun e => hne₂.1 (by
        have := List.inj_on_of_nodup_map hrim₂.nodup_circles (x := cU) (by simp) (y := cR)
          (by simp) (Option.some.inj e)
        exact this))
      ha₂ (by simpa [pathSides] using hCU) hq₂ π c₂ c₁ hπ h hs hΓ₁ hΓ₂ hΓt
  simp only [hgraft] at hrim hS hl
  rw [if_neg hU'] at hj₀
  refine ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, q₁, q₂, hrim, hPs, hPsj, ?_, hS, hl, hq₁, hq₂,
    hp, hj₀,
    hpair, hpair', fun x₁ hx₁ x₂ hx₂ φ hφ f hf => ?_⟩
  · simpa [hne₂.1, hne₂.2] using hcs
  set w₁ : Rm₁ → DrinfeldCenter C := fun b =>
    treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
  set w₂ : Rm₂ → DrinfeldCenter C := fun b =>
    treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
  have ec : w₁ b₁ = z₁ := congrArg (fun i => treeColour (leftDualColours
    (fun i => some (S₁.colour i)) i)) hd₁
  have eA : w₂ b₂ = z cU := congrArg z hdU
  have eE : w₂ (σ₂ (σ₂ b₂)) = z cL := congrArg z hdL
  have eZ : w₂ (σ₂ (σ₂ (σ₂ (σ₂ (σ₂ b₂))))) = z cR := congrArg z hdR
  have eF : z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ 𝟙_ _)) =
      TreeShape.block σ₂ w₂ (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) b₂ := by
    rw [← eA, ← eE, ← eZ]; rfl
  obtain ⟨η, hη, hη', hG⟩ := hval x₁ hx₁ x₂ hx₂ (φ ≫ eqToHom (congrArg₂ (· ⊗ ·) ec hP).symm)
    (hφ.cast _) (f ≫ eqToHom eF) (hf.cast eF)
  subst hR'
  obtain ⟨F, E, hlegs⟩ := glued_right (k := k) σ₂ η b₂ eA eE eZ hP ec φ
    ((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ((leafColourIso (S₂.colour cR)).hom ≫ c₂)
    (Function.update_of_ne hU' _ _) (hη' _ hU') (Function.update_of_ne hL' _ _) (hη' _ hL')
    (Function.update_self _ _ _) hη
  have hG' := hG.cast (hb.symm.trans E)
  refine ⟨_, Eq.mp (congrArg (fun T => IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) T _ _ _)
    hgraft) hG', fun {A W V} j₀ j₁ u => ?_⟩
  rw [← hlegs f j₀ j₁ u, List.length_reverse]
  exact smul_comp_eqToHom_comp _ _ _ hb (hb.symm.trans E) _

open Classical in
/-- **Pants glued at the left leg.** -/
theorem IsBandIn.exists_value_tube_pants_left
    (π : S₂.colour cL ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {x : DrinfeldCenter C}
    (c₂ : S₂.colour cL ⟶ (xᘁ : DrinfeldCenter C)) (c₁ : S₁.colour i₁ ⟶ x)
    (hπ : π = (c₂ ⊗ₘ c₁) ≫ ε_ x (xᘁ : DrinfeldCenter C))
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ cL)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cL)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ cL)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ cL ∨ M₂.face (M₂.flip x) = disc₂ cL))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    let z : κ₂ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let z₁ : DrinfeldCenter C := treeColour (leftDualColours (fun i => some (S₁.colour i)) i₁)
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm)) (cs : List κ) (σ p : Rm → Rm)
      (d : Rm → κ) (sgn : Rm → Bool) (q₁ : Orientation M₁) (q₂ : Orientation M₂),
      IsSubdividedRim S pair b₀ (.leaf (.spike (.spike TP .nil) (.spike (.leaf .nil) .nil)))
        arcs cs segs ∧
      Ps.Perm (rimPaths S arcs cs) ∧
      Ps.map (·.map j) = (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
        [A₁, A₂, CR, CU].map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]] ∧
      cs.map (fun c => (disc c).1) =
        Sum.inr (disc₂ cU) :: (cs₁.map (fun c => Sum.inl (disc₁ c)) ++ [Sum.inr (disc₂ cR)]) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀
        (.leaf (.spike (.spike TP .nil) (.spike (.leaf .nil) .nil))) σ p d ∧
      ((TreeShape.leaf (.spike (.spike TP .nil) (.spike (.leaf .nil) .nil))).leaves σ b₀).map d =
        cs ∧
      (∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b) ∧
      (∀ b, q₂.1 (M₂.flip (j₂ b)) = rimSign pair₂ [A₁, A₂] b) ∧
      (∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
        (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cL))).1
          ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
            (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cL))).flip (j b)) = sgn b) ∧
      j b₀ = Sum.inl (Sum.inr (j₂ b₂)) ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      (∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ cL)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cL))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none) ∧
      ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
      ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
      ∀ (φ : 𝟙_ (DrinfeldCenter C) ⟶ z₁ ⊗ P),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁
          (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) (TreeShape.leaf TP)
          (fun g θ => h₁.bandNet hs₁ g θ r w x₁) (z₁ ⊗ P)
          ((DrinfeldCenter.forget C).map φ) →
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶
          z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _))),
        IsBandTreeValue k r w S₂ pair₂ b₂ (rimSign pair₂ [A₁, A₂])
          (rimSides S₂ [A₁, A₂] [cL, cR, cU])
          (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)))
          (fun g θ => h₂.bandNet hs₂ g θ r w x₂)
          (z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map f) →
      ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ z cU ⊗ ((P ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)),
        IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps)
          (.leaf (.spike (.spike TP .nil) (.spike (.leaf .nil) .nil)))
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
              (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ cL)) (h₁.colour_eq i₁)
              (h₂.colour_eq cL) π r
              (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
          (z cU ⊗ ((P ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map G) ∧
        ∀ {A W V : DrinfeldCenter C} (j₀ : z cU ⟶ A) (j₁ : z cR ⟶ W) (u : P ⟶ V),
          G ≫ pantsLegs j₀ u j₁ =
            (w ^ (CL.length - 1 + ((S₁.side i₁).length - 1)) *
              PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
            ((f ≫ pantsLegs j₀ ((leafColourIso (S₂.colour cL)).hom ≫ c₂) j₁) ≫
              A ◁ (Pieces.bendEquiv k x V
                (φ ≫ (((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ⊗ₘ u)) ▷ W)) := by
  intro z z₁
  have hne₂ : cU ≠ cL ∧ cR ≠ cL := by
    have := hR₂.subdivided.nodup_discs
    simp at this
    exact ⟨Ne.symm this.1.2, Ne.symm this.1.1⟩
  have : Nonempty κ₂ := ⟨cU⟩
  obtain ⟨sL, sR, sU⟩ := hR₂.side
  obtain ⟨hA₂, hL, hR, hU⟩ := hR₂.ne_nil
  obtain rfl : CL = (S₂.side cL).reverse := by rw [sL, List.reverse_reverse]
  obtain rfl : CR = (S₂.side cR).reverse := by rw [sR, List.reverse_reverse]
  obtain rfl : CU = (S₂.side cU).reverse := by rw [sU, List.reverse_reverse]
  obtain ⟨q₁, hq₁⟩ := h₁.exists_orientation_signs hpair₁ hpair₁' hsgn₁
  obtain ⟨q₂, hq₂⟩ := h₂.exists_orientation_signs hpair₂ hpair₂'
    (fun _ hb => hR₂.subdivided.rimSign_pair hb)
  have hrim₂ := hR₂.subdivided_outer hb₂
  obtain ⟨σ₂, p₂, d₂, hS₂, hleaves₂, -⟩ := hrim₂.exists_treePathShape_forall_perm
  have hPs₂ : ([A₁, A₂] ++
      (S₂.side cL).reverse :: [(S₂.side cR).reverse, (S₂.side cU).reverse]).Perm
      (rimPaths S₂ [A₁, A₂] [cU, cL, cR]) := by
    refine List.Perm.append_left [A₁, A₂] ?_
    exact (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_]))
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, (S₂.side cL).reverse.head? = some a₂ :=
    ⟨_, List.head?_eq_some_head hL⟩
  obtain ⟨ha₂', hd₂⟩ := hrim₂.disc_head hPs₂ (hS₂ _ hPs₂) hleaves₂ ha₂
  have hdl := hleaves₂
  simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq, and_true] at hdl
  obtain ⟨hdU, hdL, hdR⟩ := hdl
  have hU' : b₂ ≠ a₂ := fun e => hne₂.1 (by rw [← hdU, e, hd₂])
  have hL' : σ₂ (σ₂ (σ₂ (σ₂ (σ₂ b₂)))) ≠ a₂ := fun e => hne₂.2 (by rw [← hdR, e, hd₂])
  have hR' : σ₂ (σ₂ b₂) = a₂ := by
    simp only [TreeShape.leaves, TreeShape.last, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha₂'
    rcases ha₂' with e | e | e
    exacts [absurd e.symm hU', e.symm, absurd e.symm hL']
  have hgraft :
      TreeShape.graft σ₂ a₂ (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) TP b₂ =
      .leaf (.spike (.spike TP .nil) (.spike (.leaf .nil) .nil)) := by
    rw [← hR'] at hU' hL' ⊢
    simp [TreeShape.graft, TreeShape.last, hU', hL']
  obtain ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hPsj, hcs, hS, hl, hp, hj₀, hpair,
      hpair', hd₁, hd₂', hb, hval⟩ :=
    h₁.exists_bandTreeValue_tube_rims hdim r hr hw hs₁ hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁'
      hrim₁ hPs₁ hS₁ hleaves₁ hTP hq₁ h₂ hs₂ hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hrim₂ hPs₂
      (hS₂ _ hPs₂) hleaves₂
      (fun e => hne₂.1 (by
        have := List.inj_on_of_nodup_map hrim₂.nodup_circles (x := cU) (by simp) (y := cL)
          (by simp) (Option.some.inj e)
        exact this))
      ha₂ (by simp [pathSides] at hCU ⊢; exact fun _ => hCU) hq₂ π c₂ c₁ hπ h hs hΓ₁ hΓ₂ hΓt
  simp only [hgraft] at hrim hS hl
  rw [if_neg hU'] at hj₀
  refine ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, q₁, q₂, hrim, hPs, hPsj, ?_, hS, hl, hq₁, hq₂,
    hp, hj₀,
    hpair, hpair', fun x₁ hx₁ x₂ hx₂ φ hφ f hf => ?_⟩
  · simpa [hne₂.1, hne₂.2] using hcs
  set w₁ : Rm₁ → DrinfeldCenter C := fun b =>
    treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
  set w₂ : Rm₂ → DrinfeldCenter C := fun b =>
    treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
  have ec : w₁ b₁ = z₁ := congrArg (fun i => treeColour (leftDualColours
    (fun i => some (S₁.colour i)) i)) hd₁
  have eA : w₂ b₂ = z cU := congrArg z hdU
  have eE : w₂ (σ₂ (σ₂ (σ₂ (σ₂ (σ₂ b₂))))) = z cR := congrArg z hdR
  have eZ : w₂ (σ₂ (σ₂ b₂)) = z cL := congrArg z hdL
  have eF : z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ 𝟙_ _)) =
      TreeShape.block σ₂ w₂ (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) b₂ := by
    rw [← eA, ← eE, ← eZ]; rfl
  obtain ⟨η, hη, hη', hG⟩ := hval x₁ hx₁ x₂ hx₂ (φ ≫ eqToHom (congrArg₂ (· ⊗ ·) ec hP).symm)
    (hφ.cast _) (f ≫ eqToHom eF) (hf.cast eF)
  subst hR'
  obtain ⟨F, E, hlegs⟩ := glued_left (k := k) σ₂ η b₂ eA eE eZ hP ec φ
    ((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ((leafColourIso (S₂.colour cL)).hom ≫ c₂)
    (Function.update_of_ne hU' _ _) (hη' _ hU') (Function.update_of_ne hL' _ _) (hη' _ hL')
    (Function.update_self _ _ _) hη
  have hG' := hG.cast (hb.symm.trans E)
  refine ⟨_, Eq.mp (congrArg (fun T => IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) T _ _ _)
    hgraft) hG', fun {A W V} j₀ j₁ u => ?_⟩
  rw [← hlegs f j₀ j₁ u, List.length_reverse]
  exact smul_comp_eqToHom_comp _ _ _ hb (hb.symm.trans E) _


end Value

end ShortProofs.TuraevViroExtended

end
