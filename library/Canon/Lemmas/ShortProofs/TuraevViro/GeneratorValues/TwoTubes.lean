/-
The tree value of three parts glued along two tubes.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeGlue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeRims
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeSigns

/-!
# Two tubes at the legs of pants

A part is glued at the right leg of pants, giving a surface `MT`; a third part is glued at the
left leg of this surface.  With the values of the three parts, the band on the second tube has the
value of the pants followed at both legs by the bent values of the two parts.

## Main results

* `IsBandIn.exists_value_twoTubes`: **three parts along two tubes.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Casts

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The colour of a leaf along equal colours. -/
theorem eqToHom_leafColourIso {Z Z' W : DrinfeldCenter C} (e : Z = Z') (g : Z ⟶ W)
    (e' : (treeColour (some (ᘁZ' : DrinfeldCenter C)) : DrinfeldCenter C) =
      treeColour (some (ᘁZ : DrinfeldCenter C))) :
    eqToHom e' ≫ (leafColourIso Z).hom ≫ g = (leafColourIso Z').hom ≫ eqToHom e.symm ≫ g := by
  subst e
  exact (Category.id_comp _).trans (congrArg ((leafColourIso Z).hom ≫ ·) (Category.id_comp g).symm)

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] in
/-- Legs after morphisms moved along equal objects. -/
theorem eqToHom_comp_pantsLegs {A A₀ A' B B₀ B' D D' : DrinfeldCenter C} (eA : A = A₀)
    (eB : B = B₀) (e : A ⊗ ((B ⊗ 𝟙_ _) ⊗ ((D ⊗ 𝟙_ _) ⊗ 𝟙_ (DrinfeldCenter C))) =
      A₀ ⊗ ((B₀ ⊗ 𝟙_ _) ⊗ ((D ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (a : A₀ ⟶ A') (b : B₀ ⟶ B') (d : D ⟶ D') :
    eqToHom e ≫ pantsLegs a b d = pantsLegs (eqToHom eA ≫ a) (eqToHom eB ≫ b) d := by
  subst eA eB
  simp

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] in
/-- The legs of a left leaf after morphisms moved along equal objects. -/
theorem eqToHom_comp_leftLegs {A A₀ A' B B₀ B' X X' : DrinfeldCenter C} (eA : A = A₀)
    (eB : B = B₀) (e : A ⊗ ((B ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ X) = A₀ ⊗ ((B₀ ⊗ 𝟙_ _) ⊗ X))
    (a : A₀ ⟶ A') (b : B₀ ⟶ B') (d : X ⟶ X') :
    eqToHom e ≫ (a ⊗ₘ (((ρ_ B₀).hom ≫ b) ⊗ₘ d)) =
      (eqToHom eA ≫ a) ⊗ₘ (((ρ_ B).hom ≫ eqToHom eB ≫ b) ⊗ₘ d) := by
  subst eA eB
  simp

end Casts

section Value

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ Rm₃ RmA κ κ₁ κ₂ κ₃ κA : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Finite Rm₃]
  [Finite RmA] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] [Fintype κ₃] [Fintype κA] [Nonempty κ] [Nonempty κA]
  {S : BandShape C Rm κ} {SA : BandShape C RmA κA} {S₃ : BandShape C Rm₃ κ₃} 
  {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ c₀ : Rm₂}
  {pair₃ : Rm₃ → Rm₃} {b₃ : Rm₃}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ DT VT ET FT : Type t} [Finite D₁] [Finite D₂] [Finite D₃]
  [Finite DT] {M₃ : CombinatorialMapB D₃ V₃ E₃ F₃} {MT : CombinatorialMapB DT VT ET FT}
  {o₃ : Orientation M₃} {oT : Orientation MT}
  {base₃ : {b : F₃ → D₃ // ∀ f, M₃.face (b f) = f}}
  {baseT : {b : FT → DT // ∀ f, MT.face (b f) = f}}
  {Y₃ : F₃ → Option (Center C)} {YT : FT → Option (Center C)} {Γ₃ : Set E₃} {ΓT : Set ET}
  {j₃ : Rm₃ → D₃} {jT : RmA → DT} {disc₃ : κ₃ → F₃} {discT : κA → FT}
  {sgn₃ : Rm₃ → Bool} {TP₃ : TreeShape} {arcs₃ segs₃ PU₃ PT₃ : List (List Rm₃)}
  {cs₃ : List κ₃} {σ₃ p₃ : Rm₃ → Rm₃} {d₃ : Rm₃ → κ₃} {i₃ : κ₃}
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

variable (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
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

variable (h₃ : IsBandIn S₃ M₃ o₃ base₃ Y₃ Γ₃ j₃ disc₃) (hs₃ : h₃.cutRim.IsCutSphere k C o₃ base₃)
  (hf₃ : IsFullSpine M₃ {f | Y₃ f = none} Γ₃)
  (hconn₃ : ∀ x y, M₃.component x = M₃.component y)
  (hχ₃ : ∀ x, M₃.componentEulerChar (M₃.component x) = 2)
  (hjoin₃ : ∀ u v, OnSpine M₃ Γ₃ u → OnSpine M₃ Γ₃ v → Relation.ReflTransGen
    (fun a b => ∃ d, M₃.edge d ∈ Γ₃ ∧ M₃.vert d = a ∧ M₃.vert (M₃.flip d) = b) u v)
  (hv₃ : M₃.vert (j₃ b₃) ≠ M₃.vert (M₃.flip (j₃ b₃)))
  (hpair₃ : ∀ b, pair₃ b ≠ b → M₃.flip (j₃ b) = j₃ (pair₃ b))
  (hpair₃' : ∀ b, pair₃ b = b → Y₃ (M₃.face (M₃.flip (j₃ b))) ≠ none)
  (hrim₃ : IsSubdividedRim S₃ pair₃ b₃ (.leaf TP₃) arcs₃ (i₃ :: cs₃) segs₃)
  (hPs₃ : (PU₃ ++ (S₃.side i₃).reverse :: PT₃).Perm (rimPaths S₃ arcs₃ (i₃ :: cs₃)))
  (hS₃ : IsTreePathShape { S₃ with sign := sgn₃ } pair₃
    (pathSides (PU₃ ++ (S₃.side i₃).reverse :: PT₃)) b₃ (.leaf TP₃) σ₃ p₃ d₃)
  (hleaves₃ : ((TreeShape.leaf TP₃).leaves σ₃ b₃).map d₃ = i₃ :: cs₃) (hTP₃ : TP₃ ≠ .nil)
  (hsgn₃ : ∀ b, pair₃ b ≠ b → sgn₃ (pair₃ b) = !sgn₃ b) {P₃ : DrinfeldCenter C}
  (hP₃ : (TP₃.block σ₃ (fun b => treeColour (leftDualColours (fun i => some (S₃.colour i)) (d₃ b)))
    (σ₃ b₃) : DrinfeldCenter C) = P₃)

include hdim hr hw hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁' hrim₁ hPs₁ hS₁ hleaves₁ hTP hsgn₁
  hP hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hR₂ hb₂ hCU hf₃ hconn₃ hχ₃ hjoin₃ hv₃ hpair₃
  hpair₃' hrim₃ hPs₃ hS₃ hleaves₃ hTP₃ hsgn₃ hP₃

open Classical in
/-- **Three parts along two tubes**: a part at the right leg of pants, then one at the left. -/
theorem IsBandIn.exists_value_twoTubes
    (πA : S₂.colour cR ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {xA : DrinfeldCenter C}
    (c₂ : S₂.colour cR ⟶ (xAᘁ : DrinfeldCenter C)) (c₁ : S₁.colour i₁ ⟶ xA)
    (hπA : πA = (c₂ ⊗ₘ c₁) ≫ ε_ xA (xAᘁ : DrinfeldCenter C))
    {ΓA : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {jA : RmA → (D₁ ⊕ D₂) ⊕ Bool}
    {discA : κA → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ cR)}}
    (hA : IsBandIn SA (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cR)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ cR)) (Sum.elim Y₁ Y₂)) ΓA jA discA)
    (hsA : hA.cutRim.IsCutSphere k C _ _)
    (hΓA₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ ΓA ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓA₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ ΓA ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ cR ∨ M₂.face (M₂.flip x) = disc₂ cR))
    (hΓAt : Sum.inr PUnit.unit ∈ ΓA)
    (hT : IsBandIn SA MT oT baseT YT ΓT jT discT) (hsT : hT.cutRim.IsCutSphere k C oT baseT)
    (hfT : IsFullSpine MT {f | YT f = none} ΓT)
    (hconnT : ∀ x y, MT.component x = MT.component y)
    (hχT : ∀ x, MT.componentEulerChar (MT.component x) = 2)
    (hjoinT : ∀ u v, OnSpine MT ΓT u → OnSpine MT ΓT v → Relation.ReflTransGen
      (fun a b => ∃ d, MT.edge d ∈ ΓT ∧ MT.vert d = a ∧ MT.vert (MT.flip d) = b) u v)
    (hvT : ∀ b, MT.vert (jT b) ≠ MT.vert (MT.flip (jT b)))
    (hflipT : ∀ b b', Sum.map (Sum.map M₁.flip M₂.flip) not (jA b) = jA b' →
      MT.flip (jT b) = jT b') {iL : κA} (hiL : (discA iL).1 = Sum.inr (disc₂ cL))
    (πB : SA.colour iL ⊗ S₃.colour i₃ ⟶ 𝟙_ (Center C)) {xB : DrinfeldCenter C}
    (cT : SA.colour iL ⟶ (xBᘁ : DrinfeldCenter C)) (c₃ : S₃.colour i₃ ⟶ xB)
    (hπB : πB = (cT ⊗ₘ c₃) ≫ ε_ xB (xBᘁ : DrinfeldCenter C))
    {Γ : Set ((E₃ ⊕ ET) ⊕ PUnit.{t + 1})} {j : Rm → (D₃ ⊕ DT) ⊕ Bool}
    {disc : κ → {a : F₃ ⊕ FT // a ≠ Sum.inr (discT iL)}}
    (h : IsBandIn S (tubeMap (sumMap M₃ MT) ⟨sumBase base₃.1 baseT.1,
        face_sumBase base₃.2 baseT.2⟩ (Sum.inl_ne_inr (a := disc₃ i₃) (b := discT iL)))
      (tubeOrientation _ (sumOrientation o₃ oT) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₃ i₃)) (Sum.inr (discT iL)) (Sum.elim Y₃ YT)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓB₃ : ∀ x, Sum.inl (Sum.inl (M₃.edge x)) ∈ Γ ↔ M₃.edge x ∈ Γ₃ ∧
      ¬(M₃.face x = disc₃ i₃ ∨ M₃.face (M₃.flip x) = disc₃ i₃))
    (hΓBT : ∀ x, Sum.inl (Sum.inr (MT.edge x)) ∈ Γ ↔ MT.edge x ∈ ΓT ∧
      ¬(MT.face x = discT iL ∨ MT.face (MT.flip x) = discT iL))
    (hΓBt : Sum.inr PUnit.unit ∈ Γ) :
    let z : κ₂ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let z₁ : DrinfeldCenter C := treeColour (leftDualColours (fun i => some (S₁.colour i)) i₁)
    let z₃ : DrinfeldCenter C := treeColour (leftDualColours (fun i => some (S₃.colour i)) i₃)
    ∃ (eL : SA.colour iL = S₂.colour cL) (iU : κA) (bA : RmA) (cs' : List κA)
      (PU PT : List (List RmA)),
      (discA iU).1 = Sum.inr (disc₂ cU) ∧ jA bA = Sum.inl (Sum.inr (j₂ b₂)) ∧
      cs'.map (fun c => (discA c).1) = cs₁.map (fun c => Sum.inl (disc₁ c)) ∧
      (PU ++ (SA.side iL).reverse :: PT).map (·.map jA) =
        (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
          [A₁, A₂, CL, CU].map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]] ∧
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm)) (cs : List κ) (σ p : Rm → Rm)
      (d : Rm → κ) (sgn : Rm → Bool),
      IsSubdividedRim S pair b₀ (.leaf (.spike (.spike TP₃ .nil) (.spike (.spike TP .nil) .nil)))
        arcs cs segs ∧
      Ps.Perm (rimPaths S arcs cs) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀
        (.leaf (.spike (.spike TP₃ .nil) (.spike (.spike TP .nil) .nil))) σ p d ∧
      ((∀ a ∈ pathSides (PU₁ ++ PT₁), sgn₁ a = false) →
        (∀ a ∈ pathSides (PU₃ ++ PT₃), sgn₃ a = false) → ∀ a ∈ pathSides Ps, sgn a = false) ∧
      ((TreeShape.leaf (.spike (.spike TP₃ .nil) (.spike (.spike TP .nil) .nil))).leaves σ b₀).map
        d = cs ∧
      j b₀ = Sum.inl (Sum.inr (jT bA)) ∧
      cs.map (fun c => (disc c).1) = Sum.inr (discT iU) ::
        (cs₃.map (fun c => Sum.inl (disc₃ c)) ++ cs'.map (fun c => Sum.inr (discT c))) ∧
      Ps.map (·.map j) = (PU₃ ++ PT₃).map (·.map fun b => Sum.inl (Sum.inl (j₃ b))) ++
        (PU ++ PT).map (·.map fun b => Sum.inl (Sum.inr (jT b))) ++ [[Sum.inr true]] ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₃.flip MT.flip) not (j b) = j (pair b)) ∧
      ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
      ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
      ∀ x₃ ∈ fixedNets k M₃ o₃ base₃.1 (leftDualColours Y₃),
      ∀ xT ∈ fixedNets k MT oT baseT.1 (leftDualColours YT),
      (∀ g θ, hT.bandNet hsT g θ r w xT = hA.bandNet hsA g θ r w
        (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
          (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ cR)) (h₁.colour_eq i₁)
          (h₂.colour_eq cR) πA r
          (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
            (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂))) →
      ∀ (φ : 𝟙_ (DrinfeldCenter C) ⟶ z₁ ⊗ P),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁
          (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) (TreeShape.leaf TP)
          (fun g θ => h₁.bandNet hs₁ g θ r w x₁) (z₁ ⊗ P)
          ((DrinfeldCenter.forget C).map φ) →
      ∀ (φ₃ : 𝟙_ (DrinfeldCenter C) ⟶ z₃ ⊗ P₃),
        IsBandTreeValue k r w S₃ pair₃ b₃ sgn₃
          (pathSides (PU₃ ++ (S₃.side i₃).reverse :: PT₃)) (TreeShape.leaf TP₃)
          (fun g θ => h₃.bandNet hs₃ g θ r w x₃) (z₃ ⊗ P₃)
          ((DrinfeldCenter.forget C).map φ₃) →
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶
          z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _))),
        IsBandTreeValue k r w S₂ pair₂ b₂ (rimSign pair₂ [A₁, A₂])
          (rimSides S₂ [A₁, A₂] [cL, cR, cU])
          (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)))
          (fun g θ => h₂.bandNet hs₂ g θ r w x₂)
          (z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map f) →
      ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ z cU ⊗ ((P₃ ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)),
        IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps)
          (.leaf (.spike (.spike TP₃ .nil) (.spike (.spike TP .nil) .nil)))
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation o₃ oT) Sum.inl_ne_inr (Sum.elim Y₃ YT) k
              (f := Sum.inl (disc₃ i₃)) (g := Sum.inr (discT iL)) (h₃.colour_eq i₃)
              (hT.colour_eq iL) πB r
              (netUnion (isUnion_sumMap o₃ oT base₃.1 baseT.1)
                (Y := leftDualColours (Sum.elim Y₃ YT)) (fun _ => rfl) (fun _ => rfl) k x₃ xT)))
          (z cU ⊗ ((P₃ ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map G) ∧
        ∀ {A W V : DrinfeldCenter C} (j₀ : z cU ⟶ A) (u₃ : P₃ ⟶ W) (u : P ⟶ V),
          G ≫ pantsLegs j₀ u₃ u =
            ((w ^ (CR.length - 1 + ((S₁.side i₁).length - 1)) *
              PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
            (w ^ (CL.length - 1 + ((S₃.side i₃).length - 1)) *
              PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out))) •
            ((f ≫ pantsLegs j₀ ((leafColourIso (S₂.colour cL)).hom ≫ eqToHom eL.symm ≫ cT)
                ((leafColourIso (S₂.colour cR)).hom ≫ c₂)) ≫
              A ◁ (Pieces.bendEquiv k xB W
                  (φ₃ ≫ (((leafColourIso (S₃.colour i₃)).hom ≫ c₃) ⊗ₘ u₃)) ⊗ₘ
                Pieces.bendEquiv k xA V
                  (φ ≫ (((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ⊗ₘ u)))) := by
  intro z z₁ z₃
  obtain ⟨pairA, bA, arcsA, segsA, PsA, csA, σA, pA, dA, sgnA, q₁, q₂, hrimA, hPsA, hPsAj, hcsA,
      hSA, hlA, hq₁, hq₂, hpA, hjA, hpairA, -, hvalA⟩ :=
    h₁.exists_value_tube_pants_right hdim r hr hw hs₁ hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁'
      hrim₁ hPs₁ hS₁ hleaves₁ hTP hsgn₁ hP h₂ hs₂ hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hR₂
      hb₂ hCU πA c₂ c₁ hπA hA hsA hΓA₁ hΓA₂ hΓAt
  obtain ⟨iU, iL', cs', PU, PT, rfl, rfl, hPT, hU, hL, eU, eL, hlen, hX⟩ :=
    h₁.exists_leftLeaf_of_pants_right h₂ hleaves₁ hP hR₂.side.1 hCU hA hPsAj hcsA hlA
  obtain rfl : iL' = iL := hA.disc_injective (Subtype.ext (hL.trans hiL.symm))
  obtain ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, q₃, qT, hrim, hPs, hPsj, hcs, hS, hl, hq₃,
      hqT, hp, hj₀, hpair, -, hval⟩ :=
    h₃.exists_value_tube_leftLeaf hdim r hr hw hs₃ hf₃ hconn₃ hχ₃ hjoin₃ hv₃ hpair₃ hpair₃'
      hrim₃ hPs₃ hS₃ hleaves₃ hTP₃ hsgn₃ hP₃ hT hsT hfT hconnT hχT hjoinT (hvT bA)
      (fun b hb => hflipT b _ (hpairA b hb)) (fun b hb => hT.colour_flip_ne_none hrimA hb)
      hrimA hPsA hSA hlA (fun b hb => sgn_pair_of_orientation _ hpA (hpairA b hb)) hPT hX
      πB cT c₃ hπB h hs hΓB₃ hΓBT hΓBt
  have hsign : (∀ a ∈ pathSides (PU₁ ++ PT₁), sgn₁ a = false) →
      (∀ a ∈ pathSides (PU₃ ++ PT₃), sgn₃ a = false) → ∀ a ∈ pathSides Ps, sgn a = false :=
    fun h₁ h₃ a ha => sign_eq_false_of_tube hPsj hq₃ hqT hp h₃ (fun b hb =>
      sign_eq_false_of_tube hPsAj hq₁ hq₂ hpA h₁ (fun c hc =>
        hR₂.subdivided.rimSign_eq_false (fun A hA => by
          obtain ⟨sL, sR, sU⟩ := hR₂.side
          simp only [rimPaths, List.map_cons, List.map_nil, sL, sR, sU, List.reverse_reverse]
          revert hA
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append]
          tauto) hc)
        (by
          simp only [pathSides, List.map_append, List.map_cons, List.flatten_append,
            List.flatten_cons, List.mem_append] at hb ⊢
          tauto)) ha
  refine ⟨eL, iU, bA, cs', PU, PT, hU, hjA,
    by simpa using (List.cons.inj (List.cons.inj hcsA).2).2,
    hPsAj, pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hS, hsign, hl, hj₀, hcs, hPsj,
    hpair,
    fun x₁ hx₁ x₂ hx₂ x₃ hx₃ xT hxT hx φ hφ φ₃ hφ₃ f hf => ?_⟩
  obtain ⟨GA, hGA, hGA'⟩ := hvalA x₁ hx₁ x₂ hx₂ φ hφ f hf
  have ezU : z cU = treeColour (leftDualColours (fun i => some (SA.colour i)) iU) :=
    congrArg (fun Z : Center C => treeColour (leftDualColours (fun _ : κ₂ => some Z) cU))
      eU.symm
  have ezL : z cL = treeColour (leftDualColours (fun i => some (SA.colour i)) iL') :=
    congrArg (fun Z : Center C => treeColour (leftDualColours (fun _ : κ₂ => some Z) cL))
      eL.symm
  have eB : z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ (DrinfeldCenter C))) =
      (treeColour (leftDualColours (fun i => some (SA.colour i)) iU) : DrinfeldCenter C) ⊗
        (((treeColour (leftDualColours (fun i => some (SA.colour i)) iL') : DrinfeldCenter C) ⊗
          𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)) := by
    rw [ezU, ezL]
    rfl
  obtain ⟨G, hG, hG'⟩ := hval x₃ hx₃ xT hxT φ₃ hφ₃ (GA ≫ eqToHom eB) (by
    simp only [hx]
    exact hGA.cast eB)
  refine ⟨G ≫ eqToHom (congrArg (fun X => X ⊗ ((P₃ ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _))) ezU.symm),
    hG.cast _, fun {A W V} j₀ u₃ u => ?_⟩
  rw [Category.assoc, eqToHom_comp_pantsLegs ezU.symm rfl, eqToHom_refl, Category.id_comp]
  refine (hG' (eqToHom ezU.symm ≫ j₀) u₃ ((ρ_ (P ⊗ 𝟙_ _)).hom ≫ (ρ_ P).hom ≫ u)).trans ?_
  have hlegs := eqToHom_comp_leftLegs ezU ezL eB (eqToHom ezU.symm ≫ j₀)
    ((leafColourIso (SA.colour iL')).hom ≫ cT)
    ((ρ_ (P ⊗ 𝟙_ (DrinfeldCenter C))).hom ≫ (ρ_ P).hom ≫ u)
  rw [← Category.assoc (eqToHom ezU)] at hlegs
  erw [eqToHom_trans, eqToHom_refl, Category.id_comp, eqToHom_leafColourIso eL ] at hlegs
  erw [Category.assoc GA, hlegs]
  erw [hGA' j₀ ((leafColourIso (S₂.colour cL)).hom ≫ eqToHom eL.symm ≫ cT) u]
  rw [hlen, ← List.length_reverse (as := S₂.side cL)]
  rw [show (S₂.side cL).reverse = CL by rw [hR₂.side.1, List.reverse_reverse], Linear.smul_comp,
    smul_smul, mul_comm]
  refine congrArg (_ • ·) ?_
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def']

end Value

end ShortProofs.TuraevViroExtended

end
