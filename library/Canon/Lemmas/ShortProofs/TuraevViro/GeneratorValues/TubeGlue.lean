/-
The tree value of a band on a tube between two bands with subdivided rims.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeShape

/-!
# Bent values of rims glued along a tube

Two parts have bands with subdivided rims, the first read from the circle at its end of the tube.
Then the band on the tube has the subdivided rim of the grafted tree, and on it the second value
followed at the leaf of the tube by the mate of the first one.

## Main results

* `IsSubdividedRim.disc_head`: the disc of a leaf is that of its circle.
* `IsBandIn.exists_bandTreeValue_tube_rims`: **the value on the tube from the rims of the parts.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace IsSubdividedRim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t} [Finite Rm]
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs Ps : List (List Rm)} {cs : List κ} {σ p : Rm → Rm} {d : Rm → κ} {sgn : Rm → Bool}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

/-- The first side of the circle of each disc is a leaf, and the disc of the leaf is that disc. -/
theorem disc_head (hPs : Ps.Perm (rimPaths S arcs cs))
    (hS : IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ T σ p d)
    (hd : (T.leaves σ b₀).map d = cs) {c : κ} {a : Rm}
    (ha : (S.side c).reverse.head? = some a) : a ∈ T.leaves σ b₀ ∧ d a = c := by
  rw [h.segWord.leaves_eq b₀ (h.iterate_eq hPs hS), List.map_map] at hd ⊢
  rw [List.map_map] at hd
  have e : (S.side c).reverse.headD b₀ = a := by
    rw [List.headD_eq_head?_getD, ha]
    rfl
  refine ⟨List.mem_map.2 ⟨c, h.covered c, e⟩, e ▸ ?_⟩
  exact List.map_eq_map_iff.1 (hd.trans (List.map_id cs).symm) c (h.covered c)

end IsSubdividedRim

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ a₂ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ q₁ : Orientation M₁} {o₂ q₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}
  {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool} {TP TQ : TreeShape}
  {arcs₁ segs₁ PU₁ PT₁ : List (List Rm₁)} {arcs₂ segs₂ PU₂ PT₂ : List (List Rm₂)}
  {cs₁ : List κ₁} {cs₂ : List κ₂} {σ₁ p₁ : Rm₁ → Rm₁} {σ₂ p₂ : Rm₂ → Rm₂}
  {d₁ : Rm₁ → κ₁} {d₂ : Rm₂ → κ₂} {i₁ : κ₁} {i₂ : κ₂}

open Classical in
/-- **The value on a tube from the rims of the parts**, in the centre. -/
theorem IsBandIn.exists_bandTreeValue_tube_rims [Nonempty κ]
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
    (hq₁ : ∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b)
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o₂ base₂)
    (hf₂ : IsFullSpine M₂ {f | Y₂ f = none} Γ₂)
    (hconn₂ : ∀ x y, M₂.component x = M₂.component y)
    (hχ₂ : ∀ x, M₂.componentEulerChar (M₂.component x) = 2)
    (hjoin₂ : ∀ u v, OnSpine M₂ Γ₂ u → OnSpine M₂ Γ₂ v → Relation.ReflTransGen
      (fun a b => ∃ d, M₂.edge d ∈ Γ₂ ∧ M₂.vert d = a ∧ M₂.vert (M₂.flip d) = b) u v)
    (hv₂ : M₂.vert (j₂ b₂) ≠ M₂.vert (M₂.flip (j₂ b₂)))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y₂ (M₂.face (M₂.flip (j₂ b))) ≠ none)
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ TQ arcs₂ cs₂ segs₂)
    (hPs₂ : (PU₂ ++ (S₂.side i₂).reverse :: PT₂).Perm (rimPaths S₂ arcs₂ cs₂))
    (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂
      (pathSides (PU₂ ++ (S₂.side i₂).reverse :: PT₂)) b₂ TQ σ₂ p₂ d₂)
    (hleaves₂ : (TQ.leaves σ₂ b₂).map d₂ = cs₂)
    (hhead₂ : segs₂.head? ≠ some (S₂.side i₂).reverse)
    (ha₂ : (S₂.side i₂).reverse.head? = some a₂) (hT₂ : pathSides PT₂ ≠ [])
    (hq₂ : ∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b)
    (π : S₂.colour i₂ ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {x : DrinfeldCenter C}
    (c₂ : S₂.colour i₂ ⟶ (xᘁ : DrinfeldCenter C)) (c₁ : S₁.colour i₁ ⟶ x)
    (hπ : π = (c₂ ⊗ₘ c₁) ≫ ε_ x (xᘁ : DrinfeldCenter C))
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ i₂)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm)) (cs : List κ) (σ p : Rm → Rm)
      (d : Rm → κ) (sgn : Rm → Bool),
      IsSubdividedRim S pair b₀ (TQ.graft σ₂ a₂ TP b₂) arcs cs segs ∧
      Ps.Perm (rimPaths S arcs cs) ∧
      Ps.map (·.map j) = (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
        (PU₂ ++ PT₂).map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]] ∧
      cs.map (fun c => (disc c).1) = cs₂.flatMap (fun c =>
        if c = i₂ then cs₁.map (fun c => Sum.inl (disc₁ c)) else [Sum.inr (disc₂ c)]) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ (TQ.graft σ₂ a₂ TP b₂)
        σ p d ∧
      ((TQ.graft σ₂ a₂ TP b₂).leaves σ b₀).map d = cs ∧
      (∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
        (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
          ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
            (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b)) = sgn b) ∧
      j b₀ = (if b₂ = a₂ then Sum.inr true else Sum.inl (Sum.inr (j₂ b₂))) ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      (∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none) ∧
      ∃ (hd₁ : d₁ b₁ = i₁) (hd₂ : d₂ a₂ = i₂),
      let w₁ : Rm₁ → DrinfeldCenter C := fun b =>
        treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
      let w₂ : Rm₂ → DrinfeldCenter C := fun b =>
        treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
      let B₁ : DrinfeldCenter C := TP.block σ₁ w₁ (σ₁ b₁)
      let z : Rm₂ → DrinfeldCenter C := Function.update w₂ a₂ B₁
      let BG : DrinfeldCenter C := (TQ.graft σ₂ a₂ TP b₂).block σ
        (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀
      ∃ hb : (TQ.block σ₂ z b₂ : DrinfeldCenter C) = BG,
        ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
        ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
        ∀ (φ : 𝟙_ (DrinfeldCenter C) ⟶ w₁ b₁ ⊗ B₁),
          IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁
            (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) (TreeShape.leaf TP)
            (fun g θ => h₁.bandNet hs₁ g θ r w x₁) (w₁ b₁ ⊗ B₁)
            ((DrinfeldCenter.forget C).map φ) →
        ∀ (f' : 𝟙_ (DrinfeldCenter C) ⟶ TQ.block σ₂ w₂ b₂),
          IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂
            (pathSides (PU₂ ++ (S₂.side i₂).reverse :: PT₂)) TQ
            (fun g θ => h₂.bandNet hs₂ g θ r w x₂) _
            ((DrinfeldCenter.forget C).map f') →
        ∃ η : ∀ b, w₂ b ⟶ z b,
          η a₂ = contractLeg (((eqToHom (treeColour_leftDualColours (fun i => some (S₂.colour i))
                (a := d₂ a₂) (congrArg (fun i => some (S₂.colour i)) hd₂)) ≫
                (leafColourIso (S₂.colour i₂)).hom ≫ c₂) ⊗ₘ
              (eqToHom (treeColour_leftDualColours (fun i => some (S₁.colour i))
                (a := d₁ b₁) (congrArg (fun i => some (S₁.colour i)) hd₁)) ≫
                (leafColourIso (S₁.colour i₁)).hom ≫ c₁)) ≫
            ε_ x (xᘁ : DrinfeldCenter C)) φ ≫ eqToHom (Function.update_self a₂ B₁ w₂).symm ∧
          (∀ b (hb' : b ≠ a₂), η b = eqToHom (Function.update_of_ne hb' B₁ w₂).symm) ∧
          IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) (TQ.graft σ₂ a₂ TP b₂)
            (fun g θ => h.bandNet hs g θ r w
              (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
                (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.colour_eq i₁)
                (h₂.colour_eq i₂) π r
                (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                  (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
            BG ((DrinfeldCenter.forget C).map
              ((w ^ ((S₂.side i₂).length - 1 + ((S₁.side i₁).length - 1)) *
                  PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
                (f' ≫ TreeShape.blockMap σ₂ η TQ b₂ ≫ eqToHom hb :
                  𝟙_ (DrinfeldCenter C) ⟶ BG))) := by
  obtain ⟨hb₁', hd₁⟩ : (S₁.side i₁).reverse.head? = some b₁ ∧ d₁ b₁ = i₁ := by
    obtain ⟨A, segs', e, hA⟩ := hrim₁.head_eq
    have hw := hrim₁.segWord
    rw [List.map_cons] at hw
    cases hw with
    | leaf hr =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      obtain ⟨x, u, hx⟩ := List.exists_cons_of_ne_nil (hrim₁.ne_nil _ List.mem_cons_self)
      rw [hx, List.headD_cons] at hA
      have hh : (S₁.side i₁).reverse.head? = some b₁ := by rw [hx, hA]; rfl
      exact ⟨hh, (hrim₁.disc_head hPs₁ hS₁ hleaves₁ hh).2⟩
  obtain ⟨ha₂', hd₂⟩ := hrim₂.disc_head hPs₂ hS₂ hleaves₂ ha₂
  have hmid : ∀ {X : Type t} (PU PT : List (List X)) (A : List X),
      pathSides (PU ++ A :: PT) = pathSides PU ++ A.tail.reverse ++ pathSides PT :=
    fun PU PT A => by simp [pathSides]
  obtain ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hPsj, hcs, hS, hleaves, hp,
      -, hl, hj₀, hpair, hpair'⟩ :=
    h₁.exists_treePathShape_tube hTP hpair₁ hrim₁ hPs₁ hq₁
      (fun a ha => hS₁.sign_eq a (by
        simp only [pathSides, List.map_append, List.map_cons, List.flatten_append,
          List.flatten_cons, List.mem_append] at ha ⊢
        tauto))
      h₂ hpair₂ hrim₂ hPs₂ hS₂ hhead₂ ha₂ hq₂
      (fun a ha => hS₂.sign_eq a (by
        simp only [pathSides, List.map_append, List.map_cons, List.flatten_append,
          List.flatten_cons, List.mem_append] at ha ⊢
        tauto))
      h hΓ₁ hΓ₂ hΓt
  refine ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hPsj, hcs, hS, hleaves, hp,
    hj₀, hpair, hpair', hd₁, hd₂, ?_⟩
  have hS₁' := hmid PU₁ PT₁ (S₁.side i₁).reverse ▸ hS₁
  have hS₂' := hmid PU₂ PT₂ (S₂.side i₂).reverse ▸ hS₂
  have hK : ∀ {X : Type t} (A : List X), A.reverse.tail.reverse.length = A.length - 1 :=
    fun A => by simp
  rw [hmid, hmid, ← hK (S₂.side i₂), ← hK (S₁.side i₁)]
  exact h₁.exists_bandTreeValue_tube_parts hdim r hr hw hs₁ hf₁ hconn₁ hχ₁ hjoin₁ hrim₁.root_cycle
    hv₁ hpair₁ hpair₁' hq₁ hS₁' (fun b => IsSubdividedRim.side_iff hb₁' b)
    (fun b hb => hrim₁.next_mem_side hb) (fun b hb => hrim₁.off_side hPs₁ hb) hd₁
    h₂ hs₂ hf₂ hconn₂ hχ₂ hjoin₂ hrim₂.root_cycle hv₂ hpair₂ hpair₂' hq₂ hS₂' ha₂'
    (fun b => IsSubdividedRim.side_iff ha₂ b) (fun b hb => hrim₂.next_mem_side hb)
    (fun b hb => hrim₂.off_side hPs₂ hb) hd₂ hT₂ π c₂ c₁ hπ h hs hΓ₁ hΓ₂ hΓt hp hl hj₀ hpair
    hpair' hrim.root_cycle hS

end ShortProofs.TuraevViroExtended

end
