/-
The tree value of a band on a tube between two bands of any decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.OneCellMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeReadsBent

/-!
# Bent values across a tube between two parts

Two parts with bands on spheres reduce to one cell below the tube, so the band on the tube between
the parts has the second value followed at the leaf of the tube by the mate of the first one, times
the dimension of the category and the weights of the vertices on the two circles.

## Main results

* `tubeColours_face_ne_none`: the discs left by a tube.
* `IsBandIn.exists_bandTreeValue_tube_parts`: **the tree value between two parts.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- A side is on a disc left by a tube exactly when it is a side of a third disc. -/
theorem tubeColours_face_ne_none {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (h : f ≠ g)
    (Y : F → Option (Center C)) (z : D ⊕ Bool) :
    tubeColours f g Y ((tubeMap M base h).face z) ≠ none ↔
      ∃ x, z = Sum.inl x ∧ M.face x ≠ f ∧ M.face x ≠ g ∧ Y (M.face x) ≠ none := by
  classical
  show (if (tubeFace M h z : F) = f then none else Y (tubeFace M h z : F)) ≠ none ↔ _
  rw [coe_tubeFace]
  rcases z with x | z
  · by_cases hf : M.face x = f <;> by_cases hg : M.face x = g <;> simp [hf, hg, h]
  · simp [h]

/-- A functional of a bilinear map at two multiples. -/
private theorem smul_smul_apply {k : Type w} [CommRing k] {A B X X' : Type*} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup X] [Module k X] [AddCommGroup X']
    [Module k X'] (Φ : A →ₗ[k] B →ₗ[k] X) (T : X →ₗ[k] X') (ψ : X' →ₗ[k] k) (a b : k) (x : A)
    (y : B) : ψ (T (Φ (a • x) (b • y))) = a * b * ψ (T (Φ x y)) := by
  rw [LinearMap.map_smul₂, map_smul, map_smul, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair : Rm → Rm} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₀ : Rm} {b₁ : Rm₁} {b₂ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ q₁ : Orientation M₁} {o₂ q₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}
  {sgn : Rm → Bool} {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool} {l : List Rm}
  {U₁ K₁ T₁ : List Rm₁} {U₂ K₂ T₂ : List Rm₂} {TP TQ : TreeShape} {σ p : Rm → Rm}
  {σ₁ p₁ : Rm₁ → Rm₁} {σ₂ p₂ : Rm₂ → Rm₂} {d : Rm → κ} {d₁ : Rm₁ → κ₁} {d₂ : Rm₂ → κ₂}
  {i₁ : κ₁} {i₂ : κ₂} {a₂ : Rm₂}

open Classical in
/-- **The tree value of a band on a tube between two parts**, in the centre. -/
theorem IsBandIn.exists_bandTreeValue_tube_parts
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {w : k} (hw : w ≠ 0)
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o₁ base₁)
    (hf₁ : IsFullSpine M₁ {f | Y₁ f = none} Γ₁)
    (hconn₁ : ∀ x y, M₁.component x = M₁.component y)
    (hχ₁ : ∀ x, M₁.componentEulerChar (M₁.component x) = 2)
    (hjoin₁ : ∀ u v, OnSpine M₁ Γ₁ u → OnSpine M₁ Γ₁ v → Relation.ReflTransGen
      (fun a b => ∃ d, M₁.edge d ∈ Γ₁ ∧ M₁.vert d = a ∧ M₁.vert (M₁.flip d) = b) u v)
    (hroot₁ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₁.next), q = q')
    (hv₁ : M₁.vert (j₁ b₁) ≠ M₁.vert (M₁.flip (j₁ b₁)))
    (hpair₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b))
    (hpair₁' : ∀ b, pair₁ b = b → Y₁ (M₁.face (M₁.flip (j₁ b))) ≠ none)
    (hq₁ : ∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b)
    (hS₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ (U₁ ++ K₁ ++ T₁) b₁
      (TreeShape.leaf TP) σ₁ p₁ d₁)
    (hi₁ : ∀ b, b ∈ S₁.side i₁ ↔ b = b₁ ∨ b ∈ K₁) (hK₁ : ∀ b ∈ K₁, S₁.next b ∈ S₁.side i₁)
    (hoff₁ : ∀ b ∈ U₁ ++ T₁, b ∉ S₁.side i₁ ∧ S₁.next b ∉ S₁.side i₁) (hd₁ : d₁ b₁ = i₁)
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o₂ base₂)
    (hf₂ : IsFullSpine M₂ {f | Y₂ f = none} Γ₂)
    (hconn₂ : ∀ x y, M₂.component x = M₂.component y)
    (hχ₂ : ∀ x, M₂.componentEulerChar (M₂.component x) = 2)
    (hjoin₂ : ∀ u v, OnSpine M₂ Γ₂ u → OnSpine M₂ Γ₂ v → Relation.ReflTransGen
      (fun a b => ∃ d, M₂.edge d ∈ Γ₂ ∧ M₂.vert d = a ∧ M₂.vert (M₂.flip d) = b) u v)
    (hroot₂ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₂.next), q = q')
    (hv₂ : M₂.vert (j₂ b₂) ≠ M₂.vert (M₂.flip (j₂ b₂)))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y₂ (M₂.face (M₂.flip (j₂ b))) ≠ none)
    (hq₂ : ∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b)
    (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ (U₂ ++ K₂ ++ T₂) b₂ TQ σ₂ p₂ d₂)
    (ha₂ : a₂ ∈ TQ.leaves σ₂ b₂) (hi₂ : ∀ b, b ∈ S₂.side i₂ ↔ b = a₂ ∨ b ∈ K₂)
    (hK₂ : ∀ b ∈ K₂, S₂.next b ∈ S₂.side i₂)
    (hoff₂ : ∀ b ∈ U₂ ++ T₂, b ∉ S₂.side i₂ ∧ S₂.next b ∉ S₂.side i₂) (hd₂ : d₂ a₂ = i₂)
    (hT₂ : T₂ ≠ []) (π : S₂.colour i₂ ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {x : DrinfeldCenter C}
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
    (hΓt : Sum.inr PUnit.unit ∈ Γ)
    (hp : ∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
      (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b)) = sgn b)
    (hl : l.map j = (((U₁ ++ T₁).map j₁).map Sum.inl ++
      ((U₂ ++ T₂).map j₂).map Sum.inr).map Sum.inl)
    (hj₀ : j b₀ = if b₂ = a₂ then Sum.inr true else Sum.inl (Sum.inr (j₂ b₂)))
    (hpair : ∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂))
      (Sum.elim Y₁ Y₂) ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
          (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hT : IsTreePathShape { S with sign := sgn } pair l b₀ (TQ.graft σ₂ a₂ TP b₂) σ p d) :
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
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ (U₁ ++ K₁ ++ T₁) (TreeShape.leaf TP)
          (fun g θ => h₁.bandNet hs₁ g θ r w x₁) (w₁ b₁ ⊗ B₁)
          ((DrinfeldCenter.forget C).map φ) →
      ∀ (f' : 𝟙_ (DrinfeldCenter C) ⟶ TQ.block σ₂ w₂ b₂),
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ (U₂ ++ K₂ ++ T₂) TQ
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
        IsBandTreeValue k r w S pair b₀ sgn l (TQ.graft σ₂ a₂ TP b₂)
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
              (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.colour_eq i₁)
              (h₂.colour_eq i₂) π r
              (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
          BG ((DrinfeldCenter.forget C).map
            ((w ^ (K₂.length + K₁.length) *
                PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
              (f' ≫ TreeShape.blockMap σ₂ η TQ b₂ ≫ eqToHom hb :
                𝟙_ (DrinfeldCenter C) ⟶ BG))) := by
  intro w₁ w₂ B₁ z BG
  -- the two parts with one cell
  obtain ⟨D₁', V₁', E₁', F₁', _, N₁, r₁, bn₁, W₁, Δ₁, Δ₁', jn₁, dn₁, ι₁, m₁, L₁, g₁, P₁, he₁, hfl₁,
      hj₁, hb₁, hd₁', hval₁⟩ :=
    h₁.exists_oneCellBand_moves hdim hs₁ hf₁ hconn₁ hχ₁ hjoin₁ hroot₁ hv₁ hpair₁ hpair₁'
  obtain ⟨D₂', V₂', E₂', F₂', _, N₂, r₂, bn₂, W₂, Δ₂, Δ₂', jn₂, dn₂, ι₂, m₂, L₂, g₂, P₂, he₂, hfl₂,
      hj₂, hb₂, hd₂', hval₂⟩ :=
    h₂.exists_oneCellBand_moves hdim hs₂ hf₂ hconn₂ hχ₂ hjoin₂ hroot₂ hv₂ hpair₂ hpair₂'
  have hΓf₁ : ∀ x, M₁.face x = disc₁ i₁ → M₁.edge x ∈ Γ₁ := fun x hx => by_contra fun he => by
    have e : Y₁ (M₁.face x) = none := h₁.cutRim.face_mem x he
    rw [hx, h₁.colour_eq] at e
    exact Option.some_ne_none _ e
  have hΓf₂ : ∀ x, M₂.face x = disc₂ i₂ → M₂.edge x ∈ Γ₂ := fun x hx => by_contra fun he => by
    have e : Y₂ (M₂.face x) = none := h₂.cutRim.face_mem x he
    rw [hx, h₂.colour_eq] at e
    exact Option.some_ne_none _ e
  have hsub₁ : ∀ e, Sum.inl (Sum.inl e) ∈ Γ → e ∈ Γ₁ := fun e he => by
    obtain ⟨x, rfl⟩ := M₁.edge_surjective e
    exact ((hΓ₁ x).1 he).1
  have hsub₂ : ∀ e, Sum.inl (Sum.inr e) ∈ Γ → e ∈ Γ₂ := fun e he => by
    obtain ⟨x, rfl⟩ := M₂.edge_surjective e
    exact ((hΓ₂ x).1 he).1
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj, hval⟩ :=
    BandMoves.exists_band_tube_sum π r hdim P₁ P₂ (f' := dn₁ i₁) (g' := dn₂ i₂) (hb₁ i₁) (hb₂ i₂)
      (h₁.colour_eq i₁) (h₂.colour_eq i₂) (g₁.band.colour_eq i₁) (g₂.band.colour_eq i₂)
      hΓf₁ hΓf₂ h hsub₁ hsub₂ hs
  -- sides below and above
  have hG : Function.Injective (Sum.map (Sum.map ι₁ ι₂) (id : Bool → Bool)) :=
    (P₁.injective.sumMap P₂.injective).sumMap Function.injective_id
  have hflipG : ∀ u : (D₁' ⊕ D₂') ⊕ Bool,
      Sum.map (Sum.map M₁.flip M₂.flip) not (Sum.map (Sum.map ι₁ ι₂) id u) =
        Sum.map (Sum.map ι₁ ι₂) id (Sum.map (Sum.map N₁.flip N₂.flip) not u) := by
    rintro ((u | u) | u) <;> simp [hfl₁, hfl₂]
  let p₁' : Orientation N₁ :=
    ⟨fun u => q₁.1 (ι₁ u), fun u => by simp only [← hfl₁]; exact q₁.2 _⟩
  let p₂' : Orientation N₂ :=
    ⟨fun u => q₂.1 (ι₂ u), fun u => by simp only [← hfl₂]; exact q₂.2 _⟩
  have hqq₁ : ∀ b, p₁'.1 (N₁.flip (jn₁ b)) = sgn₁ b := fun b => by
    show q₁.1 (ι₁ _) = _
    rw [← hfl₁, hj₁, hq₁]
  have hqq₂ : ∀ b, p₂'.1 (N₂.flip (jn₂ b)) = sgn₂ b := fun b => by
    show q₂.1 (ι₂ _) = _
    rw [← hfl₂, hj₂, hq₂]
  have hon₁ : ∀ u, (N₁.face u = dn₁ i₁ ∨ N₁.face (N₁.flip u) = dn₁ i₁) ↔
      (M₁.face (ι₁ u) = disc₁ i₁ ∨ M₁.face (M₁.flip (ι₁ u)) = disc₁ i₁) := fun u => by
    rw [hd₁', hd₁', hfl₁]
  have hon₂ : ∀ u, (N₂.face u = dn₂ i₂ ∨ N₂.face (N₂.flip u) = dn₂ i₂) ↔
      (M₂.face (ι₂ u) = disc₂ i₂ ∨ M₂.face (M₂.flip (ι₂ u)) = disc₂ i₂) := fun u => by
    rw [hd₂', hd₂', hfl₂]
  obtain ⟨hb, hB⟩ := h'.exists_bandTreeValue_tube_bent hdim r hr hw g₁ hqq₁ hS₁ hi₁ hK₁ hoff₁ hd₁
    g₂ hqq₂ hS₂ ha₂ hi₂ hK₂ hoff₂ hd₂ hT₂ π c₂ c₁ hπ hs' (l := l) (sgn := sgn) (pair := pair)
    (b₀ := b₀) (TP := TP) (σ := σ) (p := p) (d := d)
    (fun u => (hΓ' (Sum.inl (Sum.inl u))).trans
      ((hΓ₁ (ι₁ u)).trans ((and_iff_right (he₁ u)).trans (not_congr (hon₁ u).symm))))
    (fun u => (hΓ' (Sum.inl (Sum.inr u))).trans
      ((hΓ₂ (ι₂ u)).trans ((and_iff_right (he₂ u)).trans (not_congr (hon₂ u).symm))))
    ((hΓ' (Sum.inr true)).2 hΓt)
    (fun b => by
      refine Eq.trans ?_ (hp b)
      rw [← hj b]
      rcases j' b with (u | u) | u
      · exact congrArg q₁.1 (hfl₁ u).symm
      · exact congrArg q₂.1 (hfl₂ u).symm
      · rfl)
    (by
      refine List.map_injective_iff.2 hG ?_
      simp only [List.map_map, List.map_append] at hl ⊢
      simp only [Function.comp_def, Sum.map_inl, Sum.map_inr, hj, hj₁, hj₂] at hl ⊢
      exact hl)
    (hG (by
      rw [hj, hj₀]
      split_ifs <;> simp [hj₂]))
    (fun b hb => hG (by rw [← hflipG, hj, hj, hpair b hb]))
    (fun b hb => by
      obtain ⟨u, hu, hu₁, hu₂, hu₃⟩ :=
        (tubeColours_face_ne_none Sum.inl_ne_inr _ _).1 (hpair' b hb)
      rw [← hj b, hflipG] at hu
      refine (tubeColours_face_ne_none Sum.inl_ne_inr _ _).2 ?_
      revert hu
      rcases Sum.map (Sum.map N₁.flip N₂.flip) not (j' b) with (v | v) | v
      · rintro ⟨⟩
        refine ⟨_, rfl, fun e => hu₁ ?_, Sum.inl_ne_inr, fun e => hu₃ ?_⟩
        · exact congrArg Sum.inl ((hd₁' i₁ v).1 (Sum.inl_injective e))
        · by_contra hne
          obtain ⟨i, hi⟩ := h₁.exists_disc _ hne
          rw [show (sumMap N₁ N₂).face (Sum.inl v) = Sum.inl (dn₁ i) from
            congrArg Sum.inl ((hd₁' i v).2 hi.symm), Sum.elim_inl, g₁.band.colour_eq] at e
          exact Option.some_ne_none _ e
      · rintro ⟨⟩
        refine ⟨_, rfl, Sum.inr_ne_inl, fun e => hu₂ ?_, fun e => hu₃ ?_⟩
        · exact congrArg Sum.inr ((hd₂' i₂ v).1 (Sum.inr_injective e))
        · by_contra hne
          obtain ⟨i, hi⟩ := h₂.exists_disc _ hne
          rw [show (sumMap N₁ N₂).face (Sum.inr v) = Sum.inr (dn₂ i) from
            congrArg Sum.inr ((hd₂' i v).2 hi.symm), Sum.elim_inr, g₂.band.colour_eq] at e
          exact Option.some_ne_none _ e
      · intro e
        simp at e)
    hroot hT
  refine ⟨hb, fun x₁ hx₁ x₂ hx₂ φ hφ f' hf' => ?_⟩
  obtain ⟨η, hη₀, hη, hres⟩ := hB (w ^ m₁ • L₁ x₁)
    (Submodule.smul_mem _ _ (P₁.mapsTo_fixedNets hdim hx₁)) (w ^ m₂ • L₂ x₂)
    (Submodule.smul_mem _ _ (P₂.mapsTo_fixedNets hdim hx₂)) φ
    (by simp only [map_smul, smul_eq_mul, ← hval₁]; exact hφ) f'
    (by simp only [map_smul, smul_eq_mul, ← hval₂]; exact hf')
  refine ⟨η, hη₀, hη, ?_⟩
  have e : ∀ g θ, h.bandNet hs g θ r w
      (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
        (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.colour_eq i₁)
        (h₂.colour_eq i₂) π r
        (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
          (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)) =
      h'.bandNet hs' g θ r w
        (tubeNet (sumOrientation r₁ r₂) Sum.inl_ne_inr (Sum.elim W₁ W₂) k
          (g₁.band.colour_eq i₁) (g₂.band.colour_eq i₂) π r
          (netUnion (isUnion_sumMap r₁ r₂ bn₁.1 bn₂.1)
            (Y := leftDualColours (Sum.elim W₁ W₂)) (fun _ => rfl) (fun _ => rfl) k
            (w ^ m₁ • L₁ x₁) (w ^ m₂ • L₂ x₂))) := fun g θ => by
    refine (hval g θ w x₁ x₂).trans (Eq.symm ?_)
    refine (smul_smul_apply _ _ _ (w ^ m₁) (w ^ m₂) (L₁ x₁) (L₂ x₂)).trans ?_
    exact congrArg (· * _) (pow_add w m₁ m₂).symm
  exact (congrArg (fun Φ => IsBandTreeValue k r w S pair b₀ sgn l _ Φ BG _)
    (funext fun g => funext fun θ => e g θ)).mpr hres

end ShortProofs.TuraevViroExtended

end
