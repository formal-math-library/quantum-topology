/-
The value of the right tree of pants from the values of its parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GlueTreeValues

/-!
# The right tree of pants with values

Pants have an annulus glued at the left leg and pants at the right leg.  If the three parts have
values, the band of the whole has as tree value, read in the row of the colours of the four
circles, the value of the outer pants followed by the bent value of the inner pants at their leg,
times the value of the annulus and a scalar of the gluing.

## Main results

* `exists_value_rightTree`: **the tree with the inner pants on the right.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The right tree in a row, with the colours of its leaves written in two ways. -/
private theorem comp_row_rightTree {Rm : Type} {σ : Rm → Rm} {z : Rm → Center C} {b₀ : Rm}
    {V₀ V₁ V₂ V₃ W₀ W₁ W₂ W₃ U₀ U₁ U₂ U₃ A B E D : DrinfeldCenter C} (h₀ : V₀ = U₀) (h₁ : V₁ = U₁)
    (h₂ : V₂ = U₂) (h₃ : V₃ = U₃) (k₀ : W₀ = U₀) (k₁ : W₁ = U₁) (k₂ : W₂ = U₂) (k₃ : W₃ = U₃)
    (hz : ((TreeShape.leaf (.spike (.spike (.spike (.leaf .nil) .nil) .nil)
      (.spike (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil) .nil))).leaves
        σ b₀).map z =
        [treeColour (some (ᘁV₀ : DrinfeldCenter C)), treeColour (some (ᘁV₁ : DrinfeldCenter C)),
          treeColour (some (ᘁV₂ : DrinfeldCenter C)), treeColour (some (ᘁV₃ : DrinfeldCenter C))])
    (a : U₀ ≅ A) (b : U₁ ≅ B) (c : U₂ ≅ E) (d : U₃ ≅ D) :
    let t : DrinfeldCenter C → DrinfeldCenter C := fun V =>
      treeColour (some (ᘁV : DrinfeldCenter C))
    ∃ e : t W₀ ⊗ ((((t W₁ ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗
        ((((t W₂ ⊗ 𝟙_ _) ⊗ ((t W₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) ⊗ 𝟙_ _) ⊗ 𝟙_ (DrinfeldCenter C))) =
        ((TreeShape.leaf (.spike (.spike (.spike (.leaf .nil) .nil) .nil)
          (.spike (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil) .nil))).block
            σ z b₀ :
          DrinfeldCenter C),
      eqToHom e ≫ ((TreeShape.flatIso σ z _ b₀).hom ≫ eqToHom (congrArg (listObj id) hz) :
          (_ : DrinfeldCenter C) ⟶ (listObj id [treeColour (some (ᘁV₀ : DrinfeldCenter C)),
            treeColour (some (ᘁV₁ : DrinfeldCenter C)), treeColour (some (ᘁV₂ : DrinfeldCenter C)),
            treeColour (some (ᘁV₃ : DrinfeldCenter C))] : DrinfeldCenter C)) ≫
          (((leafColourIso V₀).hom ≫ (eqToIso h₀ ≪≫ a).hom) ⊗ₘ
            (((leafColourIso V₁).hom ≫ (eqToIso h₁ ≪≫ b).hom) ⊗ₘ
              (((leafColourIso V₂).hom ≫ (eqToIso h₂ ≪≫ c).hom) ⊗ₘ
                ((ρ_ _).hom ≫ (leafColourIso V₃).hom ≫ (eqToIso h₃ ≪≫ d).hom)))) =
        pantsLegs ((leafColourIso W₀).hom ≫ (eqToIso k₀ ≪≫ a).hom)
            ((ρ_ (t W₁ ⊗ 𝟙_ _)).hom ≫ (ρ_ (t W₁)).hom ≫ (leafColourIso W₁).hom ≫
              (eqToIso k₁ ≪≫ b).hom)
            (((ρ_ (t W₂)).hom ≫ (leafColourIso W₂).hom ≫ (eqToIso k₂ ≪≫ c).hom) ⊗ₘ
              ((ρ_ (t W₃ ⊗ 𝟙_ _)).hom ≫ (ρ_ (t W₃)).hom ≫ (leafColourIso W₃).hom ≫
                (eqToIso k₃ ≪≫ d).hom)) := by
  subst h₀ h₁ h₂ h₃ k₀ k₁ k₂ k₃
  intro t
  have hB : (TreeShape.leaf (.spike (.spike (.spike (.leaf .nil) .nil) .nil)
      (.spike (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil) .nil))).block σ z b₀ =
      t W₀ ⊗ ((((t W₁ ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗
        ((((t W₂ ⊗ 𝟙_ _) ⊗ ((t W₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) ⊗ 𝟙_ _) ⊗ 𝟙_ (DrinfeldCenter C))) := by
    have hz' := hz
    simp only [TreeShape.leaves, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at hz'
    obtain ⟨q₀, q₁, q₂, q₃⟩ := hz'
    simp only [t, ← q₀, ← q₁, ← q₂, ← q₃]
    rfl
  refine ⟨hB.symm, ?_⟩
  simp only [eqToIso_refl, Iso.refl_trans]
  refine (congrArg (eqToHom hB.symm ≫ ·) ((Category.assoc _ _ _).trans
    (TreeShape.flatIso_rightTree hz hB ((leafColourIso W₀).hom ≫ a.hom)
      ((leafColourIso W₁).hom ≫ b.hom) ((leafColourIso W₂).hom ≫ c.hom)
      ((leafColourIso W₃).hom ≫ d.hom)))).trans ?_
  exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

omit [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [RigidCategory C] in
/-- A multiple of the identity at the first leg comes out as a factor. -/
private theorem smul_comp_idLeg {X A B B' D : DrinfeldCenter C} (K c₀ : k)
    (φ : X ⟶ A ⊗ (D ⊗ B)) (g : B ⟶ B') :
    K • (φ ≫ A ◁ ((c₀ • 𝟙 D) ⊗ₘ g)) = (K * c₀) • (φ ≫ A ◁ (D ◁ g)) := by
  simp [MonoidalCategory.tensorHom_def', smul_smul]

section Trees

variable {na nb n₃ n₁ : ℕ} {ιa ιb ι₃ ι₁ : Type} [Fintype ιa] [Fintype ιb] [Fintype ι₃]
  {Ka : PreAbstractSimplicialComplex (Fin na)} {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na}
  {Kb : PreAbstractSimplicialComplex (Fin nb)} {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {Ua : DiscClosure Ka Pa va} {Ub : DiscClosure Kb Pb vb} {U₃ : DiscClosure K₃ P₃ v₃}
  {T₁ : DiscClosure K₁ P₁ v₁} {Ya : ιa → Center C} {Yb : ιb → Center C} {Y₃ : ι₃ → Center C}
  {Y₁ : ι₁ → Center C} {Γa : Set Ka.OrdEdge} {Γb : Set Kb.OrdEdge} {Γ₃ : Set K₃.OrdEdge}
  {Γ₁ : Set K₁.OrdEdge}
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
  (hfa : IsFullSpine Ua.toMap (Set.range Sum.inl) Γa)
  (hsa : IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa)
  (hfb : IsFullSpine Ub.toMap (Set.range Sum.inl) Γb)
  (hsb : IsSphereSpine Ub.toMap (Set.range Sum.inl) Γb)
  (hf₃ : IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃)
  (hs₃ : IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃)
  (hf₁ : IsFullSpine T₁.toMap (Set.range Sum.inl) Γ₁)
  (hs₁ : IsSphereSpine T₁.toMap (Set.range Sum.inl) Γ₁)
  {Rm RmA κ κA : Type} [Finite Rm] [Finite RmA] [Fintype κ] [Fintype κA] [Nonempty κ]
  [Nonempty κA] {S : BandShape C Rm κ} {SA : BandShape C RmA κA}

include hdim hr hw hfa hsa hfb hsb hf₃ hs₃ hf₁ hs₁

open Classical in
/-- **The tree with the inner pants on the right.** -/
theorem exists_value_rightTree {y x x₀ L R : DrinfeldCenter C} {cU₃ cL₃ cR₃ : ι₃} {cUa cLa cRa : ιa}
    {cUb cLb : ιb} {a₃ : (Y₃ cU₃ : DrinfeldCenter C) ≅ y}
    {b₃ : (Y₃ cL₃ : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {c₃ : (Y₃ cR₃ : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {N₃ : ℕ} {Q₃ : Fin 5 → Fin (N₃ + 1) → K₃.Dart} (hN₃ : N₃ ≠ 0)
    {Φ₃ : LinearMap.range (U₃.projector k Y₃ r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((x₀ᘁ : DrinfeldCenter C) ⊗ (xᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue r w U₃ Y₃ Γ₃ Q₃ cU₃ cL₃ cR₃ a₃ b₃ c₃ Φ₃)
    {aa : (Ya cUa : DrinfeldCenter C) ≅ x} {ba : (Ya cLa : DrinfeldCenter C) ≅ L}
    {ca : (Ya cRa : DrinfeldCenter C) ≅ R} {Na : ℕ} {Qa : Fin 5 → Fin (Na + 1) → Ka.Dart}
    {Φa : LinearMap.range (Ua.projector k Ya r) →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L ⊗ R))}
    (hΦa : IsPantsValue r w Ua Ya Γa Qa cUa cLa cRa aa ba ca Φa)
    {ab : (Yb cUb : DrinfeldCenter C) ≅ x₀}
    {qb : (Yb cLb : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)} {Qb : Fin 3 → List Kb.Dart}
    {xb : LinearMap.range (Ub.projector k Yb r)} {c₀ : k}
    (hxb : IsAnnulusValue r w Ub Yb Γb cUb cLb ab qb Qb xb c₀)
    -- the first tube
    (π₁ : Y₃ cR₃ ⊗ Ya cUa ⟶ 𝟙_ (Center C))
    (hπ₁ : π₁ = (c₃.hom ⊗ₘ aa.hom) ≫ ε_ x (xᘁ : DrinfeldCenter C))
    {ΓA : Set ((Ka.OrdEdge ⊕ K₃.OrdEdge) ⊕ PUnit.{1})} {jA : RmA → (Ka.Dart ⊕ K₃.Dart) ⊕ Bool}
    {discA : κA → {f : (Ka.OrdTriangle ⊕ ιa) ⊕ (K₃.OrdTriangle ⊕ ι₃) //
      f ≠ Sum.inr (Sum.inr cR₃)}}
    (hA : IsBandIn SA (tubeMap (sumMap Ua.toMap U₃.toMap) ⟨sumBase Ua.base.1 U₃.base.1,
        face_sumBase Ua.base.2 U₃.base.2⟩
        (Sum.inl_ne_inr (a := Sum.inr cUa) (b := Sum.inr cR₃)))
      (tubeOrientation _ (sumOrientation Ua.orientation U₃.orientation) Sum.inl_ne_inr)
      (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (Sum.inr cUa)) (Sum.inr (Sum.inr cR₃))
        (Sum.elim (Ua.colours Ya) (U₃.colours Y₃))) ΓA jA discA)
    (hsA : hA.cutRim.IsCutSphere k C _ _)
    (hΓAa : ∀ d, Sum.inl (Sum.inl (Ua.toMap.edge d)) ∈ ΓA ↔ Ua.toMap.edge d ∈ Γa ∧
      ¬(Ua.toMap.face d = Sum.inr cUa ∨ Ua.toMap.face (Ua.toMap.flip d) = Sum.inr cUa))
    (hΓA₃ : ∀ d, Sum.inl (Sum.inr (U₃.toMap.edge d)) ∈ ΓA ↔ U₃.toMap.edge d ∈ Γ₃ ∧
      ¬(U₃.toMap.face d = Sum.inr cR₃ ∨ U₃.toMap.face (U₃.toMap.flip d) = Sum.inr cR₃))
    (hΓAt : Sum.inr PUnit.unit ∈ ΓA)
    -- the same band on the glued surface
    {jT : RmA → K₁.Dart} {discT : κA → K₁.OrdTriangle ⊕ ι₁}
    (hT : IsBandIn SA T₁.toMap T₁.orientation T₁.base (T₁.colours Y₁) Γ₁ jT discT)
    (hsT : hT.cutRim.IsCutSphere k C T₁.orientation T₁.base)
    (hflip : ∀ b b', Sum.map (Sum.map Ua.toMap.flip U₃.toMap.flip) not (jA b) = jA b' →
      T₁.toMap.flip (jT b) = jT b') {iL : κA} (hiL : (discA iL).1 = Sum.inr (Sum.inr cL₃))
    -- the second tube
    {g₁ : K₁.OrdTriangle ⊕ ι₁} (hg₁ : discT iL = g₁) {zc : Center C}
    (hzc : T₁.colours Y₁ g₁ = some zc) (ez : zc = Y₃ cL₃)
    (π₂ : zc ⊗ Yb cUb ⟶ 𝟙_ (Center C))
    (hπ₂ : π₂ = ((eqToHom ez ≫ b₃.hom) ⊗ₘ ab.hom) ≫
      ε_ x₀ (x₀ᘁ : DrinfeldCenter C))
    {Γ : Set ((Kb.OrdEdge ⊕ K₁.OrdEdge) ⊕ PUnit.{1})} {j : Rm → (Kb.Dart ⊕ K₁.Dart) ⊕ Bool}
    {disc : κ → {f : (Kb.OrdTriangle ⊕ ιb) ⊕ (K₁.OrdTriangle ⊕ ι₁) // f ≠ Sum.inr g₁}}
    (h : IsBandIn S (tubeMap (sumMap Ub.toMap T₁.toMap) ⟨sumBase Ub.base.1 T₁.base.1,
        face_sumBase Ub.base.2 T₁.base.2⟩ (Sum.inl_ne_inr (a := Sum.inr cUb) (b := g₁)))
      (tubeOrientation _ (sumOrientation Ub.orientation T₁.orientation) Sum.inl_ne_inr)
      (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (Sum.inr cUb)) (Sum.inr g₁)
        (Sum.elim (Ub.colours Yb) (T₁.colours Y₁))) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓb : ∀ d, Sum.inl (Sum.inl (Ub.toMap.edge d)) ∈ Γ ↔ Ub.toMap.edge d ∈ Γb ∧
      ¬(Ub.toMap.face d = Sum.inr cUb ∨ Ub.toMap.face (Ub.toMap.flip d) = Sum.inr cUb))
    (hΓ₁ : ∀ d, Sum.inl (Sum.inr (T₁.toMap.edge d)) ∈ Γ ↔ T₁.toMap.edge d ∈ Γ₁ ∧
      ¬(T₁.toMap.face d = g₁ ∨ T₁.toMap.face (T₁.toMap.flip d) = g₁))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    let Tr : TreeShape := .leaf (.spike (.spike (.spike (.leaf .nil) .nil) .nil)
      (.spike (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil) .nil))
    ∃ (iU iM iR : κA) (bA : RmA) (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm))
      (cs : List κ) (σ p : Rm → Rm) (d : Rm → κ) (sgn : Rm → Bool) (i₀ i₁ i₂ i₃ : κ)
      (e₀ : S.colour i₀ = Y₃ cU₃) (e₁ : S.colour i₁ = Yb cLb) (e₂ : S.colour i₂ = Ya cLa)
      (e₃ : S.colour i₃ = Ya cRa)
      (hz : (Tr.leaves σ b₀).map
          (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) =
        [i₀, i₁, i₂, i₃].map fun i =>
          treeColour (leftDualColours (fun i => some (S.colour i)) i)),
      (discA iU).1 = Sum.inr (Sum.inr cU₃) ∧ (discA iM).1 = Sum.inl (Sum.inr cLa) ∧
      (discA iR).1 = Sum.inl (Sum.inr cRa) ∧
      jA bA = Sum.inl (Sum.inr (Q₃ 4 0)) ∧ j b₀ = Sum.inl (Sum.inr (jT bA)) ∧
      IsSubdividedRim S pair b₀ Tr arcs cs segs ∧ Ps.Perm (rimPaths S arcs cs) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ Tr σ p d ∧
      (∀ a ∈ pathSides Ps, sgn a = false) ∧
      (Tr.leaves σ b₀).map d = cs ∧ cs = [i₀, i₁, i₂, i₃] ∧
      cs.map (fun c => (disc c).1) = [Sum.inr (discT iU), Sum.inl (Sum.inr cLb),
        Sum.inr (discT iM), Sum.inr (discT iR)] ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map Ub.toMap.flip T₁.toMap.flip) not (j b) = j (pair b)) ∧
      ∀ (x₃ : LinearMap.range (U₃.projector k Y₃ r)) (xa : LinearMap.range (Ua.projector k Ya r))
        (xT : LinearMap.range (T₁.projector k Y₁ r)),
      (∀ g θ, hT.bandFunctional hsT g θ r.1 w xT.1 = hA.bandNet hsA g θ r w
        (tubeNet (sumOrientation Ua.orientation U₃.orientation) Sum.inl_ne_inr
          (Sum.elim (Ua.colours Ya) (U₃.colours Y₃)) k (f := Sum.inl (Sum.inr cUa))
          (g := Sum.inr (Sum.inr cR₃)) rfl rfl π₁ r
          (netUnion (isUnion_sumMap Ua.orientation U₃.orientation Ua.base.1 U₃.base.1)
            (Y := leftDualColours (Sum.elim (Ua.colours Ya) (U₃.colours Y₃))) (fun _ => rfl)
            (fun _ => rfl) k
            (stateNetEquiv k Ua.toMap Ua.orientation Ua.base (Ua.colours Ya) r xa.1)
            (stateNetEquiv k U₃.toMap U₃.orientation U₃.base (U₃.colours Y₃) r x₃.1)))) →
      let z : Rm → Center C := fun b =>
        treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
      ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ (Tr.block σ z b₀ : DrinfeldCenter C),
        IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) Tr
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation Ub.orientation T₁.orientation) Sum.inl_ne_inr
              (Sum.elim (Ub.colours Yb) (T₁.colours Y₁)) k (f := Sum.inl (Sum.inr cUb))
              (g := Sum.inr g₁) rfl hzc π₂ r
              (netUnion (isUnion_sumMap Ub.orientation T₁.orientation Ub.base.1 T₁.base.1)
                (Y := leftDualColours (Sum.elim (Ub.colours Yb) (T₁.colours Y₁))) (fun _ => rfl)
                (fun _ => rfl) k
                (stateNetEquiv k Ub.toMap Ub.orientation Ub.base (Ub.colours Yb) r xb.1)
                (stateNetEquiv k T₁.toMap T₁.orientation T₁.base (T₁.colours Y₁) r xT.1))))
          (Tr.block σ z b₀) ((DrinfeldCenter.forget C).map G) ∧
        G ≫ ((TreeShape.flatIso σ z Tr b₀).hom ≫ eqToHom (congrArg (listObj id) hz) :
            (Tr.block σ z b₀ : DrinfeldCenter C) ⟶ (listObj id ([i₀, i₁, i₂, i₃].map fun i =>
              treeColour (leftDualColours (fun i => some (S.colour i)) i)) : DrinfeldCenter C)) ≫
            (((leafColourIso (S.colour i₀ : DrinfeldCenter C)).hom ≫ (eqToIso e₀ ≪≫ a₃).hom) ⊗ₘ
              (((leafColourIso (S.colour i₁ : DrinfeldCenter C)).hom ≫ (eqToIso e₁ ≪≫ qb).hom) ⊗ₘ
              (((leafColourIso (S.colour i₂ : DrinfeldCenter C)).hom ≫ (eqToIso e₂ ≪≫ ba).hom) ⊗ₘ
              ((ρ_ _).hom ≫ (leafColourIso (S.colour i₃ : DrinfeldCenter C)).hom ≫
                (eqToIso e₃ ≪≫ ca).hom)))) =
          ((w ^ (N₃ + Na) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
            (w ^ (N₃ + ((Qb 1).length - 1)) *
              PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
            (Φ₃ x₃ ≫ y ◁ ((x₀ᘁ : DrinfeldCenter C) ◁
              Pieces.bendEquiv k x (L ⊗ R) (Φa xa))) := by
  intro Tr
  subst hg₁
  obtain ⟨Rm₂, _, S₂, j₂, h₂, hs₂, pair₂, b₀₂, b₂, A₁, A₂, CL, CR, CU, σ₂, p₂, d₂, hy₃, hL₃,
    hR₃, hP₂, hQ₂, hb₂, hv₂, hpair₂, hpair₂', -, -, -, -, -, -, hval₂⟩ := hΦ₃.exists_part
  obtain ⟨Rm₁, _, S₁, j₁, h₁, hs₁', pair₁, b₀₁, b₁, A₁', A₂', CL', CR', CU', σ₁, p₁, d₁, hya,
    hLa, hRa, hP₁, hQ₁, hb₁, hv₁, hpair₁, hpair₁', hsgn₁, hrim₁, hperm₁, hS₁, hd₁, hblock₁,
    hval₁⟩ := hΦa.exists_part
  obtain ⟨Rm₃, _, S₃, j₃, h₃, hs₃', pair₃, b₃', A, C₀, C₁, σ₃, p₃, d₃, hyb, hLb, hrim₃, hQb, hv₃,
    hpair₃, hpair₃', hsgn₃, hperm₃, hS₃, hd₃, hblock₃, φ₃, hφ₃, hbend⟩ := hxb.exists_part
  have : Nonempty ιa := ⟨cUa⟩
  have : Nonempty ι₃ := ⟨cU₃⟩
  have : Nonempty ιb := ⟨cUb⟩
  change _ = [List.ofFn (Q₃ 0), List.ofFn (Q₃ 1), List.ofFn (Q₃ 2), List.ofFn (Q₃ 3),
    List.ofFn (Q₃ 4)] at hQ₂
  change _ = [List.ofFn (Qa 0), List.ofFn (Qa 1), List.ofFn (Qa 2), List.ofFn (Qa 3),
    List.ofFn (Qa 4)] at hQ₁
  change _ = [Qb 0, Qb 1, Qb 2] at hQb
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hQ₂ hQ₁ hQb
  have hlenQ : ∀ {α β : Type} {l : List α} {f : α → β} {n : ℕ} {g : Fin n → β},
      l.map f = List.ofFn g → l.length = n := fun e => by simpa using congrArg List.length e
  have hCL : CL.length = N₃ + 1 := hlenQ hQ₂.2.2.1
  have hCR : CR.length = N₃ + 1 := hlenQ hQ₂.2.2.2.1
  have hCUl : CU.length = N₃ + 1 := hlenQ hQ₂.2.2.2.2
  have hCU : CU.tail ≠ [] := fun e => hN₃ (by
    have := congrArg List.length e
    simpa [hCUl] using this)
  have hC₀ : (S₃.side cUb).length = (Qb 1).length := by
    have hw₃ := hrim₃.segWord
    rw [List.map_cons, List.map_cons, List.map_nil] at hw₃
    cases hw₃ with | leaf _ => rw [← hQb.2.1, List.length_map, List.length_reverse]
  have hCU' : (S₁.side cUa).length = Na + 1 := by
    rw [hP₁.side.2.2, List.length_reverse]
    exact hlenQ hQ₁.2.2.2.2
  have hzc' : zc = SA.colour iL := Option.some_injective _ (hzc.symm.trans (hT.colour_eq iL))
  have eLA : SA.colour iL = Y₃ cL₃ := eq_of_tubeColours_eq_some (hA.colour_eq iL) hiL rfl
  obtain ⟨eL, iU, bA, cs', PU, PT, hU, hjA, hcs', -, pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn,
    hrim, hPs, hS, hsgn, hl, hj₀, hcs, -, hpair, hval⟩ :=
    IsBandIn.exists_value_twoTubes (TP := .spike (.leaf .nil) (.spike (.leaf .nil) .nil))
      (TP₃ := .spike (.leaf .nil) .nil) hdim r hr hw h₁ hs₁'
      (by rw [setOf_colours_eq_none]; exact hfa) hsa.component_eq hsa.eulerChar hsa.joined hv₁
      hpair₁ hpair₁' (PU₁ := [A₁', A₂', CL', CR']) (PT₁ := []) hrim₁ hperm₁ hS₁ hd₁ (by simp)
      hsgn₁ hblock₁
      h₂ hs₂ (by rw [setOf_colours_eq_none]; exact hf₃) hs₃.component_eq hs₃.eulerChar hs₃.joined
      hv₂ hpair₂ hpair₂' hP₂ hb₂ hCU h₃ hs₃' (by rw [setOf_colours_eq_none]; exact hfb)
      hsb.component_eq hsb.eulerChar hsb.joined hv₃ hpair₃ hpair₃'
      (PU₃ := [A]) (PT₃ := [C₁]) hrim₃ hperm₃ hS₃ hd₃ (by simp) hsgn₃ hblock₃
      _ ((eqToIso hR₃ ≪≫ c₃).hom) ((eqToIso hya ≪≫ aa).hom) rfl hA hsA hΓAa hΓA₃ hΓAt hT hsT
      (by rw [setOf_colours_eq_none]; exact hf₁) hs₁.component_eq hs₁.eulerChar hs₁.joined
      (fun b e => (jT b).2.1 e) hflip hiL _ (eqToHom eLA ≫ b₃.hom) ((eqToIso hyb ≪≫ ab).hom) rfl
      h hs hΓb hΓ₁ hΓt
  -- the discs and colours of the whole
  simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hcs'
  obtain ⟨iM, _, rfl, hiM, iR, _, rfl, hiR, rfl⟩ := hcs'
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_eq_cons_iff,
    List.map_eq_nil_iff] at hcs
  obtain ⟨i₀, _, rfl, hd₀, i₁, _, rfl, hd₁', i₂, _, rfl, hd₂', i₃, _, rfl, hd₃', rfl⟩ := hcs
  have e₀ : S.colour i₀ = Y₃ cU₃ := eq_of_tubeColours_eq_some (h.colour_eq i₀) hd₀
    ((hT.colour_eq iU).trans (congrArg some (eq_of_tubeColours_eq_some (hA.colour_eq iU) hU rfl)))
  have e₁ : S.colour i₁ = Yb cLb := eq_of_tubeColours_eq_some (h.colour_eq i₁) hd₁' rfl
  have e₂ : S.colour i₂ = Ya cLa := eq_of_tubeColours_eq_some (h.colour_eq i₂) hd₂'
    ((hT.colour_eq iM).trans (congrArg some (eq_of_tubeColours_eq_some (hA.colour_eq iM) hiM rfl)))
  have e₃ : S.colour i₃ = Ya cRa := eq_of_tubeColours_eq_some (h.colour_eq i₃) hd₃'
    ((hT.colour_eq iR).trans (congrArg some (eq_of_tubeColours_eq_some (hA.colour_eq iR) hiR rfl)))
  have hz : ((TreeShape.leaves σ Tr b₀).map fun b =>
      treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) = [i₀, i₁, i₂, i₃].map
        fun i => treeColour (leftDualColours (fun i => some (S.colour i)) i) := by
    rw [← hl, List.map_map]
    rfl
  refine ⟨iU, iM, iR, bA, pair, b₀, arcs, segs, Ps, _, σ, p, d, sgn, i₀, i₁, i₂, i₃, e₀, e₁, e₂, e₃,
    hz, hU, hiM, hiR, ?_, hj₀, hrim, hPs, hS,
    hsgn (fun a ha => hrim₁.rimSign_eq_false (fun B hB => hperm₁.mem_iff.1
        (((List.sublist_cons_self _ _).append_left _).subset hB)) ha)
      (fun a ha => hrim₃.rimSign_eq_false (fun B hB => hperm₃.mem_iff.1
        (((List.sublist_cons_self _ _).append_left _).subset hB)) ha),
    hl, rfl, by simp [hd₀, hd₁', hd₂', hd₃'], hpair,
    fun x₃ xa xT hx => ?_⟩
  · rw [hjA]
    have hh := congrArg List.head? hQ₂.2.2.2.2
    rw [List.head?_map, hb₂] at hh
    simpa [List.ofFn_succ] using hh
  intro z
  obtain ⟨f, hf, hΦf⟩ := hval₂ x₃
  obtain ⟨φ, hφ, hΦφ⟩ := hval₁ xa
  obtain ⟨sL, sR, sU⟩ := hP₁.side
  obtain ⟨G₀, hG₀, hG₀'⟩ := hval _ (stateNetEquiv_mem_fixedNets k _ _ _ _ r hdim xa.2) _
    (stateNetEquiv_mem_fixedNets k _ _ _ _ r hdim x₃.2) _
    (stateNetEquiv_mem_fixedNets k _ _ _ _ r hdim xb.2) _
    (stateNetEquiv_mem_fixedNets k _ _ _ _ r hdim xT.2)
    (fun g θ => (hT.bandNet_stateNetEquiv hsT r g θ w xT.1).trans ((hx g θ).trans (by
      refine congrArg (hA.bandNet hsA g θ r w) (LinearMap.congr_fun (tubeNet_congr _ _ _
        hya.symm hR₃.symm ?_ r) _)
      exact hπ₁.trans (evaluation_eq_castPairing hya.symm hR₃.symm c₃.hom aa.hom))))
    φ (by
      simp only [rimSides, pathSides, rimPaths, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, sL, sR, sU, List.reverse_reverse] at hφ ⊢
      exact hφ) φ₃ hφ₃ f hf
  obtain ⟨e, he⟩ := comp_row_rightTree (V₀ := (S.colour i₀ : DrinfeldCenter C))
    (V₁ := (S.colour i₁ : DrinfeldCenter C)) (V₂ := (S.colour i₂ : DrinfeldCenter C))
    (V₃ := (S.colour i₃ : DrinfeldCenter C)) e₀ e₁ e₂ e₃ hy₃ hLb hLa hRa hz a₃ qb ba ca
  refine ⟨G₀ ≫ eqToHom e, ?_, ?_⟩
  · refine cast (congrArg (fun Φ => IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) Tr Φ
      (Tr.block σ z b₀) ((DrinfeldCenter.forget C).map (G₀ ≫ eqToHom e))) ?_) (hG₀.cast e)
    refine funext fun g => funext fun θ => congrArg (h.bandNet hs g θ r w) ?_
    refine (LinearMap.congr_fun (tubeNet_congr _ _ _ hyb.symm hzc' ?_ r) _).symm
    refine Eq.trans (hπ₂.trans
      (evaluation_eq_castPairing hyb.symm hzc' (eqToHom ez ≫ b₃.hom) ab.hom))
      (congrArg (castPairing _ _) ?_)
    exact congrArg (fun c => (c ⊗ₘ (eqToHom hyb ≫ ab.hom)) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C))
      (eqToHom_trans_assoc _ _ _)
  erw [Category.assoc]
  refine (congrArg (G₀ ≫ ·) he).trans ?_
  refine (hG₀' _ _ _).trans ?_
  rw [hCL, hCR, hC₀, hCU']
  simp only [Nat.add_sub_cancel]
  erw [hbend, ← hΦφ, eqToHom_trans_assoc, ← hΦf]
  exact smul_comp_idLeg _ _ _ _

end Trees

end ShortProofs.TuraevViroExtended

end
