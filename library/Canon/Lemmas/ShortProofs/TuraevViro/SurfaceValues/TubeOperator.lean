/-
The vertex of the tube with loops, summed over the colours of the new edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeFaces
import Canon.Lemmas.StringNet.ExtendedCylinderDualPair

/-!
# The vertex of the tube with loops, summed over the colours of the new edge

The loops threaded through the sides of the tube, followed by morphisms on the edges and summed
over the colours of the new edge with the weights of the dimensions, give the vertex of the tube
made from the two discs with the loops around them.

## Main results

* `sum_discCornerVertex_tubeVertex`: the vertex of the tube, summed over the colours of the new
  edge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat TensorNetwork StateSum
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] [IsFusion k C] [IsAlgClosed k] in
/-- A dual pair after an identification of the colours. -/
theorem isDualPair_eqToHom_comp {X X' Y : C} (h : X = X') {ι : Type*} [Fintype ι]
    {b : ι → (X' ⟶ Y)} {b' : ι → (Y ⟶ X')}
    (hb : IsDualPair (tracePairing (scalarTraceForm k) X' Y) b b') :
    IsDualPair (tracePairing (scalarTraceForm k) X Y) (fun i => eqToHom h ≫ b i)
      (fun i => b' i ≫ eqToHom h.symm) := by
  subst h
  simpa using hb

omit [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The vertex of a disc with the loop around it, for equal names of the colour. -/
theorem discCornerVertex_some_comp {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    (o : Orientation M) (base : F → D) (a : V → C) (X : E → C) (c : F) {y : Option (Center C)}
    {z : Center C} (hy : y = some z) (u : 𝟙_ C ⟶ discWord y (boundaryWord M o base X c)) {W : C}
    (g : boundaryWord M o base (loopColour o a X) c ⟶ W) :
    discCornerVertex o base a X c (some z) (u ≫ eqToHom (congrArg (discWord · _) hy)) ≫ z.1 ◁ g =
      (discCornerVertex o base a X c y u ≫ discMap y g) ≫
        eqToHom (congrArg (discWord · _) hy) := by
  subst hy
  simp only [eqToHom_refl, Category.comp_id]
  rfl

omit [IsAlgClosed k] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] in
/-- A weighted double sum of composites with the same last morphisms. -/
theorem sum_smul_sum_comp {X A B D' E' : C} {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (c : ι → k) (x : ∀ i, κ i → (X ⟶ A)) (g : A ⟶ B) (i₁ : B ⟶ D')
    (e : D' ⟶ E') :
    ∑ i, c i • ∑ t, ((x i t ≫ g) ≫ i₁) ≫ e = ((∑ i, c i • ∑ t, x i t) ≫ g) ≫ i₁ ≫ e := by
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]

omit [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- A morphism after the second leg of a mate is a morphism after the mate. -/
theorem contractLeg_comp {A B W W' : C} (e : B ⊗ A ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W) (g : W ⟶ W') :
    contractLeg e (φ ≫ A ◁ g) = contractLeg e φ ≫ g := by
  calc
    _ = 𝟙 _ ⊗≫ B ◁ φ ⊗≫ ((B ⊗ A) ◁ g ≫ e ▷ W') ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [contractLeg]
      monoidal

omit [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The vertex of two glued discs, of which one has a loop around it and morphisms on the
sides. -/
theorem circleVertex_contractLeg_close {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    {P Q A A' A'' B B' : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ A ⟶ A' ⊗ P)
    (u : 𝟙_ C ⟶ z₁.1 ⊗ A) (gA : A' ⟶ A'') (v : 𝟙_ C ⟶ z₂.1 ⊗ B) (gB : B ⟶ B') (j : C) :
    circleVertex z₂ (contractLeg (A := z₁.1) (B := z₂.1) π.f
        (close cl ev ((ρ_ P).inv ≫ P ◁ u ≫ (α_ P z₁.1 A).inv ≫ (z₁.2.β P).inv ▷ A ≫
          (α_ z₁.1 P A).hom ≫ z₁.1 ◁ t ≫ (α_ z₁.1 A' P).inv) ≫ z₁.1 ◁ gA))
        (v ≫ z₂.1 ◁ gB) j =
      circleVertex z₂ (crossClose (z₂.2.β P).hom cl ev t
        (contractLeg (A := z₁.1) (B := z₂.1) π.f u)) v j ≫ (gA ⊗ₘ j ◁ (gB ▷ (jᘁ : C))) := by
  suffices key : ∀ p : z₂.1 ⊗ z₁.1 ⟶ 𝟙_ C,
      z₂.1 ◁ (z₁.2.β P).inv ≫ (α_ z₂.1 z₁.1 P).inv ≫ p ▷ P ≫ (λ_ P).hom =
        (α_ z₂.1 P z₁.1).inv ≫ (z₂.2.β P).hom ▷ z₁.1 ≫ (α_ P z₂.1 z₁.1).hom ≫ P ◁ p ≫
          (ρ_ P).hom →
      crossCup (z₂.2.β j).inv (contractLeg p (close cl ev ((ρ_ P).inv ≫ P ◁ u ≫
          (α_ P z₁.1 A).inv ≫ (z₁.2.β P).inv ▷ A ≫ (α_ z₁.1 P A).hom ≫ z₁.1 ◁ t ≫
          (α_ z₁.1 A' P).inv) ≫ z₁.1 ◁ gA)) (η_ j (jᘁ : C)) (v ≫ z₂.1 ◁ gB) =
        crossCup (z₂.2.β j).inv (crossClose (z₂.2.β P).hom cl ev t (contractLeg p u))
          (η_ j (jᘁ : C)) v ≫ (gA ⊗ₘ j ◁ (gB ▷ (jᘁ : C)))
    from key π.f (pairing_comp_inv_halfBraiding π P)
  intro p hp
  rw [contractLeg_comp, contractLeg_close_cross p _ _ hp, crossCup_natural_legs]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  (Y : F → Option (Center C)) {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- **The vertex of the tube, summed over the colours of the new edge.** -/
theorem sum_discCornerVertex_tubeVertex [Fintype (SimpleClass C)] (a : V → C)
    (l L : E → SimpleClass C) (j : SimpleClass C) {ι : SimpleClass C → Type*}
    [∀ κ, Fintype (ι κ)]
    (θ : ∀ κ, ι κ → ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g)) ⟶ j.out))
    (γ₀ : ∀ κ, ι κ → (j.out ⟶ (((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g))))
    (hθ : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k)
      ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g))) j.out) (θ κ) (γ₀ κ))
    (b : ∀ e, loopColour o a (fun e => (l e).out) e ⟶ (L e).out)
    (b' : ∀ e, (L e).out ⟶ loopColour o a (fun e => (l e).out) e)
    (β : ∀ κ, ι κ → ∀ e, loopColour (tubeOrientation base o h) a
      (fun e => (Sum.elim l (fun _ => κ) e).out) e ⟶ (Sum.elim L (fun _ => j) e).out)
    (γ : ∀ κ, ι κ → ∀ e, (Sum.elim L (fun _ => j) e).out ⟶
      loopColour (tubeOrientation base o h) a (fun e => (Sum.elim l (fun _ => κ) e).out) e)
    (hβ : ∀ κ t e, β κ t (Sum.inl e) = eqToHom (loopColour_tubeMap_inl o h a (fun e => (Sum.elim l (fun _ => κ) e).out) e) ≫ b e)
    (hγ : ∀ κ t e, γ κ t (Sum.inl e) = b' e ≫ eqToHom (loopColour_tubeMap_inl o h a (fun e => (Sum.elim l (fun _ => κ) e).out) e).symm)
    (hβ₀ : ∀ κ t, β κ t (Sum.inr PUnit.unit) =
      eqToHom (loopColour_tubeMap_inr o h a fun e => (Sum.elim l (fun _ => κ) e).out) ≫ θ κ t)
    (hγ₀ : ∀ κ t, γ κ t (Sum.inr PUnit.unit) =
      γ₀ κ t ≫ eqToHom (loopColour_tubeMap_inr o h a fun e => (Sum.elim l (fun _ => κ) e).out).symm)
    (u : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
    (v : 𝟙_ C ⟶ discWord (Y g) (boundaryWord M o base.1 (fun e => (l e).out) g)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
      discCornerVertex (tubeOrientation base o h) (tubeBase M base h).1 a
          (fun e => (Sum.elim l (fun _ => κ) e).out) ⟨f, h⟩ (tubeColours f g Y ⟨f, h⟩)
          (tubeVertex o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π u v) ≫
        discMap (tubeColours f g Y ⟨f, h⟩)
          (listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
              (β κ t ((tubeMap M base h).edge z)) (γ κ t ((tubeMap M base h).edge z)))
            (walk (tubeMap M base h) (Sum.inl (base.1 f)))) =
      tubeVertex o h Y (fun e => (Sum.elim L (fun _ => j) e).out) hf hg π
        (discCornerVertex o base.1 a (fun e => (l e).out) f (Y f) u ≫
          discMap (Y f) (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
            (walk M (base.1 f))))
        (discCornerVertex o base.1 a (fun e => (l e).out) g (Y g) v ≫
          discMap (Y g) (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
            (walk M (base.1 g)))) := by
  have hG := fun c => listMap_comp (loopConv o a (fun e => (l e).out))
    (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 c))
  refine (Finset.sum_congr rfl fun κ _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
    discCornerVertex_tubeVertex o h Y a (β κ t) (γ κ t) b b' (hβ κ t) (hγ κ t) hf hg π (θ κ t)
      (γ₀ κ t) (hβ₀ κ t) (hγ₀ κ t) u v)).trans ?_
  refine (sum_smul_sum_comp k (fun κ : SimpleClass C => PivotalCategoryB.scalarDim k κ.out)
    (fun κ t => mergedClose (pivotalCoevaluation (a (M.vert (base.1 f))))
      (discThread base o a (fun e => (l e).out) f) (discThread base o a (fun e => (l e).out) g)
      (θ κ t)
      (negConv (a (M.vert (base.1 g))) κ.out (a (M.vert (base.1 f))) ≫
        ((γ₀ κ t)ᘁ : ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g)))ᘁ ⟶
          ((j.out)ᘁ : C)))
      (circleVertex z₂
        (contractLeg (A := z₁.1) (B := z₂.1) π.f (u ≫ eqToHom (congrArg (discWord · _) hf)))
        (v ≫ eqToHom (congrArg (discWord · _) hg)) κ.out))
    (listMap (fun d => loopConv o a (fun e => (l e).out) d ≫
        signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 f)) ⊗ₘ
      j.out ◁ (listMap (fun d => loopConv o a (fun e => (l e).out) d ≫
        signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 g)) ▷ ((j.out)ᘁ : C)))
    (tubeWordIso o h (fun e => (Sum.elim L (fun _ => j) e).out)).hom
    (eqToHom (discWord_tubeColours h Y _).symm)).trans ?_
  refine congrArg (· ≫ (tubeWordIso o h (fun e => (Sum.elim L (fun _ => j) e).out)).hom ≫ _) ?_
  refine Eq.trans ?_ (congrArg₂
    (fun x y => circleVertex z₂ (contractLeg (A := z₁.1) (B := z₂.1) π.f x) y j.out)
    (discCornerVertex_some_comp o base.1 a (fun e => (l e).out) f hf u
      (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 f))))
    (discCornerVertex_some_comp o base.1 a (fun e => (l e).out) g hg v
      (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 g)))))
  refine Eq.trans ?_ (congrArg₂
    (fun x y => circleVertex z₂ (contractLeg (A := z₁.1) (B := z₂.1) π.f x) y j.out)
    (((congrArg (· ≫ _) (discCornerVertex_some base o a (fun e => (l e).out) f z₁
      (u ≫ eqToHom (congrArg (discWord · _) hf)))).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
          (congrArg (z₁.1 ◁ ·) (hG f).symm)))).symm
    (((congrArg (· ≫ _) (discCornerVertex_some base o a (fun e => (l e).out) g z₂
      (v ≫ eqToHom (congrArg (discWord · _) hg)))).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
          (congrArg (z₂.1 ◁ ·) (hG g).symm)))).symm)
  refine Eq.trans ?_ (circleVertex_contractLeg_close π _ _ _ _ _ _ _ j.out).symm
  exact congrArg (· ≫ _) (sum_scalarDim_smul_mergedClose k ‹_› (a (M.vert (base.1 f)))
    (a (M.vert (base.1 g))) j.out z₂ _ _ θ γ₀ hθ _ _)

end ShortProofs.TuraevViroExtended
