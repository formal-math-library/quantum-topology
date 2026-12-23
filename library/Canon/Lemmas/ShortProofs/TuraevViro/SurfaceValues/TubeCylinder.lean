/-
The cylinder operator of the decomposition with a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeOperator
import Canon.TuraevViro.Extended.Projector

/-!
# The cylinder operator and the states of two discs as states of the tube

The cylinder operator of the decomposition with a tube, applied to the states of two discs made
into states of the tube, gives the states of the tube made from their images under the cylinder
operator of the decomposition with the two discs.

## Main results

* `discProject_tubeMap_eq_sum`: the vertical 2-cells of the decomposition with a tube.
* `sum_discProject_discLoopsTensor_tubeTensor`: the operator on one labelling of the old edges.
* `cylinderOperator_comp_tubeInsertion`: the two operators and the map between the state spaces.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat TensorNetwork StateSum
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  (Y : F → Option (Center C)) {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

omit [IsAlgClosed k] [Finite D] in
/-- The weights of the two operators agree. -/
theorem smul_sum_tubeWeight {S V' : Type*} [Fintype S] [Fintype E] [DecidableEq E] [Fintype V']
    [DecidableEq V'] {W : Type*} [AddCommMonoid W] [Module k W] (r d : S → k)
    (hr : ∀ i, r i ^ 2 = d i) (c : k) (w : (V' → S) → k) (l : E → S)
    (F' : (E ⊕ PUnit.{t + 1} → S) → (V' → S) → S → W) (G : (E → S) → (V' → S) → S → W)
    (hG : ∀ L a j, ∑ κ, d κ • F' (Sum.elim L fun _ => j) a κ = G L a j) :
    ∑ κ, r κ • c • ∑ l' : E ⊕ PUnit.{t + 1} → S, ∑ a,
        (w a * ∏ e, r (Sum.elim l (fun _ => κ) e) * r (l' e)) • F' l' a κ =
      c • ∑ L, ∑ a, (w a * ∏ e, r (l e) * r (L e)) • ∑ j, r j • G L a j := by
  have key : ∀ G' : (E ⊕ PUnit.{t + 1} → S) → W,
      ∑ l', G' l' = ∑ L, ∑ j, G' (Sum.elim L fun _ => j) := fun G' =>
    (Fintype.sum_equiv (((Equiv.refl (E → S)).prodCongr (Equiv.funUnique PUnit.{t + 1} S).symm).trans
      (Equiv.sumArrowEquivProdArrow E PUnit.{t + 1} S).symm)
      (fun p => G' (Sum.elim p.1 fun _ => p.2)) G' fun _ => rfl).symm.trans
      (Fintype.sum_prod_type _)
  simp only [key, Finset.smul_sum, smul_smul, ← hG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (V' → S)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, ← hr]
  ring

section Edge

variable (a : V → C) {X L : E ⊕ PUnit.{t + 1} → C}

/-- The morphisms on the edges of the decomposition with a tube from those on the old edges and
that on the new edge. -/
def tubeEdgeMap (b : ∀ e, loopColour o a (fun e => X (Sum.inl e)) e ⟶ L (Sum.inl e))
    (θ : (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)) ⟶
      L (Sum.inr PUnit.unit)) :
    ∀ e, loopColour (tubeOrientation base o h) a X e ⟶ L e
  | Sum.inl e => eqToHom (loopColour_tubeMap_inl o h a X e) ≫ b e
  | Sum.inr PUnit.unit => eqToHom (loopColour_tubeMap_inr o h a X) ≫ θ

/-- The morphisms in the other direction on the edges of the decomposition with a tube. -/
def tubeEdgeDual (b' : ∀ e, L (Sum.inl e) ⟶ loopColour o a (fun e => X (Sum.inl e)) e)
    (γ₀ : L (Sum.inr PUnit.unit) ⟶
      (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g))) :
    ∀ e, L e ⟶ loopColour (tubeOrientation base o h) a X e
  | Sum.inl e => b' e ≫ eqToHom (loopColour_tubeMap_inl o h a X e).symm
  | Sum.inr PUnit.unit => γ₀ ≫ eqToHom (loopColour_tubeMap_inr o h a X).symm

omit [IsSpherical C] in
/-- The vertical 2-cells of the decomposition with a tube, with dual pairs on the old edges and
on the new one. -/
theorem discProject_tubeMap_eq_sum [Fintype E] [DecidableEq E] (Y' : {a : F // a ≠ g} →
      Option (Center C)) {n : E → ℕ} {n₀ : ℕ}
    (b : ∀ e, Fin (n e) → (loopColour o a (fun e => X (Sum.inl e)) e ⟶ L (Sum.inl e)))
    (b' : ∀ e, Fin (n e) → (L (Sum.inl e) ⟶ loopColour o a (fun e => X (Sum.inl e)) e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour o a (fun e => X (Sum.inl e)) e) (L (Sum.inl e))) (b e) (b' e))
    (θ : Fin n₀ → ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗
      a (M.vert (base.1 g)) ⟶ L (Sum.inr PUnit.unit)))
    (γ₀ : Fin n₀ → (L (Sum.inr PUnit.unit) ⟶ (((a (M.vert (base.1 f)))ᘁ : C) ⊗
      X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g))))
    (hθ : IsDualPair (tracePairing (scalarTraceForm k)
      ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)))
        (L (Sum.inr PUnit.unit))) θ γ₀) :
    discProject k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Y'
        (loopColour (tubeOrientation base o h) a X) L =
      ∑ s : ∀ e, Fin (n e), ∑ i, PiTensorProduct.map fun c => Linear.rightComp k (𝟙_ C)
        (discMap (Y' c) (listMap (fun z =>
            signedMap ((tubeOrientation base o h).1 z)
              (tubeEdgeMap o h a (fun e => b e (s e)) (θ i) ((tubeMap M base h).edge z))
              (tubeEdgeDual o h a (fun e => b' e (s e)) (γ₀ i) ((tubeMap M base h).edge z)))
          (walk (tubeMap M base h) ((tubeBase M base h).1 c)))) := by
  classical
  let J : E ⊕ PUnit.{t + 1} → Type := Sum.elim (fun e => Fin (n e)) fun _ => Fin n₀
  let _ : ∀ e, Fintype (J e) := by
    rintro (e | e)
    exacts [Fin.fintype _, Fin.fintype _]
  let bJ : ∀ e, J e → (loopColour (tubeOrientation base o h) a X e ⟶ L e) := fun e => match e with
    | Sum.inl e => fun i => eqToHom (loopColour_tubeMap_inl o h a X e) ≫ b e i
    | Sum.inr PUnit.unit => fun i => eqToHom (loopColour_tubeMap_inr o h a X) ≫ θ i
  let bJ' : ∀ e, J e → (L e ⟶ loopColour (tubeOrientation base o h) a X e) := fun e => match e with
    | Sum.inl e => fun i => b' e i ≫ eqToHom (loopColour_tubeMap_inl o h a X e).symm
    | Sum.inr PUnit.unit => fun i => γ₀ i ≫ eqToHom (loopColour_tubeMap_inr o h a X).symm
  have hbJ : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour (tubeOrientation base o h) a X e) (L e)) (bJ e) (bJ' e) := by
    rintro (e | ⟨⟩)
    · exact isDualPair_eqToHom_comp k _ (hb e)
    · exact isDualPair_eqToHom_comp k _ hθ
  rw [discProject_eq_sum k _ _ _ (tubeBase M base h).2 _ _ _ bJ bJ' hbJ,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.sumPiEquivProdPi J).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piUnique _))) _ _ fun s => ?_
  congr 1
  funext c
  congr 3
  funext z
  rcases z with d | (_ | _) <;> rfl

open Classical in
omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The states of two discs as states of the tube, with loops and morphisms on the edges. -/
theorem map_discLoopsTensor_tubeTensor
    (b : ∀ e, loopColour o a (fun e => X (Sum.inl e)) e ⟶ L (Sum.inl e))
    (b' : ∀ e, L (Sum.inl e) ⟶ loopColour o a (fun e => X (Sum.inl e)) e)
    (θ : (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)) ⟶
      L (Sum.inr PUnit.unit))
    (γ₀ : L (Sum.inr PUnit.unit) ⟶
      (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)))
    (ψ : ∀ c : F, 𝟙_ C ⟶ discWord (Y c) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) c)) :
    PiTensorProduct.map (fun c => Linear.rightComp k (𝟙_ C)
        (discMap (tubeColours f g Y c) (listMap (fun z =>
            signedMap ((tubeOrientation base o h).1 z)
              (tubeEdgeMap o h a b θ ((tubeMap M base h).edge z))
              (tubeEdgeDual o h a b' γ₀ ((tubeMap M base h).edge z)))
          (walk (tubeMap M base h) ((tubeBase M base h).1 c)))))
        (discLoopsTensor k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (tubeColours f g Y) a X (tubeTensor k o h Y X hf hg π (PiTensorProduct.tprod k ψ))) =
      PiTensorProduct.tprod k (Function.update
        (fun c : {c : F // c ≠ g} =>
          (discCornerVertex o base.1 a (fun e => X (Sum.inl e)) c.1 (Y c.1) (ψ c.1) ≫
            discMap (Y c.1) (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
              (walk M (base.1 c.1)))) ≫ oldWord o h Y L c) ⟨f, h⟩
        (discCornerVertex (tubeOrientation base o h) (tubeBase M base h).1 a X ⟨f, h⟩
            (tubeColours f g Y ⟨f, h⟩) (tubeVertex o h Y X hf hg π (ψ f) (ψ g)) ≫
          discMap (tubeColours f g Y ⟨f, h⟩)
            (listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
                (tubeEdgeMap o h a b θ ((tubeMap M base h).edge z))
                (tubeEdgeDual o h a b' γ₀ ((tubeMap M base h).edge z)))
              (walk (tubeMap M base h) (Sum.inl (base.1 f)))))) := by
  rw [tubeTensor_tprod k o h Y X hf hg π ψ, discLoopsTensor]
  refine (congrArg _ (PiTensorProduct.map_tprod _ _)).trans
    ((PiTensorProduct.map_tprod _ _).trans ?_)
  refine congrArg _ (funext fun c => ?_)
  by_cases hc : c = ⟨f, h⟩
  · subst hc
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    exact discCornerVertex_tubeMap_of_ne o h Y a (tubeEdgeMap o h a b θ)
      (tubeEdgeDual o h a b' γ₀) b b' (fun _ => rfl) (fun _ => rfl) c
      (fun e => hc (Subtype.ext e)) (ψ c.1)

open Classical in
omit [IsSpherical C] in
/-- The vertical 2-cells and the loops applied to the states of the tube, written with dual pairs
on the old edges and on the new one. -/
theorem discProject_discLoopsTensor_tubeTensor [Fintype E] {n : E → ℕ} {n₀ : ℕ}
    (b : ∀ e, Fin (n e) → (loopColour o a (fun e => X (Sum.inl e)) e ⟶ L (Sum.inl e)))
    (b' : ∀ e, Fin (n e) → (L (Sum.inl e) ⟶ loopColour o a (fun e => X (Sum.inl e)) e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour o a (fun e => X (Sum.inl e)) e) (L (Sum.inl e))) (b e) (b' e))
    (θ : Fin n₀ → ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗
      a (M.vert (base.1 g)) ⟶ L (Sum.inr PUnit.unit)))
    (γ₀ : Fin n₀ → (L (Sum.inr PUnit.unit) ⟶ (((a (M.vert (base.1 f)))ᘁ : C) ⊗
      X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g))))
    (hθ : IsDualPair (tracePairing (scalarTraceForm k)
      ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)))
        (L (Sum.inr PUnit.unit))) θ γ₀)
    (ψ : ∀ c : F, 𝟙_ C ⟶ discWord (Y c) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) c)) :
    discProject k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
        (tubeColours f g Y) (loopColour (tubeOrientation base o h) a X) L
        (discLoopsTensor k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (tubeColours f g Y) a X (tubeTensor k o h Y X hf hg π (PiTensorProduct.tprod k ψ))) =
      ∑ s : ∀ e, Fin (n e), ∑ i, PiTensorProduct.tprod k (Function.update
        (fun c : {c : F // c ≠ g} =>
          (discCornerVertex o base.1 a (fun e => X (Sum.inl e)) c.1 (Y c.1) (ψ c.1) ≫
            discMap (Y c.1) (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (s (M.edge d)))
              (b' (M.edge d) (s (M.edge d)))) (walk M (base.1 c.1)))) ≫ oldWord o h Y L c) ⟨f, h⟩
        (discCornerVertex (tubeOrientation base o h) (tubeBase M base h).1 a X ⟨f, h⟩
            (tubeColours f g Y ⟨f, h⟩) (tubeVertex o h Y X hf hg π (ψ f) (ψ g)) ≫
          discMap (tubeColours f g Y ⟨f, h⟩)
            (listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
                (tubeEdgeMap o h a (fun e => b e (s e)) (θ i) ((tubeMap M base h).edge z))
                (tubeEdgeDual o h a (fun e => b' e (s e)) (γ₀ i) ((tubeMap M base h).edge z)))
              (walk (tubeMap M base h) (Sum.inl (base.1 f)))))) := by
  rw [discProject_tubeMap_eq_sum k o h a (tubeColours f g Y) b b' hb θ γ₀ hθ, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => map_discLoopsTensor_tubeTensor k o h Y hf hg π a
    (fun e => b e (s e)) (fun e => b' e (s e)) (θ i) (γ₀ i) ψ

end Edge

section Labels

open Classical in
/-- **The operator on one labelling of the old edges.** The vertical 2-cells and the loops, applied
to the states of the tube and summed over the colours of the new edge with their dimensions, give
the states of the tube of the vertical 2-cells and loops applied to the two discs. -/
theorem sum_discProject_discLoopsTensor_tubeTensor [Fintype E] [Fintype (SimpleClass C)]
    (a : V → C) (l L : E → SimpleClass C) (j : SimpleClass C)
    (ψ : ∀ c : F, 𝟙_ C ⟶ discWord (Y c) (boundaryWord M o base.1 (fun e => (l e).out) c)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out •
      discProject k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
        (tubeColours f g Y)
        (loopColour (tubeOrientation base o h) a fun e => (Sum.elim l (fun _ => κ) e).out)
        (fun e => (Sum.elim L (fun _ => j) e).out)
        (discLoopsTensor k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (tubeColours f g Y) a (fun e => (Sum.elim l (fun _ => κ) e).out)
          (tubeTensor k o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π
            (PiTensorProduct.tprod k ψ))) =
      tubeTensor k o h Y (fun e => (Sum.elim L (fun _ => j) e).out) hf hg π
        (discProject k M o base.1 Y (loopColour o a fun e => (l e).out) (fun e => (L e).out)
          (discLoopsTensor k M o base.1 Y a (fun e => (l e).out)
            (PiTensorProduct.tprod k ψ))) := by
  have hb := fun e => isDualPair_traceBasis k (loopColour o a (fun e => (l e).out) e) (L e).out
  have hθ := fun κ : SimpleClass C => isDualPair_traceBasis k
    ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g))) j.out
  let b := fun e => traceBasis k (loopColour o a (fun e => (l e).out) e) (L e).out
  let b' := fun e => traceDualBasis k (loopColour o a (fun e => (l e).out) e) (L e).out
  let θ := fun κ : SimpleClass C => traceBasis k
    ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g))) j.out
  let γ₀ := fun κ : SimpleClass C => traceDualBasis k
    ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ κ.out) ⊗ a (M.vert (base.1 g))) j.out
  refine (Finset.sum_congr rfl fun κ _ => congrArg _
    (discProject_discLoopsTensor_tubeTensor k o h Y hf hg π a
      (X := fun e => (Sum.elim l (fun _ => κ) e).out)
      (L := fun e => (Sum.elim L (fun _ => j) e).out) b b' hb (θ κ) (γ₀ κ) (hθ κ) ψ)).trans ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [Sum.elim_inl, ← MultilinearMap.toLinearMap_apply, ← map_smul, ← map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => congrArg _
    ((Finset.sum_congr rfl fun κ _ => Finset.smul_sum.symm).trans
      (sum_discCornerVertex_tubeVertex k o h Y hf hg π a l L j θ γ₀ hθ (fun e => b e (s e))
        (fun e => b' e (s e))
        (fun κ i => tubeEdgeMap o h a (fun e => b e (s e)) (θ κ i))
        (fun κ i => tubeEdgeDual o h a (fun e => b' e (s e)) (γ₀ κ i))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (ψ f) (ψ g)))) ?_
  rw [discProject_eq_sum k M o base.1 base.2 Y _ _ b b' hb, LinearMap.sum_apply]
  refine Eq.trans ?_
    (map_sum (tubeTensor k o h Y (fun e => (Sum.elim L (fun _ => j) e).out) hf hg π) _ _).symm
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [MultilinearMap.toLinearMap_apply]
  rw [discLoopsTensor]
  refine Eq.trans ?_ (congrArg _ ((congrArg _ (PiTensorProduct.map_tprod _ _)).trans
    (PiTensorProduct.map_tprod _ _)).symm)
  exact (tubeTensor_tprod (base := base) k o h Y (fun e => (Sum.elim L (fun _ => j) e).out) hf hg π
    fun c => discCornerVertex o base.1 a (fun e => (l e).out) c (Y c) (ψ c) ≫
      discMap (Y c) (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (s (M.edge d)))
        (b' (M.edge d) (s (M.edge d)))) (walk M (base.1 c)))).symm

end Labels

section Operator

variable [Finite E] [Finite V]

open Classical in
omit [Finite E] in
/-- The cylinder operator on the states of one labelling. -/
theorem cylinderOperator_lof {D' V' E' F' : Type t} [Finite D'] [Finite E'] [Finite V']
    (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (Y' : F' → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (l : E' → SimpleClass C)
    (x : ⨂[k] c : F', (𝟙_ C ⟶
      discWord (Y' c) (boundaryWord M' o' base'.1 (fun e => (l e).out) c))) :
    TuraevViro.cylinderOperator k M' o' base' Y' r
        (DirectSum.lof k (E' → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M' o' base' Y' fun e => (l e).out) l x) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V' •
        ∑ᶠ l' : E' → SimpleClass C, ∑ᶠ a : V' → SimpleClass C,
          ((∏ᶠ v, PivotalCategoryB.scalarDim k (a v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            DirectSum.lof k (E' → SimpleClass C)
              (fun l => extendedLabelledStateSpace k M' o' base' Y' fun e => (l e).out) l'
              (discProject k M' o' base'.1 Y'
                (loopColour o' (fun v => (a v).out) fun e => (l e).out) (fun e => (l' e).out)
                (discLoopsTensor k M' o' base'.1 Y' (fun v => (a v).out)
                  (fun e => (l e).out) x)) := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨T, hT, hTl⟩ : ∃ T : extendedStateSpace k C M' o' base' Y' →ₗ[k]
      extendedStateSpace k C M' o' base' Y',
      TuraevViro.cylinderOperator k M' o' base' Y' r =
        (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V' • T ∧
      T (DirectSum.lof k (E' → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M' o' base' Y' fun e => (l e).out) l x) =
        (∑ᶠ l' : E' → SimpleClass C, ∑ᶠ a : V' → SimpleClass C,
          ((∏ᶠ v, PivotalCategoryB.scalarDim k (a v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (DirectSum.lof k (E' → SimpleClass C)
                (fun l => extendedLabelledStateSpace k M' o' base' Y' fun e => (l e).out) l' ∘ₗ
              discProject k M' o' base'.1 Y'
                (loopColour o' (fun v => (a v).out) fun e => (l e).out) (fun e => (l' e).out) ∘ₗ
              discLoopsTensor k M' o' base'.1 Y' (fun v => (a v).out) fun e => (l e).out)) x :=
    ⟨_, rfl, DirectSum.toModule_lof (M := fun l : E' → SimpleClass C =>
      ⨂[k] c : F', (𝟙_ C ⟶
        discWord (Y' c) (boundaryWord M' o' base'.1 (fun e => (l e).out) c))) k l x⟩
  rw [hT]
  refine (LinearMap.smul_apply _ T _).trans (congrArg _ (hTl.trans ?_))
  let _ := Fintype.ofFinite E'
  let _ := Fintype.ofFinite V'
  let _ := Fintype.ofFinite (SimpleClass C)
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  rfl

open Classical in
omit [Finite E] [Finite V] [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The states of two discs with one labelling as states of the tube. -/
theorem tubeInsertion_lof [Fintype (SimpleClass C)] (r : SimpleClass C → k)
    (l : E → SimpleClass C)
    (x : ⨂[k] c : F, (𝟙_ C ⟶ discWord (Y c) (boundaryWord M o base.1 (fun e => (l e).out) c))) :
    tubeInsertion k o h Y hf hg π r
        (DirectSum.lof k (E → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l x) =
      ∑ κ : SimpleClass C, r κ •
        DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
          (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
            (tubeBase M base h) (tubeColours f g Y) fun e => (l e).out)
          (Sum.elim l fun _ => κ)
          (tubeTensor k o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π x) := by
  rw [tubeInsertion]
  exact (DirectSum.toModule_lof k _ _).trans
    ((LinearMap.congr_fun (finsum_eq_sum_of_fintype _) x).trans (LinearMap.sum_apply _ _ _))

open Classical in
/-- **The cylinder operators and the states of two discs as states of the tube.** -/
theorem cylinderOperator_comp_tubeInsertion
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    TuraevViro.cylinderOperator k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y) r ∘ₗ tubeInsertion k o h Y hf hg π r.1 =
      tubeInsertion k o h Y hf hg π r.1 ∘ₗ TuraevViro.cylinderOperator k M o base Y r := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  refine DirectSum.linearMap_ext k fun l => PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  change TuraevViro.cylinderOperator k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y) r
        (tubeInsertion k o h Y hf hg π r.1 (DirectSum.lof k (E → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l
          (PiTensorProduct.tprod k ψ))) =
      tubeInsertion k o h Y hf hg π r.1 (TuraevViro.cylinderOperator k M o base Y r
        (DirectSum.lof k (E → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l
          (PiTensorProduct.tprod k ψ)))
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite V
  refine ((congrArg _ (tubeInsertion_lof (base := base) k o h Y hf hg π r.1 l
      (PiTensorProduct.tprod k ψ))).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun κ _ =>
      (map_smul _ _ _).trans (congrArg _ (cylinderOperator_lof k (tubeMap M base h)
        (tubeOrientation base o h) (tubeBase M base h) (tubeColours f g Y) r _ _))))).trans ?_
  refine Eq.trans ?_ ((congrArg _ (cylinderOperator_lof k M o base Y r l
      (PiTensorProduct.tprod k ψ))).trans (map_smul _ _ _)).symm
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (congrArg _ ((map_sum _ _ _).trans (Finset.sum_congr rfl fun L _ =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans (congrArg _
      (tubeInsertion_lof (base := base) k o h Y hf hg π r.1 L _)))))).symm
  exact smul_sum_tubeWeight k r.1 (fun i => PivotalCategoryB.scalarDim k i.out)
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)) _ _ l _ _ fun L a j =>
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun κ _ => map_smul _ _ _)).symm.trans
        (congrArg _ (sum_discProject_discLoopsTensor_tubeTensor k o h Y hf hg π
          (fun v => (a v).out) l L j ψ))

end Operator

end ShortProofs.TuraevViroExtended
