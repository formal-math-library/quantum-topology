/-
The operators of loops in the coordinates of the states of a triangulated surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOperator
import Canon.Lemmas.StringNet.ExtendedCylinderDualPair
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# The entries of the operators of loops

On a triangulated surface closed by discs, the coordinate at a state of the operator of loops
applied to a state is a sum, over the members of dual pairs on the edges, of a scalar of every
triangle and a map of every disc, in which the loops are threaded through the 2-cell and the two
members act at the ends of every strand.

## Main definitions

* `ShortProofs.TuraevViroExtended.dressedFace`: the map of one 2-cell.
* `ShortProofs.TuraevViroExtended.triangleEntry`: its coordinate at the states of a triangle.

## Main results

* `ShortProofs.TuraevViroExtended.stateExtract_loopOperator_stateInsert`: the entries.
* `ShortProofs.TuraevViroExtended.prod_triangleEntry_smul`: multiples of the morphisms on the
  strands multiply the entries.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork StateSum
  PreAbstractSimplicialComplex
open scoped TensorProduct

section Dressed

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : F → D) (Y : F → Option (Center C)) (a : V → C) {X X' : E → C}

/-- The vertex of a 2-cell with loops added and the morphisms `β`, `γ` acting on its strands. -/
def dressedFace (β : ∀ e, loopColour o a X e ⟶ X' e) (γ : ∀ e, X' e ⟶ loopColour o a X e)
    (f : F) :
    (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) →ₗ[k]
      (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X' f)) :=
  Linear.rightComp k (𝟙_ C) (discMap (Y f)
      (listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))) (walk M (base f)))) ∘ₗ
    { toFun := discCornerVertex o base a X f (Y f)
      map_add' := discCornerVertex_add M o base a X f (Y f)
      map_smul' := discCornerVertex_smul k M o base a X f (Y f) }

/-- The loops and the morphisms on the strands act 2-cell by 2-cell. -/
theorem discSignedMap_comp_discLoopsTensor (β : ∀ e, loopColour o a X e ⟶ X' e)
    (γ : ∀ e, X' e ⟶ loopColour o a X e) :
    discSignedMap k M o base Y β γ ∘ₗ discLoopsTensor k M o base Y a X =
      PiTensorProduct.map (dressedFace k M o base Y a β γ) := by
  rw [discSignedMap, discLoopsTensor, ← PiTensorProduct.map_comp]
  rfl

end Dressed

open TuraevViro (DiscClosure)
open TuraevViro.DiscClosure (State triangleStateVector triangleCoordinates)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C) (a : Fin n → C)
  (l l' : K.OrdEdge → SimpleClass C)

/-- The coordinate at the state `j` of the vertex of the state `i` with loops and morphisms on
the strands. -/
def triangleEntry (β : ∀ e, loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation a (fun e => (l e).out) e)
    (t : K.OrdTriangle) (i : State k l t) (j : State k l' t) : k :=
  S.triangleCoordinates k l' t
    (dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a β γ (Sum.inl t)
      (S.triangleStateVector k l t i)) j

open Classical in
/-- The coordinate at a state of a map that acts 2-cell by 2-cell, on the vector of a state. -/
theorem labelledExtract_map_labelledInsert [hfin : Fintype K.OrdTriangle]
    (σ : ∀ t, State k l t) (τ : ∀ t, State k l' t)
    (g : ∀ f : K.OrdTriangle ⊕ ι,
      (𝟙_ C ⟶ discWord (S.colours Y f)
        (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f)) →ₗ[k]
      (𝟙_ C ⟶ discWord (S.colours Y f)
        (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l' e).out) f))) :
    S.labelledExtract k Y l' τ ∘ₗ PiTensorProduct.map g ∘ₗ S.labelledInsert k Y l σ =
      (∏ t, S.triangleCoordinates k l' t (g (Sum.inl t) (S.triangleStateVector k l t (σ t)))
        (τ t)) • PiTensorProduct.map fun j => g (Sum.inr j) := by
  obtain rfl : hfin = @Fintype.ofFinite _ Subtype.finite := Subsingleton.elim _ _
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  let e := PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
      S.base.1 (fun e => (l' e).out) f))
  let c : (⨂[k] t : K.OrdTriangle, (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1
      (fun e => (l' e).out) (Sum.inl t))) →ₗ[k] k :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
      fun t => LinearMap.proj (τ t) ∘ₗ S.triangleCoordinates k l' t)
  let u := PiTensorProduct.tprod k fun t =>
    g (Sum.inl t) (S.triangleStateVector k l t (σ t))
  let w := PiTensorProduct.tprod k fun j => g (Sum.inr j) (ψ j)
  have h1 : PiTensorProduct.map g
      (S.labelledInsert k Y l σ (PiTensorProduct.tprod k ψ)) = e (u ⊗ₜ[k] w) := by
    refine (congrArg (PiTensorProduct.map g) (PiTensorProduct.tmulEquivDep_apply _ _ _ _)).trans
      ((PiTensorProduct.map_tprod _ _).trans ?_)
    refine Eq.trans ?_ (PiTensorProduct.tmulEquivDep_apply _ _ _ _).symm
    congr 1
    funext f
    rcases f with t | j <;> rfl
  have hc : c u = ∏ t, S.triangleCoordinates k l' t
      (g (Sum.inl t) (S.triangleStateVector k l t (σ t))) (τ t) :=
    PiTensorProduct.lift.tprod _
  refine (congrArg (S.labelledExtract k Y l' τ) h1).trans ?_
  refine (congrArg (fun y => TensorProduct.lid k _ (TensorProduct.map c LinearMap.id y))
    (e.symm_apply_apply (u ⊗ₜ[k] w))).trans ?_
  refine (?_ : c u • w = _)
  rw [hc]
  exact congrArg _ (PiTensorProduct.map_tprod _ _).symm

open Classical in
/-- The coordinate at a state of a vector of the summand of its labelling. -/
theorem stateExtract_discLabelIncl_self (τ : ∀ t, State k l' t) (z : S.labelledSpace k Y l') :
    S.stateExtract k Y l' τ (discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l' z) =
      S.labelledExtract k Y l' τ z :=
  congrArg (S.labelledExtract k Y l' τ)
    (DirectSum.component.lof_self (M := fun l => S.labelledSpace k Y l) k l' z)

open Classical in
/-- The coordinate at a state of a vector of another summand. -/
theorem stateExtract_discLabelIncl_of_ne (τ : ∀ t, State k l' t) (h : l ≠ l')
    (z : S.labelledSpace k Y l) :
    S.stateExtract k Y l' τ (discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l z) = 0 :=
  (congrArg (S.labelledExtract k Y l' τ)
    ((DirectSum.component.of (M := fun l => S.labelledSpace k Y l) (R := k) l' l z).trans
      (dif_neg h))).trans (map_zero _)

open Classical in
/-- **The entries of the operator of loops**, with any dual pairs on the edges. -/
theorem stateExtract_loopOperator_stateInsert [Fintype K.OrdTriangle] [Fintype K.OrdEdge]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (σ : ∀ t, State k l t) (τ : ∀ t, State k l' t) {κ : K.OrdEdge → Type*} [∀ e, Fintype (κ e)]
    (b : ∀ e, κ e → (loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out))
    (b' : ∀ e, κ e → ((l' e).out ⟶ loopColour S.orientation a (fun e => (l e).out) e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k)
      (loopColour S.orientation a (fun e => (l e).out) e) (l' e).out) (b e) (b' e)) :
    S.stateExtract k Y l' τ ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r a ∘ₗ
        S.stateInsert k Y l σ =
      (∏ e, r.1 (l e) * r.1 (l' e)) • ∑ s : ∀ e, κ e,
        (∏ t, triangleEntry k S Y a l l' (fun e => b e (s e)) (fun e => b' e (s e)) t (σ t) (τ t)) •
          PiTensorProduct.map fun j =>
            dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a
              (fun e => b e (s e)) (fun e => b' e (s e)) (Sum.inr j) := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hproj : discProject k S.toMap S.orientation S.base.1 (S.colours Y)
      (loopColour S.orientation a fun e => (l e).out) (fun e => (l' e).out) ∘ₗ
      discLoopsTensor k S.toMap S.orientation S.base.1 (S.colours Y) a (fun e => (l e).out) =
      ∑ s : ∀ e, κ e, PiTensorProduct.map (dressedFace k S.toMap S.orientation S.base.1
        (S.colours Y) a (fun e => b e (s e)) (fun e => b' e (s e))) := by
    rw [discProject_eq_sum k S.toMap S.orientation S.base.1 S.base.2 (S.colours Y) _ _ b b' hb]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact LinearMap.congr_fun (discSignedMap_comp_discLoopsTensor k S.toMap S.orientation S.base.1
      (S.colours Y) a (X := fun e => (l e).out) (X' := fun e => (l' e).out)
      (fun e => b e (s e)) (fun e => b' e (s e))) z
  refine LinearMap.ext fun x => ?_
  have h0 := loopOperator_discLabelIncl k S.toMap S.orientation S.base r (S.colours Y) a l
    (S.labelledInsert k Y l σ x)
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype] at h0
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  refine (congrArg (S.stateExtract k Y l' τ) h0).trans ?_
  refine (congrArg (S.stateExtract k Y l' τ) (LinearMap.sum_apply _ _ _)).trans ?_
  refine (map_sum (S.stateExtract k Y l' τ) _ _).trans ?_
  refine (Finset.sum_eq_single l' (fun l'' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · exact (map_smul (S.stateExtract k Y l' τ) _ _).trans ((congrArg (_ • ·)
      (stateExtract_discLabelIncl_of_ne k S Y l'' l' τ hne _)).trans (smul_zero _))
  · have hx := (LinearMap.congr_fun hproj (S.labelledInsert k Y l σ x)).trans
      (LinearMap.sum_apply _ _ _)
    refine (map_smul (S.stateExtract k Y l' τ) _ _).trans ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    refine congrArg _ ((stateExtract_discLabelIncl_self k S Y l' τ _).trans
      ((congrArg (S.labelledExtract k Y l' τ) hx).trans ?_))
    refine (map_sum (S.labelledExtract k Y l' τ) _ _).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    exact LinearMap.congr_fun (labelledExtract_map_labelledInsert k S Y l l' σ τ _) x

open Classical in
/-- Multiples of the morphisms on the strands multiply the product of the scalars of the
triangles and the map of the discs by all factors. -/
theorem prod_triangleEntry_smul [Fintype K.OrdTriangle] [Fintype K.OrdEdge]
    (σ : ∀ t, State k l t) (τ : ∀ t, State k l' t) (c c' : K.OrdEdge → k)
    (β : ∀ e, loopColour S.orientation a (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation a (fun e => (l e).out) e) :
    (∏ t, triangleEntry k S Y a l l' (fun e => c e • β e) (fun e => c' e • γ e) t (σ t) (τ t)) •
        PiTensorProduct.map (fun j => dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a
          (fun e => c e • β e) (fun e => c' e • γ e) (Sum.inr j)) =
      ((∏ e, c e) * ∏ e, c' e) •
        ((∏ t, triangleEntry k S Y a l l' β γ t (σ t) (τ t)) •
          PiTensorProduct.map fun j => dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) a
            β γ (Sum.inr j)) := by
  let Φ := discSignedMultilinear k S.toMap S.orientation S.base.1 (S.colours Y) S.base.2
    (loopColour S.orientation a fun e => (l e).out) (fun e => (l' e).out)
  have h : discSignedMap k S.toMap S.orientation S.base.1 (S.colours Y) (fun e => c e • β e)
      (fun e => c' e • γ e) = ((∏ e, c e) * ∏ e, c' e) •
      discSignedMap k S.toMap S.orientation S.base.1 (S.colours Y) β γ := by
    have h1 := congrArg (fun Ψ => Ψ fun e => c' e • γ e) (Φ.map_smul_univ c β)
    rw [_root_.smul_apply, (Φ β).map_smul_univ c' γ, smul_smul] at h1
    exact h1
  have h2 := congrArg (fun f => f ∘ₗ
    discLoopsTensor k S.toMap S.orientation S.base.1 (S.colours Y) a (fun e => (l e).out)) h
  simp only [LinearMap.smul_comp, discSignedMap_comp_discLoopsTensor] at h2
  refine (labelledExtract_map_labelledInsert k S Y l l' σ τ _).symm.trans (Eq.trans ?_
    (congrArg (((∏ e, c e) * ∏ e, c' e) • ·) (labelledExtract_map_labelledInsert k S Y l l' σ τ _)))
  refine LinearMap.ext fun x => ?_
  exact (congrArg (fun f => S.labelledExtract k Y l' τ (f (S.labelledInsert k Y l σ x))) h2).trans
    (map_smul (S.labelledExtract k Y l' τ) _ _)

end ShortProofs.TuraevViroExtended
