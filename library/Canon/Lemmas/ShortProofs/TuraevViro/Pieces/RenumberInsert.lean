/-
The states of a triangulated surface under a renumbering of its vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.States
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberVector
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# States under a relabelling

A state of a relabelled surface goes to the combination of the new states whose coefficients are
the pairings of the old and new dual bases, one triangle at a time; the vectors of the discs are
carried along when the sides of the discs keep their directions.

## Main definitions

* `Pieces.IsRelabelling.tri`: the triangles of the two surfaces.

## Main results

* `Pieces.IsRelabelling.relabel_stateInsert`: the image of a state.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision
open ShortProofs.TuraevViro (DiscClosureStates.labelledInsert_tprod)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)
open scoped TensorProduct

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

section Cells

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {T : DiscClosure K P v}
  {T' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} (h : IsRelabelling T T' σ (Equiv.refl ι))

/-- The triangle that a triangle becomes. -/
def triFun (t : K.OrdTriangle) : K'.OrdTriangle :=
  (h.exists_mapFaceFun_inl t).choose

/-- It is the image of the 2-cell. -/
theorem cells_face_triFun (t : K.OrdTriangle) :
    h.cells.face (Sum.inl t) = Sum.inl (h.triFun t) :=
  (h.exists_mapFaceFun_inl t).choose_spec

/-- The triangles correspond one to one. -/
theorem bijective_triFun : Function.Bijective h.triFun := by
  refine ⟨fun s t hst => ?_, fun t' => ?_⟩
  · exact Sum.inl_injective (h.cells.face.injective
      (by rw [h.cells_face_triFun, h.cells_face_triFun, hst]))
  · obtain ⟨f, hf⟩ := h.cells.face.surjective (Sum.inl t')
    rcases f with t | a
    · exact ⟨t, Sum.inl_injective ((h.cells_face_triFun t).symm.trans hf)⟩
    · exact absurd ((h.cells_face_inr a).symm.trans hf) Sum.inr_ne_inl

/-- The triangles of the two surfaces. -/
def tri : K.OrdTriangle ≃ K'.OrdTriangle :=
  Equiv.ofBijective _ h.bijective_triFun

end Cells

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [Fintype (SimpleClass C)]

variable {n n' m m' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {T : DiscClosure K P v}
  {T' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} (h : IsRelabelling T T' σ (Equiv.refl ι))
  {M : PreAbstractSimplicialComplex (Fin m)} (ℓ : M.OrdEdge → SimpleClass C) (f : Fin m ≃ Fin m')
  {g : Fin n → Fin m} (hg : StrictMono g) {g' : Fin n' → Fin m'} (hg' : StrictMono g')
  (hσ : ∀ a, g' (σ a) = f (g a)) {l : K.OrdEdge → SimpleClass C}
  (hl : ∀ e : K.OrdEdge, l e = edgeLabels k ℓ (g e.1.1) (g e.1.2))
  {L : K'.OrdEdge → SimpleClass C}
  (hL' : ∀ e : K'.OrdEdge, L e = renumberLabels k f (edgeLabels k ℓ) (g' e.1.1) (g' e.1.2))

/-- The coefficient of a new state in the image of an old one, on one triangle. -/
def relabelCoeff (t : K.OrdTriangle) (i : DiscClosure.State k l t) {t' : K'.OrdTriangle}
    (j : DiscClosure.State k L t') : k :=
  legForm k ℓ (![t.1.1, t.1.2.1, t.1.2.2] ∉ P)
    (renumberedState k f (edgeLabels k ℓ) (fun _ _ _ => stateIndex k L t' j) (g t.1.1) (g t.1.2.1)
      (g t.1.2.2) (hg t.2.1).ne (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne)
    (constState k (edgeLabels k ℓ) (stateIndex k l t i) (g t.1.1) (g t.1.2.1) (g t.1.2.2)
      (hg t.2.1).ne (hg (t.2.1.trans t.2.2.1)).ne (hg t.2.2.1).ne)

include hσ hg hl hL' in
omit [IsAlgClosed k] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [Fintype (SimpleClass C)] in
/-- The labels of the renumbered surface are the re-oriented ones. -/
theorem reverseLabel_eq (e : K.OrdEdge) :
    reverseLabel k T.toMap T.orientation (h.cells.pullOrientation T'.orientation) l e =
      L (h.cells.edge e) := by
  set d : K.Dart := ⟨e.1, e.2.1.ne, e.2.2⟩ with hd
  have hde : T.toMap.edge d = e := edge_dart e
  have he : h.cells.edge e = (h.mapDart d).edge := rfl
  have ho : T.orientation.1 d = false := decide_eq_false (lt_asymm e.2.1)
  have ho' : (h.cells.pullOrientation T'.orientation).1 d = decide (σ e.1.2 < σ e.1.1) := rfl
  rw [he, hL']
  rcases (σ.injective.ne e.2.1.ne).lt_or_gt with h' | h'
  · have hA : agree T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
        (T.toMap.edge d) = true := by
      rw [← beq_eq_agree, ho, ho', decide_eq_false (lt_asymm h')]
      rfl
    rw [reverseLabel_of_agree k _ _ _ l (hde ▸ hA),
      show (h.mapDart d).edge = ⟨(σ e.1.1, σ e.1.2), h', (h.mapDart d).2.2⟩ from dif_pos h', hσ, hσ,
      renumberLabels_apply_of_lt k (hg e.2.1), hl]
  · have hA : agree T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
        (T.toMap.edge d) = false := by
      rw [← beq_eq_agree, ho, ho', decide_eq_true h']
      rfl
    rw [reverseLabel_of_agree_eq_false k _ _ _ l (hde ▸ hA),
      show (h.mapDart d).edge = ⟨(σ e.1.2, σ e.1.1), h', (h.mapDart d).swap.2.2⟩ from
        dif_neg (lt_asymm h'), hσ, hσ, renumberLabels_apply_of_gt k (hg e.2.1), hl]

variable [Fintype K.OrdTriangle] [Fintype K'.OrdTriangle] (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
  (hdisc : ∀ j, ∀ d ∈ walk T.toMap (T.base.1 (Sum.inr j)),
    (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1))

open Classical in
include hg hg' hσ hl hL' hdisc hr in
/-- **The image of a state.** -/
theorem relabel_stateInsert (hd : ∀ a, T.discSides Y l a = T'.discSides Y L a)
    (τ : ∀ t, DiscClosure.State k l t) :
    (h.relabel k Y r).toLinearMap ∘ₗ T.stateInsert k Y l τ =
      ∑ τ' : ∀ t', DiscClosure.State k L t',
        (∏ t, relabelCoeff k (P := P) ℓ f hg (L := L) t (τ t) (τ' (h.tri t))) •
          T'.stateInsert k Y L τ' ∘ₗ discTransport k hd := by
  classical
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  let ψ : ∀ c, 𝟙_ C ⟶ discWord (T.colours Y c)
      (boundaryWord T.toMap T.orientation T.base.1 (fun e => (l e).out) c) := fun c =>
    match c with
    | .inl t => T.triangleStateVector k l t (τ t)
    | .inr a => y a
  let x : ∀ c, 𝟙_ C ⟶ discWord (T'.colours Y c)
      (boundaryWord T'.toMap T'.orientation T'.base.1 (fun e => (L e).out) c) := fun c =>
    match c with
    | .inl t' => ∑ j, relabelCoeff k (P := P) ℓ f hg (L := L) (h.tri.symm t') (τ (h.tri.symm t')) j •
        T'.triangleStateVector k L t' j
    | .inr a => y a ≫ eqToHom (hd a)
  have cast : ∀ {c c' : K'.OrdTriangle ⊕ ι} (e : c = c'), x c = x c' ≫ eqToHom (by rw [e]) := by
    rintro c _ rfl
    simp
  have hL := h.reverseLabel_eq k ℓ f hg hσ hl hL'
  have hx : ∀ c, x (h.cells.face c) = h.cells.vertexImage k (h.colours_face Y) (h.base_face Y) hL
      (flipIso k T.toMap T.orientation (h.cells.pullOrientation T'.orientation) l) c (ψ c) := by
    rintro (t | a)
    · have ht : h.cells.face (Sum.inl t) = Sum.inl (h.tri t) := h.cells_face_triFun t
      rw [cast ht]
      refine Eq.trans ?_ (vertexImage_triangleStateVector k h hg hg' f hσ (edgeLabels k ℓ) l hl hL
        Y hL' t (h.tri t) ht (τ t) (by rw [ht]; rfl)).symm
      show (∑ j, _) ≫ _ = _
      rw [h.tri.symm_apply_apply]
      refine (Preadditive.sum_comp _ _ _).trans ?_
      refine Finset.sum_congr rfl fun j _ => (Linear.smul_comp _ _ _ _ _ _).trans ?_
      refine congrArg₂ (· • ·) ?_ rfl
      by_cases hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P <;> simp [relabelCoeff, legForm, hP]
    · have ha : h.cells.face (Sum.inr a) = Sum.inr a := h.cells_face_inr a
      rw [cast ha]
      have ho : ∀ d ∈ walk T.toMap (T.base.1 (Sum.inr a)),
          T.orientation.1 d = (h.cells.pullOrientation T'.orientation).1 d := fun d hd' =>
        decide_eq_decide.2 (hdisc a d hd')
      refine Eq.trans ?_ (h.cells.vertexImage_of_agree k (h.colours_face Y) (h.base_face Y) hL _
        (h.base_face Y (Sum.inr a) (fun e => by cases e)) ho (fun d hd' H => ?_) ?_ _).symm
      · exact (Category.assoc _ _ _).trans (congrArg (y a ≫ ·) (eqToHom_trans _ _))
      · have hA : agree T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
            (T.toMap.edge d) = true := by
          rw [← beq_eq_agree]
          exact beq_iff_eq.2 (ho d hd')
        rw [flipIso, dif_pos hA]
        exact outIso_of_agree k _ _ l hA H
      · exact (hd a).trans (by rw [ha])
  have hψ : T.stateInsert k Y l τ (PiTensorProduct.tprod k y) =
      discLabelIncl k T.toMap T.orientation T.base (T.colours Y) l (PiTensorProduct.tprod k ψ) :=
    congrArg (T.include_ k Y l) (DiscClosureStates.labelledInsert_tprod k T Y l τ y ψ
      (fun _ => rfl) fun _ => rfl)
  refine (congrArg (h.relabel k Y r) hψ).trans ((h.relabel_tprod k Y r hr hL _ ψ x hx).trans ?_)
  -- expand over the states of the new triangles
  let e := PiTensorProduct.tmulEquivDep k fun c : K'.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ discWord (T'.colours Y c)
      (boundaryWord T'.toMap T'.orientation T'.base.1 (fun e => (L e).out) c))
  have hsplit : PiTensorProduct.tprod k x = e ((PiTensorProduct.tprod k fun t' => x (Sum.inl t'))
      ⊗ₜ[k] PiTensorProduct.tprod k fun a => x (Sum.inr a)) := by
    refine Eq.trans ?_ (PiTensorProduct.tmulEquivDep_apply k _ _ _).symm
    exact congrArg _ (funext fun c => by rcases c with t | a <;> rfl)
  have hexp : (PiTensorProduct.tprod k fun t' => x (Sum.inl t')) =
      ∑ τ' : ∀ t', DiscClosure.State k L t',
        (∏ t', relabelCoeff k (P := P) ℓ f hg (L := L) (h.tri.symm t') (τ (h.tri.symm t')) (τ' t')) •
          PiTensorProduct.tprod k fun t' => T'.triangleStateVector k L t' (τ' t') := by
    refine (MultilinearMap.map_sum _ _).trans (Finset.sum_congr rfl fun τ' _ => ?_)
    exact MultilinearMap.map_smul_univ _ _ _
  have hdiscs : (discTransport k hd (PiTensorProduct.tprod k y) : T'.discsSpace k Y L) =
      PiTensorProduct.tprod k fun a => x (Sum.inr a) :=
    (PiTensorProduct.map_tprod _ _).trans rfl
  let F := (discLabelIncl k T'.toMap T'.orientation T'.base (T'.colours Y) L) ∘ₗ e.toLinearMap ∘ₗ
    (TensorProduct.mk k _ _).flip (PiTensorProduct.tprod k fun a => x (Sum.inr a))
  refine (congrArg (discLabelIncl k T'.toMap T'.orientation T'.base (T'.colours Y) L) hsplit).trans
    ((congrArg F hexp).trans ((map_sum F _ _).trans (Finset.sum_congr rfl fun τ' _ => ?_)))
  refine (map_smul F _ _).trans ?_
  rw [hdiscs]
  refine congrArg₂ (· • ·) ?_ rfl
  exact (Fintype.prod_equiv h.tri _ _ fun t => by rw [h.tri.symm_apply_apply]).symm

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling
