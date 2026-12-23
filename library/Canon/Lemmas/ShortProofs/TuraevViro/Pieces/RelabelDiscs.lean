/-
State sums between surfaces whose discs are renamed.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.States
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure

/-!
# Renamed discs

When two closures of one triangulated surface differ by a bijection of the discs, the pure vectors
of the one are those of the other.  So a relative complex between two surfaces read with other
names of the discs has the same state sum.

## Main results

* `IsRelabelling.isPart`: renamed discs make one surface a part of the other.
* `IsRelabelling.relabel_stateInsert_discs`: the vector of a state.
* `IsRelabelling.map_comp_relabel_discs`: the state sum.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision
open ShortProofs.TuraevViro (IsPart DiscClosureStates.stateExtract_incl
  DiscClosureStates.stateExtract_incl_of_ne DiscClosureStates.labelledExtract_tprod
  DiscClosureStates.labelledInsert_tprod)
open scoped TensorProduct

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

variable {n : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {v' : ι' → Fin n} {S : DiscClosure K P v}
  {S' : DiscClosure K P v'} {e : ι ≃ ι'} (h : IsRelabelling S S' (Equiv.refl (Fin n)) e)

include h in
/-- **Renamed discs make one surface a part of the other.** -/
theorem isPart : IsPart S' S id e where
  strictMono := strictMono_id
  image_mem s hs := by rwa [Finset.image_id]
  orientation _ := Iff.rfl
  rot := h.rot
  discBase := h.discBase

/-- A dart stays. -/
theorem mapDart_eq (d : K.Dart) : h.mapDart d = d :=
  rfl

/-- A triangle stays a triangle with the same name. -/
theorem cells_face_inl (t : K.OrdTriangle) : h.cells.face (Sum.inl t) = Sum.inl t :=
  S'.face_side t

/-- An edge stays. -/
theorem cells_edge (a : K.OrdEdge) : h.cells.edge a = a :=
  edge_dart a

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι' → Center C)

include h in
omit [IsSpherical C] [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- The discs have the same words. -/
theorem discSides_discs (l : K.OrdEdge → SimpleClass C) (a : ι) :
    S.discSides (Y ∘ e) l a = S'.discSides Y l (e a) :=
  h.isPart.discSides_eq Y (fun _ => rfl) a

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

include hr in
omit [IsSpherical C] in
/-- **A pure vector under renamed discs**: the vectors of the cells are those of the old ones. -/
theorem relabel_incl_discs (l : K.OrdEdge → SimpleClass C)
    (ψ : ∀ c, 𝟙_ C ⟶ discWord (S.colours (Y ∘ e) c)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) c))
    (x : ∀ c, 𝟙_ C ⟶ discWord (S'.colours Y c)
      (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c))
    (hx : ∀ c H, x (Sum.map id e c) = ψ c ≫ eqToHom H) :
    h.relabel k Y r (discLabelIncl k S.toMap S.orientation S.base (S.colours (Y ∘ e)) l
        (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k S'.toMap S'.orientation S'.base (S'.colours Y) l
        (PiTensorProduct.tprod k x) := by
  classical
  have hpull : h.cells.pullOrientation S'.orientation = S.orientation := rfl
  have hA : ∀ a, agree S.toMap S.orientation (h.cells.pullOrientation S'.orientation) a = true :=
    fun a => by
      obtain ⟨d, rfl⟩ := Dart.edge_surjective a
      rw [hpull]
      exact (beq_eq_agree S.toMap S.orientation S.orientation d).symm.trans (beq_self_eq_true _)
  have hL : ∀ a, reverseLabel k S.toMap S.orientation (h.cells.pullOrientation S'.orientation) l a =
      l (h.cells.edge a) := fun a =>
    (reverseLabel_of_agree k _ _ _ l (hA a)).trans (congrArg l (h.cells_edge a).symm)
  refine h.relabel_tprod k Y r hr hL
    (outIso k S.orientation (h.cells.pullOrientation S'.orientation) l) ψ x fun c => ?_
  have hc : h.cells.face c = Sum.map id e c := by
    rcases c with t | a
    exacts [h.cells_face_inl t, h.cells_face_inr a]
  have key : ∀ c' (_ : c' = h.cells.face c)
      (ξ : 𝟙_ C ⟶ discWord (S'.colours Y (h.cells.face c))
        (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) (h.cells.face c))) H,
      x c' = ξ ≫ eqToHom H → x (h.cells.face c) = ξ := by
    rintro _ rfl ξ H hξ
    rw [hξ]
    exact Category.comp_id ξ
  have hbase : h.cells.dart (S.base.1 c) = S'.base.1 (h.cells.face c) := by
    rcases c with t | a
    · rw [h.cells_face_inl t]
      rfl
    · exact h.base_face Y (Sum.inr a) (fun he => by cases he)
  have hw : discWord (S.colours (Y ∘ e) c)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) c) =
      discWord (S'.colours Y (h.cells.face c))
        (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) (h.cells.face c)) := by
    rw [hc]
    exact h.isPart.embedding.discWord_eq (X := fun a => (l a).out) (Y := S'.colours Y)
      (fun _ => rfl) (h.isPart.colours_eq Y) c
  rw [h.cells.vertexImage_of_agree k (h.colours_face Y) (h.base_face Y) hL _ hbase
    (fun d _ => rfl) (fun d _ H => outIso_of_agree k _ _ l (hA _) H) hw]
  refine key (Sum.map id e c) hc.symm _ (by rw [hc]) ?_
  rw [Category.assoc, eqToHom_trans]
  exact hx c _

include hr in
open Classical in
/-- **The vector of a state under renamed discs.** -/
theorem relabel_stateInsert_discs (l : K.OrdEdge → SimpleClass C)
    (σ : ∀ t, DiscClosure.State k l t) (y : ∀ a, 𝟙_ C ⟶ S.discSides (Y ∘ e) l a)
    (y' : ∀ a, 𝟙_ C ⟶ S'.discSides Y l a)
    (hy : ∀ a, y' (e a) = y a ≫ eqToHom (h.discSides_discs Y l a)) :
    h.relabel k Y r (S.stateInsert k (Y ∘ e) l σ (PiTensorProduct.tprod k y)) =
      S'.stateInsert k Y l σ (PiTensorProduct.tprod k y') := by
  let ψ : ∀ c, 𝟙_ C ⟶ discWord (S.colours (Y ∘ e) c)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) c) := fun c =>
    match c with
    | .inl t => S.triangleStateVector k l t (σ t)
    | .inr a => y a
  let x : ∀ c, 𝟙_ C ⟶ discWord (S'.colours Y c)
      (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c) := fun c =>
    match c with
    | .inl t => S'.triangleStateVector k l t (σ t)
    | .inr a => y' a
  have h₁ := congrArg (S.include_ k (Y ∘ e) l)
    (DiscClosureStates.labelledInsert_tprod k S (Y ∘ e) l σ y ψ (fun _ => rfl) fun _ => rfl)
  have h₂ := congrArg (S'.include_ k Y l)
    (DiscClosureStates.labelledInsert_tprod k S' Y l σ y' x (fun _ => rfl) fun _ => rfl)
  refine ((congrArg (h.relabel k Y r) h₁).trans
    (h.relabel_incl_discs k Y r hr l ψ x fun c H => ?_)).trans h₂.symm
  rcases c with t | a
  · exact (h.isPart.triangleStateVector_map k l t (σ t)).symm
  · exact hy a

include hr in
open Classical in
/-- **The coordinate of a state of a pure vector under renamed discs**: the scalar stays and the
vectors of the discs are renamed. -/
theorem stateExtract_relabel_discs [Fintype K.OrdTriangle] (l : K.OrdEdge → SimpleClass C)
    (σ : ∀ t, DiscClosure.State k l t)
    (ψ : ∀ c, 𝟙_ C ⟶ discWord (S.colours (Y ∘ e) c)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) c)) :
    ∃ (c : k) (y : ∀ a, 𝟙_ C ⟶ S'.discSides Y l a),
      (∀ a, y (e a) = ψ (Sum.inr a) ≫ eqToHom (h.discSides_discs Y l a)) ∧
      S.stateExtract k (Y ∘ e) l σ
          (discLabelIncl k S.toMap S.orientation S.base (S.colours (Y ∘ e)) l
            (PiTensorProduct.tprod k ψ)) =
        c • PiTensorProduct.tprod k (fun a => ψ (Sum.inr a)) ∧
      S'.stateExtract k Y l σ (h.relabel k Y r
          (discLabelIncl k S.toMap S.orientation S.base (S.colours (Y ∘ e)) l
            (PiTensorProduct.tprod k ψ))) = c • PiTensorProduct.tprod k y := by
  have hw : ∀ c, discWord (S.colours (Y ∘ e) c)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) c) =
      discWord (S'.colours Y (Sum.map id e c))
        (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) (Sum.map id e c)) :=
    h.isPart.embedding.discWord_eq (X := fun a => (l a).out) (Y := S'.colours Y) (fun _ => rfl)
      (h.isPart.colours_eq Y)
  let x : ∀ c, 𝟙_ C ⟶ discWord (S'.colours Y c)
      (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c) :=
    Equiv.piCongrLeft
      (fun c => 𝟙_ C ⟶ discWord (S'.colours Y c)
        (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c))
      ((Equiv.refl K.OrdTriangle).sumCongr e) fun c => ψ c ≫ eqToHom (hw c)
  have hx : ∀ c H, x (Sum.map id e c) = ψ c ≫ eqToHom H := fun c H =>
    Equiv.piCongrLeft_apply_apply _ _ _ c
  refine ⟨∏ t, S.triangleCoordinates k l t (ψ (Sum.inl t)) (σ t), fun a => x (Sum.inr a),
    fun a => hx (Sum.inr a) _, ?_, ?_⟩
  · exact (DiscClosureStates.stateExtract_incl k S (Y ∘ e) l σ _).trans
      (DiscClosureStates.labelledExtract_tprod k S (Y ∘ e) l σ ψ)
  · refine (congrArg (S'.stateExtract k Y l σ) (h.relabel_incl_discs k Y r hr l ψ x hx)).trans
      ((DiscClosureStates.stateExtract_incl k S' Y l σ _).trans
        ((DiscClosureStates.labelledExtract_tprod k S' Y l σ x).trans ?_))
    refine congrArg (· • _) (Finset.prod_congr rfl fun t _ => congrFun ?_ (σ t))
    refine Eq.trans (congrArg (S'.triangleCoordinates k l t)
      (hx (Sum.inl t) ((h.isPart.boundaryWord_triangle l t) ▸ rfl))) ?_
    exact h.isPart.triangleCoordinates_map k l t (ψ (Sum.inl t))

variable {n' m : ℕ} {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')}
  {w : ι → Fin n'} {w' : ι' → Fin n'} {T : DiscClosure K' P' w} {T' : DiscClosure K' P' w'}
  (h' : IsRelabelling T T' (Equiv.refl (Fin n')) e)
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S T L Q) (W' : RelativeComplex S' T' L Q) (hs : W'.source = W.source)
  (ht : W'.target = W.target)

include hs ht in
open Classical in
/-- The summands of a labelled state correspond. -/
theorem stateTerm_relabel_discs (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (z : RelativeComplex.LabelledState k C L) (x : S.space k (Y ∘ e)) :
    W'.stateTerm k Y z (h.relabel k Y r x) =
      h'.relabel k Y r (W.stateTerm k (Y ∘ e) z x) := by
  obtain ⟨src, tgt, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := W
  obtain ⟨src', tgt', u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩ := W'
  dsimp only at hs ht
  subst hs ht
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let W₁ : RelativeComplex S T L Q := ⟨src', tgt', s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  let W₂ : RelativeComplex S' T' L Q := ⟨src', tgt', u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩
  suffices H : W₂.stateTerm k Y z ∘ₗ (h.relabel k Y r).toLinearMap =
      (h'.relabel k Y r).toLinearMap ∘ₗ W₁.stateTerm k (Y ∘ e) z from LinearMap.congr_fun H x
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base (S.colours (Y ∘ e)) fun l p => ?_
  induction p using PiTensorProduct.induction_on with
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | smul_tprod c ψ =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, RelativeComplex.stateTerm]
    by_cases hl : l = z.1 ∘ W₁.sourceEdge
    · subst hl
      obtain ⟨c, y, hy, h₁, h₂⟩ := h.stateExtract_relabel_discs k Y r hr (z.1 ∘ W₁.sourceEdge)
        (W₁.sourceState k z) ψ
      refine (congrArg (fun q => T'.stateInsert k Y (z.1 ∘ W₂.targetEdge) (W₂.targetState k z)
        (discTransport k (W₂.discSides_eq Y z.1) q)) h₂).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => h'.relabel k Y r (T.stateInsert k (Y ∘ e)
        (z.1 ∘ W₁.targetEdge) (W₁.targetState k z)
        (discTransport k (W₁.discSides_eq (Y ∘ e) z.1) q))) h₁).symm
      simp only [map_smul, discTransport, PiTensorProduct.map_tprod, Linear.rightComp_apply]
      refine congrArg (c • ·) (h'.relabel_stateInsert_discs k Y r hr _ _
        (fun a => ψ (Sum.inr a) ≫ eqToHom (W₁.discSides_eq (Y ∘ e) z.1 a))
        (fun a => y a ≫ eqToHom (W₂.discSides_eq Y z.1 a)) fun a => ?_).symm
      rw [hy a]
      simp only [Category.assoc, eqToHom_trans]
    · obtain ⟨x, hx⟩ : ∃ x : S'.labelledSpace k Y l, h.relabel k Y r
          (discLabelIncl k S.toMap S.orientation S.base (S.colours (Y ∘ e)) l
            (PiTensorProduct.tprod k ψ)) = S'.include_ k Y l x :=
        ⟨_, h.relabel_incl_discs k Y r hr l ψ
          (Equiv.piCongrLeft
            (fun c => 𝟙_ C ⟶ discWord (S'.colours Y c)
              (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c))
            ((Equiv.refl K.OrdTriangle).sumCongr e) fun c => ψ c ≫ eqToHom
              (h.isPart.embedding.discWord_eq (X := fun a => (l a).out) (Y := S'.colours Y)
                (fun _ => rfl) (h.isPart.colours_eq Y) c))
          fun c H => Equiv.piCongrLeft_apply_apply _ _ _ c⟩
      have h₁ := DiscClosureStates.stateExtract_incl_of_ne k S (Y ∘ e) (z.1 ∘ W₁.sourceEdge)
        (W₁.sourceState k z) hl (PiTensorProduct.tprod k ψ)
      have h₂ := DiscClosureStates.stateExtract_incl_of_ne k S' Y (z.1 ∘ W₂.sourceEdge)
        (W₂.sourceState k z) hl x
      refine (congrArg (fun q => T'.stateInsert k Y _ _ (discTransport k (W₂.discSides_eq Y z.1)
        (S'.stateExtract k Y (z.1 ∘ W₂.sourceEdge) (W₂.sourceState k z) q))) hx).trans ?_
      refine (congrArg (fun q => T'.stateInsert k Y _ _
        (discTransport k (W₂.discSides_eq Y z.1) q)) h₂).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => h'.relabel k Y r (T.stateInsert k (Y ∘ e) _ _
        (discTransport k (W₁.discSides_eq (Y ∘ e) z.1) q))) h₁).symm
      simp

include hs ht in
/-- **The state sum of a relative complex under renamed discs.** -/
theorem map_comp_relabel_discs [Fintype ι] [Fintype ι']
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W'.map k Y r D ∘ₗ (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
      (h'.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ W.map k (Y ∘ e) r D := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype L.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine LinearMap.ext fun x => ?_
  have hweight : ∀ z, W'.stateWeight k ⟨r.1, r.2.1⟩ D z = W.stateWeight k ⟨r.1, r.2.1⟩ D z := by
    obtain ⟨src, tgt⟩ := W
    obtain ⟨src', tgt'⟩ := W'
    dsimp only at hs ht
    subst hs ht
    intro z
    rfl
  rw [W'.map_eq_sum k Y r D, W.map_eq_sum k (Y ∘ e) r D]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, hweight,
    h.stateTerm_relabel_discs k Y ⟨r.1, r.2.1⟩ h' W W' hs ht r.2.2.1]

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling
