/-
Relabellings and renamed discs commute.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscs
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion

/-!
# Relabelled surfaces with renamed discs

Renaming the discs of two surfaces commutes with the relabellings between them, whatever the
bijection of the vertices does to the orientations of the edges.

## Main results

* `IsRelabelling.relabel_square`: **relabelling commutes with renaming.**
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision
open ShortProofs.TuraevViro (CellEmbedding)
open scoped TensorProduct

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

variable {n n' : ℕ} {ι κ ι' κ' : Type} {K K₂ : PreAbstractSimplicialComplex (Fin n)}
  {K' K₂' : PreAbstractSimplicialComplex (Fin n')} {P P₂ : Set (Fin 3 → Fin n)}
  {P' P₂' : Set (Fin 3 → Fin n')} {v : ι → Fin n} {w : κ → Fin n} {v' : ι' → Fin n'}
  {w' : κ' → Fin n'} {S : DiscClosure K P v} {S₂ : DiscClosure K₂ P₂ w}
  {S' : DiscClosure K' P' v'} {S₂' : DiscClosure K₂' P₂' w'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
  {g : κ ≃ κ'} {eb : ι ≃ κ} {eb' : ι' ≃ κ'} (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : κ' → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

include hr in
omit [IsSpherical C] in
/-- **Relabelling commutes with renaming the discs.** -/
theorem relabel_square (hK : K₂ = K) (hP : P₂ = P) (hK' : K₂' = K') (hP' : P₂' = P')
    (b : IsRelabelling S S₂ (Equiv.refl _) eb) (b' : IsRelabelling S' S₂' (Equiv.refl _) eb')
    (R : IsRelabelling S S' σ e) (R₂ : IsRelabelling S₂ S₂' σ g) (hY : (Y ∘ g) ∘ eb = (Y ∘ eb') ∘ e)
    (x : S.space k ((Y ∘ g) ∘ eb)) :
    R₂.relabel k Y r (b.relabel k (Y ∘ g) r x) =
      b'.relabel k Y r (R.relabel k (Y ∘ eb') r (spaceCast k S hY x)) := by
  classical
  subst hK hP hK' hP'
  have hc : ∀ f, S.colours ((Y ∘ g) ∘ eb) f = S'.colours (Y ∘ eb') (R.cells.face f) := fun f =>
    (congrArg (S.colours · f) hY).trans (R.colours_face (Y ∘ eb') f)
  have hbs : ∀ f, S.colours ((Y ∘ g) ∘ eb) f ≠ none →
      R.cells.dart (S.base.1 f) = S'.base.1 (R.cells.face f) := fun f hf =>
    R.base_face (Y ∘ eb') f (by rwa [← hY])
  rw [R.relabel_spaceCast k r hY hc hbs]
  suffices H : (R₂.relabel k Y r).toLinearMap ∘ₗ (b.relabel k (Y ∘ g) r).toLinearMap =
      (b'.relabel k Y r).toLinearMap ∘ₗ (R.cells.state k hc hbs r).toLinearMap from
    LinearMap.congr_fun H x
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base (S.colours ((Y ∘ g) ∘ eb))
    fun l p => ?_
  induction p using PiTensorProduct.induction_on with
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | smul_tprod c ψ =>
    rw [map_smul, map_smul]
    refine (congrArg (c • ·) ?_).trans (map_smul _ _ _).symm
    set ι₁ := b.isPart.embedding
    set ι₁' := b'.isPart.embedding
    have hd : ∀ z, R₂.cells.dart (ι₁.dart z) = ι₁'.dart (R.cells.dart z) := fun z =>
      Subtype.ext rfl
    have hedge : ∀ a, ι₁.edge a = a := fun a => Subtype.ext rfl
    have hedge' : ∀ a, ι₁'.edge a = a := fun a => Subtype.ext rfl
    have hface : ∀ f, ι₁.face f = Sum.map id eb f := fun f => by
      rcases f with t | a
      exacts [congrArg Sum.inl (Subtype.ext rfl), rfl]
    have hface' : ∀ f, ι₁'.face f = Sum.map id eb' f := fun f => by
      rcases f with t | a
      exacts [congrArg Sum.inl (Subtype.ext rfl), rfl]
    obtain ⟨m, hm⟩ : ∃ m : K₂'.OrdEdge → SimpleClass C, ∀ a, reverseLabel k S₂.toMap S₂.orientation
        (R₂.cells.pullOrientation S₂'.orientation) l a = m (R₂.cells.edge a) :=
      ⟨fun a => reverseLabel k S₂.toMap S₂.orientation
        (R₂.cells.pullOrientation S₂'.orientation) l (R₂.cells.edge.symm a),
        fun a => congrArg _ (R₂.cells.edge.symm_apply_apply a).symm⟩
    have hm₁ : ∀ a, reverseLabel k S.toMap S.orientation (R.cells.pullOrientation S'.orientation)
        (fun a => l (ι₁.edge a)) a = m (ι₁'.edge (R.cells.edge a)) := fun a => by
      rw [CellRelabel.reverseLabel_map (R := R₂.cells) (R₁ := R.cells) (o := S₂.orientation)
        (o' := S₂'.orientation) hd ι₁.map_edge ι₁.map_orientation ι₁'.map_orientation k (l := l)
        (fun _ => rfl), hm, CellRelabel.edge_part hd]
    have hl : (fun a => l (ι₁.edge a)) = l := funext fun a => congrArg l (hedge a)
    have hm' : (fun a => m (ι₁'.edge a)) = m := funext fun a => congrArg m (hedge' a)
    let G := outIso k S₂.orientation (R₂.cells.pullOrientation S₂'.orientation) l
    obtain ⟨G₁, hG₁, -⟩ := CellRelabel.exists_iso_map (R := R₂.cells) (R₁ := R.cells)
      (o₁ := S.orientation) (o₁' := S'.orientation) hd ι₁.map_edge ι₁.map_orientation
      ι₁'.map_orientation k (l₁ := fun a => l (ι₁.edge a)) (fun _ => rfl) G
    let ψ₁ : ∀ f, 𝟙_ C ⟶ discWord (S.colours ((Y ∘ g) ∘ eb) f)
        (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l (ι₁.edge a)).out) f) :=
      fun f => ψ f ≫ eqToHom (by simp only [hedge])
    let x₁ := Equiv.piCongrLeft (fun f => 𝟙_ C ⟶ discWord (S'.colours (Y ∘ eb') f)
        (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (m (ι₁'.edge a)).out) f))
      R.cells.face fun f => R.cells.vertexImage k hc hbs (L := fun a => m (ι₁'.edge a)) hm₁ G₁ f
        (ψ₁ f)
    have hx₁ : ∀ f, x₁ (R.cells.face f) = _ := fun f => Equiv.piCongrLeft_apply_apply _ _ _ f
    let y : ∀ f, 𝟙_ C ⟶ discWord (S₂.colours (Y ∘ g) f)
        (boundaryWord S₂.toMap S₂.orientation S₂.base.1 (fun a => (l a).out) f) :=
      Equiv.piCongrLeft (fun f => 𝟙_ C ⟶ discWord (S₂.colours (Y ∘ g) f)
          (boundaryWord S₂.toMap S₂.orientation S₂.base.1 (fun a => (l a).out) f))
        ((Equiv.refl K₂.OrdTriangle).sumCongr eb) fun f => ψ₁ f ≫ eqToHom (by
          rw [show ((Equiv.refl K₂.OrdTriangle).sumCongr eb) f = ι₁.face f from (hface f).symm]
          exact ι₁.discWord_eq (X := fun a => (l a).out) (Y := S₂.colours (Y ∘ g)) (fun _ => rfl)
            (b.isPart.colours_eq (Y ∘ g)) f)
    let z : ∀ f, 𝟙_ C ⟶ discWord (S₂'.colours Y f)
        (boundaryWord S₂'.toMap S₂'.orientation S₂'.base.1 (fun a => (m a).out) f) :=
      Equiv.piCongrLeft (fun f => 𝟙_ C ⟶ discWord (S₂'.colours Y f)
          (boundaryWord S₂'.toMap S₂'.orientation S₂'.base.1 (fun a => (m a).out) f))
        ((Equiv.refl K₂'.OrdTriangle).sumCongr eb') fun f => x₁ f ≫ eqToHom (by
          rw [show ((Equiv.refl K₂'.OrdTriangle).sumCongr eb') f = ι₁'.face f from
            (hface' f).symm]
          exact ι₁'.discWord_eq (X := fun a => (m a).out) (Y := S₂'.colours Y) (fun _ => rfl)
            (b'.isPart.colours_eq Y) f)
    have hy : ∀ f H, y (Sum.map id eb f) = ψ f ≫ eqToHom H := fun f H =>
      (Equiv.piCongrLeft_apply_apply _ _ _ f).trans
        ((Category.assoc _ _ _).trans (congrArg (ψ f ≫ ·) (eqToHom_trans _ _)))
    have hw' : ∀ f, discWord (S'.colours (Y ∘ eb') f)
          (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (m (ι₁'.edge a)).out) f) =
        discWord (S'.colours (Y ∘ eb') f)
          (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (m a).out) f) := fun f => by
      simp only [hedge']
    have hz : ∀ f H, z (Sum.map id eb' f) = (x₁ f ≫ eqToHom (hw' f)) ≫ eqToHom H := fun f H =>
      (Equiv.piCongrLeft_apply_apply _ _ _ f).trans
        ((congrArg (x₁ f ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hincl : ∀ {l₀ : K₂.OrdEdge → SimpleClass C} (_ : l₀ = l)
        (φ : ∀ f, 𝟙_ C ⟶ discWord (S.colours ((Y ∘ g) ∘ eb) f)
          (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l₀ a).out) f))
        (H : ∀ f, discWord (S.colours ((Y ∘ g) ∘ eb) f)
            (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) f) =
          discWord (S.colours ((Y ∘ g) ∘ eb) f)
            (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l₀ a).out) f)),
        (∀ f, φ f = ψ f ≫ eqToHom (H f)) →
        discLabelIncl k S.toMap S.orientation S.base (S.colours ((Y ∘ g) ∘ eb)) l
            (PiTensorProduct.tprod k ψ) =
          discLabelIncl k S.toMap S.orientation S.base (S.colours ((Y ∘ g) ∘ eb)) l₀
            (PiTensorProduct.tprod k φ) := by
      rintro l₀ rfl φ H hφ
      exact congrArg _ (congrArg _ (funext fun f => ((hφ f).trans (Category.comp_id _)).symm))
    have hincl' : ∀ {m₀ : K₂'.OrdEdge → SimpleClass C} (h₀ : m₀ = m)
        (φ : ∀ f, 𝟙_ C ⟶ discWord (S'.colours (Y ∘ eb') f)
          (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (m₀ a).out) f)),
        discLabelIncl k S'.toMap S'.orientation S'.base (S'.colours (Y ∘ eb')) m₀
            (PiTensorProduct.tprod k φ) =
          discLabelIncl k S'.toMap S'.orientation S'.base (S'.colours (Y ∘ eb')) m
            (PiTensorProduct.tprod k fun f => φ f ≫ eqToHom (by rw [h₀])) := by
      rintro m₀ rfl φ
      exact congrArg _ (congrArg _ (funext fun f => (Category.comp_id _).symm))
    refine (congrArg (R₂.relabel k Y r) (b.relabel_incl_discs k (Y ∘ g) r hr l ψ y hy)).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => b'.relabel k Y r (R.cells.state k hc hbs r q))
      (hincl hl ψ₁ _ fun f => rfl)).symm
    rw [R.cells.state_tprod k hc hbs r hr (L := fun a => m (ι₁'.edge a)) hm₁ G₁ ψ₁ x₁ hx₁, hincl' hm' x₁,
      b'.relabel_incl_discs k Y r hr m _ z hz]
    refine R₂.relabel_tprod k Y r hr hm G y z fun f => ?_
    obtain ⟨f, rfl⟩ := ((Equiv.refl K₂.OrdTriangle).sumCongr eb).surjective f
    obtain ⟨H, hH⟩ := CellRelabel.vertexImage_part (R := R₂.cells) (R₁ := R.cells) (ι₁ := ι₁)
      (ι₁' := ι₁') hd k (R₂.colours_face Y) (R₂.base_face Y) hc hbs
      (b.isPart.colours_eq (Y ∘ g)) (b'.isPart.colours_eq Y) hm hm₁ hG₁ f (ψ₁ f)
    simp only [CellEmbedding.factorMap, Linear.rightComp_apply, Category.assoc,
      eqToHom_trans] at hH
    have hA : discWord (S.colours ((Y ∘ g) ∘ eb) f)
          (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l (ι₁.edge a)).out) f) =
        discWord (S₂.colours (Y ∘ g) (ι₁.face f))
          (boundaryWord S₂.toMap S₂.orientation S₂.base.1 (fun a => (l a).out) (ι₁.face f)) :=
      ι₁.discWord_eq (X := fun a => (l a).out) (fun _ => rfl) (b.isPart.colours_eq (Y ∘ g)) f
    have hs : y (ι₁.face f) = ψ₁ f ≫ eqToHom hA := by
      have h₀ := hy f
      rw [← hface f] at h₀
      exact (h₀ ((congrArg (fun l₀ : K₂.OrdEdge → SimpleClass C => discWord _
        (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l₀ a).out) f)) hl).symm.trans
          hA)).trans ((congrArg (ψ f ≫ ·) (eqToHom_trans _ _).symm).trans
            (Category.assoc _ _ _).symm)
    have hF : R₂.cells.face (ι₁.face f) = Sum.map id eb' (R.cells.face f) :=
      (CellRelabel.face_part hd f).trans (hface' _)
    have hgen : ∀ F (_ : ι₁.face f = F), z (R₂.cells.face F) =
        R₂.cells.vertexImage k (R₂.colours_face Y) (R₂.base_face Y) hm G F (y F) := by
      rintro _ rfl
      rw [hs]
      refine Eq.trans ?_ hH.symm
      rw [← hx₁]
      have h₀ := hz (R.cells.face f)
      rw [← hF] at h₀
      exact (h₀ ((hw' _).symm.trans ((ι₁'.discWord_eq (X := fun a => (m a).out) (fun _ => rfl)
        (b'.isPart.colours_eq Y) _).trans H))).trans
          ((Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _)))
    exact hgen _ (hface f)

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

end
