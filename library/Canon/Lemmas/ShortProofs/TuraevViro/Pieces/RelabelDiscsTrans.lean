/-
Two renamings of the discs in a row.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscs
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReindex

/-!
# Composites of renamed discs

When the discs of one surface are renamed twice, the isomorphisms of the states compose, and
renaming by the identity does not move a state.

## Main results

* `IsRelabelling.relabel_trans_discs`: **two renamings in a row.**
* `IsRelabelling.relabel_refl_discs`: the identity.
* `IsRelabelling.relabel_square_discs`: two ways round through four namings.
* `IsRelabelling.relabel_cast_trans`: two renamings in a row, at equal colours.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

variable {n : ℕ} {ι ι' ι'' : Type} {K K' K'' : PreAbstractSimplicialComplex (Fin n)}
  {P P' P'' : Set (Fin 3 → Fin n)} {v : ι → Fin n} {v' : ι' → Fin n} {v'' : ι'' → Fin n}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}
  {e : ι ≃ ι'} {e' : ι' ≃ ι''} (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι'' → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

include hr in
omit [IsSpherical C] in
/-- **Two renamings of the discs in a row.** -/
theorem relabel_trans_discs (hK : K' = K) (hP : P' = P) (hK' : K'' = K') (hP' : P'' = P')
    (h : IsRelabelling S S' (Equiv.refl _) e) (h' : IsRelabelling S' S'' (Equiv.refl _) e')
    (h'' : IsRelabelling S S'' (Equiv.refl _) (e.trans e')) (x : S.space k ((Y ∘ e') ∘ e)) :
    h'.relabel k Y r (h.relabel k (Y ∘ e') r x) = h''.relabel k Y r x := by
  classical
  subst hK hP hK' hP'
  suffices H : (h'.relabel k Y r).toLinearMap ∘ₗ (h.relabel k (Y ∘ e') r).toLinearMap =
      (h''.relabel k Y r).toLinearMap from LinearMap.congr_fun H x
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base (S.colours ((Y ∘ e') ∘ e))
    fun l p => ?_
  induction p using PiTensorProduct.induction_on with
  | add p p' hp hp' =>
    rw [map_add, map_add, hp, hp']
    exact (map_add _ _ _).symm
  | smul_tprod c ψ =>
    rw [map_smul, map_smul]
    refine (congrArg (c • ·) ?_).trans (map_smul _ _ _).symm
    have hw := h.isPart.embedding.discWord_eq (X := fun a => (l a).out)
      (Y := S'.colours (Y ∘ e')) (fun _ => rfl) (h.isPart.colours_eq (Y ∘ e'))
    have hw' := h'.isPart.embedding.discWord_eq (X := fun a => (l a).out)
      (Y := S''.colours Y) (fun _ => rfl) (h'.isPart.colours_eq Y)
    let x₁ : ∀ c, 𝟙_ C ⟶ discWord (S'.colours (Y ∘ e') c)
        (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c) :=
      Equiv.piCongrLeft
        (fun c => 𝟙_ C ⟶ discWord (S'.colours (Y ∘ e') c)
          (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (l a).out) c))
        ((Equiv.refl K''.OrdTriangle).sumCongr e) fun c => ψ c ≫ eqToHom (hw c)
    let x₂ : ∀ c, 𝟙_ C ⟶ discWord (S''.colours Y c)
        (boundaryWord S''.toMap S''.orientation S''.base.1 (fun a => (l a).out) c) :=
      Equiv.piCongrLeft
        (fun c => 𝟙_ C ⟶ discWord (S''.colours Y c)
          (boundaryWord S''.toMap S''.orientation S''.base.1 (fun a => (l a).out) c))
        ((Equiv.refl K''.OrdTriangle).sumCongr e') fun c => x₁ c ≫ eqToHom (hw' c)
    have h₁ : ∀ c H, x₁ (Sum.map id e c) = ψ c ≫ eqToHom H := fun c H =>
      Equiv.piCongrLeft_apply_apply _ _ _ c
    have h₂ : ∀ c H, x₂ (Sum.map id e' c) = x₁ c ≫ eqToHom H := fun c H =>
      Equiv.piCongrLeft_apply_apply _ _ _ c
    have h₃ : ∀ c H, x₂ (Sum.map id (e.trans e') c) = ψ c ≫ eqToHom H := fun c H => by
      rcases c with t | a
      · refine (h₂ (Sum.inl t) ((hw' (Sum.inl t)))).trans ?_
        refine (congrArg (· ≫ eqToHom _) (h₁ (Sum.inl t) (hw (Sum.inl t)))).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (ψ _ ≫ ·) (eqToHom_trans _ _))
      · refine (h₂ (Sum.inr (e a)) ((hw' (Sum.inr (e a))))).trans ?_
        refine (congrArg (· ≫ eqToHom _) (h₁ (Sum.inr a) (hw (Sum.inr a)))).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (ψ _ ≫ ·) (eqToHom_trans _ _))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h.relabel_incl_discs k (Y ∘ e') r hr l ψ x₁ h₁,
      h'.relabel_incl_discs k Y r hr l x₁ x₂ h₂]
    exact (h''.relabel_incl_discs k Y r hr l ψ x₂ h₃).symm

include hr in
omit [IsSpherical C] in
/-- **Renaming by the identity does not move a state.** -/
theorem relabel_refl_discs (h : IsRelabelling S'' S'' (Equiv.refl _) (Equiv.refl ι''))
    (x : S''.space k Y) : h.relabel k Y r x = x := by
  refine (h.relabel k Y r).injective ?_
  exact relabel_trans_discs k Y r hr rfl rfl rfl rfl h h h x

omit [IsSpherical C] in
/-- Equal renamings give one isomorphism. -/
theorem relabel_eq_of_eq {e₁ : ι ≃ ι''} {e₂ : ι ≃ ι''}
    (h₁ : IsRelabelling S S'' (Equiv.refl _) e₁) (h₂ : IsRelabelling S S'' (Equiv.refl _) e₂)
    (he : e₁ = e₂) (x : S.space k (Y ∘ e₁)) :
    h₁.relabel k Y r x =
      h₂.relabel k Y r (spaceCast k S (congrArg (fun g : ι ≃ ι'' => Y ∘ g) he) x) := by
  subst he
  rfl

omit [IsAlgClosed k] [IsFusion k C] [IsSpherical C] [MonoidalLinear k C] [MonoidalPreadditive C]
  [Linear k C] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- A disc and its image are marked at the same vertex. -/
theorem marked_apply (h : IsRelabelling S S' (Equiv.refl _) e) (a : ι) : v' (e a) = v a :=
  (S'.vert_discBase (e a)).symm.trans
    ((congrArg Prod.fst (h.discBase a)).trans (S.vert_discBase a))

include hr in
/-- **Two ways round**: two closures renamed into a third and into a fourth, compatibly. -/
theorem relabel_square_discs {κ : Type} {L : PreAbstractSimplicialComplex (Fin n)}
    {Q : Set (Fin 3 → Fin n)} {w : κ → Fin n} {V : DiscClosure L Q w} {eb : ι ≃ κ} {ea : ι' ≃ κ}
    {ec : ι' ≃ ι''} {ed : ι ≃ ι''} (hK : K' = K) (hP : P' = P) (hL : L = K) (hQ : Q = P)
    (hK' : K'' = K) (hP' : P'' = P) (b : IsRelabelling S V (Equiv.refl _) eb)
    (a : IsRelabelling S' V (Equiv.refl _) ea) (c : IsRelabelling S' S'' (Equiv.refl _) ec)
    (d : IsRelabelling S S'' (Equiv.refl _) ed) (he : ∀ x y, eb x = ea y → ed x = ec y)
    {YV : κ → Center C} (ha : YV ∘ ea = Y ∘ ec) (hb : Y ∘ ed = YV ∘ eb)
    (x : S.space k (Y ∘ ed)) :
    c.relabel k Y r (spaceCast k S' ha ((a.relabel k YV r).symm
      (b.relabel k YV r (spaceCast k S hb x)))) = d.relabel k Y r x := by
  subst hK hP hL hQ hK' hP'
  have f : IsRelabelling S S' (Equiv.refl _) (eb.trans ea.symm) :=
    of_marked_eq S S' rfl rfl _ fun z => by
      rw [← b.marked_apply z, ← a.marked_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hYd : Y ∘ ed = (Y ∘ ec) ∘ eb.trans ea.symm := funext fun z => congrArg Y
    (he z _ (ea.apply_symm_apply (eb z)).symm)
  have key : ∀ y : S.space k ((YV ∘ ea) ∘ eb.trans ea.symm),
      (a.relabel k YV r).symm (b.relabel k YV r (spaceCast k S
        (funext fun z => congrArg YV (ea.apply_symm_apply (eb z))) y)) =
        f.relabel k (YV ∘ ea) r y := fun y => by
    rw [LinearEquiv.symm_apply_eq]
    have h' : IsRelabelling S V (Equiv.refl _) ((eb.trans ea.symm).trans ea) :=
      of_marked_eq S V rfl rfl _ fun z => by
        simp [b.marked_apply z]
    rw [relabel_trans_discs k YV r hr rfl rfl rfl rfl f a h']
    exact (relabel_eq_of_eq k YV r h' b (Equiv.ext fun z => by simp) y).symm
  have hcast : spaceCast k S hb x = spaceCast k S
      (funext fun z => congrArg YV (ea.apply_symm_apply (eb z)))
      (spaceCast k S (hYd.trans (congrArg (· ∘ _) ha.symm)) x) :=
    (spaceCast_spaceCast k S _ _ x).symm
  rw [hcast, key, spaceCast_relabel k r f ha, spaceCast_spaceCast]
  have hd : IsRelabelling S S'' (Equiv.refl _) ((eb.trans ea.symm).trans ec) :=
    of_marked_eq S S'' rfl rfl _ fun z => by
      rw [Equiv.trans_apply, c.marked_apply, f.marked_apply]
  rw [relabel_trans_discs k Y r hr rfl rfl rfl rfl f c hd]
  refine (relabel_eq_of_eq k Y r hd d
    (Equiv.ext fun z => (he z _ (ea.apply_symm_apply (eb z)).symm).symm) _).trans ?_
  exact congrArg _ ((spaceCast_spaceCast k S _ _ x).trans rfl)

include hr in
/-- **Two renamings in a row, at equal colours.** -/
theorem relabel_cast_trans {e'' : ι ≃ ι''} (hK : K' = K) (hP : P' = P) (hK' : K'' = K)
    (hP' : P'' = P) (h : IsRelabelling S S' (Equiv.refl _) e)
    (h' : IsRelabelling S' S'' (Equiv.refl _) e') (h'' : IsRelabelling S S'' (Equiv.refl _) e'')
    (he : ∀ a, e' (e a) = e'' a) {Y₁ : ι → Center C} {Y₂ : ι' → Center C} (hY₁ : Y₁ = Y₂ ∘ e)
    (hY₂ : Y₂ = Y ∘ e') (hY : Y₁ = Y ∘ e'') (x : S.space k Y₁) :
    h'.relabel k Y r (spaceCast k S' hY₂ (h.relabel k Y₂ r (spaceCast k S hY₁ x))) =
      h''.relabel k Y r (spaceCast k S hY x) := by
  subst hK hP hK' hP' hY₂ hY₁
  obtain rfl : e'' = e.trans e' := Equiv.ext fun a => (he a).symm
  exact relabel_trans_discs k Y r hr rfl rfl rfl rfl h h' h'' x

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

end
