import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Moves of labelled discs

Renumbering a family of labelled discs and casting along equalities of families are one operation,
a move. Moves compose, are natural, pass through splitting and forgetting when they fix the discs
concerned, and commute with transport along isotopies renumbered alike.

## Main definitions

* `Canon.DiscCocone.move`: the renumbering of a family equal to a renumbered one.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (σ : DiscCocone k A E o)
  {r : ℕ} {e e' e'' : DiscEmbeddings o r} {X X' X'' : Fin r → A}

/-- The renumbering by `τ`, from a family equal to the renumbered one. -/
def move (τ : Equiv.Perm (Fin r)) (he : e' = (DiscConfiguration.relabel τ).precomp e)
    (hX : X' = X ∘ τ) : σ.value.obj e' X' ≅ σ.value.obj e X :=
  σ.value.cast he hX ≪≫ DiscValue.relabelAt (σ.relabel τ) e X

/-- A cast of a family to itself is the identity. -/
theorem cast_refl (he : e = e) (hX : X = X) : σ.value.cast he hX = Iso.refl _ :=
  rfl

theorem cast_trans (he : e'' = e') (hX : X'' = X') (he' : e' = e) (hX' : X' = X) :
    σ.value.cast he hX ≪≫ σ.value.cast he' hX' = σ.value.cast (he.trans he') (hX.trans hX') := by
  subst he hX he' hX'
  simp [cast_refl]

theorem cast_cast_assoc (he : e = e') (hX : X = X') (he' : e' = e) (hX' : X' = X) {Z : E}
    (f : σ.value.obj e X ≅ Z) :
    σ.value.cast he hX ≪≫ σ.value.cast he' hX' ≪≫ f = f := by
  subst he hX
  simp [cast_refl]

theorem move_congr {τ τ' : Equiv.Perm (Fin r)} (h : τ = τ')
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    σ.move τ he hX = σ.move τ' (h ▸ he) (h ▸ hX) := by
  subst h
  rfl

/-- A cast is the move by the identity. -/
theorem cast_eq_move (he : e' = e) (hX : X' = X) :
    σ.value.cast he hX =
      σ.move 1 (he.trans (DiscConfiguration.relabel_one_precomp e).symm) (hX.trans rfl) := by
  subst he hX
  rw [move, σ.relabel_one]
  exact (σ.cast_trans _ _ _ _).symm

theorem move_one (he : e = (DiscConfiguration.relabel 1).precomp e)
    (hX : X = X ∘ (1 : Equiv.Perm (Fin r))) :
    σ.move 1 he hX = Iso.refl _ :=
  (σ.cast_eq_move rfl rfl).symm.trans (Iso.ext (by simp [DiscValue.cast]))

theorem move_trans (τ' τ : Equiv.Perm (Fin r))
    (he' : e'' = (DiscConfiguration.relabel τ').precomp e') (hX' : X'' = X' ∘ τ')
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    σ.move τ' he' hX' ≪≫ σ.move τ he hX = σ.move (τ * τ')
      (he'.trans ((congrArg _ he).trans (DiscConfiguration.relabel_mul_precomp τ τ' e).symm))
      (hX'.trans (by rw [hX, Equiv.Perm.coe_mul, Function.comp_assoc])) := by
  subst he' hX' he hX
  rw [move, move, move, σ.relabel_mul τ τ' e X, cast_refl, Iso.refl_trans, cast_refl,
    Iso.refl_trans]
  exact (σ.cast_cast_assoc _ _ _ _ _).symm

@[simp]
theorem move_trans_assoc (τ' τ : Equiv.Perm (Fin r))
    (he' : e'' = (DiscConfiguration.relabel τ').precomp e') (hX' : X'' = X' ∘ τ')
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) {Z : E}
    (f : σ.value.obj e X ≅ Z) :
    σ.move τ' he' hX' ≪≫ σ.move τ he hX ≪≫ f = σ.move (τ * τ')
      (he'.trans ((congrArg _ he).trans (DiscConfiguration.relabel_mul_precomp τ τ' e).symm))
      (hX'.trans (by rw [hX, Equiv.Perm.coe_mul, Function.comp_assoc])) ≪≫ f := by
  rw [← Iso.trans_assoc, σ.move_trans]

theorem move_symm (τ : Equiv.Perm (Fin r)) (he : e' = (DiscConfiguration.relabel τ).precomp e)
    (hX : X' = X ∘ τ) (he' : e = (DiscConfiguration.relabel τ⁻¹).precomp e')
    (hX' : X = X' ∘ ⇑τ⁻¹) : (σ.move τ he hX).symm = σ.move τ⁻¹ he' hX' := by
  have h : σ.move τ⁻¹ he' hX' ≪≫ σ.move τ he hX = Iso.refl _ := by
    rw [σ.move_trans, σ.move_congr (mul_inv_cancel τ), σ.move_one]
  calc (σ.move τ he hX).symm = (σ.move τ⁻¹ he' hX' ≪≫ σ.move τ he hX) ≪≫ (σ.move τ he hX).symm :=
        by rw [h, Iso.refl_trans]
    _ = _ := by rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

theorem cast_move {τ : Equiv.Perm (Fin r)} (he' : e'' = e') (hX' : X'' = X')
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    σ.value.cast he' hX' ≪≫ σ.move τ he hX = σ.move τ (he'.trans he) (hX'.trans hX) := by
  subst he' hX'
  exact Iso.refl_trans _

/-- Moves are natural in the labels. -/
theorem move_natural (τ : Equiv.Perm (Fin r)) (he : e' = (DiscConfiguration.relabel τ).precomp e)
    (hX : X' = X ∘ τ) {Y Y' : Fin r → A} (hY : Y' = Y ∘ τ) (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : ∀ i, g i ≫ eqToHom (congrFun hY i) = eqToHom (congrFun hX i) ≫ f (τ i)) :
    ((σ.value r).obj ⟨e'⟩).map g ≫ (σ.move τ he hY).hom =
      (σ.move τ he hX).hom ≫ ((σ.value r).obj ⟨e⟩).map f := by
  subst he hX hY
  obtain rfl : g = fun i => f (τ i) := funext fun i => by simpa using h i
  simp only [move, cast_refl, Iso.refl_trans]
  exact ((σ.relabel τ).hom.app ⟨e⟩).naturality f

/-- Moves commute with transport along isotopies renumbered alike. -/
theorem transport_move (τ : Equiv.Perm (Fin r)) {f f' : DiscEmbeddings o r} (p : Path e f)
    (q : Path e' f') (h : ∀ t, q t = (DiscConfiguration.relabel τ).precomp (p t))
    (he : e' = (DiscConfiguration.relabel τ).precomp e)
    (hf : f' = (DiscConfiguration.relabel τ).precomp f) (hX : X' = X ∘ τ) :
    σ.value.transport q X' ≪≫ σ.move τ hf hX = σ.move τ he hX ≪≫ σ.value.transport p X := by
  subst he hf hX
  obtain rfl : q = p.map (DiscConfiguration.relabel τ).precomp.continuous := Path.ext (funext h)
  refine Iso.ext ?_
  simp only [move, Iso.trans_hom, DiscValue.cast, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact congr_app ((σ.relabel τ).hom.naturality
    (X := FundamentalGroupoid.mk e) (Y := FundamentalGroupoid.mk f)
    (Path.Homotopic.Quotient.mk p)) X

/-- A move fixing the two first discs passes through their fusion. -/
theorem move_fuse (τ : Equiv.Perm (Fin r)) {e e' : DiscEmbeddings o (r + 1)}
    {X X' : Fin (r + 2) → A} (he : e' = (DiscConfiguration.relabel (fixFirst τ)).precomp e)
    (hX : X' = X ∘ fixFirst (fixFirst τ))
    (he₂ : (DiscConfiguration.pair r).precomp e' =
      (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp
        ((DiscConfiguration.pair r).precomp e))
    (hX₂ : (DiscTuple.merge A r).obj X' = (DiscTuple.merge A r).obj X ∘ fixFirst τ) :
    σ.move (fixFirst (fixFirst τ)) he₂ hX ≪≫ DiscValue.fuseAt σ.fuse e X =
      DiscValue.fuseAt σ.fuse e' X' ≪≫ σ.move (fixFirst τ) he hX₂ := by
  subst he hX
  rw [move, Iso.trans_assoc, σ.fuse_relabel]
  exact Iso.ext (by simp [move, DiscValue.cast])

/-- A move fixing the first disc passes through forgetting it. -/
theorem move_unit (τ : Equiv.Perm (Fin r)) {e e' : DiscEmbeddings o (r + 1)}
    {X X' : Fin r → A} (he : e' = (DiscConfiguration.relabel (fixFirst τ)).precomp e)
    (hX : X' = X ∘ τ)
    (he₂ : (DiscConfiguration.drop r).precomp e' =
      (DiscConfiguration.relabel τ).precomp ((DiscConfiguration.drop r).precomp e))
    (hX₂ : (Fin.cons (𝟙_ A) X' : Fin (r + 1) → A) = Fin.cons (𝟙_ A) X ∘ fixFirst τ) :
    σ.move τ he₂ hX ≪≫ DiscValue.unitAt σ.unit e X =
      DiscValue.unitAt σ.unit e' X' ≪≫ σ.move (fixFirst τ) he hX₂ := by
  subst he hX
  rw [move, Iso.trans_assoc, σ.unit_relabel]
  exact Iso.ext (by simp [move, DiscValue.cast])

end Canon.DiscCocone

end
