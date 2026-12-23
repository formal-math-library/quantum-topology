import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm

/-!
# Deformations that are reglued along a disc that moves

The value of a covector on a loop measures the change of its value on a deformation of a torsor that
is reglued by the loop.  The same is true for every cover that the constant cover maps to, and for
deformations that are glued from a torsor off the disc.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover.Glued.ofHom`: a glued torsor in another cover.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.deformationValue_eq_add_loopValue_of_hom`
* `SatakeTheory.CoarseFunctor.DiscCover.deformationValue_eq_add_loopValue_of_off`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Refine

variable {Y : Over (Spec (CommRingCat.of k))} {C C' : DiscCover Y} (m : Hom (𝟙 Y) C C')
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {κ : C'.punctured ⟶ Q.tot}

/-- A torsor that is glued in a cover is glued in every other cover that maps to it. -/
def Glued.ofHom (T : C'.Glued Q κ) {t : C.punctured ⟶ (Q.pullback m.off).tot}
    (ht : t ≫ Q.pullbackFst m.off = m.punctured ≫ κ) : C.Glued (Q.pullback m.off) t where
  torsor := T.torsor
  off := (MapOver.ofPullback Q m.off).compOver T.off (m.off_comp.trans (Category.comp_id _))
  frame := m.disc ≫ T.frame
  frame_proj := by rw [Category.assoc, T.frame_proj, m.disc_comp, Category.comp_id]
  comp_off := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.off.hom) ht).trans ?_)
    rw [Category.assoc, T.comp_off, ← Category.assoc, m.punctured_comp_toDisc, Category.assoc]

end Refine

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom]
  {R : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)}
  {C' : DiscCover (X ⊗ testScheme (dual R))} (m : Hom (𝟙 _) C.thick C')
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))

/-- The value of a covector on a loop measures the change of its value on a deformation that is
reglued by the loop along a disc that moves. -/
theorem deformationValue_eq_add_loopValue_of_hom
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off}
    {κ : C'.punctured ⟶ Q.tot} (hκ : κ ≫ Q.proj = C'.toOff)
    {c : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    {c' : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hc' : C.closed.punctured ≫ c' = 1) (hm : m.punctured ≫ c = c')
    (T : C'.Glued Q κ) (T' : C'.Glued Q (lift κ c ≫ Q.act))
    (n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T.torsor)
    (n' : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T'.torsor)
    (b : MapOver (C.closed.off ≫ m.off) P Q)
    (hb : τ ≫ b.hom = C.closed.punctured ≫ m.punctured ≫ κ)
    (hn : T₀.off.hom ≫ n.hom = b.hom ≫ T.off.hom)
    (hn' : T₀.off.hom ≫ n'.hom = b.hom ≫ T'.off.hom) :
    deformationValue ξ n' = deformationValue ξ n + loopValue T₀ hτ ξ hc' := by
  let q := MapOver.ofPullback Q m.off
  let κ₁ := q.isPullback.lift (m.punctured ≫ κ) C.thick.toOff
    (by rw [Category.assoc, hκ, m.punctured_comp_toOff])
  have h₁ : κ₁ ≫ q.hom = m.punctured ≫ κ := IsPullback.lift_fst _ _ _ _
  have h₂ : κ₁ ≫ (Q.pullback m.off).proj = C.thick.toOff := IsPullback.lift_snd _ _ _ _
  let b₁ : MapOver C.closed.off P (Q.pullback m.off) := q.lift b C.closed.off rfl
  have hb₁ : b₁.hom ≫ q.hom = b.hom := MapOver.lift_hom_fst _ _ _ _
  refine deformationValue_eq_add_loopValue T₀ hτ ξ hc' h₂ rfl (m := b₁) ?_
    (T := T.ofHom m h₁) (T' := T'.ofHom m ?_) ?_ ?_
  · refine q.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hb₁, Category.assoc, h₁, hb]
    · rw [Category.assoc, b₁.isPullback.w, ← Category.assoc, hτ, Category.assoc, h₂,
        C.closed.punctured_comp_toOff]
  · refine (act_lift_mapOver q _ _).trans ?_
    rw [h₁, comp_lift_assoc, hm]
  · refine hn.trans ((congrArg (· ≫ T.off.hom) hb₁.symm).trans (Category.assoc _ _ _))
  · refine hn'.trans ((congrArg (· ≫ T'.off.hom) hb₁.symm).trans (Category.assoc _ _ _))

variable {S : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {τ : C.disc ⟶ S.tot} (hτ : τ ≫ S.proj = C.discι)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R S))

/-- The same for deformations that are reglued from a torsor off the disc. -/
theorem deformationValue_eq_add_loopValue_of_off
    {Y : Over (Spec (CommRingCat.of k))} {i : Y ⟶ X ⊗ testScheme R} {l : C.off ⟶ Y}
    (hl : l ≫ i = C.offι) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {o : MapOver i P S} {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off}
    {j : Y ⟶ C'.off} (hj : l ≫ j = C.closed.off ≫ m.off) {q : MapOver j P Q}
    {ρ : C.punctured ⟶ P.tot} (hρ : ρ ≫ P.proj = C.toOff ≫ l)
    {c₀ : C.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (h₀ : (lift ρ c₀ ≫ P.act) ≫ o.hom = C.toDisc ≫ τ)
    {κ : C'.punctured ⟶ Q.tot} (hκ : κ ≫ Q.proj = C'.toOff)
    {c₁ : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))} {d : C.punctured ⟶ C'.punctured}
    (hd : C.closed.punctured ≫ m.punctured = d) (hρκ : CommSq ρ d q.hom κ) (hc : d ≫ c₁ = c₀)
    {c : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    {c' : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hc' : C.closed.punctured ≫ c' = 1) (hm : m.punctured ≫ c = c')
    {c₂ : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))} (hc₂ : c₂ = c₁ * c)
    (T₁ : C'.Glued Q (lift κ c₁ ≫ Q.act)) (T₂ : C'.Glued Q (lift κ c₂ ≫ Q.act))
    (n₁ : MapOver (X ◁ testHom (dualπ R)) S T₁.torsor)
    (n₂ : MapOver (X ◁ testHom (dualπ R)) S T₂.torsor)
    (h₁ : o.hom ≫ n₁.hom = q.hom ≫ T₁.off.hom) (h₂ : o.hom ≫ n₂.hom = q.hom ≫ T₂.off.hom) :
    deformationValue ξ n₂ = deformationValue ξ n₁ +
      loopValue (Glued.ofFrame C S hτ) (C.puncturedFrame_proj S hτ) ξ hc' := by
  let b₀ := o.lift (MapOver.ofPullback S C.offι) l hl
  have hb₀ : b₀.hom ≫ o.hom = S.pullbackFst C.offι := MapOver.lift_hom_fst _ _ _ _
  have h₃ : C.puncturedFrame S hτ ≫ b₀.hom = lift ρ c₀ ≫ P.act := by
    refine o.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hb₀, h₀]
      exact IsPullback.lift_fst _ _ _ _
    · rw [Category.assoc, b₀.isPullback.w, ← Category.assoc, puncturedFrame_proj, act_lift_proj, hρ]
  refine deformationValue_eq_add_loopValue_of_hom m (Glued.ofFrame C S hτ)
    (C.puncturedFrame_proj S hτ) ξ ((act_lift_proj Q κ c₁).trans hκ) hc' hm T₁
    (T' := ⟨T₂.torsor, T₂.off, T₂.frame, T₂.frame_proj, ?_⟩) n₁ n₂ (b₀.compOver q hj) ?_ ?_ ?_
  · rw [← Q.action.act_mul, ← hc₂]
    exact T₂.comp_off
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.hom) h₃).trans ?_)
    rw [act_lift_mapOver, hρκ.w, ← hc, ← hd, ← Category.assoc, ← Category.assoc, comp_lift]
  · exact (congrArg (· ≫ n₁.hom) hb₀.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (b₀.hom ≫ ·) h₁).trans (Category.assoc _ _ _).symm))
  · exact (congrArg (· ≫ n₂.hom) hb₀.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (b₀.hom ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

end SatakeTheory.CoarseFunctor.DiscCover
