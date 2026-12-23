import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyInduced
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyTransport

/-!
# Degeneration of a torsor with connection along a family of homomorphisms

Let `F` be a torsor with connection along `X` under `G` that comes from a torsor `Q` under `P`, and
let `c` be a family of homomorphisms `P → G` parametrised by `S`.  The members of `c` induce from
`Q` a family of torsors with connection under `G`.  Over schemes `S'` over `S` on which `c` is
conjugation by a point of `G` the family is isomorphic to the constant one given by `F`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_degeneration`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {X S₀ S G P : Over B} [IsSeparated X.hom] [GrpObj G] [GrpObj P]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **A torsor with connection degenerates along a family of homomorphisms** from a subgroup to
which it is reduced. -/
theorem exists_degeneration {i : P ⟶ G} {c : S ⊗ P ⟶ G} (hc : IsHomFamily c) (f₀ : S ⟶ S₀)
    {Q : SchemeTorsor P (X ⊗ S₀)} (C : Q.ConnectionAlongFst) {F : SchemeTorsor G (X ⊗ S₀)}
    (C₀ : F.ConnectionAlongFst) (j : Q.tot ⟶ F.tot) (hj : j ≫ F.proj = Q.proj)
    (hact : Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ i) ≫ F.act)
    (hpt : ∀ {V : Over B} (a : V ⟶ firstOver X ⊗ S₀) (p : V ⟶ Q.tot)
      (hp : p ≫ Q.proj = a ≫ firstSnd X ▷ S₀), pointAlong C.iso a p hp ≫ j =
        pointAlong C₀.iso a (p ≫ j) (by rw [Category.assoc, hj, hp])) :
    ∃ (T : SchemeTorsor G (X ⊗ S)) (D : T.ConnectionAlongFst)
      (u : (Q.pullback (X ◁ f₀)).tot ⟶ T.tot), u ≫ T.proj = (Q.pullback (X ◁ f₀)).proj ∧
      ∀ {S' : Over B} (e : S' ⟶ S) (g : S' ⟶ G)
        (_ : ∀ {V : Over B} (y : V ⟶ S') (p : V ⟶ P),
          lift (y ≫ e) p ≫ c = (y ≫ g) * (p ≫ i) * (y ≫ g)⁻¹)
        {T' : SchemeTorsor G (X ⊗ S')} {D' : T'.ConnectionAlongFst} (m : MapOver (X ◁ e) T' T)
        (_ : m.Commutes (firstOver X ◁ e) (whisker_exchange (firstSnd X) _)
          (whisker_exchange (firstFst X) _) D'.iso D.iso),
        ∃ m₀ : MapOver (X ◁ (e ≫ f₀)) T' F, m₀.Commutes (firstOver X ◁ (e ≫ f₀))
            (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _) D'.iso C₀.iso ∧
          ∀ {V : Over B} (z : V ⟶ T'.tot) (w : V ⟶ (Q.pullback (X ◁ f₀)).tot),
            z ≫ m.hom = w ≫ u → z ≫ m₀.hom = lift (w ≫ Q.pullbackFst (X ◁ f₀) ≫ j)
              (z ≫ T'.proj ≫ snd X S' ≫ g)⁻¹ ≫ F.act := by
  let E := Q.pullback (X ◁ f₀)
  let mQ : MapOver (X ◁ f₀) E Q := .ofPullback Q _
  obtain ⟨ε, hε⟩ := mQ.exists_commutes (firstOver X ◁ f₀) (whisker_exchange (firstSnd X) _)
    (whisker_exchange (firstFst X) _) C.iso
  have hεd := hε.isIdOnSection (whisker_exchange (firstDiag X) f₀).symm _ _
    (firstDiag_whisker_snd (X := X) (S := S)) (firstDiag_whisker_fst (X := X) (S := S)) C.iso_diag
  obtain ⟨T, ⟨t⟩⟩ := exists_familyMap hc (snd X S) E
  obtain ⟨δ, hδ⟩ := t.exists_carries (r₂ := firstSnd X ▷ S) (r₁ := firstFst X ▷ S)
    (by rw [whiskerRight_snd, whiskerRight_snd]) ε
  refine ⟨T, ⟨δ, hδ.isIdOnSection hεd⟩, t.hom, t.hom_proj.trans (Category.comp_id _), ?_⟩
  intro S' e g hg T' D' m hm
  let E' := E.pullback (X ◁ e)
  let mE : MapOver (X ◁ e) E' E := .ofPullback E _
  obtain ⟨ε', hε'⟩ := mE.exists_commutes (firstOver X ◁ e) (whisker_exchange (firstSnd X) _)
    (whisker_exchange (firstFst X) _) ε
  have hmap : ∀ {V : Over B} (x : V ⟶ E'.tot) (y : V ⟶ P),
      lift x y ≫ E'.act ≫ mE.hom ≫ mQ.hom ≫ j =
        lift (x ≫ mE.hom ≫ mQ.hom ≫ j) (y ≫ i) ≫ F.act := fun x y => by
    rw [reassoc_of% mE.act_hom, reassoc_of% mQ.act_hom, hact]
    simp
  let h : FamilyMap c (X ◁ e ≫ snd X S) (X ◁ (e ≫ f₀)) E' F :=
    { hom := lift (mE.hom ≫ mQ.hom ≫ j) (E'.proj ≫ snd X S' ≫ g)⁻¹ ≫ F.act
      hom_proj := by
        rw [Category.assoc, F.act_proj, lift_fst_assoc, Category.assoc, Category.assoc, hj,
          mQ.isPullback.w, reassoc_of% mE.isPullback.w, MonoidalCategory.whiskerLeft_comp]
      lift_hom := fun {V} x y => by
        have h₁ : lift (x ≫ E'.proj ≫ (X ◁ e) ≫ snd X S) y ≫ c = (x ≫ E'.proj ≫ snd X S' ≫ g) *
            ((y ≫ i) * (x ≫ E'.proj ≫ snd X S' ≫ g)⁻¹) := by
          rw [show x ≫ E'.proj ≫ (X ◁ e) ≫ snd X S = (x ≫ E'.proj ≫ snd X S') ≫ e by simp, hg,
            mul_assoc, Category.assoc, Category.assoc]
        have h₂ : lift x y ≫ E'.act ≫ lift (mE.hom ≫ mQ.hom ≫ j) (E'.proj ≫ snd X S' ≫ g)⁻¹ =
            lift (lift (x ≫ mE.hom ≫ mQ.hom ≫ j) (y ≫ i) ≫ F.act)
              (x ≫ E'.proj ≫ snd X S' ≫ g)⁻¹ := by
          rw [comp_lift, comp_lift, hmap, GrpObj.comp_inv, GrpObj.comp_inv,
            reassoc_of% E'.act_proj, lift_fst_assoc]
        have h₃ := (F.action.act_mul (x ≫ mE.hom ≫ mQ.hom ≫ j) (y ≫ i)
          (x ≫ E'.proj ≫ snd X S' ≫ g)⁻¹).symm
        have h₄ := (F.action.act_mul (x ≫ mE.hom ≫ mQ.hom ≫ j) (x ≫ E'.proj ≫ snd X S' ≫ g)⁻¹
          ((x ≫ E'.proj ≫ snd X S' ≫ g) * (y ≫ i) * (x ≫ E'.proj ≫ snd X S' ≫ g)⁻¹)).symm
        rw [mul_assoc, inv_mul_cancel_left] at h₄
        rw [h₁, reassoc_of% h₂, comp_lift_assoc, GrpObj.comp_inv]
        exact h₃.trans h₄.symm }
  have hh : h.Carries (firstOver X ◁ (e ≫ f₀)) (whisker_exchange (firstSnd X) _) ε' C₀.iso := by
    intro V a p hp
    let J := mE.hom ≫ mQ.hom ≫ j
    have hJ : J ≫ F.proj = E'.proj ≫ X ◁ (e ≫ f₀) := by
      rw [Category.assoc, Category.assoc, hj, mQ.isPullback.w, reassoc_of% mE.isPullback.w,
        MonoidalCategory.whiskerLeft_comp]
    have hpJ : (p ≫ J) ≫ F.proj = (a ≫ firstOver X ◁ (e ≫ f₀)) ≫ firstSnd X ▷ S₀ := by
      rw [Category.assoc, hJ, reassoc_of% hp, Category.assoc, whisker_exchange]
    have h₁ : pointAlong ε' a p hp ≫ J =
        pointAlong C₀.iso (a ≫ firstOver X ◁ (e ≫ f₀)) (p ≫ J) hpJ := by
      rw [← Category.assoc, pointAlong_mapOver ε mE hε', ← Category.assoc,
        pointAlong_mapOver C.iso mQ hε, hpt]
      refine pointAlong_congr _ _ _ _ ?_ ?_
      · rw [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      · simp only [J, Category.assoc]
    have h₂ : pointAlong ε' a p hp ≫ E'.proj ≫ snd X S' ≫ g = p ≫ E'.proj ≫ snd X S' ≫ g := by
      rw [← Category.assoc, pointAlong_proj, reassoc_of% hp]
      simp
    have h₃ : ∀ x : V ⟶ E'.tot, x ≫ h.hom = lift (x ≫ J) (x ≫ E'.proj ≫ snd X S' ≫ g)⁻¹ ≫ F.act :=
      fun x => by rw [← GrpObj.comp_inv, ← comp_lift_assoc]
    rw [h₃, h₁, h₂, ← pointAlong_act]
    exact pointAlong_congr _ _ _ _ rfl (h₃ p).symm
  let t' := t.lift mE m (𝟙 (X ⊗ S')) (by rw [Category.id_comp, Category.comp_id])
  have ht' : t'.Carries (𝟙 (firstOver X ⊗ S')) (by rw [Category.id_comp, Category.comp_id]) ε'
      D'.iso := hδ.lift mE m hε' hm (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
        (by rw [Category.id_comp, Category.comp_id])
  obtain ⟨m₀, hm₀⟩ := t'.exists_mapOver h
  refine ⟨m₀, ht'.commutes _ hh hm₀, fun {V} z w hzw => ?_⟩
  have hw : w ≫ E.proj = (z ≫ T'.proj) ≫ X ◁ e := by
    have h₁ := congrArg (· ≫ T.proj) hzw
    simp only [Category.assoc, m.isPullback.w, t.hom_proj, Category.comp_id] at h₁
    rw [← h₁, Category.assoc]
  let z' := mE.isPullback.lift w (z ≫ T'.proj) hw
  have hz' : z' ≫ t'.hom = z := by
    apply m.isPullback.hom_ext
    · rw [Category.assoc, hzw]
      exact (congrArg (z' ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans
        (IsPullback.lift_fst_assoc _ _ _ _ _)
    · rw [Category.assoc, t'.hom_proj, IsPullback.lift_snd_assoc, Category.comp_id]
  have h₁ : z' ≫ E'.proj = z ≫ T'.proj := IsPullback.lift_snd _ _ _ _
  have h₂ : z' ≫ mE.hom = w := IsPullback.lift_fst _ _ _ _
  have h₃ : z' ≫ h.hom = lift (w ≫ mQ.hom ≫ j) (z ≫ T'.proj ≫ snd X S' ≫ g)⁻¹ ≫ F.act := by
    rw [← reassoc_of% h₁, ← h₂, ← GrpObj.comp_inv, Category.assoc, ← comp_lift_assoc]
  rwa [← hm₀, reassoc_of% hz'] at h₃

end AlgebraicGeometry.SchemeTorsor

end
