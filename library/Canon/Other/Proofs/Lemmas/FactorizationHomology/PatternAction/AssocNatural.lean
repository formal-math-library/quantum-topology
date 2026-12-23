import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal.Isos

/-!
# The associativity of an action at the marked interval is natural in isotopies

Every step of the slide by which two objects act one after the other commutes with transport along
isotopies of the family beside the marked disc. So on a connected space of families that
associativity is a given natural one as soon as it is so at one family.

## Main results

* `Canon.natTrans_app_eq_of_app`: natural transformations on a connected groupoid agree if they
  agree at one point.
* `Canon.MarkedInterval.JoinCoconeIso.assocIso_transport`: the naturality.
* `Canon.MarkedInterval.JoinCoconeIso.assocIso_eq_of_app`: the criterion.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uS

/-- Families natural along paths which agree at one point of a path connected space agree. -/
theorem natTrans_app_eq_of_app {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {D : Type*} [Category* D] {F G : FundamentalGroupoid X ⥤ D}
    (α β : ∀ x, F.obj ⟨x⟩ ⟶ G.obj ⟨x⟩)
    (hα : ∀ ⦃x y⦄ (p : Path x y),
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) ≫ α y =
        α x ≫ G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p))
    (hβ : ∀ ⦃x y⦄ (p : Path x y),
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) ≫ β y =
        β x ≫ G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p))
    (x₀ : X) (h₀ : α x₀ = β x₀) (x : X) : α x = β x := by
  let p := PathConnectedSpace.somePath x₀ x
  rw [← cancel_epi (F.map (X := ⟨x₀⟩) (Y := ⟨x⟩) (Path.Homotopic.Quotient.mk p)), hα p, hβ p, h₀]

namespace MarkedInterval.JoinCoconeIso

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{vE} E] [Preadditive E] [Linear k E] {S : Type uS} [TopologicalSpace S]
  {o : SurfaceOrientation S} {I : MarkedInterval o} {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E}
  (T : JoinCoconeIso I σ act) {r : ℕ}

/-- The associativity commutes with transport. -/
theorem assocIso_transport {e e' : DiscEmbeddings o r} (p : Path e e') (a b : A)
    (X : Fin r → A) :
    (act.obj b).map ((act.obj a).map (σ.value.transport p X).hom) ≫ (T.assocIso e' a b X).hom =
      (T.assocIso e a b X).hom ≫ (act.obj (a ⊗ b)).map (σ.value.transport p X).hom := by
  have h₁ := congrArg (act.obj b).map (T.comparisonAt_transport p a X)
  simp only [Functor.map_comp] at h₁
  have h₂ := T.comparisonAt_transport (p.map (I.join r).continuous) b (Fin.cons a X)
  have h₃ : (σ.value.transport ((p.map (I.join r).continuous).map (I.join (r + 1)).continuous)
      (Fin.cons b (Fin.cons a X))).hom ≫ (slideAt I σ e' a b X).hom =
      (slideAt I σ e a b X).hom ≫
        (σ.value.transport (p.map (I.join r).continuous) (Fin.cons (a ⊗ b) X)).hom :=
    congrArg Iso.hom (transport_slideAt I σ p a b X)
  have h₄ := T.comparisonAt_transport p (a ⊗ b) X
  have e₄ : (σ.value.transport (p.map (I.join r).continuous) (Fin.cons (a ⊗ b) X)).hom ≫
      (T.comparisonAt e' (a ⊗ b) X).inv =
      (T.comparisonAt e (a ⊗ b) X).inv ≫ (act.obj (a ⊗ b)).map (σ.value.transport p X).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, h₄, Iso.inv_hom_id_assoc]
  rw [assocIso_eq_slideAt, assocIso_eq_slideAt]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.symm_hom]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, e₄]

/-- On a connected space of families the associativity is a natural one as soon as it is so at one
family. -/
theorem assocIso_eq_of_app [PathConnectedSpace (DiscEmbeddings o r)] {a b : A}
    (ν : act.obj a ⋙ act.obj b ⟶ act.obj (a ⊗ b)) (X : Fin r → A) (e₀ : DiscEmbeddings o r)
    (h₀ : ν.app (σ.value.obj e₀ X) = (T.assocIso e₀ a b X).hom) (e : DiscEmbeddings o r) :
    ν.app (σ.value.obj e X) = (T.assocIso e a b X).hom :=
  natTrans_app_eq_of_app (F := σ.value r ⋙ (evaluation _ _).obj X ⋙ act.obj a ⋙ act.obj b)
    (G := σ.value r ⋙ (evaluation _ _).obj X ⋙ act.obj (a ⊗ b)) _ _
    (fun _ _ p => ν.naturality (σ.value.transport p X).hom)
    (fun _ _ p => T.assocIso_transport p a b X) e₀ h₀ e

end MarkedInterval.JoinCoconeIso

end Canon

end
