import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.WithFrobenius

/-!
# Frobenius maps and sheaves over the base field

Let `X₀` be a scheme over a finite field `k`, and let `X` be its base change to an algebraic
extension `F` of `k`. The inverse image `M` on `X` of a sheaf `M₀` on `X₀` has its Frobenius map
`F* : Fr^* M ⟶ M`. An étale sheaf `N` on `X` with a map from its direct image under the Frobenius
automorphism of `F` has a map `Fr^* N ⟶ N`, too. If this automorphism fixes the sections of `N` that
come from `M₀`, then `M ⟶ N` is compatible with these maps.

## Main result

* `WebsterWilliamson.SmallSite.frobeniusMap_comp`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality ComplementaryLemmas
open ComplementaryLemmas.EtaleFrobenius

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

/-- Let `L` and `L'` be inverse images with the maps `u` and `v`. If a map to `N` is fixed by `θ`,
then it is compatible with `u` and with `v ≫ θ`. -/
theorem CategoryTheory.Adjunction.comp_eq_of_fixed {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {P : D ⥤ C} {L' P' B Q : D ⥤ D} {Q₀ : C ⥤ C} (A : L ⊣ P) (A' : L' ⊣ P')
    (e₀ : 𝟭 C ≅ Q₀) (e : 𝟭 D ≅ Q) (q : P ⋙ Q₀ ≅ P' ⋙ P) (r : B ⋙ P' ≅ Q) (c : B ⋙ P ≅ P)
    {M : C} {N : D} (u : L'.obj (L.obj M) ⟶ L.obj M) (v : L'.obj N ⟶ B.obj N)
    (hu : A.unit.app M ≫ P.map (A'.unit.app (L.obj M) ≫ P'.map u) =
      e₀.hom.app M ≫ Q₀.map (A.unit.app M) ≫ q.hom.app (L.obj M))
    (hv : A'.unit.app N ≫ P'.map v = e.hom.app N ≫ r.inv.app N)
    (h : q.inv.app (B.obj N) ≫ Q₀.map (c.hom.app N) ≫ e₀.inv.app (P.obj N) =
      P.map (r.hom.app N ≫ e.inv.app N))
    (η : L.obj M ⟶ N) (θ : B.obj N ⟶ N)
    (hη : A.homEquiv M N η ≫ c.inv.app N ≫ P.map θ = A.homEquiv M N η) :
    u ≫ η = L'.map η ≫ v ≫ θ := by
  have h₁ : e₀.hom.app (P.obj N) ≫ Q₀.map (c.inv.app N) ≫ q.hom.app (B.obj N) =
      P.map (e.hom.app N ≫ r.inv.app N) := by
    have := congr(e₀.hom.app (P.obj N) ≫ Q₀.map (c.inv.app N) ≫ q.hom.app (B.obj N) ≫ $h ≫
      P.map (e.hom.app N ≫ r.inv.app N))
    simpa [← Functor.map_comp_assoc, ← Functor.map_comp] using this.symm
  have h₂ {N N' : D} (f : N ⟶ N') : q.hom.app N ≫ P.map (P'.map f) =
      Q₀.map (P.map f) ≫ q.hom.app N' := (q.hom.naturality f).symm
  have h₃ : (A.unit.app M ≫ P.map η) ≫ e₀.hom.app (P.obj N) =
      e₀.hom.app M ≫ Q₀.map (A.unit.app M ≫ P.map η) := e₀.hom.naturality _
  have h₄ : A'.unit.app (L.obj M) ≫ P'.map (u ≫ η) =
      (A'.unit.app (L.obj M) ≫ P'.map u) ≫ P'.map η := by simp
  have h₅ : A'.unit.app (L.obj M) ≫ P'.map (L'.map η ≫ v ≫ θ) =
      η ≫ (A'.unit.app N ≫ P'.map v) ≫ P'.map θ := by simp
  apply (A'.homEquiv _ _).injective
  apply (A.homEquiv _ _).injective
  rw [A.homEquiv_unit] at hη
  rw [A'.homEquiv_unit, A'.homEquiv_unit, A.homEquiv_unit, A.homEquiv_unit, h₄, h₅, hv,
    P.map_comp, reassoc_of% hu, h₂, P.map_comp, P.map_comp, ← h₁]
  simp only [Category.assoc, h₂] at h₃ hη ⊢
  rw [reassoc_of% h₃]
  simp only [← Functor.map_comp_assoc, Category.assoc, hη]

namespace WebsterWilliamson.SmallSite

open QuotientStack

/-- A composition of four morphisms with known projections. -/
theorem comp₄_eq_of_projections {C : Type*} [Category* C] {P Q Q' T T' G G' V V' : C} {a₁ : P ⟶ Q}
    {a₂ : Q ⟶ Q'} {b₃ : Q' ⟶ T'} {b₄ : T' ⟶ G'} {p₁ : Q' ⟶ Q} {p₂ : T' ⟶ T} {p₃ : G' ⟶ G}
    {p₄ : G ⟶ P} {q₁ : P ⟶ V} {q₂ : Q ⟶ V'} {q₃ : V' ⟶ V} {q₄ : T ⟶ V} {a₃ : Q ⟶ T} {a₄ : T ⟶ G}
    {f : V ⟶ V'} (h₁ : a₁ ≫ q₂ = q₁ ≫ f) (h₂ : a₂ ≫ p₁ ≫ q₂ = q₂) (h₃ : a₃ ≫ q₄ = q₂ ≫ q₃)
    (h₄ : a₄ ≫ p₄ ≫ q₁ = q₄) (h₅ : b₃ ≫ p₂ = p₁ ≫ a₃) (h₆ : b₄ ≫ p₃ = p₂ ≫ a₄) :
    (((a₁ ≫ a₂ ≫ b₃ ≫ b₄) ≫ p₃) ≫ p₄) ≫ q₁ = q₁ ≫ f ≫ q₃ := by
  simp only [Category.assoc, reassoc_of% h₆, h₄, reassoc_of% h₅, h₃, reassoc_of% h₂,
    reassoc_of% h₁]

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Over (Spec (.of k))} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {R : Type} [CommRing R]

/-- The Frobenius morphisms of `X` and of its base change give the same isomorphism between direct
images. -/
theorem pushFrobeniusOverIso_baseChange (N : EtaleSheaf R (baseChange X F)) :
    (EtaleSheaf.pushSquareIso (geometricFrobenius_fst p X F).symm).inv.app
        ((EtaleSheaf.push R (baseChangeAut X F (Chart.frobenius k F))).obj N) ≫
      (EtaleSheaf.push R (Scheme.frobeniusOver p X.hom)).map
          ((EtaleSheaf.pushComp (baseChangeAut_fst (Chart.frobenius k F))).hom.app N) ≫
        (pushFrobeniusOverIso p X.hom R).inv.app _ =
      (EtaleSheaf.push R (baseChangeFst X F)).map
        ((EtaleSheaf.pushComp (baseChangeAut_comp_geometricFrobenius p X F)).hom.app N ≫
          (pushFrobeniusOverIso p (pullback.fst X.hom _ ≫ X.hom) R).inv.app N) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
  let π := baseChangeFst X F
  let b := baseChangeAut X F (Chart.frobenius k F)
  let g := geometricFrobenius p X F
  let φ := Scheme.frobeniusOver p X.hom
  let V := U.unop
  let a₁ := π.etaleBaseChange.map (frobeniusBaseChange p X.hom V).hom
  let a₂ := (etaleBaseChangeComp b π π (baseChangeAut_fst _)).inv.app (φ.etaleBaseChange.obj V)
  let a₃ := (etaleBaseChangeComp π φ _ (geometricFrobenius_fst p X F).symm).hom.app V
  let a₄ := (etaleBaseChangeComp g π _ rfl).inv.app V
  let c₁ := (frobeniusBaseChange p (π ≫ X.hom) (π.etaleBaseChange.obj V)).hom
  let c₂ := (etaleBaseChangeComp b g _ (baseChangeAut_comp_geometricFrobenius p X F)).inv.app
    (π.etaleBaseChange.obj V)
  have key : a₁ ≫ a₂ ≫ b.etaleBaseChange.map a₃ ≫ b.etaleBaseChange.map a₄ = c₁ ≫ c₂ := by
    have h₁ : (π.etaleBaseChange.obj V).hom ≫ π ≫ X.hom = pullback.fst V.hom π ≫ V.hom ≫ X.hom :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) pullback.condition.symm).trans
        (Category.assoc _ _ _))
    have h₂ : ((c₁ ≫ c₂).left ≫ pullback.fst _ b) ≫ pullback.fst _ g =
        Scheme.frobeniusOver p (pullback.fst V.hom π ≫ V.hom ≫ X.hom) :=
      (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (c₁.left ≫ ·) (etaleBaseChangeComp_inv_app_left _ _)).trans
          ((frobeniusBaseChange_fst _ _ _).trans (congrArg (Scheme.frobeniusOver p) h₁))))
    refine etaleBaseChange_hom_ext₃ (Eq.trans (comp₄_eq_of_projections
      (pullback.lift_fst _ _ _) (etaleBaseChangeComp_inv_app_left _ _)
      (etaleBaseChangeComp_hom_app_left _ _) (etaleBaseChangeComp_inv_app_left _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)) ?_)
    exact (congrArg (pullback.fst V.hom π ≫ ·) (frobeniusBaseChange_fst _ _ _)).trans
      ((congrArg (· ≫ pullback.fst V.hom π) h₂).trans (frobeniusOver_comp p _ _)).symm
  change (N.obj.map (b.etaleBaseChange.map a₄).op ≫ N.obj.map (b.etaleBaseChange.map a₃).op) ≫
    N.obj.map a₂.op ≫ N.obj.map a₁.op = N.obj.map c₂.op ≫ N.obj.map c₁.op
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp,
    ← op_comp, ← op_comp, ← op_comp, ← key]
  simp

/-- Let `η` be a map from the inverse image of a sheaf `M` on `X` to a sheaf `N` on the base change.
If the Frobenius automorphism of `F` acts on `N` and fixes the sections that come from `M`, then `η`
is compatible with the Frobenius maps. -/
theorem frobeniusMap_comp {M : EtaleSheaf R X.left} {N : EtaleSheaf R (baseChange X F)}
    (η : (EtaleSheaf.pull R (baseChangeFst X F)).obj M ⟶ N)
    (θ : (EtaleSheaf.push R (baseChangeAut X F (Chart.frobenius k F))).obj N ⟶ N)
    (h : (EtaleSheaf.pullPushAdj R (baseChangeFst X F)).homEquiv M N η ≫
      (EtaleSheaf.pushComp (baseChangeAut_fst (Chart.frobenius k F))).inv.app N ≫
        (EtaleSheaf.push R (baseChangeFst X F)).map θ =
          (EtaleSheaf.pullPushAdj R (baseChangeFst X F)).homEquiv M N η) :
    (frobeniusMap p X F R).hom.app M ≫ η = (EtaleSheaf.pull R (geometricFrobenius p X F)).map η ≫
      (pullGeometricFrobeniusIso p X F R).hom.app N ≫ θ :=
  Adjunction.comp_eq_of_fixed _ _ _ _ _ _ _ _ _ (EtaleSheaf.unit_pullEndIso _ _ M)
    (unit_pullGeometricFrobeniusIso p X F R N) (pushFrobeniusOverIso_baseChange p N) η θ h

end WebsterWilliamson.SmallSite
