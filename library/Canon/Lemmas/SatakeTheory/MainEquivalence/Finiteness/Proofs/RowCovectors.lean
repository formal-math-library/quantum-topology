import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CovectorPowers
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.CompositeImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.RowActions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily

/-!
# Covectors of the values at summands of powers of direct images

Let `S` be an affine scheme with functions `R`, and let `E` be a sheaf on `S × Y` that is a summand
of a power of the direct image of an affine scheme with functions `B` of finite type over `R`.  Let
the functions in `B` act on the summand, after the projection, as functions in `R`.  Then the
covectors over `R` of the values of functors to half-twisted crystals at the direct image of `E` are
covectors over `B` of the value at the direct image of the affine scheme.

## Main result

* `SatakeTheory.MainEquivalence.isCovectorOf_of_rows`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement
open DerivedGeometry.ClassicalPrestack (Covector)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {S Y : Prestack k} {R : Type u} [CommRing R]
  [Algebra k R] (f : R →ₐ[k] End (unitObject S)) {W : ClassicalPrestack k} {L : StackLine W}
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ HoHalfTwisted L} [(e ⋙ onGerbe L).Additive]
  {push : StableHomotopy (isStableCategory_qcoh (prod S Y)) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : hoPull (prod.snd S Y) ⊣ push)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Algebra.FiniteType R B] (F : AffineFamily Y B) {p : F.base ⟶ prod S Y}
  (hp : p ≫ prod.snd S Y = F.map)
  (hf : ∀ r, pullFunction (p ≫ prod.fst S Y) (f r) = F.functions (algebraMap R B r))
  (D : DirectImage p)

include adj hp hf in
/-- **Covectors of the values at summands of powers of direct images.** -/
theorem isCovectorOf_of_rows {E : StableHomotopy (isStableCategory_qcoh (prod S Y))} {n : ℕ}
    {ι : E ⟶ ⨁ fun _ : Fin n => D.sheaf} {π : (⨁ fun _ : Fin n => D.sheaf) ⟶ E} (h : ι ≫ π = 𝟙 E)
    (ρ : B →ₗ[R] R) (hρ : ρ 1 = 1) (h' : ∀ b, ι ≫ biproduct.map (fun _ =>
      (D.scalar (F.functions b)).asHom) ≫ π = ι ≫ biproduct.map (fun _ =>
        (D.scalar (F.functions (algebraMap R B (ρ b)))).asHom) ≫ π)
    {α : R →ₐ[k] End ((onGerbe L).obj (e.obj (push.obj E)))}
    (hα : ∀ r, α r = (onGerbe L).map (e.map (push.map (prodFunctions hm f E r).asHom)))
    {β : B →ₐ[k] End ((onGerbe L).obj (e.obj F.image))}
    (hβ : ∀ b, β b = (onGerbe L).map (e.map (F.push.map (F.functions b))))
    {x : (squareRootGerbe L).obj} {ξ : Covector x} (hξ : IsCovectorOf α ξ) : IsCovectorOf β ξ := by
  obtain ⟨hx, hx', χ, hχ⟩ := hξ
  have := hx.isDomain
  have : push.Additive := adj.right_adjoint_additive
  let Ψ := push ⋙ e ⋙ onGerbe L
  let i : Ψ.obj D.sheaf ≅ (onGerbe L).obj (e.obj F.image) :=
    (e ⋙ onGerbe L).mapIso ((D.push hp adj).iso (.ofAdjunction F.adj))
  have hi (b) : Ψ.map (D.scalar (F.functions b)).asHom ≫ i.hom = i.hom ≫ β b := by
    have h := (D.push hp adj).scalar_comp_iso_hom (.ofAdjunction F.adj) (F.functions b)
    rw [DirectImage.scalar_push, DirectImage.scalar_ofAdjunction] at h
    rw [hβ]
    exact ((e ⋙ onGerbe L).map_comp _ _).symm.trans
      ((congrArg (e ⋙ onGerbe L).map h).trans ((e ⋙ onGerbe L).map_comp _ _))
  have hi' (b) : β b ≫ i.inv = i.inv ≫ Ψ.map (D.scalar (F.functions b)).asHom := by
    rw [i.comp_inv_eq, Category.assoc, hi, i.inv_hom_id_assoc]
  have h₁ (r) : (prodFunctions hm f D.sheaf r).asHom =
      (D.scalar (F.functions (algebraMap R B r))).asHom :=
    congrArg End.asHom ((prodFunctions_sheaf hm f D r).trans (congrArg D.scalar (hf r)))
  have h₂ (r) : α r = Ψ.map (prodFunctions hm f E r).asHom := hα r
  let G := fun _ : Fin n => D.sheaf
  have h₃ (b : B) : ∑ j, (ι ≫ biproduct.π G j) ≫ (D.scalar (F.functions b)).asHom ≫
      biproduct.ι G j ≫ π = (prodFunctions hm f E (ρ b)).asHom := by
    have h₄ : ι ≫ biproduct.map (fun _ => (D.scalar (F.functions b)).asHom) ≫ π =
        (prodFunctions hm f E (ρ b)).asHom := by
      rw [h', ← hf]
      exact comp_scalar_comp hm f D h (ρ b)
    rw [← h₄, biproduct.map_eq]
    simp [Preadditive.sum_comp, Preadditive.comp_sum, G]
  have key := hχ.exists_of_sum (β := β) (fun j => Ψ.map (ι ≫ biproduct.π G j) ≫ i.hom)
    (fun j => i.inv ≫ Ψ.map (biproduct.ι G j ≫ π)) (fun j r => by
      rw [h₂, ← Ψ.map_comp_assoc, prodFunctions_comp hm f (ι ≫ biproduct.π G j) r, h₁,
        Ψ.map_comp_assoc, hi, Category.assoc]) (fun j r => by
      rw [h₂, reassoc_of% hi', Category.assoc, ← Ψ.map_comp, ← Ψ.map_comp,
        ← prodFunctions_comp hm f (biproduct.ι G j ≫ π) r, h₁]) ρ hρ (fun b => by
      simp_rw [Category.assoc, reassoc_of% hi', i.hom_inv_id_assoc, ← Ψ.map_comp]
      rw [h₂, ← Ψ.map_sum, ← h₃]) hx hx'
  obtain ⟨χ', -, h⟩ := key
  exact ⟨hx, hx', χ', h⟩

end SatakeTheory.MainEquivalence

end
