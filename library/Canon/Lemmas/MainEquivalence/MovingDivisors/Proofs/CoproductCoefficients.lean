import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProducts.ClosedSections
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SectionCoefficients

/-!
# Coefficients of sheaves that live on a closed section

Take the product of two families of points over an affine scheme, and sheaves on it that live where
the points of a separated prestack under the two families agree. Their coefficients over the first
family are those of their values there.

## Main result

* `SatakeTheory.MainEquivalence.FamilyProduct.nonempty_colourCoefficient_iso_of_coproduct`
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {S : CommAlgCat.{u} k}
  {T₁ T₂ B : ClassicalPrestack k} {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} {g : (fiberProduct τ₁ b).obj}
  {y' z' d' : (fiberProduct τ₂ b).obj}

/-- **Coefficients of sheaves on pairs** that live where two points under them agree. -/
theorem FamilyProduct.nonempty_colourCoefficient_iso_of_coproduct {Q : ClassicalPrestack k}
    [Q.p.Faithful] {y z d : Q.obj} {i : y ⟶ d} {j : z ⟶ d}
    (hd : ∀ {w : Q.obj} (f : y ⟶ w) (g : z ⟶ w), ∃! h : d ⟶ w, i ≫ h = f ∧ j ≫ h = g)
    (i' : y' ⟶ d') (j' : z' ⟶ d') {α : Q.p.obj y ⟶ (fiberProduct τ₂ b).p.obj y'} [IsIso α]
    {β : Q.p.obj z ⟶ (fiberProduct τ₂ b).p.obj z'} [IsIso β]
    (γ : Q.p.obj d ⟶ (fiberProduct τ₂ b).p.obj d') [IsIso γ]
    (hi : α ≫ (fiberProduct τ₂ b).p.map i' = Q.p.map i ≫ γ)
    (hj : β ≫ (fiberProduct τ₂ b).p.map j' = Q.p.map j ≫ γ)
    (q : (fiberProduct τ₁ b).p.obj g ⟶ (fiberProduct τ₂ b).p.obj y') [IsIso q]
    {σ : FiberProductPoint (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)} {l : g ⟶ σ.fst}
    {e : y' ≅ σ.snd}
    (hl : (fiberProduct τ₁ b).p.map l = q ≫ (fiberProduct τ₂ b).p.map e.hom ≫ eqToHom σ.base_eq)
    (c : FamilyProduct g z') {I : Ideal ((fiberProduct τ₁ b).p.obj c.point.fst)}
    (hI : ∀ {w : Q.obj} (n : z ⟶ w) (u : (fiberProduct τ₁ b).p.obj c.point.fst ⟶ Q.p.obj w),
      (β ≫ (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq) ≫ u = Q.p.map n →
        ((∃ f : y ⟶ w, Q.p.map f = (α ≫ inv q ≫ (fiberProduct τ₁ b).p.map c.left) ≫ u) ↔
          I ≤ RingHom.ker u.hom))
    {n r : ℕ} {x : Fin n → (fiberProduct τ₂ b).p.obj z'}
    (hx : IsFreeExtension (fromBase (fiberProductSnd τ₂ b) z') x)
    {v : Fin r → (fiberProduct τ₂ b).p.obj d'}
    (hv : IsFreeExtension ((fiberProduct τ₂ b).p.map i') v) {O : Set (fiberProduct τ₁ τ₂).obj}
    (hO : ∀ (a : (fiberProduct τ₁ τ₂).obj) (u : c.pair ⟶ a), (∀ {w : Q.obj} (f : y ⟶ w) (n : z ⟶ w)
      (ε : (fiberProduct τ₁ τ₂).p.obj a ⟶ Q.p.obj w),
        Q.p.map f = (α ≫ inv q ≫ c.fromLeft) ≫ (fiberProduct τ₁ τ₂).p.map u ≫ ε →
        Q.p.map n = (β ≫ c.fromRight) ≫ (fiberProduct τ₁ τ₂).p.map u ≫ ε →
          ¬ Nontrivial (Q.p.obj w)) → a ∈ O)
    {ψ : (fiberProduct τ₂ b).p.obj z'} {ψ₀ : (fiberProduct τ₂ b).p.obj y'}
    (hψ : (fiberProduct τ₂ b).p.map j' ψ = (fiberProduct τ₂ b).p.map i' ψ₀)
    [Algebra.Smooth k (T₁.p.obj g.fst)] [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c.pair)]
    [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj ((pairsOver τ₁ τ₂ b).obj σ))] :
    Nonempty ((zeroColours O).ι ⋙ colourCoefficient c.pair c.fromLeft (c.fromRight ψ) ≅
      (zeroColours O).ι ⋙ colourCoefficient (S := T₁.p.obj g.fst) ((pairsOver τ₁ τ₂ b).obj σ)
        ((fiberProduct τ₁ b).p.map l) (eqToHom σ.base_eq ((fiberProduct τ₂ b).p.map e.hom ψ₀)) ⋙
          shiftFunctor _ (2 * r - 2 * n : ℤ)) := by
  obtain ⟨w, n', m, t, h₁, h₂, h₃, h₄, h₅⟩ := c.exists_closedSection hd i' j' γ hi hj q hl hI
  have hm₁ := congrArg (fiberProduct τ₁ b).p.map h₁
  have hm₂ := congrArg (fiberProduct τ₂ b).p.map h₂
  have hm₃ := congrArg (fiberProduct τ₂ b).p.map h₃
  have st := map_snd_overBase t
  have sm := map_snd_overBase m
  rw [Functor.map_comp, Functor.map_comp] at hm₁ hm₂ hm₃
  have e₁ : (fiberProduct τ₂ b).p.map e.hom ≫ eqToHom σ.base_eq ≫ (fiberProduct τ₁ b).p.map m.fst =
      (fiberProduct τ₂ b).p.map i' ≫ (fiberProduct τ₂ b).p.map n'.hom ≫ eqToHom w.base_eq := by
    rw [← sm, reassoc_of% hm₃]
  have e₂ : (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq ≫
      (fiberProduct τ₁ b).p.map t.fst =
        (fiberProduct τ₂ b).p.map j' ≫ (fiberProduct τ₂ b).p.map n'.hom ≫ eqToHom w.base_eq := by
    rw [← st, reassoc_of% hm₂]
  have hm : IsFreeExtension ((fiberProduct τ₁ τ₂).p.map ((pairsOver τ₁ τ₂ b).map m)) _ :=
    hv.of_iso ((fiberProduct τ₂ b).p.mapIso e ≪≫ eqToIso σ.base_eq)
      ((fiberProduct τ₂ b).p.mapIso n' ≪≫ eqToIso w.base_eq) ((Category.assoc _ _ _).trans e₁)
  have : Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj ((pairsOver τ₁ τ₂ b).obj w)) :=
    hm.smooth_of_smooth
  have hh : IsIso ((fiberProduct τ₁ b).p.map l) := hl ▸ inferInstance
  let h : T₁.p.obj g.fst ⟶ (fiberProduct τ₁ τ₂).p.obj ((pairsOver τ₁ τ₂ b).obj σ) :=
    (fiberProduct τ₁ b).p.map l
  have : IsIso h := hh
  refine c.nonempty_colourCoefficient_iso hx ((pairsOver τ₁ τ₂ b).map t) h₄
    ((pairsOver τ₁ τ₂ b).map m) hm (h := h) hm₁ (fun a u hu => hO a u fun {w'} f n ε hf hn => ?_) ?_
  · have h₆ : I.map ((fiberProduct τ₁ τ₂).p.map u ≫ ε).hom = ⊤ :=
      map_eq_top_of_comp (h₅ ▸ hu) ε rfl
    have h₇ := (hI n ((fiberProduct τ₁ τ₂).p.map u ≫ ε) hn.symm).1 ⟨f, hf⟩
    exact fun _ => bot_ne_top (((Ideal.map_eq_bot_iff_le_ker _).2 h₇).symm.trans h₆)
  · exact (congrArg (fun f => f.hom ψ) e₂).trans ((congrArg (fun a => (eqToHom w.base_eq).hom
      (((fiberProduct τ₂ b).p.map n'.hom).hom a)) hψ).trans (congrArg (fun f => f.hom ψ₀) e₁).symm)

end SatakeTheory.MainEquivalence

end
