import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# The automorphisms of a family of loops

The loops of a family over `Y` act on the affine Grassmannian with parameters in `Y`.

## Main definitions and results

* `SatakeTheory.OneLabel.LoopFamily.inv`: the family of the inverse loops.
* `SatakeTheory.OneLabel.LoopFamily.times`: the family with more parameters.
* `SatakeTheory.OneLabel.LoopFamily.act`: the action, with
  `SatakeTheory.OneLabel.LoopFamily.act_comp_act`: inverse loops act by the inverse.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift)

namespace SatakeTheory.OneLabel

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Functors to framed chains are equal if they are so on objects. -/
theorem framed_ext {Y : ClassicalPrestack k} {n : ℕ}
    {F G : Y.toBasedCategory ⥤ᵇ (framedChains k H n).toBasedCategory}
    (h : ∀ y, F.obj y = G.obj y) : F = G := by
  have key {P Q P' Q' : FramedChain k H n} (hP : P = P') (hQ : Q = Q') {m : FramedChain.Hom P Q}
      {m' : FramedChain.Hom P' Q'} (hm : HEq m.base m'.base) : HEq m m' := by
    subst hP hQ
    exact heq_of_eq (FramedChain.Hom.ext (eq_of_heq hm))
  obtain ⟨F, hF⟩ := F
  obtain ⟨G, hG⟩ := G
  obtain rfl : F = G := CategoryTheory.Functor.hext h fun y y' f => key (h y) (h y')
    ((Functor.hcongr_hom hF f).trans (Functor.hcongr_hom hG f).symm)
  rfl

/-- Functors to a product are equal if their components are. -/
theorem prod_ext {W A B : ClassicalPrestack k}
    {F G : W.toBasedCategory ⥤ᵇ (A.prod B).toBasedCategory}
    (h₁ : F.comp (prodFst A B) = G.comp (prodFst A B))
    (h₂ : F.comp (prodSnd A B) = G.comp (prodSnd A B)) : F = G := by
  have e₁ := congrArg BasedFunctor.toFunctor h₁
  have e₂ := congrArg BasedFunctor.toFunctor h₂
  obtain ⟨F, hF⟩ := F
  obtain ⟨G, hG⟩ := G
  have h (w : W.obj) : F.obj w = G.obj w :=
    LanglandsTheory.prodPoint_ext (Functor.congr_obj e₁ w) (Functor.congr_obj e₂ w)
  obtain rfl : F = G := CategoryTheory.Functor.hext h fun w w' f =>
    LanglandsTheory.prodPoint_hom_heq (h w) (h w') (Functor.hcongr_hom e₁ f) (Functor.hcongr_hom e₂ f)
  rfl

namespace LoopFamily

variable {Y : ClassicalPrestack k}

/-- The family of the inverse loops. -/
def inv (u : LoopFamily H Y) : LoopFamily H Y where
  loop y := (u.loop y)⁻¹
  loops_loop f := by rw [map_inv, u.loops_loop f]

/-- The family with more parameters. -/
def times (u : LoopFamily H Y) (Z : ClassicalPrestack k) : LoopFamily H (Y.prod Z) where
  loop P := u.loop P.fst
  loops_loop f := u.loops_loop f.fst

variable (u : LoopFamily H Y) (n : ℕ)

/-- The translates of the points of the affine Grassmannian with parameters. -/
def moved : ((framedChains k H n).prod Y).toBasedCategory ⥤ᵇ (framedChains k H n).toBasedCategory :=
  (prodLift (prodSnd _ Y) (prodFst _ Y)).comp (u.translate n)

/-- **The action of the loops** on the affine Grassmannian with parameters. -/
def act : ((framedChains k H n).prod Y).toBasedCategory ⥤ᵇ
    ((framedChains k H n).prod Y).toBasedCategory :=
  prodLift (u.moved n) (prodSnd _ Y)

omit u in
private theorem mk_loops_eq {g : FramedChain k H n} {R : CommAlgCat.{u} k} (e : g.base = R)
    {v w : LoopGroup k H R} (h : v * w = 1) {e' : R = R} :
    (⟨R, fun i => v * (DiscChange.ofUnit (eqToHom e') 1).loops H
      (w * (DiscChange.ofUnit (eqToHom e) 1).loops H (g.loop i))⟩ : FramedChain k H n) = g := by
  subst e
  simp only [eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id, ← mul_assoc, h, one_mul]

/-- The action of the inverse loops is inverse to that of the loops. -/
theorem act_comp_moved : (u.act n).comp (u.inv.moved n) = prodFst _ Y :=
  framed_ext fun P => mk_loops_eq n P.base_eq.symm (inv_mul_cancel (u.loop P.snd))

theorem act_comp_fst : (u.act n).comp (prodFst _ Y) = u.moved n :=
  rfl

theorem act_comp_snd : (u.act n).comp (prodSnd _ Y) = prodSnd _ Y :=
  rfl

theorem act_comp_act : (u.act n).comp (u.inv.act n) = BasedFunctor.id _ := by
  refine prod_ext ?_ ?_
  · rw [BasedFunctor.comp_assoc, act_comp_fst, act_comp_moved, BasedFunctor.id_comp]
  · rw [BasedFunctor.comp_assoc, act_comp_snd, act_comp_snd, BasedFunctor.id_comp]

theorem inv_inv : u.inv.inv = u := by
  obtain ⟨l, h⟩ := u
  simp only [inv, _root_.inv_inv]

end LoopFamily

end SatakeTheory.OneLabel

end
