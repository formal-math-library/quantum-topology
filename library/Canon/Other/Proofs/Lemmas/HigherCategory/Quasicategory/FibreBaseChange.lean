import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# Fibres as base changes along contractible maps

Let `ω : W ⟶ S` have a point over a vertex `s` onto which `W` contracts along the interval. For a
right fibration over `S` the contraction lifts backwards to the base change along `ω`, which is
therefore weakly equivalent to the fibre over `s`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

namespace baseChange

variable {W S K : SSet.{u}} (ω : W ⟶ S) {b₀ : (Δ[0] : SSet.{u}) ⟶ W} {s : (Δ[0] : SSet.{u}) ⟶ S}

/-- The inclusion of the fibre over a vertex into the base change along a map with a point over
that vertex. -/
noncomputable def fibreInclusion (hb : b₀ ≫ ω = s) (p : K ⟶ S) :
    (vertexFibre p s : SSet.{u}) ⟶ (complex ω p : SSet.{u}) :=
  Subcomplex.lift (lift (vertexFibre p s).ι (toPt_o _ ≫ b₀)) (by
    rintro m - ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := z.2
    exact hy.symm.trans ((congrArg (s.app m)
      (eq_of_stdSimplex_zero y ((toPt_o _).app m z))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hb m) _).symm))

/-- If `W` contracts along the interval to a point over `s`, which it keeps, the fibre of a right
fibration over `s` is weakly equivalent to its base change along `W`. -/
theorem isWeakEquivalence_fibreInclusion (hb : b₀ ≫ ω = s) {c : W ⊗ Δ[1] ⟶ W}
    (hc₀ : ι₀ ≫ c = toPt_o W ≫ b₀) (hc₁ : ι₁ ≫ c = 𝟙 W)
    (hc : b₀ ▷ Δ[1] ≫ c = fst _ _ ≫ b₀) {p : K ⟶ S} (hp : IsRightFibration_o p) :
    Canon.IsWeakEquivalence (fibreInclusion ω hb p) := by
  let E := complex ω p
  let k : W ⟶ W := toPt_o _ ≫ b₀
  let prK : (E : SSet.{u}) ⟶ K := E.ι ≫ fst _ _
  let prW : (E : SSet.{u}) ⟶ W := E.ι ≫ snd _ _
  let C : (E : SSet.{u}).Subcomplex :=
    { obj := fun m ↦ {z | prW.app m z = k.app m (prW.app m z)}
      map := fun {m m'} a z hz ↦ by
        change prW.app m' _ = k.app m' (prW.app m' _)
        rw [NatTrans.naturality_apply prW, NatTrans.naturality_apply k]
        exact congrArg (W.map a) hz }
  let U : ((E : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    C.unionProd (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hk : ∀ m (y : (Δ[0] : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m),
      c.app m (b₀.app m y, e) = b₀.app m y := fun m y e ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hc m)
      ((y, e) : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).obj m)
  have hU : ∀ m z e, (z, e) ∈ U.obj m → c.app m (prW.app m z, e) = prW.app m z := by
    rintro m z e (⟨-, he⟩ | ⟨hC, -⟩)
    · obtain ⟨x, hx⟩ := (mem_range_ι₁_iff (P := W) (prW.app m z, e)).2
        ((mem_horn_one_iff (Fin.last 1) 0 (by decide) _).1 he)
      rw [← hx, ← show x = prW.app m z from congrArg Prod.fst hx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ m) x
    · exact (congrArg (fun w ↦ c.app m (w, e)) hC).trans ((hk m _ e).trans (Eq.symm hC))
  have := rightAnodyne_unionProd_endpoint C p hp
  have sq : CommSq (U.ι ≫ fst _ _ ≫ prK) U.ι p (prW ▷ Δ[1] ≫ c ≫ ω) :=
    ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨z, e⟩, hz⟩ ↦
      Eq.trans z.2 (congrArg (ω.app m) (hU m z e hz).symm)⟩
  let H : (E : SSet.{u}) ⊗ Δ[1] ⟶ (E : SSet.{u}) :=
    Subcomplex.lift (lift sq.lift (prW ▷ Δ[1] ≫ c)) (by
      rintro m - ⟨z, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) z)
  have hH₁ : ι₁ ≫ H = 𝟙 _ := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
        ⟨(ι₁ : (E : SSet.{u}) ⟶ _).app m z,
          Or.inl ⟨trivial, (mem_horn_one_iff (Fin.last 1) 0 (by decide) _).2 fun _ ↦ rfl⟩⟩)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ m) _))
  have hH₀ : ∀ m z, prW.app m ((ι₀ ≫ H).app m z) = k.app m (prW.app m z) := fun m z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ m) (prW.app m z)
  let F := vertexFibre p s
  let r : (E : SSet.{u}) ⟶ (F : SSet.{u}) := Subcomplex.lift (ι₀ ≫ H ≫ prK) (by
    rintro m - ⟨z, rfl⟩
    exact ⟨(toPt_o _).app m (prW.app m z),
      (ConcreteCategory.congr_hom (NatTrans.congr_app hb m) _).symm.trans
        ((congrArg (ω.app m) (hH₀ m z)).symm.trans ((ι₀ ≫ H).app m z).2.symm)⟩)
  let j : (F : SSet.{u}) ⟶ (E : SSet.{u}) := fibreInclusion ω hb p
  have hjr : j ≫ r = 𝟙 _ := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
      ⟨(ι₀ : (E : SSet.{u}) ⟶ _).app m (j.app m z), Or.inr
        ⟨congrArg (b₀.app m) (eq_of_stdSimplex_zero _ _), trivial⟩⟩
  have hrj : r ≫ j = ι₀ ≫ H := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact Subtype.ext (Prod.ext rfl (Eq.trans
      (congrArg (b₀.app m) (eq_of_stdSimplex_zero _ _)) (hH₀ m z).symm))
  exact Canon.IsWeakEquivalence.of_isHomotopic (Canon.IsHomotopic.of_eq hjr)
    (Canon.IsHomotopic.of_homotopy H hrj.symm hH₁)

end baseChange

end SSet
