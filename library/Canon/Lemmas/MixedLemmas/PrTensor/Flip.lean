/-
Central algebras with the two sides exchanged.
-/
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.PrTensor.Central

/-!
# Exchanging the two sides of a central algebra

An `A`–`B`-central algebra is a braided functor from `A ⊠ Bᵇᵒᵖ`, and `A` is the braiding
reverse of its braiding reverse; so the exchange of the two factors makes it a
`Bᵇᵒᵖ`–`Aᵇᵒᵖ`-central algebra, on the same tensor category
(`MixedLemmas.PrTensor.CentralAlg.flip`).
-/

namespace MixedLemmas.PrTensor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal _root_.PrTensor

universe v u

attribute [local instance] TensorCat.monoidalProdSwap

/-- The tensorator of a functor of two variables with the variables exchanged is that of the
functor. -/
theorem swap_comp_μ {C D : Type u} [Category.{v} C] [Category.{v} D] [MonoidalCategory C]
    [MonoidalCategory D] {E : Type*} [Category* E] [MonoidalCategory E] (T : C × D ⥤ E)
    [T.Monoidal] (p q : D × C) :
    μ (CategoryTheory.Prod.swap D C ⋙ T) p q = μ T p.swap q.swap :=
  (congrArg (fun t => μ T p.swap q.swap ≫ t) (T.map_id _)).trans (Category.comp_id _)

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The `Bᵇᵒᵖ`–`Aᵇᵒᵖ`-central algebra of an `A`–`B`-central algebra `C`: the same tensor
category, with the central functor `(b, a) ↦ F (a ⊠ b)`. -/
noncomputable def CentralAlg.flip (C : CentralAlg A B) : CentralAlg B.bop A.bop where
  toTensCat := C.toTensCat
  functor := CategoryTheory.Prod.swap B.carrier A.carrier ⋙ C.functor
  monoidal := inferInstance
  isProdBraided b b' a a' := by
    rw [swap_comp_μ, swap_comp_μ]
    exact C.isProdBraided a a' b b'
  isCocontinuousBilinear := ⟨C.isCocontinuousBilinear.2, C.isCocontinuousBilinear.1⟩

end MixedLemmas.PrTensor
