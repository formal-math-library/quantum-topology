/-
A bimodule category with an inverse on one side only.
-/
import Canon.Lemmas.Published5.InvertibleCentre
import Canon.Lemmas.TensorCat.CommModules.CompositeEquiv
import Canon.Lemmas.TensorCat.CommModules.ProdFactor
import Canon.Lemmas.TensorCat.CommModules.Regular
import Canon.Lemmas.TensorCat.CompositePostcomp

/-!
# A bimodule category with an inverse on one side only

Let `M` be a bimodule category from `C` to `D`. If `M ⊠_D N` is `C` for some `N`, then only the zero
object of `C` acts as zero on `M` (`Published5.OneSidedInverse.isZero_of_actionLeft`), and if
`N ⊠_C M` is `D`, then only the zero object of `D` does
(`Published5.OneSidedInverse.isZero_of_actionRight`).

The pairs of vector spaces act on the vector spaces through the first entry of a pair. The product
of the vector spaces with themselves over the pairs is the vector spaces
(`Published5.OneSidedInverse.nonempty_composite_prodFst`), but the second line acts as zero
(`Published5.OneSidedInverse.isZero_actObj_secondLine`), so no product over the vector spaces is the
pairs.
-/

noncomputable section

namespace Published5.OneSidedInverse

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.CommModules

open scoped MonoidalLeftAction MonoidalRightAction

universe w

section General

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}
  {N : FinBimodCat k D C}

/-- If `M ⊠_D N` is `C`, then only the zero object of `C` acts as zero on `M`. -/
theorem isZero_of_actionLeft (cP : Composite M N (regular C)) {c : C.carrier}
    (h : ∀ m : M.carrier, IsZero (c ⊙ₗ m)) : IsZero c := by
  obtain ⟨m, n, π₀, hπ⟩ := cP.isRelativeDeligneProduct.exists_epi D.rigid
    M.rightAction_bilinear N.leftAction_bilinear (𝟙_ C.carrier)
  let q : C.carrier := (cP.functor.functor.obj m).obj n
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have : Epi π := hπ
  obtain ⟨_, _, _⟩ := C.tensor_bilinear.1 c
  have : Epi (c ◁ π) := inferInstanceAs (Epi (((curriedTensor C.carrier).obj c).map π))
  have : (cP.functor.functor.flip.obj n).Additive := (cP.functor.isRightExactBilinear.2 n).1
  have hq : IsZero (c ⊗ q) := ((cP.functor.functor.flip.obj n).map_isZero (h m)).of_iso
    (Functor.LeftLinear.μₗIso (cP.functor.functor.flip.obj n) c m)
  exact ((IsZero.of_epi (c ◁ π) hq)).of_iso (ρ_ c).symm

/-- If `N ⊠_C M` is `D`, then only the zero object of `D` acts as zero on `M`. -/
theorem isZero_of_actionRight (cQ : Composite N M (regular D)) {d : D.carrier}
    (h : ∀ m : M.carrier, IsZero (m ⊙ᵣ d)) : IsZero d := by
  obtain ⟨n, m, π₀, hπ⟩ := cQ.isRelativeDeligneProduct.exists_epi C.rigid
    N.rightAction_bilinear M.leftAction_bilinear (𝟙_ D.carrier)
  let q : D.carrier := (cQ.functor.functor.obj n).obj m
  let π : q ⟶ 𝟙_ D.carrier := π₀
  have : Epi π := hπ
  obtain ⟨_, _, _⟩ := D.tensor_bilinear.2 d
  have : Epi (π ▷ d) := inferInstanceAs (Epi (((curriedTensor D.carrier).flip.obj d).map π))
  have : (cQ.functor.functor.obj n).Additive := (cQ.functor.isRightExactBilinear.1 n).1
  have hq : IsZero (q ⊗ d) := ((cQ.functor.functor.obj n).map_isZero (h m)).of_iso
    (Functor.RightLinear.μᵣIso (cQ.functor.functor.obj n) m d)
  exact ((IsZero.of_epi (π ▷ d) hq)).of_iso (λ_ d).symm

end General

section Pairs

variable (k : Type w) [Field k]

/-- The product over the pairs of vector spaces of the vector spaces with themselves, with the
action through the first entry of a pair, is the vector spaces. -/
theorem nonempty_composite_prodFst :
    Nonempty (Composite (commBimod k k (k × k) (ProdFst k)) (commBimod k (k × k) k (ProdFst k))
      (regular (commAlg k k))) := by
  have c : Composite (commBimod k k (k × k) (ProdFst k)) (commBimod k (k × k) k (ProdFst k))
      (commBimod k k k k) :=
    commComposite k (prodFstTensorEquiv k) (fun _ => mul_one _) fun _ => one_mul _
  exact ⟨c.postcomp (toRegular k k) inferInstance⟩

/-- The second line `ProdSnd k`, as a pair of vector spaces. -/
def secondLine : FGModuleCat.{w} (k × k) :=
  have : Module.Finite (k × k) (ProdSnd k) := Module.Finite.of_restrictScalars_finite k _ _
  FGModuleCat.of (k × k) (ProdSnd k)

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule

/-- The second line acts as zero through the first entry of a pair. -/
theorem isZero_actObj_secondLine (m : FGModuleCat.{w} (ProdFst k)) :
    IsZero (actObj (k × k) m (secondLine k)) := by
  refine (IsZero.iff_id_eq_zero _).2 (actObj_hom_ext (k × k) fun x (y : ProdSnd k) => ?_)
  have hx : ((1, 0) : k × k) • x = x := one_smul (ProdFst k) x
  have hy : ((1, 0) : k × k) • y = 0 := (smul_prodSnd _ y).trans (zero_mul _)
  have h : x ⊗ₜ[k × k] y = 0 := by
    rw [← hx, TensorProduct.smul_tmul, hy, TensorProduct.tmul_zero]
  exact h

/-- The second line is not zero. -/
theorem not_isZero_secondLine : ¬ IsZero (secondLine k) := fun h =>
  one_ne_zero (α := ProdSnd k) (congrArg (fun f => f.hom.hom (1 : ProdSnd k))
    ((IsZero.iff_id_eq_zero _).1 h))

end Pairs

end Published5.OneSidedInverse

end
