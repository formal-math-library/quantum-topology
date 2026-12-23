import Canon.Topology.ThreeManifold.ReshetikhinTuraev.FramingConstants
import Canon.Models.ToricCodeDatum

noncomputable section

open CategoryTheory MonoidalCategory Limits RibbonCategory
open PointedFusion PointedFusion.GMat
open scoped PointedFusion.HMat PointedFusion.GMat

namespace GMatGaussModel

section GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}

omit [Fintype A] in
/-- The quantum trace of the twist of a simple object of degree `g` is `σ(g, g)`.

See more: Müger, From subfactors to categories and topology II, §1 (pdf p. 2), where the twist
is given on the simple object of degree `g`. -/
theorem qtrace_twist_hom (Y : GMat σ) [Simple Y] (y : Y.X.ι) :
    qtrace (BalancedCategory.twist Y).hom = bc σ (Y.deg y) (Y.deg y) := by
  rw [qtrace_eq, twist_hom_val,
    Fintype.sum_eq_single y (fun a ha => absurd (label_unique Y y a) ha)]
  simp [HMat.wperm]

omit [Fintype A] in
/-- The quantum trace of the inverse twist of a simple object of degree `g` is `σ(g, g)`.

See more: Müger, From subfactors to categories and topology II, §1 (pdf p. 2), where the twist
is given on the simple object of degree `g`. -/
theorem qtrace_twist_inv (Y : GMat σ) [Simple Y] (y : Y.X.ι) :
    qtrace (BalancedCategory.twist Y).inv = bc σ (Y.deg y) (Y.deg y) := by
  rw [qtrace_eq, show (BalancedCategory.twist Y).inv.1 =
      HMat.wperm id (fun a => bc σ (Y.deg a) (Y.deg a)) from rfl,
    Fintype.sum_eq_single y (fun a ha => absurd (label_unique Y y a) ha)]
  simp [HMat.wperm]

/-- On `GMat σ`, the Gauss sum `Σ_i d_i tr(θ_i)` is `Σ_g σ(g, g)`.

See more: Müger, From subfactors to categories and topology II, §1 (pdf p. 2). -/
theorem gaussPlus_gMat :
    (∑ᶠ i : SimpleClass (GMat σ),
      qdim ℂ i.1.out * qtrace (BalancedCategory.twist i.1.out).hom) = ∑ g : A, bc σ g g := by
  rw [← finsum_comp_equiv classEquiv, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (classEquiv (σ := σ) g).2
  rw [qdim_simple, qtrace_twist_hom _ (Classical.choice (nonempty_label _))]
  have h : ((classEquiv (σ := σ) g).1.out).deg (Classical.choice (nonempty_label _)) = g :=
    cdeg_cls g
  rw [h, one_mul]

/-- On `GMat σ`, the Gauss sum `Σ_i d_i tr(θ_i⁻¹)` is `Σ_g σ(g, g)` (the twist squares to the
identity there).

See more: Müger, From subfactors to categories and topology II, §1 (pdf p. 2). -/
theorem gaussMinus_gMat :
    (∑ᶠ i : SimpleClass (GMat σ),
      qdim ℂ i.1.out * qtrace (BalancedCategory.twist i.1.out).inv) = ∑ g : A, bc σ g g := by
  rw [← finsum_comp_equiv classEquiv, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (classEquiv (σ := σ) g).2
  rw [qdim_simple, qtrace_twist_inv _ (Classical.choice (nonempty_label _))]
  have h : ((classEquiv (σ := σ) g).1.out).deg (Classical.choice (nonempty_label _)) = g :=
    cdeg_cls g
  rw [h, one_mul]

end GMat

/-- `Σ_g σ(g, g) = 1 + 1 + 1 - 1 = 2` for the toric-code bicharacter.

See more: Müger, From subfactors to categories and topology II, §1 (pdf p. 2). -/
theorem toric_twistSum :
    ∑ g : ZMod 2 × ZMod 2, bc ToricCodeDatum.toricSign g g = 2 := by
  simp only [Fintype.sum_prod_type, ToricCodeDatum.sum_zmod2, bc, ToricCodeDatum.toricSign]
  norm_num

/-- The bicharacter `σ(x, y) = (-1)^{xy}` on `ℤ/2`: its model `GMat oddSign` is a ribbon
category that is not modular (every double braiding of simple objects is `1`).
See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.10) (printed p. 77;
pdf p. 78).
-/
def oddSign : SignForm (ZMod 2) where
  b x y := if x = 1 ∧ y = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- `Σ_g σ(g, g) = 1 - 1 = 0` for `oddSign`: the diagonal sum of the bicharacter `oddSign` over
`ZMod 2` vanishes.
See more: Müger, From subfactors to categories and topology II, §1 (pdf p. 2).
-/
theorem oddSign_twistSum : ∑ g : ZMod 2, bc oddSign g g = 0 := by
  simp [ToricCodeDatum.sum_zmod2, bc, oddSign]

/-- The root `X = 2` of the toric code's `Σ_i d_i² = 4`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
-/
def toricRoot : {X : ℂ // X ^ 2 = globalDim ToricCodeDatum.ToricCode} :=
  ⟨2, by rw [globalDim_eq_card, Fintype.card_prod, ZMod.card]; norm_num⟩

/-- The root `X = -2` of the toric code's `Σ_i d_i² = 4`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
-/
def toricNegRoot : {X : ℂ // X ^ 2 = globalDim ToricCodeDatum.ToricCode} :=
  ⟨-2, by rw [globalDim_eq_card, Fintype.card_prod, ZMod.card]; norm_num⟩

/-- The root `X = √2` of `Σ_i d_i² = 2` for the non-modular model over `oddSign`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
-/
def oddRoot : {X : ℂ // X ^ 2 = globalDim (GMat oddSign)} :=
  ⟨(Real.sqrt 2 : ℂ), by
    rw [globalDim_eq_card, ZMod.card, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

end GMatGaussModel
