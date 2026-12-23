/-
The quantum invariants of a link as a sum over the colourings of a sweep of its diagram.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.DiagramValue
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.Value

/-!
# Diagrams of links coloured by modules of a quantum group

A diagram of a link is swept from the bottom, its components being coloured by modules of a quantum
group with bases on which `K_{2ρ}` is diagonal.  The value of the diagram is a sum over the families
of indices on its edges.

## Main results

* `QuantumInvariant.leftEvaluation_tmul`: the second duality is the first one after `K_{2ρ}`.
* `QuantumInvariant.endScalar_linkValue_eq_sum`: the value of the diagram.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat QuantumGroup QuantumGroup.RestrictedUq Finset
open Canon.BeadCalculus.Sweep
open Canon.SlicedTangle (NoCoupon basisVec basisVec_of_mem crossing formTensor noCouponMap)
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open Published3.Links (CouponName slicedTangleEquiv)
open scoped TensorProduct

universe u v

namespace QuantumInvariant

variable {I : Type v} [Fintype I] [DecidableEq I] {D : CartanDatum I} [Fact D.IsFiniteType]
  {k : Type u} [Field k] [Algebra ℚ k] {s : kˣ}
  {Q : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice D) k (s ^ D.index)))}
  [Q.IsMonoidal] [Fact (∀ M, Q M → Q Mᘁ)] [BraidedCategory Q.FullSubcategory]
  {θ : 𝟭 Q.FullSubcategory ≅ 𝟭 Q.FullSubcategory} (hθ : IsRibbon θ) {w₀ : List I}
  (hβ : ∀ X Y : Q.FullSubcategory,
    (β_ X Y).hom.hom.1 = RestrictedUq.braiding D s X.obj.ρ Y.obj.ρ w₀)
  (hθ' : ∀ X : Q.FullSubcategory,
    (θ.hom.app X).hom.1 = RestrictedUq.twist D s X.obj.ρ w₀)

include hβ hθ' in
/-- In the ribbon category of the R-matrix the evaluation of a module with its dual is the
contraction after `K_{2ρ}`. -/
theorem leftEvaluation_tmul (X : Q.FullSubcategory) (x : X.obj.V) (φ : Module.Dual k X.obj.V) :
    letI := toOtherRibbonCategory θ hθ
    (Canon.RibbonCategory.leftEvaluation X).hom.1 (x ⊗ₜ[k] φ) =
      φ (X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice D) k (s ^ D.index) D.twoRho) x) := by
  have e : θ = pivotalTwist Q.FullSubcategory pivotalIso pivotalIso_naturality := by
    refine Iso.ext (NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext ?_)))
    exact (hθ' X).trans (pivotalTwist_hom_app_hom_val D s Q w₀ (fun X => hβ X X) X).symm
  subst e
  let _ := toOtherRibbonCategory _ hθ
  have h := congrArg (fun p : Canon.PivotalCategory Q.FullSubcategory =>
    @Canon.pivotalEvaluation _ _ _ _ p X) (pivotalCategory_toOtherRibbonCategory hθ)
  exact LinearMap.congr_fun (congrArg (fun f : X ⊗ Xᘁ ⟶ 𝟙_ Q.FullSubcategory => f.hom.1)
    ((Canon.pivotalEvaluation_eq_leftEvaluation X).symm.trans h)) (x ⊗ₜ[k] φ)

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} [Fintype C] [DecidableEq C] {P : Picture N C}
  {l r : C → Ev N} {ε : C → Bool} (hl : ∀ c, P.kind (l c) = some (c, ε c))
  (hr : ∀ c, P.kind (r c) = some (c, !ε c))
  (ho : ∀ c, P.leftOver c = (ε c == (P.up (l c) == P.up (r c))))
  {F : Fin n → Q.FullSubcategory} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Fin n → ι → Prop} [∀ i, DecidablePred (p i)]
  {b : ∀ i, Module.Basis {x // p i x} k (F i).obj.V} {g : Fin n → ι → kˣ}
  (hg : ∀ i x, (F i).obj.ρ (RestrictedUq.K (RootDatum.rootLattice D) k (s ^ D.index) D.twoRho)
    (b i x) = (g i x : k) • b i x)
  {U : Fin n → Fin n → Bool → ι → ι → ι → ι → k}
  (hU : ∀ i j o x y y' x' (hx : p i x) (hy : p j y) (hy' : p j y') (hx' : p i x'),
    formTensor ((b j).coord ⟨y', hy'⟩) ((b i).coord ⟨x', hx'⟩)
      ((crossing (F i) (F j) o).hom.1 (b i ⟨x, hx⟩ ⊗ₜ[k] b j ⟨y, hy⟩)) = U i j o x y y' x')

include hθ hβ hθ' hl hr ho hg hU in
/-- **The value of a diagram of a link is a sum over the colourings of its edges.**  The diagram `T`
is swept from the bottom; seen with both strands pointing up, the strand from the left passes the
crossing `c` at the event `l c` and the one from the right at `r c`, and the first one is on top if
`ε c` holds.  The component `i` is coloured by the module `F i` with the basis `b i`, on which
`K_{2ρ}` is diagonal with the values `g i`, and `U` are the coefficients of the braidings and of
their inverses. -/
theorem endScalar_linkValue_eq_sum {T : Canon.SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []}
    (h : Steps P T.slices [] univ univ) :
    endScalar k ((slicedTangleEquiv T).linkValue θ F) =
      ∑ μ : Ev N → ι with (∀ e, p e.1 (μ e)) ∧ ∀ e, P.kind e = none → μ e = μ (predEv e),
        (∏ e with P.kind e = none, ((g e.1 (μ e) ^ (-P.turn e) : kˣ) : k)) *
          ∏ c, P.strandWeight U g l r ε μ c := by
  let _ := toOtherRibbonCategory θ hθ
  have h1 : 𝟙 (𝟙_ Q.FullSubcategory) ≠ 0 := fun h =>
    one_ne_zero (LinearMap.congr_fun (congrArg (fun f => f.hom.1) h) (1 : k))
  have hT : (slicedTangleEquiv T).linkValue θ F = T.eval F (noCouponMap F) := by
    refine Eq.symm ((Published3.Links.Evaluation.eval_eq _ _ T).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans ?_)))
    exact congrArg (fun G => (slicedTangleEquiv T).evaluation θ _ G) (Subsingleton.elim _ _)
  have hs (f : 𝟙_ Q.FullSubcategory ⟶ 𝟙_ Q.FullSubcategory) : endScalar k f = f.hom.1 (1 : k) := by
    have e : f = (f.hom.1 (1 : k) : k) • 𝟙 (𝟙_ Q.FullSubcategory) :=
      ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext_ring (mul_one _).symm))
    rw [e, endScalar_smul_id k h1]
    exact (mul_one _).symm
  rw [hT]
  refine (hs _).trans ?_
  refine h.evalPath_eq_sum (fun i x => ?_) hl hr ho hU
  refine LinearMap.ext fun φ : Module.Dual k (F i).obj.V => ?_
  refine (leftEvaluation_tmul hθ hβ hθ' (F i) (basisVec (b i) x) φ).trans ?_
  have e : (F i).obj.ρ (RestrictedUq.K (RootDatum.rootLattice D) k (s ^ D.index) D.twoRho)
      (basisVec (b i) x) = (g i x : k) • basisVec (b i) x := by
    by_cases hx : p i x
    · rw [basisVec_of_mem _ hx, hg]
    · rw [basisVec, dif_neg hx, map_zero, smul_zero]
  exact (congrArg φ e).trans (map_smul φ _ _)

end QuantumInvariant

end
