/-
The quantum invariants of links are the values of their diagrams.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.ColourEvaluation
import Canon.Lemmas.Links3.Proofs.Tangle.Evaluation
import Canon.Lemmas.Links3.Proofs.Tangle.SelfWrithe
import Canon.Lemmas.Links3.QuantumInvariant.EnhancedAgreement
import Canon.Lemmas.QuantumInvariant.DiagramValue.ModuleSum
import Canon.Lemmas.QuantumInvariant.DiagramValue.StateSum
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Published3.Tangle.ColourEvaluation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.ColouredTrace
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# Quantum invariants and diagrams of links

The quantum invariants of knots and of links with coloured components are defined through closed
braids.  They are the values of all diagrams: each crossing of a diagram stands for the R-matrix,
followed by the exchange of the two factors, and each turning point for a duality map of a module.

## Main results

* `QuantumInvariant.eval_eq_ribbonTrace`: the value of a diagram as the trace of a braid.
* `QuantumInvariant.isLinkValue_iff_eq_linkValue`: the invariant of a framed link.
* `QuantumInvariant.isKnotValue_iff_eq_linkValue`: the invariant of a knot.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory TensorCat ReshetikhinTuraev
open Canon (SlicedTangle BraidWord catTrace)
open Canon.SlicedTangle (NoCoupon noCouponMap)
open Canon.BraidGroup (ofWord IsLabelledClosure)
open Canon.BraidLine Canon.CableFormula Canon.BraidWord Canon.SlicedTangle
open Published3.Links (CouponName slicedTangleEquiv)
open scoped Manifold

namespace QuantumInvariant

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Canon.RibbonCategory C]

/-- **The value of a link diagram is the trace of a braid.**  Let the framed link `F` be the closure
of the word `w`, its strands numbered by the components, and let the objects `Y i` on the components
be parts of one object `M`.  The value of every diagram of `F` is the trace of the braid of `w`,
drawn from the other side and read backwards, on the tensor power of `M`, after the projections of
the factors to the objects of their components. -/
theorem eval_eq_ribbonTrace (θ : 𝟭 C ≅ 𝟭 C)
    (htr : ∀ {X : C} (f : X ⟶ X), catTrace f = ribbonTrace θ f)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) {F : Canon.SpatialFramedLink}
    {g : Fin n → Fin F.numComponents} (hg : IsLabelledClosure (ofWord w) F g)
    (Y : Fin F.numComponents → C) (M : C) (ι : ∀ i, Y i ⟶ M) (π : ∀ i, M ⟶ Y i)
    (hιπ : ∀ i, ι i ≫ π i = 𝟙 (Y i))
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) :
    d.eval Y (noCouponMap Y) = ribbonTrace θ
      (braidClosureValue.tensorPowMap n (fun j => π (g j.rev) ≫ ι (g j.rev)) ≫
        (BraidRep.rep M n (Braid.BraidGroup.mk n
          (FreeGroup.mk (w.map fun x => (x.1.rev, x.2)).reverse))).hom) := by
  rcases n with _ | n
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    have hF : IsEmpty (Fin F.numComponents) := ⟨fun i => (hg.surjective i).choose.elim0⟩
    obtain ⟨_ | ⟨⟨_, a, _⟩, _⟩, _⟩ := d
    · rw [← htr]
      have h1 : FreeGroup.mk ([] : List (Fin (0 - 1) × Bool)) = 1 := rfl
      rw [List.map_nil, List.reverse_nil, h1, map_one, map_one]
      refine Eq.symm ?_
      show catTrace (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
      rw [Category.comp_id]
      exact (Canon.catTrace_id _).trans Canon.catDim_unit
    · cases a with
      | coupon a => exact a.elim
      | crossing a | cup a | cap a => exact hF.elim a.1
  obtain ⟨u, hu, hc, hd₀⟩ := hg.exists_isNumberedDiagram
  refine (eval_eq_of_equivalent (respectsCouponMoves_noCoupon Y) (hd.equivalent hd₀)).trans
    ((eval_closeUp_cutClosure _ _ _ hc).trans ?_)
  rw [htr, ribbonTrace_act_upEnds θ Y M ι π hιπ _ _ ((top_natLetters _ _).trans (congrArg _ hc))]
  obtain ⟨ψ, hψ⟩ := exists_turnedRep M n
  refine congrArg (fun z : Aut (BraidRep.tensorPow M (n + 1)) => ribbonTrace θ (_ ≫ z.hom))
    (MulOpposite.op_injective ((hψ u).symm.trans ((congrArg ψ hu).trans (hψ w))))

end Ribbon

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

open QuantumGroup QuantumGroup.RestrictedUq

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact C.IsFiniteType]
  {k : Type u} [Field k] [Algebra ℚ k] {s : kˣ}
  [BraidedCategory (typeOne C (s ^ C.index)).FullSubcategory]
  {θ : 𝟭 (typeOne C (s ^ C.index)).FullSubcategory ≅ 𝟭 (typeOne C (s ^ C.index)).FullSubcategory}
  (hθ : IsRibbon θ) (hs : ¬ IsOfFinOrder s) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
  (hβ : ∀ X Y : (typeOne C (s ^ C.index)).FullSubcategory,
    (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀)
  (hθ' : ∀ X : (typeOne C (s ^ C.index)).FullSubcategory,
    (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w₀)
  {G : Canon.SpatialFramedLink}
  {T : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
  (hT : T.IsNumberedDiagram)

include hθ hs hw₀ hβ hθ' hT

/-- **The quantum invariant of a coloured link is the value of every diagram.**  Let the modules of
type 1 of a quantum group be a ribbon category in which the braiding is the R-matrix, followed by
the exchange of the factors, as in `QuantumGroup.RestrictedUq.isRibbon_pivotalTwist`.  Let `T` be a
diagram of the framed link `L`, and let `V i` be an irreducible module with a highest weight vector
of weight `wt i`.  The quantum invariant of `L` with the colours `wt` is the value of `T` with the
module `V i` on the component `i`. -/
theorem isLinkValue_iff_eq_linkValue {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {a : Fin m ≃ Fin G.numComponents} (hG : HandleCalculus.SpatialModel L G a) {wt : Fin m → I → ℤ}
    (V : Fin m → (typeOne C (s ^ C.index)).FullSubcategory)
    (hV : ∀ i, (∃ v : (V i).obj.V, v ≠ 0 ∧ v ∈ weightSpace (V i).obj.ρ (wt i) ∧
      ∀ j, (V i).obj.ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j 1) v = 0) ∧
        ∀ p : Submodule k (V i).obj.V, (∀ x, ∀ y ∈ p, (V i).obj.ρ x y ∈ p) → p = ⊥ ∨ p = ⊤)
    (x : k) :
    IsLinkValue C s L wt x ↔
      x = endScalar k ((slicedTangleEquiv T).linkValue θ fun i => V (a.symm i)) := by
  classical
  let _ := toOtherRibbonCategory θ hθ
  have hC : C.IsFiniteType := Fact.out
  have hq := pow_index_pow_ne_one C s hC hs
  have hn : ∀ i, NeZero (Module.finrank k (V i).obj.V) := fun i => by
    obtain ⟨⟨v, hv, -⟩, -⟩ := hV i
    have : Nontrivial (V i).obj.V := ⟨v, 0, hv⟩
    exact ⟨Module.finrank_pos.ne'⟩
  obtain ⟨M, N, B, col, f, g, hsum, hcol, hfg, hdiag⟩ := exists_isHighestWeightSum_cover hC hq V wt
    (fun i => Module.finBasis k (V i).obj.V) fun i => by
      obtain ⟨⟨v, hv0, hv, hE⟩, hirr⟩ := hV i
      exact isHighestWeightSum_uqMatrix _ hq hv0 hv hE hirr
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨L₀, v, hv, l, hL₀, hl, hel, hnum⟩ := hw.exists_isLabelledClosure
  let G₀ : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have hG₀ : HandleCalculus.SpatialModel L G₀ (Equiv.refl (Fin m)) := by
    refine ⟨?_, fun i => (hnum i).symm⟩
    rw [show Knot.Link.ofPeriodOne G₀.toLink (Equiv.refl (Fin m)) = L₀ from
      Knot.Link.ofPeriodOne_toPeriodOne L₀]
    exact hL₀
  let E : Fin m ≃ Component w := Equiv.ofBijective e hw.bijective
  have hE : ∀ p, E.symm (Component.mk w p) = l p := fun p => E.symm_apply_eq.2 (hel p).symm
  have key := eval_eq_ribbonTrace θ (fun _ => rfl) w (hl.of_isIsotopicVia (hG₀.isIsotopicVia hG))
    (fun i => V (a.symm i)) M (fun i => f _) (fun i => g _) (fun i => hfg _) hT
  have h := ribbonTrace_tensorPowMap_rep B (fun _ h => h) hw₀ hβ hθ' hq hsum w (wt ∘ E.symm)
    (fun j => g (a.symm (a (l j.rev))) ≫ f _) fun j => by
      rw [hdiag, Function.comp_apply, hE, a.symm_apply_apply]
  have h1 : 𝟙 (𝟙_ (typeOne C (s ^ C.index)).FullSubcategory) ≠ 0 := fun h =>
    one_ne_zero (LinearMap.congr_fun (congrArg (fun f => f.hom.1) h) (1 : k))
  have hT' : (slicedTangleEquiv T).linkValue θ (fun i => V (a.symm i)) =
      T.eval (fun i => V (a.symm i)) (noCouponMap fun i => V (a.symm i)) := by
    refine Eq.symm ((Published3.Links.Evaluation.eval_eq _ _ T).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans ?_)))
    exact congrArg (fun G => (slicedTangleEquiv T).evaluation θ _ G) (Subsingleton.elim _ _)
  have hval : IsLinkValue C s L wt
      (endScalar k ((slicedTangleEquiv T).linkValue θ fun i => V (a.symm i))) := by
    refine ⟨hs, n, w, e, hw, N, _, col, hsum, hcol, w₀, hw₀, ?_⟩
    rw [hT', key]
    refine (congrArg _ h).trans ((endScalar_smul_id k h1 _).trans (congrArg _ ?_))
    funext c μ
    exact if_congr ⟨fun h => ⟨E.symm c, E.apply_symm_apply c, h⟩, by
      rintro ⟨i, rfl, rfl⟩
      exact congrArg wt (E.symm_apply_apply i)⟩ rfl rfl
  exact ⟨fun hx => hx.unique hval, fun h => h ▸ hval⟩

/-- **The quantum invariant of a knot is the value of every diagram, deframed**:
`θ(κ) = q ^ (-c w / 2) θ^{fr}(T)`.  Let the modules of type 1 of a quantum group be a ribbon
category in which the braiding is the R-matrix, followed by the exchange of the factors.  Let `T` be
a diagram of the knot `κ`, of writhe `w`, and let `V` be an irreducible module with a highest weight
vector of weight `wt`.  The quantum invariant of `κ` is the value of `T`, with the module `V` on the
strand, times `q ^ (-c w / 2)`, where `c` is the quadratic Casimir number of `V`. -/
theorem isKnotValue_iff_eq_linkValue {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {a : Fin 1 ≃ Fin G.numComponents} (hκ : κ.IsotopicB (Knot.Link.ofPeriodOne G.toLink a))
    {wt : I → ℤ} (V : (typeOne C (s ^ C.index)).FullSubcategory)
    (hV : (∃ v : V.obj.V, v ≠ 0 ∧ v ∈ weightSpace V.obj.ρ wt ∧
      ∀ j, V.obj.ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j 1) v = 0) ∧
        ∀ p : Submodule k V.obj.V, (∀ x, ∀ y ∈ p, V.obj.ρ x y ∈ p) → p = ⊥ ∨ p = ⊤)
    (x : k) :
    IsKnotValue C s wt κ x ↔ x = IsKnotValue.deframe C s wt (slicedTangleEquiv T).writhe
      (endScalar k ((slicedTangleEquiv T).linkValue θ fun _ => V)) := by
  have hw : (slicedTangleEquiv T).writhe = G.framingNumber (a 0) := by
    have : Subsingleton (Fin G.numComponents) := a.symm.subsingleton
    rw [← hT.selfWrithe_eq, ← Published3.Links.selfWrithe_slicedTangleEquiv]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    obtain ⟨_, _ | _ | _ | ⟨b, c, o⟩, _⟩ := l
    · rfl
    · rfl
    · rfl
    · exact (if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
  have h := (isLinkValue_iff_eq_linkValue hθ hs hw₀ hβ hθ' hT (L := ⟨κ.toSphere,
    fun _ => G.framingNumber (a 0)⟩) (a := a) ⟨hκ.toSphere, fun i => by rw [Subsingleton.elim i 0]⟩
    (fun _ => V) (fun _ => hV) _).2 rfl
  have key : IsKnotValue C s wt κ _ := ⟨_, _, .refl _, h, rfl⟩
  rw [hw]
  exact ⟨fun hx => hx.unique C s wt key, fun hx => hx ▸ key⟩

end QuantumInvariant

end
