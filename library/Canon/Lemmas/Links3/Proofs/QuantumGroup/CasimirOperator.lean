import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.SharedLemmasB.Proofs.CartanFiniteType
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepTensor
import Canon.Lemmas.Links3.QuantumGroup.CasimirOperatorLemmas
import Canon.Lemmas.Links3.QuantumGroup.ReductiveInvariantForm
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.HighestVectors
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory

/-!
# The Casimir operator and the Casimir tensor on weight representations

The proofs characterise the Casimir operator of a form `B` on the weights, which must be symmetric,
nondegenerate and invariant, by its commutation with the generators and its values on highest weight
vectors.  The official Casimir operator belongs to an invariant form on the Lie algebra of a
reductive group and is the sum of the products of dual bases.  For the reductive group with the same
simple roots and coroots both are the same: every form `B` comes from an invariant form on the Lie
algebra, and the two operators of these forms agree.

## Main definitions

* `Published3.Links.CasimirOperator.reductiveRep`: the representation of the reductive group.
* `Published3.Links.CasimirOperator.InducesForm`: the form on the weights of a form on the Lie
  algebra.

## Main results

* `Published3.Links.CasimirOperator.exists_reductiveDatum`: the reductive group.
* `Published3.Links.CasimirOperator.isCasimirOperator_iff`: the Casimir operators.
* `Published3.Links.CasimirOperator.isCasimirTensorAction_iff`: the actions of the Casimir tensor.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace Published3.Links.CasimirOperator

open RootDatum WeightRep Published3.QuantumGroup _root_.QuantumGroup

variable {I : Type*} [Fintype I] {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}

omit [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X] in
/-- The sum of the positive roots does not depend on the symmetrizers. -/
theorem twoRho_eq_of_cartan_eq {C C' : CartanDatum I} (h : C.cartan = C'.cartan) :
    C.twoRho = C'.twoRho := by
  obtain ⟨a, d, _, _, _, _⟩ := C
  obtain ⟨a', d', _, _, _, _⟩ := C'
  obtain rfl : a = a' := h
  rfl

/-- A root datum of finite type in a lattice belongs to a reductive group. -/
theorem exists_reductiveDatum (R : Canon.RootDatum D X) (hD : D.IsFiniteType) :
    ∃ G : ReductiveDatum I X, G.root = R.root ∧ G.coroot = coroot R := by
  obtain ⟨C, hC, hf, hn⟩ := FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.exists_isNormalized
    ((FurtherNotions.isFiniteType_toOther_iff (cartanDatum D)).1 hD)
  exact ⟨⟨C, hf, hn, R.root, coroot R, fun i j => (coroot_root R i j).trans
    (congrFun₂ hC i j).symm⟩, rfl, rfl⟩

variable {G : ReductiveDatum I X} (hr : G.root = R.root) (hc : G.coroot = coroot R)
include hr hc

/-- The Cartan matrix of the reductive group. -/
theorem cartan_eq : G.cartan.cartan = (cartanDatum D).cartan :=
  funext₂ fun i j => by rw [← G.coroot_root, hr, hc, coroot_root]

/-- A root datum of a reductive group is of finite type. -/
theorem isFiniteType : D.IsFiniteType :=
  (FurtherNotions.isFiniteType_toOther_iff (cartanDatum D)).2
    (FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.of_cartan_eq G.isFiniteType
      (cartan_eq hr hc).symm)

variable {S : Type u} [CommRing S]

/-- A weight representation of the proofs at the parameter one as a representation of the reductive
group: the symmetrizers of the Cartan matrix do not matter. -/
def reductiveRep (V : Canon.WeightRepresentation R (1 : Sˣ)) : WeightRep G.coroot_root S 1 where
  V := V.space
  weight := V.weightSpace
  iSupIndep_weight := V.weightSpace_indep
  iSup_weight := V.iSup_weightSpace
  E := V.E
  F := V.F
  E_mem i x v hv := by rw [hr]; exact V.E_mem i x v hv
  F_mem i x v hv := by rw [hr]; exact V.F_mem i x v hv
  lie_self i x v hv := by
    have h := (ofCanon V).lie_self i x v hv
    rw [one_pow] at h ⊢
    rwa [hc]
  lie_of_ne := V.E_F_ne
  serre_E i j h := by
    have h' := (ofCanon V).serre_E i j h
    rw [one_pow, CartanDatum.serreExp] at h' ⊢
    rwa [cartan_eq hr hc]
  serre_F i j h := by
    have h' := (ofCanon V).serre_F i j h
    rw [one_pow, CartanDatum.serreExp] at h' ⊢
    rwa [cartan_eq hr hc]

omit hr hc in
/-- The form `κ` on the Lie algebra induces the form `B` on the weights: every weight `x` has a
member `w x` of the Cartan subalgebra with `κ (w x, h_μ) = ⟨μ, x⟩`, and `B (x, y)` is
`κ (w x, w y)`. -/
def InducesForm {k : Type*} [Field k] [CharZero k] (κ : LinearMap.BilinForm k (G.lieAlgebra k))
    (B : X →ₗ[ℤ] X →ₗ[ℤ] k) : Prop :=
  ∃ w : X →+ G.lieAlgebra k,
    (∀ x, w x ∈ Submodule.span k (Set.range (ReductiveDatum.lieAlgebra.h G k))) ∧
      (∀ (x : X) (μ : X →+ ℤ), κ (w x) (ReductiveDatum.lieAlgebra.h G k μ) = (μ x : k)) ∧
        ∀ x y, B x y = κ (w x) (w y)

variable {k : Type u} [Field k] [CharZero k] {B : X →ₗ[ℤ] X →ₗ[ℤ] k}
  {κ : LinearMap.BilinForm k (G.lieAlgebra k)}

omit [CharZero k] in
/-- The values `(μ, μ + 2ρ)` agree. -/
theorem casimirValue_eq [Algebra k S] {B' : X →+ X →+ S}
    (hB : ∀ x y, B' x y = algebraMap k S (B x y)) (x : X) :
    casimirValue G.cartan G.root B' x =
      algebraMap k S (Canon.WeightRepresentation.casimirValue B R x) := by
  have hD := isFiniteType hr hc
  have h : G.cartan.twoRho = D.twoRho := by
    refine (twoRho_eq_of_cartan_eq (cartan_eq hr hc)).trans ((cartanDatum D).twoRho_toOther
      ((FurtherNotions.isFiniteType_toOther_iff _).1 hD)).symm
  have h1 : ∑ᶠ β ∈ D.positiveRoots, B x (R.rootHom β) = B x (R.rootHom D.twoRho) :=
    ((B x ∘ₗ R.rootHom).toAddMonoidHom.map_finsum_mem _ hD.finite_positiveRoots).symm
  rw [casimirValue, h, hB, Canon.WeightRepresentation.casimirValue, h1, map_add, hr]
  rfl

/-- **The Casimir operator.** If an invariant form `κ` on the Lie algebra induces the form `B` on
the weights, the Casimir operators of `B` in the proofs are the official ones of `κ`. -/
theorem isCasimirOperator_iff (hκ : InducesForm κ B) (hs : κ.IsSymm) (hn : κ.Nondegenerate)
    (hi : κ.lieInvariant (G.lieAlgebra k)) {V : Canon.WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    {T : Module.End (PowerSeries k) V.space} :
    Canon.WeightRepresentation.IsCasimirOperator B V T ↔
      IsCasimirOperator κ (reductiveRep hr hc V) T := by
  classical
  obtain ⟨w, hw, hwμ, hB⟩ := hκ
  let B' : X →+ X →+ PowerSeries k := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => algebraMap k (PowerSeries k) (B x y)) fun y z => by rw [map_add, map_add])
    fun x y => AddMonoidHom.ext fun z => by simp
  have hT₀ (T : Module.End (PowerSeries k) V.space)
      (hT : IsCasimirOperator κ (reductiveRep hr hc V) T) :
      (∀ i, T * V.E i = V.E i * T) ∧ (∀ i, T * V.F i = V.F i * T) ∧
        (∀ x, ∀ v ∈ V.weightSpace x, T v ∈ V.weightSpace x) ∧
        ∀ x, ∀ v ∈ V.weightSpace x, (∀ i, V.E i v = 0) → T v = algebraMap k (PowerSeries k)
          (Canon.WeightRepresentation.casimirValue B R x) • v :=
    ⟨hT.mul_E, hT.mul_F, fun x v hv => hT.mem_weight hv, fun x v hv h0 =>
      (hT.apply_highest hw hwμ (B := B')
        (fun x y => congrArg (algebraMap k (PowerSeries k)) (hB x y)) hv h0).trans
        (congrArg (· • v) (casimirValue_eq hr hc (fun _ _ => rfl) x))⟩
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, hu⟩
    obtain ⟨h1, h2, h3, h4⟩ := hT₀ _ ⟨hs, hn, hi, rfl⟩
    rw [← hu _ h1 h2 h3 h4]
    exact ⟨hs, hn, hi, rfl⟩
  · intro hT
    obtain ⟨h1, h2, h3, h4⟩ := hT₀ T hT
    have hD := isFiniteType hr hc
    refine ⟨hD, fun x y => by rw [hB, hB, hs.eq],
      ReductiveLie.liftBaseChange_form_injective hs hw hwμ hB, fun i x y => ?_, h1, h2, h3, h4,
      fun T' h1' h2' h3' h4' => sub_eq_zero.1 (V.eq_zero_of_highest hD _ (fun i => ?_) (fun i => ?_)
        fun x v hv h0 => ?_)⟩
    · have h5 (z : X) : R.reflection i z = z - G.coroot i z • G.root i := by
        rw [hr, hc]
        rfl
      rw [h5, h5, hB, hB, ReductiveLie.form_weightVector_reflection hi hs hw hwμ hn]
    · rw [sub_mul, mul_sub, h1, h1']
    · rw [sub_mul, mul_sub, h2, h2']
    · rw [LinearMap.sub_apply, h4 x v hv h0, h4' x v hv h0, sub_self]

omit hr hc in
/-- Weight representations on the same module with the same weight spaces and operators have the
same Casimir operators. -/
theorem isCasimirOperator_mk [Algebra k S] {M : Type u} [AddCommGroup M] [Module S M]
    {w w' : X → Submodule S M} {E E' F F' : I → Module.End S M} (hw : w = w') (hE : E = E')
    (hF : F = F') {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈'} {T : Module.End S M} :
    IsCasimirOperator κ (⟨M, w, h₁, h₂, E, F, h₃, h₄, h₅, h₆, h₇, h₈⟩ :
        WeightRep G.coroot_root S 1) T ↔
      IsCasimirOperator κ (⟨M, w', h₁', h₂', E', F', h₃', h₄', h₅', h₆', h₇', h₈'⟩ :
        WeightRep G.coroot_root S 1) T := by
  subst hw hE hF
  rfl

/-- The Casimir operators of the tensor product of the proofs are those of the official tensor
product. -/
theorem isCasimirOperator_tensor_iff [Algebra k S] (V W : Canon.WeightRepresentation R (1 : Sˣ))
    {T : Module.End S (V.space ⊗[S] W.space)} :
    IsCasimirOperator κ (reductiveRep hr hc (V.tensor W)) T ↔ IsCasimirOperator κ
      (WeightRep.tensorObj (reductiveRep hr hc V) (reductiveRep hr hc W)) T :=
  isCasimirOperator_mk (tensorWeightSpace_eq V W)
    (funext fun i => (tensorE_ofCanon V W i).symm.trans <|
      ((ofCanon V).tensorE_eq (ofCanon W) i).trans
        ((reductiveRep hr hc V).tensorE_eq (reductiveRep hr hc W) i).symm)
    (funext fun i => (tensorF_ofCanon V W i).symm.trans <|
      ((ofCanon V).tensorF_eq (ofCanon W) i).trans
        ((reductiveRep hr hc V).tensorF_eq (reductiveRep hr hc W) i).symm)

/-- **The action of the Casimir tensor.** If an invariant form `κ` on the Lie algebra induces the
form `B` on the weights, the only action of the Casimir tensor of `B` in the proofs is that of the
official Casimir tensor of `κ`. -/
theorem isCasimirTensorAction_iff (hκ : InducesForm κ B) (hs : κ.IsSymm) (hn : κ.Nondegenerate)
    (hi : κ.lieInvariant (G.lieAlgebra k))
    {V W : Canon.WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    {T : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)} :
    Canon.WeightRepresentation.IsCasimirTensorAction B V W T ↔
      T = TensorProduct.homTensorHomMap (RingHom.id (PowerSeries k)) V.space W.space V.space W.space
        (TensorProduct.map ((reductiveRep hr hc V).lieAction k) ((reductiveRep hr hc W).lieAction k)
          (LieAlgebra.casimirTensor κ)) := by
  have hV : IsCasimirOperator κ (reductiveRep hr hc V) _ := ⟨hs, hn, hi, rfl⟩
  have hW : IsCasimirOperator κ (reductiveRep hr hc W) _ := ⟨hs, hn, hi, rfl⟩
  constructor
  · rintro ⟨A, A', U, hA, hA', hU, rfl⟩
    rw [isCasimirOperator_iff hr hc hκ hs hn hi] at hA hA' hU
    exact (eq_casimirTensor_iff hA hA').2 ((isCasimirOperator_tensor_iff hr hc V W).1 hU)
  · intro hT
    exact ⟨_, _, _, (isCasimirOperator_iff hr hc hκ hs hn hi).2 hV,
      (isCasimirOperator_iff hr hc hκ hs hn hi).2 hW, (isCasimirOperator_iff hr hc hκ hs hn hi).2
        ((isCasimirOperator_tensor_iff hr hc V W).2 ((eq_casimirTensor_iff hV hW).1 hT)), rfl⟩

/-- **The forms of the proofs**: an invariant form on the Lie algebra induces each of them. -/
theorem exists_inducesForm (hs : ∀ x y, B x y = B y x)
    (hn : Function.Injective (B.liftBaseChange k))
    (hi : ∀ i x y, B (R.reflection i x) (R.reflection i y) = B x y) :
    ∃ κ : LinearMap.BilinForm k (G.lieAlgebra k), κ.IsSymm ∧ κ.Nondegenerate ∧
      κ.lieInvariant (G.lieAlgebra k) ∧ InducesForm κ B := by
  obtain ⟨κ, h1, h2, h3, w, hw, hwμ, hB⟩ := ReductiveLie.exists_invariantForm (G := G) hs hn
    fun i x y => by rw [hr, hc]; exact hi i x y
  exact ⟨κ, h1, h3, h2, w, hw, hwμ, fun x y => (hB x y).symm⟩

/-- The Casimir operators of `B` in the proofs are the official ones of the invariant forms on the
Lie algebra that induce `B`. -/
theorem isCasimirOperator_iff_exists {V : Canon.WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    {T : Module.End (PowerSeries k) V.space} :
    Canon.WeightRepresentation.IsCasimirOperator B V T ↔
      ∃ κ : LinearMap.BilinForm k (G.lieAlgebra k), InducesForm κ B ∧
        IsCasimirOperator κ (reductiveRep hr hc V) T := by
  constructor
  · intro hT
    obtain ⟨κ, h1, h2, h3, h4⟩ := exists_inducesForm hr hc hT.2.1 hT.2.2.1 hT.2.2.2.1
    exact ⟨κ, h4, (isCasimirOperator_iff hr hc h4 h1 h2 h3).1 hT⟩
  · rintro ⟨κ, hκ, hT⟩
    exact (isCasimirOperator_iff hr hc hκ hT.isSymm hT.nondegenerate hT.lieInvariant).2 hT

/-- The actions of the Casimir tensor of `B` in the proofs are those of the official Casimir tensors
of the nondegenerate invariant symmetric forms on the Lie algebra that induce `B`. -/
theorem isCasimirTensorAction_iff_exists
    {V W : Canon.WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    {T : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)} :
    Canon.WeightRepresentation.IsCasimirTensorAction B V W T ↔
      ∃ κ : LinearMap.BilinForm k (G.lieAlgebra k), κ.IsSymm ∧ κ.Nondegenerate ∧
        κ.lieInvariant (G.lieAlgebra k) ∧ InducesForm κ B ∧
        T = TensorProduct.homTensorHomMap (RingHom.id (PowerSeries k)) V.space W.space V.space
          W.space (TensorProduct.map ((reductiveRep hr hc V).lieAction k)
            ((reductiveRep hr hc W).lieAction k) (LieAlgebra.casimirTensor κ)) := by
  constructor
  · intro hT
    obtain ⟨_, _, _, hA, -⟩ := id hT
    obtain ⟨κ, h1, h2, h3, h4⟩ := exists_inducesForm hr hc hA.2.1 hA.2.2.1 hA.2.2.2.1
    exact ⟨κ, h1, h2, h3, h4, (isCasimirTensorAction_iff hr hc h4 h1 h2 h3).1 hT⟩
  · rintro ⟨κ, h1, h2, h3, h4, hT⟩
    exact (isCasimirTensorAction_iff hr hc h4 h1 h2 h3).2 hT

end Published3.Links.CasimirOperator
