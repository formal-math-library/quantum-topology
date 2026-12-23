/-
The crossings and the products of the entries of a ciliated graph, on the coend of the entries.
-/
import Canon.Lemmas.Supplements.FockRosly.TurnedProduct

/-!
# Crossings and products on the coend of the entries

The crossing of the legs of two edges and the product of two entries of one edge are natural in the
representations, so they are defined on the coend of the entries.

## Main definitions

* `Supplements.FockRosly.coendLift Φ`: the map out of the square of the coend of a natural family
  of maps on pairs of entries.
* `Supplements.FockRosly.edgeMul Γ e`: the product of the edge `e`.
* `Supplements.FockRosly.edgeSwap Γ e f`: the crossing of the edge `e` with the edge `f`.

## Main results

* `Supplements.FockRosly.edgeMul_incl`, `Supplements.FockRosly.edgeSwap_incl`: their values on
  the entries.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory.FockRosly

noncomputable section

namespace Supplements.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Coend

variable {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]
  (Φ : ∀ W W' : HadicWeightRep Λ B α, EntryPair W ⊗[ℂ⟦X⟧] EntryPair W' →ₗ[ℂ⟦X⟧] N)

/-- A family of maps on pairs of entries is natural in both representations. -/
def IsPairNatural : Prop :=
  ∀ ⦃W U W' U' : HadicWeightRep Λ B α⦄ (g : W ⟶ U) (g' : W' ⟶ U') (φ : Module.Dual ℂ⟦X⟧ U.M)
    (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ U'.M) (w : W'.M),
    Φ W W' ((LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧]
        (LinearMap.dualMap g'.hom ψ ⊗ₜ[ℂ⟦X⟧] w)) =
      Φ U U' ((φ ⊗ₜ[ℂ⟦X⟧] g.hom v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] g'.hom w))

/-- The map out of the square of the coend of a natural family of maps on pairs of entries. -/
def coendLift : EntryCoend Λ B α ⊗[ℂ⟦X⟧] EntryCoend Λ B α →ₗ[ℂ⟦X⟧] N :=
  TensorProduct.lift (EntryCoend.desc fun W =>
    (EntryCoend.desc fun W' => (TensorProduct.curry (Φ W W')).flip).flip)

variable {Φ}

/-- A natural family of maps on pairs of entries factors through the square of the coend. -/
theorem coendLift_incl (hΦ : IsPairNatural Φ) (W W' : HadicWeightRep Λ B α)
    (z : EntryPair W ⊗[ℂ⟦X⟧] EntryPair W') :
    coendLift Φ (TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W') z) = Φ W W' z := by
  have h (W W' : HadicWeightRep Λ B α) (z' : EntryPair W') :
      EntryCoend.desc (fun W' => (TensorProduct.curry (Φ W W')).flip) (EntryCoend.incl W' z') =
        (TensorProduct.curry (Φ W W')).flip z' :=
    EntryCoend.desc_incl (fun U U' g ψ w => TensorProduct.ext' fun φ v =>
      hΦ (𝟙 W) g φ v ψ w) z'
  have h' (z : EntryPair W) := EntryCoend.desc_incl (Φ := fun W =>
    (EntryCoend.desc fun W' => (TensorProduct.curry (Φ W W')).flip).flip)
    (fun U U' g φ v => EntryCoend.hom_ext fun W' ψ w =>
      (LinearMap.congr_fun (h U W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) _).trans ((hΦ g (𝟙 W') φ v ψ w).trans
        (LinearMap.congr_fun (h U' W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) _).symm)) z
  refine LinearMap.congr_fun (f := coendLift Φ ∘ₗ TensorProduct.map (EntryCoend.incl W)
    (EntryCoend.incl W')) (TensorProduct.ext' fun z z' => ?_) z
  exact (LinearMap.congr_fun (h' z) (EntryCoend.incl W' z')).trans
    (LinearMap.congr_fun (h W W' z') z)

/-- Maps out of the square of the coend are equal when they agree on all pairs of entries. -/
theorem coendPair_ext {f g : EntryCoend Λ B α ⊗[ℂ⟦X⟧] EntryCoend Λ B α →ₗ[ℂ⟦X⟧] N}
    (h : ∀ (W W' : HadicWeightRep Λ B α) (z : EntryPair W ⊗[ℂ⟦X⟧] EntryPair W'),
      f (TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W') z) =
        g (TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W') z)) : f = g :=
  TensorProduct.ext (EntryCoend.hom_ext fun W φ v => EntryCoend.hom_ext fun W' ψ w =>
    h W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)))

end Coend

variable [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type*} [Finite V] [Finite H]
  {Γ : CiliatedGraph V H} {S : Set H}

variable (Γ) in
/-- The product of two entries of the edge `e` with their legs turned, on the coend of the
entries. -/
def edgeMul (e : H) : EntryCoend Λ B α ⊗[ℂ⟦X⟧] EntryCoend Λ B α →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  coendLift fun W W' => EntryCoend.incl (W ⊗ W') ∘ₗ
    TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ selfBraid Γ e (β_ (dual W) (dual W'))

variable (Γ) in
/-- The crossing of an entry of the edge `e` with one of the edge `f` on its right, on the coend of
the entries. -/
def edgeSwap (e f : H) : EntryCoend Λ B α ⊗[ℂ⟦X⟧] EntryCoend Λ B α →ₗ[ℂ⟦X⟧]
    EntryCoend Λ B α ⊗[ℂ⟦X⟧] EntryCoend Λ B α :=
  coendLift fun W W' => TensorProduct.map (EntryCoend.incl W') (EntryCoend.incl W) ∘ₗ
    edgeExchange Γ e f true true W W'

theorem isPairNatural_edgeMul (e : H) : IsPairNatural fun W W' : HadicWeightRep Λ B α =>
    EntryCoend.incl (W ⊗ W') ∘ₗ TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
      selfBraid Γ e (β_ (dual W) (dual W')) := by
  intro W U W' U' g g' φ v ψ w
  let d : dual U ⟶ dual W := FurtherTheory.dualHom g
  let d' : dual U' ⟶ dual W' := FurtherTheory.dualHom g'
  let b := middleCrossing (moduleCrossing (β_ (dual U) (dual U')))
    (endCrossing Γ (Γ.edgeEnd e false) (Γ.edgeEnd e true) W (dual U')) (forget.obj W')
  let y : ((dual U').M ⊗[ℂ⟦X⟧] (dual U).M) ⊗[ℂ⟦X⟧] (W.M ⊗[ℂ⟦X⟧] W'.M) :=
    b.hom ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (middleCrossing_naturality
    (commutes_braiding d d')
    (commutes_endCrossing (𝟙 W) d' Γ (Γ.edgeEnd e false) (Γ.edgeEnd e true))
      (forget.map (𝟙 W')))) ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (middleCrossing_naturality
    (commutes_braiding (𝟙 (dual U)) (𝟙 (dual U')))
    (commutes_endCrossing g (𝟙 (dual U')) Γ (Γ.edgeEnd e false) (Γ.edgeEnd e true))
      (forget.map g'))) ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  have h₃ : EntryCoend.incl (W ⊗ W') ∘ₗ TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
        TensorProduct.map (TensorProduct.map d'.hom d.hom)
          (TensorProduct.map LinearMap.id LinearMap.id) =
      EntryCoend.incl (U ⊗ U') ∘ₗ TensorProduct.map (tensorForm U' U) LinearMap.id ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id)
          (TensorProduct.map g.hom g'.hom) := by
    refine TensorProduct.ext_fourfold' fun (ψ : Module.Dual ℂ⟦X⟧ U'.M) (φ : Module.Dual ℂ⟦X⟧ U.M)
      v w => ?_
    have h := EntryCoend.isEntryNatural_incl _ _ (g ⊗ₘ g') (tensorForm U' U (ψ ⊗ₜ[ℂ⟦X⟧] φ))
      (v ⊗ₜ[ℂ⟦X⟧] w)
    have hχ : tensorForm W' W (d'.hom ψ ⊗ₜ[ℂ⟦X⟧] d.hom φ) =
        LinearMap.dualMap (g ⊗ₘ g').hom (tensorForm U' U (ψ ⊗ₜ[ℂ⟦X⟧] φ)) :=
      TensorProduct.ext' fun _ _ => rfl
    exact (congrArg (fun χ => EntryCoend.incl (W ⊗ W') (χ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) hχ).trans h
  exact (congrArg (fun u => EntryCoend.incl (W ⊗ W') (TensorProduct.map (tensorForm W' W)
    LinearMap.id u)) h₁).trans ((LinearMap.congr_fun h₃ y).trans
      (congrArg (fun u => EntryCoend.incl (U ⊗ U') (TensorProduct.map (tensorForm U' U)
        LinearMap.id u)) h₂).symm)

theorem isPairNatural_edgeSwap (e f : H) : IsPairNatural fun W W' : HadicWeightRep Λ B α =>
    TensorProduct.map (EntryCoend.incl W') (EntryCoend.incl W) ∘ₗ
      edgeExchange Γ e f true true W W' := by
  intro W U W' U' g g' φ v ψ w
  let d : dual U ⟶ dual W := FurtherTheory.dualHom g
  let d' : dual U' ⟶ dual W' := FurtherTheory.dualHom g'
  have key {X X' Y Y' Z Z' T T' : HadicWeightRep Λ B α} (x : X ⟶ Z) (x' : X' ⟶ Z') (y : Y ⟶ T)
      (y' : Y' ⟶ T') :=
    (commutes_endCrossing x y Γ (Γ.edgeEnd e true) (Γ.edgeEnd f true)).crossPairs
      (commutes_endCrossing x y' Γ (Γ.edgeEnd e true) (Γ.edgeEnd f false))
      (commutes_endCrossing x' y Γ (Γ.edgeEnd e false) (Γ.edgeEnd f true))
      (commutes_endCrossing x' y' Γ (Γ.edgeEnd e false) (Γ.edgeEnd f false))
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (key d (𝟙 W) d' (𝟙 W')))
    ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (key (𝟙 (dual U)) g (𝟙 (dual U')) g'))
    ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  have h₃ : TensorProduct.map (EntryCoend.incl W') (EntryCoend.incl W) ∘ₗ
        TensorProduct.map (TensorProduct.map d'.hom LinearMap.id)
          (TensorProduct.map d.hom LinearMap.id) =
      TensorProduct.map (EntryCoend.incl U') (EntryCoend.incl U) ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id g'.hom)
          (TensorProduct.map LinearMap.id g.hom) :=
    TensorProduct.ext_fourfold' fun ψ w φ v => congrArg₂ (· ⊗ₜ[ℂ⟦X⟧] ·)
      (EntryCoend.isEntryNatural_incl _ _ g' ψ w) (EntryCoend.isEntryNatural_incl _ _ g φ v)
  exact (congrArg (TensorProduct.map (EntryCoend.incl W') (EntryCoend.incl W)) h₁).trans
    ((LinearMap.congr_fun h₃ _).trans
      (congrArg (TensorProduct.map (EntryCoend.incl U') (EntryCoend.incl U)) h₂).symm)

/-- The product of an edge on entries. -/
theorem edgeMul_incl (e : H) (W W' : HadicWeightRep Λ B α)
    (z : EntryPair W ⊗[ℂ⟦X⟧] EntryPair W') :
    edgeMul Γ e (TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W') z) =
      EntryCoend.incl (W ⊗ W') (TensorProduct.map (tensorForm W' W) LinearMap.id
        (selfBraid Γ e (β_ (dual W) (dual W')) z)) :=
  coendLift_incl (isPairNatural_edgeMul e) W W' z

/-- The crossing of two edges on entries. -/
theorem edgeSwap_incl (e f : H) (W W' : HadicWeightRep Λ B α)
    (z : EntryPair W ⊗[ℂ⟦X⟧] EntryPair W') :
    edgeSwap Γ e f (TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W') z) =
      TensorProduct.map (EntryCoend.incl W') (EntryCoend.incl W)
        (edgeExchange Γ e f true true W W' z) :=
  coendLift_incl (isPairNatural_edgeSwap e f) W W' z

end Supplements.FockRosly
