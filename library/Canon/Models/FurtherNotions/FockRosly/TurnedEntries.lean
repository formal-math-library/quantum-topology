/-
The entries of the loops in the algebra of a gluing pattern, with their legs in the other order.
-/
import Canon.Lemmas.FurtherNotions.FockRosly.LeavingLoops
import Canon.Lemmas.FurtherNotions.FockRosly.LevelPairs
import Canon.Lemmas.FurtherNotions.FockRosly.Twist
import Canon.Models.FurtherTheory.FockRosly.PatternEntries

/-!
# The entries of the loops, with their legs in the other order

The entries of the loops in the algebra of a gluing pattern `P` for a braiding with a twist `θ`,
with the leg in `W` before the leg in `W*`, satisfy the relations of the graph algebra of a ciliated
graph with one vertex where each handle leaves before it arrives.

## Main definitions

* `FurtherNotions.FockRosly.turn θ W`: the crossing of the two legs, with a twist of the first.
* `FurtherNotions.FockRosly.turnedEntry θ P F i W`: the entries of the `i`-th loop.

## Main results

* `FurtherNotions.FockRosly.loopMul_turn`: the product of two entries of one loop.
* `FurtherNotions.FockRosly.loopMul_turn_exchange`: the exchange of two loops.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph FurtherTheory
  FurtherTheory.FockRosly FurtherTheory.HadicRep

open DefectTQFT.FockRosly (EntryPair IsEntryNatural)

noncomputable section

namespace FurtherNotions.FockRosly

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [b : BraidedCategory (HadicWeightRep Λ B α)]
  (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)) {n : ℕ} (P : GluingPattern n)
  (F : CoendAlgebra (HadicRep Λ B α))

/-- The two legs of a loop cross, and the first is twisted. -/
def turn (W : HadicWeightRep Λ B α) : W ⊗ dual W ≅ dual W ⊗ W :=
  β_ W (dual W) ≪≫ whiskerLeftIso (dual W) (θ.app W)

/-- The entries of the `i`-th loop in the algebra of a gluing pattern, with the legs in the other
order. -/
def turnedEntry (i : Fin n) (W : HadicWeightRep Λ B α) :
    W.M ⊗[ℂ⟦X⟧] (dual W).M →ₗ[ℂ⟦X⟧] HadicRepAlgebra.ofMon (P.algebra F) :=
  loopEntry P F i W ∘ₗ (turn θ W).hom.hom

variable {θ P F} {i j : Fin n} {W W' : HadicWeightRep Λ B α}

/-- A natural family of maps on the entries stays natural after the crossing of the legs. -/
theorem map_turn_natural {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]
    {Φ : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] N} (hΦ : IsEntryNatural Φ) (g : W ⟶ W')
    (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    Φ W ((turn θ W).hom.hom (v ⊗ₜ[ℂ⟦X⟧] LinearMap.dualMap g.hom φ)) =
      Φ W' ((turn θ W').hom.hom (g.hom v ⊗ₜ[ℂ⟦X⟧] φ)) := by
  let t : W ⊗ dual W' ⟶ dual W' ⊗ W := (β_ W (dual W')).hom ≫ dual W' ◁ θ.hom.app W
  have h₁ : W ◁ dualHom g ≫ (turn θ W).hom = t ≫ dualHom g ▷ W := by
    simp [t, turn, braiding_naturality_right_assoc, whisker_exchange]
  have h₂ : g ▷ dual W' ≫ (turn θ W').hom = t ≫ dual W' ◁ g := by
    have := θ.hom.naturality g
    simp only [Functor.id_map] at this
    simp [t, turn, braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp, this]
  have h₃ : Φ W ∘ₗ TensorProduct.map (LinearMap.dualMap g.hom) LinearMap.id =
      Φ W' ∘ₗ TensorProduct.map LinearMap.id g.hom :=
    TensorProduct.ext' fun φ v => hΦ W W' g φ v
  exact (congrArg (Φ W) (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₁) (v ⊗ₜ φ))).trans
    ((LinearMap.congr_fun h₃ (t.hom (v ⊗ₜ φ))).trans
      (congrArg (Φ W') (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₂) (v ⊗ₜ φ))).symm)

theorem turnedEntry_natural (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    turnedEntry θ P F i W (v ⊗ₜ[ℂ⟦X⟧] LinearMap.dualMap g.hom φ) =
      turnedEntry θ P F i W' (g.hom v ⊗ₜ[ℂ⟦X⟧] φ) :=
  map_turn_natural (fun _ _ g φ v => loopEntry_natural g φ v) g φ v

theorem turnedEntry_trivial (hθ : TensorCat.IsTwist θ) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧) :
    turnedEntry θ P F i (HadicWeightRep.trivial Λ B α) (r ⊗ₜ[ℂ⟦X⟧] φ) =
      algebraMap ℂ⟦X⟧ (HadicRepAlgebra.ofMon (P.algebra F)) (φ r) := by
  have h : (turn θ (𝟙_ (HadicWeightRep Λ B α))).hom =
      (λ_ (dual (𝟙_ (HadicWeightRep Λ B α)))).hom ≫ (ρ_ (dual (𝟙_ _))).inv := by
    have := hθ.app_unit
    simp [turn, this]
  have h' : (r • φ) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) = φ ⊗ₜ[ℂ⟦X⟧] r := by
    rw [smul_tmul, smul_eq_mul, mul_one]
  have h'' := (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h) (r ⊗ₜ φ)).trans h'
  exact (congrArg (loopEntry P F i _) h'').trans (loopEntry_trivial φ r)

/-- A full twist of the two dual legs and twists of the other two are a twist of their product. -/
theorem loopEntry_double (hθ : TensorCat.IsTwist θ)
    (x : (dual W' ⊗ dual W).M ⊗[ℂ⟦X⟧] (W ⊗ W').M) :
    loopEntry P F i (W ⊗ W') (TensorProduct.map (tensorForm W' W) LinearMap.id
        ((((β_ (dual W') (dual W)).hom ≫ (β_ (dual W) (dual W')).hom) ⊗ₘ
          (θ.hom.app W ⊗ₘ θ.hom.app W')).hom x)) =
      loopEntry P F i (W ⊗ W') ((dualTensor W W' ⊗ₘ θ.hom.app (W ⊗ W')).hom x) := by
  have hβ (W W' : HadicWeightRep Λ B α) (y : (dual W ⊗ dual W').M) :
      LinearMap.dualMap (β_ W W').hom.hom (tensorForm W W' y) =
        tensorForm W' W ((β_ (dual W) (dual W')).hom.hom y) :=
    @dualMap_braiding_tensorForm _ _ _ _ _ _ _ _ _ _ (reverseBraiding _) W W' y
  let f : W ⟶ W := θ.hom.app W
  let f' : W' ⟶ W' := θ.hom.app W'
  have hg : θ.hom.app (W ⊗ W') = (f ⊗ₘ f') ≫ (β_ W W').hom ≫ (β_ W' W).hom := by
    rw [braiding_naturality_assoc, braiding_naturality]
    exact hθ W W'
  refine LinearMap.congr_fun (f := loopEntry P F i (W ⊗ W') ∘ₗ
      TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
        (((β_ (dual W') (dual W)).hom ≫ (β_ (dual W) (dual W')).hom) ⊗ₘ (f ⊗ₘ f')).hom)
    (g := loopEntry P F i (W ⊗ W') ∘ₗ (dualTensor W W' ⊗ₘ θ.hom.app (W ⊗ W')).hom)
    (TensorProduct.ext' fun y t => ?_) x
  have h₁ := (congrArg (LinearMap.dualMap (β_ W W').hom.hom) (hβ W' W y)).trans (hβ W W' _)
  have h₂ := loopEntry_natural (P := P) (F := F) (i := i) ((β_ W W').hom ≫ (β_ W' W).hom)
    (tensorForm W' W y) ((f ⊗ₘ f').hom t)
  exact (congrArg (fun φ : Module.Dual ℂ⟦X⟧ (W ⊗ W').M =>
    loopEntry P F i (W ⊗ W') (φ ⊗ₜ[ℂ⟦X⟧] (f ⊗ₘ f').hom t)) h₁.symm).trans (h₂.trans
      (congrArg₂ (fun (φ : Module.Dual ℂ⟦X⟧ (W ⊗ W').M) v =>
        loopEntry P F i (W ⊗ W') (φ ⊗ₜ[ℂ⟦X⟧] v)) (dualTensor_apply y)
          (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom hg) t)).symm)

/-- The products of the entries of two loops, with their legs in the other order. -/
theorem mul_turnedEntry : LinearMap.mul' ℂ⟦X⟧ (HadicRepAlgebra.ofMon (P.algebra F)) ∘ₗ
      TensorProduct.map (turnedEntry θ P F i W) (turnedEntry θ P F j W') =
    loopMul P F i j W W' ∘ₗ ((turn θ W).hom ⊗ₘ (turn θ W').hom).hom :=
  TensorProduct.ext' fun _ _ => rfl

theorem loopMul_turn (hθ : TensorCat.IsTwist θ) :
    loopMul P F i i W W' ∘ₗ ((turn θ W).hom ⊗ₘ (turn θ W').hom).hom =
      turnedEntry θ P F i (W ⊗ W') ∘ₗ TensorProduct.map LinearMap.id (tensorForm W' W) ∘ₗ
        (loopCrossing W (dual W) W' (dual W')).hom := by
  rw [loopMul_self]
  have h₁ := turn_comp_coendBraid (X := W) (Y := W') (dual W) (dual W') (θ.hom.app W)
    (θ.hom.app W')
  have h₂ : (W ⊗ W') ◁ dualTensor W W' ≫ (turn θ (W ⊗ W')).hom =
      (β_ (W ⊗ W') (dual W' ⊗ dual W)).hom ≫ (dualTensor W W' ⊗ₘ θ.hom.app (W ⊗ W')) := by
    rw [turn, Iso.trans_hom, braiding_naturality_right_assoc, MonoidalCategory.tensorHom_def]
    rfl
  refine LinearMap.ext fun z => ?_
  let u : ((W ⊗ W') ⊗ (dual W' ⊗ dual W)).M := (loopCrossing W (dual W) W' (dual W')).hom z
  have e₁ := congrArg (fun x => loopEntry P F i (W ⊗ W')
    (TensorProduct.map (tensorForm W' W) LinearMap.id x))
      (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₁) z)
  have e₂ := loopEntry_double (P := P) (F := F) (i := i) hθ
    ((β_ (W ⊗ W') (dual W' ⊗ dual W)).hom.hom u)
  have e₃ := congrArg (loopEntry P F i (W ⊗ W'))
    (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₂) u).symm
  have e₄ : TensorProduct.map LinearMap.id (dualTensor W W').hom u =
      TensorProduct.map LinearMap.id (tensorForm W' W) u :=
    congrArg (fun f => TensorProduct.map LinearMap.id f u) (LinearMap.ext dualTensor_apply)
  exact e₁.trans (e₂.trans (e₃.trans (congrArg (turnedEntry θ P F i (W ⊗ W')) e₄)))

variable (θ) in
theorem slides_turn {L : Type*} [LinearOrder L] {p q : L × L} (h : IsApart p q) (hp : p.1 < p.2)
    (W c d : HadicWeightRep Λ B α) :
    Slides (turn θ W).hom (pairCrossing p.swap q W (dual W) c d)
      (pairCrossing p q (dual W) W c d) := by
  have h₁ := slides_pair (p := p.swap) (q := q) ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩ W (dual W) c d
  rw [Prod.fst_swap, Prod.snd_swap, levelBraiding_of_lt hp, Prod.swap_swap] at h₁
  exact h₁.comp (slides_second (θ.app W).hom p q (dual W) c d)

theorem loopMul_turn_exchange (h : i ≠ j) :
    loopMul P F i j W W' ∘ₗ ((turn θ W).hom ⊗ₘ (turn θ W').hom).hom =
      (loopMul P F j i W' W ∘ₗ ((turn θ W').hom ⊗ₘ (turn θ W).hom).hom) ∘ₗ
        (pairCrossing (P.feet i).swap (P.feet j).swap W (dual W) W' (dual W')).hom.hom := by
  have h₀ := P.isApart_feet h
  have h₁ := tensorHom_comp_pairCrossing ⟨h₀.2.1, h₀.1, h₀.2.2.2, h₀.2.2.1⟩ h₀
    (slides_turn θ (q := (P.feet j).swap) ⟨h₀.2.1, h₀.1, h₀.2.2.2, h₀.2.2.1⟩ (P.lt i) W W' (dual W'))
    (slides_turn θ (P.isApart_feet h.symm) (P.lt j) W' (dual W) W)
  rw [loopMul_exchange h]
  exact congrArg (loopMul P F j i W' W ∘ₗ HadicWeightRep.Hom.hom ·) h₁

end FurtherNotions.FockRosly
