/-
The forced measurement loop as a protocol on morphisms.
-/
import Canon.Lemmas.Anyon.AdaptiveProtocol
import Canon.Lemmas.TensorCat.Measurement.Protocol
import Canon.Lemmas.TensorCat.Measurement.Reach

/-!
# Forced measurement carries one morphism to another

On the morphisms out of a simple object a protocol acts by composition, so the facts about
protocols on inner product spaces give protocols that carry morphisms in the sense of
`TensorCat.Measurement.Carries`. In particular the alternating measurement of two families of
projectors carries a reachable state to the wanted one, and it does so with any tail attached.

## Main results

* `TensorCat.Measurement.carries_of_realises`: from states to morphisms.
* `TensorCat.Measurement.carries_alternate`: the forced measurement loop.
* `TensorCat.Measurement.Carries.block`: a protocol on three strands with a tail attached.
* `TensorCat.Measurement.carries_alternate_block`: the forced measurement loop with a tail.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory DaggerCategory Anyon.ForcedMeasurement

section Hom

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D] [IsCStarCat D] {Γ Z : Type*}

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

variable {S Y : D} [Simple S] {meas : Γ → Z → (Y ⟶ Y)}

/-- The operator of a halted history acts on the morphisms into `Y` by composition. -/
theorem exists_historyOp_of_halted : ∀ (h : List Z) (next : List Z → Option Γ), Halted next h →
    ∃ K, Anyon.Adaptive.historyOp (fun g z => Linear.rightComp ℂ S (meas g z)) next h = some K ∧
      ∀ u, K u = u ≫ history meas next h
  | [], next, hn => ⟨LinearMap.id, by simp [Anyon.Adaptive.historyOp, show next [] = none from hn],
      fun u => (Category.comp_id u).symm⟩
  | z :: h, next, hh => by
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hh.1
    obtain ⟨K, hK, hKu⟩ := exists_historyOp_of_halted h (after next z) hh.2
    have hK' : Anyon.Adaptive.historyOp (fun g z => Linear.rightComp ℂ S (meas g z))
        (Anyon.Adaptive.after next z) h = some K := hK
    refine ⟨K ∘ₗ Linear.rightComp ℂ S (meas g z), by simp [Anyon.Adaptive.historyOp, hg, hK'],
      fun u => ?_⟩
    simp only [history, hg, LinearMap.comp_apply, hKu, Linear.rightComp_apply, Category.assoc]

variable [Fintype Z]

/-- The operator of not having halted compresses along a state to the probability of not having
halted. -/
theorem comp_alive_eq : ∀ (k : ℕ) (next : List Z → Option Γ) (u : S ⟶ Y),
    u ≫ alive meas next k ≫ dagger u = ((Anyon.Adaptive.notHalted
      (fun g z => Linear.rightComp ℂ S (meas g z)) next k u : ℝ) : ℂ) • 𝟙 S
  | 0, next, u => by
    cases hn : next [] with
    | none => simp [alive, Anyon.Adaptive.notHalted, hn]
    | some g => simp [alive, Anyon.Adaptive.notHalted, hn, comp_dagger_self_eq_norm_sq]
  | k + 1, next, u => by
    cases hn : next [] with
    | none => simp [alive, Anyon.Adaptive.notHalted, hn]
    | some g =>
      simp only [alive, Anyon.Adaptive.notHalted, hn, Option.elim_some, Complex.ofReal_sum,
        Finset.sum_smul, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      refine Eq.trans ?_ (comp_alive_eq k (after next z) (u ≫ meas g z))
      simp only [dagger_comp, Category.assoc]

/-- A protocol that realises the passage between the multiples of two states carries the first
state to the second. -/
theorem carries_of_realises {next : List Z → Option Γ} {u v : S ⟶ Y}
    (hr : Anyon.Adaptive.Realises (fun g z => Linear.rightComp ℂ S (meas g z)) next
      (LinearMap.toSpanSingleton ℂ (S ⟶ Y) u) (LinearMap.toSpanSingleton ℂ (S ⟶ Y) v)) :
    Carries meas next u v := by
  obtain ⟨hhist, C, -, hbound⟩ := hr
  refine ⟨fun h hh => ?_, fun k => Anyon.Adaptive.notHalted
      (fun g z => Linear.rightComp ℂ S (meas g z)) next k u, C * ‖u‖ ^ 2,
    fun k => Anyon.Adaptive.notHalted_nonneg
      (meas := fun g z => Linear.rightComp ℂ S (meas g z)) next k u,
    fun N => by simpa using hbound N 1,
    fun k => comp_alive_eq k next u⟩
  obtain ⟨K, hK, hKu⟩ := exists_historyOp_of_halted (S := S) (meas := meas) h next hh
  obtain ⟨c, hc⟩ := hhist h K hK
  exact ⟨c, by simpa [hKu] using LinearMap.congr_fun hc 1⟩

variable [DecidableEq Z]

/-- Forced measurement: measuring `p 0` and `p 1` alternately until `p 1` gives `z₀` carries a
state reachable from the range of `p 1 z₀` to the state that spans this range. -/
theorem carries_alternate {p : Fin 2 → Z → (Y ⟶ Y)} (hp : IsMeasurement p) {z₀ : Z} {u v₀ : S ⟶ Y}
    (hu : u ∈ reachSpace (fun j z => Linear.rightComp ℂ S (p j z))
      (Linear.rightComp ℂ S (p 1 z₀)))
    (hv₀ : ∀ x : S ⟶ Y, ∃ c : ℂ, x ≫ p 1 z₀ = c • v₀) :
    Carries p (Anyon.Adaptive.alternate id z₀) u v₀ := by
  have : FiniteDimensional ℂ (S ⟶ Y) := finiteDimensional_hom
  let J : (S ⟶ Y) →ₗ[ℂ] ℂ →ₗ[ℂ] (S ⟶ Y) :=
    { toFun := LinearMap.toSpanSingleton ℂ (S ⟶ Y)
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  exact carries_of_realises <| Anyon.Adaptive.realises_alternate (J := J) (N := fun ψ => ‖ψ‖)
    (fun i z => isSymmetricProjection_rightComp (hp.dagger_eq i z) (hp.comp_self i z))
    (fun i x => sum_rightComp_apply (hp.sum_eq i) x) (fun i z x => by ext; simp [J])
    (fun x ψ => by simp [J, norm_smul, mul_comm]) hu hv₀

end Hom

section Block

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {Γ Γ' Z : Type*} [Fintype Z]

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

/-- A protocol on a block of three strands, with measurements `meas`, carries the same states
with a tail `R` attached, for measurements `meas'` that act on the block as `meas` does. -/
theorem Carries.block {s a b c : C} {meas : Γ → Z → (a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c))}
    {next : List Z → Option Γ} {E F : s ⟶ a ⊗ (b ⊗ c)} (hp : Carries meas next E F) (R : C)
    (φ : Γ → Γ') {meas' : Γ' → Z → (a ⊗ (b ⊗ (c ⊗ R)) ⟶ a ⊗ (b ⊗ (c ⊗ R)))}
    (hmeas : ∀ g z,
      blockFirst (𝟙 (a ⊗ (b ⊗ c))) R ≫ meas' (φ g) z = blockFirst (meas g z) R) :
    Carries meas' (fun l => (next l).map φ) (blockFirst E R) (blockFirst F R) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h := (hp.functor (tensorRight R)
    fun f => (IsUnitaryFusion.dagger_whiskerRight f R).symm).map φ
      (blockFirst (𝟙 (a ⊗ (b ⊗ c))) R) (meas' := meas') ?_ fun g z => ?_
  · simpa [blockFirst] using h
  · simp [blockFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_associator]
  · rw [hmeas]
    simp [blockFirst]

/-- The forced measurement loop on a block of three strands at the front of a tail `R`. -/
theorem carries_alternate_block [IsCStarCat C] [DecidableEq Z] {s a b c : C} [Simple s]
    {p : Fin 2 → Z → (a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c))} (hp : IsMeasurement p) {z₀ : Z}
    {u v₀ : s ⟶ a ⊗ (b ⊗ c)}
    (hu : u ∈ reachSpace (fun j z => Linear.rightComp ℂ s (p j z))
      (Linear.rightComp ℂ s (p 1 z₀)))
    (hv₀ : ∀ x : s ⟶ a ⊗ (b ⊗ c), ∃ k : ℂ, x ≫ p 1 z₀ = k • v₀) (R : C) (φ : Fin 2 → Γ')
    {meas' : Γ' → Z → (a ⊗ (b ⊗ (c ⊗ R)) ⟶ a ⊗ (b ⊗ (c ⊗ R)))}
    (hmeas : ∀ g z,
      blockFirst (𝟙 (a ⊗ (b ⊗ c))) R ≫ meas' (φ g) z = blockFirst (p g z) R) :
    Carries meas' (fun l => (Anyon.Adaptive.alternate id z₀ l).map φ)
      (blockFirst u R) (blockFirst v₀ R) :=
  (carries_alternate hp hu hv₀).block R φ hmeas

end Block

end TensorCat.Measurement
