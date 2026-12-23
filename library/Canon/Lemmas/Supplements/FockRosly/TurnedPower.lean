/-
The graph algebra as a tensor power of the coend of entries with a crossed product.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.TensorPower
import Canon.Lemmas.Supplements.FockRosly.CoendPairs
import Canon.Lemmas.Supplements.FockRosly.OrderedProduct
import Canon.Lemmas.Supplements.FockRosly.TurnedAction

/-!
# The graph algebra as a tensor power

For every oriented ciliated graph with `n` edges, and every numbering of them, the graph algebra is
the tensor power `F^{⊗n}` of the coend `F` of the entries with a crossed product: in the product of
two elementary tensors the factors of different edges pass each other by the crossing of the two
edges, and the two factors of each edge are multiplied. The quantum group of the gauge group acts on
it as on a tensor product of representations.

## Main definitions

* `Supplements.FockRosly.entryPower Γ e W k`: the tensor product of the representations of the
  entries of `k` edges.

## Main results

* `Supplements.FockRosly.exists_equivariantEquiv_tensorPow`: the graph algebra is the tensor
  power.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory FurtherTheory.FockRosly GluingPattern

noncomputable section

namespace Supplements.FockRosly

/-- Automorphisms of the summands, on a direct sum. -/
theorem exists_equiv_directSum {R J : Type*} [CommRing R] {M : J → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [DecidableEq J] (t : ∀ i, M i ≃ₗ[R] M i) :
    ∃ T : DirectSum J M ≃ₗ[R] DirectSum J M, ∀ i z,
      T (DirectSum.lof R J M i z) = DirectSum.lof R J M i (t i z) :=
  ⟨DFinsupp.mapRange.linearEquiv t, fun _ _ =>
    DFinsupp.mapRange_single (hf := fun i => map_zero (t i))⟩

section Turning

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type*} [Finite V] [Finite H]
  {Γ : CiliatedGraph V H} (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)) {S : Set H}

theorem bijective_unturn (e : H) (W : HadicWeightRep Λ B α) :
    Function.Bijective (unturn Γ θ e W) := by
  have h (a : Bool) : Function.Bijective (edgePair a W) := by
    cases a
    · exact (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M).bijective
    · exact Function.bijective_id
  exact (h _).comp (turnEquiv θ (firstSide Γ e) W).symm.bijective

variable (Γ) in
/-- The turning of the legs of the entries of an edge is an automorphism of the coend. -/
theorem exists_unturnCoend (e : H) : ∃ T : EntryCoend Λ B α ≃ₗ[ℂ⟦X⟧] EntryCoend Λ B α,
    ∀ (W : HadicWeightRep Λ B α) (z : EntrySpace W),
      T (EntryCoend.incl W z) = EntryCoend.incl W (unturn Γ θ e W z) := by
  classical
  obtain ⟨T, hT⟩ := exists_equiv_directSum
    (M := fun μ : HighestWeight Λ B α => EntryPair (highestRep μ))
    fun μ => .ofBijective (unturn Γ θ e (highestRep μ)) (bijective_unturn θ e (highestRep μ))
  have hΦ := isEntryNatural_unturn (Γ := Γ) θ
    (EntryCoend.isEntryNatural_incl (Λ := Λ) (B := B) (α := α)) e
  refine ⟨T, fun W z => ?_⟩
  have h : T.toLinearMap = EntryCoend.desc fun W => EntryCoend.incl W ∘ₗ unturn Γ θ e W := by
    refine DirectSum.linearMap_ext _ fun μ => LinearMap.ext fun z => (hT μ z).trans ?_
    have h₁ := EntryCoend.desc_incl hΦ (W := highestRep μ) z
    rw [EntryCoend.incl_highestRep] at h₁
    exact h₁.symm
  exact (LinearMap.congr_fun h _).trans (EntryCoend.desc_incl hΦ z)

variable (Γ S) in
/-- The entries of the edge `e` with their legs turned, on the coend of the entries. -/
def turnedCoendEntry (e : S) :
    EntryCoend Λ B α →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  EntryCoend.desc (turnedEntry Γ θ S e)

theorem turnedCoendEntry_incl (e : S) {W : HadicWeightRep Λ B α} (z : EntrySpace W) :
    turnedCoendEntry Γ θ S e (EntryCoend.incl W z) = turnedEntry Γ θ S e W z :=
  EntryCoend.desc_incl (isEntryNatural_turnedEntry θ e) z

end Turning

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type} [Finite V] [Finite H]
  {Γ : CiliatedGraph V H} {θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)} {S : Set H}

theorem turnedCoendEntry_one (hθ : TensorCat.IsTwist θ) (e : S) :
    turnedCoendEntry Γ θ S e coendOne = 1 :=
  (turnedCoendEntry_incl θ e _).trans ((turnedEntry_trivial hθ e _ _).trans (map_one _))

/-- The products of the entries of two edges with their legs turned. -/
theorem mulMap_turnedCoendEntry (e f : S) (W W' : HadicWeightRep Λ B α)
    (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    mulMap (turnedCoendEntry Γ θ S e) (turnedCoendEntry Γ θ S f)
      (TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W') z) =
        turnedProduct Γ θ S e f W W' z := by
  refine LinearMap.congr_fun (f := mulMap (turnedCoendEntry Γ θ S e) (turnedCoendEntry Γ θ S f) ∘ₗ
    TensorProduct.map (EntryCoend.incl W) (EntryCoend.incl W')) (g := turnedProduct Γ θ S e f W W')
      (TensorProduct.ext' fun z z' => ?_) z
  exact (congrArg₂ (· * ·) (turnedCoendEntry_incl θ e z) (turnedCoendEntry_incl θ f z')).trans
    (turnedProduct_tmul θ e f z z').symm

theorem turnedCoendEntry_comp_edgeMul (hθ : TensorCat.IsTwist θ) (e : S) :
    turnedCoendEntry Γ θ S e ∘ₗ edgeMul Γ e.1 =
      mulMap (turnedCoendEntry Γ θ S e) (turnedCoendEntry Γ θ S e) :=
  coendPair_ext fun W W' z => ((congrArg (turnedCoendEntry Γ θ S e) (edgeMul_incl e.1 W W' z)).trans
    ((turnedCoendEntry_incl θ e _).trans (LinearMap.congr_fun (turnedProduct_self hθ e W W')
      z).symm)).trans (mulMap_turnedCoendEntry e e W W' z).symm

theorem mulMap_comp_edgeSwap (hS : Γ.IsOrientation S) {e f : S} (hne : e ≠ f) :
    mulMap (turnedCoendEntry Γ θ S e) (turnedCoendEntry Γ θ S f) =
      mulMap (turnedCoendEntry Γ θ S f) (turnedCoendEntry Γ θ S e) ∘ₗ edgeSwap Γ e.1 f.1 :=
  coendPair_ext fun W W' z => (mulMap_turnedCoendEntry e f W W' z).trans
    ((LinearMap.congr_fun (turnedProduct_exchange θ hS hne W W') z).trans
      ((mulMap_turnedCoendEntry f e W' W _).symm.trans (congrArg
        (mulMap (turnedCoendEntry Γ θ S f) (turnedCoendEntry Γ θ S e))
          (edgeSwap_incl e.1 f.1 W W' z).symm)))

variable (Λ B α) in
/-- The coend of the entries, as a module. -/
abbrev coendModule : ModuleCat ℂ⟦X⟧ :=
  ModuleCat.of ℂ⟦X⟧ (EntryCoend Λ B α)

section Action

variable (Γ) (e : ℕ → H) (W : ℕ → HadicWeightRep Λ B α)

open Classical in
/-- The tensor product of the representations `W i* ⊗ W i` at the ends of the edges `e i`, for
`i < k`. -/
def entryPower : ℕ → HadicWeightRep (powerLattice V Λ) (powerForm V B) (powerRoot V α)
  | 0 => trivial _ _ _
  | k + 1 => (entryPower k).tensorObj (edgeRep Γ (e k) (W k))

open Classical in
/-- The entries of `k` edges, in the tensor power of the coend. -/
def entryPowerIncl : ∀ k,
    (entryPower Γ e W k).M →ₗ[ℂ⟦X⟧] (tensorPow (coendModule Λ B α) k : ModuleCat ℂ⟦X⟧)
  | 0 => LinearMap.id
  | k + 1 => TensorProduct.map (entryPowerIncl k) (EntryCoend.incl (W k))

variable {Γ e W}

open Classical in
/-- Ordered products of maps of representations are such maps. -/
theorem isEquivariant_orderedProduct (hS : Γ.IsOrientation S)
    {x : ℕ → coendModule Λ B α →ₗ[ℂ⟦X⟧] Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS} : ∀ k,
    (∀ i < k, IsEquivariant (Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS).op
      (edgeRep Γ (e i) (W i)) (x i ∘ₗ EntryCoend.incl (W i))) →
    IsEquivariant (Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS).op (entryPower Γ e W k)
      (orderedProduct x k ∘ₗ entryPowerIncl Γ e W k)
  | 0, _ => fun g => LinearMap.ext_ring (by
    let A := Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS
    have h : A.op g (algebraMap ℂ⟦X⟧ A 1) = 0 := by rw [map_one, A.op_one]
    obtain x | i | i := g <;> exact (map_zero (algebraMap ℂ⟦X⟧ A)).trans h.symm)
  | k + 1, h => by
    have ih := isEquivariant_orderedProduct hS k fun i hi => h i (by omega)
    have h₁ := (Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS).isEquivariant_mul _ _ _ _ ih
      (h k (Nat.lt_succ_self k))
    have h₂ : orderedProduct x (k + 1) ∘ₗ entryPowerIncl Γ e W (k + 1) = LinearMap.mul' ℂ⟦X⟧ _ ∘ₗ
        TensorProduct.map (orderedProduct x k ∘ₗ entryPowerIncl Γ e W k)
          (x k ∘ₗ EntryCoend.incl (W k)) := TensorProduct.ext' fun _ _ => rfl
    exact h₂ ▸ h₁

end Action

open Classical in
/-- **The graph algebra is a tensor power of the coend of the entries** with a crossed product, for
every orientation and every numbering `e` of the edges, as an algebra and as a representation of the
quantum group of the gauge group. -/
theorem exists_equivariantEquiv_tensorPow (hS : Γ.IsOrientation S)
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom) (hθ : TensorCat.IsTwist θ)
    {n : ℕ} (σ : Fin n ≃ S) {e : ℕ → H} (he : ∀ i : Fin n, e i = σ i) :
    ∃ Ψ : (tensorPow (coendModule Λ B α) n : ModuleCat ℂ⟦X⟧) ≃ₗ[ℂ⟦X⟧]
        RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S,
      (∀ x y, Ψ ((tensorPowMul (fun i => ModuleCat.ofHom (edgeMul Γ (e i)))
        (fun i j => ModuleCat.ofHom (edgeSwap Γ (e j) (e i))) n).hom (x ⊗ₜ[ℂ⟦X⟧] y)) = Ψ x * Ψ y) ∧
      (∀ W : ℕ → HadicWeightRep Λ B α,
        IsEquivariant (Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS).op
          (entryPower Γ e W n) (Ψ.toLinearMap ∘ₗ entryPowerIncl Γ e W n)) ∧
      ∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Ψ ((AGS.factorIncl (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ⟦X⟧ _ coendOne)) n i).hom
          (EntryCoend.incl W z)) = turnedEntry Γ θ S (σ i) W z := by
  let x (i : ℕ) : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
    if h : i < n then turnedCoendEntry Γ θ S (σ ⟨i, h⟩) else 0
  have hx (i : Fin n) : x i = turnedCoendEntry Γ θ S (σ i) := dif_pos i.2
  have hm (i) (hi : i < n) : x i ∘ₗ edgeMul Γ (e i) = mulMap (x i) (x i) := by
    rw [hx ⟨i, hi⟩, he ⟨i, hi⟩]
    exact turnedCoendEntry_comp_edgeMul hθ (σ ⟨i, hi⟩)
  have hc (i j) (hij : i < j) (hj : j < n) :
      mulMap (x j) (x i) = mulMap (x i) (x j) ∘ₗ edgeSwap Γ (e j) (e i) := by
    rw [hx ⟨j, hj⟩, hx ⟨i, hij.trans hj⟩, he ⟨j, hj⟩, he ⟨i, hij.trans hj⟩]
    exact mulMap_comp_edgeSwap hS fun h => hij.ne' (congrArg Fin.val (σ.injective h))
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_linearEquiv_coend Γ hS hβ σ
  choose T hT using fun i => exists_unturnCoend (Λ := Λ) (B := B) (α := α) Γ θ (σ i).1
  obtain ⟨E, hE⟩ := exists_equiv_tensorPow (F := coendModule Λ B α)
    (A := RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) n
  have hσ (i : Fin n) : coendEntry Γ S (σ i) ∘ₗ (T i).toLinearMap = turnedCoendEntry Γ θ S (σ i) :=
    EntryCoend.hom_ext fun W φ v => (congrArg (coendEntry Γ S (σ i)) (hT i W _)).trans
      ((coendEntry_incl Γ S (σ i) _).trans (turnedCoendEntry_incl θ (σ i) _).symm)
  have hE' : orderedProduct x n ∘ₗ E.toLinearMap =
      (PiTensorProduct.congr T ≪≫ₗ Ψ₀).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    exact (hE x f).trans ((congrArg (fun g => (List.ofFn g).prod) (funext fun i =>
      (LinearMap.congr_fun (hx i) (f i)).trans (LinearMap.congr_fun (hσ i) (f i)).symm)).trans
        ((hΨ₀ fun i => T i (f i)).symm.trans (congrArg Ψ₀ (PiTensorProduct.congr_tprod T f).symm)))
  let Ψ := E.symm ≪≫ₗ PiTensorProduct.congr T ≪≫ₗ Ψ₀
  have hΨ (y) : Ψ y = orderedProduct x n y := by
    have h := LinearMap.congr_fun hE' (E.symm y)
    exact h.symm.trans (congrArg (orderedProduct x n) (E.apply_symm_apply y))
  refine ⟨Ψ, fun y y' => ?_, fun W => ?_, fun i W z => ?_⟩
  · rw [hΨ, hΨ, hΨ]
    exact LinearMap.congr_fun (orderedProduct_tensorPowMul n hm hc) (y ⊗ₜ[ℂ⟦X⟧] y')
  · have h := isEquivariant_orderedProduct (e := e) (W := W) hS (x := x) n fun i hi => by
      have h₁ : x i ∘ₗ EntryCoend.incl (W i) = turnedEntry Γ θ S (σ ⟨i, hi⟩) (W i) :=
        LinearMap.ext fun z => (LinearMap.congr_fun (hx ⟨i, hi⟩) _).trans
          (turnedCoendEntry_incl θ (σ ⟨i, hi⟩) z)
      have h₂ := isEquivariant_turnedEntry θ hS (σ ⟨i, hi⟩) (W i)
      rw [← he ⟨i, hi⟩, ← h₁] at h₂
      exact h₂
    exact (LinearMap.ext hΨ : Ψ.toLinearMap = orderedProduct x n) ▸ h
  · rw [hΨ]
    have hu (j) (hj : j < n) : x j ((1 : ℂ⟦X⟧) • coendOne) = 1 := by
      rw [hx ⟨j, hj⟩, one_smul, turnedCoendEntry_one hθ]
    exact (orderedProduct_factorIncl (F := coendModule Λ B α) n hu i _).trans
      ((LinearMap.congr_fun (hx i) _).trans (turnedCoendEntry_incl θ (σ i) z))

end Supplements.FockRosly
