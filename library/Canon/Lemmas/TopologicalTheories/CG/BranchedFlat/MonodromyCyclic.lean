/-
The monodromy of a covering with a cyclic transitive deck group.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CyclicDeck
import Canon.Topology.Knot.BranchedCover

/-!
# Monodromy of cyclic coverings

If the powers of one deck transformation are transitive on the fibres, the monodromy commutes
with them, so it is commutative; if the covering is connected with `n` sheets, all its `n`-th
powers are trivial.  So loops whose class in the abelianisation is an `n`-th power lift to loops.

## Main results

* `FarTopology.CG.commute_monodromyPerm`: commutativity.
* `FarTopology.CG.monodromy_map_eq_self_of_mem_kerModPow`: loops that lift to loops.
-/

open Set Topology

noncomputable section

namespace FarTopology.CG

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X} {T : E ≃ₜ E}

/-- **Commutativity of the monodromy.** -/
theorem commute_monodromyPerm (hp : IsCoveringMap p) (hT : ∀ a, p (T a) = p a)
    (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b) {x : X}
    (γ δ : FundamentalGroup X x) :
    Commute (hp.monodromyPerm x γ) (hp.monodromyPerm x δ) := by
  refine Equiv.ext fun b => Subtype.ext ?_
  set φ := hp.monodromyPerm x
  obtain ⟨i, hi⟩ := htrans b (φ γ b) (b.2.trans (φ γ b).2.symm)
  obtain ⟨j, hj⟩ := htrans b (φ δ b) (b.2.trans (φ δ b).2.symm)
  have hmove : ∀ (η : FundamentalGroup X x) (k : ℤ) (c d : p ⁻¹' {x}),
      (T ^ k) c.1 = d.1 → (φ η d : E) = (T ^ k) (φ η c : E) := fun η k c d h => by
    rw [show d = ⟨(T ^ k) c, (apply_zpow_of_comp_eq hT k c).trans c.2⟩ from Subtype.ext h.symm]
    exact (hp.map_monodromy hp (T ^ k).continuous (apply_zpow_of_comp_eq hT k) η c).symm
  show (φ γ (φ δ b) : E) = φ δ (φ γ b)
  rw [hmove γ j b _ hj, hmove δ i b _ hi, ← hi, ← hj, ← Homeomorph.mul_apply,
    ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add, add_comm]

/-- The monodromy group of a covering with a transitive deck transformation is commutative. -/
@[reducible] def monodromyCommGroup (hp : IsCoveringMap p) (hT : ∀ a, p (T a) = p a)
    (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b) (x : X) :
    CommGroup ↥(hp.monodromyPerm x).range :=
  { (inferInstance : Group ↥(hp.monodromyPerm x).range) with
    mul_comm := by
      rintro ⟨_, γ, rfl⟩ ⟨_, δ, rfl⟩
      exact Subtype.ext (commute_monodromyPerm hp hT htrans γ δ) }

/-- **Loops that lift to loops.**  In a connected covering with `n` sheets and a transitive deck
transformation, a loop of a space over the base whose class in the abelianisation is an `n`-th
power has trivial monodromy. -/
theorem monodromy_map_eq_self_of_mem_kerModPow [PathConnectedSpace E] (hp : IsCoveringMap p)
    (hT : ∀ a, p (T a) = p a) (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b)
    {A : Type*} [TopologicalSpace A] (f : C(A, X)) {a : A} {n : ℕ}
    (hcard : Nat.card (p ⁻¹' {f a}) = n) (e : p ⁻¹' {f a}) {γ : FundamentalGroup A a}
    (hγ : γ ∈ Abelianization.kerModPow _ n) :
    hp.monodromy (FundamentalGroup.map f a γ) e = e := by
  set φ := hp.monodromyPerm (f a)
  let instC : CommGroup ↥φ.range := monodromyCommGroup hp hT htrans (f a)
  -- the group has as many elements as the fibre
  have hbij : Function.Bijective fun σ : ↥φ.range => (σ : Equiv.Perm (p ⁻¹' {f a})) e := by
    refine ⟨fun σ τ h => Subtype.ext (Equiv.ext fun b => ?_), fun b => ?_⟩
    · obtain ⟨_, γ₁, rfl⟩ := σ
      obtain ⟨_, γ₂, rfl⟩ := τ
      obtain ⟨η, hη⟩ := hp.exists_monodromy_apply_eq e b
      have hη' : φ η e = b := hη
      rw [← hη', ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        commute_monodromyPerm hp hT htrans γ₁ η, commute_monodromyPerm hp hT htrans γ₂ η,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact congrArg (φ η) h
    · obtain ⟨η, hη⟩ := hp.exists_monodromy_apply_eq e b
      exact ⟨⟨φ η, η, rfl⟩, hη⟩
  obtain ⟨c, hc⟩ := hγ
  let ψ : FundamentalGroup A a →* ↥φ.range := φ.rangeRestrict.comp (FundamentalGroup.map f a)
  have h1 : ψ γ = 1 := by
    rw [← Abelianization.lift_apply_of ψ γ, ← hc, powMonoidHom_apply, map_pow]
    conv_lhs => rw [← hcard, ← Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact pow_card_eq_one'
  exact congrArg (fun σ : ↥φ.range => (σ : Equiv.Perm (p ⁻¹' {f a})) e) h1

end FarTopology.CG
