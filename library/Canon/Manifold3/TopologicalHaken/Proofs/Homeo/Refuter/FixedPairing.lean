/-
The pairing of the even centraliser of a reflection under an automorphism of a tree action.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.InfiniteIndex
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.FixedTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.TreeSegments

/-!
# The pairing on the fixed tree of a reflection

An automorphism that sends a reflection to a conjugate gives an endomorphism of its even
centraliser.  A conjugation in it does not count for the pairing of a boundary chain labelled
there.  The pairing is kept when the centraliser is a closed surface group that fixes no vertex of
the fixed tree and the edges of the fixed tree are translated: then the stabilisers of the
vertices have infinite index, where cup products have primitives.

## Main results

* `LowDimensionalTopology.Refuter.restriction_eq_comp`: two restrictions differ by that of the relative
  automorphism.
* `LowDimensionalTopology.Refuter.cupPairing_eq_of_conj`: a conjugation does not count.
* `LowDimensionalTopology.Refuter.exists_fixed_or_cupPairing_eq`: a fixed vertex, or the pairing is kept.
-/

open LowDimensionalTopology.GraphGroup LowDimensionalTopology.BoundarySign LowDimensionalTopology.ListedGroup
open Canon.TreeSplitting

namespace LowDimensionalTopology.Refuter

variable {O O' : Type} [Group O] [Group O'] {χ : O →* Multiplicative (ZMod 2)}
  {χ' : O' →* Multiplicative (ZMod 2)}

/-- Even elements of the centraliser that agree up to the reflection are equal. -/
theorem eq_of_mul_eq {r : O} (hr : χ r = Multiplicative.ofAdd 1)
    {a b : ↥(evenCentralizer χ r)} {q : O} (hq : q = 1 ∨ q = r) (h : (a : O) = b * q) :
    a = b := by
  rcases hq with rfl | rfl
  · exact Subtype.ext (by rwa [mul_one] at h)
  · have e := congrArg χ h
    rw [map_mul, (mem_evenCentralizer.1 a.2).2, (mem_evenCentralizer.1 b.2).2, one_mul, hr] at e
    exact absurd e (by decide)

/-- **Two restrictions differ by the restriction of the relative automorphism.** -/
theorem restriction_eq_comp {e e' : O ≃* O'} {r : O} {r' z z' : O'}
    (hr : χ' r' = Multiplicative.ofAdd 1) (hr2 : r' * r' = 1) (he : e r = z * r' * z⁻¹)
    (b b' : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ' r'))
    (hb : ∀ g, (b g : O') = z⁻¹ * e g * z * parityFix χ' r' (z⁻¹ * e g * z))
    (hb' : ∀ g, (b' g : O') = z'⁻¹ * e' g * z' * parityFix χ' r' (z'⁻¹ * e' g * z'))
    (β : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ r))
    (hβ : ∀ g, (β g : O) = (e.symm (z' * z⁻¹))⁻¹ * (e'.trans e.symm) g * e.symm (z' * z⁻¹) *
      parityFix χ r ((e.symm (z' * z⁻¹))⁻¹ * (e'.trans e.symm) g * e.symm (z' * z⁻¹))) :
    b' = b.comp β := by
  refine MonoidHom.ext fun g => eq_of_mul_eq hr (a := b' g)
    (q := (z⁻¹ * e (parityFix χ r ((e.symm (z' * z⁻¹))⁻¹ * (e'.trans e.symm) g *
      e.symm (z' * z⁻¹))) * z * parityFix χ' r' (z⁻¹ * e (β g : O) * z))⁻¹ *
        parityFix χ' r' (z'⁻¹ * e' g * z')) ?_ ?_
  · have hfix : ∀ x, parityFix χ' r' x = 1 ∨ parityFix χ' r' x = r' := fun x => by
      unfold parityFix
      split
      exacts [Or.inl rfl, Or.inr rfl]
    have hmid : ∀ x, z⁻¹ * e (parityFix χ r x) * z = 1 ∨ z⁻¹ * e (parityFix χ r x) * z = r' :=
      fun x => by
        unfold parityFix
        split
        · exact Or.inl (by simp)
        · exact Or.inr (by rw [he]; group)
    have hinv : r'⁻¹ = r' := inv_eq_of_mul_eq_one_right hr2
    rcases hmid ((e.symm (z' * z⁻¹))⁻¹ * (e'.trans e.symm) g * e.symm (z' * z⁻¹)) with h1 | h1 <;>
      rcases hfix (z⁻¹ * e (β g : O) * z) with h2 | h2 <;>
      rcases hfix (z'⁻¹ * e' g * z') with h3 | h3 <;>
      rw [h1, h2, h3] <;> simp [hinv, hr2]
  · have hk : z⁻¹ * e (β g : O) * z = z'⁻¹ * e' g * z' *
        (z⁻¹ * e (parityFix χ r ((e.symm (z' * z⁻¹))⁻¹ * (e'.trans e.symm) g *
          e.symm (z' * z⁻¹))) * z) := by
      rw [hβ]
      simp only [map_mul, map_inv, MulEquiv.trans_apply, e.apply_symm_apply]
      group
    rw [MonoidHom.comp_apply, hb (β g), hb', hk]
    group

variable {T U : List (List ℕ)} {s : List Bool} {α : O ≃* O} {r z : O}

/-- **An automorphism that is an endomorphism `θ` of the centraliser followed by a conjugation
pairs as `θ` does.** -/
theorem cupPairing_eq_of_conj (hr : χ r = Multiplicative.ofAdd 1)
    (hz : α r = z * r * z⁻¹) (β : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ r))
    (hβ : ∀ g, (β g : O) = z⁻¹ * α g * z * parityFix χ r (z⁻¹ * α g * z)) (k : O)
    (hkr : α r = k * r * k⁻¹) (θ : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ r))
    (hk : ∀ g : ↥(evenCentralizer χ r), α g = k * θ g * k⁻¹)
    (h : boundsTest T s U = true) {l : ℕ → ℕ → ↥(evenCentralizer χ r)} (hl : IsLabelling U l)
    (c e : ↥(evenCentralizer χ r) →* Multiplicative ℤ) :
    cupPairing T s U l (c.comp β) (e.comp β) = cupPairing T s U l (c.comp θ) (e.comp θ) := by
  -- the conjugating element, made to commute with the reflection and to be even
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = z⁻¹ * k := ⟨_, rfl⟩
  have hk₁r : k₁ * r = r * k₁ := by
    calc k₁ * r = z⁻¹ * (k * r * k⁻¹) * k := by rw [hk₁]; group
      _ = r * k₁ := by rw [← hkr, hz, hk₁]; group
  have hpr : parityFix χ r k₁ * r = r * parityFix χ r k₁ := by
    unfold parityFix
    split <;> simp
  let k₂ : ↥(evenCentralizer χ r) := ⟨k₁ * parityFix χ r k₁, mem_evenCentralizer.2
    ⟨by rw [mul_assoc, hpr, ← mul_assoc, hk₁r, mul_assoc], map_mul_parityFix χ hr k₁⟩⟩
  have key : ∀ g, β g = k₂ * θ g * k₂⁻¹ := fun g => by
    obtain ⟨hgr, hgχ⟩ := mem_evenCentralizer.1 (θ g).2
    have hγ : z⁻¹ * α g * z = k₁ * (θ g : O) * k₁⁻¹ := by rw [hk, hk₁]; group
    have hone : χ (k₁ * (θ g : O) * k₁⁻¹) = 1 := by
      rw [map_mul, map_mul, hgχ, mul_one, map_inv, mul_inv_cancel]
    have hcg : parityFix χ r k₁ * (θ g : O) = θ g * parityFix χ r k₁ := by
      unfold parityFix
      split
      · rw [one_mul, mul_one]
      · exact hgr.symm
    refine Subtype.ext ?_
    rw [hβ, hγ, show parityFix χ r (k₁ * (θ g : O) * k₁⁻¹) = 1 from if_pos hone, mul_one]
    show k₁ * (θ g : O) * k₁⁻¹ = k₁ * parityFix χ r k₁ * θ g * (k₁ * parityFix χ r k₁)⁻¹
    rw [mul_assoc k₁ (parityFix χ r k₁), hcg, mul_inv_rev]
    group
  rw [cupPairing_comp, show (fun x y => β (l x y)) = fun x y => k₂ * θ (l x y) * k₂⁻¹ from
    funext fun x => funext fun y => key _, cupPairing_comp]
  refine cupPairing_comp_conj h (fun u hu => ?_) k₂ c e
  rw [← map_mul, hl u hu]

variable {X : Type} [MulAction O X] {Tr : SimpleGraph X}

/-- **The even centraliser fixes a vertex of the fixed tree, or the automorphism keeps the
pairing.** -/
theorem exists_fixed_or_cupPairing_eq (hT : Tr.IsTree)
    (hadj : ∀ (g : O) {x y : X}, Tr.Adj x y → Tr.Adj (g • x) (g • y))
    (hinv : ∀ (g : O) ⦃x y : X⦄, Tr.Adj x y → g • x = y → g • y ≠ x)
    (σ : X → X) (hσ : ∀ g x, σ (g • x) = α g • σ x) (hr : χ r = Multiplicative.ofAdd 1)
    (hr2 : r * r = 1) (hz : α r = z * r * z⁻¹)
    (β : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ r))
    (hβ : ∀ g, (β g : O) = z⁻¹ * α g * z * parityFix χ r (z⁻¹ * α g * z))
    {x₀ : X} (hx₀ : r • x₀ = x₀)
    (hedge : ∀ x y, Tr.Adj x y → r • x = x → r • y = y → ∃ k : O, σ x = k • x ∧ σ y = k • y ∧
      ∀ g : O, g • x = x → g • y = y → α g = k * g * k⁻¹)
    {g : ℕ} (eC : ↥(evenCentralizer χ r) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g})
    (h : boundsTest T s U = true) {l : ℕ → ℕ → ↥(evenCentralizer χ r)} (hl : IsLabelling U l)
    (c e : ↥(evenCentralizer χ r) →* Multiplicative ℤ) :
    (∃ x : X, r • x = x ∧ ∀ a : ↥(evenCentralizer χ r), (a : O) • x = x) ∨
      cupPairing T s U l (c.comp β) (e.comp β) = cupPairing T s U l c e := by
  by_cases hfix : ∃ x : X, r • x = x ∧ ∀ a : ↥(evenCentralizer χ r), (a : O) • x = x
  · exact Or.inl hfix
  refine Or.inr ?_
  let C := ↥(evenCentralizer χ r)
  let F := ↥(fixedVertices χ r : SubMulAction C X)
  let π : FreeGroup (Fin g × Fin 2) →* C := eC.symm.toMonoidHom.comp (PresentedGroup.mk _)
  have hπ : Function.Surjective π := eC.symm.surjective.comp (PresentedGroup.mk_surjective _)
  have hker : π.ker = Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} := by
    rw [show π.ker = (PresentedGroup.mk {Port.SurfaceWord.orientableWord g}).ker from
      Subgroup.ext fun u => by simp [π]]
    exact QuotientGroup.ker_mk' _
  obtain ⟨β', τ, hβ', -, hτ, hedge'⟩ := exists_fixedTreeMap χ hinv α σ hσ hr hr2 hz
  obtain rfl : β = β'.toMonoidHom := MonoidHom.ext fun a => Subtype.ext ((hβ a).trans (hβ' a).symm)
  have hFT : (fixedGraph χ Tr r).IsTree := isTree_fixedVertices χ hT hadj hx₀
  have : Nonempty F := ⟨⟨x₀, hx₀⟩⟩
  -- the stabilisers have infinite index
  have hindex : ∀ x : F, (MulAction.stabilizer C x).index = 0 := fun x => by
    by_contra hne
    have : (MulAction.stabilizer C x).FiniteIndex := ⟨hne⟩
    have : Finite (MulAction.orbit C x) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer C x).symm
    obtain ⟨B, hB⟩ := (((Set.toFinite (MulAction.orbit C x)).prod
      (Set.toFinite (MulAction.orbit C x))).image fun p =>
        (fixedGraph χ Tr r).dist p.1 p.2).bddAbove
    obtain ⟨v, hv⟩ := Splitting.exists_fixed_of_bounded (G := C) hFT
      (fun a _ _ hab => fixedGraph_adj_smul χ hadj a hab)
      (fun a p q hpq h1 h2 => hinv (a : O) hpq (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      (S := MulAction.orbit C x) ⟨x, MulAction.mem_orbit_self x⟩ (B := B)
      (fun p hp q hq => hB ⟨(p, q), ⟨hp, hq⟩, rfl⟩)
      fun a p hp => (MulAction.mem_orbit_of_mem_orbit a hp)
    exact hfix ⟨v.1, v.2, fun a => congrArg Subtype.val (hv a)⟩
  rw [cupPairing_comp]
  exact cupPairing_comp_of_tree hFT (fun a _ _ hab => fixedGraph_adj_smul χ hadj a hab) h hl β' τ
    hτ (fun p q hpq => hedge' p q hpq (hedge p.1 q.1 hpq p.2 q.2)) c e fun x =>
      (exists_primitive_cup_of_index_zero π hπ hker _ (hindex x) c e).imp
        fun φ hφ a b ha hb => hφ a b ha hb

end LowDimensionalTopology.Refuter
