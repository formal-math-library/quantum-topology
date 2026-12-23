/-
Uniqueness in a closed alcove of the linkage relation.
-/
import Canon.Lemmas.RootSystem.Walls.Descent
import Canon.Lemmas.RootSystem.Walls.Alcove
import Canon.Lemmas.RootSystem.AlcoveFree

/-!
# Uniqueness in a closed alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number such that the Weyl
alcove at `ℓ` contains the weight `0`.

* `QuantumGroup.CartanDatum.IsSimple.eq_of_notSeparatedAt_of_isLinkedAt`: two linked weights,
  neither of which is separated by a wall from one regular weight, are equal.  So the closure
  of an alcove meets every class of the linkage relation at most once.

The proof transports the regular weight into the Weyl alcove and then brings its image under
the map of the linkage back to it by reflections in walls through the common point; at the end
the image is a regular weight that no wall separates from a weight of the alcove, so it lies in
the alcove (`IsSimple.mem_alcove_of_notSeparatedAt`), and the alcove is a free fundamental
domain (`IsSimple.eq_one_and_toWeight_eq_zero_of_mem_alcove`).
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The descent in the proof of uniqueness in a closed alcove.  Let `x` be a weight of the
Weyl alcove and `z` a weight that no wall separates strictly from `x`.  If a map `g` of the
linkage relation sends `y` to `z` and `x` to a weight that no wall separates strictly from
`z`, then `z = y`.  As long as a wall separates the image of `x` from `x` strictly, the point
`z + ρ` lies on it, and the reflection in it brings the image closer to `x`; at the end the
image lies in the alcove and the map is the identity. -/
theorem IsSimple.eq_of_notSeparatedAt_of_dotAction (hC : C.IsSimple) {ℓ : ℕ} {x y z : I → ℤ}
    (hx : x ∈ C.alcove ℓ) (hxreg : C.IsRegularAt ℓ x) (hxz : C.NotSeparatedAt ℓ x z) (N : ℕ) :
    ∀ g ∈ C.linkageMaps ℓ, z = C.dotAction g y → C.NotSeparatedAt ℓ (C.dotAction g x) z →
      C.scaledWeightForm (C.dotAction g x - x) (C.dotAction g x - x) ≤ N → z = y := by
  have hfin := hC.1
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hg hz hpz hN
    by_cases hsep : ∃ β m, C.IsWallAt ℓ β m ∧
        ((C.corootPairing β (x + C.rho) < m ∧
            m < C.corootPairing β (C.dotAction g x + C.rho)) ∨
          (C.corootPairing β (C.dotAction g x + C.rho) < m ∧
            m < C.corootPairing β (x + C.rho)))
    · obtain ⟨β, m, hwall, hs⟩ := hsep
      -- the point `z + ρ` lies on the wall
      have hzm : C.corootPairing β (z + C.rho) = m := by
        have h1 := hxz β m hwall
        have h2 := hpz β m hwall
        rcases hs with hs | hs <;> omega
      have hsmem : C.wallReflection β m ∈ C.linkageMaps ℓ :=
        wallReflection_mem_linkageMaps hwall.1.1 hwall.2
      have hg' := comp_mem_linkageMaps hsmem hg
      have hzfix : C.wallReflection β m (z + C.rho) = z + C.rho :=
        wallReflection_of_corootPairing_eq hzm
      have hp' : C.dotAction (fun v => C.wallReflection β m (g v)) x + C.rho =
          C.wallReflection β m (C.dotAction g x + C.rho) := by
        simp only [CartanDatum.dotAction, sub_add_cancel]
      have hzz : C.dotAction (C.wallReflection β m) z = z := by
        rw [CartanDatum.dotAction, hzfix, add_sub_cancel_right]
      have hp'z : C.NotSeparatedAt ℓ
          (C.dotAction (fun v => C.wallReflection β m (g v)) x) z := by
        have h3 := hpz.dotAction hfin hsmem
        rwa [C.dotAction_dotAction, hzz] at h3
      have hlt := C.scaledWeightForm_wallReflection_sub_lt hfin hwall (x := x) hp' hs
      have hnn := scaledWeightForm_self_nonneg hfin
        (C.dotAction (fun v => C.wallReflection β m (g v)) x - x)
      refine ih (C.scaledWeightForm (C.dotAction (fun v => C.wallReflection β m (g v)) x - x)
        (C.dotAction (fun v => C.wallReflection β m (g v)) x - x)).toNat ?_ _ hg' ?_ hp'z
        (Int.self_le_toNat _)
      · omega
      · have h4 : g (y + C.rho) = z + C.rho := by
          rw [hz, CartanDatum.dotAction, sub_add_cancel]
        rw [CartanDatum.dotAction, h4, hzfix, add_sub_cancel_right]
    · -- no wall separates the image of `x` from `x`: the image lies in the alcove
      have hxp : C.NotSeparatedAt ℓ x (C.dotAction g x) := fun β m hwall =>
        ⟨fun h1 => hsep ⟨β, m, hwall, Or.inl h1⟩, fun h2 => hsep ⟨β, m, hwall, Or.inr h2⟩⟩
      have hpreg := hxreg.dotAction hfin hg
      have hpa := hC.mem_alcove_of_notSeparatedAt hx hxp hpreg
      obtain ⟨w, hw, c, hc, hgv⟩ := hg
      have hp : C.dotAction g x + C.rho = w (x + C.rho) + C.toWeight c := by
        rw [CartanDatum.dotAction, sub_add_cancel, hgv]
      obtain ⟨hw1, hc0⟩ := hC.eq_one_and_toWeight_eq_zero_of_mem_alcove hw hc hp hx hpa
      rw [hz, CartanDatum.dotAction, hgv, hw1, hc0, add_zero]
      exact add_sub_cancel_right y C.rho

variable (C) in
/-- **Uniqueness in a closed alcove.**  Two linked weights neither of which is separated by a
wall from one regular weight are equal. -/
theorem IsSimple.eq_of_notSeparatedAt_of_isLinkedAt (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {x y z : I → ℤ} (hx : C.IsRegularAt ℓ x)
    (hxy : C.NotSeparatedAt ℓ x y) (hxz : C.NotSeparatedAt ℓ x z)
    (hyz : C.IsLinkedAt ℓ y z) : z = y := by
  have hfin := hC.1
  -- a map of the linkage that sends `x` into the alcove, and the map from `y` to `z`
  obtain ⟨g₀, hg₀, hns, -, -⟩ := exists_mem_linkageMaps_notSeparatedAt hfin ℓ (0 : I → ℤ) x
  have hx₀reg := hx.dotAction hfin hg₀
  have hx₀ : C.dotAction g₀ x ∈ C.alcove ℓ :=
    hC.mem_alcove_of_notSeparatedAt h0 hns hx₀reg
  obtain ⟨g, hg, hzg⟩ := isLinkedAt_iff_exists_mem_linkageMaps.mp hyz
  obtain ⟨g₀', hg₀', hinv, -⟩ := exists_inverse_of_mem_linkageMaps hg₀
  have hh : (fun v => g₀ (g (g₀' v))) ∈ C.linkageMaps ℓ :=
    comp_mem_linkageMaps hg₀ (comp_mem_linkageMaps hg hg₀')
  have hxy₀ := hxy.dotAction hfin hg₀
  have hxz₀ := hxz.dotAction hfin hg₀
  have hz₀ : C.dotAction g₀ z =
      C.dotAction (fun v => g₀ (g (g₀' v))) (C.dotAction g₀ y) := by
    simp only [CartanDatum.dotAction, sub_add_cancel, hinv]
    rw [hzg, CartanDatum.dotAction, sub_add_cancel]
  have hpz := hxy₀.dotAction hfin hh
  rw [← hz₀] at hpz
  have key : C.dotAction g₀ z = C.dotAction g₀ y :=
    hC.eq_of_notSeparatedAt_of_dotAction hx₀ hx₀reg hxz₀ _ _ hh hz₀ hpz (Int.self_le_toNat _)
  have h1 : g₀ (z + C.rho) = g₀ (y + C.rho) := by
    have h2 := congrArg (fun v => v + C.rho) key
    simpa only [CartanDatum.dotAction, sub_add_cancel] using h2
  have h3 := congrArg g₀' h1
  rw [hinv, hinv] at h3
  exact add_right_cancel h3

end QuantumGroup.CartanDatum
