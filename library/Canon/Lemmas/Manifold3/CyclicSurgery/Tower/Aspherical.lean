/-
Aspherical relators of groups acting on trees.
-/
import Canon.Lemmas.GroupTheory.TreeAction.Extend
import Canon.Lemmas.GroupTheory.TreeAction.OneRelator
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeBasis
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sections

/-!
# Aspherical relators of groups acting on trees

Let `w` act on a tree with free edges and locally indicable stabilisers of the vertices, and fix
no vertex.  By the identity theorem the conjugates of `w` satisfy no relations but those that say
how they are conjugated, provided that `w` is no proper power.  Hence, if the kernel of an
extension centralises a lift `r` of `w`, the conjugates of `r` depend only on their images and give
a section over the normal closure of `w`: the element is aspherical.  Asphericity passes from a
subgroup to a group acting on a tree, if the subgroup keeps a part of the tree as in
`TreeAction.normalClosure_inf_le` and the normal closure of the element meets the stabilisers of
its vertices trivially.

## Main results

* `Manifold3.CyclicSurgery.Tower.isAsphericalRelator_of_axis`
* `Manifold3.CyclicSurgery.Tower.IsAsphericalRelator.of_subgroup`
* `Manifold3.CyclicSurgery.Tower.isAsphericalRelator_of_isFreeOnEdges`
* `Manifold3.CyclicSurgery.Tower.isAsphericalRelator_of_invariant`

This file contains lemmas and auxiliary definitions only.
-/

open MulAction TreeSpelling TreeAction

namespace Manifold3.CyclicSurgery.Tower

universe u v

section Axis

variable {G : Type u} [Group G] {E V : Type*} [MulAction G E] [MulAction G V]
  {T : FreeTree G E V} {w : G}

/-- **An element that is primitive on its axis is aspherical.** -/
theorem isAsphericalRelator_of_axis (A : Axis T w) (hA : A.Primitive)
    (hloc : ∀ x : V, IsLocallyIndicable (stabilizer G x)) : IsAsphericalRelator w := by
  intro E' _ π hπ r hr hcomm
  choose l hl using hπ
  -- conjugates of the lift depend only on their images
  have hconj : ∀ a b : E', π a = π b → a * r * a⁻¹ = b * r * b⁻¹ := fun a b h => by
    have hk : Commute (a⁻¹ * b) r := hcomm _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, h,
      inv_mul_cancel])
    calc a * r * a⁻¹ = a * ((a⁻¹ * b) * r * (a⁻¹ * b)⁻¹) * a⁻¹ := by
          rw [hk.eq, mul_inv_cancel_right]
      _ = b * r * b⁻¹ := by group
  let c : G → E' := fun x => l x * r * (l x)⁻¹
  have hc : ∀ x y, c (x * w * x⁻¹ * y) = c x * c y * (c x)⁻¹ := fun x y => by
    rw [show c (x * w * x⁻¹ * y) = (c x * l y) * r * (c x * l y)⁻¹ from
      hconj _ _ (by simp only [c, map_mul, map_inv, hl, hr])]
    simp only [c]
    group
  obtain ⟨σ, hσ, -⟩ := A.existsUnique_hom_normalClosure hA hloc c hc
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
  obtain ⟨h1, h2⟩ : u ∈ Subgroup.normalClosure {r} ∧ π u = 1 := hu
  obtain ⟨hN, hσu⟩ : ∃ h : π u ∈ Subgroup.normalClosure {w}, σ ⟨π u, h⟩ = u :=
    Subgroup.closure_induction
      (p := fun g _ => ∃ h : π g ∈ Subgroup.normalClosure {w}, σ ⟨π g, h⟩ = g)
      (fun g hg => by
        obtain ⟨b, hb, hag⟩ := Group.mem_conjugatesOfSet_iff.1 hg
        obtain ⟨a, rfl⟩ := isConj_iff.1 hag
        obtain rfl : b = r := hb
        have he : π (a * b * a⁻¹) = π a * w * (π a)⁻¹ := by simp [hr]
        exact ⟨he ▸ conj_mem_normalClosure w (π a), (congrArg σ (Subtype.ext he)).trans
          ((hσ (π a)).trans (hconj _ _ (hl (π a))))⟩)
      ⟨by rw [map_one]; exact one_mem _, (congrArg σ (Subtype.ext (map_one π))).trans (map_one σ)⟩
      (fun x y _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨map_mul π x y ▸ mul_mem hx hy,
        (congrArg σ (Subtype.ext (map_mul π x y))).trans
          ((map_mul σ ⟨_, hx⟩ ⟨_, hy⟩).trans (congrArg₂ (· * ·) hx' hy'))⟩)
      (fun x _ ⟨hx, hx'⟩ => ⟨map_inv π x ▸ inv_mem hx,
        (congrArg σ (Subtype.ext (map_inv π x))).trans
          ((map_inv σ ⟨_, hx⟩).trans (congrArg (·⁻¹) hx'))⟩) h1
  rw [← hσu, show (⟨π u, hN⟩ : Subgroup.normalClosure {w}) = 1 from Subtype.ext h2, map_one]

end Axis

/-- An element that moves every vertex of a tree with free edges and locally indicable stabilisers
is aspherical, if it is no proper power. -/
theorem isAsphericalRelator_of_isFreeOnEdges {G : Type u} [Group G] {V : Type v} [MulAction G V]
    {T : SimpleGraph V} (hT : IsFreeOnEdges G T)
    (hloc : ∀ x : V, IsLocallyIndicable (stabilizer G x)) {w : G} (hw : ∀ x : V, w • x ≠ x)
    (hroot : ∀ (r : G) (k : ℕ), w = r ^ k → k ≤ 1) : IsAsphericalRelator w := by
  obtain ⟨x⟩ := hT.isTree.connected.nonempty
  obtain ⟨E, _, ⟨F⟩⟩ :=
    exists_freeTree T hT.isTree hT.adj hT.smul_ne_of_smul_eq hT.eq_one_of_smul_eq
  obtain ⟨A⟩ := F.exists_axis hw x
  obtain ⟨r, B, k, hk, hrk, -, hB⟩ := A.exists_primitive
  obtain rfl : k = 1 := le_antisymm (hroot r k hrk) hk
  obtain rfl : w = r := hrk.trans (pow_one r)
  exact isAsphericalRelator_of_axis B hB hloc

variable {P : Type u} [Group P] {V : Type v} [MulAction P V] {T : SimpleGraph V}
  {G : Subgroup P} {W : Set V}

/-- **Asphericity passes up.**  An element aspherical in a subgroup that keeps a part of a tree is
aspherical in the group, if its normal closure meets the stabilisers there trivially. -/
theorem IsAsphericalRelator.of_subgroup {w : G} (hw : IsAsphericalRelator w) (hT : T.IsTree)
    (hadj : ∀ (p : P) ⦃x y⦄, T.Adj x y → T.Adj (p • x) (p • y))
    (hGW : ∀ g ∈ G, ∀ x ∈ W, g • x ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hR : ∀ x ∈ W, ∀ g : G, g • x = x → g ∈ Subgroup.normalClosure {w} → g = 1) :
    IsAsphericalRelator (w : P) := by
  intro E _ π hπ r hr hcomm
  let : MulAction E V := MulAction.compHom V π
  -- the preimage of the subgroup
  let π' : G.comap π →* G := π.subgroupComap G
  let r' : G.comap π := ⟨r, show π r ∈ G from hr ▸ w.2⟩
  have hmeet : Subgroup.normalClosure {r'} ⊓ π'.ker = ⊥ := hw _ π'
    (π.subgroupComap_surjective_of_surjective G hπ) r' (Subtype.ext hr)
    fun k hk => Subtype.ext (hcomm (k : E) (congrArg Subtype.val (MonoidHom.mem_ker.1 hk)))
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
  obtain ⟨h1, h2⟩ : u ∈ Subgroup.normalClosure {r} ∧ π u = 1 := hu
  let u' : G.comap π := ⟨u, show π u ∈ G from h2.symm ▸ one_mem G⟩
  suffices u' ∈ Subgroup.normalClosure {r'} from
    congrArg Subtype.val (Subgroup.mem_bot.1 (hmeet ▸ ⟨this, Subtype.ext h2⟩ : u' ∈ ⊥))
  refine normalClosure_inf_le (G.comap π) W hT (fun p _ _ h => hadj (π p) h)
    (fun g hg x hx => hGW (π g) hg x hx) hne hWc (fun x y h => ?_)
    (fun x y h hx hy p hpx hpy => hW h hx hy (π p) hpx hpy) {r'} (fun x hx g hgx hg => ?_)
    (by rw [Set.image_singleton]; exact h1)
  · obtain ⟨p, hp⟩ := hmove h
    obtain ⟨e, rfl⟩ := hπ p
    exact ⟨e, hp⟩
  · have hle : Subgroup.normalClosure {r'} ≤ (Subgroup.normalClosure {w}).comap π' :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
        (Subgroup.subset_normalClosure (Subtype.ext hr : π' r' = w)))
    exact Subgroup.mem_bot.1 (hmeet ▸ ⟨hg, hR x hx (π' g) hgx (hle hg)⟩ : g ∈ ⊥)

/-- An element of a subgroup that moves every vertex of the part of the tree kept by it is
aspherical in the group, if it is no proper power in the subgroup. -/
theorem isAsphericalRelator_of_invariant (hT : IsFreeOnEdges P T)
    (hGW : ∀ g ∈ G, ∀ x ∈ W, g • x ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (hloc : ∀ x ∈ W, IsLocallyIndicable (stabilizer G x)) {w : G}
    (hw : ∀ x ∈ W, w • x ≠ x) (hroot : ∀ (r : G) (k : ℕ), w = r ^ k → k ≤ 1) :
    IsAsphericalRelator (w : P) := by
  let act : MulAction G W :=
    { smul := fun g x => ⟨(g : P) • (x : V), hGW _ g.2 _ x.2⟩
      one_smul := fun x => Subtype.ext (one_smul P (x : V))
      mul_smul := fun g h x => Subtype.ext (mul_smul (g : P) (h : P) (x : V)) }
  have hTW : IsFreeOnEdges G (T.induce W) :=
    ⟨⟨{ preconnected := hWc, nonempty := hne.to_subtype }, hT.isTree.isAcyclic.induce W⟩,
      fun g x y h => hT.adj (g : P) h,
      fun g x y h hg => Subtype.ext <| hT.eq_one (g := (g : P)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hg)⟩
  have hlocW : ∀ x : W, IsLocallyIndicable (stabilizer G x) := fun x => by
    rw [show stabilizer G x = stabilizer G (x : V) from Subgroup.ext fun g => Subtype.ext_iff]
    exact hloc x x.2
  have hwW : ∀ x : W, w • x ≠ x := fun x h => hw x x.2 (congrArg Subtype.val h)
  refine (isAsphericalRelator_of_isFreeOnEdges hTW hlocW hwW hroot).of_subgroup hT.isTree hT.adj
    hGW hne hWc hmove hW fun x hx g hgx hg => Subgroup.mem_bot.1
      ((hTW.stabilizer_inf_normalClosure hlocW hwW ⟨x, hx⟩).le ⟨Subtype.ext hgx, hg⟩)

end Manifold3.CyclicSurgery.Tower
