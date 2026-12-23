/-
The forms of the boundary components under isomorphisms of piece trees.
-/
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Extension
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.PieceTree
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Forms on colours and on boundary components

Let each colour of a piece tree carry a form on the homomorphisms of its group to the integers,
and each component one on those of its group, the form of a colour being the sum of those of its
components read through the carriers, as the pairing of a boundary component of a manifold is
the sum of the pairings of what a system of discs leaves of it.  A homomorphism of the group of one
component extends to the colour killing the other components, so an isomorphism that multiplies
the forms of the colours by a number multiplies those of the components by the same number.

## Main definitions

* `LowDimensionalTopology.PieceTree.toSub`, `LowDimensionalTopology.PieceTree.IsSum`.

## Main results

* `LowDimensionalTopology.PieceTree.exists_extension`.
* `LowDimensionalTopology.PieceTree.exists_correspondence_pairing`.

This file contains lemmas and auxiliary definitions only.
-/

open MulAction TreeAction

universe u

namespace LowDimensionalTopology.PieceTree

variable {G G' : Type u} [Group G] [Group G'] {ι ι' : Type*} {J : ι → Type*} {J' : ι' → Type*}
  {κ κ' : Type*} (A : PieceTree G ι J κ) (A' : PieceTree G' ι' J' κ')

/-- The components of a colour. -/
abbrev Comp (b : κ) : Type _ := {p : Σ i, J i // A.colour p.1 p.2 = b}

/-- A carrier takes the group of a component into that of its colour. -/
theorem conj_carry_mem {b : κ} (p : A.Comp b) {k : G} (hk : k ∈ A.surf p.1.1 p.1.2) :
    A.carry p.1.1 p.1.2 * k * (A.carry p.1.1 p.1.2)⁻¹ ∈
      A.sub b ⊓ stabilizer G (A.carry p.1.1 p.1.2 • A.vertex p.1.1) := by
  rw [show A.sub b = A.sub (A.colour p.1.1 p.1.2) by rw [p.2], A.inf_stabilizer]
  exact ⟨k, hk, rfl⟩

/-- The homomorphism by which a component enters its colour. -/
def toSub (b : κ) (p : A.Comp b) : A.surf p.1.1 p.1.2 →* A.sub b :=
  ((MulAut.conj (A.carry p.1.1 p.1.2)).toMonoidHom.comp (A.surf p.1.1 p.1.2).subtype).codRestrict
    (A.sub b) fun k => (A.conj_carry_mem p k.2).1

theorem coe_toSub (b : κ) (p : A.Comp b) (k : A.surf p.1.1 p.1.2) :
    (A.toSub b p k : G) = A.carry p.1.1 p.1.2 * k * (A.carry p.1.1 p.1.2)⁻¹ :=
  rfl

/-- **A homomorphism of one component extends to its colour, killing the others.** -/
theorem exists_extension {H : Type*} [CommGroup H] {b : κ} (p : A.Comp b)
    (c : A.surf p.1.1 p.1.2 →* H) :
    ∃ e : A.sub b →* H, e.comp (A.toSub b p) = c ∧
      ∀ q, q ≠ p → e.comp (A.toSub b q) = 1 := by
  classical
  let act : MulAction (A.sub b) (A.part b) :=
    { smul := fun h v => ⟨(h : G) • (v : A.Vertex), A.part_invariant b h h.2 v v.2⟩
      one_smul := fun v => Subtype.ext (one_smul G (v : A.Vertex))
      mul_smul := fun h k v => Subtype.ext (mul_smul (h : G) (k : G) (v : A.Vertex)) }
  have hT : IsFreeOnEdges (A.sub b) (A.graph.induce (A.part b)) :=
    { isTree := ⟨(SimpleGraph.connected_iff _).2
          ⟨A.part_connected b, (A.part_nonempty b).to_subtype⟩,
        A.isFreeOnEdges.isTree.isAcyclic.induce _⟩
      adj := fun h x y hxy => A.isFreeOnEdges.adj (h : G) hxy
      eq_one := fun h x y hxy hs => Subtype.ext <| A.isFreeOnEdges.eq_one (g := (h : G))
        (show A.graph.Adj (x : A.Vertex) y from hxy)
        (congrArg (Sym2.map (Subtype.val : A.part b → A.Vertex)) hs) }
  let v₀ : A.part b := ⟨A.carry p.1.1 p.1.2 • A.vertex p.1.1,
    (congrArg A.part p.2).le (A.carry_mem p.1.1 p.1.2)⟩
  have hmem : ∀ y : A.sub b, y • v₀ = v₀ →
      (A.carry p.1.1 p.1.2)⁻¹ * (y : G) * A.carry p.1.1 p.1.2 ∈ A.surf p.1.1 p.1.2 := by
    intro y hy
    have h : (y : G) ∈ A.sub (A.colour p.1.1 p.1.2) ⊓
        stabilizer G (A.carry p.1.1 p.1.2 • A.vertex p.1.1) :=
      ⟨by rw [p.2]; exact y.2, congrArg Subtype.val hy⟩
    rw [A.inf_stabilizer] at h
    exact mem_map_conj_iff.1 h
  let r : A.sub b → H := fun y => if hy : y • v₀ = v₀ then c ⟨_, hmem y hy⟩ else 1
  have hr : ∀ y z, y • v₀ = v₀ → z • v₀ = v₀ → r (y * z) = r y * r z := by
    intro y z hy hz
    have hyz : (y * z) • v₀ = v₀ := by rw [mul_smul, hz, hy]
    simp only [r, dif_pos hy, dif_pos hz, dif_pos hyz, ← map_mul]
    exact congrArg c (Subtype.ext (by simp [mul_assoc]))
  let pick : A.part b → A.sub b := fun x =>
    if hx : ∃ h : A.sub b, h • v₀ = x then hx.choose else 1
  have hpick : ∀ x, (∃ h : A.sub b, h • v₀ = x) → pick x • v₀ = x := fun x hx => by
    simp only [pick, dif_pos hx]
    exact hx.choose_spec
  let γ : A.sub b → A.part b → H := fun w x =>
    if ∃ h : A.sub b, h • v₀ = x then r ((pick (w • x))⁻¹ * w * pick x) else 1
  have horb : ∀ (w : A.sub b) x, (∃ h : A.sub b, h • v₀ = w • x) ↔ ∃ h : A.sub b, h • v₀ = x :=
    fun w x => ⟨fun ⟨h, hh⟩ => ⟨w⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩,
      fun ⟨h, hh⟩ => ⟨w * h, by rw [mul_smul, hh]⟩⟩
  have hfix : ∀ (w : A.sub b) x, (∃ h : A.sub b, h • v₀ = x) →
      ((pick (w • x))⁻¹ * w * pick x) • v₀ = v₀ := fun w x hx => by
    rw [mul_smul, mul_smul, hpick x hx, inv_smul_eq_iff, hpick _ ((horb w x).2 hx)]
  obtain ⟨e, he⟩ := exists_hom_eq_on_stabilizers hT γ fun w w' x => by
    by_cases hx : ∃ h : A.sub b, h • v₀ = x
    · simp only [γ, if_pos hx, if_pos ((horb w' x).2 hx)]
      rw [← hr _ _ (hfix w _ ((horb w' x).2 hx)) (hfix w' x hx), mul_smul]
      simp [mul_assoc]
    · simp only [γ, if_neg hx, if_neg (mt (horb w' x).1 hx), one_mul]
  refine ⟨e, MonoidHom.ext fun k => ?_, fun q hq => MonoidHom.ext fun k => ?_⟩
  · have hk : A.toSub b p k • v₀ = v₀ := Subtype.ext (A.conj_carry_mem p k.2).2
    have hv : ∃ h : A.sub b, h • v₀ = v₀ := ⟨1, one_smul _ _⟩
    have hi : (pick v₀)⁻¹ • v₀ = v₀ := inv_smul_eq_iff.2 (hpick v₀ hv).symm
    have hcomm : r ((pick v₀)⁻¹ * A.toSub b p k * pick v₀) = r (A.toSub b p k) := by
      have hmid : ((pick v₀)⁻¹ * A.toSub b p k) • v₀ = v₀ := by rw [mul_smul, hk, hi]
      have hone : r 1 = 1 := by
        have h := hr 1 1 (one_smul _ _) (one_smul _ _)
        rw [one_mul] at h
        exact left_eq_mul.1 h
      rw [hr _ _ hmid (hpick v₀ hv), hr _ _ hi hk, mul_right_comm, ← hr _ _ hi (hpick v₀ hv),
        inv_mul_cancel, hone, one_mul]
    rw [MonoidHom.comp_apply, he _ v₀ hk]
    simp only [γ, if_pos hv, hk, hcomm]
    simp only [r, dif_pos hk]
    exact congrArg c (Subtype.ext (by simp [coe_toSub, mul_assoc]))
  · set x : A.part b :=
      ⟨A.carry q.1.1 q.1.2 • A.vertex q.1.1, (congrArg A.part q.2).le (A.carry_mem q.1.1 q.1.2)⟩
    have hk : A.toSub b q k • x = x := Subtype.ext (A.conj_carry_mem q k.2).2
    rw [MonoidHom.comp_apply, he _ x hk, MonoidHom.one_apply]
    refine if_neg ?_
    rintro ⟨h, hh⟩
    have hne : A.sub b ⊓ stabilizer G (x : A.Vertex) ≠ ⊥ := by
      rw [show A.sub b = A.sub (A.colour q.1.1 q.1.2) by rw [q.2]]
      simp only [x]
      rw [A.inf_stabilizer]
      exact fun h => A.surf_ne_bot _ _
        ((Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj _).injective).1 h)
    exact hq (Subtype.ext ((A.part_cover b x x.2 hne).unique
      ⟨q.2, 1, one_mem _, (one_smul _ _).symm⟩ ⟨p.2, h, h.2, congrArg Subtype.val hh.symm⟩))

/-- The forms of the colours are the sums of those of their components. -/
def IsSum (Ω : ∀ b, (A.sub b →* Multiplicative ℤ) → (A.sub b →* Multiplicative ℤ) → ℤ)
    (ω : ∀ i j, (A.surf i j →* Multiplicative ℤ) → (A.surf i j →* Multiplicative ℤ) → ℤ) : Prop :=
  ∀ b c e, Ω b c e = ∑ᶠ p : A.Comp b, ω p.1.1 p.1.2 (c.comp (A.toSub b p)) (e.comp (A.toSub b p))

variable {A A'}

/-- The form of a component is that of its colour on extensions. -/
theorem IsSum.eq_of_comp
    {Ω : ∀ b, (A.sub b →* Multiplicative ℤ) → (A.sub b →* Multiplicative ℤ) → ℤ}
    {ω : ∀ i j, (A.surf i j →* Multiplicative ℤ) → (A.surf i j →* Multiplicative ℤ) → ℤ}
    (hΩ : A.IsSum Ω ω) (h0 : ∀ i j e, ω i j 1 e = 0) {b : κ} (p : A.Comp b)
    {c e : A.sub b →* Multiplicative ℤ} (hc : ∀ q, q ≠ p → c.comp (A.toSub b q) = 1) :
    Ω b c e = ω p.1.1 p.1.2 (c.comp (A.toSub b p)) (e.comp (A.toSub b p)) := by
  rw [hΩ, finsum_eq_single _ p fun q hq => by rw [hc q hq, h0]]

/-- **The forms of the components follow those of the colours**: an isomorphism that carries
colours to conjugates and multiplies their forms by `d` pairs pieces and components, and on the
groups of paired components multiplies the forms by `d`. -/
theorem exists_correspondence_pairing (φ : G ≃* G') (τ : κ ≃ κ') (t : κ → G')
    (hsub : ∀ b, (A.sub b).map φ.toMonoidHom =
      (A'.sub (τ b)).map (MulAut.conj (t b)).toMonoidHom)
    {Ω : ∀ b, (A.sub b →* Multiplicative ℤ) → (A.sub b →* Multiplicative ℤ) → ℤ}
    {ω : ∀ i j, (A.surf i j →* Multiplicative ℤ) → (A.surf i j →* Multiplicative ℤ) → ℤ}
    {Ω' : ∀ b, (A'.sub b →* Multiplicative ℤ) → (A'.sub b →* Multiplicative ℤ) → ℤ}
    {ω' : ∀ i j, (A'.surf i j →* Multiplicative ℤ) → (A'.surf i j →* Multiplicative ℤ) → ℤ}
    (hΩ : A.IsSum Ω ω) (hΩ' : A'.IsSum Ω' ω') (h0 : ∀ i j e, ω i j 1 e = 0)
    (h0' : ∀ i j e, ω' i j 1 e = 0) (d : ℤ)
    (hd : ∀ b (Φ : A.sub b →* A'.sub (τ b)), (∀ x, (Φ x : G') = (t b)⁻¹ * φ x * t b) →
      ∀ c e, Ω b (c.comp Φ) (e.comp Φ) = d * Ω' (τ b) c e) :
    ∃ (π : ι ≃ ι') (σ : ∀ i, J i ≃ J' (π i)) (a : ι → G') (s : ∀ i, J i → G'),
      (∀ i, (stabilizer G (A.vertex i)).map φ.toMonoidHom =
        (stabilizer G' (A'.vertex (π i))).map (MulAut.conj (a i)).toMonoidHom) ∧
      (∀ i j, A'.colour (π i) (σ i j) = τ (A.colour i j)) ∧
      (∀ i j, s i j ∈ stabilizer G' (A'.vertex (π i))) ∧
      (∀ i j, (A.surf i j).map φ.toMonoidHom =
        (A'.surf (π i) (σ i j)).map (MulAut.conj (a i * s i j)).toMonoidHom) ∧
      ∀ i j (Ψ : A.surf i j →* A'.surf (π i) (σ i j)),
        (∀ k, (Ψ k : G') = (a i * s i j)⁻¹ * φ k * (a i * s i j)) →
          ∀ c e, ω i j (c.comp Ψ) (e.comp Ψ) = d * ω' (π i) (σ i j) c e := by
  obtain ⟨π, σ, a, s, hstab, hcol, hs, hsurf, hlink⟩ := A.exists_correspondence A' φ τ t hsub
  refine ⟨π, σ, a, s, hstab, hcol, hs, hsurf, fun i j Ψ hΨ c e => ?_⟩
  set b := A.colour i j with hb
  have hΦmem : ∀ x : A.sub b, (t b)⁻¹ * φ x * t b ∈ A'.sub (τ b) := fun x =>
    mem_map_conj_iff.1 ((hsub b).le ⟨x, x.2, rfl⟩)
  let Φ : A.sub b →* A'.sub (τ b) :=
    MonoidHom.mk' (fun x => ⟨_, hΦmem x⟩) fun x y => Subtype.ext (by simp [mul_assoc])
  let p : A.Comp b := ⟨⟨i, j⟩, rfl⟩
  let push : A.Comp b → A'.Comp (τ b) := fun q =>
    ⟨⟨π q.1.1, σ q.1.1 q.1.2⟩, (hcol q.1.1 q.1.2).trans (congrArg τ q.2)⟩
  have hpush : Function.Injective push := by
    rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ h
    have h' := congrArg Subtype.val h
    simp only [push] at h'
    obtain ⟨hi, hj⟩ := Sigma.mk.inj h'
    obtain rfl := π.injective hi
    obtain rfl := (σ i₁).injective (eq_of_heq hj)
    rfl
  obtain ⟨c', hc', hc0⟩ := A'.exists_extension (push p) c
  obtain ⟨e', he', -⟩ := A'.exists_extension (push p) e
  -- a component enters the colour through the image of its partner
  have hval : ∀ (q : A.Comp b) (x : A'.sub (τ b) →* Multiplicative ℤ) (k : A.surf q.1.1 q.1.2),
      ∃ k' : A'.surf (π q.1.1) (σ q.1.1 q.1.2),
        (k' : G') = (a q.1.1 * s q.1.1 q.1.2)⁻¹ * φ k * (a q.1.1 * s q.1.1 q.1.2) ∧
          x (Φ (A.toSub b q k)) = x (A'.toSub (τ b) (push q) k') := by
    intro q x k
    obtain ⟨h, hh, heq⟩ := hlink q.1.1 q.1.2
    rw [q.2] at hh heq
    refine ⟨⟨_, mem_map_conj_iff.1 ((hsurf q.1.1 q.1.2).le ⟨k, k.2, rfl⟩)⟩, rfl, ?_⟩
    set k' : A'.surf (π q.1.1) (σ q.1.1 q.1.2) :=
      ⟨_, mem_map_conj_iff.1 ((hsurf q.1.1 q.1.2).le ⟨k, k.2, rfl⟩)⟩
    have : Φ (A.toSub b q k) = ⟨h, hh⟩ * A'.toSub (τ b) (push q) k' * ⟨h, hh⟩⁻¹ := by
      apply Subtype.ext
      show (t b)⁻¹ * φ (A.carry q.1.1 q.1.2 * k * (A.carry q.1.1 q.1.2)⁻¹) * t b =
        h * (A'.carry (π q.1.1) (σ q.1.1 q.1.2) * ((a q.1.1 * s q.1.1 q.1.2)⁻¹ * φ k *
          (a q.1.1 * s q.1.1 q.1.2)) * (A'.carry (π q.1.1) (σ q.1.1 q.1.2))⁻¹) * h⁻¹
      rw [map_mul, map_mul, map_inv, eq_mul_inv_of_mul_eq heq]
      simp [mul_assoc]
    rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have hcomp : ∀ x : A'.sub (τ b) →* Multiplicative ℤ,
      (x.comp Φ).comp (A.toSub b p) = (x.comp (A'.toSub (τ b) (push p))).comp Ψ := fun x => by
    ext k
    obtain ⟨k', hk', hx⟩ := hval p x k
    simp only [MonoidHom.comp_apply, hx]
    rw [show k' = Ψ k from Subtype.ext (hk'.trans (hΨ k).symm)]
  have hzero : ∀ q, q ≠ p → (c'.comp Φ).comp (A.toSub b q) = 1 := fun q hq => by
    ext k
    obtain ⟨k', -, hx⟩ := hval q c' k
    simp only [MonoidHom.comp_apply, hx, MonoidHom.one_apply]
    exact DFunLike.congr_fun (hc0 _ fun h => hq (hpush h)) k'
  have h1 := hΩ.eq_of_comp h0 p (e := e'.comp Φ) hzero
  rw [hcomp, hcomp, hc', he', hd b Φ (fun _ => rfl), hΩ'.eq_of_comp h0' (push p) hc0,
    hc', he'] at h1
  exact h1.symm

end LowDimensionalTopology.PieceTree
