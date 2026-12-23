/-
The first homology of a group acting on a tree with one orbit of edges and one of vertices.
-/
import Canon.Lemmas.TwistedAlexander.Detection.OrbitChains
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# First homology along a tree with one orbit of edges

Let a group `π` act on a tree with one orbit of edges and one of vertices, let `e` be an edge from
`v` to `τ • v`, with stabiliser `A`, and let `B` be the stabiliser of `v`.  For coefficients `M`
the end of the Mayer–Vietoris sequence is

`H₁(A; M) → H₁(B; M) → H₁(π; M) → H₀(A; M) → H₀(B; M)`,

where the maps from `A` to `B` are the difference of `a ↦ τ⁻¹ a τ`, `m ↦ τ⁻¹ m` and of the
inclusion.  It is proved on chains, and only as far as the last map is injective.

* `TwistedAlexanderB.Detection.exists_cycle_of_tree`: `H₁(B; M) → H₁(π; M)` is onto.
* `TwistedAlexanderB.Detection.exists_edgeChain_of_tree`: its kernel comes from `A`.
* `TwistedAlexanderB.Detection.edgeDiff_mem_boundaries`: the difference dies in `π`.
-/

noncomputable section

open Finsupp MulAction

namespace TwistedAlexanderB.Detection

variable {k π M : Type} [CommRing k] [Group π] [AddCommGroup M] [Module k M]
  (ρ : Representation k π M)

/-- The data of an orbit of edges: the subgroups, the element `τ`, and that it conjugates the one
into the other. -/
structure EdgeData (A B : Subgroup π) where
  /-- The element carrying one end to the other. -/
  τ : π
  le : A ≤ B
  conj_mem : ∀ a ∈ A, τ⁻¹ * a * τ ∈ B

variable {A B : Subgroup π} (D : EdgeData A B)

/-- The homomorphism `a ↦ τ⁻¹ a τ` from `A` to `B`. -/
def EdgeData.conjHom : A →* B where
  toFun a := ⟨D.τ⁻¹ * a * D.τ, D.conj_mem _ a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

/-- The difference of the two maps on one-chains. -/
def edgeDiff : (A →₀ M) →ₗ[k] (B →₀ M) :=
  lmapDomain M k D.conjHom ∘ₗ mapRange.linearMap (ρ D.τ⁻¹) -
    lmapDomain M k (Subgroup.inclusion D.le)

theorem edgeDiff_single (a : A) (m : M) :
    edgeDiff ρ D (single a m) =
      single (D.conjHom a) (ρ D.τ⁻¹ m) - single (Subgroup.inclusion D.le a) m := by
  simp [edgeDiff, lmapDomain_apply]

/-- Chains of a subgroup as chains of the group. -/
theorem bd₁_lmapDomain (S : Subgroup π) (z : S →₀ M) :
    bd₁ ρ (lmapDomain M k Subtype.val z) = bd₁ (ρ.comp S.subtype) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s m => simp [lmapDomain_apply, bd₁_single]

theorem bd₂_lmapDomain (S : Subgroup π) (z : S × S →₀ M) :
    lmapDomain M k Subtype.val (bd₂ (ρ.comp S.subtype) z) =
      bd₂ ρ (lmapDomain M k (Prod.map Subtype.val Subtype.val) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p m =>
    obtain ⟨s, t⟩ := p
    simp [lmapDomain_apply, bd₂_single, mapDomain_add, mapDomain_sub]

/-- The difference of the two maps sends cycles to boundaries of the whole group. -/
theorem edgeDiff_mem_boundaries {w : A →₀ M} (hw : bd₁ (ρ.comp A.subtype) w = 0) :
    lmapDomain M k Subtype.val (edgeDiff ρ D w) ∈ LinearMap.range (bd₂ ρ) := by
  let F : (A →₀ M) →ₗ[k] (π →₀ M) :=
    lmapDomain M k Subtype.val ∘ₗ edgeDiff ρ D -
      lsingle D.τ ∘ₗ bd₁ (ρ.comp A.subtype)
  have h : ∀ z, F z ∈ LinearMap.range (bd₂ ρ) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single a m =>
      refine ⟨single (D.τ, D.τ⁻¹ * a * D.τ) m - single ((a : π), D.τ) m, ?_⟩
      simp only [F, map_sub, bd₂_single, LinearMap.sub_apply, LinearMap.comp_apply,
        edgeDiff_single, bd₁_single, lmapDomain_apply, mapDomain_single,
        lsingle_apply, EdgeData.conjHom, MonoidHom.coe_mk, OneHom.coe_mk,
        Subgroup.coe_inclusion, MonoidHom.comp_apply, Subgroup.coe_subtype,
        InvMemClass.coe_inv, mul_assoc, mul_inv_cancel_left]
      abel
  simpa [F, hw] using h w

section Tree

variable {V E : Type} [MulAction π V] [MulAction π E] (s t : E → V)

/-- The boundary of the chains of the tree. -/
private def treeBd : (E →₀ M) →ₗ[k] (V →₀ M) :=
  lmapDomain M k t - lmapDomain M k s

private def treeAug : (V →₀ M) →ₗ[k] M := lsum k fun _ => LinearMap.id

private theorem treeBd_single (e : E) (m : M) :
    treeBd (k := k) s t (single e m) = single (t e) m - single (s e) m := by
  simp [treeBd, lmapDomain_apply]

private theorem treeBd_injective
    (hpot : ∀ F : E → ℤ, ∃ P : V → ℤ, ∀ e, P (t e) - P (s e) = F e) :
    Function.Injective (treeBd (k := k) (M := M) s t) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  ext e
  obtain ⟨P, hP⟩ := hpot fun f => if f = e then 1 else 0
  let Φ : (V →₀ M) →ₗ[k] M := lsum k fun v => (P v : k) • LinearMap.id
  have h : ∀ z : E →₀ M, Φ (treeBd (k := k) s t z) = z e := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Finsupp.add_apply]
    | single f m =>
      have := congrArg (fun n : ℤ => (n : k) • m) (hP f)
      rw [treeBd_single, map_sub, single_apply]
      simp only [Φ, lsum_single, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← sub_smul, ← Int.cast_sub]
      simpa using this
  rw [← h y, hy, map_zero, Finsupp.zero_apply]

private theorem exists_treeBd_eq
    (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
    (v₀ : V) {x : V →₀ M} (hx : treeAug (k := k) x = 0) :
    ∃ y, treeBd (k := k) s t y = x := by
  let R := LinearMap.range (treeBd (k := k) (M := M) s t)
  have hA : ∀ v, ∀ m, single v m - single v₀ m ∈ R := fun v => by
    refine hconn {v | ∀ m, single v m - single v₀ m ∈ R} (fun e => ?_) v₀ (fun m => by simp) v
    have hd : ∀ m : M, single (t e) m - single (s e) m ∈ R := fun m =>
      ⟨single e m, treeBd_single s t e m⟩
    exact ⟨fun h m => by simpa using R.add_mem (hd m) (h m),
      fun h m => by simpa using R.sub_mem (h m) (hd m)⟩
  have key : ∀ z : V →₀ M, z - single v₀ (treeAug (k := k) z) ∈ R := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, single_add, add_sub_add_comm]
      exact R.add_mem ha hb
    | single v m => simpa [treeAug] using hA v m
  simpa [hx, R] using key x

private theorem treeBd_permRep (hs : ∀ (g : π) e, s (g • e) = g • s e)
    (ht : ∀ (g : π) e, t (g • e) = g • t e) (g : π) (y : E →₀ M) :
    treeBd (k := k) s t (permRep ρ E g y) = permRep ρ V g (treeBd (k := k) s t y) := by
  simp only [treeBd, LinearMap.sub_apply, map_sub, lmapDomain_permRep ρ E s hs,
    lmapDomain_permRep ρ E t ht]

private theorem treeAug_permRep (g : π) (z : V →₀ M) :
    treeAug (k := k) (permRep ρ V g z) = ρ g (treeAug (k := k) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single v m => simp [treeAug, permRep_single]

variable (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
  (hpot : ∀ F : E → ℤ, ∃ P : V → ℤ, ∀ e, P (t e) - P (s e) = F e)
  (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
  (hV : ∀ v w : V, ∃ g : π, g • v = w) (hE : ∀ e f : E, ∃ g : π, g • e = f)
  (e₀ : E) (hA : A = stabilizer π e₀) (hB : B = stabilizer π (s e₀))
  (hτ : D.τ • s e₀ = t e₀)

include hE hA in
private theorem exists_edgeSection :
    ∃ o : OrbitSection E A, ∀ e, o.rep e = e₀ := by
  classical
  choose σ hσ using hE e₀
  refine ⟨{ rep := fun _ => e₀
            carry := fun e => if e = e₀ then 1 else σ e
            carry_smul := fun e => ?_
            rep_smul := fun _ _ => rfl
            carry_rep := fun _ => if_pos rfl
            mem_of_smul := fun g _ hg => hA ▸ mem_stabilizer_iff.2 hg
            smul_of_mem := fun g hg _ => mem_stabilizer_iff.1 (hA ▸ hg) }, fun _ => rfl⟩
  split_ifs with h
  exacts [by rw [one_smul, h], hσ e]

omit [MulAction π E] in
include hpot hV hB hτ in
private theorem exists_vertexSection :
    ∃ o : OrbitSection V B, (∀ v, o.rep v = s e₀) ∧ o.carry (s e₀) = 1 ∧
      o.carry (t e₀) = D.τ := by
  classical
  have hne : t e₀ ≠ s e₀ := fun h => by
    obtain ⟨P, hP⟩ := hpot fun _ => 1
    simpa [h] using hP e₀
  choose σ hσ using hV (s e₀)
  refine ⟨{ rep := fun _ => s e₀
            carry := fun v => if v = s e₀ then 1 else if v = t e₀ then D.τ else σ v
            carry_smul := fun v => ?_
            rep_smul := fun _ _ => rfl
            carry_rep := fun _ => if_pos rfl
            mem_of_smul := fun g _ hg => hB ▸ mem_stabilizer_iff.2 hg
            smul_of_mem := fun g hg _ => mem_stabilizer_iff.1 (hB ▸ hg) },
    fun _ => rfl, if_pos rfl, ?_⟩
  · split_ifs with h h'
    exacts [by rw [one_smul, h], by rw [h', hτ], hσ v]
  · show (if t e₀ = s e₀ then 1 else if t e₀ = t e₀ then D.τ else σ (t e₀)) = D.τ
    rw [if_neg hne, if_pos rfl]

private theorem bd₁_place₁_single {X : Type} [MulAction π X] {S : Subgroup π} {x₀ : X}
    (hS : ∀ g ∈ S, g • x₀ = x₀) (z : S →₀ M) :
    bd₁ (permRep ρ X) (OrbitSection.place₁ (k := k) (single x₀ z)) =
      single x₀ (bd₁ (ρ.comp S.subtype) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [single_add, map_add, ha, hb]
  | single g n =>
    rw [OrbitSection.place₁_single, bd₁_single, permRep_single, bd₁_single, single_sub,
      hS _ (inv_mem g.2)]
    simp

omit [MulAction π V] in
private theorem mapRange_treeAug_place₁_single {S : Subgroup π} (v : V) (z : S →₀ M) :
    mapRange.linearMap (treeAug (k := k)) (OrbitSection.place₁ (k := k) (single v z)) =
      lmapDomain M k Subtype.val z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [single_add, map_add, ha, hb]
  | single g n => simp [OrbitSection.place₁_single, lmapDomain_apply, treeAug]

private theorem θ₀_eq_single {X : Type} [MulAction π X] {S : Subgroup π} (o : OrbitSection X S)
    {x₀ : X} (ho : ∀ x, o.rep x = x₀) (y : X →₀ M) :
    o.θ₀ ρ y = single x₀ (o.θ₀ ρ y x₀) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, single_add, ← ha, ← hb]
  | single x n => rw [OrbitSection.θ₀_single, ho, single_eq_same]

private theorem θ₁_eq_single {X : Type} [MulAction π X] {S : Subgroup π} (o : OrbitSection X S)
    {x₀ : X} (ho : ∀ x, o.rep x = x₀) (z : π →₀ X →₀ M) :
    o.θ₁ ρ z = single x₀ (o.θ₁ ρ z x₀) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, single_add, ← ha, ← hb]
  | single g u =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [single_add, map_add, Finsupp.add_apply, single_add, ← ha, ← hb]
    | single x n => rw [OrbitSection.θ₁_single, ho, single_eq_same]

private theorem θ₁_place₁_eq {X : Type} [MulAction π X] {S : Subgroup π} (o : OrbitSection X S)
    {x₀ : X} (ho : ∀ x, o.rep x = x₀) (z : S →₀ M) :
    o.θ₁ ρ (OrbitSection.place₁ (k := k) (single x₀ z)) x₀ = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [single_add, map_add, Finsupp.add_apply, ha, hb]
  | single g n => rw [← ho x₀, OrbitSection.θ₁_place₁_single, single_eq_same]

include hconn in
omit [Group π] [MulAction π V] [MulAction π E] in
private theorem exists_mapRange_treeBd_eq (v₀ : V) {d : π →₀ V →₀ M}
    (hd : mapRange.linearMap (treeAug (k := k)) d = 0) :
    ∃ u : π →₀ E →₀ M, mapRange.linearMap (treeBd (k := k) s t) u = d := by
  classical
  choose lift hlift using fun g : π => exists_treeBd_eq (k := k) s t hconn v₀ (x := d g)
    (by simpa using congrArg (fun f : π →₀ M => f g) hd)
  refine ⟨Finsupp.onFinset d.support (fun g => if d g = 0 then 0 else lift g)
    (fun g hg => mem_support_iff.2 fun h => hg (if_pos h)), Finsupp.ext fun g => ?_⟩
  rw [mapRange.linearMap_apply, mapRange_apply, onFinset_apply]
  split_ifs with h
  · rw [map_zero, h]
  · exact hlift g

include hs ht hA in
private theorem θ₁_treeBd_place₁ (oV : OrbitSection V B) (hoV : ∀ v, oV.rep v = s e₀)
    (hoV₁ : oV.carry (s e₀) = 1) (hoVτ : oV.carry (t e₀) = D.τ) (w : A →₀ M) :
    oV.θ₁ ρ (mapRange.linearMap (treeBd (k := k) s t)
      (OrbitSection.place₁ (k := k) (single e₀ w))) (s e₀) = edgeDiff ρ D w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [single_add, map_add, Finsupp.add_apply, ha, hb]
  | single a n =>
    have ha : (a : π)⁻¹ • e₀ = e₀ := mem_stabilizer_iff.1 (inv_mem (hA ▸ a.2))
    rw [OrbitSection.place₁_single, mapRange.linearMap_apply, mapRange_single, treeBd_single,
      single_sub, map_sub, Finsupp.sub_apply, edgeDiff_single, OrbitSection.θ₁_single,
      OrbitSection.θ₁_single, hoV, hoV, single_eq_same, single_eq_same, hoV₁, hoVτ, inv_one,
      map_one, Module.End.one_apply]
    congr 2 <;> refine Subtype.ext ?_
    · simp only [OrbitSection.loop, EdgeData.conjHom, MonoidHom.coe_mk, OneHom.coe_mk,
        ← ht, ha, hoVτ]
    · simp only [OrbitSection.loop, ← hs, ha, hoV₁, inv_one, one_mul, mul_one,
        Subgroup.coe_inclusion]

include hs ht hpot hconn hV hE hA hB hτ in
/-- **`H₁(B; M) → H₁(π; M)` is onto** when `H₀(A; M) → H₀(B; M)` is injective. -/
theorem exists_cycle_of_tree
    (hinj : ∀ m, ρ D.τ⁻¹ m - m ∈ LinearMap.range (bd₁ (ρ.comp B.subtype)) →
      m ∈ LinearMap.range (bd₁ (ρ.comp A.subtype)))
    {z : π →₀ M} (hz : bd₁ ρ z = 0) :
    ∃ x : B →₀ M, bd₁ (ρ.comp B.subtype) x = 0 ∧
      lmapDomain M k Subtype.val x - z ∈ LinearMap.range (bd₂ ρ) := by
  obtain ⟨oE, hoE⟩ := exists_edgeSection hE e₀ hA
  obtain ⟨oV, hoV, hoV₁, hoVτ⟩ := exists_vertexSection D s t hpot hV e₀ hB hτ
  let up := mapRange.linearMap (α := π) (lsingle (R := k) (M := M) (s e₀))
  let down := mapRange.linearMap (α := π) (treeAug (k := k) (M := M) (V := V))
  have hdu : ∀ w, down (up w) = w := fun w => by
    ext g; simp [down, up, treeAug]
  -- the boundary of the lift comes from an edge chain
  have h1 : treeAug (k := k) (bd₁ (permRep ρ V) (up z)) = 0 := by
    rw [← bd₁_mapRange (treeAug (k := k) (M := M) (V := V))
      (fun g w => treeAug_permRep ρ g w), hdu, hz]
  obtain ⟨y, hy⟩ := exists_treeBd_eq s t hconn (s e₀) h1
  -- it is a boundary
  set m := oE.θ₀ ρ y e₀ with hm
  have hy0 : oE.θ₀ ρ y = single e₀ m := θ₀_eq_single ρ oE hoE y
  have hval : ∀ w : π →₀ V →₀ M, oV.θ₀ ρ (bd₁ (permRep ρ V) w) (s e₀) ∈
      LinearMap.range (bd₁ (ρ.comp B.subtype)) := fun w => by
    rw [← OrbitSection.bd₁_θ₁, mapRange.linearMap_apply, mapRange_apply]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hinj m (by
    have e1 : ρ D.τ⁻¹ m - m = oV.θ₀ ρ (treeBd (k := k) s t (single e₀ m)) (s e₀) := by
      rw [treeBd_single, map_sub, OrbitSection.θ₀_single, OrbitSection.θ₀_single, hoV, hoV,
        hoV₁, hoVτ, inv_one, map_one]
      simp
    rw [e1, ← hy0, OrbitSection.θ₀_homotopy ρ oE, map_add, hy, map_add, Finsupp.add_apply,
      ← bd₁_mapRange (treeBd (k := k) s t) fun g x => treeBd_permRep ρ s t hs ht g x]
    exact Submodule.add_mem _ (hval _) (hval _))
  -- correct the lift
  let w' : π →₀ E →₀ M :=
    OrbitSection.place₁ (k := k) (single e₀ w) - oE.homotopy₀ (k := k) y
  have hw' : bd₁ (permRep ρ E) w' = y := by
    rw [map_sub, bd₁_place₁_single ρ (fun g hg => mem_stabilizer_iff.1 (hA ▸ hg)), hw, ← hy0,
      OrbitSection.θ₀_homotopy]
    abel
  let z' := up z - mapRange.linearMap (treeBd (k := k) s t) w'
  have hz' : bd₁ (permRep ρ V) z' = 0 := by
    rw [map_sub, bd₁_mapRange _ fun g x => treeBd_permRep ρ s t hs ht g x, hw', hy, sub_self]
  refine ⟨oV.θ₁ ρ z' (s e₀), ?_, ?_⟩
  · have h := congrArg (fun f : V →₀ M => f (s e₀)) (OrbitSection.bd₁_θ₁ ρ oV z')
    simpa [hz'] using h
  · have h3 : down z' = z := by
      rw [map_sub, hdu]
      have : down (mapRange.linearMap (treeBd (k := k) s t) w') = 0 := by
        refine Finsupp.ext fun g => ?_
        have haug : ∀ y : E →₀ M, treeAug (k := k) (treeBd (k := k) s t y) = 0 := fun y => by
          induction y using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb, add_zero]
          | single e n => rw [treeBd_single, map_sub]; simp [treeAug]
        simp [down, haug]
      rw [this, sub_zero]
    rw [← mapRange_treeAug_place₁_single (k := k) (s e₀) (oV.θ₁ ρ z' (s e₀)),
      ← θ₁_eq_single ρ oV hoV, OrbitSection.place₁_θ₁, hz', map_zero, add_zero, map_add]
    change down z' + _ - z ∈ _
    rw [h3, add_sub_cancel_left, ← bd₂_mapRange _ fun g x => treeAug_permRep ρ g x]
    exact ⟨_, rfl⟩

include hs ht hpot hconn hV hE hA hB hτ in
/-- **The kernel of `H₁(B; M) → H₁(π; M)` comes from the edge.** -/
theorem exists_edgeChain_of_tree {x : B →₀ M} (hx : bd₁ (ρ.comp B.subtype) x = 0)
    (hbd : lmapDomain M k Subtype.val x ∈ LinearMap.range (bd₂ ρ)) :
    ∃ w : A →₀ M, bd₁ (ρ.comp A.subtype) w = 0 ∧
      x - edgeDiff ρ D w ∈ LinearMap.range (bd₂ (ρ.comp B.subtype)) := by
  obtain ⟨oE, hoE⟩ := exists_edgeSection hE e₀ hA
  obtain ⟨oV, hoV, hoV₁, hoVτ⟩ := exists_vertexSection D s t hpot hV e₀ hB hτ
  obtain ⟨c, hc⟩ := hbd
  let ηx := OrbitSection.place₁ (k := k) (single (s e₀) x)
  let d := ηx - bd₂ (permRep ρ V) (mapRange.linearMap (lsingle (R := k) (M := M) (s e₀)) c)
  have haug : mapRange.linearMap (treeAug (k := k) (M := M) (V := V)) d = 0 := by
    have h2 : mapRange.linearMap (treeAug (k := k) (M := M) (V := V))
        (mapRange.linearMap (lsingle (R := k) (M := M) (s e₀)) c) = c := by
      ext p; simp [treeAug]
    rw [map_sub, ← bd₂_mapRange _ fun g x => treeAug_permRep ρ g x,
      mapRange_treeAug_place₁_single, h2, hc, sub_self]
  -- an edge chain with boundary `d`
  obtain ⟨u, hu⟩ := exists_mapRange_treeBd_eq s t hconn (s e₀) haug
  have hux : bd₁ (permRep ρ E) u = 0 := by
    apply treeBd_injective (k := k) s t hpot
    rw [map_zero, ← bd₁_mapRange _ fun g y => treeBd_permRep ρ s t hs ht g y, hu, map_sub,
      bd₁_bd₂, sub_zero, bd₁_place₁_single ρ (fun g hg => mem_stabilizer_iff.1 (hB ▸ hg)), hx,
      single_zero]
  -- read at the vertex
  refine ⟨oE.θ₁ ρ u e₀, ?_, ?_⟩
  · have h := congrArg (fun f : E →₀ M => f e₀) (OrbitSection.bd₁_θ₁ ρ oE u)
    simpa [hux] using h
  let read : (π →₀ V →₀ M) →ₗ[k] (B →₀ M) := lapply (s e₀) ∘ₗ oV.θ₁ ρ
  have hread : ∀ c, read (bd₂ (permRep ρ V) c) ∈ LinearMap.range (bd₂ (ρ.comp B.subtype)) :=
    fun c => by
      simp only [read, LinearMap.comp_apply, lapply_apply, ← OrbitSection.bd₂_θ₂,
        mapRange.linearMap_apply, mapRange_apply]
      exact ⟨_, rfl⟩
  have hx' : read ηx = x := θ₁_place₁_eq ρ oV hoV x
  have h := congrArg read (congrArg (mapRange.linearMap (treeBd (k := k) s t))
    (OrbitSection.place₁_θ₁ ρ oE u))
  rw [θ₁_eq_single ρ oE hoE u, hux, map_zero, add_zero, map_add, hu, map_add,
    ← bd₂_mapRange _ fun g y => treeBd_permRep ρ s t hs ht g y] at h
  rw [show edgeDiff ρ D (oE.θ₁ ρ u e₀) = _ from
    (θ₁_treeBd_place₁ ρ D s t hs ht e₀ hA oV hoV hoV₁ hoVτ _).symm]
  rw [show ∀ z, oV.θ₁ ρ z (s e₀) = read z from fun _ => rfl, h, map_sub, hx']
  rw [sub_add_eq_sub_sub, sub_sub_cancel]
  exact Submodule.sub_mem _ (hread _) (hread _)

end Tree

end TwistedAlexanderB.Detection
