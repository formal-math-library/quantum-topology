/-
Chain-level Shapiro lemma in degrees at most one, with the homotopy.
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Chains with coefficients in functions on orbits

Let a group `π` act on a set `X` and on a module `M`, and choose in each orbit a point, all with
the same stabiliser `S`, with elements `σ x` that carry the chosen points to `x`.  The chains of
`π` with values in `X →₀ M` retract onto those of `S`, one copy for each chosen point: this is
Shapiro's lemma in the degrees `0` and `1`, with explicit maps and homotopies.

* `TwistedAlexanderB.Detection.permRep`: the representation on `X →₀ M`.
* `TwistedAlexanderB.Detection.OrbitSection`: the choices.
* `OrbitSection.θ₀`, `OrbitSection.θ₁`, `OrbitSection.θ₂`: the retraction, a chain map.
* `OrbitSection.place₁`: the inclusion.
* `OrbitSection.θ₀_homotopy`, `OrbitSection.place₁_θ₁`: the homotopies.
-/

noncomputable section

open Finsupp

namespace TwistedAlexanderB.Detection

variable {k π M : Type} [CommRing k] [Group π] [AddCommGroup M] [Module k M]

/-- The boundary of one-chains. -/
def bd₁ (ρ : Representation k π M) : (π →₀ M) →ₗ[k] M :=
  (groupHomology.d₁₀ (Rep.of ρ)).hom

/-- The boundary of two-chains. -/
def bd₂ (ρ : Representation k π M) : (π × π →₀ M) →ₗ[k] (π →₀ M) :=
  (groupHomology.d₂₁ (Rep.of ρ)).hom

theorem bd₁_single (ρ : Representation k π M) (g : π) (m : M) :
    bd₁ ρ (single g m) = ρ g⁻¹ m - m :=
  groupHomology.d₁₀_single (A := Rep.of ρ) g m

theorem bd₂_single (ρ : Representation k π M) (g h : π) (m : M) :
    bd₂ ρ (single (g, h) m) = single h (ρ g⁻¹ m) - single (g * h) m + single g m :=
  groupHomology.d₂₁_single (A := Rep.of ρ) (g, h) m

theorem bd₁_bd₂ (ρ : Representation k π M) (z : π × π →₀ M) : bd₁ ρ (bd₂ ρ z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single p m =>
    obtain ⟨g, h⟩ := p
    simp only [bd₂_single, map_add, map_sub, bd₁_single, mul_inv_rev, map_mul,
      Module.End.mul_apply]
    abel

/-- A map of coefficients that commutes with the actions commutes with the boundary. -/
theorem bd₁_mapRange {M' : Type} [AddCommGroup M'] [Module k M'] {ρ : Representation k π M} {ρ' : Representation k π M'} (f : M →ₗ[k] M')
    (hf : ∀ g m, f (ρ g m) = ρ' g (f m)) (z : π →₀ M) :
    bd₁ ρ' (mapRange.linearMap f z) = f (bd₁ ρ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g m => simp [mapRange.linearMap_apply, bd₁_single, hf]

theorem bd₂_mapRange {M' : Type} [AddCommGroup M'] [Module k M'] {ρ : Representation k π M}
    {ρ' : Representation k π M'} (f : M →ₗ[k] M') (hf : ∀ g m, f (ρ g m) = ρ' g (f m))
    (z : π × π →₀ M) :
    bd₂ ρ' (mapRange.linearMap f z) = mapRange.linearMap f (bd₂ ρ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p m =>
    obtain ⟨g, h⟩ := p
    simp [mapRange.linearMap_apply, bd₂_single, hf, mapRange_add, mapRange_sub]

variable (ρ : Representation k π M) (X : Type) [MulAction π X]

/-- The representation on finitely supported functions on a `π`-set with values in `M`. -/
def permRep : Representation k π (X →₀ M) where
  toFun g := lmapDomain M k (g • ·) ∘ₗ mapRange.linearMap (ρ g)
  map_one' := by
    refine Finsupp.lhom_ext fun x m => ?_
    simp [lmapDomain_apply]
  map_mul' g h := by
    refine Finsupp.lhom_ext fun x m => ?_
    simp [lmapDomain_apply, mul_smul]

theorem permRep_single (g : π) (x : X) (m : M) :
    permRep ρ X g (single x m) = single (g • x) (ρ g m) := by
  simp [permRep, lmapDomain_apply]

/-- A map of sets that commutes with the actions commutes with the permutation action. -/
theorem lmapDomain_permRep {Y : Type} [MulAction π Y] (f : X → Y)
    (hf : ∀ (g : π) x, f (g • x) = g • f x) (g : π) (z : X →₀ M) :
    lmapDomain M k f (permRep ρ X g z) = permRep ρ Y g (lmapDomain M k f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x m => simp [lmapDomain_apply, permRep_single, hf]

/-- A choice of a point in each orbit, all with the stabiliser `S`, and of elements carrying the
chosen point to the others. -/
structure OrbitSection (S : Subgroup π) where
  /-- The chosen point of the orbit. -/
  rep : X → X
  /-- An element carrying it to the point. -/
  carry : X → π
  carry_smul : ∀ x, carry x • rep x = x
  rep_smul : ∀ (g : π) x, rep (g • x) = rep x
  carry_rep : ∀ x, carry (rep x) = 1
  mem_of_smul : ∀ (g : π) x, g • rep x = rep x → g ∈ S
  smul_of_mem : ∀ g ∈ S, ∀ x, g • rep x = rep x

variable {X} {S : Subgroup π} (o : OrbitSection X S)

namespace OrbitSection

theorem rep_rep (x : X) : o.rep (o.rep x) = o.rep x := by
  conv_rhs => rw [← o.carry_smul x, o.rep_smul]

/-- The element of the stabiliser of an edge from `x` to `g⁻¹ • x`. -/
def loop (g : π) (x : X) : S :=
  ⟨(o.carry x)⁻¹ * g * o.carry (g⁻¹ • x), o.mem_of_smul _ x (by
    have h1 : o.rep (g⁻¹ • x) = o.rep x := o.rep_smul _ _
    calc ((o.carry x)⁻¹ * g * o.carry (g⁻¹ • x)) • o.rep x
        = (o.carry x)⁻¹ • g • o.carry (g⁻¹ • x) • o.rep (g⁻¹ • x) := by
          rw [h1, mul_smul, mul_smul]
      _ = o.rep x := by
          rw [o.carry_smul, smul_inv_smul, inv_smul_eq_iff, o.carry_smul])⟩

theorem loop_mul (g h : π) (x : X) : o.loop (g * h) x = o.loop g x * o.loop h (g⁻¹ • x) :=
  Subtype.ext (by simp [loop, mul_smul, mul_assoc])

theorem loop_rep (s : S) (x : X) : o.loop s (o.rep x) = s := by
  refine Subtype.ext ?_
  simp only [loop]
  rw [o.smul_of_mem _ (inv_mem s.2), o.carry_rep, inv_one, one_mul, mul_one]

/-- The retraction in degree zero. -/
def θ₀ : (X →₀ M) →ₗ[k] (X →₀ M) :=
  lsum k fun x => lsingle (o.rep x) ∘ₗ ρ (o.carry x)⁻¹

/-- The retraction in degree one. -/
def θ₁ : (π →₀ X →₀ M) →ₗ[k] (X →₀ S →₀ M) :=
  lsum k fun g => lsum k fun x =>
    lsingle (o.rep x) ∘ₗ lsingle (o.loop g x) ∘ₗ ρ (o.carry x)⁻¹

/-- The retraction in degree two. -/
def θ₂ : (π × π →₀ X →₀ M) →ₗ[k] (X →₀ S × S →₀ M) :=
  lsum k fun p => lsum k fun x =>
    lsingle (o.rep x) ∘ₗ lsingle (o.loop p.1 x, o.loop p.2 (p.1⁻¹ • x)) ∘ₗ ρ (o.carry x)⁻¹

theorem θ₀_single (x : X) (m : M) :
    o.θ₀ ρ (single x m) = single (o.rep x) (ρ (o.carry x)⁻¹ m) := by
  simp [θ₀]

theorem θ₁_single (g : π) (x : X) (m : M) :
    o.θ₁ ρ (single g (single x m)) =
      single (o.rep x) (single (o.loop g x) (ρ (o.carry x)⁻¹ m)) := by
  rw [θ₁, lsum_single, lsum_single]
  rfl

theorem θ₂_single (g h : π) (x : X) (m : M) :
    o.θ₂ ρ (single (g, h) (single x m)) =
      single (o.rep x) (single (o.loop g x, o.loop h (g⁻¹ • x)) (ρ (o.carry x)⁻¹ m)) := by
  rw [θ₂, lsum_single, lsum_single]
  rfl

theorem bd₁_θ₁ (z : π →₀ X →₀ M) :
    mapRange.linearMap (bd₁ (ρ.comp S.subtype)) (o.θ₁ ρ z) =
      o.θ₀ ρ (bd₁ (permRep ρ X) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g w =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [single_add, map_add, ha, hb]
    | single x m =>
      rw [θ₁_single, mapRange.linearMap_apply, mapRange_single, bd₁_single, bd₁_single,
        map_sub (o.θ₀ ρ), permRep_single, θ₀_single, θ₀_single, o.rep_smul, ← single_sub]
      congr 2
      simp only [MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul]
      congr 2
      simp [loop, mul_assoc]

theorem bd₂_θ₂ (z : π × π →₀ X →₀ M) :
    mapRange.linearMap (bd₂ (ρ.comp S.subtype)) (o.θ₂ ρ z) =
      o.θ₁ ρ (bd₂ (permRep ρ X) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p w =>
    obtain ⟨g, h⟩ := p
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [single_add, map_add, ha, hb]
    | single x m =>
      rw [θ₂_single, mapRange.linearMap_apply, mapRange_single, bd₂_single, bd₂_single,
        map_add (o.θ₁ ρ), map_sub (o.θ₁ ρ), permRep_single, θ₁_single, θ₁_single, θ₁_single,
        o.rep_smul, ← loop_mul, ← single_sub, ← single_add]
      congr 4
      simp only [MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul]
      congr 2
      simp [loop, mul_assoc]

/-- The inclusion: it moves the point inside. -/
def place₁ : (X →₀ S →₀ M) →ₗ[k] (π →₀ X →₀ M) :=
  lsum k fun x => mapRange.linearMap (lsingle x) ∘ₗ lmapDomain M k Subtype.val

omit [MulAction π X] in
theorem place₁_single (x : X) (s : S) (m : M) :
    place₁ (k := k) (single x (single s m)) = single (s : π) (single x m) := by
  simp [place₁, lmapDomain_apply]

theorem θ₁_place₁_single (x : X) (s : S) (m : M) :
    o.θ₁ ρ (place₁ (k := k) (single (o.rep x) (single s m))) = single (o.rep x) (single s m) := by
  rw [place₁_single, θ₁_single, rep_rep, loop_rep, o.carry_rep, inv_one, map_one,
    Module.End.one_apply]

/-- The homotopy in degree zero. -/
def homotopy₀ : (X →₀ M) →ₗ[k] (π →₀ X →₀ M) :=
  lsum k fun x => lsingle (o.carry x) ∘ₗ lsingle x

/-- The homotopy in degree one. -/
def homotopy₁ : (π →₀ X →₀ M) →ₗ[k] (π × π →₀ X →₀ M) :=
  lsum k fun g => lsum k fun x =>
    lsingle (o.carry x, (o.loop g x : π)) ∘ₗ lsingle x -
      lsingle (g, o.carry (g⁻¹ • x)) ∘ₗ lsingle x

theorem θ₀_homotopy (y : X →₀ M) :
    o.θ₀ ρ y = y + bd₁ (permRep ρ X) (o.homotopy₀ (k := k) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single x m =>
    have h : o.homotopy₀ (k := k) (single x m) = single (o.carry x) (single x m) := by
      simp [homotopy₀]
    rw [h, bd₁_single, permRep_single, θ₀_single,
      inv_smul_eq_iff.2 (o.carry_smul x).symm]
    abel

theorem place₁_θ₁ (z : π →₀ X →₀ M) :
    place₁ (k := k) (o.θ₁ ρ z) =
      z + bd₂ (permRep ρ X) (o.homotopy₁ (k := k) z) + o.homotopy₀ (k := k) (bd₁ (permRep ρ X) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single g w =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [single_add, map_add, ha, hb]
      abel
    | single x m =>
      have h1 : o.homotopy₁ (k := k) (single g (single x m)) =
          single (o.carry x, (o.loop g x : π)) (single x m) -
            single (g, o.carry (g⁻¹ • x)) (single x m) := by
        rw [homotopy₁, lsum_single, lsum_single]
        rfl
      have h0 : ∀ y (n : M), o.homotopy₀ (k := k) (single y n) = single (o.carry y) (single y n) :=
        fun y n => by simp [homotopy₀]
      have hcl : o.carry x * (o.loop g x : π) = g * o.carry (g⁻¹ • x) := by
        simp [loop, mul_assoc]
      rw [θ₁_single, place₁_single, h1, map_sub, bd₂_single, bd₂_single, bd₁_single, map_sub,
        permRep_single, permRep_single, h0, h0, inv_smul_eq_iff.2 (o.carry_smul x).symm, hcl]
      abel

end OrbitSection

end TwistedAlexanderB.Detection
