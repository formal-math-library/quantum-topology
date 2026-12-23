/-
A circle which does not separate a closed surface is not zero in the homology modulo a prime.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.PresentedGroup

/-!
# A non-separating collar is detected in abelian quotients

Let `X` have the fundamental group `⟨a₀, b₀, … | [a₀, b₀] ⋯⟩` of a closed surface and let `Φ` be
an embedded collar `Circle × ℝ` with connected complement of the core.  If every homomorphism to
`ℤ / p` killed the core, then the crossing homomorphism `ψ`, zero off the core and one on the
crossing loop, would extend, together with every homomorphism `b`, to a homomorphism to the group
of unitriangular `3 × 3` matrices over `ℤ / p`.  This is impossible, since the intersection form
read off the relator is nondegenerate.  So some homomorphism to `ℤ / p` is not trivial on the core.

## Main result

* `Surface.FiniteOrderSimple.exists_monoidHom_zmod_ne_one_of_collar`
-/

open Set Topology Multiplicative

namespace Surface

namespace FiniteOrderSimple

/-- The group of unitriangular `3 × 3` matrices over a commutative ring, by its three entries. -/
@[ext]
structure Unitriangular (R : Type*) where
  /-- The first entry above the diagonal. -/
  fst : R
  /-- The second entry above the diagonal. -/
  snd : R
  /-- The corner entry. -/
  corner : R

namespace Unitriangular

variable {R : Type*} [CommRing R]

instance : Mul (Unitriangular R) :=
  ⟨fun g h => ⟨g.fst + h.fst, g.snd + h.snd, g.corner + h.corner + g.fst * h.snd⟩⟩

instance : One (Unitriangular R) := ⟨⟨0, 0, 0⟩⟩

instance : Inv (Unitriangular R) :=
  ⟨fun g => ⟨-g.fst, -g.snd, -g.corner + g.fst * g.snd⟩⟩

/-- The first entry of a product. -/
@[simp] theorem mul_fst (g h : Unitriangular R) : (g * h).fst = g.fst + h.fst := rfl

/-- The second entry of a product. -/
@[simp] theorem mul_snd (g h : Unitriangular R) : (g * h).snd = g.snd + h.snd := rfl

/-- The corner of a product. -/
@[simp] theorem mul_corner (g h : Unitriangular R) :
    (g * h).corner = g.corner + h.corner + g.fst * h.snd := rfl

/-- The first entry of the unit. -/
@[simp] theorem one_fst : (1 : Unitriangular R).fst = 0 := rfl

/-- The second entry of the unit. -/
@[simp] theorem one_snd : (1 : Unitriangular R).snd = 0 := rfl

/-- The corner of the unit. -/
@[simp] theorem one_corner : (1 : Unitriangular R).corner = 0 := rfl

/-- The first entry of an inverse. -/
@[simp] theorem inv_fst (g : Unitriangular R) : g⁻¹.fst = -g.fst := rfl

/-- The second entry of an inverse. -/
@[simp] theorem inv_snd (g : Unitriangular R) : g⁻¹.snd = -g.snd := rfl

/-- The corner of an inverse. -/
@[simp] theorem inv_corner (g : Unitriangular R) :
    g⁻¹.corner = -g.corner + g.fst * g.snd := rfl

instance : Group (Unitriangular R) where
  mul_assoc a b c := by
    ext
    · simp [add_assoc]
    · simp [add_assoc]
    · simp; ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp
    · simp
    · simp

/-- The first entry is a homomorphism. -/
def fstHom : Unitriangular R →* Multiplicative R where
  toFun g := ofAdd g.fst
  map_one' := by simp
  map_mul' g h := by simp

/-- The second entry is a homomorphism. -/
def sndHom : Unitriangular R →* Multiplicative R where
  toFun g := ofAdd g.snd
  map_one' := by simp
  map_mul' g h := by simp

/-- A commutator has no entries beside the corner, which is the determinant of the two pairs. -/
theorem commutator_eq (g h : Unitriangular R) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, g.fst * h.snd - h.fst * g.snd⟩ := by
  ext <;> simp
  ring

/-- The product of elements with no entries beside the corner adds the corners. -/
theorem prod_ofFn_central {n : ℕ} (c : Fin n → R) :
    (List.ofFn fun i => (⟨0, 0, c i⟩ : Unitriangular R)).prod = ⟨0, 0, ∑ i, c i⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ]
    ext <;> simp

/-- The value of the surface relator under a homomorphism to the unitriangular group. -/
theorem map_surfaceRelator {G : ℕ} (f : FreeGroup (Fin G ⊕ Fin G) →* Unitriangular R) :
    f (surfaceRelator G) = ⟨0, 0, ∑ i, ((f (.of (.inl i))).fst * (f (.of (.inr i))).snd -
      (f (.of (.inr i))).fst * (f (.of (.inl i))).snd)⟩ := by
  rw [surfaceRelator, map_list_prod, List.map_ofFn, ← prod_ofFn_central]
  congr 2
  funext i
  simp only [Function.comp_apply, map_mul, map_inv]
  exact commutator_eq _ _

end Unitriangular

/-- In the group of a closed surface every nontrivial character modulo a prime has a partner with
which it does not lift to the unitriangular group. -/
theorem exists_not_lift {p G : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    (e : P ≃* PresentedGroup {surfaceRelator G}) (ψ : P →* Multiplicative (ZMod p)) (hψ : ψ ≠ 1) :
    ∃ b : P →* Multiplicative (ZMod p), ∀ f : P →* Unitriangular (ZMod p),
      Unitriangular.fstHom.comp f = ψ → Unitriangular.sndHom.comp f ≠ b := by
  classical
  let gen : Fin G ⊕ Fin G → P := fun s => e.symm (PresentedGroup.of s)
  let u : Fin G ⊕ Fin G → ZMod p := fun s => toAdd (ψ (gen s))
  obtain ⟨s, hs⟩ : ∃ s, u s ≠ 0 := by
    by_contra! h
    refine hψ ?_
    have h1 : ψ.comp e.symm.toMonoidHom = 1 := PresentedGroup.ext fun s => toAdd.injective (h s)
    exact MonoidHom.ext fun x => by simpa using DFunLike.congr_fun h1 (e x)
  -- the partner: one on the dual generator
  let w : Fin G ⊕ Fin G → ZMod p := Pi.single s.swap 1
  have hrel : ∀ r ∈ ({surfaceRelator G} : Set (FreeGroup (Fin G ⊕ Fin G))),
      FreeGroup.lift (fun t => ofAdd (w t)) r = 1 := by
    rintro r rfl
    rw [surfaceRelator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp
  let b : P →* Multiplicative (ZMod p) := (PresentedGroup.toGroup hrel).comp e.toMonoidHom
  have hb : ∀ t, toAdd (b (gen t)) = w t := fun t => by simp [b, gen]
  refine ⟨b, fun f hf hfb => ?_⟩
  have hval := Unitriangular.map_surfaceRelator
    ((f.comp e.symm.toMonoidHom).comp (PresentedGroup.mk {surfaceRelator G}))
  have h1 : PresentedGroup.mk {surfaceRelator G} (surfaceRelator G) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have hfst : ∀ t, (f (gen t)).fst = u t := fun t =>
    congrArg toAdd (DFunLike.congr_fun hf (gen t))
  have hsnd : ∀ t, (f (gen t)).snd = w t := fun t => by
    rw [← hb t]
    exact congrArg toAdd (DFunLike.congr_fun hfb (gen t))
  simp only [MonoidHom.comp_apply, h1, map_one] at hval
  have hsum := congrArg Unitriangular.corner hval
  change (0 : ZMod p) = ∑ i, ((f (gen (.inl i))).fst * (f (gen (.inr i))).snd -
    (f (gen (.inr i))).fst * (f (gen (.inl i))).snd) at hsum
  simp only [hfst, hsnd] at hsum
  refine hs ?_
  rcases s with i | i
  · rw [Finset.sum_eq_single i] at hsum
    · simpa [w] using hsum.symm
    · intro j _ hj
      simp [w, hj]
    · simp
  · rw [Finset.sum_eq_single i] at hsum
    · simpa [w] using hsum.symm
    · intro j _ hj
      simp [w, hj]
    · simp

/-- **A collar with connected complement is seen modulo every prime.**  If the fundamental group
of `X` is that of a closed surface and the complement of the core of the collar `Φ` is connected,
then every class of the core is nontrivial under some homomorphism to `ℤ / p`. -/
theorem exists_monoidHom_zmod_ne_one_of_collar {X : Type*} [TopologicalSpace X] {G p : ℕ}
    [Fact p.Prime] {Φ : Circle × ℝ → X} (hΦ : IsOpenEmbedding Φ)
    (hU : IsOpen (Φ '' {q | q.2 = 0})ᶜ) (hUc : IsPathConnected (Φ '' {q | q.2 = 0})ᶜ) {x₀ : X}
    (e : FundamentalGroup X x₀ ≃* PresentedGroup {surfaceRelator G}) {x : FundamentalGroup X x₀}
    (hx : FundamentalGroup.RepresentsLoop x
      ⟨fun z => Φ (z, 0), hΦ.continuous.comp (by fun_prop)⟩) :
    ∃ a : FundamentalGroup X x₀ →* Multiplicative (ZMod p), a x ≠ 1 := by
  classical
  set U : Set X := (Φ '' {q : Circle × ℝ | q.2 = 0})ᶜ with hUdef
  have hcut : Uᶜ = Φ '' {q : Circle × ℝ | q.2 = 0} := compl_compl _
  have hmem : ∀ (z : Circle) (t : ℝ), t ≠ 0 → Φ (z, t) ∈ U := by
    rintro z t ht ⟨q, hq, hqz⟩
    exact ht ((congrArg Prod.snd (hΦ.injective hqz)).symm.trans hq)
  let ip : C(Circle, U) := ⟨fun z => ⟨Φ (z, 1), hmem z 1 one_ne_zero⟩,
    (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  let im : C(Circle, U) := ⟨fun z => ⟨Φ (z, -1), hmem z (-1) (by norm_num)⟩,
    (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨w₀, hw₀⟩ := hUc.nonempty
  -- move the base point into the complement
  obtain ⟨q₀⟩ : Joined x₀ w₀ := by
    have h1 : Joined x₀ (Φ (1, 0)) := hx.joined
    have h2 : Joined (Φ ((1 : Circle), (0 : ℝ))) (Φ (1, 1)) :=
      (PathConnectedSpace.joined ((1 : Circle), (0 : ℝ)) (1, 1)).map hΦ.continuous
    exact h1.trans (h2.trans (hUc.joinedIn _ (hmem 1 1 one_ne_zero) _ hw₀).joined)
  let u₀ : U := ⟨w₀, hw₀⟩
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
  let τ := FundamentalGroup.fundamentalGroupMulEquivOfPath q₀
  by_contra! hno
  have hno' : ∀ (a : FundamentalGroup X w₀ →* Multiplicative (ZMod p))
      (y : FundamentalGroup X w₀), FundamentalGroup.RepresentsLoop y
        ⟨fun z => Φ (z, 0), hΦ.continuous.comp (by fun_prop)⟩ → a y = 1 := by
    intro a y hy
    rw [← hno (a.comp τ.toMonoidHom)]
    exact (FundamentalGroup.RepresentsLoop.map_eq a
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q₀).2 hx) hy).symm
  let δp : Path u₀ (ip 1) := PathConnectedSpace.somePath _ _
  let δm : Path u₀ (im 1) := PathConnectedSpace.somePath _ _
  let incl : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let t₀ : FundamentalGroup X w₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (VanKampen.crossLoop hΦ.continuous ip im (fun _ => rfl) (fun _ => rfl) δp δm))
  -- every character of the surface is trivial on both push-offs
  have hpush : ∀ (i : C(Circle, U)) (t : ℝ) (δ : Path u₀ (i 1)), (∀ z, (i z : X) = Φ (z, t)) →
      ∀ (a : FundamentalGroup X w₀ →* Multiplicative (ZMod p)) (β : FundamentalGroup Circle 1),
        a (FundamentalGroup.map incl u₀ (VanKampen.pushHom i δ β)) = 1 := by
    intro i t δ hi a β
    -- the group of the circle is generated by the class of one turn
    let g₁ : FundamentalGroup Circle 1 := FundamentalGroup.circleClass (ContinuousMap.id Circle)
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, g₁ ^ n = β := by
      refine ⟨toAdd (Circle.fundamentalGroupEquiv 1 β),
        (Circle.fundamentalGroupEquiv 1).injective ?_⟩
      rw [map_zpow, Circle.fundamentalGroupEquiv_circleClass_id, ← ofAdd_zsmul]
      simp
    suffices h : a (FundamentalGroup.map incl u₀ (VanKampen.pushHom i δ g₁)) = 1 by
      rw [map_zpow, map_zpow, map_zpow, h, one_zpow]
    refine hno' a _ ?_
    have h1 : FundamentalGroup.RepresentsLoop (VanKampen.pushHom i δ g₁) i :=
      (FundamentalGroup.representsLoop_mulEquivOfPath_iff δ.symm).2
        ((FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle)).map i)
    refine (h1.map incl).of_homotopic ⟨⟨⟨fun q => Φ (q.2, (1 - (q.1 : ℝ)) * t),
      hΦ.continuous.comp (by fun_prop)⟩, fun z => ?_, fun z => ?_⟩⟩
    · simp [incl, hi z]
    · simp
  obtain ⟨ψ, hψU, hψt⟩ := VanKampen.exists_monoidHom_of_collar hΦ hU hUc hcut ip im
    (fun _ => rfl) (fun _ => rfl) δp δm (1 : _ →* Multiplicative (ZMod p)) (ofAdd 1)
    (fun β => by simp)
  have hψ : ψ ≠ 1 := fun h => by
    have := hψt
    rw [h, MonoidHom.one_apply] at this
    exact one_ne_zero (α := ZMod p) (congrArg toAdd this).symm
  obtain ⟨b, hb⟩ := exists_not_lift (τ.symm.trans e) ψ hψ
  let β₀ : FundamentalGroup U u₀ →* Unitriangular (ZMod p) :=
    MonoidHom.mk' (fun y => ⟨0, toAdd (b (FundamentalGroup.map incl u₀ y)), 0⟩) fun y y' =>
      Unitriangular.ext (add_zero (0 : ZMod p)).symm
        (congrArg toAdd (map_mul (b.comp (FundamentalGroup.map incl u₀)) y y'))
        (by simp)
  obtain ⟨f, hfU, hft⟩ := VanKampen.exists_monoidHom_of_collar hΦ hU hUc hcut ip im
    (fun _ => rfl) (fun _ => rfl) δp δm β₀ ⟨1, toAdd (b t₀), 0⟩ (fun β => by
      have h1 := congrArg toAdd (hpush ip 1 δp (fun _ => rfl) b β)
      have h2 := congrArg toAdd (hpush im (-1) δm (fun _ => rfl) b β)
      have e1 : β₀ (VanKampen.pushHom ip δp β) = 1 := Unitriangular.ext rfl h1 rfl
      have e2 : β₀ (VanKampen.pushHom im δm β) = 1 := Unitriangular.ext rfl h2 rfl
      rw [e1, e2, mul_one, mul_inv_cancel])
  refine hb f (VanKampen.monoidHom_ext_of_collar hΦ hU hUc hcut ip im (fun _ => rfl)
    (fun _ => rfl) δp δm (MonoidHom.ext fun y => ?_) ?_)
    (VanKampen.monoidHom_ext_of_collar hΦ hU hUc hcut ip im (fun _ => rfl)
      (fun _ => rfl) δp δm (MonoidHom.ext fun y => ?_) ?_)
  · have h1 := DFunLike.congr_fun hfU y
    have h2 := DFunLike.congr_fun hψU y
    simp only [MonoidHom.comp_apply] at h1 h2 ⊢
    rw [h1, h2]
    rfl
  · simp only [MonoidHom.comp_apply]
    rw [hft, hψt]
    rfl
  · have h1 := DFunLike.congr_fun hfU y
    simp only [MonoidHom.comp_apply] at h1 ⊢
    rw [h1]
    exact toAdd.injective rfl
  · simp only [MonoidHom.comp_apply]
    rw [hft]
    exact toAdd.injective rfl

end FiniteOrderSimple

end Surface
