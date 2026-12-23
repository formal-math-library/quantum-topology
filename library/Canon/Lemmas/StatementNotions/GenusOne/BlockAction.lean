/-
The action of an element of the Weyl group on the blocks over a point of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusBlocks
import Canon.Lemmas.StatementNotions.GenusOne.TorusReflections
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The action on the blocks over a point

A finite group `W` acts on a torus with characters `M`, and trivially modulo a subgroup `L` of `M`
of finite index prime to `l`.  The points `c i` represent the orbits of the stabiliser of a point
`s` on the points with `l`-th power `s`, and each has a block: the germs that its stabiliser fixes.
An element of `W` that fixes the restriction of `s` to `L` permutes these blocks.

## Main results

* `StatementNotions.GenusOne.exists_perm_forall_movePoint_eq`: the permutation of the blocks.
* `StatementNotions.GenusOne.apply_single_eq`: an endomorphism of a ring over the product of the
  blocks that acts by `v` on the germs at `s` and fixes the invariants with characters in `L`
  permutes the blocks in this way.
-/

noncomputable section

open AddMonoidAlgebra Multiplicative

namespace StatementNotions.GenusOne

/-- The root of an element whose order is prime to the exponent. -/
private theorem zpow_gcdB_pow {G : Type*} [Group G] {N l : ℕ} (h : N.Coprime l) {g : G}
    (hg : g ^ N = 1) : (g ^ N.gcdB l) ^ l = g := by
  have h1 := Nat.gcd_eq_gcd_ab N l
  rw [h.gcd_eq_one, Nat.cast_one] at h1
  rw [← zpow_natCast, ← zpow_mul]
  have h2 : g ^ ((N : ℤ) * N.gcdA l) = 1 := by rw [zpow_mul, zpow_natCast, hg, one_zpow]
  rw [← one_mul (g ^ _), ← h2, ← zpow_add, mul_comm (N.gcdB l), ← h1, zpow_one]

private theorem eq_of_pow_eq {G : Type*} [CommGroup G] {N l : ℕ} (h : N.Coprime l) {a b : G}
    (ha : a ^ N = 1) (hb : b ^ N = 1) (hab : a ^ l = b ^ l) : a = b :=
  div_eq_one.1 ((pow_eq_one_iff_of_coprime h).1
    ⟨by rw [div_pow, ha, hb, div_one], by rw [div_pow, hab, div_self']⟩)

variable {M : Type*} [AddCommGroup M] {W : Subgroup (M ≃ₗ[ℤ] M)} {L : AddSubgroup M}
  {s : Multiplicative M →* ℂˣ} {l m : ℕ} {ι : Type*} {c : ι → Multiplicative M →* ℂˣ}

/-- The group fixes the points that are trivial on `L`. -/
private theorem movePoint_eq_self (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {w : M ≃ₗ[ℤ] M} (hw : w ∈ W)
    {ε : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1) : movePoint w ε = ε :=
  MonoidHom.ext fun x => by
    have h1 := hε _ (hW w⁻¹ (W.inv_mem hw) x.toAdd)
    rw [ofAdd_sub, map_div, div_eq_one] at h1
    exact h1

private theorem pow_eq_one_of_trivial {N : ℕ} (hL : ∀ x : M, N • x ∈ L)
    {ε : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1) : ε ^ N = 1 :=
  MonoidHom.ext fun x => by
    have h1 := hε _ (hL x.toAdd)
    rw [ofAdd_nsmul, map_pow] at h1
    exact h1

private theorem movePoint_mul_point (w : M ≃ₗ[ℤ] M) (c d : Multiplicative M →* ℂˣ) :
    movePoint w (c * d) = movePoint w c * movePoint w d := rfl

/-- Elements of the group move the germs that stabilisers fix. -/
private theorem smul_mem_stableGerms (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {g : M ≃ₗ[ℤ] M} (hg : g ∈ W)
    {ε c d : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1)
    (h : movePoint g c = ε * d) {z : torusGerm ℂ M} (hz : z ∈ stableGerms W c) :
    g • z ∈ stableGerms W d := fun w => by
  have h1 : movePoint (g⁻¹ * w.1 * g) c = c := by
    rw [movePoint_mul, h, movePoint_mul, movePoint_mul_point, movePoint_eq_self hW w.2.1 hε, w.2.2,
      ← h, ← movePoint_mul, inv_mul_cancel, movePoint_one]
  have h2 := hz ⟨_, W.mul_mem (W.mul_mem (W.inv_mem hg) w.2.1) hg, h1⟩
  change w.1 • g • z = g • z
  change (g⁻¹ * w.1 * g) • z = z at h2
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
  exact h2

private theorem smul_eq_smul {g g' : M ≃ₗ[ℤ] M} (hg : g ∈ W) (hg' : g' ∈ W)
    {c : Multiplicative M →* ℂˣ} (h : movePoint g c = movePoint g' c) {z : torusGerm ℂ M}
    (hz : z ∈ stableGerms W c) : g • z = g' • z := by
  rw [← inv_smul_eq_iff, ← mul_smul]
  refine hz ⟨_, W.mul_mem (W.inv_mem hg') hg, ?_⟩
  rw [movePoint_mul, h, ← movePoint_mul, inv_mul_cancel, movePoint_one]

/-- The permutation of the blocks, with the factor that is trivial on `L`. -/
private theorem exists_perm (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ}
    (hNl : N.Coprime l) (hL : ∀ x : M, N • x ∈ L) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) (hvs : ∀ x ∈ L, s (.ofAdd (v x)) = s (.ofAdd x)) :
    ∃ (ε : Multiplicative M →* ℂˣ) (π : Equiv.Perm ι) (u : ι → M ≃ₗ[ℤ] M),
      (∀ x ∈ L, ε (.ofAdd x) = 1) ∧ movePoint v s = ε ^ l * s ∧
      ∀ i, u i ∈ pointStabiliser W s ∧ movePoint (v * u i) (c i) = ε * c (π i) := by
  obtain ⟨ε, hε, hεl⟩ : ∃ ε : Multiplicative M →* ℂˣ, (∀ x ∈ L, ε (.ofAdd x) = 1) ∧
      movePoint v s = ε ^ l * s := by
    have h1 : ∀ x ∈ L, (movePoint v s * s⁻¹) (.ofAdd x) = 1 := fun x hx => by
      have h2 : v⁻¹ x ∈ L := by
        have := L.add_mem (hW v⁻¹ (W.inv_mem hv) x) hx
        rwa [sub_add_cancel] at this
      have h3 := hvs _ h2
      rw [show v (v⁻¹ x) = x from v.apply_symm_apply x] at h3
      change s (.ofAdd (v⁻¹ x)) * (s (.ofAdd x))⁻¹ = 1
      rw [← h3, mul_inv_cancel]
    refine ⟨(movePoint v s * s⁻¹) ^ N.gcdB l, fun x hx => ?_, ?_⟩
    · rw [MonoidHom.zpow_apply, h1 x hx, one_zpow]
    · have h2 := zpow_gcdB_pow (G := Multiplicative M →* ℂˣ) hNl (pow_eq_one_of_trivial hL h1)
      exact (inv_mul_cancel_right (movePoint v s) s).symm.trans (congrArg (· * s) h2.symm)
  have hd (i : ι) : (ε⁻¹ * movePoint v (c i)) ^ l = s := by
    rw [mul_pow ε⁻¹, ← movePoint_pow, hc, hεl, inv_pow ε, inv_mul_cancel_left]
  have h1 (i : ι) : ∃ j, ∃ u ∈ pointStabiliser W s, movePoint (v * u) (c i) = ε * c j := by
    obtain ⟨j, w, hw, h⟩ := hsurj _ (hd i)
    have h2 : movePoint w s = s := by
      rw [← hc j, movePoint_pow, h, hd, hc]
    refine ⟨j, v⁻¹ * w⁻¹ * v, ⟨W.mul_mem (W.mul_mem (W.inv_mem hv) (W.inv_mem hw)) hv, ?_⟩, ?_⟩
    · have h3 : ∀ x ∈ L, (ε ^ l) (.ofAdd x) = 1 := fun x hx => by
        rw [MonoidHom.pow_apply, hε x hx, one_pow]
      have h4 : movePoint w⁻¹ s = s := ((pointStabiliser W s).inv_mem (x := w) ⟨hw, h2⟩).2
      rw [movePoint_mul, movePoint_mul, hεl, movePoint_mul_point,
        movePoint_eq_self hW (W.inv_mem hw) h3, h4, ← hεl, ← movePoint_mul, inv_mul_cancel,
        movePoint_one]
    · rw [mul_assoc, mul_inv_cancel_left, movePoint_mul,
        ← mul_inv_cancel_left ε (movePoint v (c i)), ← h, movePoint_mul_point,
        movePoint_eq_self hW (W.inv_mem hw) hε, ← movePoint_mul, inv_mul_cancel, movePoint_one]
  choose r u hu hr using h1
  have hinj' : Function.Injective r := fun i j hij => by
    have h2 : movePoint (v * u i) (c i) = movePoint (v * u j) (c j) := by rw [hr, hr, hij]
    refine hinj i j ((v * u j)⁻¹ * (v * u i)) (W.mul_mem (W.inv_mem (W.mul_mem hv (hu j).1))
      (W.mul_mem hv (hu i).1)) ?_
    rw [movePoint_mul, h2, ← movePoint_mul, inv_mul_cancel, movePoint_one]
  have hsurj' : Function.Surjective r := fun j => by
    obtain ⟨i, w, hw, h⟩ := hsurj (movePoint v⁻¹ (ε * c j)) (by
      rw [← movePoint_pow, mul_pow ε, hc, ← hεl, ← movePoint_mul, inv_mul_cancel, movePoint_one])
    have h2 : v * w * (v * u i)⁻¹ ∈ W :=
      W.mul_mem (W.mul_mem hv hw) (W.inv_mem (W.mul_mem hv (hu i).1))
    refine ⟨i, hinj _ _ _ h2 (mul_left_cancel (a := ε) ?_)⟩
    nth_rw 1 [← movePoint_eq_self hW h2 hε]
    rw [← movePoint_mul_point, ← hr, ← movePoint_mul, inv_mul_cancel_right, movePoint_mul, h,
      ← movePoint_mul, mul_inv_cancel, movePoint_one]
  exact ⟨ε, Equiv.ofBijective r ⟨hinj', hsurj'⟩, u, hε, hεl, fun i => ⟨hu i, hr i⟩⟩

/-- **The permutation of the blocks** by an element of the Weyl group that fixes the image of the
point in a quotient of the torus. -/
theorem exists_perm_forall_movePoint_eq (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ}
    (hNl : N.Coprime l) (hL : ∀ x : M, N • x ∈ L) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) (hvs : ∀ x ∈ L, s (.ofAdd (v x)) = s (.ofAdd x)) :
    ∃ π : Equiv.Perm ι, ∀ i, ∃ u ∈ pointStabiliser W s,
      (∀ x ∈ L, movePoint (v * u) (c i) (.ofAdd x) = c (π i) (.ofAdd x)) ∧
      ∀ z ∈ stableGerms W (c i), (v * u) • z ∈ stableGerms W (c (π i)) := by
  obtain ⟨ε, π, u, hε, -, h⟩ := exists_perm hW hNl hL hc hinj hsurj hv hvs
  refine ⟨π, fun i => ⟨u i, (h i).1, fun x hx => ?_, fun z hz => ?_⟩⟩
  · rw [(h i).2, MonoidHom.mul_apply, hε x hx, one_mul]
  · exact smul_mem_stableGerms hW (W.mul_mem hv (h i).1.1) hε (h i).2 hz

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The expansion of a function that is not zero is not zero. -/
private theorem expand_ne_zero (hm : m ≠ 0) (c : Multiplicative M →* ℂˣ)
    {f : AddMonoidAlgebra ℂ M} (hf : f ≠ 0) : torusGerm.expand c m f ≠ 0 := fun h => hf (by
  have := torusGerm.isDomain_addMonoidAlgebra (k := ℂ) (Λ := M)
  have := Algebra.FiniteType.isNoetherianRing ℂ (AddMonoidAlgebra ℂ M)
  have h1 := Ideal.iInf_pow_eq_bot_of_isDomain (RingHom.ker (torusValue c))
    (Ideal.IsMaximal.ne_top inferInstance)
  rw [← Ideal.mem_bot, ← h1]
  exact (Submodule.mem_iInf _).2 fun n =>
    torusGerm.mem_ker_pow_of_expand_mem hm c (h ▸ zero_mem _))

variable [Finite W]

/-- Maps on a product of blocks are equal if they agree on the germs at the point and on the
invariants. -/
private theorem ringHom_pi_ext {Z : Type*} [CommRing Z] (hl : l ≠ 0) (hm : m ≠ 0)
    (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    {φ ψ : (∀ i, stableGerms W (c i)) →+* Z}
    (h1 : ∀ y, φ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) =
      ψ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y)
    (h2 : ∀ f, φ (fun i => expandInvariants W (c i) m f) =
      ψ fun i => expandInvariants W (c i) m f) : φ = ψ := by
  let a : stableGerms W s →+* ∀ i, stableGerms W (c i) :=
    RingHom.pi fun i => (Subalgebra.inclusion (stableGerms_le W (hc i))).toRingHom
  let b : torusInvariants ℂ W →+* ∀ i, stableGerms W (c i) :=
    RingHom.pi fun i => (expandInvariants W (c i) m).toRingHom
  refine (existsUnique_ringHom_pi hl hm hc hinj hsurj (φ.comp a) (φ.comp b) fun f =>
    congrArg φ (funext fun i => Subtype.ext ?_)).unique ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun y => (h1 y).symm, fun f => (h2 f).symm⟩
  have h3 := torusGerm.expand_torusPower (c i) m l (f : AddMonoidAlgebra ℂ M)
  rw [hc] at h3
  exact h3.symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The average of a character lies in a subspace if its translates do. -/
private theorem torusAverage_single_mem {S : Submodule ℂ (AddMonoidAlgebra ℂ M)} {x : M} {a : ℂ}
    (h : ∀ w ∈ W, single (w x) a ∈ S) : torusAverage W (single x a) ∈ S := by
  rw [torusAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  refine S.smul_mem _ (S.sum_mem fun w _ => ?_)
  change AddMonoidAlgebra.domCongr ℂ ℂ _ (single x a) ∈ S
  rw [AddMonoidAlgebra.domCongr_single]
  exact h w w.2

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem expand_mul_torusAverage (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L)
    {ε : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1) (c : Multiplicative M →* ℂˣ)
    (m : ℕ) (x : M) (a : ℂ) : torusGerm.expand (ε * c) m (torusAverage W (single x a)) =
      (ε (.ofAdd x) : ℂ) • torusGerm.expand c m (torusAverage W (single x a)) := by
  refine torusAverage_single_mem (S := LinearMap.eqLocus (torusGerm.expand (ε * c) m).toLinearMap
    ((ε (.ofAdd x) : ℂ) • (torusGerm.expand c m).toLinearMap)) fun w hw => ?_
  have h1 : ε (.ofAdd (w x)) = ε (.ofAdd x) := by
    have := hε _ (hW w hw x)
    rwa [ofAdd_sub, map_div, div_eq_one] at this
  change torusGerm.expand (ε * c) m _ = (ε (.ofAdd x) : ℂ) • torusGerm.expand c m _
  rw [torusGerm.expand_single, torusGerm.expand_single, MonoidHom.mul_apply, h1, Algebra.smul_def,
    ← mul_assoc, ← map_mul]
  push_cast
  ring_nf

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem torusAverage_mul_mem_range (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {x y : M}
    (h : x + l • y ∈ L) (a : ℂ) :
    torusAverage W (single x a) * torusPower ℂ M l (torusAverage W (single y 1)) ∈
      (mapDomainAlgHom ℂ ℂ L.subtype).range := by
  refine torusAverage_single_mem (S := (Subalgebra.toSubmodule
    (mapDomainAlgHom ℂ ℂ L.subtype).range).comap (LinearMap.mulRight ℂ (torusPower ℂ M l
      (torusAverage W (single y 1))))) fun w hw => ?_
  refine torusAverage_single_mem (S := (Subalgebra.toSubmodule
    (mapDomainAlgHom ℂ ℂ L.subtype).range).comap ((LinearMap.mulLeft ℂ (single (w x) a)).comp
      (torusPower ℂ M l).toLinearMap)) fun w' hw' => ?_
  have h1 : w x + l • w' y ∈ L := by
    have h2 := L.add_mem (L.add_mem (hW w hw x) (L.nsmul_mem (hW w' hw' y) l)) h
    convert h2 using 1
    rw [nsmul_sub]
    abel
  refine ⟨single ⟨_, h1⟩ a, ?_⟩
  change mapDomainAlgHom ℂ ℂ L.subtype _ = single (w x) a * torusPower ℂ M l (single (w' y) 1)
  rw [torusPower_single, single_mul_single, mul_one]
  simp

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
variable (W) in
private theorem counit_torusAverage (f : AddMonoidAlgebra ℂ M) :
    Bialgebra.counitAlgHom ℂ _ (torusAverage W f) = Bialgebra.counitAlgHom ℂ _ f := by
  let := Fintype.ofFinite W
  rw [torusAverage, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum,
    Finset.sum_congr rfl fun (w : W) _ => show Bialgebra.counitAlgHom ℂ _
      ((AddMonoidAlgebra.domCongr ℂ ℂ w.1.toAddEquiv).toLinearMap f) = _ from
        torusGerm.counit_domCongr w.1.toAddEquiv f,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- The action on the invariants that come from one character. -/
private theorem apply_torusAverage_single {Z : Type*} [CommRing Z]
    (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ} (hNl : N.Coprime l)
    (hL : ∀ x : M, N • x ∈ L) (hl : l ≠ 0) (hm : m ≠ 0) (hc : ∀ i, c i ^ l = s)
    {γ : (∀ i, stableGerms W (c i)) →+* Z}
    (hγ : ∀ y : stableGerms W s, y ≠ 0 → ∀ z,
      γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) * z = 0 → z = 0)
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) {ε : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1)
    (hεl : movePoint v s = ε ^ l * s) {θ : Z →+* Z}
    (hθ : ∀ y y' : stableGerms W s, (y' : torusGerm ℂ M) = v • (y : torusGerm ℂ M) →
      θ (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) =
        γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y')
    (hθ' : ∀ f : torusInvariants ℂ W, f.1 ∈ (mapDomainAlgHom ℂ ℂ L.subtype).range →
      θ (γ fun i => expandInvariants W (c i) m f) = γ fun i => expandInvariants W (c i) m f)
    (x : M) (a : ℂ) (f : torusInvariants ℂ W) (hf : f.1 = torusAverage W (single x a)) :
    θ (γ fun i => expandInvariants W (c i) m f) =
      γ fun i => (ε (.ofAdd x) : ℂ) • expandInvariants W (c i) m f := by
  obtain ⟨y, hy⟩ : ∃ y, x + l • y ∈ L := by
    refine ⟨-(N.gcdB l • x), ?_⟩
    have h1 := Nat.gcd_eq_gcd_ab N l
    rw [hNl.gcd_eq_one, Nat.cast_one] at h1
    have h2 : x + l • -(N.gcdB l • x) = N • (N.gcdA l • x) := by
      rw [smul_neg, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← sub_eq_add_neg,
        sub_eq_iff_eq_add, ← add_smul, ← h1, one_smul]
    exact h2 ▸ hL _
  obtain ⟨g, hg⟩ : ∃ g : torusInvariants ℂ W, g.1 = torusAverage W (single y 1) :=
    ⟨⟨_, torusAverage_mem W _⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ((ε (.ofAdd y) : ℂˣ) : ℂ) ^ l := ⟨_, rfl⟩
  have hb1 : (ε (.ofAdd x) : ℂ) * b = 1 := by
    have h1 := hε _ hy
    rw [ofAdd_add, ofAdd_nsmul, map_mul, map_pow] at h1
    rw [hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul, h1, Units.val_one]
  obtain ⟨q, hq⟩ : ∃ q, q = expandInvariants W s (l * m) g := ⟨_, rfl⟩
  have hg0 : g.1 ≠ 0 := fun h => by
    have h1 := counit_torusAverage W (single y 1)
    rw [← hg, h, map_zero] at h1
    simp at h1
  have hq0 : b • q ≠ 0 := smul_ne_zero (right_ne_zero_of_mul_eq_one hb1) fun h =>
    expand_ne_zero (mul_ne_zero hl hm) s hg0 (congrArg Subtype.val (hq.symm.trans h))
  have h1 : (fun i => expandInvariants W (c i) m (powerInvariants W l g)) =
      fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) q := by
    refine funext fun i => Subtype.ext ?_
    have h1 := torusGerm.expand_torusPower (c i) m l g.1
    rw [hc] at h1
    rw [hq]
    exact h1
  have h2 : θ (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) q) =
      γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) (b • q) := by
    refine hθ _ _ ?_
    have h2 := torusGerm.smul_expand v s (l * m) g.1
    rw [g.2 v hv, hεl, hg, expand_mul_torusAverage hW fun x hx => by
      rw [MonoidHom.pow_apply, hε x hx, one_pow], ← hg, MonoidHom.pow_apply,
      Units.val_pow_eq_pow_val, ← hb] at h2
    rw [hq]
    exact h2.symm
  have h3 := hθ' (f * powerInvariants W l g) (by
    have := torusAverage_mul_mem_range (W := W) (l := l) hW hy a
    rwa [← hf, ← hg] at this)
  rw [← sub_eq_zero]
  refine hγ (b • q) hq0 _ ?_
  have h4 : (fun i => expandInvariants W (c i) m (f * powerInvariants W l g)) =
      (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) q) *
        fun i => expandInvariants W (c i) m f := by
    rw [← h1, mul_comm]
    exact funext fun i => map_mul _ _ _
  have h5 : (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) (b • q)) *
      (fun i => (ε (.ofAdd x) : ℂ) • expandInvariants W (c i) m f) =
      (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) q) *
        fun i => expandInvariants W (c i) m f := by
    refine funext fun i => ?_
    rw [Pi.mul_apply, Pi.mul_apply, map_smul, smul_mul_smul_comm, mul_comm b, hb1, one_smul]
  rw [mul_sub, sub_eq_zero, ← h2, ← map_mul, ← map_mul, ← h4, h3, h2, ← map_mul, h5, h4]

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Finite W] in
/-- The map on the product of the blocks that moves the germs. -/
private theorem exists_moveBlocks (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L)
    {ε : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1) {π : Equiv.Perm ι}
    {g : ι → M ≃ₗ[ℤ] M} (hg : ∀ i, g i ∈ W) (h : ∀ i, movePoint (g i) (c i) = ε * c (π i)) :
    ∃ V : (∀ i, stableGerms W (c i)) →+* ∀ i, stableGerms W (c i),
      ∀ k i, (V k (π i) : torusGerm ℂ M) = g i • (k i : torusGerm ℂ M) := by
  refine ⟨RingHom.pi fun j => ((MulSemiringAction.toRingHom _ (torusGerm ℂ M) (g (π.symm j))).comp
    ((stableGerms W (c (π.symm j))).val.toRingHom.comp (Pi.evalRingHom _ (π.symm j)))).codRestrict
      (stableGerms W (c j)) fun k => ?_, fun k i => ?_⟩
  · refine smul_mem_stableGerms hW (hg _) hε ?_ (k (π.symm j)).2
    rw [h, π.apply_symm_apply]
  · exact congrArg (fun i => g i • (k i : torusGerm ℂ M)) (π.symm_apply_apply i)

/-- The action on the product of the blocks. -/
private theorem apply_eq_apply_moveBlocks {Z : Type*} [CommRing Z]
    (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ} (hNl : N.Coprime l)
    (hL : ∀ x : M, N • x ∈ L) (hl : l ≠ 0) (hm : m ≠ 0) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    {γ : (∀ i, stableGerms W (c i)) →+* Z}
    (hγ : ∀ y : stableGerms W s, y ≠ 0 → ∀ z,
      γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) * z = 0 → z = 0)
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) {ε : Multiplicative M →* ℂˣ} (hε : ∀ x ∈ L, ε (.ofAdd x) = 1)
    (hεl : movePoint v s = ε ^ l * s) {θ : Z →+* Z}
    (hθ : ∀ y y' : stableGerms W s, (y' : torusGerm ℂ M) = v • (y : torusGerm ℂ M) →
      θ (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) =
        γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y')
    (hθ' : ∀ f : torusInvariants ℂ W, f.1 ∈ (mapDomainAlgHom ℂ ℂ L.subtype).range →
      θ (γ fun i => expandInvariants W (c i) m f) = γ fun i => expandInvariants W (c i) m f)
    {π : Equiv.Perm ι} {g : ι → M ≃ₗ[ℤ] M}
    (h : ∀ i, g i ∈ pointStabiliser W s ∧ movePoint (v * g i) (c i) = ε * c (π i))
    {V : (∀ i, stableGerms W (c i)) →+* ∀ i, stableGerms W (c i)}
    (hV : ∀ k i, (V k (π i) : torusGerm ℂ M) = (v * g i) • (k i : torusGerm ℂ M)) :
    θ.comp γ = γ.comp V := by
  refine ringHom_pi_ext hl hm hc hinj hsurj (fun y => ?_) fun f => ?_
  · have hεl' : ∀ x ∈ L, (ε ^ l) (.ofAdd x) = 1 := fun x hx => by
      rw [MonoidHom.pow_apply, hε x hx, one_pow]
    refine (hθ y ⟨_, smul_mem_stableGerms hW hv hεl' hεl y.2⟩ rfl).trans
      (congrArg γ (funext fun j => Subtype.ext ?_))
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [hV, mul_smul]
    exact congrArg (v • ·) (y.2 ⟨_, (h i).1⟩).symm
  · let b : torusInvariants ℂ W →+* ∀ i, stableGerms W (c i) :=
      RingHom.pi fun i => (expandInvariants W (c i) m).toRingHom
    suffices H : ∀ (p : AddMonoidAlgebra ℂ M) (f : torusInvariants ℂ W), f.1 = torusAverage W p →
        θ (γ (b f)) = γ (V (b f)) from H f f (torusAverage_of_mem W f.2).symm
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero =>
      intro f hf
      obtain rfl : f = 0 := Subtype.ext (hf.trans (map_zero _))
      rw [map_zero, map_zero, map_zero, map_zero, map_zero]
    | add p q hp hq =>
      intro f hf
      obtain rfl : f = ⟨_, torusAverage_mem W p⟩ + ⟨_, torusAverage_mem W q⟩ :=
        Subtype.ext (hf.trans (map_add _ _ _))
      rw [map_add, map_add, map_add, map_add, map_add, hp _ rfl, hq _ rfl]
    | single x a =>
      intro f hf
      refine (apply_torusAverage_single hW hNl hL hl hm hc hγ hv hε hεl hθ hθ' x a f hf).trans
        (congrArg γ (funext fun j => Subtype.ext ?_))
      obtain ⟨i, rfl⟩ := π.surjective j
      have h2 := torusGerm.smul_expand (v * g i) (c i) m f.1
      rw [f.2 _ (W.mul_mem hv (h i).1.1), (h i).2, hf, expand_mul_torusAverage hW hε, ← hf] at h2
      rw [hV]
      exact h2.symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Finite W] in
private theorem movePoint_eq_mul {N : ℕ} (hNl : N.Coprime l) (hL : ∀ x : M, N • x ∈ L)
    (hc : ∀ i, c i ^ l = s) {g : M ≃ₗ[ℤ] M} {ε : Multiplicative M →* ℂˣ}
    (hε : ∀ x ∈ L, ε (.ofAdd x) = 1) (hg : movePoint g s = ε ^ l * s) {i j : ι}
    (hij : ∀ x ∈ L, movePoint g (c i) (.ofAdd x) = c j (.ofAdd x)) :
    movePoint g (c i) = ε * c j := by
  have h1 : ∀ x ∈ L, (movePoint g (c i) * (c j)⁻¹) (.ofAdd x) = 1 := fun x hx => by
    rw [MonoidHom.mul_apply, hij x hx, MonoidHom.inv_apply, mul_inv_cancel]
  have h2 : (movePoint g (c i) * (c j)⁻¹) ^ l = ε ^ l := by
    rw [mul_pow (movePoint g (c i)), ← movePoint_pow, inv_pow (c j), hc, hc, hg]
    exact mul_inv_cancel_right (ε ^ l) s
  rw [← eq_of_pow_eq (G := Multiplicative M →* ℂˣ) hNl (pow_eq_one_of_trivial hL h1)
    (pow_eq_one_of_trivial hL hε) h2]
  exact (inv_mul_cancel_right (movePoint g (c i)) (c j)).symm

/-- **The action on the blocks**: an endomorphism that acts on the germs at the point by an element
of the Weyl group, and trivially on the invariants with characters in `L`, acts on the blocks by
this element. -/
theorem apply_single_eq [DecidableEq ι] {Z : Type*} [CommRing Z]
    (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ} (hNl : N.Coprime l)
    (hL : ∀ x : M, N • x ∈ L) (hl : l ≠ 0) (hm : m ≠ 0) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    {γ : (∀ i, stableGerms W (c i)) →+* Z}
    (hγ : ∀ y : stableGerms W s, y ≠ 0 → ∀ z,
      γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) * z = 0 → z = 0)
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) (hvs : ∀ x ∈ L, s (.ofAdd (v x)) = s (.ofAdd x)) {θ : Z →+* Z}
    (hθ : ∀ y y' : stableGerms W s, (y' : torusGerm ℂ M) = v • (y : torusGerm ℂ M) →
      θ (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) =
        γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y')
    (hθ' : ∀ f : torusInvariants ℂ W, f.1 ∈ (mapDomainAlgHom ℂ ℂ L.subtype).range →
      θ (γ fun i => expandInvariants W (c i) m f) = γ fun i => expandInvariants W (c i) m f)
    {i j : ι} {u : M ≃ₗ[ℤ] M} (hu : u ∈ pointStabiliser W s)
    (hij : ∀ x ∈ L, movePoint (v * u) (c i) (.ofAdd x) = c j (.ofAdd x)) {z : stableGerms W (c i)}
    {z' : stableGerms W (c j)} (hz : (z' : torusGerm ℂ M) = (v * u) • (z : torusGerm ℂ M)) :
    θ (γ (Pi.single i z)) = γ (Pi.single j z') := by
  obtain ⟨ε, π, g, hε, hεl, h⟩ := exists_perm hW hNl hL hc hinj hsurj hv hvs
  have hgW (i) : v * g i ∈ W := W.mul_mem hv (h i).1.1
  obtain ⟨V, hV⟩ := exists_moveBlocks hW hε hgW fun i => (h i).2
  have h1 := apply_eq_apply_moveBlocks hW hNl hL hl hm hc hinj hsurj hγ hv hε hεl hθ hθ' h hV
  have h2 : movePoint (v * u) (c i) = ε * c j :=
    movePoint_eq_mul hNl hL hc hε (by rw [movePoint_mul, hu.2, hεl]) hij
  have hvu : v * u ∈ W := W.mul_mem hv hu.1
  have h3 : π i = j := by
    have h3 : v * u * (v * g i)⁻¹ ∈ W := W.mul_mem hvu (W.inv_mem (hgW i))
    refine hinj _ _ _ h3 (mul_left_cancel (a := ε) ?_)
    nth_rw 1 [← movePoint_eq_self hW h3 hε]
    rw [← movePoint_mul_point, ← (h i).2, ← movePoint_mul, inv_mul_cancel_right, h2]
  subst h3
  refine (RingHom.congr_fun h1 _).trans (congrArg γ (funext fun j => Subtype.ext ?_))
  obtain ⟨t, rfl⟩ := π.surjective j
  rw [hV]
  by_cases ht : t = i
  · subst ht
    rw [Pi.single_eq_same, Pi.single_eq_same, hz]
    exact smul_eq_smul (hgW t) hvu ((h t).2.trans h2.symm) z.2
  · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne (π.injective.ne ht)]
    exact smul_zero _

end StatementNotions.GenusOne

end
