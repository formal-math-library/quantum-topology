/-
The points of a torus over a point for the power map, and a product of rings of germs.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits

/-!
# Blocks over a point of a torus

A finite group `W` acts on a torus.  Let `s` be a point, and let the points `c i` represent the
orbits of its stabiliser on the points with `l`-th power `s`.  The functions on the neighbourhood of
the orbit of `s` and the invariant functions on the torus, glued along the `l`-th power, are the
product of the functions on the neighbourhoods of the orbits of the `c i`
(`StatementNotions.GenusOne.existsUnique_ringHom_pi`).  An algebra over both is so a product of
blocks.
-/

noncomputable section

open AddMonoidAlgebra Multiplicative IsLocalRing

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [AddCommGroup Λ] (W : Subgroup (Λ ≃ₗ[ℤ] Λ))
  (s : Multiplicative Λ →* kˣ) (l m : ℕ)

/-- The points whose `l`-th power lies in the orbit of `s`. -/
private abbrev OrbitRoots := {c : Multiplicative Λ →* kˣ // ∃ w ∈ W, c ^ l = movePoint w s}

/-- The germs at the points whose `l`-th power lies in the orbit of `s`. -/
private def RootGerms : Type _ := OrbitRoots W s l → torusGerm k Λ

private instance : CommRing (RootGerms W s l) :=
  inferInstanceAs (CommRing (OrbitRoots W s l → torusGerm k Λ))

variable {W s l}

/-- The action on these points. -/
private def OrbitRoots.move (w : W) (c : OrbitRoots W s l) : OrbitRoots W s l :=
  ⟨movePoint w.1 c.1, by
    obtain ⟨v, hv, h⟩ := c.2
    exact ⟨w * v, W.mul_mem w.2 hv, by rw [← movePoint_pow, h, movePoint_mul]⟩⟩

private theorem OrbitRoots.exists_eq (c : OrbitRoots W s l) : ∃ w : W, c.1 ^ l = movePoint w.1 s :=
  c.2.elim fun w h => ⟨⟨w, h.1⟩, h.2⟩

variable (W s l)

/-- The equivariant families of germs. -/
private def equivariantGerms : Subring (RootGerms W s l) where
  carrier := {x | ∀ (w : W) (c : OrbitRoots W s l), x (c.move w) = w.1 • x c}
  mul_mem' hx hy w c := (congrArg₂ (· * ·) (hx w c) (hy w c)).trans (smul_mul' _ _ _).symm
  add_mem' hx hy w c := (congrArg₂ (· + ·) (hx w c) (hy w c)).trans (smul_add _ _ _).symm
  one_mem' _ _ := (smul_one _).symm
  zero_mem' _ _ := (smul_zero _).symm
  neg_mem' hx w c := (congrArg Neg.neg (hx w c)).trans (smul_neg _ _).symm

/-- The invariants as functions of the powers. -/
private def PowerInvariants (_ : Multiplicative Λ →* kˣ) (_ _ : ℕ) : Type _ := torusInvariants k W

private instance : CommRing (PowerInvariants W s l m) :=
  inferInstanceAs (CommRing (torusInvariants k W))

private instance : Algebra (PowerInvariants W s l m) (stableGerms W s) :=
  (expandInvariants W s (l * m)).toRingHom.toAlgebra

private instance : Algebra (PowerInvariants W s l m) (torusInvariants k W) :=
  (powerInvariants (k := k) W l).toRingHom.toAlgebra

private instance : Algebra (PowerInvariants W s l m) (AddMonoidAlgebra k Λ) :=
  ((torusPower k Λ l).comp (torusInvariants k W).val).toRingHom.toAlgebra

private instance : Algebra (stableGerms W s) (RootGerms W s l) :=
  RingHom.toAlgebra (RingHom.pi fun c : OrbitRoots W s l =>
    (MulSemiringAction.toRingHom (Λ ≃ₗ[ℤ] Λ) (torusGerm k Λ) c.exists_eq.choose.1).comp
      (stableGerms W s).val.toRingHom)

private instance : Algebra (PowerInvariants W s l m) (RootGerms W s l) :=
  ((algebraMap (stableGerms W s) (RootGerms W s l)).comp
    (algebraMap (PowerInvariants W s l m) _)).toAlgebra

private instance : IsScalarTower (PowerInvariants W s l m) (stableGerms W s) (RootGerms W s l) :=
  .of_algebraMap_eq fun _ => rfl

variable {W s l m}

private theorem algebraMap_rootGerms (y : stableGerms W s) (w : W) (c : OrbitRoots W s l)
    (hw : c.1 ^ l = movePoint w.1 s) :
    algebraMap _ (RootGerms W s l) y c = w.1 • (y : torusGerm k Λ) := by
  have h0 := c.exists_eq.choose_spec
  have h1 : (w.1⁻¹ * c.exists_eq.choose.1) • (y : torusGerm k Λ) = y :=
    y.2 ⟨w.1⁻¹ * c.exists_eq.choose.1, W.mul_mem (W.inv_mem w.2) c.exists_eq.choose.2, by
      rw [movePoint_mul, ← h0, hw, ← movePoint_mul, inv_mul_cancel, movePoint_one]⟩
  rw [mul_smul, inv_smul_eq_iff] at h1
  exact h1

private theorem smul_rootGerms (a : stableGerms W s) (x : RootGerms W s l) (c : OrbitRoots W s l) :
    (a • x) c = algebraMap _ (RootGerms W s l) a c * x c :=
  congrFun (Algebra.smul_def a x) c

variable (W s l m) in
/-- The expansions at the points. -/
private def expandRoots : AddMonoidAlgebra k Λ →ₐ[PowerInvariants W s l m] RootGerms W s l :=
  { (RingHom.pi fun c : OrbitRoots W s l => (torusGerm.expand c.1 m).toRingHom :
      AddMonoidAlgebra k Λ →+* RootGerms W s l) with
    commutes' := fun (f : torusInvariants k W) => funext fun c => by
      obtain ⟨w, hw⟩ := c.exists_eq
      refine Eq.trans ?_ (algebraMap_rootGerms _ w c hw).symm
      change torusGerm.expand c.1 m (torusPower k Λ l f) =
        w.1 • torusGerm.expand s (l * m) (f : AddMonoidAlgebra k Λ)
      rw [torusGerm.expand_torusPower, hw, torusGerm.smul_expand, f.2 _ w.2] }

variable [Module.Finite ℤ Λ] [Finite W]

private theorem finite_orbitRoots (hl : l ≠ 0) : Finite (OrbitRoots W s l) := by
  refine Set.Finite.subset (Set.finite_iUnion fun w : W => finite_setOf_pow_eq hl
    (movePoint w.1 s)) ?_
  rintro c ⟨w, hw, h⟩
  exact Set.mem_iUnion.2 ⟨⟨w, hw⟩, h⟩

private theorem finite_functions (hl : l ≠ 0) :
    Module.Finite (PowerInvariants W s l m) (AddMonoidAlgebra k Λ) := by
  have h2 : (torusInvariants k W).val.toRingHom.Finite := finite_torusInvariants (k := k) W
  have h1 : ((torusPower k Λ l).comp (torusInvariants k W).val).toRingHom.Finite :=
    (finite_torusPower hl).comp h2
  exact h1

private theorem finite_rootGerms [Module.Free ℤ Λ] (hl : l ≠ 0) :
    Module.Finite (stableGerms W s) (RootGerms W s l) := by
  have := finite_orbitRoots (W := W) (s := s) hl
  let φ : (OrbitRoots W s l → torusGerm k Λ) →ₗ[stableGerms W s] RootGerms W s l :=
    { toFun := fun x c => c.exists_eq.choose.1 • x c
      map_add' := fun x y => funext fun c => smul_add _ _ _
      map_smul' := fun a x => funext fun c => smul_mul' _ _ _ }
  refine Module.Finite.of_surjective φ fun x => ⟨fun c => c.exists_eq.choose.1⁻¹ • x c,
    funext fun c => ?_⟩
  exact smul_inv_smul _ _


private theorem mem_jacobson_rootGerms_pow (hl : l ≠ 0) {n : ℕ} {x : RootGerms W s l} :
    x ∈ (⊥ : Ideal (RootGerms W s l)).jacobson ^ n ↔
      ∀ c, x c ∈ maximalIdeal (torusGerm k Λ) ^ n := by
  have := finite_orbitRoots (W := W) (s := s) hl
  exact mem_jacobson_pow_iff (C := OrbitRoots W s l) (K := torusGerm k Λ)

private theorem mem_jacobson_rootGerms (hl : l ≠ 0) {x : RootGerms W s l} :
    x ∈ (⊥ : Ideal (RootGerms W s l)).jacobson ↔ ∀ c, x c ∈ maximalIdeal (torusGerm k Λ) := by
  simpa using mem_jacobson_rootGerms_pow hl (n := 1) (x := x)

variable [CharZero k] [IsAlgClosed k] [Module.Free ℤ Λ]

private theorem bijective_lift (hl : l ≠ 0) (hm : m ≠ 0) :
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId (stableGerms W s)
      (RootGerms W s l)) (expandRoots W s l m) fun _ _ => .all _ _) := by
  have := finite_orbitRoots (W := W) (s := s) hl
  have := finite_functions (W := W) (s := s) (m := m) hl
  have := finite_rootGerms (W := W) (s := s) hl
  refine bijective_lift_of_forall_exists _ (fun n y => exists_sub_expandInvariants_mem W
    (mul_ne_zero hl hm) n y) (fun n x => ?_) (fun n f hf => ?_) (fun P _ hP f hf => ?_)
  · obtain ⟨f, hf⟩ := torusGerm.exists_forall_sub_expand_mem hm
      (c := fun c : OrbitRoots W s l => c.1) Subtype.val_injective n x
    exact ⟨f, (mem_jacobson_rootGerms_pow hl).2 hf⟩
  · have h1 := torusGerm.mem_iInf_ker_pow (c := fun c : OrbitRoots W s l => c.1)
      Subtype.val_injective fun c => torusGerm.mem_ker_pow_of_expand_mem hm c.1
        ((mem_jacobson_rootGerms_pow hl).1 hf c)
    refine Ideal.pow_right_mono (fun g hg => ?_) n h1
    exact (mem_jacobson_rootGerms hl).2 fun c =>
      torusGerm.expand_mem_maximalIdeal.2 ((Submodule.mem_iInf _).1 hg c)
  · obtain ⟨c, hc, rfl⟩ := exists_ker_torusValue_eq W hl (s := s) P fun f hf h => by
      have h1 : expandInvariants W s (l * m) ⟨f, hf⟩ ∈ maximalIdeal (stableGerms W s) := fun h1 =>
        torusGerm.expand_mem_maximalIdeal.2 h (h1.map (algebraMap (stableGerms W s) _))
      exact hP (x := (⟨f, hf⟩ : torusInvariants k W)) h1
    exact torusGerm.expand_mem_maximalIdeal.1 ((mem_jacobson_rootGerms hl).1 hf ⟨c, hc⟩)


variable (W s l m) in
/-- The average over the group as a linear map over the powers. -/
private def averageFunctions : AddMonoidAlgebra k Λ →ₗ[PowerInvariants W s l m]
    torusInvariants k W where
  toFun f := ⟨torusAverage W f, torusAverage_mem W f⟩
  map_add' f g := Subtype.ext (map_add _ f g)
  map_smul' a f := Subtype.ext (torusAverage_mul W (powerInvariants W l a).2 f)

variable (W s l) in
/-- The average over the group of families of germs. -/
private def averageGerms : RootGerms W s l →ₗ[stableGerms W s] RootGerms W s l :=
  letI := Fintype.ofFinite W
  { toFun := fun x c => (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • x (c.move w⁻¹)
    map_add' := fun x y => funext fun c => by
      change (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • (x (c.move w⁻¹) + y (c.move w⁻¹)) =
        (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • x (c.move w⁻¹) +
          (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • y (c.move w⁻¹)
      simp only [smul_add, Finset.sum_add_distrib]
    map_smul' := fun a x => funext fun c => by
      refine Eq.trans ?_ (smul_rootGerms a _ c).symm
      change (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • (a • x) (c.move w⁻¹) = _ *
        (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • x (c.move w⁻¹)
      rw [mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨v, hv⟩ := c.exists_eq
      have h1 : (c.move w⁻¹).1 ^ l = movePoint (w⁻¹ * v).1 s := by
        change movePoint w⁻¹.1 c.1 ^ l = _
        rw [← movePoint_pow, hv, ← movePoint_mul]
        rfl
      rw [smul_rootGerms, smul_mul', algebraMap_rootGerms a v c hv,
        algebraMap_rootGerms a (w⁻¹ * v) (c.move w⁻¹) h1, ← mul_smul]
      congr 3
      exact (mul_inv_cancel_left w.1 v.1) }


private theorem existsUnique_equivariant (hl : l ≠ 0) (hm : m ≠ 0) {Z : Type*} [CommRing Z]
    (κ : stableGerms W s →+* Z) (h : torusInvariants k W →+* Z)
    (hκ : ∀ f, κ (expandInvariants W s (l * m) f) = h (powerInvariants W l f)) :
    ∃! g : equivariantGerms W s l →+* Z,
      (∀ (y : stableGerms W s) (x : equivariantGerms W s l),
        x.1 = algebraMap _ (RootGerms W s l) y → g x = κ y) ∧
      ∀ (f : torusInvariants k W) (x : equivariantGerms W s l),
        x.1 = expandRoots W s l m f → g x = h f := by
  let := Fintype.ofFinite W
  have h0 : (Nat.card W : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hkE (y : stableGerms W s) : algebraMap _ (RootGerms W s l) y ∈ equivariantGerms W s l := by
    intro w c
    obtain ⟨v, hv⟩ := c.exists_eq
    rw [algebraMap_rootGerms y v c hv, algebraMap_rootGerms y (w * v) (c.move w), ← mul_smul]
    · rfl
    · change movePoint w.1 c.1 ^ l = _
      rw [← movePoint_pow, hv, ← movePoint_mul]
      rfl
  have hPE (f : torusInvariants k W) : expandRoots W s l m f ∈ equivariantGerms W s l := by
    intro w c
    change torusGerm.expand (movePoint w.1 c.1) m (f : AddMonoidAlgebra k Λ) =
      w.1 • torusGerm.expand c.1 m (f : AddMonoidAlgebra k Λ)
    rw [torusGerm.smul_expand, f.2 _ w.2]
  obtain ⟨g, hg, hu⟩ := exists_ringHom_of_average (bijective_lift (W := W) (s := s) hl hm)
    ({ (torusInvariants k W).val.toRingHom with commutes' := fun _ => rfl } :
      torusInvariants k W →ₐ[PowerInvariants W s l m] AddMonoidAlgebra k Λ)
    (averageFunctions W s l m) (fun p => Subtype.ext (torusAverage_of_mem W p.2))
    (averageGerms W s l) (fun b => funext fun c => by
      change (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • torusGerm.expand (movePoint w⁻¹.1 c.1) m b =
        torusGerm.expand c.1 m (torusAverage W b)
      rw [torusAverage, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [torusGerm.smul_expand, ← movePoint_mul]
      exact congrArg (fun d => torusGerm.expand d m _)
        (congrArg (movePoint · c.1) (mul_inv_cancel w.1)))
    (equivariantGerms W s l) (fun e he => funext fun c => by
      change (Nat.card W : k)⁻¹ • ∑ w : W, w.1 • e (c.move w⁻¹) = e c
      have h1 (w : W) : w.1 • e (c.move w⁻¹) = e c := by
        rw [he]
        exact smul_inv_smul w.1 (e c)
      rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ h0])
    hkE hPE κ h hκ
  refine ⟨g, ⟨fun y x hx => ?_, fun f x hx => ?_⟩, fun g' hg' => hu g' ⟨fun y => ?_, fun f => ?_⟩⟩
  · rw [← hg.1]
    exact congrArg g (Subtype.ext hx)
  · rw [← hg.2]
    exact congrArg g (Subtype.ext hx)
  · exact hg'.1 y _ rfl
  · exact hg'.2 f _ rfl


omit [Module.Finite ℤ Λ] [Finite W] [CharZero k] [IsAlgClosed k] [Module.Free ℤ Λ] in
variable (W) in
/-- The stabiliser of a point fixes its powers. -/
theorem stableGerms_le {c : Multiplicative Λ →* kˣ} (hc : c ^ l = s) :
    stableGerms W s ≤ stableGerms W c := fun y hy w =>
  hy ⟨w.1, w.2.1, by rw [← hc, movePoint_pow, w.2.2]⟩

/-- **The blocks over a point of a torus.** Let `c i` be representatives of the orbits of the
stabiliser of `s` on the points with `l`-th power `s`. Let `κ` be a map on the germs that the
stabiliser of `s` fixes and `h` a map on the invariant functions. If they agree on the functions of
the `l`-th powers, they extend uniquely to a map on the product of the rings of germs that the
stabilisers of the `c i` fix. -/
theorem existsUnique_ringHom_pi (hl : l ≠ 0) (hm : m ≠ 0) {ι : Type*}
    {c : ι → Multiplicative Λ →* kˣ} (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) {Z : Type*} [CommRing Z]
    (κ : stableGerms W s →+* Z) (h : torusInvariants k W →+* Z)
    (hκ : ∀ f, κ (expandInvariants W s (l * m) f) = h (powerInvariants W l f)) :
    ∃! γ : (∀ i, stableGerms W (c i)) →+* Z,
      (∀ y, γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) = κ y) ∧
      ∀ f, γ (fun i => expandInvariants W (c i) m f) = h f := by
  let p (i : ι) : OrbitRoots W s l := ⟨c i, 1, W.one_mem, by rw [hc, movePoint_one]⟩
  have horb (d : OrbitRoots W s l) : ∃ i, ∃ w : W, (p i).move w = d := by
    obtain ⟨w, hw⟩ := d.exists_eq
    obtain ⟨i, v, hv, h⟩ := hsurj (movePoint w.1⁻¹ d.1) (by
      rw [← movePoint_pow, hw, ← movePoint_mul, inv_mul_cancel, movePoint_one])
    refine ⟨i, w * ⟨v, hv⟩, Subtype.ext ?_⟩
    change movePoint (w.1 * v) (c i) = d.1
    rw [movePoint_mul, h, ← movePoint_mul, mul_inv_cancel, movePoint_one]
  let ψ : equivariantGerms W s l →+* ∀ i, stableGerms W (c i) := RingHom.pi fun i =>
    ((Pi.evalRingHom (fun _ => torusGerm k Λ) (p i)).comp
      (equivariantGerms W s l).subtype).codRestrict (stableGerms W (c i)) fun x w => by
        refine (x.2 ⟨w.1, w.2.1⟩ (p i)).symm.trans (congrArg x.1 (Subtype.ext ?_))
        exact w.2.2
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y hxy => Subtype.ext (funext fun d => ?_), fun z => ?_⟩
    · obtain ⟨i, w, rfl⟩ := horb d
      rw [x.2, y.2]
      exact congrArg (w.1 • ·) (congrArg Subtype.val (congrFun hxy i))
    · choose r v hv using horb
      have h1 {i j : ι} {w v : W} (h : (p i).move w = (p j).move v) :
          w.1 • (z i : torusGerm k Λ) = v.1 • (z j : torusGerm k Λ) := by
        have h2 : movePoint (v.1⁻¹ * w.1) (c i) = c j := by
          rw [movePoint_mul, show movePoint w.1 (c i) = movePoint v.1 (c j) from
            congrArg Subtype.val h, ← movePoint_mul, inv_mul_cancel, movePoint_one]
        obtain rfl := hinj i j _ (W.mul_mem (W.inv_mem v.2) w.2) h2
        have h3 := (z i).2 ⟨_, W.mul_mem (W.inv_mem v.2) w.2, h2⟩
        rw [← inv_smul_eq_iff, ← mul_smul]
        exact h3
      refine ⟨⟨fun d => (v d).1 • (z (r d) : torusGerm k Λ), fun w d => ?_⟩, funext fun i =>
        Subtype.ext ?_⟩
      · exact (h1 (v := w * v d) ((hv _).trans (congrArg (OrbitRoots.move w) (hv d).symm))).trans
          (mul_smul w.1 _ _)
      · exact (h1 (w := v (p i)) (v := 1) (j := i) (hv (p i))).trans (one_smul _ _)
  let e := RingEquiv.ofBijective ψ hψ
  obtain ⟨g, ⟨hg1, hg2⟩, hu⟩ := existsUnique_equivariant (s := s) hl hm κ h hκ
  have hs (z) (i : ι) (w : W) : (e.symm z).1 ((p i).move w) = w.1 • (z i : torusGerm k Λ) := by
    rw [(e.symm z).2]
    exact congrArg (w.1 • ·) (congrArg Subtype.val (congrFun (e.apply_symm_apply z) i))
  have hp (i : ι) (w : W) : ((p i).move w).1 ^ l = movePoint w.1 s :=
    congrArg (movePoint w.1) (hc i)
  refine ⟨g.comp e.symm.toRingHom, ⟨fun y => hg1 y _ (funext fun d => ?_),
    fun f => hg2 f _ (funext fun d => ?_)⟩, fun g' hg' => ?_⟩
  · obtain ⟨i, w, rfl⟩ := horb d
    rw [algebraMap_rootGerms y w _ (hp i w)]
    exact hs _ i w
  · obtain ⟨i, w, rfl⟩ := horb d
    exact (hs _ i w).trans ((torusGerm.smul_expand _ _ _ _).trans
      (congrArg (torusGerm.expand _ m) (f.2 _ w.2)))
  · have h1 := hu (g'.comp e.toRingHom) ⟨fun y x hx => ?_, fun f x hx => ?_⟩
    · refine RingHom.ext fun z => ?_
      rw [← h1]
      exact congrArg g' (e.apply_symm_apply z).symm
    · rw [← hg'.1]
      refine congrArg g' (funext fun i => Subtype.ext ((congrFun hx (p i)).trans ?_))
      exact (algebraMap_rootGerms y 1 (p i) (hp i 1)).trans (one_smul _ _)
    · rw [← hg'.2]
      exact congrArg g' (funext fun i => Subtype.ext (congrFun hx (p i)))

end StatementNotions.GenusOne
