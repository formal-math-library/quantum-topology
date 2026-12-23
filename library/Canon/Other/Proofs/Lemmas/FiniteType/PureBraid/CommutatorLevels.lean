import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Nilpotent

/-!
# The lower central series of the pure braid groups from the braids of trees

A family of normal subgroups of the braid groups is closed under folding when a pure braid `z`
commutes with a clasp in it as soon as, with a straight strand added, it commutes there with all
the loops of that strand. A family with this property that contains the braids of the trees with
`n + 2` leaves contains the term `n` of the lower central series of every pure braid group. The
proof iterates the property: the braids whose iterated commutators with the loops of further
strands lie in the family form normal subgroups, and each commutator with a pure braid moves a
braid one step down.
-/

namespace Canon.BraidGroup

open scoped commutatorElement
open BraidWord (IsTreeWord lastClasp)

variable {m : ℕ}

/-- A loop of a further last strand, as a braid. -/
noncomputable def lastLoops (m : ℕ) : FreeGroup (Fin m) →* BraidGroup (m + 1) :=
  FreeGroup.lift (lastLoop m)

/-- Normal subgroups of all braid groups, closed under folding. -/
structure IsFoldClosed (N : ∀ m, Subgroup (BraidGroup m)) : Prop where
  normal : ∀ m, (N m).Normal
  fold : ∀ m (i : Fin (m - 1)) (z : BraidGroup m), toPerm z = 1 →
    (∀ x, ⁅inclusion m.le_succ z, lastLoops m x⁆ ∈ N (m + 1)) → ⁅z, σ i ^ 2⁆ ∈ N m

/-- The braids whose `j`-fold commutators with the loops of `j` further strands lie in the
family. -/
def Level (N : ∀ m, Subgroup (BraidGroup m)) : ℕ → ∀ m, BraidGroup m → Prop
  | 0, m, x => x ∈ N m
  | j + 1, m, x => toPerm x = 1 ∧ ∀ f, Level N j (m + 1) ⁅inclusion m.le_succ x, lastLoops m f⁆

variable {N : ∀ m, Subgroup (BraidGroup m)}

/-- An inclusion turns loops into loops. -/
theorem lastLoops_loopAction (b : BraidGroup m) (f : FreeGroup (Fin m)) :
    lastLoops m (loopAction b f) =
      inclusion m.le_succ b * lastLoops m f * (inclusion m.le_succ b)⁻¹ :=
  inclusion_conj m b f

/-- Every level is a normal subgroup. -/
theorem level_isNormalSubgroup (hN : IsFoldClosed N) : ∀ j m,
    Level N j m 1 ∧ (∀ x y, Level N j m x → Level N j m y → Level N j m (x * y)) ∧
      (∀ x, Level N j m x → Level N j m x⁻¹) ∧
      ∀ u x, Level N j m x → Level N j m (u * x * u⁻¹)
  | 0, m => ⟨one_mem _, fun _ _ => mul_mem, fun _ => inv_mem,
      fun u x h => (hN.normal m).conj_mem x h u⟩
  | j + 1, m => by
    obtain ⟨h1, hmul, hinv, hconj⟩ := level_isNormalSubgroup hN j (m + 1)
    refine ⟨⟨map_one _, fun f => by simpa using h1⟩, fun x y hx hy => ⟨?_, fun f => ?_⟩,
      fun x hx => ⟨?_, fun f => ?_⟩, fun u x hx => ⟨?_, fun f => ?_⟩⟩
    · rw [map_mul, hx.1, hy.1, mul_one]
    · have e : ⁅inclusion m.le_succ (x * y), lastLoops m f⁆ = inclusion m.le_succ x *
          ⁅inclusion m.le_succ y, lastLoops m f⁆ * (inclusion m.le_succ x)⁻¹ *
          ⁅inclusion m.le_succ x, lastLoops m f⁆ := by
        simp only [commutatorElement_def, map_mul]; group
      rw [e]
      exact hmul _ _ (hconj _ _ (hy.2 f)) (hx.2 f)
    · rw [map_inv, hx.1, inv_one]
    · have e : ⁅inclusion m.le_succ x⁻¹, lastLoops m f⁆ = (inclusion m.le_succ x)⁻¹ *
          ⁅inclusion m.le_succ x, lastLoops m f⁆⁻¹ * ((inclusion m.le_succ x)⁻¹)⁻¹ := by
        simp only [commutatorElement_def, map_inv]; group
      rw [e]
      exact hconj _ _ (hinv _ (hx.2 f))
    · rw [map_mul, map_mul, hx.1, map_inv, mul_one, mul_inv_cancel]
    · have e : ⁅inclusion m.le_succ (u * x * u⁻¹), lastLoops m f⁆ = inclusion m.le_succ u *
          ⁅inclusion m.le_succ x, lastLoops m (loopAction u⁻¹ f)⁆ *
          (inclusion m.le_succ u)⁻¹ := by
        rw [lastLoops_loopAction]
        simp only [commutatorElement_def, map_mul, map_inv]; group
      rw [e]
      exact hconj _ _ (hx.2 _)

/-- The level as a subgroup. -/
def levelSubgroup (hN : IsFoldClosed N) (j m : ℕ) : Subgroup (BraidGroup m) where
  carrier := {x | Level N j m x}
  one_mem' := (level_isNormalSubgroup hN j m).1
  mul_mem' := (level_isNormalSubgroup hN j m).2.1 _ _
  inv_mem' := (level_isNormalSubgroup hN j m).2.2.1 _

/-- The level is normal. -/
theorem levelSubgroup_normal (hN : IsFoldClosed N) (j m : ℕ) :
    (levelSubgroup hN j m).Normal :=
  ⟨fun x h u => (level_isNormalSubgroup hN j m).2.2.2 u x h⟩

/-- The elements that commute with every element modulo a normal subgroup, as a subgroup. -/
theorem commutator_closure_mem {G : Type*} [Group G] {S : Set G} {K : Subgroup G} (hK : K.Normal)
    {x : G} (h : ∀ a ∈ S, ⁅x, a⁆ ∈ K) {a : G} (ha : a ∈ Subgroup.closure S) : ⁅x, a⁆ ∈ K := by
  induction ha using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [show ⁅x, a * b⁆ = ⁅x, a⁆ * (a * ⁅x, b⁆ * a⁻¹) by simp only [commutatorElement_def]; group]
    exact mul_mem iha (hK.conj_mem _ ihb a)
  | inv a _ iha =>
    rw [show ⁅x, a⁻¹⁆ = a⁻¹ * ⁅x, a⁆⁻¹ * (a⁻¹)⁻¹ by simp only [commutatorElement_def]; group]
    exact hK.conj_mem _ (inv_mem iha) _

/-- Factors that commute with each other and with both entries drop out of a commutator. -/
theorem commutatorElement_mul_mul {G : Type*} [Group G] {a b s t : G} (hsa : Commute s a)
    (hsb : Commute s b) (hta : Commute t a) (htb : Commute t b) (hst : Commute s t) :
    ⁅s * a, t * b⁆ = ⁅a, b⁆ := by
  have h₁ : Commute s (t * a * b * a⁻¹) :=
    ((hst.mul_right hsa).mul_right hsb).mul_right hsa.inv_right
  have h₂ : Commute t ⁅a, b⁆ := by
    rw [commutatorElement_def]
    exact ((hta.mul_right htb).mul_right hta.inv_right).mul_right htb.inv_right
  calc ⁅s * a, t * b⁆ = s * (a * t) * b * a⁻¹ * s⁻¹ * b⁻¹ * t⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = s * (t * a * b * a⁻¹) * s⁻¹ * b⁻¹ * t⁻¹ := by rw [← hta.eq]; group
    _ = t * a * b * a⁻¹ * b⁻¹ * t⁻¹ := by rw [h₁.eq, mul_inv_cancel_right]
    _ = t * ⁅a, b⁆ * t⁻¹ := by simp only [commutatorElement_def]; group
    _ = _ := by rw [h₂.eq, mul_inv_cancel_right]

/-- A braid acts on the abelianised loops through its permutation. -/
theorem abelianization_loopAction (b : BraidGroup m) (k : Fin m) :
    Abelianization.of (loopAction b (FreeGroup.of k)) =
      Abelianization.of (FreeGroup.of (toPerm b k)) := by
  have key : ∀ (i : Fin (m - 1)) (c : Fin m),
      Abelianization.of (loopAction (σ i) (FreeGroup.of c)) =
          Abelianization.of (FreeGroup.of (Equiv.swap (left i) (right i) c)) ∧
        Abelianization.of (loopAction (σ i)⁻¹ (FreeGroup.of c)) =
          Abelianization.of (FreeGroup.of (Equiv.swap (left i) (right i) c)) := by
    intro i c
    refine ⟨?_, ?_⟩
    · rw [loopAction_σ_of]
      by_cases h₁ : c = left i
      · simp [h₁, artinImageInv_left]
      by_cases h₂ : c = right i
      · subst h₂
        simp [artinImageInv_right, mul_comm, ← mul_assoc]
      · simp [artinImageInv_of_ne i h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · rw [show loopAction (σ i)⁻¹ (FreeGroup.of c) = artinImage i c by simp [loopAction]]
      by_cases h₁ : c = left i
      · subst h₁
        simp [artinImage]
      by_cases h₂ : c = right i
      · simp [h₂, artinImage, (left_ne_right i).symm]
      · simp [artinImage, h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have step : ∀ (g : BraidGroup m) (φ : Equiv.Perm (Fin m)),
      (∀ c, Abelianization.of (loopAction g (FreeGroup.of c)) =
        Abelianization.of (FreeGroup.of (φ c))) → ∀ y z : FreeGroup (Fin m),
      Abelianization.of y = Abelianization.of z →
        Abelianization.of (loopAction g y) = Abelianization.of (loopAction g z) := by
    intro g φ _ y z hyz
    have := congrArg (Abelianization.map (loopAction g).toMonoidHom) hyz
    simpa using this
  induction b using induction_on generalizing k with
  | one => simp
  | σ_mul i b ih =>
    rw [map_mul, MulAut.mul_apply, step _ _ (fun c => (key i c).1) _ _ (ih k), (key i _).1,
      map_mul, Equiv.Perm.mul_apply, toPerm_σ]
  | inv_σ_mul i b ih =>
    rw [map_mul, MulAut.mul_apply, step _ _ (fun c => (key i c).2) _ _ (ih k), (key i _).2,
      map_mul, Equiv.Perm.mul_apply, map_inv toPerm, toPerm_σ, Equiv.swap_inv]

/-- A pure braid fixes the abelianised loops. -/
theorem loopAction_mul_inv_mem (b : BraidGroup m) (hb : toPerm b = 1) (f : FreeGroup (Fin m)) :
    loopAction b f * f⁻¹ ∈ commutator (FreeGroup (Fin m)) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  have h : Abelianization.of.comp (loopAction b).toMonoidHom =
      (Abelianization.of : FreeGroup (Fin m) →* _) :=
    FreeGroup.ext_hom _ _ fun k => by simp [abelianization_loopAction, hb]
  have := DFunLike.congr_fun h f
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply] at this
  rw [map_mul, this, map_inv, mul_inv_cancel]

/-- The pure braids are generated by the conjugates of one clasp. -/
theorem mem_closure_clasps {a : BraidGroup m} (ha : toPerm a = 1) :
    a ∈ Subgroup.closure {g | ∃ u i, g = u * σ i ^ 2 * u⁻¹} := by
  have h : (⟨a, MonoidHom.mem_ker.2 ha⟩ : pureBraidGroup m) ∈
      Subgroup.closure {g : pureBraidGroup m | ∃ a b, IsBand a b g} :=
    (closure_bands m).symm ▸ Subgroup.mem_top _
  have := Subgroup.mem_map_of_mem (pureBraidGroup m).subtype h
  rw [MonoidHom.map_closure] at this
  refine Subgroup.closure_mono ?_ this
  rintro _ ⟨g, ⟨p, q, u, i, rfl, -⟩, rfl⟩
  exact ⟨u, i, rfl⟩

/-- The commutator with a pure braid lowers the level by one. -/
theorem level_commutator (hN : IsFoldClosed N) : ∀ j m (x a : BraidGroup m),
    Level N (j + 1) m x → toPerm a = 1 → Level N j m ⁅x, a⁆
  | 0, m, x, a, hx, ha => by
    refine commutator_closure_mem (hN.normal m) ?_ (mem_closure_clasps ha)
    rintro _ ⟨u, i, rfl⟩
    have hc := hN.fold m i (u⁻¹ * x * u) (by simp [hx.1]) fun f => by
      have := ((level_isNormalSubgroup hN 1 m).2.2.2 u⁻¹ x hx).2 f
      rwa [inv_inv] at this
    have e : ⁅x, u * σ i ^ 2 * u⁻¹⁆ = u * ⁅u⁻¹ * x * u, σ i ^ 2⁆ * u⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact (hN.normal m).conj_mem _ hc u
  | j + 1, m, x, a, hx, ha => by
    refine ⟨by simp [commutatorElement_def, hx.1, ha], fun f => ?_⟩
    set K := levelSubgroup hN j (m + 1)
    have : K.Normal := levelSubgroup_normal hN j (m + 1)
    let q : BraidGroup (m + 1) →* BraidGroup (m + 1) ⧸ K := QuotientGroup.mk' K
    set F : FreeGroup (Fin m) →* _ := q.comp (lastLoops m)
    suffices key : ∀ y b, Level N (j + 2) m y → toPerm b = 1 → ∀ g,
        Commute ⁅(q (inclusion m.le_succ y))⁻¹, (q (inclusion m.le_succ b))⁻¹⁆ (F g) by
      refine (QuotientGroup.eq_one_iff _).1 (?_ : q _ = 1)
      have h := key x⁻¹ a⁻¹ ((level_isNormalSubgroup hN _ m).2.2.1 x hx) (by simp [ha]) f
      simp only [map_inv, inv_inv] at h
      rw [map_commutatorElement, map_commutatorElement, map_commutatorElement,
        commutatorElement_eq_one_iff_commute]
      exact h
    clear hx ha f x a
    intro x a hx ha
    set X := q (inclusion m.le_succ x) with hX
    set A := q (inclusion m.le_succ a) with hA
    have hpure : ∀ g, toPerm (lastLoops m g) = 1 := fun g => by
      rw [← MonoidHom.comp_apply]
      suffices h : toPerm.comp (lastLoops m) = 1 by rw [h]; rfl
      exact FreeGroup.ext_hom _ _ fun k => by simp [lastLoops, toPerm_lastLoop]
    -- the commutators of `X` with the loops are central among the pure braids
    have hcent : ∀ g (b : BraidGroup (m + 1)), toPerm b = 1 →
        Commute (⁅X, F g⁆) (q b) := fun g b hb => by
      have h : q ⁅⁅inclusion m.le_succ x, lastLoops m g⁆, b⁆ = 1 :=
        (QuotientGroup.eq_one_iff _).2 (level_commutator hN j (m + 1) _ b (hx.2 g) hb)
      rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_commute] at h
      exact h
    have hincl : ∀ b, toPerm b = 1 → toPerm (inclusion m.le_succ b) = 1 := fun b hb =>
      toPerm_inclusion m.le_succ b hb
    -- `X` multiplies a loop by a central element, so it fixes commutators of loops
    have hXc : ∀ c ∈ commutator (FreeGroup (Fin m)), X * F c * X⁻¹ = F c := by
      intro c hc
      rw [commutator_eq_closure] at hc
      induction hc using Subgroup.closure_induction with
      | mem c hc =>
        obtain ⟨g, h, rfl⟩ := hc
        have hg : X * F g * X⁻¹ = ⁅X, F g⁆ * F g := by simp [commutatorElement_def]
        have hh : X * F h * X⁻¹ = ⁅X, F h⁆ * F h := by simp [commutatorElement_def]
        rw [map_commutatorElement, conjugate_commutatorElement, hg, hh]
        have c₁ := hcent g _ (hpure g)
        have c₂ := hcent g _ (hpure h)
        have c₃ := hcent h _ (hpure g)
        have c₄ := hcent h _ (hpure h)
        have c₅ : Commute ⁅X, F g⁆ ⁅X, F h⁆ := by
          rw [show ⁅X, F h⁆ = q ⁅inclusion m.le_succ x, lastLoops m h⁆ from
            (map_commutatorElement q _ _).symm]
          exact hcent g _ (by simp [commutatorElement_def, hincl x hx.1, hpure])
        exact commutatorElement_mul_mul c₁ c₂ c₃ c₄ c₅
      | one => simp
      | mul y z _ _ hy hz => rw [map_mul, show X * (F y * F z) * X⁻¹ =
          (X * F y * X⁻¹) * (X * F z * X⁻¹) by group, hy, hz]
      | inv y _ hy => rw [map_inv, show X * (F y)⁻¹ * X⁻¹ = (X * F y * X⁻¹)⁻¹ by group, hy]
    -- `X` and `A` act on the loops by commuting maps
    have hAf : ∀ g, A * F g * A⁻¹ = F (loopAction a g) := fun g => by
      simp [F, A, q, lastLoops_loopAction]
    have comm : ∀ g, X * A * F g * A⁻¹ * X⁻¹ = A * X * F g * X⁻¹ * A⁻¹ := by
      intro g
      set c := loopAction a g * g⁻¹ with hc
      have h₁ : A * F g * A⁻¹ = F c * F g := by rw [hAf, ← map_mul, hc, inv_mul_cancel_right]
      have hs := hcent g _ (hincl a ha)
      rw [← hA] at hs
      calc X * A * F g * A⁻¹ * X⁻¹ = X * (A * F g * A⁻¹) * X⁻¹ := by group
        _ = (X * F c * X⁻¹) * (X * F g * X⁻¹) := by rw [h₁]; group
        _ = F c * (⁅X, F g⁆ * F g) := by
          rw [hXc c (loopAction_mul_inv_mem a ha g)]; simp [commutatorElement_def]
        _ = ⁅X, F g⁆ * (A * F g * A⁻¹) := by
          rw [h₁, ← mul_assoc, ← mul_assoc,
            show F c * ⁅X, F g⁆ = ⁅X, F g⁆ * F c from (hcent g _ (hpure c)).eq.symm]
        _ = A * ⁅X, F g⁆ * F g * A⁻¹ := by rw [← hs.eq]; group
        _ = _ := by simp only [commutatorElement_def]; group
    intro g
    calc ⁅X⁻¹, A⁻¹⁆ * F g = X⁻¹ * A⁻¹ * (X * A * F g * A⁻¹ * X⁻¹) * (X * A) := by
          simp only [commutatorElement_def]; group
      _ = F g * ⁅X⁻¹, A⁻¹⁆ := by rw [comm g]; simp only [commutatorElement_def]; group

/-- A braid on the first strands commutes with what commutes with their generators. -/
theorem commute_inclusion {l n : ℕ} (h : l ≤ n) {y : BraidGroup n}
    (hy : ∀ a : ℕ, a + 1 < l → Commute (natGen n a) y) (b : BraidGroup l) :
    Commute (inclusion h b) y := by
  have hσ : ∀ a : Fin (l - 1), Commute (inclusion h (σ a)) y := fun a => by
    have := hy a (by omega)
    rwa [natGen_of_lt (show (a : ℕ) < n - 1 by omega), ← inclusion_σ h] at this
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih => rw [map_mul]; exact (hσ i).mul_left ih
  | inv_σ_mul i b ih => rw [map_mul, map_inv]; exact (hσ i).inv_left.mul_left ih

/-- Carrying a position to the last one passes the position `l` on the way. -/
theorem toLast_eq_mul {j l : ℕ} (h : j ≤ l) (hl : l ≤ m) :
    toLast m j = toLast m l * inclusion (Nat.succ_le_succ hl) (toLast l j) := by
  rcases eq_or_lt_of_le h with rfl | hj
  · simp [toLast_of_le]
  · rw [toLast_succ m (show j < m by omega), toLast_succ l hj, toLast_eq_mul hj hl, map_mul,
      natGen_of_lt (show j < l + 1 - 1 by omega), inclusion_σ, natGen_of_lt (by omega), mul_assoc]
termination_by l - j

/-- With straight strands added before the new one, a commutator with one of its loops is
conjugate to the same commutator without them. -/
theorem commutator_inclusion_lastLoop {d : ℕ} (h : d ≤ m) (x : BraidGroup d) (i : Fin d) :
    ⁅inclusion (h.trans m.le_succ) x, lastLoop m (Fin.castLE h i)⁆ =
      toLast m d * inclusion (Nat.succ_le_succ h) ⁅inclusion d.le_succ x, lastLoop d i⁆ *
        (toLast m d)⁻¹ := by
  have hT : Commute (inclusion (h.trans m.le_succ) x) (toLast m d) :=
    commute_inclusion _ (fun a ha => commute_toLast m ha) _
  have hl : lastLoop m (Fin.castLE h i) = toLast m d *
      inclusion (Nat.succ_le_succ h) (lastLoop d i) * (toLast m d)⁻¹ := by
    rw [lastLoop, lastLoop, Fin.val_castLE, toLast_eq_mul (show (i : ℕ) + 1 ≤ d by omega) h,
      map_mul, map_mul, map_pow, map_inv, natGen_of_lt (show (i : ℕ) < d + 1 - 1 by omega),
      inclusion_σ, natGen_of_lt (show (i : ℕ) < m + 1 - 1 by omega)]
    group
  rw [map_commutatorElement, inclusion_inclusion, hl, conjugate_commutatorElement,
    hT.symm.eq, mul_inv_cancel_right]

/-- The braid of a tree, with straight strands, lies in the level counting the missing nodes, when
the braids of the trees with all nodes lie in the family. -/
theorem level_tree (hN : IsFoldClosed N) {n : ℕ}
    (hn : ∀ m (h : n + 2 ≤ m) (x : BraidWord (n + 2)), IsTreeWord n x →
      inclusion h (ofWord x) ∈ N m) :
    ∀ j d, d + j = n → ∀ m (h : d + 2 ≤ m) (x : BraidWord (d + 2)), IsTreeWord d x →
      Level N j m (inclusion h (ofWord x))
  | 0, d, e, m, h, x, hx => by
    obtain rfl : d = n := e
    exact hn m h x hx
  | j + 1, d, e, m, h, x, hx => by
    refine ⟨toPerm_inclusion h _ hx.isPure, fun f => ?_⟩
    have hf : lastLoops m f ∈ Subgroup.closure (Set.range (lastLoop m)) := by
      rw [← FreeGroup.range_lift_eq_closure]
      exact ⟨f, rfl⟩
    refine commutator_closure_mem (levelSubgroup_normal hN j (m + 1)) ?_ hf
    rintro _ ⟨i, rfl⟩
    have hX : inclusion m.le_succ (inclusion h (ofWord x)) =
        inclusion (h.trans m.le_succ) (ofWord x) := by
      rw [inclusion_inclusion]
    rw [hX]
    by_cases hi : (i : ℕ) < d + 2
    · have e' := commutator_inclusion_lastLoop h (ofWord x) ⟨i, hi⟩
      rw [show Fin.castLE h ⟨(i : ℕ), hi⟩ = i from Fin.ext rfl] at e'
      show Level N j (m + 1) _
      rw [e', ← BraidWord.ofWord_grow]
      exact (level_isNormalSubgroup hN j (m + 1)).2.2.2 _ _
        (level_tree hN hn j (d + 1) (by omega) (m + 1) _ _ (hx.grow _))
    · have hc : Commute (inclusion (h.trans m.le_succ) (ofWord x)) (lastLoop m i) := by
        refine commute_inclusion _ (fun a ha => ?_) _
        rw [lastLoop]
        have hb := commute_toLast m (show a + 1 < (i : ℕ) + 1 by omega)
        exact (hb.mul_right ((commute_natGen (Or.inl (by omega))).pow_right 2)).mul_right
          hb.inv_right
      rw [commutatorElement_eq_one_iff_commute.2 hc]
      exact one_mem _

/-- The term `n` of the lower central series of the pure braid group lies in a fold-closed family
that contains the braids of the trees with `n + 2` leaves. -/
theorem mem_of_mem_lowerCentralSeries (hN : IsFoldClosed N) {n : ℕ}
    (hn : ∀ m (h : n + 2 ≤ m) (x : BraidWord (n + 2)), IsTreeWord n x →
      inclusion h (ofWord x) ∈ N m) {g : pureBraidGroup m}
    (hg : g ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries n) : (g : BraidGroup m) ∈ N m :=
        by
  suffices key : ∀ i j, i + j = n → ∀ g : pureBraidGroup m,
      g ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries i → Level N j m g from
    key n 0 rfl g hg
  intro i
  induction i with
  | zero =>
    intro j hj g _
    have hj' : j = n := by omega
    subst hj'
    refine (Subgroup.closure_le (levelSubgroup hN j m)).2 ?_
      (mem_closure_clasps (MonoidHom.mem_ker.1 g.2))
    rintro _ ⟨u, i, rfl⟩
    obtain ⟨c, hc, -, -⟩ := exists_conj_first i
    have hm : 2 ≤ m := by have := i.isLt; omega
    have hclasp : Level N j m (σ (⟨0, i.pos⟩ : Fin (m - 1)) ^ 2) := by
      have h := level_tree hN hn j 0 (by omega) m hm _ IsTreeWord.clasp
      simpa [BraidWord.brunnianWord, ofWord, pow_two] using h
    have h := (level_isNormalSubgroup hN j m).2.2.2 (u * c) _ hclasp
    have e : u * σ i ^ 2 * u⁻¹ = u * c * σ (⟨0, i.pos⟩ : Fin (m - 1)) ^ 2 * (u * c)⁻¹ := by
      rw [hc, conj_pow]; group
    rw [SetLike.mem_coe, e]
    exact h
  | succ i ih =>
    intro j hj g hg
    have hle : (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries (i + 1) ≤
        (levelSubgroup hN j m).comap (pureBraidGroup m).subtype := by
      rw [Subgroup.lowerCentralSeries_succ]
      refine Subgroup.commutator_le.2 fun p hp q _ => ?_
      show Level N j m _
      rw [map_commutatorElement]
      exact level_commutator hN j m _ _ (ih (j + 1) (by omega) p hp) (MonoidHom.mem_ker.1 q.2)
    exact hle hg

end Canon.BraidGroup
