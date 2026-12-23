/-
Subfactor planar algebras computed in a subfactor calculus.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Closed
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# Subfactor planar algebras from a subfactor calculus

In a subfactor calculus the closures around the two sides agree for any number of strings, and
operations which are computed in such a calculus form a subfactor planar algebra.

## Main results

* `PlanarEmbedding.SubfactorCalculus.coeff_leftClosure`: the two closures agree.
* `PlanarEmbedding.SubfactorCalculus.rightTrace_star_mul_self`: the trace form in the calculus.
* `PlanarEmbedding.SubfactorCalculus.isSubfactor`: operations computed in the calculus form a
  subfactor planar algebra.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar (Slice Colour Picture Operations IsSubfactor)

universe u

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

variable (K : SliceCalculus W) {s : Bool}

/-- A cap on the left of nested caps may be moved above them. -/
theorem contract_cap_left {b c p m : ℕ} {y : W s} (hy : y ∈ K.gr s (m + 2 + (b + b)))
    (hpc : p ≤ c) (hc : c ≤ m) :
    K.contract c b (K.cap p y) = K.cap p (K.contract (c + 2) b y) := by
  induction b generalizing c m with
  | zero => simp
  | succ b ih =>
    rw [contract_succ, contract_succ,
      ih (c := c + 1) (m := m + 2) (by convert hy using 2; omega) (by omega) (by omega),
      show c + 1 + 2 = c + 2 + 1 by omega]
    exact (K.cap_cap (K.contract_mem (m := m + 4) (by convert hy using 2; omega) (by omega))
      hpc hc).symm

/-- The innermost of nested caps comes first. -/
theorem contract_succ_inner (c b : ℕ) (y : W s) :
    K.contract c (b + 1) y = K.contract c b (K.cap (c + b) y) := by
  rw [K.contract_add b 1 c]
  rfl

end SliceCalculus

namespace SubfactorCalculus

variable (K : SubfactorCalculus W)

/-- Closing all strings around the left gives the same number as closing them around the
right. -/
theorem coeff_leftClosure (n : ℕ) :
    ∀ {s : Bool} {x : W s}, x ∈ K.gr s (n + n) →
      K.coeff (K.contract 0 n (K.contract 0 n (K.ins n x (K.idn (shade s n) n)))) =
        K.coeff (K.contract 0 n x) := by
  induction n with
  | zero =>
    intro s x hx
    show K.coeff (K.ins 0 x (K.unit s)) = K.coeff x
    rw [K.ins_unit hx]
  | succ n ih =>
    intro s x hx
    have hu : shade s (n + 1) = shade (!s) n := by
      rw [Nat.add_comm, shade_add, shade_succ, shade_zero]
    have hback : shade (shade (!s) n) n = !s := by
      rw [← shade_add, shade_even (!s) ⟨n, rfl⟩]
    have ht : s = shade (!s) 1 := (Bool.not_not s).symm
    have harc : K.cup 0 (K.unit (!s)) ∈ K.gr (!s) 2 := K.cup_mem (K.unit_mem _) le_rfl
    have hx' : x ∈ K.gr s (2 + (n + n)) := by convert hx using 2; omega
    have hZ : K.ins 1 x (K.cup 0 (K.unit (!s))) ∈ K.gr (!s) (n + n + 4) := by
      convert K.ins_mem ht hx harc (by omega) using 2; omega
    have hcapZ : K.cap 0 (K.ins 1 x (K.cup 0 (K.unit (!s)))) ∈ K.gr (!s) (n + n + 2) :=
      K.cap_mem hZ (by omega)
    have hE : K.cap (n + n) (K.cap 0 (K.ins 1 x (K.cup 0 (K.unit (!s))))) ∈
        K.gr (!s) (n + n) := K.cap_mem hcapZ le_rfl
    have h := ih hE
    have hright : K.contract 0 n (K.cap (n + n) (K.cap 0 (K.ins 1 x (K.cup 0 (K.unit (!s)))))) =
        K.cap 0 (K.cap 0 (K.ins 1 (K.contract 1 n x) (K.cup 0 (K.unit (!s))))) := by
      rw [show n + n = 0 + (n + n) by omega,
        K.contract_cap_right (m := 0) (by convert hcapZ using 2; omega) le_rfl le_rfl,
        K.contract_cap_left (m := 2) (by convert hZ using 2; omega) le_rfl (by omega),
        K.ins_contract ht hx' harc (by omega) (by omega)]
    rw [hright, K.coeff_cap_ins_arc (K.contract_mem (m := 2) hx' (by omega))] at h
    have hidn : K.idn (shade (!s) n) n ∈ K.gr (shade (!s) n) (n + n) := K.idn_mem n
    have hY : K.ins (n + 1) x (K.idn (shade (!s) n) (n + 1)) ∈
        K.gr (shade (!s) n) (n + n + 4 + (n + n)) := by
      convert K.ins_mem (?_ : s = shade (shade (!s) n) (n + 1)) hx (K.idn_mem (n + 1))
        (by omega) using 2
      · omega
      · rw [shade_succ, hback, Bool.not_not]
    have hleft : K.ins n (K.cap (n + n) (K.cap 0 (K.ins 1 x (K.cup 0 (K.unit (!s))))))
        (K.idn (shade (!s) n) n) =
        K.cap (n + (n + n)) (K.cap n (K.ins (n + 1) x (K.idn (shade (!s) n) (n + 1)))) := by
      rw [K.ins_cap hback.symm hcapZ hidn (by omega) le_rfl,
        K.ins_cap (q := 0) (j := n + n + 2) hback.symm hZ hidn (by omega) (by omega),
        K.ins_ins hback.symm ht harc hx hidn (by omega) (by omega), Nat.add_zero]
      congr 3
      rw [K.idn_succ, K.cup_eq_ins hidn (by omega), hback]
    have hcapY : K.cap n (K.ins (n + 1) x (K.idn (shade (!s) n) (n + 1))) ∈
        K.gr (shade (!s) n) (n + n + 2 + (n + n)) :=
      K.cap_mem (by convert hY using 2; omega) (by omega)
    rw [hleft, K.contract_cap_right hcapY (Nat.zero_le n) (by omega)] at h
    have e1 := K.contract_succ_inner (s := shade (!s) n) 0 n
    simp only [Nat.zero_add] at e1
    rw [hu, e1, e1]
    exact h.trans rfl

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable (O : Operations P) (emb : ∀ c, P c →ₗ[ℂ] W c.1)

/-- The right trace is the closure. -/
theorem rightTrace_eq (hinj : ∀ c, Function.Injective (emb c))
    (hmem : ∀ c x, emb c x ∈ K.gr c.1 (2 * c.2))
    (hact : ∀ {κ : Type} {Z : κ → Colour} {Y : Colour} (T : Picture Z Y) (z : ∀ i, P (Z i)),
      emb Y (O.act T z) = K.eval (fun i => emb (Z i) (z i)) T.word (K.unit Y.1))
    {s : Bool} {n : ℕ} (x : P (s, n)) :
    O.rightTrace x = K.coeff (K.contract 0 n (emb (s, n) x)) := by
  have hempty : ∀ s, emb (s, 0) (O.empty s) = K.unit s := fun s =>
    (hact (Picture.empty s) nofun).trans rfl
  have hne : ∀ s, O.empty s ≠ 0 := fun s h => by
    have h1 := K.coeff_unit s
    rw [← hempty s, h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hgr0 : ∀ (s : Bool) (y : P (s, 0)), emb (s, 0) y ∈ K.gr s 0 := fun s y => hmem (s, 0) y
  have hspan : ∀ (s : Bool) (y : P (s, 0)), K.coeff (emb (s, 0) y) • O.empty s = y :=
    fun s y => hinj _ (by rw [map_smul, hempty]; exact (K.eq_coeff_smul (hgr0 s y)).symm)
  have hscalar : ∀ (s : Bool) (y : P (s, 0)), O.scalar s y = K.coeff (emb (s, 0) y) := by
    intro s y
    have hu : ∃! c : ℂ, c • O.empty s = y :=
      ⟨_, hspan s y, fun d hd => smul_left_injective ℂ (hne s) (hd.trans (hspan s y).symm)⟩
    rw [Operations.scalar, dif_pos hu]
    exact smul_left_injective ℂ (hne s) (hu.exists.choose_spec.trans (hspan s y).symm)
  rw [Operations.rightTrace, hscalar, hact]
  refine congrArg K.coeff ?_
  show K.eval (fun _ : Unit => emb (s, n) x)
    (Slice.disc 0 () :: ShadedPlanar.maxes 0 n) (K.unit s) = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  exact congrArg _ (K.ins_unit (hmem (s, n) x))

/-- The trace of `x* x` is the closure of the reflected box of `x` beside the box of `x`. -/
theorem rightTrace_star_mul_self (hinj : ∀ c, Function.Injective (emb c))
    (hmem : ∀ c x, emb c x ∈ K.gr c.1 (2 * c.2))
    (hact : ∀ {κ : Type} {Z : κ → Colour} {Y : Colour} (T : Picture Z Y) (z : ∀ i, P (Z i)),
      emb Y (O.act T z) = K.eval (fun i => emb (Z i) (z i)) T.word (K.unit Y.1))
    (hstar : ∀ (c : Colour) (z : P c), emb c (O.star z) = K.adj (emb c z))
    {s : Bool} {n : ℕ} (x : P (s, n)) :
    O.rightTrace (O.mul (O.star x) x) = K.coeff (K.contract 0 n
      (K.contract n n (K.ins 0 (K.adj (emb (s, n) x)) (emb (s, n) x)))) := by
  have hx' : emb (s, n) x ∈ K.gr s (n + n) := by rw [← two_mul]; exact hmem (s, n) x
  rw [K.rightTrace_eq O emb hinj hmem hact]
  refine congrArg (fun w => K.coeff (K.contract 0 n w)) ?_
  unfold Operations.mul
  rw [hact]
  show K.eval (fun b => emb (s, n) (bif b then x else O.star x))
    (Slice.disc 0 false :: Slice.disc (2 * n) true :: ShadedPlanar.maxes n n)
    (K.unit s) = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  refine congrArg _ ?_
  show K.ins (2 * n) (emb (s, n) x) (K.ins 0 (emb (s, n) (O.star x)) (K.unit s)) = _
  rw [hstar, K.ins_unit (K.adj_mem hx'), two_mul]
  exact (K.ins_zero_comm (K.adj_mem hx') hx' ⟨n, rfl⟩).symm

/-- **Operations computed in a subfactor calculus form a subfactor planar algebra.** -/
theorem isSubfactor (hinj : ∀ c, Function.Injective (emb c))
    (hmem : ∀ c x, emb c x ∈ K.gr c.1 (2 * c.2))
    (hact : ∀ {κ : Type} {Z : κ → Colour} {Y : Colour} (T : Picture Z Y) (z : ∀ i, P (Z i)),
      emb Y (O.act T z) = K.eval (fun i => emb (Z i) (z i)) T.word (K.unit Y.1))
    (hstar : ∀ (c : Colour) (z : P c), emb c (O.star z) = K.adj (emb c z)) :
    IsSubfactor O K.δ := by
  obtain ⟨hP, hloop⟩ := K.toStarCalculus.isPlanarStarAlgebra O emb hinj hmem hact hstar
  have hempty : ∀ s, emb (s, 0) (O.empty s) = K.unit s := fun s =>
    (hact (Picture.empty s) nofun).trans rfl
  have hne : ∀ s, O.empty s ≠ 0 := fun s h => by
    have h1 := K.coeff_unit s
    rw [← hempty s, h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hgr0 : ∀ (s : Bool) (y : P (s, 0)), emb (s, 0) y ∈ K.gr s 0 := fun s y => hmem (s, 0) y
  have hspan : ∀ (s : Bool) (y : P (s, 0)), K.coeff (emb (s, 0) y) • O.empty s = y :=
    fun s y => hinj _ (by rw [map_smul, hempty]; exact (K.eq_coeff_smul (hgr0 s y)).symm)
  have hscalar : ∀ (s : Bool) (y : P (s, 0)), O.scalar s y = K.coeff (emb (s, 0) y) := by
    intro s y
    have hu : ∃! c : ℂ, c • O.empty s = y :=
      ⟨_, hspan s y, fun d hd => smul_left_injective ℂ (hne s) (hd.trans (hspan s y).symm)⟩
    rw [Operations.scalar, dif_pos hu]
    exact smul_left_injective ℂ (hne s) (hu.exists.choose_spec.trans (hspan s y).symm)
  refine
    { toIsPlanarStarAlgebra := hP
      finiteDimensional := fun c => ?_
      empty_ne_zero := hne
      exists_smul_empty := fun s y => ⟨_, hspan s y⟩
      pos_delta := K.δ_pos
      loop := hloop
      spherical := fun s n x => ?_
      positive := fun n x hx => ?_ }
  · have := K.finite c.1 (2 * c.2)
    exact FiniteDimensional.of_injective ((emb c).codRestrict _ (hmem c))
      ((LinearMap.injective_codRestrict_iff (hmem c)).2 (hinj c))
  · have hx : emb (s, n) x ∈ K.gr s (n + n) := by rw [← two_mul]; exact hmem (s, n) x
    rw [K.rightTrace_eq O emb hinj hmem hact, ← K.coeff_leftClosure n hx, Operations.leftTrace, hscalar, hact]
    have key : ∀ u, u = shade s n →
        K.coeff (K.eval (s := u) (fun _ : Unit => emb (s, n) x)
          (ShadedPlanar.mins 0 n ++
            Slice.disc n () :: (ShadedPlanar.maxes 0 n ++ ShadedPlanar.maxes 0 n)) (K.unit u)) =
          K.coeff (K.contract 0 n (K.contract 0 n
            (K.ins n (emb (s, n) x) (K.idn (shade s n) n)))) := by
      rintro _ rfl
      rw [SliceCalculus.eval_append, SliceCalculus.eval_cons, SliceCalculus.eval_append,
        SliceCalculus.eval_maxes, SliceCalculus.eval_maxes,
        K.eval_mins le_rfl (K.unit_mem _), shade_zero, K.ins_unit (K.idn_mem n)]
      rfl
    exact key _ (sliceShade_eq s n)
  · have hx' : emb (false, n) x ∈ K.gr false (n + n) := by rw [← two_mul]; exact hmem _ x
    obtain ⟨r, hr, e⟩ := K.positive hx' fun h => hx (hinj _ (by rw [h, map_zero]))
    exact ⟨r, hr, (K.rightTrace_star_mul_self O emb hinj hmem hact hstar x).trans e⟩

end SubfactorCalculus

end PlanarEmbedding

end
