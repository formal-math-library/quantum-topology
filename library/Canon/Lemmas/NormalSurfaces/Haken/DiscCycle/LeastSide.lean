/-
Least sides of finite trace classes.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.BoundarySums
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LastTwins
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteSide

/-!
# Least sides

Order the finite sides of finite trace classes by their named points, then arcs, then pieces.
Let every least side and the side of the twin class have equally many points and lie on the same
geometric sides.  Then the two have one size.  Among the least sides without inner trace take a
crossing in a column whose twin is as high as possible: the side of the twin has no inner trace
either, as an innermost side in it would have a crossing higher up.

## Main definitions

* `NormalSurfaces.Haken.Naming.sideSize`: the size of a set of regions.
* `NormalSurfaces.Haken.Naming.IsLeastSide`: a side of least size.

## Main results

* `NormalSurfaces.Haken.Naming.sideSize_twin`: same sides and points, same size.
* `NormalSurfaces.Haken.Naming.exists_leastPair`: twin sides without inner traces.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

variable (N) in
/-- The named points, arcs and pieces of a set of regions, in this order of weight. -/
noncomputable def sideSize (f : CellFlag x × ℕ → Bool) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (Nat.card {φ // N.chosenAt f 2 φ = true},
    toLex (Nat.card {φ // N.chosenAt f 1 φ = true}, Nat.card {φ // N.chosenAt f 0 φ = true}))

variable (N) in
/-- A finite side of the class of a trace, of least size. -/
structure IsLeastSide (p : CellFlag x × ℕ) (f : CellFlag x × ℕ → Bool) : Prop where
  /-- The class is that of a trace. -/
  isTrace : N.IsTrace p.1 p.2
  /-- It is its side. -/
  side : N.IsFiniteSide (N.traceClass p) f
  /-- No side is smaller. -/
  le : ∀ q f', N.IsTrace q.1 q.2 → N.IsFiniteSide (N.traceClass q) f' →
    N.sideSize f ≤ N.sideSize f'

variable (N) in
/-- No trace has both sides chosen. -/
def HasNoInner (f : CellFlag x × ℕ → Bool) : Prop :=
  ∀ φ v, N.IsTrace φ v → f (φ, v) = true → f (φ, v + 1) = true → False

/-- Traces of one curve have one class. -/
theorem traceClass_eq {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) :
    N.traceClass p = N.traceClass q :=
  Set.ext fun _ => ⟨fun h' => Setoid.trans' _ (Setoid.symm' _ h) h', Setoid.trans' _ h⟩

/-- The flags chosen at a name are finitely many. -/
theorem IsFiniteSide.finite_chosenAt {C : Set (CellFlag x × ℕ)} {f : CellFlag x × ℕ → Bool}
    (hf : N.IsFiniteSide C f) (s : Fin 3) : {φ | N.chosenAt f s φ = true}.Finite :=
  (hf.finite.image Prod.fst).subset fun φ hφ => ⟨(φ, flagHeight (N.names s) φ), hφ, rfl⟩

/-- A smaller set has at most the size. -/
theorem sideSize_mono {C : Set (CellFlag x × ℕ)} {f f' : CellFlag x × ℕ → Bool}
    (hf : N.IsFiniteSide C f) (hle : ∀ r, f' r = true → f r = true) :
    N.sideSize f' ≤ N.sideSize f ∧
      (N.sideSize f' = N.sideSize f → ∀ s φ, N.chosenAt f' s φ = N.chosenAt f s φ) := by
  have hsub : ∀ s, {φ | N.chosenAt f' s φ = true} ⊆ {φ | N.chosenAt f s φ = true} :=
    fun s φ h => hle _ h
  have hcard : ∀ s, Nat.card {φ // N.chosenAt f' s φ = true} ≤
      Nat.card {φ // N.chosenAt f s φ = true} := fun s =>
    Nat.card_mono (hf.finite_chosenAt s) (hsub s)
  refine ⟨?_, fun he s φ => ?_⟩
  · unfold sideSize
    simp only [Prod.Lex.toLex_le_toLex]
    have h₀ := hcard 0
    have h₁ := hcard 1
    have h₂ := hcard 2
    rcases h₂.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h₁.lt_or_eq.imp id fun e => ⟨e, h₀⟩⟩
  · simp only [sideSize, toLex_inj, Prod.mk.injEq] at he
    have hs : Nat.card {φ // N.chosenAt f' s φ = true} =
        Nat.card {φ // N.chosenAt f s φ = true} := by
      fin_cases s
      exacts [he.2.2, he.2.1, he.1]
    have e := Set.eq_of_subset_of_ncard_le (hsub s)
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hs.ge) (hf.finite_chosenAt s)
    exact Bool.eq_iff_iff.2 (Set.ext_iff.1 e φ)

/-- **Every side contains one without inner trace**, when all components are infinite. -/
theorem exists_le_hasNoInner
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hsc : IsFlipSimplyConnected ![endPerm x, sidePerm x, g.sheetPerm hx])
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    {p : CellFlag x × ℕ} {f : CellFlag x × ℕ → Bool} (hp : N.IsTrace p.1 p.2)
    (hf : N.IsFiniteSide (N.traceClass p) f) :
    ∃ q f', N.IsTrace q.1 q.2 ∧ N.IsFiniteSide (N.traceClass q) f' ∧ N.HasNoInner f' ∧
      ∀ r, f' r = true → f r = true := by
  obtain ⟨n, hn⟩ : ∃ n, {r | f r = true}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p f with
  | _ n ih =>
    by_cases hin : N.HasNoInner f
    · exact ⟨p, f, hp, hf, hin, fun _ h => h⟩
    simp only [HasNoInner, not_forall] at hin
    obtain ⟨φ, v, hv, h₁, h₂, -⟩ := hin
    have hne : ¬ N.traceSetoid p (φ, v) := fun h =>
      (hf.jump φ v hv).2 h (h₁.trans h₂.symm)
    have hfin : (N.traceClass (φ, v)).Finite := hf.finite.subset fun r hr => by
      exact ((hf.eq_of_notMem (p := (φ, v)) hv (fun s hs hps => hne (Setoid.trans' _ hps
        (Setoid.symm' _ hs))) hr).1.trans h₁)
    obtain ⟨f', hf'⟩ := exists_isFiniteSide hsurf hsc hfin
      (fun r hr => (N.isTrace_iff_of_traceSetoid hr).1 hv)
      fun a b hab ha => Setoid.trans' N.traceSetoid ha (Relation.EqvGen.rel a b hab)
    have hle : ∀ r, f' r = true → f r = true := fun r =>
      hf.le_of_mem hinf (q := (φ, v)) hp hv hf' hne h₁
    have hlt : {r | f' r = true}.ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨hle, fun hsub => ?_⟩ hf.finite
      exact (hf'.jump φ v hv).2 (Setoid.refl' N.traceSetoid _)
        ((show f' (φ, v) = true from hsub h₁).trans
          (show f' (φ, v + 1) = true from hsub h₂).symm)
    obtain ⟨q, f'', hq, hf'', hin'', hle''⟩ := ih _ hlt (p := (φ, v)) hv hf' rfl
    exact ⟨q, f'', hq, hf'', hin'', fun r h => hle r (hle'' r h)⟩

variable (N) in
/-- The regions beside a trace of a column. -/
theorem columnRegion_eq_traceSide (C : Column τ) {k h h' : ℕ} (hk : k < edgeCount x C.edge)
    (hh : h < 2 * N.columnTotal C) (hh' : h' = h ∨ h' = h + 1) :
    N.columnRegion C k hk h' = traceSide (N.columnTrace C k hk h) (decide (h' % 2 = 1)) := by
  refine Prod.ext rfl ?_
  unfold columnRegion columnTrace traceSide
  dsimp only
  split_ifs with h₁ h₂ h₂ <;> simp only [decide_eq_decide] at h₂ <;> omega

/-- What a set chooses beside a trace of a column. -/
theorem columnChoice_side (f : CellFlag x × ℕ → Bool) (C : Column τ) {k h h' : ℕ}
    (hk : k < edgeCount x C.edge) (hh : h < 2 * N.columnTotal C) (hh' : h' = h ∨ h' = h + 1) :
    N.columnChoice f C k h' = f (traceSide (N.columnTrace C k hk h) (decide (h' % 2 = 1))) := by
  rw [columnChoice, dif_pos hk, N.columnRegion_eq_traceSide C hk hh hh']

/-- The signed change of a set across a trace, from the first summand to the second. -/
def sideDiff (f : CellFlag x × ℕ → Bool) (p : CellFlag x × ℕ) : ℤ :=
  ((f (traceSide p false)).toNat : ℤ) - (f (traceSide p true)).toNat

variable {p : CellFlag x × ℕ} {f f₂ : CellFlag x × ℕ → Bool}

/-- The sides agree along the whole class. -/
theorem same_sides (hf : N.IsFiniteSide (N.traceClass p) f)
    (hf₂ : N.IsFiniteSide (N.traceClass (N.twin p)) f₂)
    (hj : ∀ j, f (traceSide p j) = f₂ (traceSide (N.twin p) (!j))) {q : CellFlag x × ℕ}
    (hq : N.traceSetoid p q) (j : Bool) :
    f (traceSide q j) = f₂ (traceSide (N.twin q) (!j)) := by
  rw [← hf.patch _ _ (N.patchSetoid_traceSide hq j), hj j,
    hf₂.patch _ _ (N.patchSetoid_traceSide (N.twin_traceSetoid hq) (!j))]

/-- **Same sides and as many points give the same size.** -/
theorem sideSize_twin
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hp : N.IsTrace p.1 p.2) (hf : N.IsFiniteSide (N.traceClass p) f)
    (hf₂ : N.IsFiniteSide (N.traceClass (N.twin p)) f₂)
    (hj : ∀ j, f (traceSide p j) = f₂ (traceSide (N.twin p) (!j)))
    (hpoints : Nat.card {φ // N.chosenAt f 2 φ = true} =
      Nat.card {φ // N.chosenAt f₂ 2 φ = true}) : N.sideSize f₂ = N.sideSize f := by
  have hne := hf.not_traceSetoid_twin hexact hp
  have hoff : ∀ {h : CellFlag x × ℕ → Bool} {r : CellFlag x × ℕ}, N.IsTrace r.1 r.2 →
      h r = h (r.1, r.2 + 1) → sideDiff h r = 0 := fun {h r} _ e => by
    unfold sideDiff traceSide
    rcases Nat.mod_two_eq_zero_or_one r.2 with hr | hr <;> simp [hr, e]
  have hdiff : ∀ r, N.IsTrace r.1 r.2 → sideDiff f₂ (N.twin r) = -sideDiff f r := by
    intro r hr
    by_cases hpr : N.traceSetoid p r
    · unfold sideDiff
      rw [same_sides hf hf₂ hj hpr false, same_sides hf hf₂ hj hpr true]
      simp only [Bool.not_false, Bool.not_true]
      ring
    · have h₁ : f r = f (r.1, r.2 + 1) := by
        by_contra h
        exact hpr ((hf.jump r.1 r.2 hr).1 h)
      have h₂ : f₂ (N.twin r) = f₂ ((N.twin r).1, (N.twin r).2 + 1) := by
        by_contra h
        have h' := N.twin_traceSetoid ((hf₂.jump _ _ (N.isTrace_twin hr)).1 h)
        rw [N.twin_twin hp, N.twin_twin hr] at h'
        exact hpr h'
      rw [hoff hr h₁, hoff (N.isTrace_twin hr) h₂, neg_zero]
  have hsum : ∀ a b : Fin 3, Nat.card {φ // N.chosenAt f a φ = true} +
      Nat.card {φ // N.chosenAt f₂ b φ = true} =
      Nat.card {φ // N.chosenAt f b φ = true} + Nat.card {φ // N.chosenAt f₂ a φ = true} := by
    refine fun a b => N.card_chosenAt_add a b hf.finite_chosenAt hf₂.finite_chosenAt
      fun C k c hk hc => ?_
    have hk₀ : k < edgeCount x C.edge := k.lt_succ_self.trans hk
    have hT := (N.lt_edgeCount_of_crosses hk.le hc).2
    have htw := N.twin_columnTrace hk₀ hk hc
    have ht : N.IsTrace _ _ := N.isTrace_columnTrace hk₀ (crosses_iff_two_mul_lt.1 hc)
    have heq : ∀ h : CellFlag x × ℕ → Bool,
        sideChange (fun k v => ((N.columnChoice h C k v).toNat : ℤ)) k c =
          sideDiff h (N.columnTrace C k hk₀ (2 * c)) -
            sideDiff h (N.columnTrace C (k + 1) hk (2 * c + 1)) := fun h => by
      unfold sideChange sideDiff
      dsimp only
      rw [columnChoice_side h C hk₀ (h := 2 * c) (h' := 2 * c) (by omega) (Or.inl rfl),
        columnChoice_side h C hk₀ (h := 2 * c) (h' := 2 * c + 1) (by omega) (Or.inr rfl),
        columnChoice_side h C hk (h := 2 * c + 1) (h' := 2 * c + 1) (by omega) (Or.inl rfl),
        columnChoice_side h C hk (h := 2 * c + 1) (h' := 2 * c + 2) (by omega) (Or.inr rfl),
        show decide (2 * c % 2 = 1) = false by simp,
        show decide ((2 * c + 1) % 2 = 1) = true by simp,
        show decide ((2 * c + 2) % 2 = 1) = false by simp]
      ring
    have h₁ := hdiff _ ht
    have h₂ := hdiff _ (N.isTrace_twin ht)
    rw [N.twin_twin ht] at h₂
    rw [htw] at h₁ h₂
    rw [heq, heq, h₁, h₂]
    ring
  unfold sideSize
  have h₁ := hsum 1 2
  have h₀ := hsum 0 1
  rw [hpoints, show Nat.card {φ // N.chosenAt f₂ 1 φ = true} =
    Nat.card {φ // N.chosenAt f 1 φ = true} by omega, show Nat.card {φ // N.chosenAt f₂ 0 φ = true}
      = Nat.card {φ // N.chosenAt f 0 φ = true} by omega]

/-- A function without change between two numbers. -/
private theorem eq_of_noJump (F : ℕ → Bool) {a b : ℕ}
    (h : ∀ v, min a b ≤ v → v < max a b → F v = F (v + 1)) : F a = F b := by
  have key : ∀ a b, a ≤ b → (∀ v, a ≤ v → v < b → F v = F (v + 1)) → F a = F b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ b hab ih =>
      exact fun h => (ih fun v h₁ h₂ => h v h₁ (h₂.trans b.lt_succ_self)).trans
        (h b hab b.lt_succ_self)
  rcases le_total a b with hab | hab
  · exact key a b hab fun v h₁ h₂ => h v (by omega) (by omega)
  · exact (key b a hab fun v h₁ h₂ => h v (by omega) (by omega)).symm

/-- The change of a side at a trace of a column. -/
theorem IsFiniteSide.jump_column {D : Set (CellFlag x × ℕ)} (hf : N.IsFiniteSide D f)
    {C : Column τ} {a b : Fin 3} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hs : IsSideTrace (N.columnNames C a) (N.columnNames C b) k h) :
    N.columnChoice f C k h ≠ N.columnChoice f C k (h + 1) ↔ N.columnTrace C k hk h ∈ D := by
  have hT := N.lt_two_mul_columnTotal hk hs
  refine Iff.trans ?_ (hf.jump _ _ (N.isTrace_columnTrace hk hs))
  simp only [columnChoice, columnRegion]
  rw [dif_pos hk, dif_pos hk]
  split_ifs with h₁
  · rfl
  · rw [show 2 * N.columnTotal C - (h + 1) + 1 = 2 * N.columnTotal C - h by omega]
    exact ne_comm

/-- A class with a finite side has one trace at most between two names on a sheet. -/
theorem IsFiniteSide.eq_of_column
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hp : N.IsTrace p.1 p.2) (hf : N.IsFiniteSide (N.traceClass p) f) {C : Column τ}
    {a b : Fin 3} {k u v : ℕ} (hk : k < edgeCount x C.edge)
    (hu : IsSideTrace (N.columnNames C a) (N.columnNames C b) k u)
    (hv : IsSideTrace (N.columnNames C a) (N.columnNames C b) k v)
    (hmu : N.traceSetoid p (N.columnTrace C k hk u))
    (hmv : N.traceSetoid p (N.columnTrace C k hk v)) : u = v := by
  have hu' := N.lt_two_mul_columnTotal hk hu
  have hv' := N.lt_two_mul_columnTotal hk hv
  have e := hf.eq_of_flag hexact hp
    (φ := flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk)
    (v := (N.columnTrace C k hk u).2) (v' := (N.columnTrace C k hk v).2) hmu hmv
  unfold columnTrace at e
  dsimp only at e
  split_ifs at e <;> omega

/-- Beyond the one trace of its class a side is constant. -/
theorem IsFiniteSide.choice_eq
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hp : N.IsTrace p.1 p.2) (hf : N.IsFiniteSide (N.traceClass p) f) {C : Column τ}
    {a b : Fin 3} {k v h : ℕ} (hk : k < edgeCount x C.edge)
    (hv : IsSideTrace (N.columnNames C a) (N.columnNames C b) k v)
    (hmem : N.traceSetoid p (N.columnTrace C k hk v))
    (hlo : min (stackHeight (N.columnNames C a) k) (stackHeight (N.columnNames C b) k) ≤ h)
    (hhi : h ≤ max (stackHeight (N.columnNames C a) k) (stackHeight (N.columnNames C b) k)) :
    N.columnChoice f C k h = N.columnChoice f C k (if v < h then v + 1 else v) := by
  refine eq_of_noJump (N.columnChoice f C k) fun u h₁ h₂ => ?_
  have hu : IsSideTrace (N.columnNames C a) (N.columnNames C b) k u := by
    unfold IsSideTrace at hv ⊢
    split_ifs at h₁ h₂ <;> omega
  by_contra hne
  obtain rfl := hf.eq_of_column hexact hp hk hu hv ((hf.jump_column hk hu).1 hne) hmem
  split_ifs at h₁ h₂ <;> omega

/-- No trace of a column has both sides chosen. -/
theorem HasNoInner.column (hin : N.HasNoInner f) {C : Column τ} {a b : Fin 3} {k h : ℕ}
    (hk : k < edgeCount x C.edge) (hu : IsSideTrace (N.columnNames C a) (N.columnNames C b) k h)
    (h₁ : N.columnChoice f C k h = true) (h₂ : N.columnChoice f C k (h + 1) = true) : False := by
  have hT := N.lt_two_mul_columnTotal hk hu
  rw [columnChoice_side f C hk hT (Or.inl rfl)] at h₁
  rw [columnChoice_side f C hk hT (Or.inr rfl),
    show decide ((h + 1) % 2 = 1) = !decide (h % 2 = 1) by
      simp only [← decide_not, decide_eq_decide]; omega] at h₂
  generalize decide (h % 2 = 1) = j at h₁ h₂
  have ht := N.isTrace_columnTrace hk hu
  revert ht h₁ h₂
  generalize N.columnTrace C k hk h = q
  intro h₁ h₂ ht
  unfold traceSide at h₁ h₂
  rcases Nat.mod_two_eq_zero_or_one q.2 with hq | hq <;> cases j <;>
    simp only [hq, Bool.not_false, Bool.not_true, decide_true, Nat.zero_ne_one, decide_false,
      if_true, if_false, reduceCtorEq] at h₁ h₂
  · exact hin q.1 q.2 ht h₁ h₂
  · exact hin q.1 q.2 ht h₂ h₁
  · exact hin q.1 q.2 ht h₂ h₁
  · exact hin q.1 q.2 ht h₁ h₂

/-- Beside the trace of a side without inner trace the chosen name is next. -/
theorem HasNoInner.stackHeight_eq (hin : N.HasNoInner f)
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hp : N.IsTrace p.1 p.2) (hf : N.IsFiniteSide (N.traceClass p) f) {C : Column τ}
    {a b : Fin 3} {k v : ℕ} (hk : k < edgeCount x C.edge)
    (hv : IsSideTrace (N.columnNames C a) (N.columnNames C b) k v)
    (hmem : N.traceSetoid p (N.columnTrace C k hk v))
    (ha : N.columnChoice f C k (stackHeight (N.columnNames C a) k) = true) :
    stackHeight (N.columnNames C a) k = v ∨ stackHeight (N.columnNames C a) k = v + 1 := by
  by_contra hfar
  obtain ⟨hne, hne'⟩ := not_or.1 hfar
  have hchoice := fun h => hf.choice_eq hexact hp hk hv hmem (h := h)
  obtain ⟨u, hu, hne'', h₁, h₂⟩ : ∃ u, IsSideTrace (N.columnNames C a) (N.columnNames C b) k u ∧
      u ≠ v ∧ (v < u ↔ v < stackHeight (N.columnNames C a) k) ∧
      (v < u + 1 ↔ v < stackHeight (N.columnNames C a) k) := by
    unfold IsSideTrace at hv ⊢
    by_cases h : v < stackHeight (N.columnNames C a) k
    · exact ⟨v + 1, by omega, by omega, by omega, by omega⟩
    · exact ⟨v - 1, by omega, by omega, by omega, by omega⟩
  have hb : ∀ w, (w = u ∨ w = u + 1) → N.columnChoice f C k w = true := fun w hw => by
    have hr : min (stackHeight (N.columnNames C a) k) (stackHeight (N.columnNames C b) k) ≤ w ∧
        w ≤ max (stackHeight (N.columnNames C a) k) (stackHeight (N.columnNames C b) k) := by
      unfold IsSideTrace at hu
      omega
    rw [hchoice w hr.1 hr.2, ← ha, hchoice _ (min_le_left _ _) (le_max_left _ _)]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rcases hw with rfl | rfl
    exacts [h₁, h₂]
  exact hin.column hk hu (hb u (Or.inl rfl)) (hb _ (Or.inr rfl))

/-- The traces of a column in terms of two names. -/
theorem exists_isSideTrace {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hh : h < 2 * N.columnTotal C)
    (ht : N.IsTrace (N.columnTrace C k hk h).1 (N.columnTrace C k hk h).2) :
    ∃ a b, IsSideTrace (N.columnNames C a) (N.columnNames C b) k h := by
  obtain ⟨a, b, hab⟩ := (N.isTrace_iff _ _).1 ht
  refine ⟨a, b, ?_⟩
  have ha := N.stackHeight_le C a hk
  have hb := N.stackHeight_le C b hk
  change ¬ (_ < flagHeight (N.names a) (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) ↔
    _ < flagHeight (N.names b) (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk)) at hab
  rw [(N.flagHeight_flagAt C a hk).1, (N.flagHeight_flagAt C b hk).1] at hab
  simp only [columnRegion, columnTrace] at hab
  unfold IsSideTrace
  split_ifs at hab <;> omega

variable (N) in
/-- The sheet `k` has an even trace at which a least side without inner trace ends. -/
def HasLeastCrossing (C : Column τ) (k : ℕ) : Prop :=
  ∃ (hk : k < edgeCount x C.edge) (c : ℕ) (a b : Fin 3) (f : CellFlag x × ℕ → Bool),
    IsSideTrace (N.columnNames C a) (N.columnNames C b) k (2 * c) ∧
      N.IsLeastSide (N.columnTrace C k hk (2 * c)) f ∧ N.HasNoInner f

/-- On the sheet of the twin a name is chosen as on that of the trace. -/
theorem choice_twin
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    {C : Column τ} {k c : ℕ} {a b : Fin 3} (hk : k < edgeCount x C.edge)
    (hk₁ : k + 1 < edgeCount x C.edge)
    (hs : IsSideTrace (N.columnNames C a) (N.columnNames C b) k (2 * c))
    (hf : N.IsFiniteSide (N.traceClass (N.columnTrace C k hk (2 * c))) f)
    (hf₂ : N.IsFiniteSide (N.traceClass (N.columnTrace C (k + 1) hk₁ (2 * c + 1))) f₂)
    (hj : ∀ j, f (traceSide (N.columnTrace C k hk (2 * c)) j) =
      f₂ (traceSide (N.columnTrace C (k + 1) hk₁ (2 * c + 1)) (!j))) :
    N.columnChoice f₂ C (k + 1) (stackHeight (N.columnNames C a) (k + 1)) =
      N.columnChoice f C k (stackHeight (N.columnNames C a) k) := by
  have hs₁ : IsSideTrace (N.columnNames C a) (N.columnNames C b) (k + 1) (2 * c + 1) :=
    crosses_iff_two_mul_succ_lt.1 (crosses_iff_two_mul_lt.2 hs)
  have hsync : 2 * c < stackHeight (N.columnNames C a) k ↔
      2 * c + 1 < stackHeight (N.columnNames C a) (k + 1) :=
    two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
  have hT := N.lt_two_mul_columnTotal hk hs
  rw [hf₂.choice_eq hexact (N.isTrace_columnTrace hk₁ hs₁) hk₁ hs₁ (Setoid.refl' _ _)
      (min_le_left _ _) (le_max_left _ _),
    hf.choice_eq hexact (N.isTrace_columnTrace hk hs) hk hs (Setoid.refl' _ _)
      (min_le_left _ _) (le_max_left _ _)]
  by_cases ha : 2 * c < stackHeight (N.columnNames C a) k
  · rw [if_pos ha, if_pos (hsync.1 ha),
      columnChoice_side f₂ C hk₁ (h := 2 * c + 1) (by omega) (Or.inr rfl),
      columnChoice_side f C hk (h := 2 * c) hT (Or.inr rfl), hj]
    simp [Nat.add_mod]
  · rw [if_neg ha, if_neg (mt hsync.2 ha),
      columnChoice_side f₂ C hk₁ (h := 2 * c + 1) (by omega) (Or.inl rfl),
      columnChoice_side f C hk (h := 2 * c) hT (Or.inl rfl), hj]
    simp

/-- Of the two names of a side under its own trace a least side chooses one. -/
private theorem IsLeastSide.exists_chosen
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    {C : Column τ} {k c : ℕ} {a₀ b₀ : Fin 3} (hk : k < edgeCount x C.edge)
    (hf : N.IsLeastSide (N.columnTrace C k hk (2 * c)) f)
    (hs₀ : IsSideTrace (N.columnNames C a₀) (N.columnNames C b₀) k (2 * c)) :
    ∃ a b, IsSideTrace (N.columnNames C a) (N.columnNames C b) k (2 * c) ∧
      N.columnChoice f C k (stackHeight (N.columnNames C a) k) = true ∧
      N.columnChoice f C k (stackHeight (N.columnNames C b) k) = false := by
  have h₁ := hf.side.choice_eq hexact hf.isTrace hk hs₀ (Setoid.refl' _ _)
    (min_le_left _ _) (le_max_left _ _)
  have h₂ := hf.side.choice_eq hexact hf.isTrace hk hs₀ (Setoid.refl' _ _)
    (min_le_right _ _) (le_max_right _ _)
  have hne : N.columnChoice f C k (stackHeight (N.columnNames C a₀) k) ≠
      N.columnChoice f C k (stackHeight (N.columnNames C b₀) k) := by
    have hjump := (hf.side.jump_column hk hs₀).2 (Setoid.refl' N.traceSetoid _)
    rw [h₁, h₂]
    unfold IsSideTrace at hs₀
    split_ifs
    exacts [absurd (by omega) hs₀, hjump.symm, hjump, absurd (by omega) hs₀]
  cases h : N.columnChoice f C k (stackHeight (N.columnNames C a₀) k)
  · exact ⟨b₀, a₀, fun e => hs₀ e.symm, Bool.not_eq_false _ ▸ fun e => hne (h.trans e.symm),
      h⟩
  · exact ⟨a₀, b₀, hs₀, h, Bool.eq_false_iff.2 fun e => hne (h.trans e.symm)⟩

/-- **The twin of a highest least side has no inner trace.** -/
theorem hasNoInner_twin
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hsc : IsFlipSimplyConnected ![endPerm x, sidePerm x, g.sheetPerm hx])
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    {C : Column τ} {k c : ℕ} {a₀ b₀ : Fin 3} (hk : k < edgeCount x C.edge)
    (hs₀ : IsSideTrace (N.columnNames C a₀) (N.columnNames C b₀) k (2 * c))
    (hf : N.IsLeastSide (N.columnTrace C k hk (2 * c)) f) (hin : N.HasNoInner f)
    (hf₂ : N.IsFiniteSide (N.traceClass (N.twin (N.columnTrace C k hk (2 * c)))) f₂)
    (hj : ∀ j, f (traceSide (N.columnTrace C k hk (2 * c)) j) =
      f₂ (traceSide (N.twin (N.columnTrace C k hk (2 * c))) (!j)))
    (hsize : N.sideSize f₂ = N.sideSize f) (hmax : ¬ N.HasLeastCrossing C (k + 1)) :
    N.HasNoInner f₂ := by
  by_contra hnot
  -- the name whose side of the crossing is chosen, and the other
  obtain ⟨a, b, hs, ha, hb⟩ : ∃ a b,
      IsSideTrace (N.columnNames C a) (N.columnNames C b) k (2 * c) ∧
      N.columnChoice f C k (stackHeight (N.columnNames C a) k) = true ∧
      N.columnChoice f C k (stackHeight (N.columnNames C b) k) = false :=
    hf.exists_chosen hexact hk hs₀
  have hcr : Crosses (N.columnNames C a) (N.columnNames C b) (k + 1) c :=
    crosses_iff_two_mul_lt.2 hs
  have hk₁ : k + 1 < edgeCount x C.edge := (N.lt_edgeCount_of_crosses hk hcr).1
  have hs₁ : IsSideTrace (N.columnNames C a) (N.columnNames C b) (k + 1) (2 * c + 1) :=
    crosses_iff_two_mul_succ_lt.1 hcr
  rw [N.twin_columnTrace hk hk₁ hcr] at hf₂ hj
  have hA := (choice_twin hexact hk hk₁ hs hf.side hf₂ hj).trans ha
  have hB := (choice_twin hexact hk hk₁ (a := b) (b := a) (fun e => hs e.symm) hf.side hf₂
    hj).trans hb
  have ht₂ := N.isTrace_columnTrace hk₁ hs₁
  obtain ⟨q, f', hq, hf', hin', hle'⟩ := exists_le_hasNoInner hsurf hsc hinf ht₂ hf₂
  have hsize' : N.sideSize f' = N.sideSize f₂ :=
    le_antisymm (sideSize_mono hf₂ hle').1 (hsize ▸ hf.le q f' hq hf')
  have hnames : ∀ s, N.columnChoice f' C (k + 1) (stackHeight (N.columnNames C s) (k + 1)) =
      N.columnChoice f₂ C (k + 1) (stackHeight (N.columnNames C s) (k + 1)) := fun s => by
    have h := (sideSize_mono hf₂ hle').2 hsize' s
      (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd (k + 1) hk₁)
    unfold chosenAt at h
    rw [(N.flagHeight_flagAt C s hk₁).1] at h
    rw [columnChoice, dif_pos hk₁, columnChoice, dif_pos hk₁]
    exact h
  obtain ⟨u, hu, hju⟩ : ∃ u, IsSideTrace (N.columnNames C a) (N.columnNames C b) (k + 1) u ∧
      N.columnChoice f' C (k + 1) u ≠ N.columnChoice f' C (k + 1) (u + 1) := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have := eq_of_noJump (N.columnChoice f' C (k + 1))
      (a := stackHeight (N.columnNames C a) (k + 1))
      (b := stackHeight (N.columnNames C b) (k + 1)) fun u h₁ h₂ =>
        hno u (by unfold IsSideTrace; omega)
    rw [hnames a, hnames b, hA, hB] at this
    exact Bool.noConfusion this
  have hmemu := (hf'.jump_column hk₁ hu).1 hju
  have huv : u ≠ 2 * c + 1 := by
    rintro rfl
    rw [traceClass_eq hmemu] at hf'
    exact hnot (IsFiniteSide.unique hinf hf' hf₂ ▸ hin')
  -- what the inner side chooses beside that trace, the outer one chooses too
  have hbeyond : 2 * c + 1 < u ↔ 2 * c + 1 < stackHeight (N.columnNames C a) (k + 1) := by
    set w := if u < stackHeight (N.columnNames C a) (k + 1) then u + 1 else u with hw
    have hw' : N.columnChoice f₂ C (k + 1) w = true := by
      have h := hf'.choice_eq hexact hq hk₁ hu hmemu (min_le_left _ _) (le_max_left _ _)
      rw [hnames a, hA, ← hw] at h
      rw [columnChoice, dif_pos hk₁] at h ⊢
      exact hle' _ h.symm
    unfold IsSideTrace at hu hs₁
    rw [hf₂.choice_eq hexact ht₂ hk₁ hs₁ (Setoid.refl' _ _) (by rw [hw]; split_ifs <;> omega)
      (by rw [hw]; split_ifs <;> omega)] at hw'
    rw [hf₂.choice_eq hexact ht₂ hk₁ hs₁ (Setoid.refl' _ _) (min_le_right _ _) (le_max_right _ _)]
      at hB
    have hne : ¬ (2 * c + 1 < w ↔ 2 * c + 1 < stackHeight (N.columnNames C b) (k + 1)) := by
      intro e
      rw [if_congr e rfl rfl, hB] at hw'
      exact Bool.noConfusion hw'
    rw [hw] at hne
    split_ifs at hne <;> omega
  obtain ⟨d, rfl | rfl⟩ := u.even_or_odd'
  · refine hmax ⟨hk₁, d, a, b, f', hu, ⟨N.isTrace_columnTrace hk₁ hu, ?_, ?_⟩, hin'⟩
    · rwa [← traceClass_eq hmemu]
    · exact fun r f'' hr hf'' => (hsize'.trans hsize).le.trans (hf.le r f'' hr hf'')
  · -- its twin would lie on the sheet below, beyond the first trace
    have hadj := hin.stackHeight_eq hexact hf.isTrace hf.side hk hs (Setoid.refl' _ _) ha
    have hd : 2 * d < stackHeight (N.columnNames C a) k ↔
        2 * d + 1 < stackHeight (N.columnNames C a) (k + 1) :=
      two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
    have hc : 2 * c < stackHeight (N.columnNames C a) k ↔
        2 * c + 1 < stackHeight (N.columnNames C a) (k + 1) :=
      two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
    unfold IsSideTrace at hu hs₁
    omega

/-- **Some least side and the side of its twin have no inner trace**, when every least side has
its twin side on the same sides with as many points. -/
theorem exists_leastPair
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hsc : IsFlipSimplyConnected ![endPerm x, sidePerm x, g.sheetPerm hx])
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hsame : ∀ p f f₂, N.IsLeastSide p f → N.HasNoInner f →
      N.IsFiniteSide (N.traceClass (N.twin p)) f₂ →
      Nat.card {φ // N.chosenAt f 2 φ = true} = Nat.card {φ // N.chosenAt f₂ 2 φ = true} ∧
        ∀ j, f (traceSide p j) = f₂ (traceSide (N.twin p) (!j)))
    {p₀ : CellFlag x × ℕ} (hp₀ : N.IsTrace p₀.1 p₀.2) (hfin : (N.traceClass p₀).Finite) :
    ∃ p f f₂, N.IsLeastSide p f ∧ N.HasNoInner f ∧
      N.IsFiniteSide (N.traceClass (N.twin p)) f₂ ∧ N.HasNoInner f₂ := by
  classical
  have hside : ∀ {p : CellFlag x × ℕ}, N.IsTrace p.1 p.2 → (N.traceClass p).Finite →
      ∃ f, N.IsFiniteSide (N.traceClass p) f := fun {p} hp h =>
    exists_isFiniteSide hsurf hsc h (fun r hr => (N.isTrace_iff_of_traceSetoid hr).1 hp)
      fun a b hab ha => Setoid.trans' N.traceSetoid ha (Relation.EqvGen.rel a b hab)
  obtain ⟨f₀, hf₀⟩ := hside hp₀ hfin
  -- the least size
  let S : Set (ℕ ×ₗ ℕ ×ₗ ℕ) := {z | ∃ p f, N.IsTrace p.1 p.2 ∧
    N.IsFiniteSide (N.traceClass p) f ∧ N.sideSize f = z}
  obtain ⟨-, ⟨p₁, f₁, hp₁, hf₁, rfl⟩, hmin⟩ :=
    WellFounded.has_min wellFounded_lt S ⟨_, p₀, f₀, hp₀, hf₀, rfl⟩
  obtain ⟨⟨φ, v⟩, f, hq, hf, hin, hle⟩ := exists_le_hasNoInner hsurf hsc hinf hp₁ hf₁
  have hleast : N.IsLeastSide (φ, v) f := ⟨hq, hf, fun r f' hr hf' =>
    (sideSize_mono hf₁ hle).1.trans (not_lt.1 (hmin _ ⟨r, f', hr, hf', rfl⟩))⟩
  obtain ⟨C, hC⟩ : ∃ C, ∃ k, N.HasLeastCrossing C k := by
    obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
    · obtain ⟨a, b, hab⟩ := (N.isTrace_iff φ _).1 hq
      refine ⟨flagColumn φ, φ.index, φ.index_lt_edgeCount, c, a, b, f, hab, ?_, hin⟩
      rwa [N.columnTrace_flagColumn]
    · have hk := φ.index_lt_edgeCount
      obtain ⟨-, s, hsv⟩ := hq
      have hT : 2 * c + 1 < 2 * N.columnTotal (flagColumn φ) :=
        hsv.trans_le (N.stackHeight_le (flagColumn φ) s hk)
      have hk' : oppositeIndex (edgeCount x (flagColumn φ).edge) φ.index <
          edgeCount x (flagColumn φ).reverse.edge :=
        (oppositeIndex_lt hk).1.trans_eq (edgeCount_reverse x (flagColumn φ).edge).symm
      have e := N.columnTrace_reverse (C := flagColumn φ) hk hk' hT
      rw [N.columnTrace_flagColumn] at e
      obtain ⟨c', hc'⟩ : ∃ c', 2 * N.columnTotal (flagColumn φ) - (2 * c + 1 + 1) = 2 * c' :=
        ⟨N.columnTotal (flagColumn φ) - c - 1, by omega⟩
      rw [hc'] at e
      obtain ⟨a, b, hab⟩ := exists_isSideTrace (N := N) hk' (h := 2 * c')
        (by rw [N.columnTotal_reverse]; omega) (by rw [e]; exact hleast.isTrace)
      exact ⟨(flagColumn φ).reverse, _, hk', c', a, b, f, hab, e ▸ hleast, hin⟩
  obtain ⟨k₀, hk₀⟩ := hC
  let k := Nat.findGreatest (N.HasLeastCrossing C) (edgeCount x C.edge)
  have hk₀le : k₀ ≤ edgeCount x C.edge := hk₀.1.le
  obtain ⟨hk, c, a, b, f, hs, hf, hin⟩ : N.HasLeastCrossing C k :=
    Nat.findGreatest_spec hk₀le hk₀
  set p := N.columnTrace C k hk (2 * c)
  have hfin₂ : (N.traceClass (N.twin p)).Finite := by
    have h : (N.traceClass p).Finite := (hf.side.finite.union
      (hf.side.finite.image fun r : CellFlag x × ℕ => (r.1, r.2 - 1))).subset fun r hr => by
      have hj := (hf.side.jump r.1 r.2 ((N.isTrace_iff_of_traceSetoid hr).1 hf.isTrace)).2 hr
      rcases Bool.eq_false_or_eq_true (f r) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨(r.1, r.2 + 1), ?_, rfl⟩
        revert hj
        rw [Prod.mk.eta, h]
        simp
    refine (h.image N.twin).subset fun r hr => ⟨N.twin r, ?_, ?_⟩
    · have h' := N.twin_traceSetoid hr
      rwa [N.twin_twin hf.isTrace] at h'
    · exact N.twin_twin ((N.isTrace_iff_of_traceSetoid hr).1 (N.isTrace_twin hf.isTrace))
  obtain ⟨f₂, hf₂⟩ := hside (N.isTrace_twin hf.isTrace) hfin₂
  obtain ⟨hpts, hj⟩ := hsame p f f₂ hf hin hf₂
  refine ⟨p, f, f₂, hf, hin, hf₂, hasNoInner_twin hsurf hsc hinf hexact hk hs hf hin hf₂ hj
    (sideSize_twin hexact hf.isTrace hf.side hf₂ hj hpts) fun h => ?_⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h.1.le h

end NormalSurfaces.Haken.Naming
