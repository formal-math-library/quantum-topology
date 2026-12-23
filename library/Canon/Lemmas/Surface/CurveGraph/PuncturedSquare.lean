/-
Two arcs which cut a twice-punctured surface into a square round the second puncture.
-/
import Canon.Lemmas.Surface.CurveGraph.PuncturedRegions

/-!
# The punctured square

Suppose that two arcs have four oriented arcs, all of whose regions lie round punctures, and
that the cusps form at most two orbits. Then one region is a square with opposite sides
identified. A boundary chain of one of the arcs meets two of the four corners of the square, so a
spoke from the puncture to some corner avoids given chains of both arcs.

* `FareySet.PuncturedSquare`, `PuncturedSquare.exists_avoiding_arc`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
  {A : Set (ArcOrbit C G)}

/-- Four oriented arcs with regions round punctures, and at most two orbits of cusps. -/
structure PuncturedSquare (A : Set (ArcOrbit C G)) (E : Equiv.Perm (familyLifts A)) : Prop where
  compatible : A.Pairwise ArcOrbit.Compatible
  finite : A.Finite
  card : Nat.card (OrientedArcs A) = 4
  isNext : ∀ s : familyLifts A, IsNext A (s : C × C) (E s : C × C)
  smul : ∀ (g : G) (s : familyLifts A), E (g • s) = g • E s
  punctured : ∀ s, ∃ c, IsPuncturedChain A (chainOf E s) c
  translations : HasTranslations G C
  inner : ∀ a b : C, a ≠ b → IsInnerPair s(a, b)
  orbits : ∀ x y z : C, (∃ g : G, g • x = y) ∨ (∃ g : G, g • x = z) ∨ ∃ g : G, g • y = z

namespace PuncturedSquare

variable {E : Equiv.Perm (familyLifts A)} (hS : PuncturedSquare A E)
include hS

/-- The ends of arcs form one orbit. -/
theorem exists_smul_of_lift {x u y w : C} (hx : IsFamilyLift A (x, u))
    (hy : IsFamilyLift A (y, w)) : ∃ g : G, g • x = y := by
  obtain ⟨c, hc⟩ := hS.punctured ⟨(x, u), hx⟩
  have key : ∀ {x u : C}, IsFamilyLift A (x, u) → ∀ g : G, g • x ≠ c := fun hx g e => by
    have := hx.smul g
    rw [Prod.smul_mk, e] at this
    exact hc.not_isFamilyLift hS.compatible _ this
  rcases hS.orbits x y c with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact h
  · exact absurd h (key hx g)
  · exact absurd h (key hy g)

/-- All sides bound one region. -/
theorem exists_zpow (q q' : OrientedArcs A) :
    ∃ i : ℤ, (orbitPerm E hS.smul ^ i) q = q' := by
  induction q using Quotient.inductionOn with
  | _ s =>
    induction q' using Quotient.inductionOn with
    | _ t =>
      obtain ⟨c, hc⟩ := hS.punctured s
      obtain ⟨d, hd⟩ := hS.punctured t
      have hx : IsFamilyLift A ((s : C × C).1, (s : C × C).2) := s.2
      obtain ⟨h, rfl⟩ : ∃ h : G, h • d = c := by
        rcases hS.orbits d c (s : C × C).1 with h | ⟨g, h⟩ | ⟨g, h⟩
        · exact h
        · refine absurd (hx.smul g⁻¹) ?_
          rw [Prod.smul_mk, ← h, inv_smul_smul]
          exact hd.not_isFamilyLift hS.compatible _
        · refine absurd (hx.smul g⁻¹) ?_
          rw [Prod.smul_mk, ← h, inv_smul_smul]
          exact hc.not_isFamilyLift hS.compatible _
      obtain ⟨i, j, e1, e2⟩ := hc.exists_shift hS.compatible (hd.smul h)
      refine ⟨i - j, (orbitPerm E hS.smul ^ j).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, orbitPerm_zpow_mk, orbitPerm_zpow_mk]
      refine Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
        (MulAction.mem_orbit_iff.2 ⟨h, Subtype.ext ?_⟩)
      rw [SubMulAction.val_smul, coe_zpow_eq E hS.isNext, coe_zpow_eq E hS.isNext, Prod.smul_mk,
        e1, e2]

/-- The region has four sides. -/
theorem zpow_eq_iff (q : OrientedArcs A) (i : ℤ) :
    (orbitPerm E hS.smul ^ i) q = q ↔ (4 : ℤ) ∣ i := by
  have : Finite (OrientedArcs A) := finite_orientedArcs hS.finite
  induction q using Quotient.inductionOn with
  | _ s =>
    obtain ⟨k, g, hk, -, hiff⟩ := exists_monodromy E hS.smul hS.finite s
    suffices k = 4 by rw [hiff, this]
    set σ := orbitPerm E hS.smul
    set q : OrientedArcs A := Quotient.mk _ s
    have hinj : Function.Injective fun i : Fin k.toNat => (σ ^ ((i : ℕ) : ℤ)) q := fun i j h => by
      have h' : k ∣ ((j : ℕ) : ℤ) - (i : ℕ) := (hiff _).1 <| (σ ^ ((i : ℕ) : ℤ)).injective (by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
        exact h.symm)
      have := i.isLt
      have := j.isLt
      have := Int.eq_zero_of_abs_lt_dvd h' (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    have hsurj : Function.Surjective fun i : Fin k.toNat => (σ ^ ((i : ℕ) : ℤ)) q := fun q' => by
      obtain ⟨m, rfl⟩ := hS.exists_zpow q q'
      have h1 := Int.emod_nonneg m hk.ne'
      have h2 := Int.emod_lt_of_pos m hk
      refine ⟨⟨(m % k).toNat, by omega⟩, ?_⟩
      simp only [Int.toNat_of_nonneg h1]
      conv_rhs => rw [← Int.emod_add_mul_ediv m k, zpow_add, Equiv.Perm.mul_apply,
        (hiff _).2 (dvd_mul_right k _)]
    have := Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩
    rw [hS.card, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega

/-- Iterates differing by no multiple of four give distinct oriented arcs. -/
theorem zpow_ne (q : OrientedArcs A) {i j : ℤ} (h : ¬ (4 : ℤ) ∣ j - i) :
    (orbitPerm E hS.smul ^ i) q ≠ (orbitPerm E hS.smul ^ j) q := fun e => h <|
  (hS.zpow_eq_iff q _).1 <| (orbitPerm E hS.smul ^ i).injective (by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, e])

/-- The reversed side is not the next one. -/
theorem swap_ne_next (s : familyLifts A) :
    Quotient.mk (MulAction.orbitRel G (familyLifts A)) ⟨(s : C × C).swap, IsFamilyLift.swap s.2⟩ ≠
      Quotient.mk _ (E s) := by
  intro hq
  obtain ⟨h, hh⟩ := Quotient.exact hq.symm
  replace hh := congrArg Subtype.val hh
  obtain ⟨⟨x, y⟩, hl⟩ := s
  obtain ⟨e1, -, hb, hn⟩ := hS.isNext ⟨(x, y), hl⟩
  have hy : h • y = y := (congrArg Prod.fst hh).trans e1
  have hz : (E ⟨(x, y), hl⟩ : C × C).2 = h • x := (congrArg Prod.snd hh).symm
  rw [hz] at hb hn
  change SBtw.sbtw y x (h • x) at hb
  change ∀ u, IsFamilyLift A (y, u) → ¬ SBtw.sbtw x u (h • x) at hn
  have hh1 : h ≠ 1 := by
    rintro rfl
    rw [one_smul] at hb
    exact sbtw_irrefl_right hb
  have hxy : x ≠ y := by
    rintro rfl
    exact sbtw_irrefl_left hb
  -- every arc end at `y` is a translate of the same lift
  have key : ∀ t : familyLifts A,
      Quotient.mk (MulAction.orbitRel G (familyLifts A)) t = Quotient.mk _ ⟨(x, y), hl⟩ := by
    rintro ⟨⟨v, w⟩, ht⟩
    obtain ⟨g, (hg : g • w = y)⟩ :=
      hS.exists_smul_of_lift (IsFamilyLift.swap ht) (IsFamilyLift.swap hl)
    have hu : IsFamilyLift A (y, g • v) := by
      have := (IsFamilyLift.swap ht).smul g
      rwa [Prod.swap_prod_mk, Prod.smul_mk, hg] at this
    have hne : g • v ≠ y := fun e => by
      obtain ⟨q, -, hq'⟩ := hu
      exact hq'.isSimplePair.1 (by simp [e])
    obtain ⟨m, hm | hm⟩ := hS.translations h y x (g • v) hh1 hy hxy hne
    · refine Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
        (MulAction.mem_orbit_iff.2 ⟨g⁻¹ * h ^ m, Subtype.ext ?_⟩)
      rw [SubMulAction.val_smul, Prod.smul_mk, mul_smul, mul_smul, hm, inv_smul_smul,
        MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hy) m),
        ← hg, inv_smul_smul]
    · exfalso
      have hfix : ∀ k : ℤ, h ^ k • y = y := fun k => MulAction.mem_stabilizer_iff.1
        (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hy) k)
      have hu' := hu.smul (h ^ (-m))
      rw [Prod.smul_mk, hfix] at hu'
      refine hn _ hu' ?_
      rw [← sbtw_smul_iff (h ^ m), zpow_neg, smul_inv_smul, smul_smul, ← zpow_add_one]
      have hb' := (sbtw_smul_iff (h ^ m)).2 hb
      rw [hfix, smul_smul, ← zpow_add_one] at hb'
      rw [crosses_iff] at hm
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw y
      have := hbot (g • v)
      have := hbot (h ^ m • x)
      have := hbot (h ^ (m + 1) • x)
      simp only [hL] at *
      grind
  have : Subsingleton (OrientedArcs A) := ⟨fun a b => by
    induction a using Quotient.inductionOn with
    | _ a => induction b using Quotient.inductionOn with
      | _ b => rw [key a, key b]⟩
  have := Nat.card_of_subsingleton (Quotient.mk (MulAction.orbitRel G (familyLifts A))
    ⟨(x, y), hl⟩)
  rw [hS.card] at this
  omega

/-- Opposite sides are identified. -/
theorem mk_swap (s : familyLifts A) :
    Quotient.mk (MulAction.orbitRel G (familyLifts A)) ⟨(s : C × C).swap, IsFamilyLift.swap s.2⟩ =
      (orbitPerm E hS.smul ^ (2 : ℤ)) (Quotient.mk _ s) := by
  obtain ⟨i, hi⟩ := hS.exists_zpow (Quotient.mk _ s)
    (Quotient.mk _ ⟨(s : C × C).swap, IsFamilyLift.swap s.2⟩)
  rw [← hi]
  have h1 : ¬ (4 : ℤ) ∣ i := fun hd => by
    rw [(hS.zpow_eq_iff _ _).2 hd] at hi
    obtain ⟨g, hg⟩ := Quotient.exact hi
    obtain ⟨q, hq, hs⟩ := s.2
    replace hg : g • (s : C × C).swap = (s : C × C) := congrArg Subtype.val hg
    have := eq_one_of_samePair hs.isSimplePair (g := g)
      (show SamePair (s : C × C) (g • ((s : C × C))) from by
        have e : g • (s : C × C) = (s : C × C).swap := by simpa using congrArg Prod.swap hg
        rw [e]
        exact Sym2.eq_swap)
    subst this
    rw [one_smul] at hg
    exact hs.isSimplePair.1 (by simpa using (congrArg Prod.fst hg).symm)
  have h2 : ¬ (4 : ℤ) ∣ i - 1 := fun hd => by
    have e : (orbitPerm E hS.smul ^ i) (Quotient.mk _ s) = Quotient.mk _ (E s) := by
      conv_lhs => rw [show i = 1 + (i - 1) by ring, zpow_add, Equiv.Perm.mul_apply,
        (hS.zpow_eq_iff _ _).2 hd, orbitPerm_zpow_mk, zpow_one]
    exact hS.swap_ne_next s (hi.symm.trans e)
  have h3 : ¬ (4 : ℤ) ∣ i + 1 := fun hd => by
    rw [orbitPerm_zpow_mk] at hi
    obtain ⟨g, hg⟩ := Quotient.exact hi.symm
    refine hS.swap_ne_next ((E ^ i) s) ?_
    have he : (Quotient.mk _ (E ((E ^ i) s)) : OrientedArcs A) = Quotient.mk _ s := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, ← orbitPerm_zpow_mk E hS.smul,
        (hS.zpow_eq_iff _ _).2 (by rwa [add_comm])]
    refine (Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
      (MulAction.mem_orbit_iff.2 ⟨g⁻¹, Subtype.ext ?_⟩)).trans he.symm
    replace hg : g • ((E ^ i) s : C × C) = (s : C × C).swap := congrArg Subtype.val hg
    change g⁻¹ • (s : C × C) = ((E ^ i) s : C × C).swap
    rw [inv_smul_eq_iff]
    simpa using (congrArg Prod.swap hg).symm
  conv_lhs => rw [show i = 2 + (i - 2) by ring, zpow_add, Equiv.Perm.mul_apply,
    (hS.zpow_eq_iff _ _).2 (show (4 : ℤ) ∣ i - 2 by omega)]

variable {a : ArcOrbit C G} {z : ℤ → C} (hz : IsBoundaryChain {a} z) (ha : a ∈ A)

omit hS [IsFareyAction G C] in
include hz in
/-- Every side of the chain is a lift of the arc. -/
theorem isLift_of_chain (i : ℤ) : IsLift (z i, z (i + 1)) a := by
  obtain ⟨q, rfl, h⟩ := hz.isLift i
  exact h

/-- The oriented arc of a side of a chain of one of the arcs. -/
abbrev sideClass (i : ℤ) : OrientedArcs A :=
  Quotient.mk _ ⟨(z i, z (i + 1)), a, ha, isLift_of_chain hz i⟩

/-- An oriented lift of `a` has the class of a side or of its reverse. -/
theorem mk_eq_of_isLift {s : familyLifts A} (hs : IsLift (s : C × C) a) (i : ℤ) :
    Quotient.mk (MulAction.orbitRel G (familyLifts A)) s = sideClass hz ha i ∨
      Quotient.mk (MulAction.orbitRel G (familyLifts A)) s =
        (orbitPerm E hS.smul ^ (2 : ℤ)) (sideClass hz ha i) := by
  obtain ⟨g, -, h | h⟩ := (isLift_of_chain hz i).exists_smul hs
  · exact Or.inl (Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
      (MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext h.symm⟩))
  · rw [← hS.mk_swap]
    exact Or.inr (Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
      (MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext h.symm⟩))

/-- A chain of one arc passes two corners at each vertex. -/
theorem exists_sector (i : ℤ) :
    ∃ s t : familyLifts A, (s : C × C) = (z i, z (i + 1)) ∧
      (t : C × C) = ((E s : C × C).2, z (i + 1)) ∧
      (E t : C × C) = (z (i + 1), z (i + 2)) ∧
      (Quotient.mk (MulAction.orbitRel G (familyLifts A)) t =
        (orbitPerm E hS.smul ^ (3 : ℤ)) (Quotient.mk _ s)) ∧
      sideClass hz ha (i + 1) = sideClass hz ha i := by
  let s : familyLifts A := ⟨(z i, z (i + 1)), a, ha, isLift_of_chain hz i⟩
  obtain ⟨e1, l1, b1, n1⟩ := hS.isNext s
  let t : familyLifts A := ⟨((E s : C × C).2, z (i + 1)), by
    have := l1.swap
    rwa [show (E s : C × C).swap = ((E s : C × C).2, z (i + 1)) from Prod.ext rfl e1] at this⟩
  obtain ⟨f1, l2, b2, n2⟩ := hS.isNext t
  have ht : Quotient.mk (MulAction.orbitRel G (familyLifts A)) t =
      (orbitPerm E hS.smul ^ (3 : ℤ)) (Quotient.mk _ s) := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, zpow_add, Equiv.Perm.mul_apply,
      orbitPerm_zpow_mk (i := 1),
      ← hS.mk_swap]
    exact congrArg _ (Subtype.ext (Prod.ext (by simp [t]) (by simpa [t] using e1.symm)))
  have hEt : Quotient.mk (MulAction.orbitRel G (familyLifts A)) (E t) = Quotient.mk _ s := by
    have := congrArg (orbitPerm E hS.smul ^ (1 : ℤ)) ht
    rw [← Equiv.Perm.mul_apply, ← zpow_add, orbitPerm_zpow_mk, zpow_one,
      (hS.zpow_eq_iff _ _).2 (by norm_num)] at this
    exact this
  -- the first new side is not a lift of the arc, the second is
  have hu1 : ¬ IsLift (z (i + 1), (E s : C × C).2) a := fun h => by
    have h' : IsLift (E s : C × C) a := by
      rwa [show (E s : C × C) = (z (i + 1), (E s : C × C).2) from Prod.ext e1 rfl]
    have he : Quotient.mk (MulAction.orbitRel G (familyLifts A)) (E s) =
        (orbitPerm E hS.smul ^ (1 : ℤ)) (Quotient.mk _ s) := by
      rw [orbitPerm_zpow_mk, zpow_one]
    rcases hS.mk_eq_of_isLift hz ha h' i with e | e <;> rw [he] at e
    · exact hS.zpow_ne _ (i := 1) (j := 0) (by norm_num) (by rw [zpow_zero]; exact e)
    · exact hS.zpow_ne _ (i := 1) (j := 2) (by norm_num) e
  have hu2 : IsLift (z (i + 1), (E t : C × C).2) a := by
    obtain ⟨g, hg⟩ := Quotient.exact hEt
    replace hg := congrArg Subtype.val hg
    have := (isLift_of_chain hz i).smul g
    rw [show g • (z i, z (i + 1)) = (E t : C × C) from hg] at this
    rwa [show (E t : C × C) = (z (i + 1), (E t : C × C).2) from Prod.ext f1 rfl] at this
  have hne : (E t : C × C).2 ≠ z i := fun e => by
    refine hS.zpow_ne (Quotient.mk _ s) (i := 0) (j := 2) (by norm_num) ?_
    rw [zpow_zero, ← hS.mk_swap, Equiv.Perm.one_apply, ← hEt]
    exact congrArg _ (Subtype.ext (Prod.ext f1 e))
  have hw : (E t : C × C).2 = z (i + 2) := by
    have hl2 : IsFamilyLift {a} (z (i + 1), (E t : C × C).2) := ⟨a, rfl, hu2⟩
    have k1 := hz.consecutive i _ hl2
    have hfl := hz.isLift (i + 1)
    rw [show i + 1 + 1 = i + 2 by ring] at hfl
    have hA' : IsFamilyLift A (z (i + 1), z (i + 2)) := by
      obtain ⟨q, rfl, h⟩ := hfl
      exact ⟨_, ha, h⟩
    have hne1 : z (i + 2) ≠ (E s : C × C).2 := fun e => by
      obtain ⟨q, rfl, h⟩ := hfl
      exact hu1 (e ▸ h)
    have k2 := n1 _ hA'
    have k3 := n2 _ hA'
    have k4 := n2 (z i) (IsFamilyLift.swap s.2)
    have k5 := hz.sbtw i
    simp only [s, t] at b1 b2 k2 k3 k4
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z (i + 1))
    simp only [hL] at *
    grind
  refine ⟨s, t, rfl, rfl, Prod.ext f1 hw, ht, ?_⟩
  refine (congrArg (Quotient.mk _) (Subtype.ext ?_)).trans hEt
  change (z (i + 1), z (i + 1 + 1)) = _
  rw [show i + 1 + 1 = i + 2 by ring]
  exact Prod.ext f1.symm hw.symm

/-- All sides of the chain have one class. -/
theorem sideClass_eq (i : ℤ) : sideClass hz ha i = sideClass hz ha 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, _, -, -, -, -, h⟩ := hS.exists_sector hz ha n
    rw [h, ih]
  | pred n ih =>
    obtain ⟨_, _, -, -, -, -, h⟩ := hS.exists_sector hz ha (-(n : ℤ) - 1)
    simp only [sub_add_cancel] at h
    rw [← h, ih]

/-- A spoke at a corner outside the sectors of a chain keeps it a chain. -/
theorem isBoundaryChain_insert {r : familyLifts A} {c : C}
    (hc : IsPuncturedChain A (chainOf E r) c) {e : ArcOrbit C G}
    (he : IsLift (c, chainOf E r 1) e)
    (h0 : Quotient.mk _ r ≠ sideClass hz ha 0)
    (h3 : Quotient.mk _ r ≠ (orbitPerm E hS.smul ^ (3 : ℤ)) (sideClass hz ha 0)) :
    IsBoundaryChain {a, e} z where
  isLift i := ⟨a, Or.inl rfl, isLift_of_chain hz i⟩
  sbtw := hz.sbtw
  consecutive i u := by
    rintro ⟨q, hq | hq, hu⟩
    · exact hz.consecutive i u ⟨q, hq, hu⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    intro hb
    obtain ⟨s, t, hs, ht, hEt, htc, -⟩ := hS.exists_sector hz ha i
    have hl : IsFamilyLift A (z (i + 1), z i) := by
      have := IsFamilyLift.swap s.2
      rwa [hs] at this
    obtain ⟨g, -, h | h⟩ := he.exists_smul hu
    · have := hl.smul g⁻¹
      rw [Prod.smul_mk, show z (i + 1) = g • c from congrArg Prod.fst h, inv_smul_smul] at this
      exact hc.not_isFamilyLift hS.compatible _ this
    obtain ⟨hy, rfl⟩ : z (i + 1) = g • chainOf E r 1 ∧ u = g • c :=
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    -- the sector of `r` moved to the vertex
    have hr : ((g • r : familyLifts A) : C × C) = (g • chainOf E r 0, z (i + 1)) := by
      have h0 := coe_zpow_eq E hS.isNext r 0
      rw [zpow_zero, Equiv.Perm.one_apply, zero_add] at h0
      rw [SubMulAction.val_smul, h0, Prod.smul_mk, hy]
    have hnext : (E (g • r) : C × C) = (z (i + 1), g • chainOf E r 2) := by
      have h1 := coe_zpow_eq E hS.isNext r 1
      rw [zpow_one, show (1 : ℤ) + 1 = 2 by norm_num] at h1
      rw [hS.smul, SubMulAction.val_smul, h1, Prod.smul_mk, hy]
    have hcs : SBtw.sbtw (g • chainOf E r 0) (g • c) (g • chainOf E r 2) :=
      (sbtw_smul_iff g).2 (hc.sbtw_centre 0)
    -- it is one of the two sectors of the chain
    have same : ∀ w : familyLifts A, (w : C × C).2 = z (i + 1) →
        SBtw.sbtw (w : C × C).1 (g • c) (E w : C × C).2 → g • r = w := fun w hw hwc => by
      refine Subtype.ext (Prod.ext ?_ (by rw [hr, hw]))
      obtain ⟨-, -, a1, a2⟩ := hS.isNext w
      obtain ⟨-, -, b1, b2⟩ := hS.isNext (g • r)
      rw [hr, hnext] at b1 b2
      rw [hw] at a1 a2
      have k1 := a2 (g • chainOf E r 0) (by
        have := IsFamilyLift.swap (g • r).2
        rwa [hr] at this)
      have k2 := b2 (w : C × C).1 (by
        have := IsFamilyLift.swap w.2
        rwa [show (w : C × C).swap = (z (i + 1), (w : C × C).1) from Prod.ext hw rfl] at this)
      rw [hr]
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z (i + 1))
      simp only [hL] at *
      grind
    have hne : g • c ≠ (E s : C × C).2 := fun e => by
      have := (IsFamilyLift.swap (E s).2).smul g⁻¹
      rw [show (E s : C × C).swap = ((E s : C × C).2, (E s : C × C).1) from rfl, Prod.smul_mk, ← e,
        inv_smul_smul] at this
      exact hc.not_isFamilyLift hS.compatible _ this
    rcases sbtw_or_sbtw (o := z i) (a := (E s : C × C).2) (b := g • c)
        (fun e => by
          obtain ⟨-, -, b1, -⟩ := hS.isNext s
          rw [hs, ← e] at b1
          exact sbtw_irrefl_right b1)
        (fun e => sbtw_irrefl_left (e ▸ hb)) hne.symm with k | k
    · refine h3 ?_
      rw [← sideClass_eq hS hz ha i]
      have hgt : g • r = t := same t (by rw [ht]) (by
        rw [ht, hEt]
        obtain ⟨-, -, b1, -⟩ := hS.isNext s
        rw [hs] at b1
        obtain ⟨-, -, b2, -⟩ := hS.isNext t
        rw [ht, hEt] at b2
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z i)
        simp only [hL] at *
        grind)
      refine (Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
        (MulAction.mem_orbit_iff.2 ⟨g⁻¹, ?_⟩)).trans (htc.trans ?_)
      · rw [← hgt, inv_smul_smul]
      · exact congrArg _ (congrArg _ (Subtype.ext hs))
    · refine h0 ?_
      rw [← sideClass_eq hS hz ha i]
      have hgs : g • r = s := same s (by rw [hs]) (by rw [hs]; exact k)
      refine (Quotient.sound (s := MulAction.orbitRel G (familyLifts A))
        (MulAction.mem_orbit_iff.2 ⟨g⁻¹, ?_⟩)).trans
          (congrArg _ (Subtype.ext hs))
      rw [← hgs, inv_smul_smul]

end PuncturedSquare

variable {E : Equiv.Perm (familyLifts A)}

/-- **The spoke.** Given chains of the two arcs of a punctured square, a spoke from the puncture
keeps both chains. -/
theorem PuncturedSquare.exists_avoiding_arc {a b : ArcOrbit C G} (hS : PuncturedSquare A E)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) {z w : ℤ → C} (hz : IsBoundaryChain {a} z)
    (hw : IsBoundaryChain {b} w) :
    ∃ e, ArcOrbit.Compatible a e ∧ ArcOrbit.Compatible b e ∧ IsBoundaryChain {a, e} z ∧
      IsBoundaryChain {b, e} w := by
  set σ := orbitPerm E hS.smul
  set q := sideClass hz ha 0 with hq
  set q' := sideClass hw hb 0 with hq'
  obtain ⟨i, hi⟩ := hS.exists_zpow q q'
  have hne : ∀ j : ℤ, (σ ^ j) q = q' → ¬ (4 : ℤ) ∣ j ∧ ¬ (4 : ℤ) ∣ j - 2 := fun j hj => by
    have key : q' ≠ q ∧ q' ≠ (σ ^ (2 : ℤ)) q := by
      constructor
      · intro e
        obtain ⟨g, hg⟩ := Quotient.exact e
        have h1 := (isLift_of_chain hz 0).smul g
        rw [show g • (z 0, z (0 + 1)) = (w 0, w (0 + 1)) from congrArg Subtype.val hg] at h1
        exact hab (h1.eq (isLift_of_chain hw 0))
      · intro e
        rw [hq, ← hS.mk_swap] at e
        obtain ⟨g, hg⟩ := Quotient.exact e
        have h1 : IsLift (g • (z (0 + 1), z 0)) a :=
          ((isLift_of_chain hz 0).congr Sym2.eq_swap).smul g
        rw [show g • (z (0 + 1), z 0) = (w 0, w (0 + 1)) from congrArg Subtype.val hg] at h1
        exact hab (h1.eq (isLift_of_chain hw 0))
    refine ⟨fun hd => key.1 ?_, fun hd => key.2 ?_⟩
    · rw [← hj, (hS.zpow_eq_iff _ _).2 hd]
    · rw [← hj, show j = 2 + (j - 2) by ring, zpow_add, Equiv.Perm.mul_apply,
        (hS.zpow_eq_iff _ _).2 hd]
  obtain ⟨n1, n2⟩ := hne i hi
  -- a corner outside the four sectors
  obtain ⟨j, hj0, hj3, hj0', hj3'⟩ : ∃ j : ℤ, ¬ (4 : ℤ) ∣ j ∧ ¬ (4 : ℤ) ∣ j - 3 ∧
      ¬ (4 : ℤ) ∣ j - i ∧ ¬ (4 : ℤ) ∣ j - (i + 3) := by
    by_cases h : (4 : ℤ) ∣ i - 1
    · exact ⟨2, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
  obtain ⟨r, hr⟩ := Quotient.exists_rep ((σ ^ j) q)
  obtain ⟨c, hc⟩ := hS.punctured r
  have hsimple : IsSimplePair G s(c, chainOf E r 1) := by
    refine ⟨by simpa using (hc.ne 1).symm, fun g => ?_⟩
    rw [Sym2.map_mk]
    exact hc.not_crosses_spokes hS.compatible g 1 1
  let e : ArcOrbit C G := ArcOrbit.mk _ (hS.inner _ _ (hc.ne 1).symm) hsimple
  have hle : IsLift (c, chainOf E r 1) e := rfl
  have hcomp : ∀ x ∈ A, ArcOrbit.Compatible x e := fun x hx => by
    obtain ⟨p, hp⟩ := exists_isLift x
    refine (compatible_iff_miss hp hle).2 fun g hcr => ?_
    have := (hp.smul g⁻¹)
    refine hc.not_crosses_spoke hS.compatible 1 ⟨x, hx, this⟩ ?_
    rw [← cr_smul_iff g⁻¹, inv_smul_smul] at hcr
    exact hcr.symm
  refine ⟨e, hcomp a ha, hcomp b hb, hS.isBoundaryChain_insert hz ha hc hle ?_ ?_,
    hS.isBoundaryChain_insert hw hb hc hle ?_ ?_⟩
  · rw [hr, ← hq]
    simpa using hS.zpow_ne q (i := j) (j := 0) (by omega)
  · rw [hr, ← hq]
    exact hS.zpow_ne q (by omega)
  · rw [hr, ← hq', ← hi]
    exact hS.zpow_ne q (by omega)
  · rw [hr, ← hq', ← hi, ← Equiv.Perm.mul_apply, ← zpow_add]
    exact hS.zpow_ne q (by omega)

end FareySet
