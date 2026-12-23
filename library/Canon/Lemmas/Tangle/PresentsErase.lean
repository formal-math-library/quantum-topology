import Canon.Lemmas.Tangle.CrossingMatch
import Canon.Lemmas.Tangle.StraightenPath

/-!
# Codes of tangle diagrams: crossings added to a diagram are crossings erased from its code

Let the code `P` be placed on a tangle `T` and the code `P'` on a tangle `T'`
(`TangleB.RawPD.IsMarking`), both in generic position with the same end points, and suppose that
`T'` passes through every crossing of `T` at the same parameters and with the same velocities.
Then the crossings and darts of `P` are matched with crossings and darts of `P'`, and the arcs of
`P` are the arcs of `P'` pulled straight through the remaining crossings.  This is the step from
a Reidemeister move on parametrised tangles, which adds crossings inside some windows, to the
move on codes.  The count of the strands that close up depends on the move and is not part of
this file.

## Main results

* `TangleB.RawPD.IsMarking.exists_step`: the arcs of a marked code have a least length.
* `TangleB.RawPD.IsMarking.exits`: walking along a component of a marked code.
* `TangleB.RawPD.IsMarking.markPoint_rot_eq`: matching darts have matching next darts.
* `TangleB.RawPD.IsMarking.exists_erases`: the matching of the crossings and darts.
-/

open Set

namespace TangleB

variable {a b k l : ℕ}

namespace RawPD

variable {P P' : RawPD a b} {o : P.Orientation} {o' : P'.Orientation} {T T' : TangleB k l}
  {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k ⊕ Fin l}
  {par' : P'.Dart → ℝ}

namespace IsMarking

/-- All the ends at a crossing of a marked code sit over the same point of the plane. -/
theorem proj_markPoint_eq_of_fst_eq (hm : P.IsMarking o T comp par) {x y : P.Crossing × ZMod 4}
    (h : x.1 = y.1) :
    proj (markPoint T comp par (Sum.inl x)) = proj (markPoint T comp par (Sum.inl y)) := by
  have key : ∀ (c : P.Crossing) (m : ℕ), proj (markPoint T comp par (Sum.inl (c, (m : ZMod 4)))) =
      proj (markPoint T comp par (Sum.inl (c, 0))) := by
    intro c m
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih =>
      rw [Nat.cast_succ, ← ih]
      exact hm.proj_markPoint_rot (c, (m : ZMod 4))
  have key' : ∀ z : P.Crossing × ZMod 4, proj (markPoint T comp par (Sum.inl z)) =
      proj (markPoint T comp par (Sum.inl (z.1, 0))) := by
    rintro ⟨c, j⟩
    have := key c j.val
    rwa [ZMod.natCast_zmod_val] at this
  rw [key' x, key' y, h]

/-- The arcs of a marked code have a least length: there is `ε > 0` such that along every dart
on which the tangle runs out the next marked point comes after a time at least `ε`. -/
theorem exists_step (hm : P.IsMarking o T comp par) :
    ∃ ε > 0, ∀ d, o.out d = true → ∃ δ ≥ ε, comp (P.edge d) = comp d ∧
      markPoint T comp par (P.edge d) = T.curve (comp d) (par d + δ) ∧
      (∀ i, comp d = Sum.inl i → par d + δ ≤ 1) ∧
      ∀ θ ∈ Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings := by
  classical
  have h := fun d (hd : o.out d = true) => hm.exists_edge hd
  choose δ hδ hδ' using h
  by_cases hne : Nonempty P.Dart
  · obtain ⟨d₀, hd₀⟩ := Finite.exists_min fun d => if hd : o.out d = true then δ d hd else 1
    refine ⟨if hd : o.out d₀ = true then δ d₀ hd else 1, ?_, fun d hd => ⟨δ d hd, ?_, hδ' d hd⟩⟩
    · split_ifs with hd
      · exact hδ d₀ hd
      · exact one_pos
    · have := hd₀ d
      rwa [dif_pos hd] at this
  · exact ⟨1, one_pos, fun d => (hne ⟨d⟩).elim⟩

/-- **Walking along a component of a marked code.**  Let the tangle run out along the dart `e`,
at the parameter `w` of the component `y`, and in along the dart `e₁`, at a later parameter `v`.
If all the ends at crossings that sit strictly between the two parameters lie at crossings of
the list `cs`, and `e₁` does not, then `e₁` is reached from the other end of the arc of `e` by
passing straight through crossings of the list. -/
theorem exits (hm : P.IsMarking o T comp par) {cs : List P.Crossing} {y : Fin k ⊕ Fin l}
    {w₀ v : ℝ} {e₁ : P.Dart} (he₁ : markPoint T comp par e₁ = T.curve y v)
    (ho₁ : o.out e₁ = false) (ha₁ : P.Away cs e₁) (hv : ∀ i, y = Sum.inl i → v ≤ 1)
    (hcs : ∀ x : P.Crossing × ZMod 4, ∀ t ∈ Ioo w₀ v,
      markPoint T comp par (Sum.inl x) = T.curve y t → x.1 ∈ cs)
    {e : P.Dart} {w : ℝ} (he : o.out e = true) (hew : markPoint T comp par e = T.curve y w)
    (hw : w ∈ familyDomain y) (hw₀ : w₀ ≤ w) (hwv : w < v) : P.Exits cs (P.edge e) e₁ := by
  obtain ⟨ε, hε, hstep⟩ := hm.exists_step
  have hfam : ∀ t, w ≤ t → t ≤ v → t ∈ familyDomain y := by
    intro t h1 h2
    rcases y with i | j
    · exact ⟨le_trans hw.1 h1, le_trans h2 (hv i rfl)⟩
    · exact mem_univ t
  have key : ∀ n : ℕ, ∀ (e : P.Dart) (w' : ℝ), o.out e = true →
      markPoint T comp par e = T.curve y w' → w ≤ w' → w' < v → v - w' ≤ n * ε →
      P.Exits cs (P.edge e) e₁ := by
    intro n
    induction n with
    | zero =>
      intro e w' _ _ _ hwv hn
      simp only [Nat.cast_zero, zero_mul] at hn
      linarith
    | succ n ih =>
      intro e w' he hew hww' hwv hn
      obtain ⟨δ, hδ, hc, hpt, harc, hfree⟩ := hstep e he
      have hδ0 : 0 < δ := lt_of_lt_of_le hε hδ
      have hw' : w' ∈ familyDomain y := hfam w' hww' hwv.le
      -- the dart `e` sits at the parameter `w'` of the component `y`
      obtain ⟨hcy, hsp⟩ := T.curve_eq_imp (hm.par_mem_familyDomain e) hw' hew
      have hcur : ∀ θ, T.curve (comp e) (par e + θ) = T.curve y (w' + θ) := fun θ => by
        rw [hcy] at hsp ⊢
        exact T.curve_eq_of_sameParam (hsp.add_right θ)
      rw [hcur] at hpt
      have hfree' : ∀ θ ∈ Ioo 0 δ, proj (T.curve y (w' + θ)) ∉ T.crossings := fun θ hθ => by
        rw [← hcur]
        exact hfree θ hθ
      have harc' : ∀ i, y = Sum.inl i → w' + δ ≤ 1 := by
        rintro i rfl
        have h1 := harc i hcy
        have h2 : par e = w' := by
          have h3 := hsp
          rw [hcy] at h3
          exact h3
        rw [h2] at h1
        exact h1
      -- an end point dart sits at the parameter `0` or `1` of an arc
      have hend : ∀ (p : Fin a ⊕ Fin b) (t : ℝ), t ∈ familyDomain y →
          markPoint T comp par (Sum.inr p) = T.curve y t →
          (∃ i, y = Sum.inl i) ∧ (t = 0 ∨ t = 1) := by
        intro p t ht hp
        obtain ⟨e', h1, h2, -, -, -⟩ := hm.exists_endPoint p
        obtain ⟨hcy', hsp'⟩ := T.curve_eq_imp (hm.par_mem_familyDomain (Sum.inr p)) ht hp
        rw [h1] at hcy' hsp'
        refine ⟨⟨e'.1, hcy'.symm⟩, ?_⟩
        have h3 : par (Sum.inr p) = t := hsp'
        rw [← h3, h2]
        cases e'.2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle : w' + δ ≤ v := by
        by_contra hlt
        rw [not_le] at hlt
        have hθ : v - w' ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
        have hcr := hfree' (v - w') hθ
        have hvv : w' + (v - w') = v := by ring
        rw [hvv, ← he₁] at hcr
        rcases e₁ with x | p
        · exact hcr (hm.proj_markPoint_mem_crossings x)
        · obtain ⟨⟨i, rfl⟩, h0 | h1⟩ := hend p v (hfam v (hww'.trans hwv.le) le_rfl) he₁
          · have := hw'.1
            linarith
          · have := harc' i rfl
            linarith
      have hoe : o.out (P.edge e) = false := by rw [o.out_edge, he]; rfl
      rcases eq_or_lt_of_le hle with heq | hlt
      · -- the arc ends at `e₁`
        have : P.edge e = e₁ :=
          hm.eq_of_markPoint_eq (by rw [hpt, heq, he₁]) (hoe.trans ho₁.symm)
        rw [this]
        exact Exits.done ha₁
      · -- the arc ends at a crossing of the list; go on from the opposite dart
        have hmem : w' + δ ∈ Ioo w₀ v := ⟨by linarith, hlt⟩
        rcases hx : P.edge e with x | p
        · rw [hx] at hpt hoe
          refine Exits.step (hcs x (w' + δ) hmem hpt) (ih (Sum.inl (P.opp x)) (w' + δ) ?_ ?_
            (by linarith) hlt ?_)
          · rw [o.out_opp, hoe]; rfl
          · rw [hm.markPoint_opp, hpt]
          · have : ((n + 1 : ℕ) : ℝ) * ε = n * ε + ε := by push_cast; ring
            rw [this] at hn
            linarith
        · rw [hx] at hpt
          obtain ⟨⟨i, rfl⟩, h0 | h1⟩ := hend p (w' + δ) (hfam _ (by linarith) hlt.le) hpt
          · have := hw'.1
            linarith
          · have := hv i rfl
            linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((v - w) / ε)
  exact key n e w he hew le_rfl hwv (by rwa [div_le_iff₀ hε] at hn)

/-- Matching darts of two marked codes have the same velocity: if a dart of `P'` sits at the
point of a dart `d` of `P`, and `T'` passes through this point at the parameter of `d` with the
velocity of `T`, then the velocities of the two tangles at the two darts agree. -/
theorem proj_deriv_eq_of_markPoint_eq (hm : P.IsMarking o T comp par)
    (hm' : P'.IsMarking o' T' comp' par') {d : P.Dart} {d' : P'.Dart}
    (hp : markPoint T' comp' par' d' = markPoint T comp par d)
    (hA₀ : T'.curve (comp d) (par d) = T.curve (comp d) (par d))
    (hA₁ : deriv (T'.curve (comp d)) (par d) = deriv (T.curve (comp d)) (par d)) :
    proj (deriv (T'.curve (comp' d')) (par' d')) = proj (deriv (T.curve (comp d)) (par d)) := by
  obtain ⟨hc, hs⟩ := T'.curve_eq_imp (hm'.par_mem_familyDomain d') (hm.par_mem_familyDomain d)
    (hp.trans hA₀.symm)
  rw [← hA₁, ← hc, T'.deriv_curve_eq_of_sameParam hs]

/-- **Matching darts have matching next darts.**  Let the end `x'` at a crossing of `P'` sit at
the point of the end `x` at a crossing of `P`, directed alike, and let `T'` pass through the
points of `x` and of the next end `P.rot x` at their parameters with the velocities of `T`.  Then
the next end `P'.rot x'` sits at the point of `P.rot x`, and is directed like it. -/
theorem markPoint_rot_eq (hm : P.IsMarking o T comp par) (hm' : P'.IsMarking o' T' comp' par')
    (hT : T.HasGenericProjection) (hT' : T'.HasGenericProjection)
    {x : P.Crossing × ZMod 4} {x' : P'.Crossing × ZMod 4}
    (hp : markPoint T' comp' par' (Sum.inl x') = markPoint T comp par (Sum.inl x))
    (ho : o'.out (Sum.inl x') = o.out (Sum.inl x))
    (hA₀ : ∀ d : P.Dart, T'.curve (comp d) (par d) = T.curve (comp d) (par d))
    (hA₁ : ∀ y : P.Crossing × ZMod 4, deriv (T'.curve (comp (Sum.inl y))) (par (Sum.inl y)) =
      deriv (T.curve (comp (Sum.inl y))) (par (Sum.inl y))) :
    markPoint T' comp' par' (Sum.inl (P'.rot x')) = markPoint T comp par (Sum.inl (P.rot x)) ∧
      o'.out (Sum.inl (P'.rot x')) = o.out (Sum.inl (P.rot x)) := by
  have hq : markPoint T comp par (Sum.inl (P.rot x)) ∈ T'.carrier := by
    have h1 : markPoint T comp par (Sum.inl (P.rot x)) =
        T'.curve (comp (Sum.inl (P.rot x))) (par (Sum.inl (P.rot x))) := (hA₀ _).symm
    rw [h1]
    exact T'.curve_mem_carrier_of_mem_familyDomain (hm.par_mem_familyDomain _)
  have hpt : markPoint T' comp' par' (Sum.inl (P'.rot x')) =
      markPoint T comp par (Sum.inl (P.rot x)) := by
    have h1 := hT'.2.2 _ hq _ (hm'.markPoint_mem_carrier (Sum.inl x')) _
      (hm'.markPoint_mem_carrier (Sum.inl (P'.rot x')))
      (by rw [hm.proj_markPoint_rot, hp]) (hm'.proj_markPoint_rot x').symm
    rcases h1 with h1 | h1 | h1
    · exact absurd (h1.trans hp) (hm.markPoint_rot_ne x)
    · exact absurd h1.symm (hm'.markPoint_rot_ne x')
    · exact h1.symm
  refine ⟨hpt, ?_⟩
  have hv := hm.proj_deriv_eq_of_markPoint_eq hm' hp (hA₀ _) (hA₁ x)
  have hv' := hm.proj_deriv_eq_of_markPoint_eq hm' hpt (hA₀ _) (hA₁ (P.rot x))
  have h1 := hm.det2_markDir_rot_pos hT x
  have h2 := hm'.det2_markDir_rot_pos hT' x'
  have hu : markDir o' T' comp' par' (Sum.inl x') = markDir o T comp par (Sum.inl x) := by
    unfold markDir
    rw [ho, hv]
  rw [hu] at h2
  unfold markDir at h1 h2
  rw [hv'] at h2
  by_contra hne
  by_cases hb : o.out (Sum.inl (P.rot x)) = true
  · have hb' : ¬ o'.out (Sum.inl (P'.rot x')) = true := fun h => hne (h.trans hb.symm)
    rw [if_pos hb] at h1
    rw [if_neg hb', det2_neg_right] at h2
    linarith
  · have hb' : o'.out (Sum.inl (P'.rot x')) = true := by
      by_contra h
      exact hne ((Bool.eq_false_iff.2 h).trans (Bool.eq_false_iff.2 hb).symm)
    rw [if_neg hb, det2_neg_right] at h1
    rw [if_pos hb'] at h2
    linarith

/-- **Crossings added to the diagram of a tangle are crossings erased from its code.**  Let the
code `P` be placed on the tangle `T` and the code `P'` on the tangle `T'`, both in generic
position, with the end point darts at the same points and directed alike, and suppose that `T'`
passes through the point of every dart of `P` at its parameter, with the velocity of `T` at the
crossings.  Let `cs` list, without repetitions, the crossings of `P'` that sit over points which
are not crossings of `T`.  Then there is a relabelling `f`, `r` of the crossings and darts of `P`
by crossings of `P'` outside `cs` and their darts, which carries every dart to a dart at the
same point, directions to directions, strands in front to strands in front, and arcs of `P` to
the arcs of `P'` pulled straight through the crossings of `cs`. -/
theorem exists_erases (hm : P.IsMarking o T comp par) (hm' : P'.IsMarking o' T' comp' par')
    (hT : T.HasGenericProjection) (hT' : T'.HasGenericProjection)
    (hE : ∀ p, markPoint T' comp' par' (Sum.inr p) = markPoint T comp par (Sum.inr p) ∧
      o'.out (Sum.inr p) = o.out (Sum.inr p))
    (hA₀ : ∀ d : P.Dart, T'.curve (comp d) (par d) = T.curve (comp d) (par d))
    (hA₁ : ∀ y : P.Crossing × ZMod 4, deriv (T'.curve (comp (Sum.inl y))) (par (Sum.inl y)) =
      deriv (T.curve (comp (Sum.inl y))) (par (Sum.inl y)))
    {cs : List P'.Crossing} (hcs : cs.Nodup)
    (hmem : ∀ c, c ∈ cs ↔ proj (markPoint T' comp' par' (Sum.inl (c, 0))) ∉ T.crossings) :
    ∃ (f : P.Crossing → P'.Crossing) (r : P.Crossing → ZMod 4), Function.Injective f ∧
      (∀ c, c ∈ cs ↔ ∀ x, f x ≠ c) ∧
      (∀ d, P'.straightened cs (dartMap f r d) = dartMap f r (P.edge d)) ∧
      (∀ x : P.Crossing × ZMod 4, P'.isOver (f x.1, x.2 + r x.1) = P.isOver x) ∧
      (∀ d, o'.out (dartMap f r d) = o.out d) ∧
      ∀ d, markPoint T' comp' par' (dartMap f r d) = markPoint T comp par d := by
  -- the points of the darts of `P` are points of `T'`
  have hcar : ∀ d : P.Dart, markPoint T comp par d ∈ T'.carrier := fun d => by
    have h1 : markPoint T comp par d = T'.curve (comp d) (par d) := (hA₀ d).symm
    rw [h1]
    exact T'.curve_mem_carrier_of_mem_familyDomain (hm.par_mem_familyDomain d)
  -- a point of `T'` over a crossing of `T` is the point of a dart of `P`
  have hB : ∀ p' ∈ T'.carrier, proj p' ∈ T.crossings → ∀ β : Bool,
      ∃ x : P.Crossing × ZMod 4, markPoint T comp par (Sum.inl x) = p' ∧
        o.out (Sum.inl x) = β := by
    intro p' hp' hc β
    obtain ⟨p, hp, q, hq, hpq, hpc, hqc⟩ := id hc
    obtain ⟨xp, hxp, -⟩ := hm.exists_markPoint_eq hT hp (hpc ▸ hc) true
    obtain ⟨xq, hxq, -⟩ := hm.exists_markPoint_eq hT hq (hqc ▸ hc) true
    have h1 := hT'.2.2 p (hxp ▸ hcar _) q (hxq ▸ hcar _) p' hp' (hpc.trans hqc.symm) hqc
    have hp'T : p' ∈ T.carrier := by
      rcases h1 with h1 | h1 | h1
      · exact absurd h1 hpq
      · exact h1 ▸ hq
      · exact h1 ▸ hp
    exact hm.exists_markPoint_eq hT hp'T hc β
  -- the crossings of `T` are crossings of `T'`
  have hsub : T.crossings ⊆ T'.crossings := by
    rintro c ⟨p, hp, q, hq, hpq, hpc, hqc⟩
    have hc : c ∈ T.crossings := ⟨p, hp, q, hq, hpq, hpc, hqc⟩
    obtain ⟨xp, hxp, -⟩ := hm.exists_markPoint_eq hT hp (hpc ▸ hc) true
    obtain ⟨xq, hxq, -⟩ := hm.exists_markPoint_eq hT hq (hqc ▸ hc) true
    exact ⟨p, hxp ▸ hcar _, q, hxq ▸ hcar _, hpq, hpc, hqc⟩
  -- every end at a crossing of `P` has a partner in `P'`
  have hex : ∀ x : P.Crossing × ZMod 4, ∃ x' : P'.Crossing × ZMod 4,
      markPoint T' comp' par' (Sum.inl x') = markPoint T comp par (Sum.inl x) ∧
        o'.out (Sum.inl x') = o.out (Sum.inl x) := fun x =>
    hm'.exists_markPoint_eq hT' (hcar _) (hsub (hm.proj_markPoint_mem_crossings x)) _
  choose ψ hψp hψo using hex
  have hψrot : ∀ x, ψ (P.rot x) = P'.rot (ψ x) := by
    intro x
    obtain ⟨h1, h2⟩ := hm.markPoint_rot_eq hm' hT hT' (hψp x) (hψo x) hA₀ hA₁
    exact Sum.inl_injective
      (hm'.eq_of_markPoint_eq ((hψp _).trans h1.symm) ((hψo _).trans h2.symm))
  obtain ⟨f, hf⟩ : ∃ f : P.Crossing → P'.Crossing, ∀ c, f c = (ψ (c, 0)).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : P.Crossing → ZMod 4, ∀ c, r c = (ψ (c, 0)).2 := ⟨_, fun _ => rfl⟩
  have key : ∀ (c : P.Crossing) (m : ℕ), ψ (c, (m : ZMod 4)) = (f c, (m : ZMod 4) + r c) := by
    intro c m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_add, hf, hr]
    | succ m ih =>
      have h1 : ψ (c, ((m + 1 : ℕ) : ZMod 4)) = P'.rot (ψ (c, (m : ZMod 4))) := by
        rw [← hψrot, Nat.cast_succ]
        rfl
      rw [h1, ih, Nat.cast_succ, add_right_comm]
      rfl
  have hψ : ∀ x : P.Crossing × ZMod 4, ψ x = (f x.1, x.2 + r x.1) := by
    rintro ⟨c, j⟩
    have := key c j.val
    rwa [ZMod.natCast_zmod_val] at this
  have hρp : ∀ d, markPoint T' comp' par' (dartMap f r d) = markPoint T comp par d := by
    rintro (x | p)
    · show markPoint T' comp' par' (Sum.inl (f x.1, x.2 + r x.1)) = _
      rw [← hψ]
      exact hψp x
    · exact (hE p).1
  have hρo : ∀ d, o'.out (dartMap f r d) = o.out d := by
    rintro (x | p)
    · show o'.out (Sum.inl (f x.1, x.2 + r x.1)) = _
      rw [← hψ]
      exact hψo x
    · exact (hE p).2
  -- the crossing of `P'` at which a crossing of `P` sits
  have hx : ∀ c, proj (markPoint T' comp' par' (Sum.inl (f c, 0))) =
      proj (markPoint T comp par (Sum.inl (c, 0))) := by
    intro c
    rw [← hψp (c, 0)]
    exact hm'.proj_markPoint_eq_of_fst_eq (hf c)
  have hinj : Function.Injective f := by
    intro c₁ c₂ hc
    have h1 := hx c₁
    rw [hc, hx c₂] at h1
    exact hm.fst_eq_of_proj_markPoint_eq (x := (c₂, 0)) (y := (c₁, 0)) h1 |>.symm
  have hrange : ∀ c, c ∈ cs ↔ ∀ x, f x ≠ c := by
    intro c
    rw [hmem]
    constructor
    · rintro hc x rfl
      exact hc (hx x ▸ hm.proj_markPoint_mem_crossings (x, 0))
    · intro hc hcr
      obtain ⟨x₀, hx₀, hx₀o⟩ := hB _ (hm'.markPoint_mem_carrier (Sum.inl (c, 0))) hcr
        (o'.out (Sum.inl (c, 0)))
      have h1 : ψ x₀ = (c, 0) := Sum.inl_injective
        (hm'.eq_of_markPoint_eq ((hψp x₀).trans hx₀) ((hψo x₀).trans hx₀o))
      rw [hψ] at h1
      exact hc x₀.1 (congrArg Prod.fst h1)
  have haway : ∀ d : P.Dart, P'.Away cs (dartMap f r d) := by
    rintro (x | p) x' hx' hm
    · have h1 : (f x.1, x.2 + r x.1) = x' := Sum.inl_injective hx'
      exact (hrange x'.1).1 hm x.1 (congrArg Prod.fst h1)
    · exact absurd hx' Sum.inr_ne_inl
  -- arcs: first for the darts along which the tangle runs out
  have hout : ∀ d : P.Dart, o.out d = true →
      P'.straightened cs (dartMap f r d) = dartMap f r (P.edge d) := by
    intro d hd
    obtain ⟨δ, hδ, hc, hpt, harc, hfree⟩ := hm.exists_edge hd
    have hs := hm.par_mem_familyDomain d
    have hfam : ∀ t, par d ≤ t → t ≤ par d + δ → t ∈ familyDomain (comp d) := by
      intro t h1 h2
      rcases hcd : comp d with i | j
      · rw [hcd] at hs
        exact ⟨le_trans hs.1 h1, le_trans h2 (harc i hcd)⟩
      · exact mem_univ t
    -- the end of the arc, as a point of `T'`
    have hpt' : markPoint T' comp' par' (dartMap f r (P.edge d)) =
        T'.curve (comp d) (par d + δ) := by
      obtain ⟨hcy, hsp⟩ := T.curve_eq_imp (hm.par_mem_familyDomain (P.edge d))
        (hfam _ (by linarith) le_rfl) hpt
      rw [hρp, ← T'.curve_eq_of_sameParam (hcy ▸ hsp), ← hcy]
      exact (hA₀ _).symm
    refine straightened_eq_of_exits hcs (haway d)
      (hm'.exits (w₀ := par d) hpt' ?_ (haway _) harc ?_ ((hρo d).trans hd)
        ((hρp d).trans (hA₀ d).symm) hs le_rfl (by linarith))
    · rw [hρo, o.out_edge, hd]
      rfl
    · intro x' t ht hx'
      rw [hmem]
      intro hin
      rw [hm'.proj_markPoint_eq_of_fst_eq (x := (x'.1, 0)) (y := x') rfl] at hin
      obtain ⟨x₀, hx₀, -⟩ := hB _ (hm'.markPoint_mem_carrier (Sum.inl x')) hin true
      have htf := hfam t ht.1.le ht.2.le
      obtain ⟨hcy, hsp⟩ := T'.curve_eq_imp (hm.par_mem_familyDomain (Sum.inl x₀)) htf
        ((hA₀ _).trans (hx₀.trans hx'))
      apply hfree (t - par d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : par d + (t - par d) = t := by ring
      rw [h1, ← T.curve_eq_of_sameParam (hcy ▸ hsp), ← hcy]
      exact hm.proj_markPoint_mem_crossings x₀
  have hedge : ∀ d : P.Dart,
      P'.straightened cs (dartMap f r d) = dartMap f r (P.edge d) := by
    intro d
    by_cases hd : o.out d = true
    · exact hout d hd
    · have hd' : o.out (P.edge d) = true := by
        rw [o.out_edge]
        simpa using hd
      have := hout (P.edge d) hd'
      rw [P.edge_edge] at this
      rw [← this, P'.straightened_involutive cs]
  refine ⟨f, r, hinj, hrange, hedge, fun x => ?_, hρo, hρp⟩
  rw [Bool.eq_iff_iff, ← hψ, hm'.isOver_iff, hm.isOver_iff, ← hψrot, hψp, hψp]

end IsMarking

end RawPD

end TangleB
