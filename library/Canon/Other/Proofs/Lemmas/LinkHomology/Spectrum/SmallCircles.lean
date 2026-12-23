import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Peeling
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SaddlePairs

/-!
# Small circles at a few crossings

In some resolutions of a few crossings certain slots there may close up to a small circle. The
smoothings at those crossings together with the label of the small circle sort the generators of
a diagram by keys. A span element cannot lower the smoothings nor change the label of a small
circle that stays, and the saddle that makes or takes away a small circle matches the key with
the label `x` above with the one below, and the key with the label `1` below with the one above.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator ColouredSteps

/-- The smoothings at `m` crossings and the label of the small circle there, if there is one. -/
abbrev SmallCircleKey (m : ℕ) : Type := (Fin m → Bool) × Option KhovanovLabel

/-- The slot that the smoothing `b` joins to a slot of its crossing. -/
def smoothingTurn (b : Bool) : Fin 4 → Fin 4 := if b then ![3, 2, 1, 0] else ![1, 0, 3, 2]

/-- Crossings of a diagram and, for some of their smoothings, a small circle through slots at
them alone, which stays while the smoothing is changed at a crossing that it does not meet. -/
structure SmallCircles (D : UnorientedDiagram) (m r : ℕ) where
  /-- The crossings. -/
  crossing : Fin m → Fin D.numCrossings
  crossing_injective : Function.Injective crossing
  /-- The small circle that appears in a resolution of the crossings. -/
  circle : (Fin m → Bool) → Option (Fin r)
  /-- A slot on each small circle. -/
  point : Fin r → Fin m × Fin 4
  /-- The slots on each small circle. -/
  slots : Fin r → List (Fin m × Fin 4)
  point_mem : ∀ i, point i ∈ slots i
  edge_mem : ∀ i, ∀ y ∈ slots i,
    ∃ z ∈ slots i, D.edge (Prod.map crossing id y) = Prod.map crossing id z
  smooth_mem : ∀ b i, circle b = some i → ∀ y ∈ slots i,
    (y.1, smoothingTurn (b y.1) y.2) ∈ slots i
  connected : ∀ (B : Finset (Fin D.numCrossings)) i,
    circle (fun j => decide (crossing j ∈ B)) = some i → ∀ y ∈ slots i,
      markedCircle (.inl (Prod.map crossing id y)) B =
        markedCircle (.inl (Prod.map crossing id (point i))) B
  flip : ∀ b i j, circle b = some i → ((j, 0) ∈ slots i ∨ (j, 2) ∈ slots i) →
    circle (Function.update b j (!b j)) ≠ some i
  convex : ∀ b b' b'', b ≤ b' → b' ≤ b'' → circle b = circle b'' → circle b ≠ none →
    circle b' = circle b

namespace SmallCircles

variable {m r : ℕ} {D : UnorientedDiagram} (S : SmallCircles D m r)

/-- The smoothings at the crossings in a state. -/
def bits (B : Finset (Fin D.numCrossings)) : Fin m → Bool := fun j => decide (S.crossing j ∈ B)

/-- The marked point on a small circle. -/
def markedPoint (i : Fin r) : MarkedPoint D := .inl (Prod.map S.crossing id (S.point i))

/-- The key of a generator. -/
def key (g : KhovanovGenerator D) : SmallCircleKey m :=
  (S.bits g.state,
    (S.circle (S.bits g.state)).map fun i => g.label (markedCircle (S.markedPoint i) g.state))

/-- Whether the second key can follow the first: no smoothing is lowered, and a small circle that
stays keeps its label. -/
def follows (k k' : SmallCircleKey m) : Bool :=
  decide ((∀ j, k.1 j ≤ k'.1 j) ∧ (S.circle k.1 = S.circle k'.1 → k.2 = k'.2))

theorem follows_iff {k k' : SmallCircleKey m} : S.follows k k' = true ↔
    k.1 ≤ k'.1 ∧ (S.circle k.1 = S.circle k'.1 → k.2 = k'.2) :=
  decide_eq_true_iff

variable {S}

theorem bits_insert (B : Finset (Fin D.numCrossings)) (j : Fin m) :
    S.bits (insert (S.crossing j) B) = Function.update (S.bits B) j true := by
  funext l
  rcases eq_or_ne l j with rfl | h
  · simp [bits]
  · simp [bits, h, S.crossing_injective.ne h]

variable {B : Finset (Fin D.numCrossings)} {i : Fin r}

/-- Nothing but its slots is on a small circle. -/
theorem exists_of_markedCircle_eq (hi : S.circle (S.bits B) = some i)
    {y : Fin D.numCrossings × Fin 4}
    (h : markedCircle (.inl y) B = markedCircle (S.markedPoint i) B) :
    ∃ z ∈ S.slots i, y = Prod.map S.crossing id z := by
  let P : Fin D.numCrossings × Fin 4 → Prop := fun x =>
    ∃ z ∈ S.slots i, x = Prod.map S.crossing id z
  have hstep : ∀ x, P x → P (D.edge x) ∧ P (D.smoothPartner B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨S.edge_mem i z hz, (z.1, smoothingTurn (S.bits B z.1) z.2),
      S.smooth_mem _ i hi z hz, ?_⟩
    by_cases hc : S.crossing z.1 ∈ B <;> simp [smoothPartner, smoothingTurn, bits, hc]
  have hclosed : ∀ x x', D.stateSetoid B x x' → (P x ↔ P x') := by
    intro x x' hxx
    induction hxx with
    | rel x x' hr =>
      rcases hr with rfl | rfl
      · exact ⟨fun hx => (hstep x hx).1, fun hx => D.edge_edge x ▸ (hstep _ hx).1⟩
      · exact ⟨fun hx => (hstep x hx).2,
          fun hx => D.smoothPartner_involutive B x ▸ (hstep _ hx).2⟩
    | refl x => rfl
    | symm x x' _ ih => exact ih.symm
    | trans x x' x'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hclosed _ _ ((markedCircle_inl_eq_iff B).1 h)).2 ⟨S.point i, S.point_mem i, rfl⟩

/-- A crossing that meets a small circle does not keep it when changed. -/
theorem circle_insert_ne (hi : S.circle (S.bits B) = some i) {c : Fin D.numCrossings}
    (hc : c ∉ B) {v : Fin 4} (hv : v = 0 ∨ v = 2)
    (h : markedCircle (.inl (c, v)) B = markedCircle (S.markedPoint i) B) :
    S.circle (S.bits (insert c B)) ≠ some i := by
  obtain ⟨⟨j, w⟩, hz, he⟩ := exists_of_markedCircle_eq hi h
  simp only [Prod.map_apply, id, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hj : S.bits B j = false := decide_eq_false hc
  have := S.flip _ i j hi (by rcases hv with rfl | rfl; exacts [Or.inl hz, Or.inr hz])
  rwa [hj, Bool.not_false, ← bits_insert] at this

/-- A step of the differential cannot lower the smoothings nor change the label of a small circle
that stays. -/
theorem follows_step {g x : KhovanovGenerator D} {c : Fin D.numCrossings}
    (hs : (khovanovSteps D).Step c g x) :
    S.bits g.state ≤ S.bits x.state ∧
      (S.circle (S.bits g.state) = S.circle (S.bits x.state) → (S.key g).2 = (S.key x).2) := by
  obtain ⟨hc, hx, hne⟩ := hs
  have hag : AgreeAwayFrom c g x := by
    by_contra h
    exact hne (by simp [edgeCoeff, h])
  refine ⟨fun j => Bool.le_iff_imp.2 fun hj => decide_eq_true
    (hx ▸ Finset.mem_insert_of_mem (of_decide_eq_true hj)), fun he => ?_⟩
  simp only [key, ← he]
  cases hi : S.circle (S.bits g.state) with
  | none => rfl
  | some i =>
    have hstay : S.circle (S.bits (insert c g.state)) = some i := by rw [← hx, ← he, hi]
    refine congrArg some ((agreeAwayFrom_iff c g x).1 hag _ (fun e => ?_) fun e => ?_)
    · exact circle_insert_ne hi hc (Or.inl rfl) e.symm hstay
    · exact circle_insert_ne hi hc (Or.inr rfl) e.symm hstay

/-- Along a path nothing of that is lost. -/
theorem follows_path (S : SmallCircles D m r) :
    ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D)} {g : KhovanovGenerator D},
      (khovanovSteps D).IsPath g l → S.bits g.state ≤ S.bits (endPoint g l).state ∧
        (S.circle (S.bits g.state) = S.circle (S.bits (endPoint g l).state) →
          (S.key g).2 = (S.key (endPoint g l)).2)
  | [], _, _ => ⟨le_rfl, fun _ => rfl⟩
  | (c, x) :: l, g, ⟨hs, hl⟩ => by
    obtain ⟨h₁, e₁⟩ := follows_step (S := S) hs
    obtain ⟨h₂, e₂⟩ := follows_path S hl
    refine ⟨h₁.trans h₂, fun he => ?_⟩
    show (S.key g).2 = (S.key (endPoint x l)).2
    cases hg : S.circle (S.bits g.state) with
    | none => simp [key, hg, ← (show S.circle (S.bits g.state) =
        S.circle (S.bits (endPoint x l).state) from he)]
    | some i =>
      have hmid := S.convex _ _ _ h₁ h₂ he (by rw [hg]; simp)
      exact (e₁ hmid.symm).trans (e₂ (hmid.trans he))

/-- One of the two keys has a small circle, the other is the key across the saddle at a crossing
meeting it on one side, and the label is `x` above and `1` below. -/
def IsSaddlePair (S : SmallCircles D m r) (p q : SmallCircleKey m) : Prop :=
  ∃ (j : Fin m) (i : Fin r) (u : Fin 4), (u = 0 ∨ u = 2) ∧ (j, u) ∈ S.slots i ∧
    (j, u + 2) ∉ S.slots i ∧ p.1 j = false ∧ q.1 = Function.update p.1 j true ∧
    (S.circle p.1 = none ∧ p.2 = none ∧ S.circle q.1 = some i ∧ q.2 = some .x ∨
      S.circle p.1 = some i ∧ p.2 = some .one ∧ S.circle q.1 = none ∧ q.2 = none)

theorem key_none {g : KhovanovGenerator D} {b : Fin m → Bool} (hb : S.bits g.state = b)
    (hc : S.circle b = none) : S.key g = (b, none) := by
  simp [key, hb, hc]

theorem key_some {g : KhovanovGenerator D} {b : Fin m → Bool} (hb : S.bits g.state = b)
    (hi : S.circle b = some i) {y : Fin m × Fin 4} (hy : y ∈ S.slots i) :
    S.key g = (b, some (g.label (markedCircle (.inl (S.crossing y.1, y.2)) g.state))) := by
  have hi' : S.circle (S.bits g.state) = some i := by rw [hb, hi]
  rw [show markedCircle (.inl (S.crossing y.1, y.2)) g.state = _ from
    S.connected g.state i hi' y hy]
  simp [key, markedPoint, hb, hi]

/-- At a crossing that meets a small circle on one side only, its two sides differ. -/
theorem not_stateSetoid (hi : S.circle (S.bits B) = some i) {j : Fin m} {u : Fin 4}
    (hu : (j, u) ∈ S.slots i) (hu' : (j, u + 2) ∉ S.slots i) :
    ¬ D.stateSetoid B (S.crossing j, u) (S.crossing j, u + 2) := fun h => by
  obtain ⟨z, hz, he⟩ := exists_of_markedCircle_eq hi
    ((((markedCircle_inl_eq_iff B).2 h).symm).trans (S.connected B i hi _ hu))
  rcases z with ⟨j', u'⟩
  simp only [Prod.map_apply, id, Prod.mk.injEq] at he
  obtain rfl := S.crossing_injective he.1
  exact hu' (he.2 ▸ hz)

end SmallCircles

namespace SmallCircles

variable {m r : ℕ} {D : LinkDiagram} (S : SmallCircles D.toUnorientedDiagram m r) {J : Set ℤ}
  {F : BurnsideCubeFunctor D.numCrossings}
  (gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ J})

/-- The key of a generator of the functor. -/
def keyAt (v : CubeVertex D.numCrossings) (x : F.obj v) : SmallCircleKey m := S.key (gen v x).1

variable {gen} (hedge : EdgeCondition gen)
include hedge

/-- The span elements respect `follows`. -/
theorem follows_hom {u v : CubeVertex D.numCrossings} {h : v < u} (a : F.hom u v h) :
    S.follows (S.keyAt gen v (F.tgt a)) (S.keyAt gen u (F.src a)) = true := by
  obtain ⟨l, hl⟩ := exists_path (gen := gen) h a
  obtain ⟨-, he, hp, -⟩ := spells_spec hedge hl
  have := follows_path S hp
  rw [he] at this
  exact S.follows_iff.2 this

/-- A saddle pair is matched along its crossing. -/
theorem isMatched (hD : D.IsPlanar) {p q : SmallCircleKey m} (hpq : S.IsSaddlePair p q) :
    ∃ a, F.IsMatched (S.keyAt gen) a p q := by
  obtain ⟨j, i, w, hw, hmem, hmem', hpj, hq, hlab⟩ := hpq
  obtain ⟨b, l⟩ := p
  obtain ⟨b', l'⟩ := q
  dsimp only at hpj hq hlab
  subst hq
  refine ⟨S.crossing j, ?_⟩
  have hbit : ∀ v (x : F.obj v), S.bits (gen v x).1.state j = v (S.crossing j) := fun v x => by
    simp [bits, (gen v x).2.1, mem_vertexState]
  have state : ∀ {u v : CubeVertex D.numCrossings}, v (S.crossing j) = false →
      u = Function.update v (S.crossing j) true →
      S.crossing j ∉ vertexState v ∧
        vertexState u = insert (S.crossing j) (vertexState v) := fun {u v} hv hu => by
    refine ⟨fun h => by simp [mem_vertexState, hv] at h, ?_⟩
    ext c
    rcases eq_or_ne c (S.crossing j) with rfl | h <;> simp [mem_vertexState, *]
  have hup : ∀ {B}, S.bits B = b → S.bits (insert (S.crossing j) B) = Function.update b j true :=
    fun hB => by rw [bits_insert, hB]
  have hdown : ∀ {B}, S.crossing j ∉ B →
      S.bits (insert (S.crossing j) B) = Function.update b j true → S.bits B = b :=
    fun {B} hB h => funext fun c => by
      rcases eq_or_ne c j with rfl | hc
      · rw [hpj]; exact decide_eq_false hB
      · have := congrFun h c
        rwa [bits_insert, Function.update_of_ne hc, Function.update_of_ne hc] at this
  constructor
  · intro v x hx
    rw [← hbit v x, show S.bits (gen v x).1.state = b from congrArg Prod.fst hx, hpj]
  · intro v x hx
    rw [← hbit v x, show S.bits (gen v x).1.state = _ from congrArg Prod.fst hx]
    exact Function.update_self ..
  · intro u v h hv hu y hy
    obtain ⟨hB, hu'⟩ := state hv hu
    refine existsUnique_hom_of_tgt hD hedge h hu' y (Pr := fun x => S.key x = _) ?_
    have hg : S.key (gen v y).1 = (b, l) := hy
    have hgs := (gen v y).2.1
    generalize (gen v y).1 = g at hg hgs
    rw [← hgs] at hB
    have hb : S.bits g.state = b := congrArg Prod.fst hg
    rcases hlab with ⟨hn, rfl, hs, rfl⟩ | ⟨hs, rfl, hn, rfl⟩
    · have hJ := joinsCircles_insert hD hB hw
        (not_stateSetoid (by rw [hup hb]; exact hs) hmem hmem')
      obtain ⟨x, ⟨hx, hl, hgl⟩, huniq⟩ := hJ.existsUnique_fine g rfl .x
      have hxk : S.bits x.state = Function.update b j true := by rw [hx, hup hb]
      refine ⟨x, ⟨⟨hB, hx, (JoinsCircles.edgeCoeff_split_ne_zero_iff (k := x) (g := g)
        (hx ▸ hJ) hw hl).2 hgl⟩, (key_some hxk hs hmem).trans (by rw [hl])⟩, ?_⟩
      rintro x' ⟨⟨-, hx', hne⟩, hkey⟩
      rw [key_some (show S.bits x'.state = _ by rw [hx', hup hb]) hs hmem] at hkey
      have hl' := Option.some.inj (Prod.mk.inj hkey).2
      exact huniq x' ⟨hx', hl', (JoinsCircles.edgeCoeff_split_ne_zero_iff (k := x') (g := g)
        (hx' ▸ hJ) hw hl').1 hne⟩
    · have hJ := joinsCircles_self hD hB hw (not_stateSetoid (by rw [hb]; exact hs) hmem hmem')
      have hl : g.label (markedCircle (.inl (S.crossing j, w)) g.state) = .one :=
        Option.some.inj (Prod.mk.inj ((key_some hb hs hmem).symm.trans hg)).2
      obtain ⟨x, ⟨hx, hgl⟩, huniq⟩ := hJ.existsUnique_coarse g rfl
      refine ⟨x, ⟨⟨hB, hx, (JoinsCircles.edgeCoeff_merge_ne_zero_iff (k := g) (g := x)
        (hx ▸ hJ) hw hl).2 hgl⟩, key_none (by rw [hx, hup hb]) hn⟩, ?_⟩
      rintro x' ⟨⟨-, hx', hne⟩, -⟩
      exact huniq x' ⟨hx', (JoinsCircles.edgeCoeff_merge_ne_zero_iff (k := g) (g := x')
        (hx' ▸ hJ) hw hl).1 hne⟩
  · intro u v h hv hu x hx
    obtain ⟨hB, hu'⟩ := state hv hu
    refine existsUnique_hom_of_src hD hedge h hu' x (Pr := fun g => S.key g = _) ?_
    have hk : S.key (gen u x).1 = (Function.update b j true, l') := hx
    have hks := (gen u x).2.1.trans hu'
    generalize (gen u x).1 = k at hk hks
    have hb' : S.bits k.state = Function.update b j true := congrArg Prod.fst hk
    have hb : S.bits (vertexState v) = b := hdown hB (hks ▸ hb')
    rcases hlab with ⟨hn, rfl, hs, rfl⟩ | ⟨hs, rfl, hn, rfl⟩
    · have hJ := joinsCircles_insert hD hB hw
        (not_stateSetoid (by rw [hup hb]; exact hs) hmem hmem')
      have hl : k.label (markedCircle (.inl (S.crossing j, w)) k.state) = .x :=
        Option.some.inj (Prod.mk.inj ((key_some hb' hs hmem).symm.trans hk)).2
      rw [← hks] at hJ
      obtain ⟨g, ⟨hg, hgl⟩, huniq⟩ := hJ.existsUnique_coarse k rfl
      refine ⟨g, ⟨hg, ⟨hg ▸ hB, hks.trans (by rw [hg]), (JoinsCircles.edgeCoeff_split_ne_zero_iff
        (k := k) (g := g) (hg ▸ hJ) hw hl).2 hgl⟩, key_none (hg ▸ hb) hn⟩, ?_⟩
      rintro g' ⟨hg', ⟨-, -, hne⟩, -⟩
      exact huniq g' ⟨hg', (JoinsCircles.edgeCoeff_split_ne_zero_iff (k := k) (g := g')
        (hg' ▸ hJ) hw hl).1 hne⟩
    · have hJ := joinsCircles_self hD hB hw (not_stateSetoid (by rw [hb]; exact hs) hmem hmem')
      rw [← hks] at hJ
      obtain ⟨g, ⟨hg, hl, hgl⟩, huniq⟩ := hJ.existsUnique_fine k rfl .one
      refine ⟨g, ⟨hg, ⟨hg ▸ hB, hks.trans (by rw [hg]), (JoinsCircles.edgeCoeff_merge_ne_zero_iff
        (k := g) (g := k) (hg ▸ hJ) hw hl).2 hgl⟩,
        (key_some (hg ▸ hb) hs hmem).trans (by rw [hl])⟩, ?_⟩
      rintro g' ⟨hg', ⟨-, -, hne⟩, hkey⟩
      rw [key_some (hg' ▸ hb) hs hmem] at hkey
      have hl' := Option.some.inj (Prod.mk.inj hkey).2
      exact huniq g' ⟨hg', hl', (JoinsCircles.edgeCoeff_merge_ne_zero_iff (k := g') (g := k)
        (hg' ▸ hJ) hw hl').1 hne⟩

/-- The keys that generators can have: a label exactly where there is a small circle. -/
def keys (S : SmallCircles D.toUnorientedDiagram m r) : Finset (SmallCircleKey m) :=
  Finset.univ.filter fun k => k.2.isSome = (S.circle k.1).isSome

omit hedge in
theorem key_mem_keys (g : KhovanovGenerator D.toUnorientedDiagram) : S.key g ∈ S.keys := by
  simp [keys, key]

/-- Peeling saddle pairs off a Khovanov functor leaves the generators whose key is in the goal,
with the same stable homotopy type. -/
theorem exists_peeled (hD : D.IsPlanar) {k : ℕ} (hk : D.numCrossings < k)
    (L : List (SmallCircleKey m × SmallCircleKey m × Bool)) (goal : Finset (SmallCircleKey m))
    (hpeel : BurnsideCubeFunctor.IsPeeling S.follows S.keys L goal)
    (hpairs : ∀ s ∈ L, S.IsSaddlePair s.1 s.2.1) (R : SpatialRefinement F k) :
    ∃ (G : BurnsideCubeFunctor D.numCrossings) (e : BurnsideCubeFunctor.FullEmbedding G F)
      (R' : SpatialRefinement G k),
      (∀ v, Set.range (e.obj v) = {x | S.key (gen v x).1 ∈ goal}) ∧
        AreStablyEquivalent R.realization R'.realization :=
  BurnsideCubeFunctor.exists_peeled (key := S.keyAt gen) (fun {_ _ _} a => S.follows_hom hedge a)
    hk L S.keys goal hpeel (fun s hs => S.isMatched hedge hD (hpairs s hs))
    (BurnsideCubeFunctor.FullEmbedding.refl F)
    (fun _ => Set.ext fun x => ⟨fun _ => S.key_mem_keys _, fun _ => ⟨x, rfl⟩⟩) R

end SmallCircles

end Canon.LinkHomology

end
