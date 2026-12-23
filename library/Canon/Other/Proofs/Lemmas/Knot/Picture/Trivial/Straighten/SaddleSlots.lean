import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.PresentedPair

/-!
# Slots for the two sides of a saddle

Two families of descending arcs with their ends in levels, one arc in each level save two in one:
there the one family joins ends of the same side of a line and keeps the two apart, the other
joins ends of opposite sides by arcs without self-crossings. Their inner slots can be chosen, with
the order of the one pair and the direction of one arc of the other, so that they have one table
of legs where legs meet; so their codes have presentations differing as by a saddle.

## Main results

* `Canon.Link.DescendingArcs.havePresentations_of_saddle`.
-/

noncomputable section

open Set Function

namespace Canon

/-- Whether the slot of `y` is between those of `x` and `x'`. -/
private def between (q : Fin 4 → Fin 4) (x x' y : Fin 4) : Bool :=
  decide (q x ≤ q y ∧ q y ≤ q x') || decide (q x' ≤ q y ∧ q y ≤ q x)

/-- Among four slots in the order `q` both pairings are unlinked, and the pairs out of order all
have one end in common and the other on the other side. -/
private def fourSlots (s : Fin 4 → Bool) (β q : Fin 4 → Fin 4) : Bool :=
  decide (∀ x y, q x = q y → x = y) &&
  decide (∀ x x' y y' : Fin 4, x' ≠ x → s x' = s x → s y ≠ s x → y' ≠ y → s y' = s y →
    between q x x' y = between q x x' y') &&
  decide (∀ x y : Fin 4, y ≠ x → y ≠ β x → between q x (β x) y = between q x (β x) (β y)) &&
  decide (∃ M : Fin 4, ∀ x y : Fin 4,
    x < y → q y < q x → x = M ∧ s y ≠ s M ∨ y = M ∧ s x ≠ s M)

private theorem exists_fourSlots : ∀ (s : Fin 4 → Bool) (β : Fin 4 → Fin 4),
    (∀ x, β (β x) = x) → (∀ x, s (β x) ≠ s x) → ¬ (s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 2 ≠ s 3) →
      ∃ q ∈ [![0, 1, 2, 3], ![0, 3, 1, 2], ![2, 0, 1, (3 : Fin 4)]], fourSlots s β q = true := by
  decide +kernel

namespace Link.DescendingArcs

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ} {m m' n : ℕ}

/-- The end at the other end of the arc of an end. -/
private def mate (σ : Fin n ≃ Fin m × Bool) (i : Fin n) : Fin n :=
  σ.symm ((σ i).1, !(σ i).2)

section mate

variable (σ : Fin n ≃ Fin m × Bool) (i : Fin n)

private theorem mate_mate : mate σ (mate σ i) = i := by simp [mate]

private theorem mate_ne : mate σ i ≠ i := fun h => by
  have := congrArg (fun i => (σ i).2) h
  simp [mate] at this

private theorem arc_mate : (σ (mate σ i)).1 = (σ i).1 := by simp [mate]

private theorem dir_mate : (σ (mate σ i)).2 = !(σ i).2 := by simp [mate]

private theorem eq_or_eq_mate {l : Fin n} (h : (σ l).1 = (σ i).1) : l = i ∨ l = mate σ i := by
  rcases Bool.eq_false_or_eq_true ((σ l).2 == (σ i).2) with hb | hb
  · exact .inl (σ.injective (Prod.ext h (beq_iff_eq.1 hb)))
  · refine .inr (σ.injective (Prod.ext (h.trans (arc_mate σ i).symm) ?_))
    rw [dir_mate]
    revert hb
    cases (σ l).2 <;> cases (σ i).2 <;> simp

end mate

variable (A : L.DescendingArcs c r m)

/-- With the roles of two ends exchanged the one below changes. -/
private theorem legBelow_swap (σ : Fin n ≃ Fin m × Bool) {i l : Fin n} (h : i ≠ l) :
    A.legBelow σ l i = !A.legBelow σ i l := by
  simp only [legBelow, legTable]
  by_cases ha : (σ i).1 = (σ l).1
  · have hd : (σ l).2 = !(σ i).2 := by
      rcases eq_or_eq_mate σ i ha.symm with e | e
      · exact absurd e.symm h
      · rw [e, dir_mate]
    simp only [ha, hd, lt_self_iff_false, decide_false, Bool.false_or, decide_true, Bool.true_and]
    cases decide (A.dir (σ l).1 = 1) <;> cases (σ i).2 <;> rfl
  · rcases lt_or_gt_of_ne ha with g | g
    · simp [g, g.not_gt, g.ne, g.ne']
    · simp [g, g.not_gt, g.ne, g.ne']

/-- Ends on different arcs: the leg of the earlier arc is below. -/
private theorem legBelow_of_ne (σ : Fin n ≃ Fin m × Bool) {i l : Fin n}
    (h : (σ i).1 ≠ (σ l).1) : A.legBelow σ i l = decide ((σ i).1 < (σ l).1) := by
  simp [legBelow, legTable, h]

/-- Ends on one arc. -/
private theorem legBelow_of_eq (σ : Fin n ≃ Fin m × Bool) {i l : Fin n}
    (h : (σ i).1 = (σ l).1) :
    A.legBelow σ i l = (decide (A.dir (σ l).1 = 1) == (σ l).2) := by
  simp [legBelow, legTable, h]

/-- The arcs in another order and read in other directions, when still descending. -/
@[simps]
private def rearrange (π : Equiv.Perm (Fin m)) (d : Fin m → ℝ) (hd : ∀ j, d j = 1 ∨ d j = -1)
    (hlater : ∀ j j', ∀ s ∈ Icc (A.lo (π j)) (A.hi (π j)),
      ∀ u ∈ Icc (A.lo (π j')) (A.hi (π j')), (j < j' ∨ j = j' ∧ d j * s < d j * u) →
        L.shadow (A.comp (π j)) s = L.shadow (A.comp (π j')) u →
        L.curve (A.comp (π j)) s 2 < L.curve (A.comp (π j')) u 2)
    (hsteady : ∀ j, ∀ s ∈ Icc (A.lo (π j)) (A.hi (π j)), deriv (L.shadow (A.comp (π j))) s ≠ 0 ∨
      0 < d j * deriv (fun t => L.curve (A.comp (π j)) t 2) s) :
    L.DescendingArcs c r m where
  comp j := A.comp (π j)
  lo j := A.lo (π j)
  hi j := A.hi (π j)
  dir := d
  dir_eq := hd
  radius_pos := A.radius_pos
  lo_lt j := A.lo_lt (π j)
  hi_lt j := A.hi_lt (π j)
  cover i s hs := by
    obtain ⟨j, hj, hk⟩ := A.cover i s hs
    exact ⟨π.symm j, by simpa using hj, by simpa using hk⟩
  inj j j' s hs u hu h := (A.inj _ _ s hs u hu h).imp_left fun e => π.injective e
  mem_open j := A.mem_open (π j)
  sqDist_lo j := A.sqDist_lo (π j)
  sqDist_hi j := A.sqDist_hi (π j)
  speed_lo j := A.speed_lo (π j)
  speed_hi j := A.speed_hi (π j)
  rim_injective j j' s hs u hu h :=
    (A.rim_injective _ _ s hs u hu h).imp_left fun e => π.injective e
  later_higher := hlater
  steady := hsteady

variable {key : Fin n → ℕ} {μ : Fin m → ℕ} {k : ℕ} {σ : Fin n ≃ Fin m × Bool}

/-- A slot key by levels unlinks the arcs if it does so in the shared level. -/
private theorem isUnlinked_of_key {K : Fin n → ℕ ×ₗ Fin n} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i l, p i ≤ p l ↔ K i ≤ K l) (hfst : ∀ i, (ofLex (K i)).1 = key i)
    (hμ : ∀ i, key i = μ (σ i).1)
    (h : ∀ i l, key i = key l → l ≠ i → l ≠ mate σ i →
      ((K i ≤ K l ∧ K l ≤ K (mate σ i) ∨ K (mate σ i) ≤ K l ∧ K l ≤ K i) ↔
        (K i ≤ K (mate σ l) ∧ K (mate σ l) ≤ K (mate σ i) ∨
          K (mate σ i) ≤ K (mate σ l) ∧ K (mate σ l) ≤ K i))) :
    IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ) := fun j j' hne => by
  simp only [mem_uIcc, Nat.cast_le, Fin.val_fin_le, hp]
  have ei : σ.symm (j, true) = mate σ (σ.symm (j, false)) := by simp [mate]
  have el : σ.symm (j', true) = mate σ (σ.symm (j', false)) := by simp [mate]
  rw [ei, el]
  set i := σ.symm (j, false) with hi
  set l := σ.symm (j', false) with hl
  have harc : (σ l).1 ≠ (σ i).1 := by simpa [hi, hl] using hne.symm
  by_cases hk : key i = key l
  · exact h i l hk (fun e => harc (by rw [e])) fun e => harc (by rw [e, arc_mate])
  · have hm : key (mate σ i) = key i := by rw [hμ, hμ, arc_mate]
    have hm' : key (mate σ l) = key l := by rw [hμ, hμ, arc_mate]
    have hlt : ∀ a b, K a ≤ K b → key a ≤ key b := fun a b g => by
      rcases Prod.Lex.le_iff.1 g with g | g
      · rw [← hfst a, ← hfst b]; exact g.le
      · rw [← hfst a, ← hfst b]; exact g.1.le
    have no : ∀ a, key a = key l →
        ¬ (K i ≤ K a ∧ K a ≤ K (mate σ i) ∨ K (mate σ i) ≤ K a ∧ K a ≤ K i) := fun a ha g => by
      rcases g with g | g
      · exact hk (le_antisymm (ha ▸ hlt _ _ g.1) (hm ▸ ha ▸ hlt _ _ g.2))
      · exact hk (le_antisymm (hm ▸ ha ▸ hlt _ _ g.1) (ha ▸ hlt _ _ g.2))
    exact iff_of_false (no l rfl) (no _ hm')

/-- Outside the shared level the ends at one level are the two of one arc. -/
private theorem eq_or_eq_mate_of_key (hμ : ∀ i, key i = μ (σ i).1)
    (hlt : ∀ i j, i < j → μ i < μ j ∨ μ i = k ∧ μ j = k) {i l : Fin n} (hi : key i ≠ k)
    (h : key l = key i) : l = i ∨ l = mate σ i := by
  refine eq_or_eq_mate σ i ?_
  rw [hμ, hμ] at h
  rw [hμ] at hi
  rcases lt_trichotomy (σ l).1 (σ i).1 with g | g | g
  · rcases hlt _ _ g with e | e <;> [exact absurd h e.ne; exact absurd e.2 hi]
  · exact g
  · rcases hlt _ _ g with e | e <;> [exact absurd h.symm e.ne; exact absurd e.1 hi]

/-- Ends at different levels: the lower is below. -/
private theorem legBelow_of_key (hμ : ∀ i, key i = μ (σ i).1)
    (hlt : ∀ i j, i < j → μ i < μ j ∨ μ i = k ∧ μ j = k) {i l : Fin n} (h : key i ≠ key l) :
    A.legBelow σ i l = decide (key i < key l) := by
  rw [hμ, hμ] at h ⊢
  rw [legBelow_of_ne A σ fun e => h (congrArg μ e)]
  refine decide_eq_decide.2 ⟨fun g => (hlt _ _ g).resolve_right fun e => h (e.1.trans e.2.symm),
    fun g => lt_of_le_of_ne (not_lt.1 fun g' => ?_) fun e => h (congrArg μ e)⟩
  rcases hlt _ _ g' with e | e
  · exact e.not_gt g
  · exact h (e.2.trans e.1.symm)

open VirtualTangleDiagram in
/-- **The two sides of a saddle in levels.** If the ends have levels, each arc lies in one, its
arcs follow them and but for two in the level `k` are alone there, where the one family joins
ends on the same side and keeps the two arcs apart and the other joins ends of opposite sides by
arcs without self-crossings, and the sides do not alternate round the rim, then the codes have
presentations that differ as by a saddle. -/
theorem havePresentations_of_saddle {μ : Fin m → ℕ} {μ' : Fin m' → ℕ} {key : Fin n → ℕ} {k : ℕ}
    (A : L.DescendingArcs c r m) (A' : L'.DescendingArcs c r m') (hL : L.IsGeneric)
    (hL' : L'.IsGeneric) {T T' : VirtualTangleDiagram n}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {point' : Fin T'.numCrossings → ℝ × ℝ} {ends' : Fin T'.numCrossings → Fin 4 → PictureEnd}
    {e e' : Fin n → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {circle' : Fin T'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle)
    (hT' : L'.IsTangleIn c r T' point' ends' e' circle')
    (σ : Fin n ≃ Fin m × Bool) (σ' : Fin n ≃ Fin m' × Bool)
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i = (L'.curve (A'.comp (σ' i).1) (A'.endParam (σ' i)), (σ' i).2))
    (hdir : ∀ i, (σ i).2 = (σ' i).2)
    (hμ : ∀ i, key i = μ (σ i).1) (hμ' : ∀ i, key i = μ' (σ' i).1)
    (hlt : ∀ i j, i < j → μ i < μ j ∨ μ i = k ∧ μ j = k)
    (hlt' : ∀ i j, i < j → μ' i < μ' j ∨ μ' i = k ∧ μ' j = k)
    (hcard : (Finset.univ.filter fun j => μ j = k).card = 2)
    (hsep : ∀ j j', μ j = k → μ j' = k → j ≠ j' → ∀ s ∈ Icc (A.lo j) (A.hi j),
      ∀ u ∈ Icc (A.lo j') (A.hi j'), L.shadow (A.comp j) s ≠ L.shadow (A.comp j') u)
    (hinj' : ∀ j, μ' j = k → InjOn (L'.shadow (A'.comp j)) (Icc (A'.lo j) (A'.hi j)) ∧
      ∀ s ∈ Icc (A'.lo j) (A'.hi j), deriv (L'.shadow (A'.comp j)) s ≠ 0)
    (side : Fin n → Bool)
    (hside : ∀ i l, key i = k → key l = k → (side i = side l ↔ (σ l).1 = (σ i).1))
    (hside' : ∀ i l, key i = k → (σ' l).1 = (σ' i).1 → l ≠ i → side l ≠ side i)
    (hcirc : ∀ ι : Fin 4 → Fin n, StrictMono ι → (∀ x, key (ι x) = k) →
      ¬ (side (ι 0) ≠ side (ι 1) ∧ side (ι 1) ≠ side (ι 2) ∧ side (ι 2) ≠ side (ι 3))) :
    HavePresentations AreSaddleJoined T T' := by
  classical
  -- the four ends at the level of the saddle
  set S := Finset.univ.filter fun i => key i = k with hS
  have hmem : ∀ {i}, i ∈ S ↔ key i = k := by simp [hS]
  have hcardS : S.card = 4 := by
    have : S = ((Finset.univ.filter fun j => μ j = k) ×ˢ (Finset.univ : Finset Bool)).image
        σ.symm := by
      ext i
      simp [hS, hμ, Equiv.symm_apply_eq]
    rw [this, Finset.card_image_of_injective _ σ.symm.injective, Finset.card_product, hcard]
    rfl
  set ι := S.orderIsoOfFin hcardS with hι
  have hιk : ∀ x, key (ι x : Fin n) = k := fun x => hmem.1 (ι x).2
  have hkm : ∀ {i}, key i = k → key (mate σ i) = k := fun {i} h => by
    rw [hμ, arc_mate, ← hμ, h]
  have hkm' : ∀ {i}, key i = k → key (mate σ' i) = k := fun {i} h => by
    rw [hμ', arc_mate, ← hμ', h]
  set s : Fin 4 → Bool := fun x => side (ι x) with hs
  set β : Fin 4 → Fin 4 := fun x => ι.symm ⟨mate σ' (ι x), hmem.2 (hkm' (hιk x))⟩ with hβ
  have hβι : ∀ x, (ι (β x) : Fin n) = mate σ' (ι x) := fun x => by simp [hβ]
  have hneq : ∀ {x y}, (ι x : Fin n) = ι y → x = y := fun h => ι.injective (Subtype.ext h)
  have hββ : ∀ x, β (β x) = x := fun x => hneq (by rw [hβι, hβι, mate_mate])
  have hβs : ∀ x, s (β x) ≠ s x := fun x => by
    simp only [hs, hβι]
    exact hside' _ _ (hιk x) (arc_mate σ' _) (mate_ne σ' _)
  obtain ⟨q, -, hq⟩ := exists_fourSlots s β hββ hβs
    (hcirc (fun x => ι x) (fun x y h => ι.strictMono h) hιk)
  simp only [fourSlots, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨hqinj, hqA⟩, hqB⟩, x₀, hM⟩ := hq
  -- the slots
  let Q : Fin n → Fin n := fun i =>
    if h : key i = k then ι (q (ι.symm ⟨i, hmem.2 h⟩)) else i
  have hQι : ∀ x, Q (ι x) = ι (q x) := fun x => by simp [Q, hιk x]
  have hsurjι : ∀ i, key i = k → ∃ x, (ι x : Fin n) = i := fun i h =>
    ⟨ι.symm ⟨i, hmem.2 h⟩, by simp⟩
  let K : Fin n → ℕ ×ₗ Fin n := fun i => toLex (key i, Q i)
  have hKinj : Injective K := fun i l h => by
    obtain ⟨hkey, hQ⟩ := Prod.ext_iff.1 (toLex.injective h)
    by_cases hi : key i = k
    · obtain ⟨x, rfl⟩ := hsurjι i hi
      obtain ⟨y, rfl⟩ := hsurjι l (hkey.symm.trans hi)
      rw [hQι, hQι] at hQ
      rw [hqinj x y (hneq hQ)]
    · have hl : key l ≠ k := fun g => hi (hkey.trans g)
      simpa [Q, hi, hl] using hQ
  set p : Equiv.Perm (Fin n) := (Tuple.sort K).symm with hp
  have hpK : ∀ i l, p i ≤ p l ↔ K i ≤ K l := fun i l => by
    have hmono : StrictMono (K ∘ Tuple.sort K) :=
      (Tuple.monotone_sort K).strictMono_of_injective (hKinj.comp (Tuple.sort K).injective)
    have := hmono.le_iff_le (a := p i) (b := p l)
    simpa [hp] using this.symm
  have hKι : ∀ x y, K (ι x) ≤ K (ι y) ↔ q x ≤ q y := fun x y => by
    simp [K, Prod.Lex.le_iff, hιk, hQι]
  -- one arc of the second family turned, or the pair of the first exchanged
  set M : Fin n := (ι x₀ : Fin n) with hMdef
  have hMk : key M = k := hιk x₀
  set M₁ := mate σ M with hM₁
  set N := mate σ' M with hN
  have hM₁side : side M₁ = side M :=
    ((hside M M₁ hMk (hkm hMk)).2 (arc_mate σ M)).symm
  have hNside : side N ≠ side M := hside' _ _ hMk (arc_mate σ' M) (mate_ne σ' M)
  have hNN : (σ' M₁).1 ≠ (σ' M).1 := fun g => by
    rcases eq_or_eq_mate σ' M g with g | g
    · exact mate_ne σ M g
    · exact hNside (by rw [hN, ← g, hM₁side])
  set X := decide ((σ' M).1 < (σ' M₁).1) with hX
  have hNk : key N = k := hkm' hMk
  set jM := (σ M).1 with hjM
  set jo := (σ N).1 with hjo
  have hjne : jo ≠ jM := fun g => hNside ((hside M N hMk hNk).2 g).symm
  set π : Equiv.Perm (Fin m) := if decide (jM < jo) = X then 1 else Equiv.swap jM jo with hπdef
  have hπμ : ∀ j, μ (π j) = μ j := fun j => by
    rw [hπdef]
    split_ifs
    · rfl
    · rcases eq_or_ne j jM with rfl | h₁
      · rw [Equiv.swap_apply_left, hjM, hjo, ← hμ, ← hμ, hMk, hNk]
      · rcases eq_or_ne j jo with rfl | h₂
        · rw [Equiv.swap_apply_right, hjM, hjo, ← hμ, ← hμ, hMk, hNk]
        · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hπ : ∀ j j', j < j' → π j < π j' ∨ μ (π j) = k ∧ μ (π j') = k ∧ π j ≠ π j' :=
      fun j j' g => by
    rcases hlt j j' g with e | e
    · refine .inl ((lt_trichotomy (π j) (π j')).resolve_right ?_)
      rintro (f | f)
      · exact e.ne (by rw [← hπμ j, ← hπμ j', f])
      · rcases hlt _ _ f with f | f
        · rw [hπμ, hπμ] at f; exact f.not_gt e
        · rw [hπμ, hπμ] at f; exact e.ne (f.2.trans f.1.symm)
    · exact .inr ⟨(hπμ j).trans e.1, (hπμ j').trans e.2, π.injective.ne g.ne⟩
  let A₂ := A.rearrange π (fun j => A.dir (π j)) (fun j => A.dir_eq (π j))
    (fun j j' t ht u hu hord hsh => by
      rcases hord with g | ⟨rfl, g⟩
      · rcases hπ j j' g with f | ⟨f₁, f₂, f₃⟩
        · exact A.later_higher _ _ t ht u hu (.inl f) hsh
        · exact absurd hsh (hsep _ _ f₁ f₂ f₃ t ht u hu)
      · exact A.later_higher _ _ t ht u hu (.inr ⟨rfl, g⟩) hsh)
    fun j => A.steady (π j)
  set σ₂ : Fin n ≃ Fin m × Bool := σ.trans (π.symm.prodCongr (Equiv.refl Bool)) with hσ₂def
  have hσ₂ : ∀ i, e i = (L.curve (A₂.comp (σ₂ i).1) (A₂.endParam (σ₂ i)), (σ₂ i).2) := fun i => by
    rw [hσ i]
    simp [A₂, σ₂, endParam]
  have hμ₂ : ∀ i, key i = μ (σ₂ i).1 := fun i => by
    rw [hμ i, ← hπμ (σ₂ i).1]
    simp [σ₂]
  set jM' := (σ' M).1 with hjM'
  have hjM'k : μ' jM' = k := by rw [hjM', ← hμ', hMk]
  set d : Fin m' → ℝ := update A'.dir jM' (if X = (σ' N).2 then 1 else -1) with hd
  let A'₂ := A'.rearrange 1 d (fun j => by
      simp only [hd, update_apply]; split_ifs <;> first | exact A'.dir_eq j | simp)
    (fun j j' t ht u hu hord hsh => by
      simp only [Equiv.Perm.one_apply] at ht hu hsh ⊢
      rcases hord with g | ⟨rfl, g⟩
      · exact A'.later_higher j j' t ht u hu (.inl g) hsh
      · rcases eq_or_ne j jM' with rfl | hj
        · rw [(hinj' _ hjM'k).1 ht hu hsh] at g
          exact absurd g (lt_irrefl _)
        · exact A'.later_higher j j t ht u hu (.inr ⟨rfl, by simpa [hd, hj] using g⟩) hsh)
    fun j t ht => by
      simp only [Equiv.Perm.one_apply] at ht ⊢
      rcases eq_or_ne j jM' with rfl | hj
      · exact .inl ((hinj' _ hjM'k).2 t ht)
      · simpa [hd, hj] using A'.steady j t ht
  have hσ'₂ : ∀ i, e' i = (L'.curve (A'₂.comp (σ' i).1) (A'₂.endParam (σ' i)), (σ' i).2) :=
    fun i => by
      rw [hσ' i]
      simp [A'₂, endParam]
  -- the ends on the other side of `M`
  have hXA : ∀ y, key y = k → side y ≠ side M → A₂.legBelow σ₂ M y = X := fun y hy hys => by
    have hyo : (σ y).1 = jo :=
      (hside N y hNk hy).1 (by
        revert hys hNside
        cases side y <;> cases side N <;> cases side M <;> simp)
    have hne : (σ₂ M).1 ≠ (σ₂ y).1 := fun g => by
      simp [σ₂, hyo, ← hjM, hjne.symm] at g
    rw [legBelow_of_ne A₂ σ₂ hne]
    simp only [σ₂, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, hyo, ← hjM, hπdef]
    by_cases g : decide (jM < jo) = X
    · rw [if_pos g, ← g]
      exact decide_eq_decide.2 Iff.rfl
    · rw [if_neg g]
      simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      revert g
      rcases lt_or_gt_of_ne hjne with f | f <;> cases X <;> simp [f, f.not_gt]
  have hXB : ∀ y, key y = k → side y ≠ side M → A'₂.legBelow σ' M y = X := fun y hy hys => by
    by_cases g : (σ' y).1 = (σ' M).1
    · have hyN : y = N := (eq_or_eq_mate σ' M g).resolve_left fun e => hys (by rw [e])
      rw [legBelow_of_eq A'₂ σ' g.symm, hyN]
      have hdy : A'₂.dir (σ' N).1 = if X = (σ' N).2 then 1 else -1 := by
        simp [A'₂, hd, hjM', hN, arc_mate]
      rw [hdy]
      by_cases f : X = (σ' N).2
      · simp [f]
      · revert f
        cases X <;> cases (σ' N).2 <;> norm_num
    · rw [legBelow_of_ne A'₂ σ' (Ne.symm g)]
      have : (σ' y).1 = (σ' M₁).1 := by
        by_contra f
        -- the arc of `y` would be a third at this level
        have hz : (σ y).1 = (σ N).1 := (hside N y hNk hy).1 (by
          revert hys hNside
          cases side y <;> cases side N <;> cases side M <;> simp)
        rcases eq_or_eq_mate σ N hz with e | e
        · exact g (by rw [e, hN, arc_mate])
        · have hm₁ : mate σ' M₁ ≠ N := fun h' => mate_ne σ M (by
            rw [← hM₁, ← mate_mate σ' M₁, h', hN, mate_mate])
          have hmk : key (mate σ' M₁) = k := hkm' (hkm hMk)
          have hms : side (mate σ' M₁) ≠ side M := fun h' =>
            hside' _ _ (hkm hMk) (arc_mate σ' M₁) (mate_ne σ' M₁) (h'.trans hM₁side.symm)
          rcases eq_or_eq_mate σ N ((hside N _ hNk hmk).1 (by
            revert hms hNside
            cases side (mate σ' M₁) <;> cases side N <;> cases side M <;> simp)) with h' | h'
          · exact hm₁ h'
          · exact f (by rw [e, ← h', arc_mate])
      rw [this]
  have hbelow : ∀ i l, i ≠ l → (p i < p l ↔ l < i) →
      A₂.legBelow σ₂ i l = A'₂.legBelow σ' i l := fun i l hil hord => by
    by_cases hkey : key i = key l
    · by_cases hi : key i = k
      · obtain ⟨x, rfl⟩ := hsurjι i hi
        obtain ⟨y, rfl⟩ := hsurjι l (hkey.symm.trans hi)
        have hxy : x ≠ y := fun g => hil (by rw [g])
        rw [← not_le, hpK, hKι, not_le, Subtype.coe_lt_coe, ι.lt_iff_lt] at hord
        rcases lt_or_gt_of_ne hxy with g | g
        · have hq' : q y < q x := lt_of_le_of_ne (not_lt.1 fun f => g.asymm (hord.1 f))
            fun f => hxy (hqinj _ _ f).symm
          rcases hM x y g hq' with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
          · rw [hXA _ (hιk y) hy, hXB _ (hιk y) hy]
          · rw [legBelow_swap A₂ σ₂ hil.symm, legBelow_swap A'₂ σ' hil.symm,
              hXA _ (hιk x) hx, hXB _ (hιk x) hx]
        · rcases hM y x g (hord.2 g) with ⟨rfl, hx⟩ | ⟨rfl, hy⟩
          · rw [legBelow_swap A₂ σ₂ hil.symm, legBelow_swap A'₂ σ' hil.symm,
              hXA _ (hιk x) hx, hXB _ (hιk x) hx]
          · rw [hXA _ (hιk y) hy, hXB _ (hιk y) hy]
      · have hQ : p i < p l ↔ i < l := by
          rw [← not_le, hpK, ← not_le]
          simp [K, Prod.Lex.le_iff, hkey, Q, hkey ▸ hi]
        rcases lt_or_gt_of_ne hil with g | g
        · exact absurd (hord.1 (hQ.2 g)) g.asymm
        · exact absurd (hQ.1 (hord.2 g)) g.asymm
    · rw [legBelow_of_key A₂ hμ₂ hlt hkey, legBelow_of_key A'₂ hμ' hlt' hkey]
  -- both pairings are unlinked
  have hlink : IsUnlinked fun x => ((p (σ₂.symm x) : ℕ) : ℝ) := by
    refine isUnlinked_of_key hpK (fun i => rfl) hμ₂ fun i l hkey hne hne' => ?_
    by_cases hi : key i = k
    · obtain ⟨x, rfl⟩ := hsurjι i hi
      obtain ⟨y, rfl⟩ := hsurjι l (hkey.symm.trans hi)
      have hmate : ∀ i, mate σ₂ i = mate σ i := fun i => by simp [mate, σ₂]
      rw [hmate] at hne' ⊢
      obtain ⟨x', hx'⟩ := hsurjι _ (hkm (hιk x))
      obtain ⟨y', hy'⟩ := hsurjι _ (hkm (hιk y))
      rw [hmate, ← hx', ← hy']
      simp only [hKι]
      have := hqA x x' y y' (fun g => mate_ne σ _ (by rw [← hx', g]))
        (((hside _ _ (hιk x) (hιk x')).2 (by rw [hx', arc_mate])).symm)
        (fun g => by
          rcases eq_or_eq_mate σ _ ((hside _ _ (hιk x) (hιk y)).1 g.symm) with f | f
          exacts [hne f, hne' f])
        (fun g => mate_ne σ _ (by rw [← hy', g]))
        (((hside _ _ (hιk y) (hιk y')).2 (by rw [hy', arc_mate])).symm)
      simpa [between] using Bool.eq_iff_iff.1 this
    · rcases eq_or_eq_mate_of_key hμ₂ hlt hi hkey.symm with g | g
      exacts [absurd g hne, absurd g hne']
  have hlink' : IsUnlinked fun x => ((p (σ'.symm x) : ℕ) : ℝ) := by
    refine isUnlinked_of_key hpK (fun i => rfl) hμ' fun i l hkey hne hne' => ?_
    by_cases hi : key i = k
    · obtain ⟨x, rfl⟩ := hsurjι i hi
      obtain ⟨y, rfl⟩ := hsurjι l (hkey.symm.trans hi)
      rw [← hβι, ← hβι]
      simp only [hKι]
      have := hqB x y (fun g => hne (by rw [g])) (fun g => hne' (by rw [g, hβι]))
      simpa [between] using Bool.eq_iff_iff.1 this
    · rcases eq_or_eq_mate_of_key hμ' hlt' hi hkey.symm with g | g
      exacts [absurd g hne, absurd g hne']
  obtain ⟨D₀, D₀', D, D', Bs, hD₀, hD₀', hc₀, hc₀', hf₀, hf₀', hin, hedge, hedge', hBs, hchain,
    hchain', hmoves, hmoves'⟩ := A₂.exists_crossingless_pair A'₂ hL hL' hT hT' σ₂ σ' hσ₂ hσ'₂
      (fun i => by simpa [σ₂] using hdir i) p hlink hlink' hbelow
  have hE : ∀ {m : ℕ} {σ : Fin n ≃ Fin m × Bool} {D : VirtualTangleDiagram n},
      (∀ j, D.edge (Sum.inr (p (σ.symm (j, false)))) = Sum.inr (p (σ.symm (j, true)))) →
      ∀ i, D.edge (Sum.inr (p i)) = Sum.inr (p (mate σ i)) := fun {m σ D} h i => by
    obtain ⟨⟨j, b⟩, rfl⟩ := σ.symm.surjective i
    cases b
    · simpa [mate] using h j
    · rw [show mate σ (σ.symm (j, true)) = σ.symm (j, false) by simp [mate], ← h j, D.edge_edge]
  have hmate : ∀ i, mate σ₂ i = mate σ i := fun i => by simp [mate, σ₂]
  refine ⟨D₀, D₀', D, D', Bs, hD₀, hD₀', hc₀, hc₀', hin, ⟨hf₀, hf₀', p M, p M₁, p N,
    p (mate σ N), p.injective.ne (mate_ne σ' M),
    p.injective.ne fun g => hNside (by rw [g, hM₁side]),
    ?_, ?_, ?_, ?_, fun x h₀ h₁ h₂ h₃ => ?_⟩, hBs, hchain, hchain', hmoves, hmoves'⟩
  · rw [hE hedge, hmate]
  · rw [hE hedge, hmate]
  · exact hE hedge' M
  · rw [hE hedge']
    congr 2
    -- the fourth end
    have hk₄ : key (mate σ' M₁) = k := hkm' (hkm hMk)
    have hs₄ : side (mate σ' M₁) ≠ side M := fun g =>
      hside' _ _ (hkm hMk) (arc_mate σ' M₁) (mate_ne σ' M₁) (g.trans hM₁side.symm)
    refine (eq_or_eq_mate σ N ((hside N _ hNk hk₄).1 ?_)).resolve_left fun g =>
      mate_ne σ M (by rw [← hM₁, ← mate_mate σ' M₁, g, hN, mate_mate])
    revert hs₄ hNside
    cases side (mate σ' M₁) <;> cases side N <;> cases side M <;> simp
  · obtain ⟨i, rfl⟩ := p.surjective x
    refine ⟨p (mate σ i), by rw [hE hedge, hmate], ?_⟩
    rw [hE hedge']
    congr 2
    have hik : key i ≠ k := fun g => by
      have h' : side i = side M ∨ side i = side N := by
        revert hNside
        cases side i <;> cases side N <;> cases side M <;> simp
      rcases h' with f | f
      · rcases eq_or_eq_mate σ M ((hside M i hMk g).1 f.symm) with e | e
        exacts [h₀ (by rw [e]), h₁ (by rw [e])]
      · rcases eq_or_eq_mate σ N ((hside N i hNk g).1 f.symm) with e | e
        exacts [h₂ (by rw [e]), h₃ (by rw [e])]
    exact (eq_or_eq_mate_of_key hμ hlt hik (by rw [hμ', arc_mate, ← hμ'])).resolve_left
      (mate_ne σ' i)

end Link.DescendingArcs

end Canon

end
