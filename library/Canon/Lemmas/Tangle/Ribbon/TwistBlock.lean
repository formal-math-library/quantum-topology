import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# Blocks of curls in the presented ribbon category

A mark of multiplicity `n` on a strand of a tangle diagram is read as the block
`TangleB.twistSlabs n s L R` of `|n|` curls on that strand, between the passive strands `L` and
`R`. In the presented ribbon category such a block is the `n`-th power of the twist of the
strand (`TangleB.RibbonCat.ofWord_twistSlabs_eq`), and therefore:

* a block of curls commutes with every slab and with every block of curls on other strands
  (`ofWord_twist_left`, `ofWord_twist_right`, `ofWord_twist_twist`);
* it passes a crossing along either of its strands (`ofWord_twist_cross_fst`,
  `ofWord_twist_cross_snd`);
* on one leg of a cap or of a cup it is the same block on the other leg (`ofWord_twist_cap`,
  `ofWord_cup_twist`);
* two blocks on the same strand add up (`ofWord_twist_add`).

All statements are equalities of morphisms `TangleB.RibbonCat.ofWord` of words of slabs.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-! ### Words between passive strands -/

/-- A one-slab word without passive strands is its generator. -/
theorem ofWord_singleton_nil (g : Gen sig) (h : IsPath g.dom [⟨[], g, []⟩] g.cod) :
    ofWord [⟨[], g, []⟩] h = proj.map (genHom g) :=
  congrArg proj.map (homMk_congr (by simp [Word.gen]))

/-- Passive strands on the left of a word are a whiskering of its morphism. -/
theorem ofWord_map_addLeft {v w : List Bool} {W : List (Slab sig)} (L : List Bool)
    (h : IsPath v W w) (h' : IsPath (L ++ v) (W.map (Slab.addLeft L)) (L ++ w)) :
    ofWord _ h' = ofList L ◁ ofWord W h := rfl

/-- Passive strands on the right of a word are a whiskering of its morphism. -/
theorem ofWord_map_addRight {v w : List Bool} {W : List (Slab sig)} (R : List Bool)
    (h : IsPath v W w) (h' : IsPath (v ++ R) (W.map (Slab.addRight R)) (w ++ R)) :
    ofWord _ h' = ofWord W h ▷ ofList R := rfl

/-- The window principle for a whole word: two words between the passive strands `L` and `R`
have the same morphism when the words without the passive strands do. -/
theorem ofWord_eq_of_map {v w : List Bool} {W W' x x' : List (Slab sig)} (L R : List Bool)
    (h : IsPath v W w) (h' : IsPath v W' w)
    (e : W = x.map (Slab.addLeft L ∘ Slab.addRight R))
    (e' : W' = x'.map (Slab.addLeft L ∘ Slab.addRight R))
    (hx : ∀ (l l' : List Bool) (h : IsPath l x l') (h' : IsPath l x' l'),
      ofWord x h = ofWord x' h') : ofWord W h = ofWord W' h' := by
  subst e e'
  have e1 : ∀ y : List (Slab sig), y.map (Slab.addLeft L ∘ Slab.addRight R) =
      [] ++ (y.map (Slab.addLeft L ∘ Slab.addRight R) ++ []) := fun y => by simp
  exact (ofWord_congr (e1 x) h (e1 x ▸ h)).trans
    ((ofWord_eq_of_window (wb := []) (wt := []) (e1 x ▸ h) (e1 x' ▸ h') hx).trans
      (ofWord_congr (e1 x').symm _ h'))

/-! ### Words of curls are paths -/

/-- The three slabs of a curl are a path only from the sign word `L ++ s :: R` to itself. -/
theorem isPath_curlSlabs_iff {p s : Bool} {L R v w : List Bool} :
    IsPath v (curlSlabs p s L R) w ↔ v = L ++ s :: R ∧ w = L ++ s :: R := by
  simp [curlSlabs, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, eq_comm]

/-- A block of curls is a path only from a sign word to itself, and, unless the block is
empty, only from the sign word `L ++ s :: R`. -/
theorem isPath_twistSlabs_iff {n : ℤ} {s : Bool} {L R v w : List Bool} :
    IsPath v (twistSlabs n s L R) w ↔ v = w ∧ (n ≠ 0 → v = L ++ s :: R) := by
  unfold twistSlabs
  rw [← Int.natAbs_ne_zero]
  induction n.natAbs generalizing v with
  | zero => simp [IsPath]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, isPath_append_iff]
    simp only [isPath_curlSlabs_iff, ih]
    constructor
    · rintro ⟨Y, ⟨rfl, rfl⟩, rfl, -⟩
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨rfl, h⟩
      have := h (Nat.succ_ne_zero k)
      exact ⟨_, ⟨this, rfl⟩, this.symm, fun _ => rfl⟩

/-- Passive strands on the left of a curl. -/
theorem curlSlabs_map_addLeft (p s : Bool) (L L' R' : List Bool) :
    (curlSlabs p s L' R').map (Slab.addLeft L) = curlSlabs p s (L ++ L') R' := by
  simp [curlSlabs, Slab.addLeft]

/-- Passive strands on the right of a curl. -/
theorem curlSlabs_map_addRight (p s : Bool) (R L' R' : List Bool) :
    (curlSlabs p s L' R').map (Slab.addRight R) = curlSlabs p s L' (R' ++ R) := by
  simp [curlSlabs, Slab.addRight]

/-- Passive strands on the left of a block of curls. -/
theorem twistSlabs_map_addLeft (n : ℤ) (s : Bool) (L L' R' : List Bool) :
    (twistSlabs n s L' R').map (Slab.addLeft L) = twistSlabs n s (L ++ L') R' := by
  unfold twistSlabs
  induction n.natAbs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, ih, curlSlabs_map_addLeft,
      List.replicate_succ, List.flatten_cons]

/-- Passive strands on the right of a block of curls. -/
theorem twistSlabs_map_addRight (n : ℤ) (s : Bool) (R L' R' : List Bool) :
    (twistSlabs n s L' R').map (Slab.addRight R) = twistSlabs n s L' (R' ++ R) := by
  unfold twistSlabs
  induction n.natAbs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, ih, curlSlabs_map_addRight,
      List.replicate_succ, List.flatten_cons]

/-- Passive strands around a block of curls. -/
theorem twistSlabs_map (n : ℤ) (s : Bool) (L R L' R' : List Bool) :
    (twistSlabs n s L' R').map (Slab.addLeft L ∘ Slab.addRight R) =
      twistSlabs n s (L ++ L') (R' ++ R) := by
  rw [← List.map_map, twistSlabs_map_addRight, twistSlabs_map_addLeft]

/-- A block of `n ≥ 0` curls consists of `n` positive curls. -/
theorem twistSlabs_natCast (n : ℕ) (s : Bool) (L R : List Bool) :
    twistSlabs n s L R = (List.replicate n (curlSlabs true s L R)).flatten := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  · have : decide ((0 : ℤ) < (n : ℤ)) = true := decide_eq_true (by exact_mod_cast hn)
    rw [twistSlabs, this, Int.natAbs_natCast]

/-- A block of `-n ≤ 0` curls consists of `n` negative curls. -/
theorem twistSlabs_neg_natCast (n : ℕ) (s : Bool) (L R : List Bool) :
    twistSlabs (-n) s L R = (List.replicate n (curlSlabs false s L R)).flatten := by
  have : decide ((0 : ℤ) < -(n : ℤ)) = false := decide_eq_false (by omega)
  rw [twistSlabs, this, Int.natAbs_neg, Int.natAbs_natCast]

/-! ### The morphism of a block of curls -/

/-- The twist of a strand, as an element of the group of automorphisms of the one-letter word;
the product of this group is the composition in the order of functions. -/
def twistAut (s : Bool) : Aut (pt s) := twistPt s

/-- The twist of a strand is the positive curl to its right. -/
theorem twistAut_hom (s : Bool) : (twistAut s).hom = curlR true s := rfl

/-- The word of one curl is the curl. -/
theorem ofWord_curlSlabs (p s : Bool) (h : IsPath [s] (curlSlabs p s [] []) [s]) :
    (ofWord (curlSlabs p s [] []) h : pt s ⟶ pt s) = curlR p s := by
  exact congrArg proj.map (homMk_congr (by
    simp [curlSlabs, Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen,
      Slab.addLeft, Slab.addRight, Diag.pt]))

private theorem ofWord_replicate (p s : Bool) (a : Aut (pt s)) (ha : a.hom = curlR p s) (k : ℕ)
    (h : IsPath [s] (List.replicate k (curlSlabs p s [] [])).flatten [s]) :
    (ofWord _ h : pt s ⟶ pt s) = (a ^ k).hom := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : IsPath [s] (curlSlabs p s [] []) [s] := isPath_curlSlabs p s [] []
    have h2 : IsPath [s] (List.replicate k (curlSlabs p s [] [])).flatten [s] :=
      isPath_replicate_curlSlabs p s [] [] k
    rw [pow_succ]
    exact (ofWord_append h1 h2).trans (by rw [ofWord_curlSlabs, ih h2, ← ha]; rfl)

/-- The word of `n` curls on a strand is the `n`-th power of the twist of the strand. -/
theorem ofWord_twistSlabs (n : ℤ) (s : Bool) (h : IsPath [s] (twistSlabs n s [] []) [s]) :
    (ofWord _ h : pt s ⟶ pt s) = (twistAut s ^ n).hom := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact (ofWord_congr (twistSlabs_natCast k s [] []) h (twistSlabs_natCast k s [] [] ▸ h)).trans
      (ofWord_replicate true s (twistAut s) rfl k _)
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (ofWord_congr (twistSlabs_neg_natCast k s [] []) h
      (twistSlabs_neg_natCast k s [] [] ▸ h)).trans
      (ofWord_replicate false s (twistAut s)⁻¹ rfl k _)

/-- The word of `n` curls on a strand between passive strands. -/
theorem ofWord_twistSlabs_eq (n : ℤ) (s : Bool) (L R : List Bool)
    (h : IsPath (L ++ s :: R) (twistSlabs n s L R) (L ++ s :: R)) :
    ofWord _ h = ofList L ◁ ((twistAut s ^ n).hom ▷ ofList R) := by
  rw [← ofWord_twistSlabs n s (isPath_twistSlabs n s [] [])]
  exact (ofWord_congr (by rw [twistSlabs_map]; simp) h _).trans
    (ofWord_map L R (isPath_twistSlabs n s [] []) (by
      simpa [twistSlabs_map] using isPath_twistSlabs n s L R))

/-! ### Curls commute with distant slabs -/

/-- Curls on a strand to the left of a slab commute with the slab. -/
theorem ofWord_twist_left (n : ℤ) (σ : Bool) (l m r : List Bool) (g : Gen sig)
    {v w : List Bool}
    (h : IsPath v (twistSlabs n σ l (m ++ (g.dom ++ r)) ++ [⟨l ++ (σ :: m), g, r⟩]) w)
    (h' : IsPath v (⟨l ++ (σ :: m), g, r⟩ :: twistSlabs n σ l (m ++ (g.cod ++ r))) w) :
    ofWord _ h = ofWord _ h' := by
  have key := exchange_words (isPath_twistSlabs n σ l m)
    (show IsPath (g.dom ++ r) [(⟨[], g, r⟩ : Slab sig)] (g.cod ++ r) from ⟨rfl, rfl⟩)
  rw [twistSlabs_map_addRight, twistSlabs_map_addRight] at key
  exact congrArg proj.map (homMk_eq_of_steps (by simpa [Slab.addLeft] using key) h h')

/-- Curls on a strand to the right of a slab commute with the slab. -/
theorem ofWord_twist_right (n : ℤ) (σ : Bool) (l m r : List Bool) (g : Gen sig)
    {v w : List Bool}
    (h : IsPath v (twistSlabs n σ (l ++ (g.dom ++ m)) r ++ [⟨l, g, m ++ (σ :: r)⟩]) w)
    (h' : IsPath v (⟨l, g, m ++ (σ :: r)⟩ :: twistSlabs n σ (l ++ (g.cod ++ m)) r) w) :
    ofWord _ h = ofWord _ h' := by
  have key := exchange_words
    (show IsPath (l ++ g.dom) [(⟨l, g, []⟩ : Slab sig)] (l ++ g.cod) from
      ⟨by simp [Slab.src], by simp [Slab.tgt, IsPath]⟩) (isPath_twistSlabs n σ m r)
  rw [twistSlabs_map_addLeft, twistSlabs_map_addLeft] at key
  exact (congrArg proj.map (homMk_eq_of_steps
    (by simpa [Slab.addRight, List.append_assoc] using key) h' h)).symm

/-- Curls on two different strands commute. -/
theorem ofWord_twist_twist (n n' : ℤ) (σ σ' : Bool) (l m r : List Bool) {v w : List Bool}
    (h : IsPath v (twistSlabs n σ l (m ++ (σ' :: r)) ++ twistSlabs n' σ' (l ++ (σ :: m)) r) w)
    (h' : IsPath v (twistSlabs n' σ' (l ++ (σ :: m)) r ++ twistSlabs n σ l (m ++ (σ' :: r))) w) :
    ofWord _ h = ofWord _ h' := by
  have key := exchange_words (isPath_twistSlabs n σ l m) (isPath_twistSlabs n' σ' [] r)
  rw [twistSlabs_map_addRight, twistSlabs_map_addLeft] at key
  exact congrArg proj.map (homMk_eq_of_steps (by simpa using key) h h')

/-! ### Curls pass a crossing -/

/-- The morphism of a crossing slab without passive strands. -/
theorem ofWord_box (p s t : Bool)
    (h : IsPath (S := sig) [s, t] [⟨[], .box (p, s, t), []⟩] [t, s]) :
    ofWord [⟨[], .box (p, s, t), []⟩] h = proj.map (Diag.cross p s t) :=
  ofWord_singleton_nil (.box (p, s, t)) h

/-- An endomorphism of the first strand of a crossing passes the crossing. -/
theorem whiskerRight_comp_cross (p s t : Bool) (f : pt s ⟶ pt s) :
    f ▷ pt t ≫ proj.map (Diag.cross p s t) = proj.map (Diag.cross p s t) ≫ pt t ◁ f := by
  cases p
  · change f ▷ pt t ≫ (X t s).inv = (X t s).inv ≫ pt t ◁ f
    rw [← braiding_pt_pt, Iso.comp_inv_eq, Category.assoc,
      BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  · change f ▷ pt t ≫ (X s t).hom = (X s t).hom ≫ pt t ◁ f
    rw [← braiding_pt_pt, BraidedCategory.braiding_naturality_left]

/-- An endomorphism of the second strand of a crossing passes the crossing. -/
theorem whiskerLeft_comp_cross (p s t : Bool) (f : pt t ⟶ pt t) :
    pt s ◁ f ≫ proj.map (Diag.cross p s t) = proj.map (Diag.cross p s t) ≫ f ▷ pt s := by
  cases p
  · change pt s ◁ f ≫ (X t s).inv = (X t s).inv ≫ f ▷ pt s
    rw [← braiding_pt_pt, Iso.comp_inv_eq, Category.assoc,
      BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]
  · change pt s ◁ f ≫ (X s t).hom = (X s t).hom ≫ f ▷ pt s
    rw [← braiding_pt_pt, BraidedCategory.braiding_naturality_right]

/-- The word of curls on a strand with one passive strand on its right. -/
theorem ofWord_twistSlabs_right (n : ℤ) (s t : Bool)
    (h : IsPath (S := sig) [s, t] (twistSlabs n s [] [t]) [s, t])
    (h0 : IsPath (S := sig) [s] (twistSlabs n s [] []) [s]) :
    ofWord (twistSlabs n s [] [t]) h = ofWord (twistSlabs n s [] []) h0 ▷ pt t :=
  (ofWord_congr (twistSlabs_map_addRight n s [t] [] []).symm h _).trans
    (ofWord_map_addRight [t] h0 (by simpa [twistSlabs_map_addRight] using h))

/-- The word of curls on a strand with one passive strand on its left. -/
theorem ofWord_twistSlabs_left (n : ℤ) (s t : Bool)
    (h : IsPath (S := sig) [t, s] (twistSlabs n s [t] []) [t, s])
    (h0 : IsPath (S := sig) [s] (twistSlabs n s [] []) [s]) :
    ofWord (twistSlabs n s [t] []) h = pt t ◁ ofWord (twistSlabs n s [] []) h0 :=
  (ofWord_congr (twistSlabs_map_addLeft n s [t] [] []).symm h _).trans
    (ofWord_map_addLeft [t] h0 (by simpa [twistSlabs_map_addLeft] using h))

private theorem twist_cross_fst (n : ℤ) (p s t : Bool) {l l' : List Bool}
    (h : IsPath l (twistSlabs n s [] [t] ++ [⟨[], .box (p, s, t), []⟩]) l')
    (h' : IsPath l (⟨[], .box (p, s, t), []⟩ :: twistSlabs n s [t] []) l') :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : l = [s, t] := h'.1
  obtain rfl : l' = [t, s] := (isPath_twistSlabs_iff.1 h'.2).1.symm
  have h0 : IsPath (S := sig) [s] (twistSlabs n s [] []) [s] := isPath_twistSlabs n s [] []
  have h1 : IsPath (S := sig) [s, t] (twistSlabs n s [] [t]) [s, t] :=
    isPath_twistSlabs n s [] [t]
  have h2 : IsPath (S := sig) [s, t] [⟨[], .box (p, s, t), []⟩] [t, s] := ⟨rfl, rfl⟩
  have h3 : IsPath (S := sig) [t, s] (twistSlabs n s [t] []) [t, s] :=
    isPath_twistSlabs n s [t] []
  have s1 : ofWord _ h = ofWord _ h1 ≫ ofWord _ h2 := ofWord_append h1 h2
  have s2 : ofWord _ h' = ofWord _ h2 ≫ ofWord _ h3 := ofWord_append h2 h3
  rw [s1, s2, ofWord_twistSlabs_right n s t h1 h0, ofWord_twistSlabs_left n s t h3 h0,
    ofWord_box p s t h2]
  exact whiskerRight_comp_cross p s t _

private theorem twist_cross_snd (n : ℤ) (p s t : Bool) {l l' : List Bool}
    (h : IsPath l (twistSlabs n t [s] [] ++ [⟨[], .box (p, s, t), []⟩]) l')
    (h' : IsPath l (⟨[], .box (p, s, t), []⟩ :: twistSlabs n t [] [s]) l') :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : l = [s, t] := h'.1
  obtain rfl : l' = [t, s] := (isPath_twistSlabs_iff.1 h'.2).1.symm
  have h0 : IsPath (S := sig) [t] (twistSlabs n t [] []) [t] := isPath_twistSlabs n t [] []
  have h1 : IsPath (S := sig) [s, t] (twistSlabs n t [s] []) [s, t] :=
    isPath_twistSlabs n t [s] []
  have h2 : IsPath (S := sig) [s, t] [⟨[], .box (p, s, t), []⟩] [t, s] := ⟨rfl, rfl⟩
  have h3 : IsPath (S := sig) [t, s] (twistSlabs n t [] [s]) [t, s] :=
    isPath_twistSlabs n t [] [s]
  have s1 : ofWord _ h = ofWord _ h1 ≫ ofWord _ h2 := ofWord_append h1 h2
  have s2 : ofWord _ h' = ofWord _ h2 ≫ ofWord _ h3 := ofWord_append h2 h3
  rw [s1, s2, ofWord_twistSlabs_left n t s h1 h0, ofWord_twistSlabs_right n t s h3 h0,
    ofWord_box p s t h2]
  exact whiskerLeft_comp_cross p s t _

/-- Curls pass a crossing along its first strand. -/
theorem ofWord_twist_cross_fst (n : ℤ) (p s t : Bool) (L R : List Bool) {v w : List Bool}
    (h : IsPath v (twistSlabs n s L (t :: R) ++ [⟨L, .box (p, s, t), R⟩]) w)
    (h' : IsPath v (⟨L, .box (p, s, t), R⟩ :: twistSlabs n s (L ++ [t]) R) w) :
    ofWord _ h = ofWord _ h' :=
  ofWord_eq_of_map L R h h'
    (x := twistSlabs n s [] [t] ++ [⟨[], .box (p, s, t), []⟩])
    (x' := ⟨[], .box (p, s, t), []⟩ :: twistSlabs n s [t] [])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    fun _ _ h h' => twist_cross_fst n p s t h h'

/-- Curls pass a crossing along its second strand. -/
theorem ofWord_twist_cross_snd (n : ℤ) (p s t : Bool) (L R : List Bool) {v w : List Bool}
    (h : IsPath v (twistSlabs n t (L ++ [s]) R ++ [⟨L, .box (p, s, t), R⟩]) w)
    (h' : IsPath v (⟨L, .box (p, s, t), R⟩ :: twistSlabs n t L (s :: R)) w) :
    ofWord _ h = ofWord _ h' :=
  ofWord_eq_of_map L R h h'
    (x := twistSlabs n t [s] [] ++ [⟨[], .box (p, s, t), []⟩])
    (x' := ⟨[], .box (p, s, t), []⟩ :: twistSlabs n t [] [s])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    fun _ _ h h' => twist_cross_snd n p s t h h'

/-! ### Curls add up -/

private theorem twist_add (n n' : ℤ) (s : Bool) {l l' : List Bool}
    (h : IsPath l (twistSlabs n s [] [] ++ twistSlabs n' s [] []) l')
    (h' : IsPath l (twistSlabs (n + n') s [] []) l') : ofWord _ h = ofWord _ h' := by
  obtain ⟨m, h1, h2⟩ := isPath_append_iff.1 h
  obtain ⟨rfl, hn⟩ := isPath_twistSlabs_iff.1 h1
  obtain ⟨rfl, hn'⟩ := isPath_twistSlabs_iff.1 h2
  by_cases h0 : n = 0 ∧ n' = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rfl
  · obtain rfl : l = [s] := by
      by_cases h3 : n = 0
      · exact hn' fun h4 => h0 ⟨h3, h4⟩
      · exact hn h3
    have s1 : ofWord _ h = ofWord _ h1 ≫ ofWord _ h2 := ofWord_append h1 h2
    rw [s1, ofWord_twistSlabs n s h1, ofWord_twistSlabs n' s h2, ofWord_twistSlabs (n + n') s h',
      add_comm, zpow_add]
    rfl

/-- Curls add up. -/
theorem ofWord_twist_add (n n' : ℤ) (s : Bool) (L R : List Bool) {v w : List Bool}
    (h : IsPath v (twistSlabs n s L R ++ twistSlabs n' s L R) w)
    (h' : IsPath v (twistSlabs (n + n') s L R) w) : ofWord _ h = ofWord _ h' :=
  ofWord_eq_of_map L R h h'
    (x := twistSlabs n s [] [] ++ twistSlabs n' s [] []) (x' := twistSlabs (n + n') s [] [])
    (by simp [twistSlabs_map]) (by simp [twistSlabs_map])
    fun _ _ h h' => twist_add n n' s h h'

/-! ### Curls on the two legs of a cap and of a cup -/

section Legs

variable {C : Type*} [Category C] [MonoidalCategory C] {X Y Z : C}

private theorem inv_whiskerRight_comp (e : X ⊗ Y ⟶ Z) (a : X ≅ X) (b : Y ≅ Y)
    (h : a.hom ▷ Y ≫ e = X ◁ b.hom ≫ e) : a.inv ▷ Y ≫ e = X ◁ b.inv ≫ e :=
  calc a.inv ▷ Y ≫ e = a.inv ▷ Y ≫ X ◁ b.inv ≫ X ◁ b.hom ≫ e := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = X ◁ b.inv ≫ a.inv ▷ Y ≫ a.hom ▷ Y ≫ e := by rw [h, whisker_exchange_assoc]
    _ = X ◁ b.inv ≫ e := by
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

private theorem pow_whiskerRight_comp (e : X ⊗ Y ⟶ Z) (a : Aut X) (b : Aut Y)
    (h : a.hom ▷ Y ≫ e = X ◁ b.hom ≫ e) (k : ℕ) :
    (a ^ k).hom ▷ Y ≫ e = X ◁ (b ^ k).hom ≫ e := by
  induction k with
  | zero =>
    change 𝟙 X ▷ Y ≫ e = X ◁ 𝟙 Y ≫ e
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ']
    change (a.hom ≫ (a ^ k).hom) ▷ Y ≫ e = X ◁ ((b ^ k).hom ≫ b.hom) ≫ e
    rw [comp_whiskerRight, Category.assoc, ih, ← whisker_exchange_assoc, h,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- If an automorphism of the left leg of a morphism from `X ⊗ Y` is an automorphism of its
right leg, then the same holds for their powers. -/
private theorem zpow_whiskerRight_comp (e : X ⊗ Y ⟶ Z) (a : Aut X) (b : Aut Y)
    (h : a.hom ▷ Y ≫ e = X ◁ b.hom ≫ e) (n : ℤ) :
    (a ^ n).hom ▷ Y ≫ e = X ◁ (b ^ n).hom ≫ e := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]
    exact pow_whiskerRight_comp e a b h k
  · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_whiskerRight_comp e a⁻¹ b⁻¹ (inv_whiskerRight_comp e a b h) k

private theorem comp_inv_whiskerRight (e : Z ⟶ X ⊗ Y) (a : X ≅ X) (b : Y ≅ Y)
    (h : e ≫ a.hom ▷ Y = e ≫ X ◁ b.hom) : e ≫ a.inv ▷ Y = e ≫ X ◁ b.inv :=
  calc e ≫ a.inv ▷ Y = e ≫ X ◁ b.hom ≫ X ◁ b.inv ≫ a.inv ▷ Y := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = e ≫ a.hom ▷ Y ≫ a.inv ▷ Y ≫ X ◁ b.inv := by rw [reassoc_of% h, whisker_exchange]
    _ = e ≫ X ◁ b.inv := by
        rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

private theorem comp_pow_whiskerRight (e : Z ⟶ X ⊗ Y) (a : Aut X) (b : Aut Y)
    (h : e ≫ a.hom ▷ Y = e ≫ X ◁ b.hom) (k : ℕ) :
    e ≫ (a ^ k).hom ▷ Y = e ≫ X ◁ (b ^ k).hom := by
  induction k with
  | zero =>
    change e ≫ 𝟙 X ▷ Y = e ≫ X ◁ 𝟙 Y
    simp
  | succ k ih =>
    rw [pow_succ', pow_succ]
    change e ≫ ((a ^ k).hom ≫ a.hom) ▷ Y = e ≫ X ◁ (b.hom ≫ (b ^ k).hom)
    rw [comp_whiskerRight, reassoc_of% ih, whisker_exchange, reassoc_of% h,
      MonoidalCategory.whiskerLeft_comp]

/-- If an automorphism of the left leg of a morphism to `X ⊗ Y` is an automorphism of its
right leg, then the same holds for their powers. -/
private theorem comp_zpow_whiskerRight (e : Z ⟶ X ⊗ Y) (a : Aut X) (b : Aut Y)
    (h : e ≫ a.hom ▷ Y = e ≫ X ◁ b.hom) (n : ℤ) :
    e ≫ (a ^ n).hom ▷ Y = e ≫ X ◁ (b ^ n).hom := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]
    exact comp_pow_whiskerRight e a b h k
  · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
    exact comp_pow_whiskerRight e a⁻¹ b⁻¹ (comp_inv_whiskerRight e a b h) k

end Legs

/-- The twist of a strand slides over the cup: the twist of the strand of sign `s` on the left
leg is the twist of the strand of sign `!s` on the right leg. -/
theorem cup_comp_twist_whiskerRight (s : Bool) :
    cup s ≫ (twistPt s).hom ▷ pt (!s) = cup s ≫ pt s ◁ (twistPt (!s)).hom := by
  let _ := pairing s
  have h := Pivotal.coevaluation_rightMate (X := pt s) (X' := pt (!s)) (Y := pt s)
    (Y' := pt (!s)) (twistPt s).hom
  rw [rightMate_twistPt s] at h
  exact h.symm

private theorem twist_cap (n : ℤ) (s : Bool) {l l' : List Bool}
    (h : IsPath l (twistSlabs n (!s) [] [s] ++ [⟨[], .cap s, []⟩]) l')
    (h' : IsPath l (twistSlabs n s [!s] [] ++ [⟨[], .cap s, []⟩]) l') :
    ofWord _ h = ofWord _ h' := by
  obtain ⟨m, h1, h2⟩ := isPath_append_iff.1 h
  obtain rfl : m = [!s, s] := h2.1
  obtain rfl : l' = [] := Eq.symm h2.2
  obtain rfl : l = [!s, s] := (isPath_twistSlabs_iff.1 h1).1
  have h3 : IsPath (S := sig) [!s, s] (twistSlabs n s [!s] []) [!s, s] :=
    isPath_twistSlabs n s [!s] []
  have s1 : ofWord _ h = ofWord _ h1 ≫ ofWord _ h2 := ofWord_append h1 h2
  have s2 : ofWord _ h' = ofWord _ h3 ≫ ofWord _ h2 := ofWord_append h3 h2
  have e2 : ofWord _ h2 = cap s := ofWord_singleton_nil (.cap s) h2
  rw [s1, s2, ofWord_twistSlabs_right n (!s) s h1 (isPath_twistSlabs n (!s) [] []),
    ofWord_twistSlabs_left n s (!s) h3 (isPath_twistSlabs n s [] []), ofWord_twistSlabs,
    ofWord_twistSlabs, e2]
  exact zpow_whiskerRight_comp (cap s) (twistAut (!s)) (twistAut s)
    (twist_whiskerRight_comp_cap s) n

private theorem cup_twist (n : ℤ) (s : Bool) {l l' : List Bool}
    (h : IsPath l (⟨[], .cup s, []⟩ :: twistSlabs n s [] [!s]) l')
    (h' : IsPath l (⟨[], .cup s, []⟩ :: twistSlabs n (!s) [s] []) l') :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : l = [] := h.1
  obtain rfl : l' = [s, !s] := (isPath_twistSlabs_iff.1 h.2).1.symm
  have h1 : IsPath (S := sig) [] [⟨[], .cup s, []⟩] [s, !s] := ⟨rfl, rfl⟩
  have h2 : IsPath (S := sig) [s, !s] (twistSlabs n s [] [!s]) [s, !s] :=
    isPath_twistSlabs n s [] [!s]
  have h3 : IsPath (S := sig) [s, !s] (twistSlabs n (!s) [s] []) [s, !s] :=
    isPath_twistSlabs n (!s) [s] []
  have s1 : ofWord _ h = ofWord _ h1 ≫ ofWord _ h2 := ofWord_append h1 h2
  have s2 : ofWord _ h' = ofWord _ h1 ≫ ofWord _ h3 := ofWord_append h1 h3
  have e1 : ofWord _ h1 = cup s := ofWord_singleton_nil (.cup s) h1
  rw [s1, s2, ofWord_twistSlabs_right n s (!s) h2 (isPath_twistSlabs n s [] []),
    ofWord_twistSlabs_left n (!s) s h3 (isPath_twistSlabs n (!s) [] []), ofWord_twistSlabs,
    ofWord_twistSlabs, e1]
  exact comp_zpow_whiskerRight (cup s) (twistAut s) (twistAut (!s))
    (cup_comp_twist_whiskerRight s) n

/-- Curls on the left leg of a cap are curls on its right leg. -/
theorem ofWord_twist_cap (n : ℤ) (s : Bool) (L R : List Bool) {v w : List Bool}
    (h : IsPath v (twistSlabs n (!s) L (s :: R) ++ [⟨L, .cap s, R⟩]) w)
    (h' : IsPath v (twistSlabs n s (L ++ [!s]) R ++ [⟨L, .cap s, R⟩]) w) :
    ofWord _ h = ofWord _ h' :=
  ofWord_eq_of_map L R h h'
    (x := twistSlabs n (!s) [] [s] ++ [⟨[], .cap s, []⟩])
    (x' := twistSlabs n s [!s] [] ++ [⟨[], .cap s, []⟩])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    fun _ _ h h' => twist_cap n s h h'

/-- Curls on the left leg of a cup are curls on its right leg. -/
theorem ofWord_cup_twist (n : ℤ) (s : Bool) (L R : List Bool) {v w : List Bool}
    (h : IsPath v (⟨L, .cup s, R⟩ :: twistSlabs n s L ((!s) :: R)) w)
    (h' : IsPath v (⟨L, .cup s, R⟩ :: twistSlabs n (!s) (L ++ [s]) R) w) :
    ofWord _ h = ofWord _ h' :=
  ofWord_eq_of_map L R h h'
    (x := ⟨[], .cup s, []⟩ :: twistSlabs n s [] [!s])
    (x' := ⟨[], .cup s, []⟩ :: twistSlabs n (!s) [s] [])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    (by simp [twistSlabs_map, Slab.addLeft, Slab.addRight])
    fun _ _ h h' => cup_twist n s h h'

end RibbonCat

end TangleB
