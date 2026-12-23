/-
The product of a twist along a tree at a cap, a cup, a crossing and a move of brackets.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.Tree

/-!
# The rules for the product along a tree

A pair of neighbouring strands at a leaf of a tree disappears from the product under a cap or a
cup, the product does not change when the pair is exchanged and commutes with what lives on the
pair, and at a move of brackets the twisted associator is the associator between the two
products.

* `StandardForms.AssociatorIndependence.Bundle.map_wordTree_cap`, `map_wordTree_cup`.
* `StandardForms.AssociatorIndependence.Bundle.wordTree_exchange`, `commute_wordTree_pair`.
* `StandardForms.AssociatorIndependence.Bundle.wordTree_move`.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The word of two strands. -/
def pairWord (u y : ι) : NonAssocWord ι := NonAssocWord.of u * NonAssocWord.of y

/-- The strands of the word of two strands. -/
theorem wordSupp_pairWord (u y : ι) : wordSupp (pairWord u y) = {u, y} := by
  rw [pairWord, Bundle.wordSupp_mul]
  rfl

/-- The three sets `A`, `B`, `C` lie over three strands. -/
def sides₃ (A B C : Finset ι) (a : ι) : Option (Fin 3) :=
  if a ∈ A then some 0 else if a ∈ B then some 1 else if a ∈ C then some 2 else none

/-- The strands of a tree with another bundle at a leaf. -/
theorem supp_setLeaf_empty {S : Finset ι} {t : FreeMagma ι} {i : ℕ} (hi : i < t.length)
    (hg : Good (setLeaf S t i)) :
    supp (setLeaf ∅ t i) = supp (setLeaf S t i) \ S ∧ Good (setLeaf ∅ t i) := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨(Finset.sdiff_self S).symm, trivial⟩
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    by_cases h : i < x.length
    · rw [show setLeaf S (x * y) i = setLeaf S x i * FreeMagma.map Sum.inl y from if_pos h] at hg ⊢
      rw [show setLeaf ∅ (x * y) i = setLeaf ∅ x i * FreeMagma.map Sum.inl y from if_pos h]
      obtain ⟨hgx, hgy, hd⟩ := hg
      obtain ⟨e, hgx'⟩ := ihx h hgx
      refine ⟨?_, hgx', hgy, e ▸ hd.mono_left Finset.sdiff_subset⟩
      show supp _ ∪ supp _ = (supp _ ∪ supp _) \ S
      rw [Finset.union_sdiff_distrib, e, Finset.sdiff_eq_self_of_disjoint
        (hd.symm.mono_right (Bundle.subset_supp_setLeaf S x h))]
    · rw [show setLeaf S (x * y) i = FreeMagma.map Sum.inl x * setLeaf S y (i - x.length) from
        if_neg h] at hg ⊢
      rw [show setLeaf ∅ (x * y) i = FreeMagma.map Sum.inl x * setLeaf ∅ y (i - x.length) from
        if_neg h]
      obtain ⟨hgx, hgy, hd⟩ := hg
      obtain ⟨e, hgy'⟩ := ihy (i := i - x.length) (by omega) hgy
      refine ⟨?_, hgx, hgy', e ▸ hd.mono_right Finset.sdiff_subset⟩
      show supp _ ∪ supp _ = (supp _ ∪ supp _) \ S
      rw [Finset.union_sdiff_distrib, e, Finset.sdiff_eq_self_of_disjoint
        (hd.mono_right (Bundle.subset_supp_setLeaf S y (i := i - x.length) (by omega)))]

/-- An upper factor `h * t * c` under a map may be replaced by `h₀ * t * c₀` when `h` may be
replaced by `h₀` and `c` by `c₀`, and both `c` and `c₀` commute with `h₀ * t`. -/
theorem map_replace {A V : Type*} [Monoid A] (f : A → V) {h h₀ t c c₀ : Aˣ}
    (H : ∀ X, f (h.val * X) = f (h₀.val * X)) (C : ∀ X, f (c.val * X) = f (c₀.val * X))
    (h1 : Commute c (h₀ * t)) (h2 : Commute c₀ (h₀ * t)) (X : A) :
    f ((h * t * c).val * X) = f ((h₀ * t * c₀).val * X) := by
  have e1 : ∀ d : Aˣ, Commute d (h₀ * t) →
      (h₀ * t * d).val * X = d.val * ((h₀ * t).val * X) := fun d hd => by
    rw [← hd.eq, Units.val_mul, mul_assoc]
  calc f ((h * t * c).val * X) = f (h.val * (t.val * (c.val * X))) := by
        simp only [Units.val_mul, mul_assoc]
    _ = f ((h₀ * t * c).val * X) := by rw [H]; simp only [Units.val_mul, mul_assoc]
    _ = f (c.val * ((h₀ * t).val * X)) := by rw [e1 c h1]
    _ = f ((h₀ * t * c₀).val * X) := by rw [C, ← e1 c₀ h2]

/-- A lower factor `h * t * c` under a map may be replaced by `h₀ * t * c₀` when `h` may be
replaced by `h₀` and `c` by `c₀`, `c` commutes with `h * t` and `h₀ * t`, and `t` with `h` and
`h₀`. -/
theorem map_replace_below {A V : Type*} [Monoid A] (f : A → V) {h h₀ t c c₀ : Aˣ}
    (H : ∀ X, f (X * h.val) = f (X * h₀.val)) (C : ∀ X, f (X * c.val) = f (X * c₀.val))
    (h1 : Commute c (h * t)) (h2 : Commute c (h₀ * t)) (h3 : Commute h t) (h4 : Commute h₀ t)
    (X : A) : f (X * (h * t * c).val) = f (X * (h₀ * t * c₀).val) := by
  rw [← h1.eq, h3.eq, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, H, mul_assoc,
    mul_assoc, ← Units.val_mul, ← Units.val_mul, ← h4.eq, h2.eq, Units.val_mul _ c, ← mul_assoc,
    C, mul_assoc, ← Units.val_mul]

namespace Bundle

variable [Fintype ι] (P : Bundle R)

/-- The product of a tree commutes with an element placed inside the bundle at a leaf. -/
theorem commute_tree_setLeaf {κ : Type*} [DecidableEq κ] {S : Finset ι} {t : FreeMagma ι} {i : ℕ}
    (hi : i < t.length) (hg : Good (setLeaf S t i)) (e : ι → Option κ)
    (he : ∀ a, a ∉ S → e a = none) (z : (CompletedChordAlgebra R κ)ˣ) :
    Commute (P.tree (setLeaf S t i)) (pullU R e z) := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact Commute.one_left _
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    have hside : ∀ (A B : Finset ι) (j : Fin 2), (∀ a ∈ S, sides A B a = some j) →
        Commute (P.cable A B) (pullU R e z) := fun A B j hj =>
      commute_pullU_pullU_of_fibre R (sides A B) e j
        (fun a ha => hj a (by_contra fun hn => ha (he a hn))) P.F z
    have hinl : ∀ s : FreeMagma (Leaf ι), Disjoint (supp s) S →
        Commute (P.tree s) (pullU R e z) := fun s hs =>
      (P.commute_pullU_tree e z s none fun a ha => he a (Finset.disjoint_left.1 hs ha)).symm
    by_cases h : i < x.length
    · rw [show setLeaf S (x * y) i = setLeaf S x i * FreeMagma.map Sum.inl y from if_pos h] at hg ⊢
      obtain ⟨hgx, -, hd⟩ := hg
      have hsub := subset_supp_setLeaf S x h
      exact ((ihx h hgx).mul_left (hinl _ (hd.symm.mono_right hsub))).mul_left
        (hside _ _ 0 fun a ha => if_pos (hsub ha))
    · rw [show setLeaf S (x * y) i = FreeMagma.map Sum.inl x * setLeaf S y (i - x.length) from
        if_neg h] at hg ⊢
      obtain ⟨-, hgy, hd⟩ := hg
      have hsub := subset_supp_setLeaf S y (i := i - x.length) (by omega)
      refine ((hinl _ (hd.mono_right hsub)).mul_left (ihy (by omega) hgy)).mul_left
        (hside _ _ 1 fun a ha => ?_)
      rw [sides, if_neg (fun hA => Finset.disjoint_left.1 hd hA (hsub ha)), if_pos (hsub ha)]

/-- The element on two strands of a pair at a leaf. -/
noncomputable def pairUnit : (CompletedChordAlgebra R (Fin 2))ˣ :=
  pullU R (beadOn (0 : Fin 2)) P.g * pullU R (beadOn (1 : Fin 2)) P.g * P.F

/-- The pair of strands joined by a cap is `1`. -/
theorem capGlue_pairUnit : capGlue R P.pairUnit.val = 1 := by
  unfold pairUnit
  rw [Units.val_mul, Units.val_mul, val_pullU, val_pullU, capGlue_mul, capGlue_mul,
    capGlue_pull_beadOn, capGlue_pull_beadOn_one, P.turn_g,
    (commute_oneStrand (capGlue R P.F.val) _).eq, P.square_g]

/-- The product of the word of two strands is the element of a pair, placed on them. -/
theorem wordTree_pairWord {u y : ι} (h : u ≠ y) :
    P.wordTree (pairWord u y) = pullU R (pairOn u y) P.pairUnit := by
  unfold pairUnit
  rw [map_mul, map_mul]
  show P.bead u * P.bead y * P.cable {u} {y} = _
  have e0 : pullU R (pairOn u y) (pullU R (beadOn (0 : Fin 2)) P.g) = P.bead u :=
    pullU_pullU_eq R _ _ _ (fun c => by
      unfold pairOn beadOn
      split_ifs <;> simp_all) _
  have e1 : pullU R (pairOn u y) (pullU R (beadOn (1 : Fin 2)) P.g) = P.bead y :=
    pullU_pullU_eq R _ _ _ (fun c => by
      unfold pairOn beadOn
      split_ifs <;> simp_all) _
  rw [e0, e1]
  refine congrArg (P.bead u * P.bead y * ·) ?_
  exact congrArg (fun f => pullU R f P.F) (funext fun c => by
    unfold sides pairOn
    simp only [Finset.mem_singleton])

/-- The product of a pair does not depend on the order of its strands. -/
theorem wordTree_pairWord_comm {u y : ι} (h : u ≠ y) :
    P.wordTree (pairWord u y) = P.wordTree (pairWord y u) := by
  show P.bead u * P.bead y * P.cable {u} {y} = P.bead y * P.bead u * P.cable {y} {u}
  have hb : Commute (P.bead u) (P.bead y) := by
    refine Units.ext ?_
    exact (commute_pull_beadOn y P.g.val _).eq
  rw [hb.eq]
  refine congrArg (P.bead y * P.bead u * ·) ?_
  have hF : pullU R (fun a : Fin 2 => some ((Equiv.swap (0 : Fin 2) 1).symm a)) P.F = P.F :=
    Units.ext P.symm
  show pullU R (sides {u} {y}) P.F = pullU R (sides {y} {u}) P.F
  refine Eq.trans ?_ (congrArg (fun w => pullU R (sides {y} {u}) w) hF)
  refine (pullU_pullU_eq R _ _ _ (fun c => ?_) _).symm
  unfold sides
  simp only [Finset.mem_singleton]
  by_cases hu : c = u
  · subst hu
    simp [h]
  · by_cases hy : c = y
    · subst hy
      simp [hu]
    · simp [hu, hy]

/-- **Crossing**: exchanging a pair at a leaf does not change the product. -/
theorem wordTree_exchange {u y : ι} (h : u ≠ y) {t : FreeMagma ι} {i : ℕ} (hi : i < t.length)
    (hg : Good (setLeaf {u, y} t i)) :
    P.wordTree (NonAssocWord.substAt (pairWord u y) t i) =
      P.wordTree (NonAssocWord.substAt (pairWord y u) t i) := by
  rw [P.wordTree_substAt _ t hi (by rwa [wordSupp_pairWord]),
    P.wordTree_substAt _ t hi (by rwa [wordSupp_pairWord, Finset.pair_comm]),
    P.wordTree_pairWord_comm h, wordSupp_pairWord, wordSupp_pairWord, Finset.pair_comm u y]

/-- **Crossing**: the product commutes with a central element on two strands placed on a pair
at a leaf. -/
theorem commute_wordTree_pair {u y : ι} (h : u ≠ y) {t : FreeMagma ι} {i : ℕ} (hi : i < t.length)
    (hg : Good (setLeaf {u, y} t i)) (z : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hz : ∀ x : (CompletedChordAlgebra R (Fin 2))ˣ, Commute z x) :
    Commute (P.wordTree (NonAssocWord.substAt (pairWord u y) t i)) (pullU R (pairOn u y) z) := by
  rw [P.wordTree_substAt _ t hi (by rwa [wordSupp_pairWord]), P.wordTree_pairWord h,
    wordSupp_pairWord]
  refine (P.commute_tree_setLeaf hi hg _ (fun a ha => ?_) z).mul_left ((hz _).symm.map _)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  unfold pairOn
  rw [if_neg ha.1, if_neg ha.2]

omit [Fintype ι] in
/-- The strands `u` and `y` removed from two sets of strands. -/
theorem sides_delete {A B : Finset ι} {u y : ι} :
    (fun a => if a = u ∨ a = y then none else sides A B a) = sides (A \ {u, y}) (B \ {u, y}) := by
  funext a
  unfold sides
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : a = u ∨ a = y <;> simp [ha]

variable {V : Type*} [AddCommGroup V] [Module R V] {K : CompletedChordAlgebra R ι →ₗ[R] V}

/-- Under a cap a tree loses the pair at a leaf. -/
theorem map_tree_cap {u y : ι} (hK : HasCap R K u y) {t : FreeMagma ι} {i : ℕ}
    (hi : i < t.length) (hg : Good (setLeaf {u, y} t i)) (X : CompletedChordAlgebra R ι) :
    K ((P.tree (setLeaf {u, y} t i)).val * X) = K ((P.tree (setLeaf ∅ t i)).val * X) := by
  induction t generalizing i X with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rfl
  | ih2 x z ihx ihz =>
    have hlen : (x * z).length = x.length + z.length := rfl
    by_cases h : i < x.length
    · rw [show setLeaf {u, y} (x * z) i = setLeaf {u, y} x i * FreeMagma.map Sum.inl z from
        if_pos h] at hg ⊢
      rw [show setLeaf ∅ (x * z) i = setLeaf ∅ x i * FreeMagma.map Sum.inl z from if_pos h]
      obtain ⟨hgx, -, hd⟩ := hg
      obtain ⟨e0, -⟩ := supp_setLeaf_empty h hgx
      have hsub := subset_supp_setLeaf {u, y} x h
      have hsz : supp (FreeMagma.map Sum.inl z) \ {u, y} = supp (FreeMagma.map Sum.inl z) :=
        Finset.sdiff_eq_self_of_disjoint (hd.symm.mono_right hsub)
      set H0 := P.tree (setLeaf ∅ x i) with hH0
      set T := P.tree (FreeMagma.map Sum.inl z) with hT
      have c1 : Commute (P.cable (supp (setLeaf {u, y} x i)) (supp (FreeMagma.map Sum.inl z)))
          (H0 * T) :=
        (P.commute_cable_left _ _ _ (by rw [e0]; exact Finset.sdiff_subset)).mul_right
          (P.commute_cable_right _ _ _ subset_rfl hd)
      have c2 : Commute (P.cable (supp (setLeaf ∅ x i)) (supp (FreeMagma.map Sum.inl z)))
          (H0 * T) :=
        (P.commute_cable_left _ _ _ subset_rfl).mul_right
          (P.commute_cable_right _ _ _ subset_rfl (e0 ▸ hd.mono_left Finset.sdiff_subset))
      show K ((P.tree (setLeaf {u, y} x i) * T * P.cable _ _).val * X) =
        K ((H0 * T * P.cable _ _).val * X)
      refine map_replace K (ihx h hgx) (fun Y => ?_) c1 c2 X
      simp only [cable, val_pullU]
      rw [hK.pull_mul _ ?_, sides_delete, ← e0, hsz]
      rw [sides, sides, if_pos (hsub (Finset.mem_insert_self u _)),
        if_pos (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))]
    · rw [show setLeaf {u, y} (x * z) i =
        FreeMagma.map Sum.inl x * setLeaf {u, y} z (i - x.length) from if_neg h] at hg ⊢
      rw [show setLeaf ∅ (x * z) i = FreeMagma.map Sum.inl x * setLeaf ∅ z (i - x.length) from
        if_neg h]
      obtain ⟨-, hgz, hd⟩ := hg
      have hi' : i - x.length < z.length := by omega
      obtain ⟨e0, hgz0⟩ := supp_setLeaf_empty hi' hgz
      have hsub := subset_supp_setLeaf {u, y} z hi'
      have hd0 : Disjoint (supp (FreeMagma.map Sum.inl x))
          (supp (setLeaf ∅ z (i - x.length))) := e0 ▸ hd.mono_right Finset.sdiff_subset
      have hsx : supp (FreeMagma.map Sum.inl x) \ {u, y} = supp (FreeMagma.map Sum.inl x) :=
        Finset.sdiff_eq_self_of_disjoint (hd.mono_right hsub)
      set H0 := P.tree (setLeaf ∅ z (i - x.length)) with hH0
      set T := P.tree (FreeMagma.map Sum.inl x) with hT
      have cT := P.commute_tree_tree hd
      have c1 : Commute
          (P.cable (supp (FreeMagma.map Sum.inl x)) (supp (setLeaf {u, y} z (i - x.length))))
          (H0 * T) :=
        (P.commute_cable_right _ _ _ (by rw [e0]; exact Finset.sdiff_subset) hd).mul_right
          (P.commute_cable_left _ _ _ subset_rfl)
      have c2 : Commute
          (P.cable (supp (FreeMagma.map Sum.inl x)) (supp (setLeaf ∅ z (i - x.length))))
          (H0 * T) :=
        (P.commute_cable_right _ _ _ subset_rfl hd0).mul_right
          (P.commute_cable_left _ _ _ subset_rfl)
      show K ((T * P.tree (setLeaf {u, y} z (i - x.length)) * P.cable _ _).val * X) =
        K ((T * H0 * P.cable _ _).val * X)
      rw [cT.eq, (P.commute_tree_tree hd0).eq]
      refine map_replace K (ihz hi' hgz) (fun Y => ?_) c1 c2 X
      simp only [cable, val_pullU]
      rw [hK.pull_mul _ ?_, sides_delete, ← e0, hsx]
      have hn : ∀ a ∈ ({u, y} : Finset ι), a ∉ supp (FreeMagma.map Sum.inl x) :=
        fun a ha hax => Finset.disjoint_left.1 hd hax (hsub ha)
      rw [sides, sides, if_neg (hn u (Finset.mem_insert_self u _)),
        if_neg (hn y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))),
        if_pos (hsub (Finset.mem_insert_self u _)),
        if_pos (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))]

/-- **Cap**: under a cap the product loses its pair. -/
theorem map_wordTree_cap {u y : ι} (huy : u ≠ y) (hK : HasCap R K u y) {t : FreeMagma ι} {i : ℕ}
    (hi : i < t.length) (hg : Good (setLeaf {u, y} t i)) (X : CompletedChordAlgebra R ι) :
    K ((P.wordTree (NonAssocWord.substAt (pairWord u y) t i)).val * X) =
      K ((P.wordTree (NonAssocWord.substAt 1 t i)).val * X) := by
  obtain ⟨-, hg0⟩ := supp_setLeaf_empty hi hg
  rw [P.wordTree_substAt _ t hi (by rwa [wordSupp_pairWord]), P.wordTree_substAt 1 t hi hg0,
    wordTree_one, mul_one, wordSupp_pairWord, P.wordTree_pairWord huy,
    (P.commute_tree_setLeaf hi hg (pairOn u y) ?_ P.pairUnit).eq, Units.val_mul, mul_assoc,
    val_pullU, hK.pairOn_mul, P.capGlue_pairUnit, map_one, one_mul]
  · exact P.map_tree_cap hK hi hg X
  · intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    unfold pairOn
    rw [if_neg ha.1, if_neg ha.2]

/-- Under a cup a tree loses the pair at a leaf. -/
theorem map_tree_cup {u y : ι} (hK : HasCup R K u y) {t : FreeMagma ι} {i : ℕ}
    (hi : i < t.length) (hg : Good (setLeaf {u, y} t i)) (X : CompletedChordAlgebra R ι) :
    K (X * (P.tree (setLeaf {u, y} t i)).val) = K (X * (P.tree (setLeaf ∅ t i)).val) := by
  induction t generalizing i X with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rfl
  | ih2 x z ihx ihz =>
    have hlen : (x * z).length = x.length + z.length := rfl
    by_cases h : i < x.length
    · rw [show setLeaf {u, y} (x * z) i = setLeaf {u, y} x i * FreeMagma.map Sum.inl z from
        if_pos h] at hg ⊢
      rw [show setLeaf ∅ (x * z) i = setLeaf ∅ x i * FreeMagma.map Sum.inl z from if_pos h]
      obtain ⟨hgx, -, hd⟩ := hg
      obtain ⟨e0, -⟩ := supp_setLeaf_empty h hgx
      have hsub := subset_supp_setLeaf {u, y} x h
      have hsz : supp (FreeMagma.map Sum.inl z) \ {u, y} = supp (FreeMagma.map Sum.inl z) :=
        Finset.sdiff_eq_self_of_disjoint (hd.symm.mono_right hsub)
      have hd0 : Disjoint (supp (setLeaf ∅ x i)) (supp (FreeMagma.map Sum.inl z)) :=
        e0 ▸ hd.mono_left Finset.sdiff_subset
      have cT := P.commute_tree_tree hd
      have cT0 := P.commute_tree_tree hd0
      have c1 := (P.commute_cable_left (supp (setLeaf {u, y} x i))
          (supp (FreeMagma.map Sum.inl z)) _ subset_rfl).mul_right
        (P.commute_cable_right (supp (setLeaf {u, y} x i)) _ _ subset_rfl hd)
      have c2 := (P.commute_cable_left (supp (setLeaf {u, y} x i))
          (supp (FreeMagma.map Sum.inl z)) (setLeaf ∅ x i)
          (by rw [e0]; exact Finset.sdiff_subset)).mul_right
        (P.commute_cable_right (supp (setLeaf {u, y} x i)) _ _ subset_rfl hd)
      show K (X * (P.tree (setLeaf {u, y} x i) * P.tree (FreeMagma.map Sum.inl z) *
          P.cable _ _).val) =
        K (X * (P.tree (setLeaf ∅ x i) * P.tree (FreeMagma.map Sum.inl z) * P.cable _ _).val)
      refine map_replace_below K (ihx h hgx) (fun Y => ?_) c1 c2 cT cT0 X
      simp only [cable, val_pullU]
      rw [hK.mul_pull _ ?_, sides_delete, ← e0, hsz]
      rw [sides, sides, if_pos (hsub (Finset.mem_insert_self u _)),
        if_pos (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))]
    · rw [show setLeaf {u, y} (x * z) i =
        FreeMagma.map Sum.inl x * setLeaf {u, y} z (i - x.length) from if_neg h] at hg ⊢
      rw [show setLeaf ∅ (x * z) i = FreeMagma.map Sum.inl x * setLeaf ∅ z (i - x.length) from
        if_neg h]
      obtain ⟨-, hgz, hd⟩ := hg
      have hi' : i - x.length < z.length := by omega
      obtain ⟨e0, -⟩ := supp_setLeaf_empty hi' hgz
      have hsub := subset_supp_setLeaf {u, y} z hi'
      have hd0 : Disjoint (supp (FreeMagma.map Sum.inl x))
          (supp (setLeaf ∅ z (i - x.length))) := e0 ▸ hd.mono_right Finset.sdiff_subset
      have hsx : supp (FreeMagma.map Sum.inl x) \ {u, y} = supp (FreeMagma.map Sum.inl x) :=
        Finset.sdiff_eq_self_of_disjoint (hd.mono_right hsub)
      have cT := P.commute_tree_tree hd
      have cT0 := P.commute_tree_tree hd0
      have c1 := (P.commute_cable_right (supp (FreeMagma.map Sum.inl x))
          (supp (setLeaf {u, y} z (i - x.length))) _ subset_rfl hd).mul_right
        (P.commute_cable_left (supp (FreeMagma.map Sum.inl x))
          (supp (setLeaf {u, y} z (i - x.length))) _ subset_rfl)
      have c2 := (P.commute_cable_right (supp (FreeMagma.map Sum.inl x))
          (supp (setLeaf {u, y} z (i - x.length))) (setLeaf ∅ z (i - x.length))
          (by rw [e0]; exact Finset.sdiff_subset) hd).mul_right
        (P.commute_cable_left (supp (FreeMagma.map Sum.inl x))
          (supp (setLeaf {u, y} z (i - x.length))) _ subset_rfl)
      show K (X * (P.tree (FreeMagma.map Sum.inl x) * P.tree (setLeaf {u, y} z (i - x.length)) *
          P.cable _ _).val) =
        K (X * (P.tree (FreeMagma.map Sum.inl x) * P.tree (setLeaf ∅ z (i - x.length)) *
          P.cable _ _).val)
      rw [cT.eq, cT0.eq]
      refine map_replace_below K (ihz hi' hgz) (fun Y => ?_) c1 c2 cT.symm cT0.symm X
      simp only [cable, val_pullU]
      rw [hK.mul_pull _ ?_, sides_delete, ← e0, hsx]
      have hn : ∀ a ∈ ({u, y} : Finset ι), a ∉ supp (FreeMagma.map Sum.inl x) :=
        fun a ha hax => Finset.disjoint_left.1 hd hax (hsub ha)
      rw [sides, sides, if_neg (hn u (Finset.mem_insert_self u _)),
        if_neg (hn y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))),
        if_pos (hsub (Finset.mem_insert_self u _)),
        if_pos (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))]

/-- **Cup**: under a cup the product loses its pair. -/
theorem map_wordTree_cup {u y : ι} (huy : u ≠ y) (hK : HasCup R K u y) {t : FreeMagma ι} {i : ℕ}
    (hi : i < t.length) (hg : Good (setLeaf {u, y} t i)) (X : CompletedChordAlgebra R ι) :
    K (X * (P.wordTree (NonAssocWord.substAt (pairWord u y) t i)).val) =
      K (X * (P.wordTree (NonAssocWord.substAt 1 t i)).val) := by
  obtain ⟨-, hg0⟩ := supp_setLeaf_empty hi hg
  rw [P.wordTree_substAt _ t hi (by rwa [wordSupp_pairWord]), P.wordTree_substAt 1 t hi hg0,
    wordTree_one, mul_one, wordSupp_pairWord, P.wordTree_pairWord huy, Units.val_mul,
    ← mul_assoc, val_pullU, hK.mul_pairOn, P.capGlue_pairUnit, map_one, mul_one]
  exact P.map_tree_cup hK hi hg X

/-- The associator after the twist, as a unit: the five factors of the twist. -/
noncomputable def twisted (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) :
    (CompletedChordAlgebra R (Fin 3))ˣ :=
  pullU R ![none, some 0, some 1] P.F⁻¹ * pullU R ![some 0, some 1, some 1] P.F⁻¹ * Φ *
    pullU R ![some 0, some 0, some 1] P.F * pullU R ![some 0, some 1, none] P.F

/-- The five factors multiply to the twist. -/
theorem val_twisted [Algebra ℚ R] (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) :
    (P.twisted Φ).val = twist R P.F Φ.val := by
  have e1 : ∀ x : CompletedChordAlgebra R (Fin 2), addStrand R (0 : Fin 3) x =
      pull R ![none, some 0, some 1] x := fun x => congrArg (fun f => pull R f x) (by decide)
  have e2 : ∀ x : CompletedChordAlgebra R (Fin 2), double R (1 : Fin 2) x =
      pull R ![some 0, some 1, some 1] x := fun x => congrArg (fun f => pull R f x) (by decide)
  have e3 : ∀ x : CompletedChordAlgebra R (Fin 2), double R (0 : Fin 2) x =
      pull R ![some 0, some 0, some 1] x := fun x => congrArg (fun f => pull R f x) (by decide)
  have e4 : ∀ x : CompletedChordAlgebra R (Fin 2), addStrand R (2 : Fin 3) x =
      pull R ![some 0, some 1, none] x := fun x => congrArg (fun f => pull R f x) (by decide)
  simp only [twisted, twist, e1, e2, e3, e4, Units.val_mul, val_pullU]

/-- **Move**: at a move of brackets the twisted associator carries the product of `A (B C)` to
the product of `(A B) C`, the associator standing between them. -/
theorem wordTree_move (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) (A B C t : FreeMagma ι) {i : ℕ}
    (hi : i < t.length)
    (hg : Good (setLeaf (wordSupp ((A * (B * C) : FreeMagma ι) : NonAssocWord ι)) t i))
    (hv : Good (FreeMagma.map Sum.inl (A * (B * C)))) :
    P.wordTree (NonAssocWord.substAt ((A * (B * C) : FreeMagma ι) : NonAssocWord ι) t i) *
        pullU R (sides₃ (supp (FreeMagma.map Sum.inl A)) (supp (FreeMagma.map Sum.inl B))
          (supp (FreeMagma.map Sum.inl C))) (P.twisted Φ) =
      pullU R (sides₃ (supp (FreeMagma.map Sum.inl A)) (supp (FreeMagma.map Sum.inl B))
          (supp (FreeMagma.map Sum.inl C))) Φ *
        P.wordTree (NonAssocWord.substAt ((A * B * C : FreeMagma ι) : NonAssocWord ι) t i) := by
  set a := supp (FreeMagma.map Sum.inl A) with ha
  set b := supp (FreeMagma.map Sum.inl B) with hb
  set c := supp (FreeMagma.map Sum.inl C) with hc
  obtain ⟨-, ⟨-, -, hbc : Disjoint b c⟩, habc : Disjoint a (b ∪ c)⟩ := hv
  obtain ⟨hab, hac⟩ := Finset.disjoint_union_right.1 habc
  have hsupp : wordSupp ((A * (B * C) : FreeMagma ι) : NonAssocWord ι) = a ∪ (b ∪ c) := rfl
  have hsupp' : wordSupp ((A * B * C : FreeMagma ι) : NonAssocWord ι) = a ∪ (b ∪ c) :=
    show a ∪ b ∪ c = _ from Finset.union_assoc a b c
  rw [hsupp] at hg
  rw [P.wordTree_substAt _ t hi (by rwa [hsupp]), P.wordTree_substAt _ t hi (by rwa [hsupp']),
    hsupp, hsupp']
  show P.tree (setLeaf (a ∪ (b ∪ c)) t i) * (P.tree (FreeMagma.map Sum.inl A) *
        (P.tree (FreeMagma.map Sum.inl B) * P.tree (FreeMagma.map Sum.inl C) * P.cable b c) *
        P.cable a (b ∪ c)) * pullU R (sides₃ a b c) (P.twisted Φ) =
    pullU R (sides₃ a b c) Φ * (P.tree (setLeaf (a ∪ (b ∪ c)) t i) *
      (P.tree (FreeMagma.map Sum.inl A) * P.tree (FreeMagma.map Sum.inl B) * P.cable a b *
        P.tree (FreeMagma.map Sum.inl C) * P.cable (a ∪ b) c))
  have hmem : ∀ x, x ∈ b → x ∉ a := fun x hx hxa => Finset.disjoint_left.1 hab hxa hx
  have hmem' : ∀ x, x ∈ c → x ∉ a ∧ x ∉ b := fun x hx =>
    ⟨fun hxa => Finset.disjoint_left.1 hac hxa hx, fun hxb => Finset.disjoint_left.1 hbc hxb hx⟩
  have k1 : pullU R (sides₃ a b c) (pullU R ![none, some 0, some 1] P.F⁻¹) = (P.cable b c)⁻¹ := by
    rw [cable, ← map_inv]
    refine pullU_pullU_eq R _ _ _ (fun x => ?_) _
    unfold sides sides₃
    have := hmem x
    have := hmem' x
    split_ifs <;> simp_all
  have k2 : pullU R (sides₃ a b c) (pullU R ![some 0, some 1, some 1] P.F⁻¹) =
      (P.cable a (b ∪ c))⁻¹ := by
    rw [cable, ← map_inv]
    refine pullU_pullU_eq R _ _ _ (fun x => ?_) _
    unfold sides sides₃
    simp only [Finset.mem_union]
    split_ifs <;> simp_all
  have k3 : pullU R (sides₃ a b c) (pullU R ![some 0, some 0, some 1] P.F) =
      P.cable (a ∪ b) c := by
    refine pullU_pullU_eq R _ _ _ (fun x => ?_) _
    unfold sides sides₃
    simp only [Finset.mem_union]
    split_ifs <;> simp_all
  have k4 : pullU R (sides₃ a b c) (pullU R ![some 0, some 1, none] P.F) = P.cable a b := by
    refine pullU_pullU_eq R _ _ _ (fun x => ?_) _
    unfold sides sides₃
    split_ifs <;> simp_all
  rw [twisted, map_mul, map_mul, map_mul, map_mul, k1, k2, k3, k4]
  have cA : Commute (pullU R (sides₃ a b c) Φ) (P.tree (FreeMagma.map Sum.inl A)) :=
    P.commute_pullU_tree _ Φ _ (some 0) fun x hx => if_pos hx
  have cB : Commute (pullU R (sides₃ a b c) Φ) (P.tree (FreeMagma.map Sum.inl B)) :=
    P.commute_pullU_tree _ Φ _ (some 1) fun x hx => by
      rw [sides₃, if_neg (hmem x hx), if_pos (show x ∈ b from hx)]
  have cC : Commute (pullU R (sides₃ a b c) Φ) (P.tree (FreeMagma.map Sum.inl C)) :=
    P.commute_pullU_tree _ Φ _ (some 2) fun x hx => by
      rw [sides₃, if_neg (hmem' x hx).1, if_neg (hmem' x hx).2, if_pos (show x ∈ c from hx)]
  have cH : Commute (pullU R (sides₃ a b c) Φ) (P.tree (setLeaf (a ∪ (b ∪ c)) t i)) :=
    (P.commute_tree_setLeaf hi hg _ (fun x hx => by
      simp only [Finset.mem_union, not_or] at hx
      rw [sides₃, if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2]) Φ).symm
  have c1 : Commute (P.cable b c) (P.cable a (b ∪ c)) := by
    refine (commute_pullU_pullU_of_fibre R (sides a (b ∪ c)) (sides b c) 1 (fun x hx => ?_)
      P.F P.F).symm
    have hx' : x ∈ b ∪ c := by
      by_contra h
      rw [Finset.mem_union, not_or] at h
      exact hx (sides_eq_none h.1 h.2)
    rw [sides, if_neg (fun h => Finset.disjoint_left.1 habc h hx'), if_pos hx']
  have c2 : Commute (P.cable (a ∪ b) c) (P.cable a b) := by
    refine commute_pullU_pullU_of_fibre R (sides (a ∪ b) c) (sides a b) 0 (fun x hx => ?_)
      P.F P.F
    have hx' : x ∈ a ∪ b := by
      by_contra h
      rw [Finset.mem_union, not_or] at h
      exact hx (sides_eq_none h.1 h.2)
    rw [sides, if_pos hx']
  have c3 : Commute (P.cable a b) (P.tree (FreeMagma.map Sum.inl C)) :=
    P.commute_pullU_tree _ P.F _ none fun x hx => sides_eq_none (hmem' x hx).1 (hmem' x hx).2
  generalize P.tree (setLeaf (a ∪ (b ∪ c)) t i) = H at cH ⊢
  generalize P.tree (FreeMagma.map Sum.inl A) = TA at cA ⊢
  generalize P.tree (FreeMagma.map Sum.inl B) = TB at cB ⊢
  generalize P.tree (FreeMagma.map Sum.inl C) = TC at cC c3 ⊢
  generalize P.cable b c = p at c1 ⊢
  generalize P.cable a (b ∪ c) = q at c1 ⊢
  generalize P.cable (a ∪ b) c = r at c2 ⊢
  generalize P.cable a b = s at c2 c3 ⊢
  generalize pullU R (sides₃ a b c) Φ = φ at cA cB cC cH ⊢
  have cAll : Commute φ (H * TA * TB * TC) := ((cH.mul_right cA).mul_right cB).mul_right cC
  calc H * (TA * (TB * TC * p) * q) * (p⁻¹ * q⁻¹ * φ * r * s)
      = H * TA * TB * TC * (p * q * p⁻¹ * q⁻¹) * φ * (r * s) := by group
    _ = φ * (H * TA * TB * TC) * (r * s) := by
        rw [c1.eq, show q * p * p⁻¹ * q⁻¹ = 1 by group, mul_one, cAll.eq]
    _ = φ * (H * (TA * TB * (TC * s) * r)) := by rw [c2.eq]; group
    _ = φ * (H * (TA * TB * s * TC * r)) := by rw [← c3.eq]; group

end Bundle

end StandardForms.AssociatorIndependence
