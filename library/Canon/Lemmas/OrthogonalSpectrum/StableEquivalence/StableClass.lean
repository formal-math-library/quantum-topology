import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing
import Canon.Topology.Category.DeltaGenerated.Quillen.Pi

/-!
# Maps of orthogonal spectra that are bijective on stable homotopy groups

An element of the stable homotopy group `π_kX` is the class of an element of some `π_d(Xₙ)` with
`k = d - n`, and two elements of `π_d(Xₙ)` have the same class when some stabilisations of them
agree. Hence a map is bijective on all stable homotopy groups when it is so after stabilisation.

## Main results

* `OrthogonalSpectrum.bijective_naiveMap_iff`: bijectivity on all stable homotopy groups.
-/

open CategoryTheory Limits FurtherTheory ComplementaryLemmas.OrthogonalPairing DeltaGeneratedQuillen

noncomputable section

namespace OrthogonalSpectrum

variable {X Y Z : OrthogonalSpectrum.{0}} {d e n m : ℕ} {k : ℤ}

/-- The set `π_d(Xₙ)`. -/
abbrev LevelClass (X : OrthogonalSpectrum.{0}) (d n : ℕ) : Type :=
  HomotopyGroup (Fin d) (X.X n) (X.base n)

/-- The map of levels of a map of spectra. -/
abbrev levelHom (f : X ⟶ Y) (n : ℕ) : C(X.X n, Y.X n) :=
  ⟨f.f n, f.continuous_f n⟩

/-- The map `π_d(Xₙ) → π_d(Yₙ)` of a map of spectra. -/
def levelMap (f : X ⟶ Y) (x : LevelClass X d n) : LevelClass Y d n :=
  piMap (levelHom f n) (f.f_base n) d x

theorem levelMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : LevelClass X d n) :
    levelMap (f ≫ g) x = levelMap g (levelMap f x) := by
  induction x using Quotient.inductionOn
  rfl

theorem levelMap_stabMap (f : X ⟶ Y) (x : LevelClass X d n) :
    levelMap f (stabMap x) = stabMap (levelMap f x) := by
  induction x using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (mapLoop_stabilize f p)

/-- The iterated stabilisations of an element of `π_d(Xₙ)`. -/
def stabs (x : LevelClass X d n) : ∀ i, LevelClass X (d + i) (n + i)
  | 0 => x
  | i + 1 => stabMap (stabs x i)

theorem levelMap_stabs (f : X ⟶ Y) (x : LevelClass X d n) :
    ∀ i, levelMap f (stabs x i) = stabs (levelMap f x) i
  | 0 => rfl
  | i + 1 => (levelMap_stabMap f _).trans (congrArg stabMap (levelMap_stabs f x i))

theorem naiveClass_stabs (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n) (x : LevelClass X d n) :
    ∀ i, X.naiveClass k (d := d + i) (e := n + i) (by omega) (by omega) (stabs x i) =
      X.naiveClass k hd hn x
  | 0 => rfl
  | i + 1 => (naiveClass_stabMap X k _ _ _ _ _).trans (naiveClass_stabs hd hn x i)

theorem naiveMap_naiveClass' (f : X ⟶ Y) (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (x : LevelClass X d n) :
    naiveMap f k (X.naiveClass k hd hn x) = Y.naiveClass k hd hn (levelMap f x) := by
  induction x using Quotient.inductionOn with
  | h p => exact naiveMap_naiveClass f hd hn p

/-- The maps of the sequence `π_d(Xₙ)` are the iterated stabilisations. -/
theorem naiveLevels_map_add (X : OrthogonalSpectrum.{0}) (k : ℤ) {i : ℕ}
    (x : LevelClass X (k.toNat + i + 2) ((-k).toNat + i + 2)) (m : ℕ) (f : i ⟶ i + m) :
    HEq ((X.naiveLevels k).map f (Additive.ofMul x : (X.naiveLevels k).obj i)) (stabs x m) := by
  induction m with
  | zero =>
    obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id]
    rfl
  | succ m ih =>
    obtain rfl : f = homOfLE (Nat.le_add_right i m) ≫ homOfLE (Nat.le_succ (i + m)) :=
      Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_comp]
    have key : ∀ {a b a' b' : ℕ} (_ : a = b) (_ : a' = b') (x : LevelClass X a a')
        (y : LevelClass X b b'), HEq x y → HEq (stabMap x) (stabMap y) := by
      rintro _ _ _ _ rfl rfl x y h
      rw [eq_of_heq h]
    exact (heq_of_eq (naiveLevels_map_succ X k (i + m) _)).trans
      (key (show k.toNat + (i + m) + 2 = k.toNat + i + 2 + m by omega)
        (show (-k).toNat + (i + m) + 2 = (-k).toNat + i + 2 + m by omega) _ _
        (ih (homOfLE (Nat.le_add_right i m))))

/-- Two elements of `π_d(Xₙ)` have the same stable class exactly when some iterated stabilisations
of them agree. -/
theorem naiveClass_eq_iff (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    {x y : LevelClass X d n} :
    X.naiveClass k hd hn x = X.naiveClass k hd hn y ↔ ∃ i, stabs x i = stabs y i := by
  refine ⟨fun h => ?_, fun ⟨i, h⟩ => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = (-k).toNat + j + 2 := ⟨n - ((-k).toNat + 2), by omega⟩
    obtain rfl : d = k.toNat + j + 2 := by omega
    obtain ⟨l, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq (X.naiveLevels k)
      (Additive.ofMul x) (Additive.ofMul y)
      (((naiveClass_eq X k j hd hn x).symm.trans h).trans (naiveClass_eq X k j hd hn y))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    obtain rfl : f = g := Subsingleton.elim _ _
    exact ⟨m, eq_of_heq ((naiveLevels_map_add X k x m f).symm.trans
      ((heq_of_eq hfg).trans (naiveLevels_map_add X k y m f)))⟩
  · rw [← naiveClass_stabs hd hn x i, ← naiveClass_stabs hd hn y i, h]

/-- Every element of `π_kX` is the class of an element of `π_{d+i}(X_{n+i})` for some `i`. -/
theorem exists_naiveClass_add (hd : (d : ℤ) = k + n) (z : X.naiveHomotopyGroup k) :
    ∃ (i : ℕ) (hn : (-k).toNat + 2 ≤ n + i) (x : LevelClass X (d + i) (n + i)),
      X.naiveClass k (by omega) hn x = z := by
  obtain ⟨a, b, ha, hb, p, rfl⟩ := exists_naiveClass z
  have key : ∀ {a b a' b' : ℕ} (h : a = b) (h' : a' = b') (ha : (a : ℤ) = k + a')
      (hb : (-k).toNat + 2 ≤ a') (x : LevelClass X a a'), ∃ y : LevelClass X b b',
        X.naiveClass k (h ▸ h' ▸ ha) (h' ▸ hb) y = X.naiveClass k ha hb x := by
    rintro _ _ _ _ rfl rfl ha hb x
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := key (show a + n = d + b by omega) (Nat.add_comm b n) (by omega) (by omega)
    (stabs (⟦p⟧ : LevelClass X a b) n)
  exact ⟨b, by omega, y, hy.trans (naiveClass_stabs ha hb _ n)⟩

theorem stabs_stabs (x : LevelClass X d n) (i : ℕ) :
    ∀ j, HEq (stabs (stabs x i) j) (stabs x (i + j))
  | 0 => HEq.rfl
  | j + 1 => by
    have key : ∀ {a b a' b' : ℕ} (_ : a = b) (_ : a' = b') (x : LevelClass X a a')
        (y : LevelClass X b b'), HEq x y → HEq (stabMap x) (stabMap y) := by
      rintro _ _ _ _ rfl rfl x y h
      rw [eq_of_heq h]
    exact key (Nat.add_assoc d i j) (Nat.add_assoc n i j) _ _ (stabs_stabs x i j)

/-- A map is bijective on all stable homotopy groups exactly when, after stabilisation, it is
surjective and injective on the sets `π_d(Xₙ)`. -/
theorem bijective_naiveMap_iff (f : X ⟶ Y) :
    (∀ k : ℤ, Function.Bijective (naiveMap f k)) ↔
      (∀ (d n : ℕ) (y : LevelClass Y d n), ∃ i x, levelMap f x = stabs y i) ∧
        ∀ (d n : ℕ) (x x' : LevelClass X d n), levelMap f x = levelMap f x' →
          ∃ i, stabs x i = stabs x' i := by
  refine ⟨fun h => ⟨fun d n y => ?_, fun d n x x' hx => ?_⟩, fun ⟨hs, hi⟩ k => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (h ((d : ℤ) - n)).2 (Y.naiveClass _ (d := d + 2) (e := n + 2)
      (by omega) (by omega) (stabs y 2))
    obtain ⟨i, hn, x, rfl⟩ := exists_naiveClass_add (d := d + 2) (n := n + 2) (by omega) z
    rw [naiveMap_naiveClass', ← naiveClass_stabs _ _ (stabs y 2) i, naiveClass_eq_iff] at hz
    obtain ⟨j, hj⟩ := hz
    have key : ∀ {a b a' b' : ℕ} (_ : a = b) (_ : a' = b') (y : LevelClass Y a a')
        (y' : LevelClass Y b b'), HEq y y' → (∃ x, levelMap f x = y) → ∃ x, levelMap f x = y' := by
      rintro _ _ _ _ rfl rfl y y' h
      rw [eq_of_heq h]
      exact id
    exact ⟨2 + (i + j), key (by omega) (by omega) _ _ ((stabs_stabs _ i j).trans
      (stabs_stabs y 2 (i + j))) ⟨stabs x j, (levelMap_stabs f x j).trans hj⟩⟩
  · have hc : X.naiveClass ((d : ℤ) - n) (d := d + 2) (e := n + 2) (by omega) (by omega)
        (stabs x 2) = X.naiveClass _ (by omega) (by omega) (stabs x' 2) := (h _).1 (by
      rw [naiveMap_naiveClass', naiveMap_naiveClass', levelMap_stabs, levelMap_stabs, hx])
    obtain ⟨i, hi⟩ := (naiveClass_eq_iff _ _).1 hc
    exact ⟨2 + i, eq_of_heq ((stabs_stabs x 2 i).symm.trans
      ((heq_of_eq hi).trans (stabs_stabs x' 2 i)))⟩
  · intro z z' h
    obtain ⟨d, n, hd, hn, x, rfl⟩ := exists_naiveClass z
    obtain ⟨i, hi', x', rfl⟩ := exists_naiveClass_add hd z'
    have hx := naiveClass_stabs hd hn ⟦x⟧ i
    refine hx.symm.trans ?_
    rw [← hx, naiveMap_naiveClass', naiveMap_naiveClass', naiveClass_eq_iff] at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨l, hl⟩ := hi _ _ _ _ ((levelMap_stabs f _ j).trans (hj.trans
      (levelMap_stabs f x' j).symm))
    refine (naiveClass_stabs _ _ _ j).symm.trans (Eq.trans ?_ (naiveClass_stabs _ _ x' j))
    exact (naiveClass_eq_iff _ _).2 ⟨l, hl⟩
  · intro z
    obtain ⟨d, n, hd, hn, y, rfl⟩ := exists_naiveClass z
    obtain ⟨i, x, hx⟩ := hs d n ⟦y⟧
    refine ⟨X.naiveClass k (by omega) (by omega) x, (naiveMap_naiveClass' _ _ _ _).trans ?_⟩
    exact (congrArg _ hx).trans (naiveClass_stabs _ _ _ i)

end OrthogonalSpectrum
