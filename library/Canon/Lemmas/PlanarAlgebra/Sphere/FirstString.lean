/-
The partition function of a spherical planar algebra when a string is led around.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.LabelledTangle
import Canon.PlanarAlgebra.Basic

/-!
# A string of a closed network is led around

A closed labelled network is cut along a row of strings. A planar algebra is spherical exactly when
the partition function is unchanged when the first string of any such row is led around both parts
of the network.
-/

universe u v w

namespace PlanarAlgebraB

open Checks.LabelledTangle

variable {L : ℕ → Type u} {s : Bool} {a b j n : ℕ} {q p x : List (Slice L)}

/-- The list `x` of slices with its first string led around it. -/
def ledAround (x : List (Slice L)) : List (Slice L) :=
  Slice.cap 0 :: (x.map (Slice.shift 1) ++ [Slice.cup 0])

/-- A list of slices stays valid when its first string is led around it; the shading on the left
changes. -/
theorem Valid.ledAround (h : Valid s a x b) : Valid (!s) a (ledAround x) b := by
  have h₁ : Valid (!s) (1 + a + 1) (x.map (Slice.shift 1)) (1 + b + 1) :=
    Valid.shift (i := 1) (by rwa [shade, shade, Bool.not_not]) 1
  refine ⟨Nat.zero_le a, (h₁.cast (by show 1 + a + 1 = a - 0 + 2; omega) rfl).append ⟨?_, ?_⟩⟩
  · show 0 + 2 ≤ 1 + b + 1
    omega
  · show 1 + b + 1 - 2 + 0 = b
    omega

/-- The tangle whose closure around the right has the first string led around. -/
def hopTangle (q p : List (Slice L)) : List (Slice L) :=
  q.map (Slice.shift 1) ++ [Slice.cup 0, Slice.cap 0] ++ p.map (Slice.shift 1)

/-- The slices of this tangle fit; it has one string. -/
theorem valid_hopTangle (hq : Valid s 0 q (n + 1)) (hp : Valid s (n + 1) p 0) :
    Valid (!s) 1 (hopTangle q p) 1 := by
  have h : Valid (L := L) (!s) (n + 1 + 1) [Slice.cup 0, Slice.cap 0] (n + 1 + 1) :=
    ⟨Nat.le_add_left 2 n, Nat.zero_le _, rfl⟩
  have hq' := hq.shift_left 1
  rw [Nat.zero_add] at hq'
  exact (hq'.append h).append (hp.shift_left 1)

/-- The closure around the left of the tangle is the given network. -/
theorem redB_ledAround_hopTangle (q p : List (Slice L)) :
    RedB (ledAround (hopTangle q p)) (q ++ p) := by
  have h₁ : Valid (L := L) true 0 [Slice.cap 0] 2 := ⟨le_rfl, rfl⟩
  have h₂ : Valid (L := L) true 2 [Slice.cup 0] 0 := ⟨le_rfl, rfl⟩
  have e₁ : RedB ([Slice.cap 0] ++ (q.map (Slice.shift 2)) ++ [Slice.cup 1]) q :=
    (RedB.at (redB_up (p := 0) h₁ q rfl rfl) [] [Slice.cup 1] (by simp [Slice.shift_cap]) rfl).trans
      (RedB.at (redB_snake ⟨0, Or.inl rfl⟩) q [] (by simp [map_shift_zero, Slice.shift_cap])
        (by simp))
  have e₂ : RedB ([Slice.cap 1] ++ (p.map (Slice.shift 2)) ++ [Slice.cup 0]) p :=
    (RedB.at (redB_down (p := 0) h₂ p rfl rfl) [Slice.cap 1] []
      (by simp [Slice.shift_cup]) rfl).trans
      (RedB.at (redB_snake ⟨0, Or.inr rfl⟩) [] p (by simp [map_shift_zero, Slice.shift_cup])
        (by simp))
  refine RedB.at (e₁.append e₂) [] [] ?_ (by simp)
  simp [ledAround, hopTangle, map_shift_map_shift, Slice.shift_cap, Slice.shift_cup,
    -List.map_map]

/-- The first string of a cap and of what is below it is led around. -/
theorem redB_ledAround_cap (h : Valid s 1 x 1) :
    RedB (ledAround [Slice.cap 0] ++ ledAround (x ++ [Slice.cup 0])) (ledAround x) := by
  have h₁ : Valid (!s) 0 (Slice.cap 0 :: x.map (Slice.shift 1)) 2 := ⟨le_rfl, h.shift_left 1⟩
  refine (RedB.at (redB_snake ⟨0, Or.inr rfl⟩) [Slice.cap 0]
    (Slice.cap 0 :: x.map (Slice.shift 1) ++ [Slice.cup 1, Slice.cup 0]) ?_ rfl).trans
    ((RedB.at (redB_down (p := 0) h₁ [Slice.cap 0] rfl rfl) [] [Slice.cup 1, Slice.cup 0] ?_
      rfl).trans (RedB.at (redB_snake ⟨1, Or.inr rfl⟩) (Slice.cap 0 :: x.map (Slice.shift 1))
        [Slice.cup 0] ?_ ?_))
  · simp [ledAround, Slice.shift_cap, Slice.shift_cup]
  · simp only [map_shift_zero]
    simp [Slice.shift_cap]
  · simp only [map_shift_zero]
    simp [Slice.shift_cap]
  · simp [ledAround]

section Presentation

variable {K : Type w} {P : ℕ → Type v} [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- The partition function has one value on lists of slices that reduce to one another. -/
theorem partitionFunction_eq_of_redB {s s' : Bool} (hs : s = s') {w w' : List (Slice L)}
    (h : RedB w w') (hw : Valid s 0 w 0) (hw' : Valid s' 0 w' 0) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) =
      Φ.partitionFunction s' (MonoidAlgebra.of K _ (TangleB.ofWord w' hw')) := by
  subst hs
  rw [(h s 0 0 hw).ofWord_eq hw hw']

/-- **A presentation is spherical exactly when the first string of any row of a closed network may
be led around both parts of the network.** -/
theorem Presentation.isSpherical_iff_ledAround :
    Φ.IsSpherical ↔ ∀ (s : Bool) (n : ℕ) (q p : List (Slice L)) (hq : Valid s 0 q (n + 1))
      (hp : Valid s (n + 1) p 0), Φ.partitionFunction (!s)
        (MonoidAlgebra.of K _ (TangleB.ofWord (ledAround q ++ ledAround p)
          (hq.ledAround.append hp.ledAround))) =
      Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord (q ++ p) (hq.append hp))) := by
  constructor
  · intro h s n q p hq hp
    have hT := valid_hopTangle hq hp
    refine (partitionFunction_eq_of_redB rfl ?_ _ _).trans ((h (!s) (TangleB.ofWord _ hT)).trans
      (partitionFunction_eq_of_redB (Bool.not_not s) (redB_ledAround_hopTangle q p) _ _))
    exact RedB.at (RedB.refl []) [] _ rfl (by simp [ledAround, hopTangle])
  · intro h s T
    obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep T
    have hq : Valid (L := L) s 0 [Slice.cap 0] (1 + 1) := ⟨le_rfl, rfl⟩
    have hp : Valid s (1 + 1) (x ++ [Slice.cup 0]) 0 := (hx.add_right 1).append ⟨le_rfl, rfl⟩
    exact (h s 1 _ _ hq hp).symm.trans
      (partitionFunction_eq_of_redB rfl (redB_ledAround_cap hx) _ _)

/-- The first strings of a row of a closed network are led around one after the other. -/
theorem Presentation.IsSpherical.partitionFunction_ledAround_iterate (h : Φ.IsSpherical)
    (hq : Valid s 0 q n) (hp : Valid s n p 0) (hj : j ≤ n) :
    ∃ (hq' : Valid (shade s j) 0 (ledAround^[j] q) n)
      (hp' : Valid (shade s j) n (ledAround^[j] p) 0),
      Φ.partitionFunction (shade s j) (MonoidAlgebra.of K _
        (TangleB.ofWord (ledAround^[j] q ++ ledAround^[j] p) (hq'.append hp'))) =
      Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord (q ++ p) (hq.append hp))) := by
  induction j with
  | zero => exact ⟨hq, hp, rfl⟩
  | succ j ih =>
    obtain ⟨hq', hp', h₁⟩ := ih (by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    simp only [Function.iterate_succ_apply']
    exact ⟨hq'.ledAround, hp'.ledAround, (isSpherical_iff_ledAround.1 h _ n _ _ hq' hp').trans h₁⟩

end Presentation

end PlanarAlgebraB

namespace Checks.LabelledTangle

open ShadedPlanar FurtherNotions.PlanarIsotopy

variable {ι : Type} {L : ℕ → Type u} {X : ι → Colour} {Y : Colour} {f : ι → Sigma L}
  {w u₁ u₂ : List (Slice ι)} {j n : ℕ}

/-- Isotopic lists of slices are valid for the same shadings. -/
theorem valid_iff_of_isoIn {s : Bool} {a b : ℕ} {w w' : List (Slice ι)} (h : IsoIn X a b w w') :
    Valid X s a w b ↔ Valid X s a w' b := by
  induction h with
  | rel w w' h =>
    rw [valid_iff, valid_iff, isShaded_iff_of_step h.2.2]
    exact and_congr_left fun _ => iff_of_true h.1 h.2.1
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Lists of slices that are isotopic to a picture are pictures. -/
theorem exists_picture_of_isoIn {T : Picture X Y} (h : IsoIn X 0 (2 * Y.2) w T.word) :
    ∃ T' : Picture X Y, T'.word = w ∧ Isotopic T' T :=
  ⟨⟨w, (valid_iff_of_isoIn h).2 T.valid, h.perm_discs.nodup_iff.2 T.nodup,
    fun i => h.perm_discs.mem_iff.2 (T.mem i)⟩, rfl, isotopic_iff.2 h⟩

/-- A picture moved to the right is read in the same way. -/
theorem down_sh (p : ℕ) (w : List (Slice ι)) : down X (sh p w) = sh p (down X w) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [sh_cons, down_cons, down_cons, ih, sh_append]
    refine congrArg _ ?_
    have h := downSlice_setPos (X := X) g p g.pos
    rwa [setPos_pos] at h

/-- If the first strings of a picture are led around it, they are led around the labelled tangle. -/
theorem label_down_turnBy (f : ι → Sigma L) (w : List (Slice ι)) (j : ℕ) :
    label f (down (colour f) (turnBy j w)) =
      PlanarAlgebraB.ledAround^[j] (label f (down (colour f) w)) := by
  induction j with
  | zero => rw [turnBy_zero]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.add_comm, turnBy_add]
    generalize turnBy j w = w
    simp [turnBy, mins, maxes, down_cons, down_append, down_sh, label_append, label_sh,
      PlanarAlgebraB.ledAround]
    rfl

section Presentation

variable {K : Type w} {P : ℕ → Type v} [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : PlanarAlgebraB.Presentation K L P incl}

/-- **The partition function of a spherical planar algebra when a region of a closed picture becomes
the outer region.** -/
theorem partitionFunction_undraw_eq (hΦ : Φ.IsSpherical) {s s' : Bool}
    {T : Picture (colour f) (s, 0)} {T' : Picture (colour f) (s', 0)} (hT : T.word = u₁ ++ u₂)
    (hu : Runs (colour f) 0 u₁ n) (hj : j ≤ n) (hs : s' = shade s j)
    (h : IsoIn (colour f) 0 0 (turnBy j u₁ ++ turnBy j u₂) T'.word) :
    Φ.partitionFunction s' (MonoidAlgebra.of K _ (PlanarAlgebraB.TangleB.ofWord
      (undraw f 0 0 T'.word) (valid_undraw T'.valid))) =
    Φ.partitionFunction s (MonoidAlgebra.of K _ (PlanarAlgebraB.TangleB.ofWord
      (undraw f 0 0 T.word) (valid_undraw T.valid))) := by
  obtain ⟨T₁, hT₁, hi⟩ := exists_picture_of_isoIn (T := T') h
  obtain ⟨h₁, h₂⟩ := valid_iff.1 (hT ▸ T.valid)
  obtain ⟨n', hu₁, hu₂⟩ := h₁.of_append
  obtain rfl : n' = n := hu₁.eq hu
  obtain ⟨h₃, h₄⟩ := isShaded_append.1 h₂
  obtain ⟨hq, hp, h₅⟩ := hΦ.partitionFunction_ledAround_iterate
    (valid_down (valid_iff.2 ⟨hu₂, h₄⟩) 0) (valid_down (valid_iff.2 ⟨hu₁, h₃⟩) 0) hj
  rw [← shade_eq] at hs
  subst hs
  rw [← (isotopicB_undraw (a := 0) (b := 0) rfl hi).ofWord_eq (valid_undraw T₁.valid)]
  convert h₅ using 5
  · rw [undraw, hT₁, down_append, label_append, label_down_turnBy, label_down_turnBy]
    rfl
  · rw [undraw, hT, down_append, label_append]
    rfl

end Presentation

end Checks.LabelledTangle
