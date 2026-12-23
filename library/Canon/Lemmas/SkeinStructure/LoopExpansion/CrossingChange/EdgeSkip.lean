/-
Levels on more places: runs of levels carried along maps of the places.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPlaces
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPrefix

/-!
# Levels on more places

An element on more edges carries one on fewer edges along one-to-one maps of the top and of the
bottom places when its chords are those of the other moved along the top map and its permutation
fits the two maps.  Levels above places that a map fixes carry themselves, and levels below a pair
of ended edges carry themselves along the map that skips the pair.

## Main definitions

* `SkeinStructure.LoopExpansion.Carries`: one element carries another.
* `SkeinStructure.LoopExpansion.skipPair`: the map of the places that skips two places.

## Main results

* `SkeinStructure.LoopExpansion.Carries.mul`: the composition.
* `SkeinStructure.LoopExpansion.carries_stepEl_of_fix`: a level on fixed places.
* `SkeinStructure.LoopExpansion.carries_steps_skipPair`: levels below a skipped pair.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct
open Function (partialInv)
open Kontsevich (Level)
open Kontsevich.Level.Shape

noncomputable section

namespace SkeinStructure.LoopExpansion

section partialInv

variable {α β γ : Type*}

/-- The partial inverse of a one-to-one map sends exactly the image of a point to it. -/
theorem partialInv_eq_some {f : α → β} (hf : f.Injective) {x : α} {y : β} :
    partialInv f y = some x ↔ f x = y :=
  hf.isPartialInv x y

/-- The partial inverse is undefined outside the range. -/
theorem partialInv_eq_none {f : α → β} (hf : f.Injective) {y : β} :
    partialInv f y = none ↔ y ∉ Set.range f := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp [partialInv_eq_some hf, Set.mem_range]

/-- Partial inverses compose. -/
theorem partialInv_bind {f : α → β} {g : β → γ} (hf : f.Injective) (hg : g.Injective) (y : γ) :
    (partialInv g y).bind (partialInv f) = partialInv (g ∘ f) y := by
  refine Option.ext fun x => ?_
  rw [Option.bind_eq_some_iff, partialInv_eq_some (hg.comp hf)]
  simp only [partialInv_eq_some hg, partialInv_eq_some hf, Function.comp_apply]
  exact ⟨fun ⟨b, hb, hx⟩ => hx.symm ▸ hb, fun h => ⟨f x, h, rfl⟩⟩

/-- The partial inverse of a permutation is its inverse. -/
theorem partialInv_equiv (π : α ≃ β) (y : β) : partialInv π y = some (π.symm y) :=
  (partialInv_eq_some π.injective).2 (π.apply_symm_apply y)

end partialInv

variable {R : Type*} [CommRing R] {N N' N'' : ℕ}

/-- Moving by a permutation what is pulled along a partial inverse. -/
theorem permAut_pullU_partialInv {ι : Type*} [DecidableEq ι] {f : ι → Fin N} (hf : f.Injective)
    (π : Equiv.Perm (Fin N)) (x : (CompletedChordAlgebra R ι)ˣ) :
    permAut R (Fin N) π (pullU R (partialInv f) x) = pullU R (partialInv (π ∘ f)) x := by
  rw [permAut_apply, pullU_pullU]
  refine congrArg (fun g => pullU R g x) (funext fun c => ?_)
  rw [← partialInv_bind hf π.injective, partialInv_equiv]

/-- Elements pulled along partial inverses one after the other. -/
theorem pullU_partialInv_partialInv {ι : Type*} [DecidableEq ι] {f : ι → Fin N}
    {g : Fin N → Fin N'} (hf : f.Injective) (hg : g.Injective)
    (x : (CompletedChordAlgebra R ι)ˣ) :
    pullU R (partialInv g) (pullU R (partialInv f) x) = pullU R (partialInv (g ∘ f)) x :=
  pullU_pullU_eq R _ _ _ (partialInv_bind hf hg) x

/-- An element pulled along a map that fits a one-to-one map of the places. -/
theorem pullU_eq_pullU_partialInv {ι : Type*} [DecidableEq ι] {φ : Fin N → Fin N'}
    (hφ : φ.Injective) {f : Fin N → Option ι} {f' : Fin N' → Option ι}
    (h : ∀ x, f' (φ x) = f x) (h0 : ∀ y, y ∉ Set.range φ → f' y = none)
    (z : (CompletedChordAlgebra R ι)ˣ) :
    pullU R f' z = pullU R (partialInv φ) (pullU R f z) := by
  refine (pullU_pullU_eq R _ _ _ (fun c => ?_) z).symm
  rcases hc : partialInv φ c with _ | x
  · exact (h0 c ((partialInv_eq_none hφ).1 hc)).symm
  · rw [← (partialInv_eq_some hφ).1 hc, h]
    rfl

/-- The element `G'` on `N'` edges carries the element `G` on `N` edges along `φ` on the top
places and `ψ` on the bottom places. -/
structure Carries (φ ψ : Fin N → Fin N') (G : Strands R N) (G' : Strands R N') : Prop where
  /-- The map of the top places is one-to-one. -/
  injective_top : φ.Injective
  /-- The map of the bottom places is one-to-one. -/
  injective_bottom : ψ.Injective
  /-- The chords are those of `G`, moved. -/
  left_eq : G'.left = pullU R (partialInv φ) G.left
  /-- The permutations fit the maps. -/
  right_apply : ∀ x, G'.right (ψ x) = φ (G.right x)

/-- A product carries a product. -/
theorem Carries.mul {φ ψ χ : Fin N → Fin N'} {A B : Strands R N} {A' B' : Strands R N'}
    (hA : Carries φ ψ A A') (hB : Carries ψ χ B B') : Carries φ χ (A * B) (A' * B') where
  injective_top := hA.injective_top
  injective_bottom := hB.injective_bottom
  right_apply x := by
    simp only [mul_right, Equiv.Perm.mul_apply, hB.right_apply, hA.right_apply]
  left_eq := by
    rw [mul_left, mul_left, map_mul, hA.left_eq, hB.left_eq]
    refine congrArg (_ * ·) ?_
    rw [permAut_pullU_partialInv hB.injective_top, permAut_apply R A.right,
      show (fun a => some (A.right.symm a)) = partialInv (A.right : Fin N → Fin N) from
        funext fun a => (partialInv_equiv A.right a).symm,
      pullU_partialInv_partialInv A.right.injective hA.injective_top]
    exact congrArg (fun f => pullU R (partialInv f) B.left) (funext hA.right_apply)

/-- The unit carries the unit. -/
theorem Carries.one {φ : Fin N → Fin N'} (hφ : φ.Injective) :
    Carries φ φ (1 : Strands R N) (1 : Strands R N') :=
  ⟨hφ, hφ, by simp, fun _ => rfl⟩

/-- Chords carry chords. -/
theorem Carries.of_left {φ : Fin N → Fin N'} (hφ : φ.Injective)
    {u : (CompletedChordAlgebra R (Fin N))ˣ} {u' : (CompletedChordAlgebra R (Fin N'))ˣ}
    (hu : u' = pullU R (partialInv φ) u) : Carries φ φ (inl u) (inl u') :=
  ⟨hφ, hφ, by simpa using hu, fun _ => rfl⟩

/-- A permutation carries one that fits. -/
theorem Carries.of_right {φ ψ : Fin N → Fin N'} (hφ : φ.Injective) {π : Equiv.Perm (Fin N)}
    {π' : Equiv.Perm (Fin N')} (hπ : ∀ x, π' (ψ x) = φ (π x)) :
    Carries φ ψ (inr π : Strands R N) (inr π') :=
  ⟨hφ, fun x y hxy => π.injective (hφ (by rw [← hπ, ← hπ, hxy])), by simp, fun x => hπ x⟩

/-! ### Fixed places -/

/-- The image of a place that is not fixed lies beyond the fixed ones. -/
theorem le_apply_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) {x : Fin N}
    (hx : m ≤ x.val) : m ≤ (φ x).val := by
  by_contra hlt
  have he : φ ⟨(φ x).val, by omega⟩ = φ x := Fin.ext (hfix _ (show (φ x).val < m by omega))
  have := congrArg Fin.val (hφ he)
  simp only at this
  omega

/-- Transpositions of fixed places. -/
theorem sw_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) {a : ℕ} (ha : a + 1 < m)
    (x : Fin N) : sw N' a (φ x) = φ (sw N a x) := by
  have haN : a + 1 < N := by omega
  have haN' : a + 1 < N' := by
    have := hfix ⟨a + 1, haN⟩ ha
    simp only at this
    omega
  have e := sw_apply haN x
  refine Fin.ext ?_
  by_cases hx : x.val < m
  · have hlt : (sw N a x).val < m := by rw [e]; split_ifs <;> omega
    rw [sw_apply haN', hfix x hx, hfix _ hlt, e]
  · have := le_apply_of_fix hφ hfix (Nat.not_lt.1 hx)
    rw [sw_fix _ (by omega) (by omega), sw_fix _ (by omega) (by omega)]

/-- Slides of fixed places. -/
theorem slidePerm_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) :
    ∀ (k i : ℕ), i + k + 1 < m → ∀ x, slidePerm N' i k (φ x) = φ (slidePerm N i k x)
  | 0, _, _, _ => rfl
  | k + 1, i, hk, x => by
    show slidePerm N' (i + 1) k (sw N' i (sw N' (i + 1) (φ x))) = _
    rw [sw_of_fix hφ hfix hm (by omega), sw_of_fix hφ hfix hm (by omega),
      slidePerm_of_fix hφ hfix hm k (i + 1) (by omega)]
    rfl

/-- Exchanges of fixed places. -/
theorem flipPerm_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) {a : ℕ} (ha : a + 1 < m)
    (fl : Bool) (x : Fin N) : flipPerm N' a fl (φ x) = φ (flipPerm N a fl x) := by
  cases fl
  · rfl
  · exact sw_of_fix hφ hfix hm ha x

/-- **The permutation of a level on fixed places.** -/
theorem stepPerm_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) (l : Level.Shape)
    (t b : List Bool) {d : ℕ} (hl : 2 * d + l.above.length ≤ m)
    (hl' : 2 * l.deadBelow d + l.below.length ≤ m) (x : Fin N) :
    l.stepPerm N' t b d (φ x) = φ (l.stepPerm N t b d x) := by
  cases l with
  | @crossing pos tr i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos tr i hp
    have hp' : i < tr.length := hp
    exact sw_of_fix hφ hfix hm (by omega) x
  | @cap tr i hp =>
    obtain ⟨e1, e2⟩ := width_cap tr i hp
    have hp' : i < tr.length := hp
    simp only [deadBelow] at hl'
    show flipPerm N' _ _ (slidePerm N' _ _ (φ x)) = φ (flipPerm N _ _ (slidePerm N _ _ x))
    rw [slidePerm_of_fix hφ hfix hm _ _ (by omega), flipPerm_of_fix hφ hfix hm (by omega)]
  | @cup tr i hp =>
    obtain ⟨e1, e2⟩ := width_cup tr i hp
    have hp' : i < tr.length := hp
    show slidePerm N' _ _ (flipPerm N' _ _ (φ x)) = φ (slidePerm N _ _ (flipPerm N _ _ x))
    rw [flipPerm_of_fix hφ hfix hm (by omega), slidePerm_of_fix hφ hfix hm _ _ (by omega)]
  | move rev tr i A B C => rfl

/-- An element pulled to fixed places. -/
theorem pullU_of_fix {ι : Type*} [DecidableEq ι] {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) (g : ℕ → Option ι)
    (hg : ∀ n, m ≤ n → g n = none) (z : (CompletedChordAlgebra R ι)ˣ) :
    pullU R (fun c : Fin N' => g c.val) z =
      pullU R (partialInv φ) (pullU R (fun c : Fin N => g c.val) z) := by
  refine pullU_eq_pullU_partialInv hφ (fun x => ?_) (fun y hy => hg _ ?_) z
  · by_cases hx : x.val < m
    · rw [hfix x hx]
    · rw [hg _ (le_apply_of_fix hφ hfix (Nat.not_lt.1 hx)), hg _ (Nat.not_lt.1 hx)]
  · by_contra hlt
    exact hy ⟨⟨y.val, by omega⟩, Fin.ext (hfix _ (Nat.not_le.1 hlt))⟩

/-! ### Skipping a pair -/

/-- The map of the places that skips the two places `m` and `m + 1`. -/
def skipPair (m : ℕ) (x : Fin N) : Fin (N + 2) :=
  ⟨if x.val < m then x.val else x.val + 2, by split_ifs <;> omega⟩

/-- The places below the skipped pair stay. -/
theorem val_skipPair_of_lt {m : ℕ} {x : Fin N} (hx : x.val < m) : (skipPair m x).val = x.val :=
  if_pos hx

/-- The places beyond move by two. -/
theorem val_skipPair_of_le {m : ℕ} {x : Fin N} (hx : m ≤ x.val) :
    (skipPair m x).val = x.val + 2 :=
  if_neg (by omega)

/-- Skipping a pair is one-to-one. -/
theorem skipPair_injective (m : ℕ) : (skipPair (N := N) m).Injective := by
  intro x y h
  have h := congrArg Fin.val h
  simp only [skipPair] at h
  exact Fin.ext (by split_ifs at h <;> omega)

/-- Only the skipped places are left out, and the places above the others. -/
theorem lt_of_notMem_range_skipPair {m : ℕ} {y : Fin (N + 2)}
    (hy : y ∉ Set.range (skipPair (N := N) m)) : y.val < m + 2 := by
  by_contra hlt
  exact hy ⟨⟨y.val - 2, by omega⟩, Fin.ext (by
    rw [val_skipPair_of_le (show m ≤ y.val - 2 by omega)]
    show y.val - 2 + 2 = y.val
    omega)⟩

/-- Transpositions beyond the skipped pair. -/
theorem sw_skipPair {m a : ℕ} (ha : m ≤ a) (x : Fin N) :
    sw (N + 2) (a + 2) (skipPair m x) = skipPair m (sw N a x) := by
  by_cases hN : a + 1 < N
  · have e := sw_apply hN x
    refine Fin.ext ?_
    rw [sw_apply (by omega)]
    simp only [skipPair, e]
    split_ifs <;> omega
  · rw [show sw N a = 1 by unfold sw; rw [dif_neg (by omega)],
      show sw (N + 2) (a + 2) = 1 by unfold sw; rw [dif_neg (by omega)]]
    rfl

/-- Slides beyond the skipped pair. -/
theorem slidePerm_skipPair {m : ℕ} :
    ∀ (k i : ℕ), m ≤ i → ∀ x : Fin N,
      slidePerm (N + 2) (i + 2) k (skipPair m x) = skipPair m (slidePerm N i k x)
  | 0, _, _, _ => rfl
  | k + 1, i, hi, x => by
    show slidePerm (N + 2) (i + 1 + 2) k (sw (N + 2) (i + 2) (sw (N + 2) (i + 1 + 2) _)) = _
    rw [sw_skipPair (by omega), sw_skipPair hi, slidePerm_skipPair k (i + 1) (by omega)]
    rfl

/-- Exchanges beyond the skipped pair. -/
theorem flipPerm_skipPair {m a : ℕ} (ha : m ≤ a) (fl : Bool) (x : Fin N) :
    flipPerm (N + 2) (a + 2) fl (skipPair m x) = skipPair m (flipPerm N a fl x) := by
  cases fl
  · rfl
  · exact sw_skipPair ha x

/-- **The permutation of a level below a skipped pair.** -/
theorem stepPerm_skipPair {m : ℕ} (l : Level.Shape) (t b : List Bool) {d : ℕ} (hd : m ≤ 2 * d)
    (x : Fin N) :
    l.stepPerm (N + 2) t b (d + 1) (skipPair m x) = skipPair m (l.stepPerm N t b d x) := by
  have e : ∀ j, 2 * (d + 1) + j = 2 * d + j + 2 := fun j => by omega
  have e0 : 2 * (d + 1) = 2 * d + 2 := by omega
  cases l with
  | @crossing pos tr i hp =>
    show sw (N + 2) (2 * (d + 1) + i) _ = _
    rw [e, sw_skipPair (by omega)]
    rfl
  | @cap tr i hp =>
    show flipPerm (N + 2) (2 * (d + 1) + (tr.length - 1)) _
      (slidePerm (N + 2) (2 * (d + 1) + i) _ _) = _
    rw [e, e, slidePerm_skipPair _ _ (by omega), flipPerm_skipPair (by omega)]
    rfl
  | @cup tr i hp =>
    show slidePerm (N + 2) (2 * (d + 1)) _ (flipPerm (N + 2) (2 * (d + 1)) _ _) = _
    rw [e0, flipPerm_skipPair hd, slidePerm_skipPair _ _ hd]
    rfl
  | move rev tr i A B C => rfl

/-- An element pulled beyond a skipped pair. -/
theorem pullU_skipPair {ι : Type*} [DecidableEq ι] {m a : ℕ} (ha : m ≤ a) (g : ℕ → Option ι)
    (g' : ℕ → Option ι) (hlt : ∀ n, n < a → g n = none) (hlt' : ∀ n, n < a + 2 → g' n = none)
    (hg : ∀ n, g' (n + 2) = g n) (z : (CompletedChordAlgebra R ι)ˣ) :
    pullU R (fun c : Fin (N + 2) => g' c.val) z =
      pullU R (partialInv (skipPair (N := N) m)) (pullU R (fun c : Fin N => g c.val) z) := by
  refine pullU_eq_pullU_partialInv (skipPair_injective m) (fun x => ?_)
    (fun y hy => hlt' _ (by have := lt_of_notMem_range_skipPair hy; omega)) z
  by_cases hx : x.val < m
  · rw [val_skipPair_of_lt hx, hlt _ (by omega), hlt' _ (by omega)]
  · rw [val_skipPair_of_le (Nat.not_lt.1 hx), hg]

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)

/-- The chords of a level on fixed places. -/
theorem chordsEl_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) (l : Level.Shape) {d : ℕ}
    (hl : 2 * d + l.above.length ≤ m) :
    l.chordsEl h N' d = pullU R (partialInv φ) (l.chordsEl h N d) := by
  cases l with
  | @crossing pos tr i hp =>
    obtain ⟨e1, -⟩ := width_crossing pos tr i hp
    have hp' : i < tr.length := hp
    have key : rPair (R := R) N' (2 * d + i) = pullU R (partialInv φ) (rPair N (2 * d + i)) :=
      pullU_of_fix hφ hfix hm
        (fun n => if n = 2 * d + i then some 0 else if n = 2 * d + i + 1 then some 1 else none)
        (fun n hn => by rw [if_neg (by omega), if_neg (by omega)]) _
    cases pos <;> simp [chordsEl, key]
  | cap tr i => simp [chordsEl]
  | cup tr i => simp [chordsEl]
  | @move rev tr i A B C hp =>
    obtain ⟨e1, -⟩ := width_move rev tr i A B C hp
    have hp' : i < tr.length := hp
    have key : assocAt h N' (2 * d + i) A.length B.length C.length =
        pullU R (partialInv φ) (assocAt h N (2 * d + i) A.length B.length C.length) :=
      pullU_of_fix hφ hfix hm
        (fun n => if n < 2 * d + i then none else if n < 2 * d + i + A.length then some 0
          else if n < 2 * d + i + A.length + B.length then some 1
          else if n < 2 * d + i + A.length + B.length + C.length then some 2 else none)
        (fun n hn => by
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]) _
    cases rev <;> simp [chordsEl, key]

/-- The chords of a level beyond a skipped pair. -/
theorem chordsEl_skipPair {m : ℕ} (l : Level.Shape) {d : ℕ} (hd : m ≤ 2 * d) :
    l.chordsEl h (N + 2) (d + 1) =
      pullU R (partialInv (skipPair (N := N) m)) (l.chordsEl h N d) := by
  cases l with
  | @crossing pos tr i hp =>
    have key : rPair (R := R) (N + 2) (2 * (d + 1) + i) =
        pullU R (partialInv (skipPair (N := N) m)) (rPair N (2 * d + i)) :=
      pullU_skipPair (a := 2 * d + i) (by omega)
        (fun n => if n = 2 * d + i then some 0 else if n = 2 * d + i + 1 then some 1 else none)
        (fun n => if n = 2 * (d + 1) + i then some 0
          else if n = 2 * (d + 1) + i + 1 then some 1 else none)
        (fun n hn => by rw [if_neg (by omega), if_neg (by omega)])
        (fun n hn => by rw [if_neg (by omega), if_neg (by omega)])
        (fun n => by split_ifs <;> first | rfl | omega) _
    cases pos <;> simp [chordsEl, key]
  | cap tr i => simp [chordsEl]
  | cup tr i => simp [chordsEl]
  | @move rev tr i A B C hp =>
    have key : assocAt h (N + 2) (2 * (d + 1) + i) A.length B.length C.length =
        pullU R (partialInv (skipPair (N := N) m))
          (assocAt h N (2 * d + i) A.length B.length C.length) :=
      pullU_skipPair (a := 2 * d + i) (by omega)
        (fun n => if n < 2 * d + i then none else if n < 2 * d + i + A.length then some 0
          else if n < 2 * d + i + A.length + B.length then some 1
          else if n < 2 * d + i + A.length + B.length + C.length then some 2 else none)
        (fun n => if n < 2 * (d + 1) + i then none else if n < 2 * (d + 1) + i + A.length
          then some 0
          else if n < 2 * (d + 1) + i + A.length + B.length then some 1
          else if n < 2 * (d + 1) + i + A.length + B.length + C.length then some 2 else none)
        (fun n hn => by rw [if_pos hn])
        (fun n hn => by rw [if_pos (by omega)])
        (fun n => by split_ifs <;> first | rfl | omega) _
    cases rev <;> simp [chordsEl, key]

/-- **A level on fixed places.** -/
theorem carries_stepEl_of_fix {φ : Fin N → Fin N'} (hφ : φ.Injective) {m : ℕ}
    (hfix : ∀ x : Fin N, x.val < m → (φ x).val = x.val) (hm : m ≤ N) (l : Level.Shape)
    {t b t' b' : List Bool} {d : ℕ} (hl : 2 * d + l.above.length ≤ m)
    (hl' : 2 * l.deadBelow d + l.below.length ≤ m)
    (ht : l.stepPerm N' t' b' d = l.stepPerm N' t b d) :
    Carries φ φ (l.stepEl h N t b d) (l.stepEl h N' t' b' d) :=
  (Carries.of_left hφ (chordsEl_of_fix h hφ hfix hm l hl)).mul
    (Carries.of_right hφ fun x => by rw [ht, stepPerm_of_fix hφ hfix hm l t b hl hl'])

/-- **Levels below a skipped pair of ended edges.** -/
theorem carries_steps_skipPair {m : ℕ} (ls : List Level.Shape) (o : List (List Bool)) (d : ℕ)
    (hd : m ≤ 2 * d) :
    Carries (skipPair (N := N) m) (skipPair m) (steps h N ls o d)
      (steps h (N + 2) ls o (d + 1)) := by
  induction ls generalizing o d with
  | nil => exact Carries.one (skipPair_injective m)
  | cons l ls ih =>
    have e : l.deadBelow (d + 1) = l.deadBelow d + 1 := by cases l <;> rfl
    have hmono : d ≤ l.deadBelow d := by cases l <;> simp [deadBelow]
    rw [steps, steps, e]
    refine Carries.mul ?_ (ih _ _ (by omega))
    exact (Carries.of_left (skipPair_injective m) (chordsEl_skipPair h l hd)).mul
      (Carries.of_right (skipPair_injective m) fun x => stepPerm_skipPair l _ _ hd x)

end SkeinStructure.LoopExpansion

end
