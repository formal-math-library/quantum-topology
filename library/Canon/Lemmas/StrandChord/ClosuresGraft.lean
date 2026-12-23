/-
The closure of two factors on disjoint strands as a graft.
-/
import Canon.Lemmas.ChordDiagram.Graft
import Canon.Lemmas.StrandChord.ClosuresBead
import Canon.Lemmas.StrandChord.StrandLettersRaw

/-!
# Closures as grafts

Let an element `X` on the strands `ι` and an element `Y` on the strands `κ` be placed on disjoint
sets of strands, and let the strands be closed to circles such that, the other strands left out,
the strands of `X` run in the order of a closure of `X` to `k` circles, except that those of one
circle of a closure of `Y` to two circles are put into the `i`-th circle, and those of the other
circle form a new last circle.  Then the closure of the product is the graft, into the `i`-th
circle, of the closure of `Y` into that of `X`.

## Main results

* `StrandChord.ChordAlgebra.closures_pull_mul_pull_eq_graft`: the closure is a graft.
* `StrandChord.closures_component_pull_mul_pull_eq_graft`: the same for formal sums.
-/

open Finset

namespace StrandChord

open ChordDiagram

namespace Diagram

variable {ι μ : Type*} [DecidableEq ι] [DecidableEq μ]

/-- A diagram moved along a one-to-one map of strands: the letters of a strand are those of its
preimage, renamed, and there is none on the other strands. -/
theorem exists_map_strandLetters_glue {e : ι → μ} {f : μ → Option ι}
    (hf : ∀ x s, f x = some s ↔ e s = x) (D : Diagram ι) :
    ∃ F : Finset (Sym2 (ι × ℕ)) → Finset (Sym2 (μ × ℕ)),
      (∀ s t L L', L ∈ D.strandLetters s → L' ∈ D.strandLetters t → F L = F L' → L = L') ∧
        ∀ x, (D.glue (fun s => (e s, 0)) fun _ => false).strandLetters x =
          (f x).elim [] fun s => (D.strandLetters s).map F := by
  have hp : Function.Injective fun s => (e s, 0) := fun a b h =>
    Option.some_injective _ (((hf (e b) a).2 (Prod.mk.inj h).1).symm.trans ((hf (e b) b).2 rfl))
  obtain ⟨F, hF, hstrand⟩ := strandLetters_glue hp (fun _ => false) D
  refine ⟨F, hF, fun x => ?_⟩
  rw [hstrand x (f x).toList (fun a => by simp [Option.mem_toList, hf]) ?_]
  · cases f x <;> simp
  · cases f x <;> simp

/-- In a product, the moved chord of a letter of the upper factor differs from every letter of
the lower one. -/
theorem image_shift_ne_of_mem_strandLetters (D E : Diagram μ) {x y : μ}
    {L L' : Finset (Sym2 (μ × ℕ))} (hL : L ∈ D.strandLetters x) (hL' : L' ∈ E.strandLetters y) :
    L.image (Sym2.map fun z : μ × ℕ => (z.1, z.2 + E.count z.1)) ≠ L' := by
  obtain ⟨c, -, rfl⟩ := exists_eq_singleton_of_mem_strandLetters D hL
  obtain ⟨c', hc', rfl⟩ := exists_eq_singleton_of_mem_strandLetters E hL'
  rw [Finset.image_singleton, Ne, Finset.singleton_inj]
  rintro rfl
  induction c using Sym2.ind with
  | _ a b =>
    have := (E.mem_points_iff a.1 (a.2 + E.count a.1)).mp
      (Raw.mem_points.mpr ⟨_, hc', Sym2.mem_mk_left (a.1, a.2 + E.count a.1) _⟩)
    omega

/-- Letters of a diagram to which a naming of the chords without repetition gives the same name
are equal. -/
theorem eq_of_sup_image_eq (D : Diagram μ) {n : Sym2 (μ × ℕ) → ℕ}
    (hn : Set.InjOn n (D.chords : Set (Sym2 (μ × ℕ)))) {x y : μ} {L L' : Finset (Sym2 (μ × ℕ))}
    (hL : L ∈ D.strandLetters x) (hL' : L' ∈ D.strandLetters y)
    (h : (L.image n).sup id = (L'.image n).sup id) : L = L' := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_singleton_of_mem_strandLetters D hL
  obtain ⟨c', hc', rfl⟩ := exists_eq_singleton_of_mem_strandLetters D hL'
  simp only [Finset.image_singleton, Finset.sup_singleton, id] at h
  rw [hn hc hc' h]

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]
variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {k : ℕ}

/-- Diagrams on disjoint strands, closed to circles as in a graft. -/
theorem closures_glue_mul_glue_of_eq_graft {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s c, s ∈ o c ↔ comp s = c) (hnd : ∀ c, (o c).Nodup) {compY : κ → Fin 2}
    {oY : Fin 2 → List κ} (hoY : ∀ b c, b ∈ oY c ↔ compY b = c) (hndY : ∀ c, (oY c).Nodup)
    {comp' : μ → Fin (k + 1)} {o' : Fin (k + 1) → List μ}
    (ho' : ∀ x c, x ∈ o' c ↔ comp' x = c) (hnd' : ∀ c, (o' c).Nodup) {e : ι → μ}
    {f : μ → Option ι} (hf : ∀ x s, f x = some s ↔ e s = x) {g : κ → μ} {h : μ → Option κ}
    (hh : ∀ x b, h x = some b ↔ g b = x) (hne : ∀ s b, e s ≠ g b) (i : Fin k)
    (hold : ∀ c ≠ i, (o' c.castSucc).filter (fun x => (f x).isSome || (h x).isSome) ~r (o c).map e)
    (hi : (o' i.castSucc).filter (fun x => (f x).isSome || (h x).isSome) ~r
      (oY 0).map g ++ (o i).map e)
    (hlast : (o' (Fin.last k)).filter (fun x => (f x).isSome || (h x).isSome) ~r (oY 1).map g)
    (D : Diagram ι) (E : Diagram κ) :
    closures R comp' o' (of R μ ((D.glue (fun s => (e s, 0)) fun _ => false) *
        (E.glue (fun b => (g b, 0)) fun _ => false))) =
      Space.graft i (closures R compY oY (of R κ E)) (closures R comp o (of R ι D)) := by
  classical
  set D' := D.glue (fun s => (e s, 0)) fun _ => false with hD'
  set E' := E.glue (fun b => (g b, 0)) fun _ => false with hE'
  obtain ⟨F, hF, hDs⟩ := exists_map_strandLetters_glue hf D
  obtain ⟨G, hG, hEs⟩ := exists_map_strandLetters_glue hh E
  set eD : Sym2 (ι × ℕ) → ℕ := D.chords.toList.idxOf with heD
  set eE : Sym2 (κ × ℕ) → ℕ := E.chords.toList.idxOf with heE
  set eP : Sym2 (μ × ℕ) → ℕ := (D' * E').chords.toList.idxOf with heP
  have hD : Set.InjOn eD (D.chords : Set (Sym2 (ι × ℕ))) := fun c hc _ _ heq =>
    (List.idxOf_inj (Finset.mem_toList.mpr hc)).1 heq
  have hE : Set.InjOn eE (E.chords : Set (Sym2 (κ × ℕ))) := fun c hc _ _ heq =>
    (List.idxOf_inj (Finset.mem_toList.mpr hc)).1 heq
  have hP : Set.InjOn eP ((D' * E').chords : Set (Sym2 (μ × ℕ))) := fun c hc _ _ heq =>
    (List.idxOf_inj (Finset.mem_toList.mpr hc)).1 heq
  -- the letters of the two factors, kept apart
  let T := Finset (Sym2 (ι × ℕ)) ⊕ Finset (Sym2 (κ × ℕ))
  let σ : μ × ℕ → μ × ℕ := fun z => (z.1, z.2 + E'.count z.1)
  let φ : T → Finset (Sym2 (μ × ℕ)) := Sum.elim (fun L => (F L).image (Sym2.map σ)) G
  let tag : μ → List T := fun x => (f x).elim [] (fun s => (D.strandLetters s).map Sum.inl) ++
    (h x).elim [] fun b => (E.strandLetters b).map Sum.inr
  have htag : ∀ x, (D' * E').strandLetters x = (tag x).map φ := by
    intro x
    rw [strandLetters_mul, show D'.strandLetters x = _ from hDs x,
      show E'.strandLetters x = _ from hEs x]
    show _ = List.map φ (_ ++ _)
    rw [List.map_append]
    congr 1
    · cases f x
      · rfl
      · simp only [Option.elim_some, List.map_map]
        rfl
    · cases h x
      · rfl
      · simp only [Option.elim_some, List.map_map]
        rfl
  have hskip : ∀ l : List μ,
      l.flatMap tag = (l.filter fun x => (f x).isSome || (h x).isSome).flatMap tag := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.filter_cons]
      split_ifs with hx
      · rw [List.flatMap_cons, ih]
      · rw [ih]
        have h1 : f x = none := by cases hfx : f x <;> simp_all
        have h2 : h x = none := by cases hhx : h x <;> simp_all
        simp [tag, h1, h2]
  have he : ∀ l : List ι, (l.map e).flatMap tag = (l.flatMap D.strandLetters).map Sum.inl := by
    intro l
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    have h2 : h (e s) = none := Option.eq_none_iff_forall_ne_some.2 fun b hb =>
      hne s b ((hh _ _).1 hb).symm
    simp [tag, (hf (e s) s).2 rfl, h2]
  have hg : ∀ l : List κ, (l.map g).flatMap tag = (l.flatMap E.strandLetters).map Sum.inr := by
    intro l
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun b _ => ?_
    have h1 : f (g b) = none := Option.eq_none_iff_forall_ne_some.2 fun s hs =>
      hne s b ((hf _ _).1 hs)
    simp [tag, (hh (g b) b).2 rfl, h1]
  let u : Fin 2 → List ℕ := fun c =>
    (oY c).flatMap fun b => (E.strandLetters b).map fun L => (L.image eE).sup id
  let w : Fin k → List ℕ := fun c =>
    (o c).flatMap fun s => (D.strandLetters s).map fun L => (L.image eD).sup id
  let X : Fin (k + 1) → List T := fun c => (o' c).flatMap tag
  let a : T → ℕ := fun t => ((φ t).image eP).sup id
  let b : T → ℕ := Sum.elim (fun L => 2 * (L.image eD).sup id)
    fun L => 2 * (L.image eE).sup id + 1
  rw [closures_of_eq_of R ho' hnd' _ hP, closures_of_eq_of R ho hnd D hD,
    closures_of_eq_of R hoY hndY E hE, Space.graft_of_mk, ← Space.ofWords_of_isCode]
  have hX : (fun c => (o' c).flatMap fun x =>
      ((D' * E').strandLetters x).map fun L => (L.image eP).sup id) = fun c => (X c).map a := by
    funext c
    simp only [X, List.map_flatMap, htag, List.map_map]
    rfl
  rw [hX]
  have : Nonempty T := ⟨Sum.inl ∅⟩
  have hmem : ∀ t, (∃ c, t ∈ X c) → (∃ s L, L ∈ D.strandLetters s ∧ t = Sum.inl L) ∨
      ∃ s L, L ∈ E.strandLetters s ∧ t = Sum.inr L := by
    rintro t ⟨c, ht⟩
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ht
    rcases List.mem_append.1 hx with hx | hx
    · cases hfx : f x with
      | none => simp [hfx] at hx
      | some s =>
        rw [hfx, Option.elim_some] at hx
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
        exact Or.inl ⟨s, L, hL, rfl⟩
    · cases hhx : h x with
      | none => simp [hhx] at hx
      | some s =>
        rw [hhx, Option.elim_some] at hx
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
        exact Or.inr ⟨s, L, hL, rfl⟩
  have hσ : Function.Injective σ := by
    intro z z' hz
    simp only [σ, Prod.mk.injEq] at hz
    obtain ⟨h1, h2⟩ := hz
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  have hDl : ∀ {s L}, L ∈ D.strandLetters s → F L ∈ D'.strandLetters (e s) := by
    intro s L hL
    rw [hD', hDs, (hf _ s).2 rfl, Option.elim_some]
    exact List.mem_map_of_mem hL
  have hEl : ∀ {s L}, L ∈ E.strandLetters s → G L ∈ E'.strandLetters (g s) := by
    intro s L hL
    rw [hE', hEs, (hh _ s).2 rfl, Option.elim_some]
    exact List.mem_map_of_mem hL
  have hφ : ∀ t, (∃ c, t ∈ X c) → ∃ x, φ t ∈ (D' * E').strandLetters x := by
    rintro t ⟨c, ht⟩
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ht
    exact ⟨x, by rw [htag]; exact List.mem_map_of_mem hx⟩
  have ha : ∀ s t, (∃ c, s ∈ X c) → (∃ c, t ∈ X c) → a s = a t → s = t := by
    intro t t' ht ht' heq
    obtain ⟨x, hx⟩ := hφ t ht
    obtain ⟨y, hy⟩ := hφ t' ht'
    have key : φ t = φ t' := eq_of_sup_image_eq _ hP hx hy heq
    rcases hmem t ht with ⟨s, L, hL, rfl⟩ | ⟨s, L, hL, rfl⟩ <;>
      rcases hmem t' ht' with ⟨s', L', hL', rfl⟩ | ⟨s', L', hL', rfl⟩
    · exact congrArg _ (hF s s' L L' hL hL'
        (Finset.image_injective (Sym2.map.injective hσ) key))
    · exact absurd key (image_shift_ne_of_mem_strandLetters D' E' (hDl hL) (hEl hL'))
    · exact absurd key.symm (image_shift_ne_of_mem_strandLetters D' E' (hDl hL') (hEl hL))
    · exact congrArg _ (hG s s' L L' hL hL' key)
  have hb : ∀ s t, (∃ c, s ∈ X c) → (∃ c, t ∈ X c) → b s = b t → s = t := by
    intro t t' ht ht' heq
    rcases hmem t ht with ⟨s, L, hL, rfl⟩ | ⟨s, L, hL, rfl⟩ <;>
      rcases hmem t' ht' with ⟨s', L', hL', rfl⟩ | ⟨s', L', hL', rfl⟩ <;>
      simp only [b, Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg _ (eq_of_sup_image_eq D hD hL hL'
        (show (L.image eD).sup id = (L'.image eD).sup id by omega))
    · omega
    · omega
    · exact congrArg _ (eq_of_sup_image_eq E hE hL hL'
        (show (L.image eE).sup id = (L'.image eE).sup id by omega))
  have hrot : ∀ {l l' : List μ}, l ~r l' → l.flatMap tag ~r l'.flatMap tag := by
    rintro l _ ⟨n, rfl⟩
    rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
    conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.flatMap_append]
    exact List.isRotated_append
  rw [Space.ofWords_map_congr R X b a hb ha]
  refine Space.ofWords_of_isRotated R fun c => ?_
  unfold ChordDiagram.pairWords
  simp only [X]
  rw [hskip]
  refine Fin.lastCases ?_ (fun c => ?_) c
  · rw [graftWords_last]
    refine List.IsRotated.trans ?_ (((hrot hlast).map b).symm)
    rw [hg, List.map_flatMap]
    simp only [List.map_flatMap, List.map_map]
    exact List.IsRotated.refl _
  · rw [graftWords_apply_castSucc]
    by_cases hc : c = i
    · subst hc
      refine List.IsRotated.trans ?_ (((hrot hi).map b).symm)
      rw [List.flatMap_append, he, hg, if_pos rfl]
      simp only [List.map_append, List.map_flatMap, List.map_map]
      exact List.IsRotated.refl _
    · refine List.IsRotated.trans ?_ (((hrot (hold c hc)).map b).symm)
      rw [he, if_neg hc, List.nil_append]
      simp only [List.map_flatMap, List.map_map]
      exact List.IsRotated.refl _

/-- **A closure is a graft.**  When the strands of two factors are disjoint and, the other strands
left out, run along the circles as in the graft of the two closures, the closure of the product
is that graft. -/
theorem closures_pull_mul_pull_eq_graft [Fintype μ] {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s c, s ∈ o c ↔ comp s = c) (hnd : ∀ c, (o c).Nodup) {compY : κ → Fin 2}
    {oY : Fin 2 → List κ} (hoY : ∀ b c, b ∈ oY c ↔ compY b = c) (hndY : ∀ c, (oY c).Nodup)
    {comp' : μ → Fin (k + 1)} {o' : Fin (k + 1) → List μ}
    (ho' : ∀ x c, x ∈ o' c ↔ comp' x = c) (hnd' : ∀ c, (o' c).Nodup) {e : ι → μ}
    {f : μ → Option ι} (hf : ∀ x s, f x = some s ↔ e s = x) {g : κ → μ} {h : μ → Option κ}
    (hh : ∀ x b, h x = some b ↔ g b = x) (hne : ∀ s b, e s ≠ g b) (i : Fin k)
    (hold : ∀ c ≠ i, (o' c.castSucc).filter (fun x => (f x).isSome || (h x).isSome) ~r (o c).map e)
    (hi : (o' i.castSucc).filter (fun x => (f x).isSome || (h x).isSome) ~r
      (oY 0).map g ++ (o i).map e)
    (hlast : (o' (Fin.last k)).filter (fun x => (f x).isSome || (h x).isSome) ~r (oY 1).map g)
    (X : ChordAlgebra R ι) (Y : ChordAlgebra R κ) :
    closures R comp' o' (pull R f X * pull R h Y) =
      Space.graft i (closures R compY oY Y) (closures R comp o X) := by
  have hX : X ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hX using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, add_mul, hp, hq]
  | smul r p _ hp => simp only [map_smul, smul_mul_assoc, hp]
  | mem p hp =>
    obtain ⟨D, rfl⟩ := hp
    have hY : Y ∈ Submodule.span R (Set.range (of R κ)) := by
      rw [span_range_of]
      exact Submodule.mem_top
    induction hY using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
    | smul r p _ hp => simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, hp]
    | mem q hq =>
      obtain ⟨E, rfl⟩ := hq
      have he : Function.Injective fun s => (e s, 0) := fun a b hab =>
        Option.some_injective _
          (((hf (e b) a).2 (Prod.mk.inj hab).1).symm.trans ((hf (e b) b).2 rfl))
      have hg : Function.Injective fun s => (g s, 0) := fun a b hab =>
        Option.some_injective _
          (((hh (g b) a).2 (Prod.mk.inj hab).1).symm.trans ((hh (g b) b).2 rfl))
      rw [pull_eq_glue_of_injective hf, pull_eq_glue_of_injective hh, glue_of R he,
        glue_of R hg, Diagram.glueSign_eq_one fun _ _ => rfl,
        Diagram.glueSign_eq_one fun _ _ => rfl, one_smul, one_smul, ← map_mul]
      exact closures_glue_mul_glue_of_eq_graft R ho hnd hoY hndY ho' hnd' hf hh hne i hold hi
        hlast D E

end ChordAlgebra

/-- **A closure is a graft**, for formal sums: the series of the closures of the terms of a
product of factors on disjoint strands is the graft of the two series of closures. -/
theorem closures_component_pull_mul_pull_eq_graft (R : Type*) [CommRing R]
    {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype μ] {k : ℕ}
    {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s c, s ∈ o c ↔ comp s = c) (hnd : ∀ c, (o c).Nodup) {compY : κ → Fin 2}
    {oY : Fin 2 → List κ} (hoY : ∀ b c, b ∈ oY c ↔ compY b = c) (hndY : ∀ c, (oY c).Nodup)
    {comp' : μ → Fin (k + 1)} {o' : Fin (k + 1) → List μ}
    (ho' : ∀ x c, x ∈ o' c ↔ comp' x = c) (hnd' : ∀ c, (o' c).Nodup) {e : ι → μ}
    {f : μ → Option ι} (hf : ∀ x s, f x = some s ↔ e s = x) {g : κ → μ} {h : μ → Option κ}
    (hh : ∀ x b, h x = some b ↔ g b = x) (hne : ∀ s b, e s ≠ g b) (i : Fin k)
    (hold : ∀ c ≠ i, (o' c.castSucc).filter (fun x => (f x).isSome || (h x).isSome) ~r (o c).map e)
    (hi : (o' i.castSucc).filter (fun x => (f x).isSome || (h x).isSome) ~r
      (oY 0).map g ++ (o i).map e)
    (hlast : (o' (Fin.last k)).filter (fun x => (f x).isSome || (h x).isSome) ~r (oY 1).map g)
    (X : CompletedChordAlgebra R ι) (Y : CompletedChordAlgebra R κ)
    (F : Space.Completed R k) (G : Space.Completed R 2)
    (hF : ∀ d, (F d : Space R k) = ChordAlgebra.closures R comp o
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) d X))
    (hG : ∀ d, (G d : Space R 2) = ChordAlgebra.closures R compY oY
      (GradedCompletion.component (ChordAlgebra.degreePart R κ) d Y)) (d : ℕ) :
    ChordAlgebra.closures R comp' o' (GradedCompletion.component (ChordAlgebra.degreePart R μ) d
        (CompletedChordAlgebra.pull R f X * CompletedChordAlgebra.pull R h Y)) =
      (Space.Completed.graft i G F d : Space R (k + 1)) := by
  rw [GradedCompletion.component_mul, map_sum, Space.Completed.graft_apply,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_pull,
    ChordAlgebra.closures_pull_mul_pull_eq_graft R ho hnd hoY hndY ho' hnd' hf hh hne i hold hi
      hlast, hF, hG]

end StrandChord
