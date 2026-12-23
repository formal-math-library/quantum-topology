/-
The closure of chord diagrams on strands does not depend on the strand where it starts, and is
cyclic.
-/
import Canon.Lemmas.StrandChord.Closure
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.GroupTheory.IterateCycle

/-!
# Rotation and cyclicity of the closure

The closure of chord diagrams on strands to a circle (`StrandChord.ChordAlgebra.closure`) joins
the strands in the order of a list.

* `StrandChord.ChordAlgebra.closure_rotate`: the closure does not depend on the strand where the
  closed curve starts.
* `StrandChord.Diagram.permute`, `StrandChord.ChordAlgebra.pull_perm_of`: cabling along a
  permutation of the strands moves the strands of a diagram.
* `StrandChord.ChordAlgebra.closure_mul_pull_perm`: the closure is cyclic, in terms of lists of
  strands.
* `StrandChord.ChordAlgebra.closurePerm`: the closure along a permutation of the strands, as for
  the closure of a braid.
* `StrandChord.ChordAlgebra.closurePerm_mul_comm`: the closure along a permutation is cyclic: a
  product of two elements, the second with its strands moved by the permutation of the first,
  may be closed in either order.  This is the invariance of the closure of a braid under
  conjugation, on chord diagrams.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The diagram obtained by moving the strand `a` of a diagram to the place `σ a`, for a
permutation `σ` of the strands. -/
def permute (σ : Equiv.Perm ι) (D : Diagram ι) : Diagram ι :=
  ofRaw (D.chords.image (Sym2.map (Prod.map σ id)))

/-- The chords of a diagram with permuted strands. -/
theorem chords_permute (σ : Equiv.Perm ι) (D : Diagram ι) :
    (D.permute σ).chords = D.chords.image (Sym2.map (Prod.map σ id)) := by
  have hinj : Function.Injective (Prod.map σ (id : ℕ → ℕ)) :=
    Function.Injective.prodMap σ.injective Function.injective_id
  refine chords_ofRaw (D.isValid_chords.image hinj.injOn) ?_
  intro x hx h hh
  rw [Raw.points_image, Finset.mem_image] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨(y.1, h), D.isLower_points y hy h hh, rfl⟩

/-- The number of end points on a strand of a diagram with permuted strands. -/
theorem count_permute (σ : Equiv.Perm ι) (D : Diagram ι) (a : ι) :
    (D.permute σ).count a = D.count (σ.symm a) := by
  have key : ∀ h, h < (D.permute σ).count a ↔ h < D.count (σ.symm a) := by
    intro h
    rw [← mem_points_iff, ← mem_points_iff, chords_permute, Raw.points_image, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hya⟩
      have h1 : σ y.1 = a := (Prod.mk.inj hya).1
      have h2 : y.2 = h := (Prod.mk.inj hya).2
      rw [← h1, Equiv.symm_apply_apply, ← h2]
      exact hy
    · intro hy
      exact ⟨_, hy, by simp⟩
  rcases Nat.lt_trichotomy ((D.permute σ).count a) (D.count (σ.symm a)) with h | h | h
  · exact absurd ((key _).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _).mp h) (lt_irrefl _)

/-- Over a raw chord set, along a permutation of the strands, lies only the set with its strands
permuted. -/
theorem rawLifts_perm [Fintype ι] (σ : Equiv.Perm ι) (T : Finset (Sym2 (ι × ℕ))) :
    rawLifts (fun a => some (σ.symm a)) T = {T.image (Sym2.map (Prod.map σ id))} := by
  have hcomp : Sym2.map (Prod.map (fun a => some (σ.symm a)) (id : ℕ → ℕ))
      = Sym2.map (Prod.map some id) ∘ Sym2.map (Prod.map σ.symm id) := by
    rw [← Sym2.map_comp]
    rfl
  have hinv : Sym2.map (Prod.map σ.symm (id : ℕ → ℕ)) ∘ Sym2.map (Prod.map σ id) = id := by
    rw [← Sym2.map_comp, ← Sym2.map_id]
    congr 1
    funext z
    exact Prod.ext (σ.symm_apply_apply z.1) rfl
  have hinv' : Sym2.map (Prod.map σ (id : ℕ → ℕ)) ∘ Sym2.map (Prod.map σ.symm id) = id := by
    rw [← Sym2.map_comp, ← Sym2.map_id]
    congr 1
    funext z
    exact Prod.ext (σ.apply_symm_apply z.1) rfl
  ext S
  rw [mem_rawLifts, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h2⟩
    rw [hcomp, ← Finset.image_image] at h2
    have h3 := Finset.image_injective map_some_id_injective h2
    rw [← h3, Finset.image_image, hinv', Finset.image_id]
  · rintro rfl
    refine ⟨Finset.card_image_of_injective _ (Sym2.map.injective
      (Function.Injective.prodMap σ.injective Function.injective_id)), ?_⟩
    rw [hcomp, ← Finset.image_image, Finset.image_image (g := Sym2.map (Prod.map σ.symm id)),
      hinv, Finset.image_id]

/-- The class of the closure of a diagram does not change when the list of strands is cut in two
and the pieces are exchanged. -/
theorem ofWords_closureWord_append (R : Type*) [CommRing R] {l₁ l₂ : List ι}
    (hnd : (l₁ ++ l₂).Nodup) (ho : ∀ s, s ∈ l₁ ++ l₂) (D : Diagram ι) :
    Space.ofWords R (fun _ : Fin 1 => D.closureWord (l₂ ++ l₁))
      = Space.ofWords R (fun _ : Fin 1 => D.closureWord (l₁ ++ l₂)) := by
  have hdisj : ∀ s, s ∈ l₁ → s ∉ l₂ := fun s h₁ h₂ =>
    (List.nodup_append.mp hnd).2.2 s h₁ s h₂ rfl
  have i₁ : ∀ s ∈ l₁, (l₁ ++ l₂).idxOf s = l₁.idxOf s ∧
      (l₂ ++ l₁).idxOf s = l₂.length + l₁.idxOf s ∧ l₁.idxOf s < l₁.length := fun s hs =>
    ⟨List.idxOf_append_of_mem hs, List.idxOf_append_of_notMem (hdisj s hs),
      List.idxOf_lt_length_of_mem hs⟩
  have i₂ : ∀ s ∈ l₂, (l₁ ++ l₂).idxOf s = l₁.length + l₂.idxOf s ∧
      (l₂ ++ l₁).idxOf s = l₂.idxOf s ∧ l₂.idxOf s < l₂.length := fun s hs =>
    ⟨List.idxOf_append_of_notMem fun h => hdisj s h hs, List.idxOf_append_of_mem hs,
      List.idxOf_lt_length_of_mem hs⟩
  have hmem : ∀ s, s ∉ l₂ → s ∈ l₁ := fun s hs => (List.mem_append.mp (ho s)).resolve_right hs
  refine Space.ofLine_image_congr_of_cut R D.chords (walkKey (l₁ ++ l₂)) (walkKey (l₂ ++ l₁))
    Set.univ (fun z => z.1 ∈ l₂) (fun _ _ _ _ => trivial) (walkKey_injective ho).injOn ?_ ?_ ?_
  · intro x _ y _ hxy hx
    by_contra hy
    rw [walkKey_lt_walkKey] at hxy
    obtain ⟨a1, -, a3⟩ := i₂ x.1 hx
    obtain ⟨b1, -, b3⟩ := i₁ y.1 (hmem _ hy)
    omega
  · intro x _ y _ hxy hp
    rw [walkKey_lt_walkKey] at hxy ⊢
    by_cases hx : x.1 ∈ l₂
    · obtain ⟨a1, a2, a3⟩ := i₂ x.1 hx
      obtain ⟨b1, b2, b3⟩ := i₂ y.1 (hp.mp hx)
      omega
    · obtain ⟨a1, a2, a3⟩ := i₁ x.1 (hmem _ hx)
      obtain ⟨b1, b2, b3⟩ := i₁ y.1 (hmem _ fun h => hx (hp.mpr h))
      omega
  · intro x _ y _ hx hy
    rw [walkKey_lt_walkKey]
    obtain ⟨a1, a2, a3⟩ := i₁ x.1 (hmem _ hx)
    obtain ⟨b1, b2, b3⟩ := i₂ y.1 hy
    omega

/-- The place of a strand in a list whose strands are moved by the inverse of a permutation. -/
theorem idxOf_map_symm (σ : Equiv.Perm ι) (o : List ι) (b : ι) :
    (o.map σ.symm).idxOf b = o.idxOf (σ b) := by
  induction o with
  | nil => rfl
  | cons a o ih =>
    rw [List.map_cons]
    by_cases h : a = σ b
    · subst h
      rw [Equiv.symm_apply_apply, List.idxOf_cons_self, List.idxOf_cons_self]
    · have h' : σ.symm a ≠ b := fun e => h (by rw [← e, Equiv.apply_symm_apply])
      rw [List.idxOf_cons_ne _ h', List.idxOf_cons_ne _ h, ih]

/-- The raw chord set of a diagram `D` stacked on a diagram `E` with permuted strands, as the
image of the chords of `D` and `E` under one map of their end points. -/
theorem stack_permute_raw (D E : Diagram ι) (σ : Equiv.Perm ι) {α : Type*} [DecidableEq α]
    (iD iE : ι × ℕ → α) (f : α → ι × ℕ)
    (hD : ∀ z, f (iD z) = (z.1, z.2 + E.count (σ.symm z.1))) (hE : ∀ z, f (iE z) = (σ z.1, z.2)) :
    (E.permute σ).chords
        ∪ D.chords.image (Sym2.map (fun x => (x.1, x.2 + (E.permute σ).count x.1)))
      = (D.chords.image (Sym2.map iD) ∪ E.chords.image (Sym2.map iE)).image (Sym2.map f) := by
  rw [Finset.image_union, Finset.image_image, Finset.image_image, ← Sym2.map_comp,
    ← Sym2.map_comp, chords_permute, Finset.union_comm]
  congr 3
  · funext z
    rw [Function.comp_apply, hD, count_permute]
  · funext z
    rw [Function.comp_apply, hE]
    rfl

/-- **Cyclicity of the closure, for diagrams.** Let the product `σ * τ` of two permutations move
every strand one step back along the list `o`, cyclically.  Then the closure of `E` stacked on
`D` moved by `τ`, along the list `o` moved by the inverse of `σ`, is the closure along `o` of `D`
stacked on `E` moved by `σ`. -/
theorem ofWords_closureWord_mul_permute (R : Type*) [CommRing R] {o : List ι}
    (ho : ∀ s, s ∈ o) (σ τ : Equiv.Perm ι)
    (hστ : ∀ a, o.idxOf (σ (τ a)) = if o.idxOf a = 0 then o.length - 1 else o.idxOf a - 1)
    (D E : Diagram ι) :
    Space.ofWords R (fun _ : Fin 1 => (E * D.permute τ).closureWord (o.map σ.symm))
      = Space.ofWords R (fun _ : Fin 1 => (D * E.permute σ).closureWord o) := by
  have ho' : ∀ s, s ∈ o.map σ.symm := fun s =>
    List.mem_map.mpr ⟨σ s, ho _, σ.symm_apply_apply s⟩
  set U : Finset (Sym2 ((ι × ℕ) ⊕ (ι × ℕ))) :=
    D.chords.image (Sym2.map Sum.inl) ∪ E.chords.image (Sym2.map Sum.inr) with hU
  set f₁ : (ι × ℕ) ⊕ (ι × ℕ) → ι × ℕ :=
    Sum.elim (fun z => (z.1, z.2 + E.count (σ.symm z.1))) (fun z => (σ z.1, z.2)) with hf₁
  set f₂ : (ι × ℕ) ⊕ (ι × ℕ) → ι × ℕ :=
    Sum.elim (fun z => (τ z.1, z.2)) (fun z => (z.1, z.2 + D.count (τ.symm z.1))) with hf₂
  have e₁ : (D * E.permute σ).closureWord o = lineWord (U.image (Sym2.map (walkKey o ∘ f₁))) := by
    refine (closureWord_ofRaw ho (stack_raw_isValid D (E.permute σ))).trans ?_
    rw [stack_permute_raw D E σ Sum.inl Sum.inr f₁ (fun _ => rfl) (fun _ => rfl),
      Finset.image_image, ← Sym2.map_comp]
  have e₂ : (E * D.permute τ).closureWord (o.map σ.symm)
      = lineWord (U.image (Sym2.map (walkKey (o.map σ.symm) ∘ f₂))) := by
    refine (closureWord_ofRaw ho' (stack_raw_isValid E (D.permute τ))).trans ?_
    rw [stack_permute_raw E D τ Sum.inr Sum.inl f₂ (fun _ => rfl) (fun _ => rfl),
      Finset.image_image, ← Sym2.map_comp, Finset.union_comm]
  rw [e₁, e₂]
  have hlt : ∀ a, o.idxOf a < o.length := fun a => List.idxOf_lt_length_of_mem (ho a)
  have hinj : ∀ a a', o.idxOf a = o.idxOf a' → a = a' := fun a a' h =>
    (List.idxOf_inj (ho a)).1 h
  have hback : ∀ a, (o.idxOf a = 0 → o.idxOf (σ (τ a)) = o.length - 1) ∧
      (o.idxOf a ≠ 0 → o.idxOf (σ (τ a)) = o.idxOf a - 1) := by
    intro a
    have := hστ a
    exact ⟨fun h => by rw [this, if_pos h], fun h => by rw [this, if_neg h]⟩
  have hR1 : ∀ a b, o.idxOf a = o.idxOf (σ b) → E.count (σ.symm a) = E.count b := by
    intro a b h
    rw [hinj _ _ h, Equiv.symm_apply_apply]
  have hR2 : ∀ a b, o.idxOf (σ (τ a)) = o.idxOf (σ b) → D.count (τ.symm b) = D.count a := by
    intro a b h
    have : τ a = b := σ.injective (hinj _ _ h)
    rw [← this, Equiv.symm_apply_apply]
  have hR3 : ∀ b b', o.idxOf (σ b) = o.idxOf (σ b') →
      D.count (τ.symm b) = D.count (τ.symm b') := by
    intro b b' h
    rw [σ.injective (hinj _ _ h)]
  have hR4 : ∀ a a', o.idxOf a = o.idxOf a' → E.count (σ.symm a) = E.count (σ.symm a') := by
    intro a a' h
    rw [hinj _ _ h]
  set P : Set ((ι × ℕ) ⊕ (ι × ℕ)) :=
    {x | Sum.elim (fun z => z.2 < D.count z.1) (fun z => z.2 < E.count z.1) x} with hP
  have hPU : ∀ c ∈ U, ∀ x ∈ c, x ∈ P := by
    intro c hc x hx
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hx
      exact (D.mem_points_iff z.1 z.2).mp (Raw.mem_points.mpr ⟨c₀, hc₀, hz⟩)
    · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hx
      exact (E.mem_points_iff z.1 z.2).mp (Raw.mem_points.mpr ⟨c₀, hc₀, hz⟩)
  classical
  refine Space.ofLine_image_congr_of_cut R U (walkKey o ∘ f₁) (walkKey (o.map σ.symm) ∘ f₂) P
    (fun x => Sum.elim (fun z => o.idxOf z.1 ≠ 0) (fun _ => True) x) hPU ?_ ?_ ?_ ?_
  · rintro (⟨a, h⟩ | ⟨b, h⟩) hx (⟨a', h'⟩ | ⟨b', h'⟩) hy hxy
    all_goals
      have hxy' := walkKey_injective ho hxy
      simp only [hf₁, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy'
    · obtain ⟨rfl, h2⟩ := hxy'
      have : h = h' := by omega
      rw [this]
    · have hy : h' < E.count b' := hy
      obtain ⟨rfl, h2⟩ := hxy'
      rw [Equiv.symm_apply_apply] at h2
      omega
    · have hx : h < E.count b := hx
      obtain ⟨h1, h2⟩ := hxy'
      rw [← h1, Equiv.symm_apply_apply] at h2
      omega
    · obtain ⟨h1, rfl⟩ := hxy'
      rw [σ.injective h1]
  · rintro (⟨a, h⟩ | ⟨b, h⟩) hx (⟨a', h'⟩ | ⟨b', h'⟩) hy hxy hp
    · have hp : o.idxOf a ≠ 0 := hp
      show o.idxOf a' ≠ 0
      simp only [Function.comp_apply, hf₁, Sum.elim_inl, walkKey_lt_walkKey] at hxy
      omega
    · trivial
    · have hx : h < E.count b := hx
      show o.idxOf a' ≠ 0
      simp only [Function.comp_apply, hf₁, Sum.elim_inl, Sum.elim_inr, walkKey_lt_walkKey] at hxy
      have := hR1 a' b
      omega
    · trivial
  · rintro (⟨a, h⟩ | ⟨b, h⟩) hx (⟨a', h'⟩ | ⟨b', h'⟩) hy hxy hp
    all_goals
      simp only [Function.comp_apply, hf₁, hf₂, Sum.elim_inl, Sum.elim_inr, walkKey_lt_walkKey,
        idxOf_map_symm] at hxy ⊢
    · have hp : o.idxOf a ≠ 0 ↔ o.idxOf a' ≠ 0 := hp
      have := hback a
      have := hback a'
      have := hR4 a a'
      have := hlt a
      have := hlt a'
      omega
    · have hp : o.idxOf a ≠ 0 := hp.mpr trivial
      have := hback a
      have := hlt a
      omega
    · have hp : o.idxOf a' ≠ 0 := hp.mp trivial
      have hx : h < E.count b := hx
      have hy : h' < D.count a' := hy
      have := hback a'
      have := hR1 a' b
      have := hR2 a' b
      omega
    · have := hR3 b b'
      omega
  · rintro (⟨a, h⟩ | ⟨b, h⟩) hx (⟨a', h'⟩ | ⟨b', h'⟩) hy hpx hpy
    · have hpx : ¬ o.idxOf a ≠ 0 := hpx
      have hpy : o.idxOf a' ≠ 0 := hpy
      simp only [Function.comp_apply, hf₂, Sum.elim_inl, walkKey_lt_walkKey, idxOf_map_symm]
      have := hback a
      have := hback a'
      have := hlt a'
      omega
    · have hpx : ¬ o.idxOf a ≠ 0 := hpx
      have hx : h < D.count a := hx
      simp only [Function.comp_apply, hf₂, Sum.elim_inl, Sum.elim_inr, walkKey_lt_walkKey,
        idxOf_map_symm]
      have := hback a
      have := hR2 a b'
      have := hlt (σ b')
      omega
    · exact absurd trivial hpx
    · exact absurd trivial hpx

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- Cabling along a permutation of the strands moves the strands of a diagram. -/
theorem pull_perm_of [Fintype ι] (σ : Equiv.Perm ι) (D : Diagram ι) :
    pull R (fun a => some (σ.symm a)) (of R ι D) = of R ι (D.permute σ) := by
  rw [pull_of, sum_map_lifts, rawLifts_perm, Finset.sum_singleton]
  rfl

/-- The closure does not change when the list of strands is cut in two and the pieces are
exchanged. -/
theorem closure_append_comm {l₁ l₂ : List ι} (hnd : (l₁ ++ l₂).Nodup) :
    closure R (l₂ ++ l₁) = closure R (l₁ ++ l₂) := by
  by_cases ho : ∀ s, s ∈ l₁ ++ l₂
  · have ho' : ∀ s, s ∈ l₂ ++ l₁ := fun s => List.mem_append.mpr (List.mem_append.mp (ho s)).symm
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [closure_of_eq_ofWords R ho', closure_of_eq_ofWords R ho,
      D.ofWords_closureWord_append R hnd ho]
  · have ho' : ¬ ∀ s, s ∈ l₂ ++ l₁ := fun h =>
      ho fun s => List.mem_append.mpr (List.mem_append.mp (h s)).symm
    unfold closure
    rw [dif_neg ho, dif_neg ho']

/-- The closure does not depend on the strand where the closed curve starts: rotating the list
of strands does not change it. -/
theorem closure_rotate {o : List ι} (hnd : o.Nodup) (j : ℕ) :
    closure R (o.rotate j) = closure R o := by
  rw [List.rotate_eq_drop_append_take_mod]
  have h := closure_append_comm R (l₁ := o.take (j % o.length)) (l₂ := o.drop (j % o.length))
    (by rw [List.take_append_drop]; exact hnd)
  rw [List.take_append_drop] at h
  exact h

/-- **Cyclicity of the closure.** Let the product `σ * τ` of two permutations move every strand
one step back along the list `o`, cyclically.  Then the closure along `o` of `x` times `y` moved
by `σ` is the closure, along `o` moved by the inverse of `σ`, of `y` times `x` moved by `τ`. -/
theorem closure_mul_pull_perm [Fintype ι] {o : List ι} (ho : ∀ s, s ∈ o) (σ τ : Equiv.Perm ι)
    (hστ : ∀ a, o.idxOf (σ (τ a)) = if o.idxOf a = 0 then o.length - 1 else o.idxOf a - 1)
    (x y : ChordAlgebra R ι) :
    closure R (o.map σ.symm) (y * pull R (fun a => some (τ.symm a)) x)
      = closure R o (x * pull R (fun a => some (σ.symm a)) y) := by
  have ho' : ∀ s, s ∈ o.map σ.symm := fun s =>
    List.mem_map.mpr ⟨σ s, ho _, σ.symm_apply_apply s⟩
  have hx : x ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  have hy : y ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | smul c a _ ha => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha]
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | smul c a _ ha => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha]
    | mem y hy =>
      obtain ⟨E, rfl⟩ := hy
      rw [pull_perm_of, pull_perm_of, ← map_mul, ← map_mul, closure_of_eq_ofWords R ho',
        closure_of_eq_ofWords R ho, ofWords_closureWord_mul_permute R ho σ τ hστ D E]

/-- The closure along a list that misses a strand is zero. -/
theorem closure_eq_zero {o : List ι} (ho : ¬ ∀ s, s ∈ o) : closure R o = 0 := by
  unfold closure
  rw [dif_neg ho]

section Perm

variable [Fintype ι]

/-- The closure of chord diagrams on strands along a permutation `s` of the strands, as for the
closure of a braid with the permutation `s`: the closed curve starts at the top of the strand
`x₀` and, after running down a strand `a`, goes on at the top of the strand `s⁻¹ a`.  It is zero
unless the permutation is one cycle through all the strands. -/
noncomputable def closurePerm (s : Equiv.Perm ι) (x₀ : ι) :
    ChordAlgebra R ι →ₗ[R] ChordDiagram.Space R 1 :=
  closure R (List.iterate (⇑s⁻¹) x₀ (Fintype.card ι))

/-- If the closed curve of the product `s * t` of two permutations, started at `x₀`, runs through
all the strands, so does the closed curve of `t * s`, started anywhere. -/
theorem mem_iterate_mul_comm {s t : Equiv.Perm ι} {x₀ : ι}
    (h : ∀ a, a ∈ List.iterate (⇑(s * t)⁻¹) x₀ (Fintype.card ι)) (x₁ a : ι) :
    a ∈ List.iterate (⇑(t * s)⁻¹) x₁ (Fintype.card ι) := by
  have hconj : s⁻¹ * (s * t)⁻¹ * s = (t * s)⁻¹ := by group
  have h' : ∀ a, a ∈ List.iterate (⇑(t * s)⁻¹) (s.symm x₀) (Fintype.card ι) := by
    intro a
    rw [← hconj, ← Equiv.Perm.map_symm_iterate]
    exact List.mem_map.mpr ⟨s a, h _, s.symm_apply_apply a⟩
  obtain ⟨j, hj⟩ := Equiv.Perm.exists_iterate_eq_rotate h' x₁
  rw [hj, List.mem_rotate]
  exact h' a

/-- **Cyclicity of the closure along a permutation.** The closure along `s * t` of `x` times `y`
moved by `s` is the closure along `t * s` of `y` times `x` moved by `t`, whatever the strands
where the two closed curves start.  For braids this is the invariance of the closure under
conjugation. -/
theorem closurePerm_mul_comm (s t : Equiv.Perm ι) (x₀ x₁ : ι) (x y : ChordAlgebra R ι) :
    closurePerm R (s * t) x₀ (x * pull R (fun a => some (s.symm a)) y)
      = closurePerm R (t * s) x₁ (y * pull R (fun a => some (t.symm a)) x) := by
  unfold closurePerm
  by_cases ho : ∀ a, a ∈ List.iterate (⇑(s * t)⁻¹) x₀ (Fintype.card ι)
  · have hconj : s⁻¹ * (s * t)⁻¹ * s = (t * s)⁻¹ := by group
    have hback : ∀ a, (List.iterate (⇑(s * t)⁻¹) x₀ (Fintype.card ι)).idxOf (s (t a))
        = if (List.iterate (⇑(s * t)⁻¹) x₀ (Fintype.card ι)).idxOf a = 0
          then (List.iterate (⇑(s * t)⁻¹) x₀ (Fintype.card ι)).length - 1
          else (List.iterate (⇑(s * t)⁻¹) x₀ (Fintype.card ι)).idxOf a - 1 := by
      intro a
      have h := Equiv.Perm.idxOf_iterate_inv_apply ho a
      rw [inv_inv] at h
      rw [List.length_iterate]
      exact h
    have key := closure_mul_pull_perm R ho s t hback x y
    rw [Equiv.Perm.map_symm_iterate, hconj] at key
    have h' : ∀ a, a ∈ List.iterate (⇑(t * s)⁻¹) (s.symm x₀) (Fintype.card ι) :=
      mem_iterate_mul_comm ho (s.symm x₀)
    obtain ⟨j, hj⟩ := Equiv.Perm.exists_iterate_eq_rotate h' x₁
    rw [hj, closure_rotate R (Equiv.Perm.nodup_iterate_of_mem h'), key]
  · have ho' : ¬ ∀ a, a ∈ List.iterate (⇑(t * s)⁻¹) x₁ (Fintype.card ι) := fun h =>
      ho (mem_iterate_mul_comm h x₀)
    rw [closure_eq_zero R ho, closure_eq_zero R ho']
    rfl

/-- The closure along a permutation does not depend on the strand where the closed curve
starts. -/
theorem closurePerm_basePoint (s : Equiv.Perm ι) (x₀ x₁ : ι) :
    closurePerm R s x₀ = closurePerm R s x₁ := by
  refine LinearMap.ext fun x => ?_
  have h := closurePerm_mul_comm R s 1 x₀ x₁ x 1
  rw [mul_one, one_mul, map_one, mul_one, one_mul] at h
  have e : pull R (fun a => some ((1 : Equiv.Perm ι).symm a)) x = x :=
    DFunLike.congr_fun (pull_some R) x
  rw [e] at h
  exact h

end Perm

end ChordAlgebra

end StrandChord
