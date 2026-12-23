/-
Layerings read through their sequences of triangulations.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Segments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Layerings and sequences of triangulations

Members of two layerings laid at the same time are related by any relation that passes across glued
sides, and the two ways around a pentagon give matched segments.

## Main results

* `SpineCalculus.PolygonFlips.IsLaid.zip_related`: relations passed on along a layering.
* `SpineCalculus.PolygonFlips.sync_of_pentagon`: the pentagon.
-/

open Finset Function

namespace SpineCalculus.PolygonFlips

variable {Λ Λ' ι : Type*} [DecidableEq ι] {vert : Λ → Fin 4 → ι}
  {nb : Λ × Fin 4 → Λ × Fin 4} {vert' : Λ' → Fin 4 → ι} {nb' : Λ' × Fin 4 → Λ' × Fin 4}
  {F : Finset ι} {B : Set Λ} {B' : Set Λ'} {X Y : Set (Λ × Fin 4)} {X' Y' : Set (Λ' × Fin 4)}

/-- The four points of a flip, from the triangulations before and after it. -/
def flipPoints (A A' : Triangles ι) : Finset ι :=
  (A \ A').biUnion id

namespace IsLaid

variable {e : ℕ → ι} {n o : ℕ} {t : PolygonTree} {l : List Λ} {l' : List Λ'}
  (hP : IsPairing vert nb) (hP' : IsPairing vert' nb') (hl : IsLaid vert nb F X l Y)
  (hl' : IsLaid vert' nb' F X' l' Y') (he : Set.InjOn e (Set.Iic n)) (ht : o + t.leaves ≤ n)
  (hX : IsFront vert nb F B X (t.tris e o)) (hX' : IsFront vert' nb' F B' X' (t.tris e o))
include hP hP' hl hl' he ht hX hX'

/-- **Relations pass along layerings.** If the owners of sides exposed at the start with the same
triangle are related, and a relation passes to glued tetrahedra with the same vertices, members
laid at the same time are related. -/
theorem zip_related (R : Λ → Λ' → Prop) (hsame : l.map (tetVerts vert) = l'.map (tetVerts vert'))
    (hstart : ∀ s ∈ X, ∀ s' ∈ X', sideVerts vert s = sideVerts vert' s' → R s.1 s'.1)
    (hpass : ∀ s s', R s.1 s'.1 → sideVerts vert s = sideVerts vert' s' →
      tetVerts vert (nb s).1 = tetVerts vert' (nb' s').1 → R (nb s).1 (nb' s').1) :
    ∀ p ∈ l.zip l', R p.1 p.2 := by
  induction hl generalizing B B' t l' X' with
  | nil => simp
  | @cons X Y L l a a' hs hs' haa hLF hrest ih =>
    cases hl' with
    | nil => simp at hsame
    | @cons _ _ L' l' c c' hc hc' hcc hL'F hrest' =>
      simp only [List.map_cons, List.cons.injEq] at hsame
      have hflip : ∀ s ∈ t.tris e o, ∀ u ∈ t.tris e o, s ≠ u → 2 ≤ #(s ∩ u) →
          IsFlip (t.tris e o) (flipPair (t.tris e o) s u) := fun s hs u hu hne hc => by
        obtain ⟨t', hr, htt⟩ := exists_rot_of_flipPair he ht hs hu hne hc
        exact htt ▸ hr.isFlip he ht
      obtain ⟨-, hnew, hfl, hY⟩ := hX.step hP haa hs hs' hLF hflip
      obtain ⟨-, -, -, hY'⟩ := hX'.step hP' hcc hc hc' hL'F hflip
      obtain ⟨t', hr, htt⟩ := exists_rot_of_isFlip he ht hfl
      rw [← htt] at hY
      rw [← hsame.1, ← htt] at hY'
      have hLL : R L L' := by
        obtain ⟨d, hd⟩ := (mem_powersetCard_tetVerts (hP'.injective L')).1
          (hsame.1 ▸ (mem_powersetCard_tetVerts (hP.injective L)).2 ⟨a, rfl⟩)
        have hdX : nb' (L', d) ∈ X' := by
          obtain rfl | rfl := hX'.eq_or_eq hP' hcc hc hc' hL'F hflip (b := d)
            (hd ▸ hX.mem_of_nb_mem hP hs) <;> assumption
        have hh : sideVerts vert (nb (L, a)) = sideVerts vert' (nb' (L', d)) := by
          rw [hP.verts_nb, hP'.verts_nb, hd]
        have := hpass _ _ (hstart _ hs _ hdX hh) hh (by rw [hP.nb_nb, hP'.nb_nb]; exact hsame.1)
        rwa [hP.nb_nb, hP'.nb_nb] at this
      have hmid : ∀ s ∈ nextSides nb X L a a', ∀ s' ∈ nextSides nb' X' L' c c',
          sideVerts vert s = sideVerts vert' s' → R s.1 s'.1 := by
        rintro s (⟨hsX, -⟩ | ⟨rfl, hb, hb'⟩) s' (⟨hsX', -⟩ | ⟨rfl, hd, hd'⟩) heq
        · exact hstart s hsX s' hsX' heq
        · have hmem : sideVerts vert s ∈ t.tris e o := by
            rw [← mem_coe, ← hX.image_eq]
            exact Set.mem_image_of_mem _ hsX
          rw [heq] at hmem
          obtain h | h := hX'.eq_or_eq hP' hcc hc hc' hL'F hflip (b := s'.2) hmem
          exacts [absurd h hd, absurd h hd']
        · refine absurd ?_ (hnew s.2 hb hb')
          show sideVerts vert (s.1, s.2) ∈ t.tris e o
          rw [Prod.mk.eta, heq, ← mem_coe, ← hX'.image_eq]
          exact Set.mem_image_of_mem _ hsX'
        · exact hLL
      rw [List.zip_cons_cons]
      exact List.forall_mem_cons.2
        ⟨hLL, ih hrest' (hr.leaves_eq ▸ ht) hY hY' hsame.2 hmid⟩

end IsLaid

/-! ### The pentagon -/

/-- Common triangles away from the changed ones do not matter. -/
theorem flipPoints_union {A A' Z : Triangles ι} (hZ : Disjoint Z A) :
    flipPoints (A ∪ Z) (A' ∪ Z) = flipPoints A A' := by
  rw [flipPoints, flipPoints]
  congr 1
  ext T
  simp only [mem_sdiff, mem_union]
  have : T ∈ A → T ∉ Z := fun h h' => disjoint_left.1 hZ h' h
  tauto

omit [DecidableEq ι] in
/-- The five points of a pentagon, listed without repetition. -/
theorem injective_fivePoints {a b c d e : ι} (hn : [a, b, c, d, e].Nodup) :
    Injective ![a, b, c, d, e] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hn
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, Ne.symm hab, Ne.symm hac,
      Ne.symm had, Ne.symm hae, Ne.symm hbc, Ne.symm hbd, Ne.symm hbe, Ne.symm hcd,
      Ne.symm hce, Ne.symm hde] at hij ⊢

/-- The two ways around a pentagon, two members missing `e`, `c` and three missing `b`, `d`, `a`,
touch the same triangles of the first fan and each common triangle once. -/
theorem sync_of_pentagon {a b c d e : ι} (hn : [a, b, c, d, e].Nodup) {X₀ : Triangles ι}
    (hX₀ : Disjoint X₀ (fan a b c d e ∪ fan d e a b c ∪ fan b c d e a ∪ fan c d e a b ∪
      fan e a b c d)) {l : List Λ} {l' : List Λ'}
    (hl : l.map (tetVerts vert) = [({a, b, c, d} : Finset ι), {a, b, d, e}])
    (hl' : l'.map (tetVerts vert') =
      [({a, c, d, e} : Finset ι), {a, b, c, e}, {b, c, d, e}]) :
    (∀ T ∈ fan a b c d e ∪ X₀, #(T) = 3 → (Touches vert l T ↔ Touches vert' l' T)) ∧
      ∀ T, #(T) = 3 → Touches vert l T → Touches vert' l' T →
        TouchesOnce vert l T ∧ TouchesOnce vert' l' T := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hn
  set V : Finset ι := {a, b, c, d, e} with hV
  have eE : ({a, b, c, d} : Finset ι) = V.erase e := by
    ext x; simp only [hV, mem_erase, mem_insert, mem_singleton]; grind
  have eC : ({a, b, d, e} : Finset ι) = V.erase c := by
    ext x; simp only [hV, mem_erase, mem_insert, mem_singleton]; grind
  have eB : ({a, c, d, e} : Finset ι) = V.erase b := by
    ext x; simp only [hV, mem_erase, mem_insert, mem_singleton]; grind
  have eD : ({a, b, c, e} : Finset ι) = V.erase d := by
    ext x; simp only [hV, mem_erase, mem_insert, mem_singleton]; grind
  have eA : ({b, c, d, e} : Finset ι) = V.erase a := by
    ext x; simp only [hV, mem_erase, mem_insert, mem_singleton]; grind
  rw [eE, eC] at hl
  rw [eB, eD, eA] at hl'
  have htou : ∀ T, Touches vert l T ↔ T ⊆ V ∧ (e ∉ T ∨ c ∉ T) := by
    intro T
    have hr : Touches vert l T ↔ ∃ Q ∈ l.map (tetVerts vert), T ⊆ Q := by
      simp [Touches, List.mem_map]
    rw [hr, hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      subset_erase]
    tauto
  have htou' : ∀ T, Touches vert' l' T ↔ T ⊆ V ∧ (b ∉ T ∨ d ∉ T ∨ a ∉ T) := by
    intro T
    have hr : Touches vert' l' T ↔ ∃ Q ∈ l'.map (tetVerts vert'), T ⊆ Q := by
      simp [Touches, List.mem_map]
    rw [hr, hl']
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      subset_erase]
    tauto
  have hcard : #(V) = 5 := by
    rw [hV, card_insert_of_notMem (by simp [hab, hac, had, hae]),
      card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      card_insert_of_notMem (by simp [hcd, hce]), card_pair hde]
  -- a triangle of five points misses exactly two
  have hmiss : ∀ T ⊆ V, #(T) = 3 → ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      x ≠ y → x ≠ z → y ≠ z → x ∈ T ∨ y ∈ T ∨ z ∈ T := by
    intro T hT hc3 x hx y hy z hz hxy hxz hyz
    by_contra h
    rw [not_or, not_or] at h
    have hsub : T ⊆ ((V.erase x).erase y).erase z := by
      simp only [subset_erase]
      exact ⟨⟨⟨hT, h.1⟩, h.2.1⟩, h.2.2⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp [hz, hxz.symm, hyz.symm]),
      card_erase_of_mem (by simp [hy, hxy.symm]), card_erase_of_mem hx, hcard, hc3] at this
    omega
  have mem : a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧ e ∈ V := by simp [hV]
  refine ⟨fun T hT h3 => ?_, fun T h3 hto hto' => ?_⟩
  · rw [htou, htou']
    refine ⟨fun ⟨hTV, h⟩ => ⟨hTV, ?_⟩, fun ⟨hTV, h⟩ => ⟨hTV, ?_⟩⟩
    all_goals
      obtain ⟨ha, hb, hc, hd, he⟩ := mem
      rw [mem_union] at hT
      rcases hT with hT | hT
      · simp only [fan, mem_insert, mem_singleton] at hT
        rcases hT with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton, not_or] <;> grind
      · -- the other triangles are not among the five points
        exfalso
        refine disjoint_left.1 hX₀ hT ?_
        have hf := injective_fivePoints hn'
        have himg : V = univ.image ![a, b, c, d, e] := by
          ext x
          simp [hV, Fin.exists_fin_succ, eq_comm]
        obtain ⟨T₀, -, rfl⟩ := subset_image_iff.1 (himg ▸ hTV)
        rw [card_image_of_injective _ hf] at h3
        have hfan : ∀ i j k l m : Fin 5, (fan i j k l m).image (Finset.image ![a, b, c, d, e]) =
            fan (![a, b, c, d, e] i) (![a, b, c, d, e] j) (![a, b, c, d, e] k) (![a, b, c, d, e] l)
              (![a, b, c, d, e] m) := fun i j k l m => by simp [fan, image_insert]
        have hmem : T₀ ∈ fan 0 1 2 3 4 ∪ fan 3 4 0 1 2 ∪ fan 1 2 3 4 0 ∪ fan 2 3 4 0 1 ∪
            fan 4 0 1 2 3 := by
          revert h3
          clear * - T₀
          revert T₀
          decide
        have := mem_image_of_mem (Finset.image ![a, b, c, d, e]) hmem
        simpa [image_union, hfan] using this
  · obtain ⟨hTV, h⟩ := (htou T).1 hto
    obtain ⟨-, h'⟩ := (htou' T).1 hto'
    obtain ⟨ha, hb, hc, hd, he⟩ := mem
    have hne : ¬(e ∉ T ∧ c ∉ T) ∧ ¬(b ∉ T ∧ d ∉ T) ∧ ¬(b ∉ T ∧ a ∉ T) ∧ ¬(d ∉ T ∧ a ∉ T) := by
      refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
      · rcases h' with z | z | z
        · exact (hmiss T hTV h3 e he c hc b hb (Ne.symm hce) (Ne.symm hbe) (Ne.symm hbc)).elim x
            fun h => h.elim y z
        · exact (hmiss T hTV h3 e he c hc d hd (Ne.symm hce) (Ne.symm hde) hcd).elim x
            fun h => h.elim y z
        · exact (hmiss T hTV h3 e he c hc a ha (Ne.symm hce) (Ne.symm hae) (Ne.symm hac)).elim x
            fun h => h.elim y z
      all_goals rcases h with z | z
      · exact (hmiss T hTV h3 b hb d hd e he hbd hbe hde).elim x fun h => h.elim y z
      · exact (hmiss T hTV h3 b hb d hd c hc hbd hbc (Ne.symm hcd)).elim x fun h => h.elim y z
      · exact (hmiss T hTV h3 b hb a ha e he (Ne.symm hab) hbe hae).elim x fun h => h.elim y z
      · exact (hmiss T hTV h3 b hb a ha c hc (Ne.symm hab) hbc hac).elim x fun h => h.elim y z
      · exact (hmiss T hTV h3 d hd a ha e he (Ne.symm had) hde hae).elim x fun h => h.elim y z
      · exact (hmiss T hTV h3 d hd a ha c hc (Ne.symm had) (Ne.symm hcd) hac).elim x
          fun h => h.elim y z
    obtain ⟨n1, n2, n3, n4⟩ := hne
    constructor
    · obtain ⟨L, M, rfl⟩ : ∃ L M, l = [L, M] := by
        obtain _ | ⟨L, _ | ⟨M, _ | _⟩⟩ := l <;> simp at hl ⊢
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      intro P hP Q hQ hPs hQs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ
      rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
        simp only [hl.1, hl.2, subset_erase] at hPs hQs <;>
        first
          | rfl
          | exact (n1 ⟨hPs.2, hQs.2⟩).elim
          | exact (n1 ⟨hQs.2, hPs.2⟩).elim
    · obtain ⟨L, M, N, rfl⟩ : ∃ L M N, l' = [L, M, N] := by
        obtain _ | ⟨L, _ | ⟨M, _ | ⟨N, _ | _⟩⟩⟩ := l' <;> simp at hl' ⊢
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl'
      intro P hP Q hQ hPs hQs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ
      rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;>
        simp only [hl'.1, hl'.2.1, hl'.2.2, subset_erase] at hPs hQs <;>
        first
          | rfl
          | exact (n2 ⟨hPs.2, hQs.2⟩).elim
          | exact (n2 ⟨hQs.2, hPs.2⟩).elim
          | exact (n3 ⟨hPs.2, hQs.2⟩).elim
          | exact (n3 ⟨hQs.2, hPs.2⟩).elim
          | exact (n4 ⟨hPs.2, hQs.2⟩).elim
          | exact (n4 ⟨hQs.2, hPs.2⟩).elim

end SpineCalculus.PolygonFlips
