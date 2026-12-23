/-
The non-elliptic G2 webs from the empty word are grown webs of weight paths.
-/
import Canon.Lemmas.Skein.Spider.G2.Closure
import Canon.Lemmas.Skein.Spider.G2.Echelon

/-!
# Classification of non-elliptic G2 webs

A web from the empty word is reducible or grown.  A reducible one contains a loop or a face with
fewer than six sides, so a non-elliptic web is the grown web of a weight path to zero, and there
are no more non-elliptic webs with `k` ends than weight paths of length `k`.

## Main results

* `Skein.G2Layers.exists_grow_iso_of_isNonElliptic`: non-elliptic webs are grown.
* `Skein.G2.finite_nonElliptic`, `Skein.G2.card_nonElliptic_le`: they are at most the paths.
-/

namespace Skein.G2Layers

open PlanarWebSignature PresentedBicategory
open G2 (Label Fits)

/-- The face of a monogon with one leg below, as the picture of the spider with an arc. -/
theorem monogon_iso : Iso 1 (fork 0 ++ [(0, .cap ())])
    (slicesOf G2.monogonLayers ++ [(0, .cap ())]) := by
  have h₁ : Iso 1 (fork 0 ++ [(0, .cap ())])
      ((0, .cup ()) :: fork 0 ++ [(0, .cap ()), (0, .cap ())]) :=
    (iso_of_rewrite (l := [(0, .cup), (0, .fork), (0, .cap), (0, .cap)])
      (l' := [(0, .fork), (0, .cap)]) [(2, .swap), (1, .swap), (0, .slide)] rfl).symm
  exact h₁.trans (((cup_fork_vert.shift 0 1).append_right [(0, .cap ()), (0, .cap ())]))

/-- The bigon with one leg below, as the picture of the spider. -/
theorem bigon_iso : Iso 1 (chain 0) (slicesOf G2.bigonLayers) :=
  ((fork_iso.shift 0 0).append_right (fork 1 ++ [(0, .cap ())])).trans
    (fork_iso.inside 1 0 [(1, .vertex ()), (0, .cap ())] [(0, .cap ())] rfl)

/-- A triangle, square or pentagon with one leg below, as the picture of the spider with an arc. -/
theorem polygon_iso (m : Fin 3) : Iso 1 (chain (m.1 + 1))
    (shift 1 (slicesOf (G2.polygonLayers (m.1 + 1))) ++ [(0, .cap ())]) := by
  have forks : ∀ (ls : List ℕ) (n : ℕ), (∀ j (h : j < ls.length), ls[j] < n + j) →
      Iso n (ls.flatMap fork) (ls.flatMap fun i => [(i + 1, .vertex ()), (i, .cap ())]) := by
    intro ls
    induction ls with
    | nil => exact fun n _ => Iso.refl n _
    | cons i ls ih =>
      intro n hn
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt (hn 0 (Nat.succ_pos _))
      have h₁ : Iso (i + v + 1) (fork i) [(i + 1, .vertex ()), (i, .cap ())] := by
        have := (fork_iso.beside (i := i) (n := i + v + 1) (by omega))
        simpa [shift_fork, shift_cons, show shift i ([] : List Layer) = [] from rfl] using this
      refine (h₁.append_right _).trans ?_
      refine Iso.append_left (m := i + v + 2) ?_ (ih _ fun j hj => ?_)
      · simp [exec, act, Piece.dom, Piece.cod]
        omega
      · have := hn (j + 1) (Nat.succ_lt_succ hj)
        simp at this
        omega
  have h₁ : Iso 1 (chain (m.1 + 1)) ([(1, .vertex ()), (0, .cap ())] ++
      ([(2, .vertex ()), (1, .cap ())] ++
        (List.range (m.1 + 1)).flatMap (fun i => [(i + 1, .vertex ()), (i, .cap ())]) ++
          [(m.1 + 1, .cap ())])) := by
    have := (forks ([0, 1] ++ List.range (m.1 + 1)) 1 (by
      fin_cases m <;> decide)).append_right [(m.1 + 1, .cap ())]
    simpa [chain, List.append_assoc] using this
  refine h₁.trans ?_
  have hb : ∃ v', exec 2 ([(2, .vertex ()), (1, .cap ())] ++
      (List.range (m.1 + 1)).flatMap (fun i => [(i + 1, .vertex ()), (i, .cap ())]) ++
        [(m.1 + 1, .cap ())]) = some v' := by
    fin_cases m <;> exact ⟨_, rfl⟩
  obtain ⟨v', hb⟩ := hb
  have h₂ := ((Iso.exchange_list (n := 2) (n' := 0) (a := [(0, .cap ())]) rfl hb).append_left
    (n := 1) (p := [(1, .vertex ())]) rfl)
  fin_cases m <;> exact h₂

/-- A reducible web is elliptic. -/
theorem not_isNonElliptic_of_reducible {k : ℕ} {d : G2.singleSignature.Web [] (G2.strands k)}
    (h : Reducible 0 (slicesOf d.1)) : ¬ G2.IsNonElliptic (Quot.mk _ d) := by
  intro hne
  obtain ⟨hloop, hmono, hbigon, hpoly⟩ := hne d rfl
  obtain ⟨u, v, w, B, p, q, hB, hp, hi⟩ := h
  have hp' := runs_of_exec hp
  rw [strands_add, strands_add] at hp'
  have hu : (G2.strands u).length = u := List.length_replicate ..
  cases hB with
  | loop =>
    exact hloop (contains_of_sliceIso (P := ⟨_, G2.loopLayers_isWeb⟩) hp' (by
      rw [hu]
      exact hi))
  | monogon =>
    refine hmono (contains_of_sliceIso (P := ⟨_, G2.monogonLayers_isWeb⟩) (pre := p)
      (l := G2.strands u)
      (r := G2.strands (1 + v)) (post := shift u [(0, .cap ())] ++ q) ?_ ?_)
    · refine hp'.trans ?_
      rw [strands_add 1 v]
      simp
    · rw [hu]
      refine hi.trans (((monogon_iso.shift u v).append_left hp).append_right q |>.trans ?_)
      simpa [shift_append, List.append_assoc] using Iso.refl 0 _
  | face m =>
    obtain ⟨_ | m, hm⟩ := m
    · refine hbigon (contains_of_sliceIso (P := ⟨_, G2.bigonLayers_isWeb⟩) (post := q) hp' ?_)
      rw [hu]
      exact hi.trans (((bigon_iso.shift u v).append_left hp).append_right q)
    · refine hpoly ⟨m, by omega⟩ (contains_of_sliceIso (pre := p)
        (P := ⟨_, G2.polygonLayers_isWeb ⟨m, by omega⟩⟩) (l := G2.strands (u + 1))
        (r := G2.strands v) (post := shift u [(0, .cap ())] ++ q) ?_ ?_)
      · refine hp'.trans ?_
        rw [strands_add u 1]
        simp
      · rw [List.length_replicate]
        refine hi.trans
          ((((polygon_iso ⟨m, by omega⟩).shift u v).append_left hp).append_right q |>.trans ?_)
        simpa [shift_append, shift_shift, List.append_assoc] using Iso.refl 0 _

/-- The slices of a web from the empty word fit. -/
theorem exec_slicesOf {k : ℕ} (d : G2.singleSignature.Web [] (G2.strands k)) :
    exec 0 (slicesOf d.1) = some k := by
  have h := runs_eq_exec 0 (slicesOf d.1)
  rw [show G2.strands 0 = [] from rfl, runs_slicesOf d.2] at h
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h.symm
  have := congrArg List.length e
  simp at this
  rw [ht, this]

/-- A non-elliptic web is isotopic to the grown web of a path. -/
theorem exists_grow_iso_of_isNonElliptic {k : ℕ} {d : G2.singleSignature.Web [] (G2.strands k)}
    (h : G2.IsNonElliptic (Quot.mk _ d)) :
    ∃ π g, Grow π g ∧ π.length = k ∧ Iso 0 (slicesOf d.1) g := by
  rcases good_of_exec (exec_slicesOf d) with hr | ⟨π, g, hg, hi⟩
  · exact absurd h (not_isNonElliptic_of_reducible hr)
  · refine ⟨π, g, hg, ?_, hi⟩
    exact Option.some.inj (hg.exec_eq.symm.trans (hi.exec_eq.symm.trans (exec_slicesOf d)))

/-- The class of the grown web of a path. -/
noncomputable def grownClass {k : ℕ} (π : {π : List Label // G2.IsReturn k π}) :
    G2.singleSignature.WebClass [] (G2.strands k) :=
  Quot.mk _ (webOf (exists_grow π.1 π.2.1).choose
    ((runs_of_exec (exists_grow π.1 π.2.1).choose_spec.exec_eq).trans (by rw [π.2.2])))

/-- Every non-elliptic class is that of a grown web. -/
theorem exists_grownClass_eq {k : ℕ} (c : G2.singleSignature.WebClass [] (G2.strands k))
    (h : G2.IsNonElliptic c) : ∃ π, grownClass π = c := by
  obtain ⟨d, rfl⟩ := Quot.exists_rep c
  obtain ⟨π, g, hg, hl, hi⟩ := exists_grow_iso_of_isNonElliptic h
  let π' : {π : List Label // G2.IsReturn k π} := ⟨π, hg.fits, hl⟩
  refine ⟨π', ?_⟩
  have he := ((exists_grow π'.1 π'.2.1).choose_spec.iso hg).trans hi.symm
  conv_rhs => rw [← webOf_slicesOf d]
  exact SliceIso.class_eq he _ _

end Skein.G2Layers

namespace Skein.G2

open PlanarWebSignature

/-- There are finitely many non-elliptic classes of webs with given ends. -/
theorem finite_nonElliptic (k : ℕ) :
    Finite {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} :=
  Finite.of_injective (fun c => (G2Layers.exists_grownClass_eq c.1 c.2).choose) fun a b h =>
    Subtype.ext (by
      rw [← (G2Layers.exists_grownClass_eq a.1 a.2).choose_spec,
        ← (G2Layers.exists_grownClass_eq b.1 b.2).choose_spec]
      exact congrArg G2Layers.grownClass h)

/-- There are no more non-elliptic classes with `k` ends than weight paths to zero of length
`k`. -/
theorem card_nonElliptic_le (k : ℕ) :
    Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} ≤
      Nat.card {π : List Label // IsReturn k π} :=
  Nat.card_le_card_of_injective
    (fun c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =>
      (G2Layers.exists_grownClass_eq c.1 c.2).choose) fun a b h =>
    Subtype.ext (by
      rw [← (G2Layers.exists_grownClass_eq a.1 a.2).choose_spec,
        ← (G2Layers.exists_grownClass_eq b.1 b.2).choose_spec]
      exact congrArg G2Layers.grownClass h)

end Skein.G2
