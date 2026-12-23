/-
The plat closure of the plat word of a reversed braid word is the closure of the braid.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.Folds
import Canon.Lemmas.StrandChord.ClosedPlat.Reduction
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll

/-!
# The plat closure of a closed braid

For associators `Φ`, `Φ₂` such that turning all three strands sends `Φ` to the inverse of `Φ₂`,
the plat closure under `Φ` of the plat word of the reversed word of a braid is the closure of the
image of the braid under `Φ₂` times the inverse of its zigzag cabled on all strands times one
of its zigzags on each strand, in the space of unframed chord diagrams
(`StrandChord.Plat.comb_platWord_reverse`).
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup ChordDiagram

variable {R : Type*} [CommRing R]

/-- Turning all strands sends a product of elements whose turned elements are central to the
product of the turned elements. -/
theorem glue_turnAll_list_prod {ι : Type*} [DecidableEq ι] {l : List (CompletedChordAlgebra R ι)}
    (hc : ∀ x ∈ l, ∀ y, Commute (glue R (fun a => (a, 0)) (fun _ => true) x) y) :
    glue R (fun a => (a, 0)) (fun _ => true) l.prod =
      (l.map (glue R (fun a => (a, 0)) (fun _ => true))).prod := by
  induction l with
  | nil => exact glue_turnAll_one
  | cons x l ih =>
    rw [List.prod_cons, glue_turnAll_mul, ih fun y hy => hc y (List.mem_cons_of_mem _ hy),
      List.map_cons, List.prod_cons, (hc x (List.mem_cons_self ..) _).eq]

variable [Algebra ℚ R] {Φ Φ₂ : CompletedChordAlgebra R (Fin 3)}

namespace ClosedPlat

/-- The inverse of the zigzag cabled on all strands times one zigzag on each strand is central,
and turning sends it to the same element of the second associator. -/
theorem closureFactor_spec (h : IsAssociator R Φ) (h₂ : IsAssociator R Φ₂)
    (hturn : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse Φ₂) (n : ℕ) :
    (∀ y, Commute (cupFolds h₂ n n * capFolds h₂ n n) y) ∧
      glue R (fun a => (a, 0)) (fun _ => true) (cupFolds h n n * capFolds h n n) =
        cupFolds h₂ n n * capFolds h₂ n n := by
  rw [cupFolds_mul_capFolds, cupFolds_mul_capFolds]
  set ν := pull R (fun _ : Fin n => some (0 : Fin 1)) (Ring.inverse (zigzag R Φ₂)) with hν
  have hνc : ∀ y, Commute ν y := fun y => commute_pull_const R 0 _ y
  have hlc : ∀ (Ψ : CompletedChordAlgebra R (Fin 3)) (x : CompletedChordAlgebra R (Fin n)),
      x ∈ List.ofFn (fun s : Fin n =>
        pull R (fun a => if a = s then some 0 else none) (zigzag R Ψ)) → ∀ y, Commute x y := by
    intro Ψ x hx y
    rw [List.mem_ofFn] at hx
    obtain ⟨s, rfl⟩ := hx
    exact commute_pull_single _ s
      (fun a ha => by by_contra hne; exact ha (if_neg hne)) _ y
  have hz := glue_turnAll_zigzag h₂ hturn
  have hzi : glue R (fun a => (a, 0)) (fun _ => true) (Ring.inverse (zigzag R Φ)) =
      Ring.inverse (zigzag R Φ₂) := by
    rw [glue_turnAll_inverse (isUnit_zigzag h), hz]
  have hmap : (List.ofFn fun s : Fin n =>
      pull R (fun a => if a = s then some 0 else none) (zigzag R Φ)).map
        (glue R (fun a => (a, 0)) (fun _ => true)) = List.ofFn fun s : Fin n =>
      pull R (fun a => if a = s then some 0 else none) (zigzag R Φ₂) := by
    rw [List.map_ofFn]
    congr 1
    funext s
    rw [Function.comp_apply, glue_turnAll_pull, hz]
  refine ⟨fun y => (hνc y).mul_left (Commute.list_prod_left _ y fun x hx => hlc Φ₂ x hx y), ?_⟩
  rw [glue_turnAll_mul, glue_turnAll_pull, hzi, glue_turnAll_list_prod, hmap, (hνc _).eq]
  intro x hx y
  exact hlc Φ₂ _ (hmap ▸ List.mem_map_of_mem hx) y

end ClosedPlat

open ClosedPlat

/-- **The plat closure of a closed braid.**  For two associators such that turning sends the
first to the inverse of the second, the plat closure under the first of the plat word of a
reversed word is, in the space of unframed chord diagrams, the closure of the image of the word
under the second times its inverse zigzag cabled on all strands times one of its zigzags on each
strand. -/
theorem Plat.comb_platWord_reverse (h : IsAssociator R Φ) (h₂ : IsAssociator R Φ₂)
    (hturn : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse Φ₂)
    {n k : ℕ} (w : List (Fin (n - 1) × Bool)) (f : Fin k → Fin n) {comp : Fin n → Fin k}
    {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (hf : ∀ i, f i ∈ o i)
    (hcyc : ∀ i, (o i).map (toPerm n (BraidGroup.mk n (FreeGroup.mk w))).symm = (o i).rotate 1)
    (d : ℕ) :
    (comb h (Kontsevich.Plat.platWord w.reverse) f d : ReducedSpace R k) =
      Space.toReduced R k (ChordAlgebra.closures R comp o
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          ((braidRep h₂ n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
            (pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ₂)) *
              (List.ofFn fun s : Fin n =>
                pull R (fun a => if a = s then some 0 else none) (zigzag R Φ₂)).prod)))) := by
  obtain ⟨v, rfl⟩ : ∃ v, v.reverse = w := ⟨w.reverse, List.reverse_reverse w⟩
  rw [List.reverse_reverse]
  have hright : (braidRep h₂ n (BraidGroup.mk n (FreeGroup.mk v.reverse))).right =
      (braidRep h n (BraidGroup.mk n (FreeGroup.mk v))).right⁻¹ := by
    have e := congrArg (fun g => g.unop.right) (turnBraidHom_braidRep h h₂ hturn v)
    simpa [turnBraidHom] using e.symm
  have hleft := glue_turnAll_left_braidRep h h₂ hturn v
  set g := braidRep h n (BraidGroup.mk n (FreeGroup.mk v)) with hg
  have hπ : g.right = toPerm n (BraidGroup.mk n (FreeGroup.mk v)) :=
    right_braidRepOfPair h.isBraidingPair n _
  have hcyc' : ∀ i, (o i).map g.right = (o i).rotate 1 := by
    intro i
    have e : (toPerm n (BraidGroup.mk n (FreeGroup.mk v.reverse))) = g.right⁻¹ := by
      rw [← hright]
      exact (right_braidRepOfPair h₂.isBraidingPair n _).symm
    rw [← hcyc i, e]
    rfl
  set τ := toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platWord v)))
    with hτ
  have heven : ∀ j, τ (Plat.even j) = Plat.even (g.right j) := fun j =>
    Fin.ext (by rw [hπ, hτ, Kontsevich.Plat.toPerm_platWord_even v j (Plat.val_even j)]; rfl)
  have hodd : ∀ j, τ (Plat.odd j) = Plat.odd j := fun j =>
    Kontsevich.Plat.toPerm_platWord_odd v (by rw [Plat.val_odd]; omega)
  have hmid : pull R (evenPlaces n) g.left.val =
      pull R (fun c : Fin (2 * n) =>
          if c.val % 2 = 0 then some (g.right.symm (Plat.slot c)) else none)
        (permute R g.right⁻¹ g.left.val) := by
    unfold permute
    rw [pull_pull]
    refine congrArg (fun e => pull R e g.left.val) (funext fun c => ?_)
    unfold evenPlaces
    split_ifs
    · simp [Equiv.Perm.inv_def]
    · rfl
  rw [comb_platWord h f v, ← hτ, ← hg, Units.val_mul, Units.val_mul, val_pullU, hmid,
    permAut_apply, val_pullU, kappaC_cut heven hodd ho hnd hf hcyc']
  obtain ⟨hc, hct⟩ := closureFactor_spec h h₂ hturn n
  refine congrArg (fun x => Space.toReduced R k (ChordAlgebra.closures R comp o
    (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d x))) ?_
  show glue R (fun a => (a, 0)) (fun _ => true)
      (permute R g.right⁻¹ g.left.val * cupFolds h n n * capFolds h n n) = _
  have hperm : glue R (fun a => (a, 0)) (fun _ => true) (permute R g.right⁻¹ g.left.val) =
      (braidRep h₂ n (BraidGroup.mk n (FreeGroup.mk v.reverse))).left.val := by
    unfold permute
    rw [glue_turnAll_pull, hleft, pull_pull]
    refine (congrArg (fun e => pull R e _) (funext fun c => ?_)).trans (pull_some R _)
    simp [hπ, Equiv.Perm.inv_def]
  rw [mul_assoc, glue_turnAll_mul, hct, hperm, (hc _).eq, cupFolds_mul_capFolds]

end StrandChord
