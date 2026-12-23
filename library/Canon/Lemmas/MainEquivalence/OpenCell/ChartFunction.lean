import Canon.Lemmas.MainEquivalence.OpenCell.FibreFunctions
import Canon.Lemmas.MainEquivalence.OpenCell.MovedPoints

/-!
# Functions of the position of a reduction

Let `Q → E` be a map of torsors along a map of groups `R → G` and `Q → F` one along `R → S`.  On an
affine scheme where `E` and `F` have sections a point of `Q` has a position in `G × S`.  A function
on `G × S` that is invariant under translation by `R` is a function on the base on these positions.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_positionFunction`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra

namespace AlgebraicGeometry.SchemeTorsor

variable {k H H' L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing L] [HopfAlgebra k L] {Y C C' : Over (Spec (CommRingCat.of k))}
  {p : Y ⟶ C} {q : Y ⟶ C'} {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C}
  {F : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) C'}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y} {r : Q.tot ⟶ E.tot}
  {d : Q.tot ⟶ F.tot} {π : H →ₐc[k] L} {π' : H' →ₐc[k] L}

/-- **Functions of the position** that are invariant under the group are functions on the base. -/
theorem exists_positionFunction [Mono p] (hr : r ≫ E.proj = Q.proj ≫ p)
    (hd : d ≫ F.proj = Q.proj ≫ q)
    (hra : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (hda : Q.act ≫ d = lift (fst _ _ ≫ d) (snd _ _ ≫ algHomEquivSpec (π' : H' →ₐ[k] L)) ≫ F.act)
    {A : Type u} [CommRing A] [Algebra k A] {u : overSpec (k := CommRingCat.of k) A ⟶ Y}
    {e : overSpec (k := CommRingCat.of k) A ⟶ E.tot} (he : e ≫ E.proj = u ≫ p)
    {s : overSpec (k := CommRingCat.of k) A ⟶ F.tot} (hs : s ≫ F.proj = u ≫ q)
    (φ : ∀ (B : Type u) [CommRing B] [Algebra k B], Points k H B → Points k H' B → B)
    (hφ : ∀ {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
      (g : Points k H B) (w : Points k H' B),
      φ B' (pointsMap k H f g) (pointsMap k H' f w) = f (φ B g w))
    (hinv : ∀ {B : Type u} [CommRing B] [Algebra k B] (g : Points k H B) (w : Points k H' B)
      (m : Points k L B), φ B (g * Points.comap π m) (w * Points.comap π' m) = φ B g w) :
    ∃ a : A, ∀ {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (x : overSpec (k := CommRingCat.of k) B ⟶ Q.tot) (g : Points k H B) (w : Points k H' B),
      E.moved (overSpecMap f ≫ e) g = x ≫ r → F.moved (overSpecMap f ≫ s) w = x ≫ d →
        φ B g w = f a := by
  let P := Q.pullback u
  have hP : ∀ {B : Type u} [CommRing B] [Algebra k B]
      (x : overSpec (k := CommRingCat.of k) B ⟶ P.tot),
      (x ≫ Q.pullbackFst u) ≫ Q.proj = (x ≫ P.proj) ≫ u := fun x => by
    rw [Category.assoc, Category.assoc, Q.pullbackFst_proj]
  choose g hg using fun (B : Type u) (_ : CommRing B) (_ : Algebra k B)
      (x : overSpec (k := CommRingCat.of k) B ⟶ P.tot) =>
    E.exists_moved_eq (x := (x ≫ P.proj) ≫ e) (y := (x ≫ Q.pullbackFst u) ≫ r) (by
      rw [Category.assoc, he, Category.assoc (x ≫ _), hr, ← Category.assoc, ← Category.assoc, hP])
  choose w hw using fun (B : Type u) (_ : CommRing B) (_ : Algebra k B)
      (x : overSpec (k := CommRingCat.of k) B ⟶ P.tot) =>
    F.exists_moved_eq (x := (x ≫ P.proj) ≫ s) (y := (x ≫ Q.pullbackFst u) ≫ d) (by
      rw [Category.assoc, hs, Category.assoc (x ≫ _), hd, ← Category.assoc, ← Category.assoc, hP])
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  obtain ⟨a, ha⟩ := exists_function_of_fibres P.proj (fun B _ _ x => φ B (g B _ _ x) (w B _ _ x))
    (fun {B B'} _ _ _ _ f x => by
      rw [← hφ]
      congr 1
      · refine E.moved_injective (x := ((overSpecMap f ≫ x) ≫ P.proj) ≫ e) ((hg B' _ _ _).trans ?_)
        have := comp_moved (E := E) (x := (x ≫ P.proj) ≫ e) f (g B _ _ x)
        rw [hg] at this
        simpa only [Category.assoc] using this
      · refine F.moved_injective (x := ((overSpecMap f ≫ x) ≫ P.proj) ≫ s) ((hw B' _ _ _).trans ?_)
        have := comp_moved (E := F) (x := (x ≫ P.proj) ≫ s) f (w B _ _ x)
        rw [hw] at this
        simpa only [Category.assoc] using this)
    (fun {B} _ _ x x' h => by
      obtain ⟨m, hm⟩ := Q.exists_moved_eq (x := x ≫ Q.pullbackFst u) (y := x' ≫ Q.pullbackFst u) (by
        rw [hP, hP, h])
      have h₁ : g B _ _ x' = g B _ _ x * Points.comap π m := by
        refine E.moved_injective (x := (x' ≫ P.proj) ≫ e) ?_
        rw [hg, moved_mul, ← h, hg, ← hm, moved_comp hra]
      have h₂ : w B _ _ x' = w B _ _ x * Points.comap π' m := by
        refine F.moved_injective (x := (x' ≫ P.proj) ≫ s) ?_
        rw [hw, moved_mul, ← h, hw, ← hm, moved_comp hda]
      rw [h₁, h₂, hinv])
  refine ⟨a, fun {B} _ _ f x g' w' hg' hw' => ?_⟩
  have hx : x ≫ Q.proj = overSpecMap f ≫ u := by
    rw [← cancel_mono p, Category.assoc, ← hr, ← Category.assoc, ← hg', moved_proj, Category.assoc,
      he, Category.assoc]
  obtain ⟨x', hx₁, hx₂⟩ : ∃ x' : overSpec (k := CommRingCat.of k) B ⟶ P.tot,
      x' ≫ Q.pullbackFst u = x ∧ x' ≫ P.proj = overSpecMap f :=
    ⟨(Q.isPullback_pullbackFst u).lift x (overSpecMap f) hx, IsPullback.lift_fst _ _ _ _,
      IsPullback.lift_snd _ _ _ _⟩
  refine (congrArg₂ (φ B) ?_ ?_).trans (ha f x' hx₂)
  · refine E.moved_injective (x := (x' ≫ P.proj) ≫ e) ?_
    rw [hg, hx₁, hx₂, hg']
  · refine F.moved_injective (x := (x' ≫ P.proj) ≫ s) ?_
    rw [hw, hx₁, hx₂, hw']

end AlgebraicGeometry.SchemeTorsor

end
