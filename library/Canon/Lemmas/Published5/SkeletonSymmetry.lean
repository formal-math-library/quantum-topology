/-
Signs and reversals of chord diagrams on a skeleton.
-/
import Canon.Lemmas.Published5.SkeletonChords
import Canon.Lemmas.Published5.StrandReversal
import Canon.Lemmas.StrandChord.EvenAssociator

/-!
# Signs and reversals of chord diagrams on a skeleton

Two maps of the algebra of chord diagrams on strands to itself respect the chord diagrams that
become equal when some of the strands are closed to circles: the map that gives every chord the sign
`-1`, and the reversal of all the strands. So they act on the chord diagrams on the skeleton.

## Main results

* `Published5.SkeletonChords.map_parity`: the sign.
* `Published5.SkeletonChords.map_reverseStrands`: the reversal.
-/

namespace Published5.SkeletonChords

open StrandChord Jacobi FiniteTypeFoundations

variable (R : Type*) [CommRing R] {X : Type} [DecidableEq X] (closed : X → Bool)

/-- The sign of the chords is its own inverse. -/
theorem parity_involutive :
    Function.Involutive (ChordAlgebra.parity R X).toLinearMap := by
  intro x
  refine LinearMap.congr_fun (f := (ChordAlgebra.parity R X).toLinearMap ∘ₗ
    (ChordAlgebra.parity R X).toLinearMap) (g := LinearMap.id)
    (LinearMap.ext_on (ChordAlgebra.span_range_of R) ?_) x
  rintro _ ⟨D, rfl⟩
  have h := ChordAlgebra.parity_of_mem R (x := ChordAlgebra.of R X D) (d := D.degree)
    (Submodule.subset_span ⟨D, rfl, rfl⟩)
  rw [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    h, map_smul, h, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- The sign of the chords respects the identification of the chord diagrams on the skeleton. -/
theorem map_parity :
    (Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
      TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
      y = ChordAlgebra.of R X D - ChordAlgebra.of R X E}).map
        (LinearEquiv.ofInvolutive _ (parity_involutive R (X := X))).toLinearMap =
      Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
        TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
        y = ChordAlgebra.of R X D - ChordAlgebra.of R X E} := by
  set N := Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
    TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
    y = ChordAlgebra.of R X D - ChordAlgebra.of R X E}
  set f := LinearEquiv.ofInvolutive _ (parity_involutive R (X := X))
  have key : ∀ x ∈ N, f x ∈ N := by
    intro x hx
    refine (Submodule.span_le (p := N.comap f.toLinearMap)).mpr ?_ hx
    rintro _ ⟨D, E, h, rfl⟩
    have hdeg : E.degree = D.degree :=
      (degree_chordTangle E).symm.trans
        ((TangleDiagram.degree_eq_of_iso h).trans (degree_chordTangle D))
    have hD := ChordAlgebra.parity_of_mem R (x := ChordAlgebra.of R X D) (d := D.degree)
      (Submodule.subset_span ⟨D, rfl, rfl⟩)
    have hE := ChordAlgebra.parity_of_mem R (x := ChordAlgebra.of R X E) (d := D.degree)
      (Submodule.subset_span ⟨E, hdeg, rfl⟩)
    change ChordAlgebra.parity R X (ChordAlgebra.of R X D - ChordAlgebra.of R X E) ∈ N
    rw [map_sub, hD, hE, ← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, E, h, rfl⟩)
  refine le_antisymm ?_ fun x hx => ⟨f x, key x hx, parity_involutive R x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact key x hx

/-- The Jacobi diagram of a chord diagram with all its strands reversed. -/
theorem iso_chordTangle_reverse (κ : X → SiteKind) (D : StrandChord.Diagram X) :
    TangleDiagram.Iso κ (relist (chordTangle D)
        (fun x => ((chordTangle D).legs x).reverse) fun _ => (List.reverse_perm _).symm)
      (chordTangle (reverseStrands.diagram D)) := by
  let f : X × ℕ → X × ℕ := fun z => (z.1, D.count z.1 - 1 - z.2)
  have hf : Set.InjOn f (Raw.points D.chords : Set (X × ℕ)) := by
    rintro ⟨x, h⟩ hx ⟨y, k⟩ hy hxy
    have hx' := (D.mem_points_iff x h).mp hx
    have hy' := (D.mem_points_iff y k).mp hy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    obtain rfl : x = y := h1
    have h2' : D.count x - 1 - h = D.count x - 1 - k := h2
    exact Prod.ext rfl (by show h = k; omega)
  let key : {z // z ∈ Raw.points D.chords} → X × ℕ := fun a => f a.1
  have hkey : Function.Injective key := fun a b h => Subtype.ext (hf a.2 b.2 h)
  have hlegs : ∀ s, (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) s).reverse =
      sortByHeight key s := by
    intro s
    refine eq_of_increasing (key := key) ?_ (pairwise_sortByHeight hkey s) fun a => ?_
    · rw [List.pairwise_reverse]
      refine (pairwise_sortByHeight Subtype.val_injective s).imp_of_mem fun {a b} ha hb h => ?_
      have h1 : a.1.1 = s := (mem_sortByHeight _).mp ha
      have h2 : b.1.1 = s := (mem_sortByHeight _).mp hb
      have h3 := (D.mem_points_iff b.1.1 b.1.2).mp b.2
      show D.count b.1.1 - 1 - b.1.2 < D.count a.1.1 - 1 - a.1.2
      rw [h2] at h3 ⊢
      rw [h1]
      omega
    · rw [List.mem_reverse]
      exact (mem_sortByHeight _).trans (mem_sortByHeight key).symm
  have hpair : ∀ a : {z // z ∈ Raw.points D.chords}, s(a.1, (partner a).1) ∈ D.chords :=
    mk_partner_mem
  have hiso := chordTangle_ofRaw_iso (partner_involutive D.isValid_chords)
    (partner_ne D.isValid_chords) hkey
    (D.isValid_chords.image hf) (fun a => Finset.mem_image.mpr ⟨_, hpair a, rfl⟩)
    (fun z hz => by
      rw [Raw.points_image] at hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨⟨y, hy⟩, rfl⟩) κ
  refine TangleDiagram.Iso.trans (TangleDiagram.Iso.of_pair
    (D := relist (chordTangle D) _ _) (E := placedTangle key partner _ _)
    (Equiv.refl (Fin 0)) (Equiv.refl _) ?_ fun s => SiteKind.SameLegs.of_eq _
      ((hlegs s).symm.trans (List.map_id _).symm)) hiso
  rintro (⟨v, _⟩ | a)
  · exact v.elim0
  · rfl

/-- The reversal of all the strands respects the identification of the chord diagrams on the
skeleton. -/
theorem map_reverseStrands :
    (Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
      TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
      y = ChordAlgebra.of R X D - ChordAlgebra.of R X E}).map (reverseStrands R X).toLinearMap =
      Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
        TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
        y = ChordAlgebra.of R X D - ChordAlgebra.of R X E} := by
  set N := Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
    TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
    y = ChordAlgebra.of R X D - ChordAlgebra.of R X E}
  have key : ∀ x ∈ N, reverseStrands R X x ∈ N := by
    intro x hx
    refine (Submodule.span_le (p := N.comap (reverseStrands R X).toLinearMap)).mpr ?_ hx
    rintro _ ⟨D, E, h, rfl⟩
    change reverseStrands R X (ChordAlgebra.of R X D - ChordAlgebra.of R X E) ∈ N
    rw [map_sub, reverseStrands_of, reverseStrands_of]
    refine Submodule.subset_span ⟨_, _, ((iso_chordTangle_reverse _ D).symm.trans ?_).trans
      (iso_chordTangle_reverse _ E), rfl⟩
    obtain ⟨f, g, hg, hl⟩ := h
    refine ⟨f, g, hg, fun x => ?_⟩
    change (skeletonKinds closed x).SameLegs ((chordTangle E).legs x).reverse
      (((chordTangle D).legs x).reverse.map g)
    rw [List.map_reverse]
    have hx := hl x
    revert hx
    cases skeletonKinds closed x <;> intro hx
    · exact congrArg List.reverse hx
    · exact List.IsRotated.reverse hx
    · exact ((List.reverse_perm _).trans hx).trans (List.reverse_perm _).symm
    · exact ((List.reverse_perm _).trans hx).trans (List.reverse_perm _).symm
  refine le_antisymm ?_ fun x hx =>
    ⟨reverseStrands R X x, key x hx, reverseStrands.involutive R x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact key x hx

end Published5.SkeletonChords
