/-
Determinant lines of isomorphic groups.
-/
import Canon.StatementNotions.OpenModuli.DetLine

/-!
# Determinant lines of isomorphic groups

## Main results

* `StatementNotions.OpenModuli.linePower.ext_apply`: elements of a line are equal if their coordinates
  at one pair of bases are.
* `StatementNotions.OpenModuli.surfaceLine.bijective_pull`, `pairLine.bijective_pull`: maps that are
  bijective on cohomology are bijective on lines.
-/

open AlgebraicTopology ChainFactorization Function Module Set

universe u v w

namespace StatementNotions.OpenModuli

variable {K : Type v} [CommRing K] {d : ℤ} {V W V' W' : Type w} [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup V'] [AddCommGroup W']

theorem linePower.ext_apply {s t : linePower K d V W} {m n : ℕ} (b : Basis (Fin m) ℤ V)
    (c : Basis (Fin n) ℤ W) (h : s.1 m n b c = t.1 m n b c) : s = t := by
  refine Subtype.ext (funext fun m' => funext fun n' => funext fun b' => funext fun c' => ?_)
  obtain rfl := Fin.equiv_iff_eq.1 ⟨b'.indexEquiv b⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨c'.indexEquiv c⟩
  rw [s.2 _ _ b b' c c', t.2 _ _ b b' c c', h]

theorem linePower.leftInverse_map (e : V' ≃ₗ[ℤ] V) (f : W' ≃ₗ[ℤ] W) :
    LeftInverse (map (K := K) (d := d) e.symm f.symm) (map e f) := fun s =>
  Subtype.ext (funext fun m => funext fun n => funext fun b => funext fun c =>
    congrArg₂ (s.1 m n) (Basis.eq_of_apply_eq fun i => by simp)
      (Basis.eq_of_apply_eq fun i => by simp))

theorem linePower.bijective_map (e : V' ≃ₗ[ℤ] V) (f : W' ≃ₗ[ℤ] W) :
    Bijective (map (K := K) (d := d) e f) :=
  ⟨(leftInverse_map e f).injective, (leftInverse_map e.symm f.symm).surjective⟩

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {A : Set S} {B : Set T}
  {f : C(S, T)} {h : MapsTo f A B}

theorem surfaceLine.bijective_pull {hf : IsLineIso f h} :
    Bijective (pull (K := K) (d := d) f h hf) := linePower.bijective_map _ _

theorem pairLine.bijective_pull {hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)} :
    Bijective (pull (K := K) (d := d) f h hf) := linePower.bijective_map _ _

end StatementNotions.OpenModuli
