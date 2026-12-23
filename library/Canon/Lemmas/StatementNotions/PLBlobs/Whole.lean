/-
A ball as a blob in itself.
-/
import Canon.Lemmas.StatementNotions.PLBlobs.Coarsening

/-!
# The whole ball as a blob

A ball is a blob in itself, and it can be added to every configuration of blobs in it.

## Main results

* `PLBlob.Blob.exists_whole`, `PLBlob.Blob.le_whole`, `PLBlob.SystemOfFields.IsCut.of_whole`.
-/

open Set PLTopology

namespace PLBlob

variable {k n : ℕ}

/-- A homeomorphism onto the glued manifold is a part of every gluing decomposition. -/
theorem GluingSequence.hasPart_homeo {D M W : Manifold k} (h : GluingSequence M W) (e : D.Homeo W) :
    h.HasPart e := by
  induction h with
  | homeo f =>
    let g := e.trans f.symm
    obtain ⟨R, j, hj⟩ := Manifold.exists_isSum g.isPL (EquivLike.injective g)
      ((EquivLike.surjective g).range_eq ▸ isClopen_univ)
    exact .first hj (funext fun x => f.apply_symm_apply _)
  | glue g h ih => exact .inr (ih e)

/-- A ball is a blob in itself. -/
theorem Blob.exists_whole {X : Manifold (k + 1)} (hX : X.IsBall) :
    ∃ (b : Blob X) (e : b.ball.Homeo X), ⇑e = b.map :=
  exists_of_isPart hX (isPart_id X)

variable {X : Manifold (k + 1)} {b : Blob X} {e : b.ball.Homeo X} (he : ⇑e = b.map)
include he

/-- All blobs lie inside the whole ball. -/
theorem Blob.le_whole (a : Blob X) : a ≤ b :=
  ⟨e.symm ∘ a.map, IsPart.comp ⟨_, .homeo e.symm, GluingSequence.hasPart_homeo _ _⟩ a.isPart_map,
    funext fun _ => he ▸ e.apply_symm_apply _⟩

/-- The whole ball can be added to every configuration. -/
theorem SystemOfFields.IsCut.of_whole {S : SystemOfFields n} {P Q : Finset (Blob X)}
    (hQ : ∀ c ∈ Q, c = b ∨ c ∈ P) {x : S.Field X} (hx : S.IsCut P x) : S.IsCut Q x := by
  obtain ⟨M, h, m, hm, hP⟩ := hx
  refine ⟨M, h, m, hm, fun c hc => ?_⟩
  obtain rfl | hc := hQ c hc
  exacts [he ▸ h.hasPart_homeo e, hP c hc]

end PLBlob
