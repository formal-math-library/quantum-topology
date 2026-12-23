import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover
import Canon.StatementNotions.PLSkeinModule

/-!
# Local relations on a manifold

## Main results

* `PLBlob.LocalRelations.replace_mem_relations`: local relations on an embedded blob.
-/

open Set Function PLTopology PLBlob

universe w

namespace PLTopology

variable {k : ℕ} {X M M' : Manifold (k + 1)} {N : Manifold k} {a : M → X} {b : M' → X}
  {c : N → M.boundary} {c' : N → M'.boundary}

/-- The second manifold of a cover is the closure of the complement of the first one. -/
theorem IsCover.range_right (h : IsCover a b c c') : range b = closure (range a)ᶜ := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  let s := GluingSequence.glue (gluingOfCover hij h) (.homeo (.refl _))
  have hi : s.proj ∘ i = a := funext (gluingOfCover_proj_left hij h)
  have hj : s.proj ∘ j = b := funext (gluingOfCover_proj_right hij h)
  exact hi ▸ hj ▸ s.range_comp_right hij

end PLTopology

namespace PLBlob.LocalRelations

open SystemOfFields

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) {c : S.Field X.boundary}

/-- The fields that are obtained from `x` by changing its restriction to the blob `D`. -/
noncomputable def replaceOn (D : Blob X) (x : {x : S.Field X // S.bd x = c}) (e : S.Field D.ball) :
    {x : S.Field X // S.bd x = c} :=
  ⟨S.replace D e x.1, (bd_replace D e x.1).trans x.2⟩

/-- Local relations on an embedded blob. -/
theorem replace_mem_relations {D : Blob X} {R : Manifold (n + 1)} {N : Manifold n} {b : R → X}
    {p : N → D.ball.boundary} {p' : N → R.boundary} (h : IsCover D.map b p p')
    {x : {x : S.Field X // S.bd x = c}} (hx : S.IsCut {D} x.1) {r : S.Field R}
    (hr : S.Restricts b x.1 r) {u : S.Field D.ball →₀ K} (hu : u ∈ U.relOn D x.1) :
    u.mapDomain (replaceOn D x) ∈ U.relations c := by
  obtain ⟨M, i, j, hij⟩ := exists_isSum D.ball R
  have hi : (gluingOfCover hij h).proj ∘ i = D.map := funext (gluingOfCover_proj_left hij h)
  have hj : (gluingOfCover hij h).proj ∘ j = b := funext (gluingOfCover_proj_right hij h)
  have hD : Minimal (· ∈ ({D} : Finset (Blob X))) D :=
    ⟨Finset.mem_singleton_self D, fun _ hc _ => (Finset.mem_singleton.1 hc).ge⟩
  refine Submodule.subset_span ⟨D.ball, R, M, i, j, gluingOfCover hij h, D.isBall_ball, _, u, r,
    replaceOn D x, hij, hi.symm ▸ h.injective_left, hj.symm ▸ h.injective_right, hu,
    fun y hy => ?_, rfl⟩
  rw [hi, hj]
  refine ⟨?_, (hx.sameOutside_replace hD y).restricts h.injective_right.injOn h.range_right hr⟩
  have := (hx.replace hD y).restricts hD.1
  rwa [hx.restrict_replace_self hD (U.bd_eq_of_mem hu y hy).symm] at this

end PLBlob.LocalRelations
