import Canon.Lemmas.StatementNotions.PLBlobs.Fields
import Canon.Lemmas.StatementNotions.PLFields.Pieces
import Canon.StatementNotions.PLLocalRelations

/-!
# Relations that are an ideal for one gluing

The ideal law of a local relation concerns gluings in several steps, where parts of the boundary of
one ball may be glued together.  It is enough to ask it when a ball is glued from two of its parts
in one step.

## Main definitions

* `PLBlob.IsLocalRelation S U`: the submodules `U` are functorial, contain the differences of
  extended isotopic fields and are an ideal for one gluing.

## Main results

* `PLBlob.IsLocalRelation.single_sub_single_mem`: differences of glued fields.
-/

open Set Function PLTopology

universe w

namespace PLBlob

variable {n : ℕ} (S : SystemOfFields (n + 1)) {K : Type w} [CommRing K]

/-- The submodules `U` of linear combinations of fields on balls are preserved by homeomorphisms,
contain the differences of extended isotopic fields, and are an ideal if a ball is glued from two of
its parts in one step. -/
structure IsLocalRelation (U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
    Submodule K (S.Field B →₀ K)) : Prop where
  bd_eq_of_mem : ∀ {B hB b u}, u ∈ U B hB b → ∀ x ∈ u.support, S.bd x = b
  map_rel : ∀ {B B' : Manifold (n + 1)} (hB hB') (e : B.Homeo B') b,
    (U B hB b).map (Finsupp.lmapDomain K K (S.map e)) = U B' hB' (S.map e.boundary b)
  sub_mem : ∀ {B : Manifold (n + 1)} (hB : B.IsBall) {x y : S.Field B}, S.bd y = S.bd x →
    ExtendedIsotopic S x y → Finsupp.single x 1 - Finsupp.single y 1 ∈ U B hB (S.bd x)
  ideal : ∀ {B' B'' Z B : Manifold (n + 1)} {i : B' → Z} {j : B'' → Z} (hB' hB) (g : Gluing Z B)
    (r : S.Field B'') (glued : S.Field B' → S.Field B) {b' b u}, Manifold.IsSum i j →
      Injective (g.proj ∘ i) → Injective (g.proj ∘ j) → u ∈ U B' hB' b' →
        (∀ x ∈ u.support, S.Restricts (g.proj ∘ i) (glued x) x ∧
          S.Restricts (g.proj ∘ j) (glued x) r ∧ S.bd (glued x) = b) →
            u.mapDomain glued ∈ U B hB b

variable {S} {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
  Submodule K (S.Field B →₀ K)}

/-- If the difference of two fields on a part of a ball is a relation, then so is the difference of
the fields that are glued from them and a field on the other part. -/
theorem IsLocalRelation.single_sub_single_mem (hU : IsLocalRelation S U)
    {B' B'' Z B : Manifold (n + 1)} {i : B' → Z} {j : B'' → Z} (hB' : B'.IsBall) (hB : B.IsBall)
    (g : Gluing Z B) (hij : Manifold.IsSum i j) (hi : Injective (g.proj ∘ i))
    (hj : Injective (g.proj ∘ j)) {x x' : S.Field B'} {r : S.Field B''} {y y' : S.Field B}
    (hx : S.Restricts (g.proj ∘ i) y x) (hr : S.Restricts (g.proj ∘ j) y r)
    (hx' : S.Restricts (g.proj ∘ i) y' x') (hr' : S.Restricts (g.proj ∘ j) y' r)
    (hb : S.bd x = S.bd x') (h : Finsupp.single x 1 - Finsupp.single x' 1 ∈ U B' hB' (S.bd x)) :
    S.bd y = S.bd y' ∧ Finsupp.single y 1 - Finsupp.single y' 1 ∈ U B hB (S.bd y) := by
  classical
  obtain ⟨z, hzx, hzr⟩ := S.exists_sum hij x r
  obtain ⟨z', hzx', hzr'⟩ := S.exists_sum hij x' r
  have hyy : S.bd y = S.bd y' := S.bd_eq_of_restricts_proj g (S.restricts_sum hij hzx hzr hx hr)
    (S.restricts_sum hij hzx' hzr' hx' hr') (S.bd_eq_of_summands hij hzx hzx' hzr hzr' hb rfl)
  refine ⟨hyy, ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · have hcov (w) : w ∈ range (g.proj ∘ i) ∨ w ∈ range (g.proj ∘ j) := by
      obtain ⟨v, rfl⟩ := g.proj_surjective w
      exact (IsSum.exists_left_or_right hij v).imp (fun ⟨p, hp⟩ => ⟨p, congrArg g.proj hp⟩)
        fun ⟨p, hp⟩ => ⟨p, congrArg g.proj hp⟩
    rw [SystemOfFields.eq_of_restricts₂ hcov hx hr hx' hr', sub_self]
    exact zero_mem _
  · have := hU.ideal hB' hB g r (fun f => if f = x then y else y') (b := S.bd y) hij hi hj h
      fun f hf => by
        rcases Finset.mem_union.1 (Finsupp.support_sub hf) with hf | hf
        · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hf)
          simpa using ⟨hx, hr⟩
        · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hf)
          simpa [hne.symm, hyy] using ⟨hx', hr'⟩
    rwa [← Finsupp.lmapDomain_apply K K, map_sub, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single, if_pos rfl,
      if_neg hne.symm] at this

end PLBlob
