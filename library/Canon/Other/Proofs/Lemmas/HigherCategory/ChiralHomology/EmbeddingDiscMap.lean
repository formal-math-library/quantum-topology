import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscMap
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OverPoint

/-!
# Discs in a framed manifold as discs in the ambient space

An open subset of a framed manifold in `ℝ^N × ℝ^n` is a framed member over the point, and a family
of framed embeddings of one disc into it is the same as a family of discs in `ℝ^∞ × ℝ^n` lying in
that member.

## Main definitions

* `Canon.FramedSubmanifold.openMember`: an open subset as a member over the point.
* `Canon.FramedEmbeddingFamily.toDiscMap`, `Canon.DiscMap.toEmbedding`: the two translations.
-/

open CategoryTheory Set
open scoped unitInterval

namespace Canon

variable {n N l l' : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}

namespace FramedSubmanifold

/-- An open subset as a framed member over the point. -/
noncomputable def openMember (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
    (U : TopologicalSpace.Opens M.carrier) : FramedMember n (SimplexCategory.mk 0) where
  carrier := M.overPoint U
  exists_chart :=
    ⟨N, fun _ hp _ hj ↦ M.eq_zero_of_mem_overPoint U hp hj, M.isFibrewiseSubmanifold_overPoint U⟩
  framing := M.overPointFraming U

theorem openMember_isOpenPart {U V : TopologicalSpace.Opens M.carrier} (h : U ≤ V) :
    (M.openMember U).IsOpenPart (𝟙 _) (M.openMember V) :=
  ⟨M.isOpenPullback_overPoint h, (M.overPointFraming_pull h).symm⟩

theorem disjoint_openMember {U V : TopologicalSpace.Opens M.carrier} (h : Disjoint U V) :
    Disjoint (M.openMember U).carrier (M.openMember V).carrier :=
  M.disjoint_overPoint U h

theorem underPoint_inclLinear {U : TopologicalSpace.Opens M.carrier} {p : M.overPoint U}
    {q : M.carrier} (h : p.1.1 = Bordism.inclLinear n N q.1) : M.underPoint U p = q :=
  Subtype.ext (by
    show Bordism.projLinear n N p.1.1 = q.1
    rw [h, Bordism.projLinear_inclLinear])

end FramedSubmanifold

namespace FramedEmbeddingFamily

/-- A family of framed embeddings of one disc, followed by the inclusion into the ambient
space. -/
noncomputable def toDiscMap (j : FramedEmbeddingFamily M 1 l) : DiscMap n l where
  toFun x s := Bordism.inclLinear n N (j.toFun 0 x s).1
  homotopy := j.homotopy.comp ⟨fun q ↦ ((((0 : Fin 1), q.1.1), q.1.2), q.2), by fun_prop⟩
  smooth N' := j.smooth_linear ((Bordism.projLinear n N').comp (Bordism.inclLinear n N)) 0
  injective s x y h := by
    have h' : j.toFun 0 x s = j.toFun 0 y s :=
      Subtype.ext (Function.LeftInverse.injective Bordism.projLinear_inclLinear h)
    exact congrArg Prod.snd (j.injective s (a₁ := (0, x)) (a₂ := (0, y)) h' :)
  det_ne_zero q := j.det_ne_zero _
  homotopy_zero p := j.homotopy_zero _

theorem liesIn_toDiscMap (j : FramedEmbeddingFamily M 1 l) {U : TopologicalSpace.Opens M.carrier}
    (h : ∀ x s, j.toFun 0 x s ∈ U) (base : C(TopologicalSimplex l, TopologicalSimplex 0)) :
    j.toDiscMap.LiesIn (M.openMember U) base :=
  ⟨fun x s ↦ ⟨_, ⟨_, h x s, rfl⟩, rfl⟩, fun N' x s e ↦ by
    refine (j.fibreDeriv_linear ((Bordism.projLinear n N').comp (Bordism.inclLinear n N)) 0 x s
      e).trans (Finset.sum_congr rfl fun v _ ↦ ?_)
    have hu : ∀ p : M.overPoint U, p.1.1 = Bordism.inclLinear n N (j.toFun 0 x s).1 →
        Bordism.projLinear n N' (Bordism.inclLinear n N (M.vec (j.toFun 0 x s) v)) =
          Bordism.projLinear n N' (Bordism.inclLinear n N (M.vec (M.underPoint U p) v)) :=
      fun p hp ↦ by rw [FramedSubmanifold.underPoint_inclLinear hp]
    exact congrArg (_ • ·) (hu ⟨(_, base s), _⟩ rfl)⟩

theorem toDiscMap_precomp (j : FramedEmbeddingFamily M 1 l)
    (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l) (hf : f.IsActive) :
    (j.precomp (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1) f hf).toDiscMap =
      j.toDiscMap.precomp f hf := by
  have ht : f.target hf (0 : Fin 1) = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine DiscMap.ext (funext fun x ↦ funext fun s ↦ ?_) (ContinuousMap.ext fun q ↦ ?_)
  · show Bordism.inclLinear n N (j.toFun (f.target hf 0) _ s).1 =
      Bordism.inclLinear n N (j.toFun 0 _ s).1
    rw [ht]
  · simp [precomp, precompHomotopy, DiscMap.precomp, DiscMap.precompHomotopy, toDiscMap, ht]

theorem toDiscMap_injective :
    Function.Injective (toDiscMap : FramedEmbeddingFamily M 1 l → DiscMap n l) := fun j j' h ↦ by
  refine FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
    (ContinuousMap.ext fun q ↦ ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Subtype.ext (Function.LeftInverse.injective Bordism.projLinear_inclLinear
      (congrFun (congrFun (congrArg DiscMap.toFun h) x) s))
  · obtain ⟨⟨⟨i, x⟩, s⟩, t⟩ := q
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact DFunLike.congr_fun (congrArg DiscMap.homotopy h) ((x, s), t)

end FramedEmbeddingFamily

namespace DiscMap

variable {U : TopologicalSpace.Opens M.carrier} {d : DiscMap n l}
  {base : C(TopologicalSimplex l, TopologicalSimplex 0)}

/-- The points in the manifold of a family of discs lying in the member of an open subset. -/
noncomputable def LiesIn.under (h : d.LiesIn (M.openMember U) base) (x : Disc n)
    (s : TopologicalSimplex l) : M.carrier :=
  M.underPoint U ⟨_, h.mem x s⟩

theorem LiesIn.inclLinear_under (h : d.LiesIn (M.openMember U) base) (x : Disc n)
    (s : TopologicalSimplex l) : Bordism.inclLinear n N (h.under x s).1 = d.toFun x s :=
  M.inclLinear_underPoint U ⟨_, h.mem x s⟩

theorem LiesIn.under_mem (h : d.LiesIn (M.openMember U) base) (x : Disc n)
    (s : TopologicalSimplex l) : h.under x s ∈ U :=
  M.underPoint_mem U ⟨_, h.mem x s⟩

/-- A family of discs lying in the member of an open subset, read in the manifold. -/
noncomputable def toEmbedding (d : DiscMap n l) (h : d.LiesIn (M.openMember U) base) :
    FramedEmbeddingFamily M 1 l where
  toFun _ := h.under
  homotopy := d.homotopy.comp ⟨fun q ↦ ((q.1.1.2, q.1.2), q.2), by fun_prop⟩
  smooth _ := d.smooth N
  injective s p q e := by
    refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (d.injective s ?_)
    show d.toFun p.2 s = d.toFun q.2 s
    rw [← h.inclLinear_under, ← h.inclLinear_under]
    exact congrArg (fun v : M.carrier ↦ Bordism.inclLinear n N v.1) e
  det_ne_zero q := d.det_ne_zero _
  homotopy_zero p := d.homotopy_zero _
  homotopy_one i x s a := by
    refine (h.2 N x s a).trans (Finset.sum_congr rfl fun v _ ↦ ?_)
    show _ • Bordism.projLinear n N (Bordism.inclLinear n N (M.vec _ v)) = _
    rw [Bordism.projLinear_inclLinear]
    rfl

theorem toDiscMap_toEmbedding (h : d.LiesIn (M.openMember U) base) :
    (d.toEmbedding h).toDiscMap = d :=
  DiscMap.ext (funext fun x ↦ funext fun s ↦ h.inclLinear_under x s) rfl

end DiscMap

end Canon
