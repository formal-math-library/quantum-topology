/-
Diffeomorphisms of a surface which permute coloured banded points, and their tangles.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Renumbering
import Canon.Lemmas.WRT.PointStateSpace.CableStrands
import Canon.WRT.MappingClassOperator

/-!
# Reading the boundary of a tangle through a diffeomorphism of the banded points

A diffeomorphism of a surface which carries one collection of coloured banded points onto another,
with the colours and the parametrisations, carries the strands of the cables onto those of the
other.  So a tangle of a collared manifold ending at the cables of the second collection ends at
those of the first when the collar is read through the diffeomorphism, and a turnback at one cable
becomes a turnback at the image of the cable.

## Main definitions

* `WRT.BandedPoints.IsCarried P Q f`: `f` carries the banded points `P` onto `Q`.
* `WRT.PointFilling.relabelOut`: a 3-manifold with its tangle, the boundary read through the
  diffeomorphism, with a given weight.

## Main results

* `WRT.BandedPoints.IsCarried.exists_cable_equiv`: the permutation of the strands.
* `WRT.BandedPoints.IsCarried.slidStrands_eq`: its slid strands are straight.
* `WRT.BandedPoints.IsTangle.comp_prodMap`: the tangle seen through the diffeomorphism.
* `WRT.PointFilling.HasTurnback.relabelOut`: turnbacks stay turnbacks.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace Skein

/-- The strands of cables with one number of strands are the same. -/
theorem cableStrand_congr {n n' : ℕ} (h : n = n') {k : Fin n} {k' : Fin n'} (hk : (k : ℕ) = k')
    (t : ℝ) : cableStrand n k t = cableStrand n' k' t := by
  subst h
  rw [Fin.ext hk]

end Skein

namespace WRT

variable {S : ExtendedSurface} {P Q : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

namespace BandedPoints

/-- The diffeomorphism `f` carries the banded points `P` onto the banded points `Q`: a bijection of
the points keeps the colours, and `f` carries every interval to the interval of the image with its
parametrisation on `[-1, 1]`. -/
def IsCarried (P Q : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) : Prop :=
  ∃ σ : Fin P.count ≃ Fin Q.count, (∀ i, Q.colour (σ i) = P.colour i) ∧
    ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (P.interval i t) = Q.interval (σ i) t

/-- A diffeomorphism which carries the banded points onto themselves with their parametrisations
preserves them. -/
theorem IsCarried.isPreserved (hfP : P.IsCarried P f) : P.IsPreserved f := by
  obtain ⟨σ, hσ, hint⟩ := hfP
  refine ⟨σ, hσ, fun i => ⟨?_, hint i _ ⟨le_rfl, by norm_num⟩⟩⟩
  rw [image_image]
  exact image_congr (hint i)

/-- The inverse of a diffeomorphism carrying `P` onto `Q` carries `Q` onto `P`. -/
theorem IsCarried.symm (hfP : P.IsCarried Q f) : Q.IsCarried P f.symm := by
  obtain ⟨σ, hσ, hint⟩ := hfP
  refine ⟨σ.symm, fun i => ?_, fun i t ht => ?_⟩
  · rw [← hσ (σ.symm i), σ.apply_symm_apply]
  · have h := hint (σ.symm i) t ht
    rw [σ.apply_symm_apply] at h
    rw [← h, f.symm_apply_apply]

/-- The inverse of a diffeomorphism which preserves the banded points preserves them. -/
theorem IsPreserved.symm (hfP : P.IsPreserved f) : P.IsPreserved f.symm := by
  obtain ⟨σ, hσ, hint⟩ := hfP
  refine ⟨σ.symm, fun i => ?_, fun i => ?_⟩
  · rw [← hσ (σ.symm i), σ.apply_symm_apply]
  · obtain ⟨him, hstart⟩ := hint (σ.symm i)
    rw [σ.apply_symm_apply] at him hstart
    refine ⟨?_, by rw [← hstart, f.symm_apply_apply]⟩
    rw [← him, image_image]
    simp

/-- A diffeomorphism carrying `P` onto `Q` carries the strands of the cables of `P` bijectively
onto those of `Q`. -/
theorem IsCarried.exists_cable_equiv (hfP : P.IsCarried Q f) :
    ∃ π : Fin P.strandCount ≃ Fin Q.strandCount,
      ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, f (P.cable j t) = Q.cable (π j) t := by
  obtain ⟨σ, hσ, hint⟩ := hfP
  refine ⟨finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongr σ fun i => finCongr (hσ i).symm).trans finSigmaFinEquiv),
    fun j t ht => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv (n := P.colour)).surjective j
  have key : ∀ (R : BandedPoints S) (x : Σ i, Fin (R.colour i)),
      R.cable (finSigmaFinEquiv x) t = R.interval x.1 (Skein.cableStrand _ x.2 t) := fun R x =>
    congrArg (fun y : Σ i, Fin (R.colour i) => R.interval y.1 (Skein.cableStrand _ y.2 t))
      (finSigmaFinEquiv.symm_apply_apply x)
  refine ((congrArg f (key P ⟨i, k⟩)).trans (hint i _ (Skein.cableStrand_mem_Icc k ht))).trans ?_
  refine (congrArg (Q.interval (σ i)) (Skein.cableStrand_congr (hσ i).symm
    (k' := finCongr (hσ i).symm k) rfl t)).trans ?_
  refine (key Q ⟨σ i, finCongr (hσ i).symm k⟩).symm.trans ?_
  exact congrArg (fun x => Q.cable (finSigmaFinEquiv
      (Equiv.sigmaCongr σ (fun i => finCongr (hσ i).symm) x)) t)
    (finSigmaFinEquiv.symm_apply_apply (⟨i, k⟩ : Σ i, Fin (P.colour i))).symm

/-- A diffeomorphism carrying `P` onto `Q` carries the cables into the cables. -/
theorem IsCarried.apply_mem_cableSet (hfP : P.IsCarried Q f) {x : S.surface.carrier}
    (hx : x ∈ P.cableSet) : f x ∈ Q.cableSet := by
  obtain ⟨π, hπ⟩ := hfP.exists_cable_equiv
  obtain ⟨j, t, ht, rfl⟩ := hx
  exact ⟨π j, t, ht, (hπ j t ht).symm⟩

/-- A point is on the cables of `P` exactly when its image is on those of `Q`. -/
theorem IsCarried.apply_mem_cableSet_iff (hfP : P.IsCarried Q f) (x : S.surface.carrier) :
    f x ∈ Q.cableSet ↔ x ∈ P.cableSet := by
  refine ⟨fun h => ?_, hfP.apply_mem_cableSet⟩
  simpa using hfP.symm.apply_mem_cableSet h

/-- The strands of the cable of a point are the strands of the cables of the surface. -/
theorem mem_cableSet_iff {x : S.surface.carrier} :
    x ∈ P.cableSet ↔ ∃ (i : Fin P.count) (k : Fin (P.colour i)), ∃ u ∈ Icc (-1 : ℝ) 1,
      P.interval i (Skein.cableStrand _ k u) = x := by
  constructor
  · rintro ⟨j, t, ht, h⟩
    exact ⟨_, _, t, ht, h⟩
  · rintro ⟨i, k, u, hu, h⟩
    refine ⟨finSigmaFinEquiv ⟨i, k⟩, u, hu, Eq.trans ?_ h⟩
    exact congrArg (fun y : Σ i, Fin (P.colour i) => P.interval y.1 (Skein.cableStrand _ y.2 u))
      (finSigmaFinEquiv.symm_apply_apply _)

/-- The strands of a diffeomorphism which keeps the parametrisations are straight. -/
theorem IsCarried.slidStrands_eq (hfP : P.IsCarried P f) : P.slidStrands f = P.strands := by
  obtain ⟨σ, hσ, hint⟩ := hfP
  ext q
  constructor
  · rintro ⟨i, i', k, u, hu, a, ha, he, hq⟩
    obtain ⟨rfl, rfl⟩ := P.interval_injective i' (σ i) a ha _ (Skein.cableStrand_mem_Icc k hu)
      (he.symm.trans (hint i _ (Skein.cableStrand_mem_Icc k hu)))
    rw [sub_self, mul_zero, add_zero,
      Skein.cableStrand_congr (hσ i).symm (k' := finCongr (hσ i).symm k) rfl] at hq
    exact mem_cableSet_iff.2 ⟨σ i, _, u, hu, hq.symm⟩
  · intro hq
    obtain ⟨i, k, u, hu, h⟩ := mem_cableSet_iff.1 hq
    obtain ⟨i, rfl⟩ := σ.surjective i
    have hk := Skein.cableStrand_congr (hσ i) (k := k) (k' := finCongr (hσ i) k) rfl u
    refine ⟨i, σ i, finCongr (hσ i) k, u, hu, _,
      Skein.cableStrand_mem_Icc (finCongr (hσ i) k) hu,
      hint i _ (Skein.cableStrand_mem_Icc _ hu), ?_⟩
    rw [sub_self, mul_zero, add_zero, ← hk, h]

/-- Without banded points there are no strands. -/
theorem slidStrands_empty (g : S.surface.carrier → S.surface.carrier) :
    (BandedPoints.empty S).slidStrands g = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => Fin.elim0 i

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- A tangle of a collared manifold ending at the cables of `Q` ends at those of `P` when the
collar is read through a diffeomorphism carrying `P` onto `Q`. -/
theorem IsTangle.comp_prodMap {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X}
    (h : Q.IsTangle c L) (hfP : P.IsCarried Q f) : P.IsTangle (c ∘ Prod.map id f) L := by
  obtain ⟨hL, ε, hε, hc⟩ := h
  obtain ⟨π, hπ⟩ := hfP.exists_cable_equiv
  refine ⟨hL.reindex π fun j t ht => ?_, ε, hε, fun q hq => ?_⟩
  · simp only [Function.comp_apply, Prod.map_apply, id_eq, hπ j t ht]
  · rw [← hfP.apply_mem_cableSet_iff q.2]
    exact hc (q.1, f q.2) hq

end BandedPoints

namespace PointFilling

/-- The 3-manifold with its tangle, with the boundary read through the diffeomorphism `f` and
with the weight `w`. -/
def relabelOut (F : PointFilling P)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f)
    (w : ℤ) : PointFilling Q :=
  ⟨F.1, ⟨F.2.1.toBordismB.relabelOut f hf, w⟩, F.2.2.1, F.2.2.2.comp_prodMap hfP.symm⟩

/-- A turnback at a cable gives a turnback at the image of the cable. -/
theorem HasTurnback.relabelOut {F : PointFilling P} (h : F.HasTurnback)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f)
    (w : ℤ) : (F.relabelOut hf hfP w).HasTurnback := by
  obtain ⟨i, k, k', δ, hk, hδ, hcon, hopen⟩ := h
  obtain ⟨σ, hσ, hint⟩ := hfP
  refine ⟨σ i, finCongr (hσ i).symm k, finCongr (hσ i).symm k', δ, hk, hδ, ?_⟩
  have hR : (F.relabelOut hf ⟨σ, hσ, hint⟩ w).flatRectangle (σ i)
      (Skein.cableStrand _ (finCongr (hσ i).symm k) (-1))
      (Skein.cableStrand _ (finCongr (hσ i).symm k') 1) δ =
      F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ := by
    rw [Skein.cableStrand_congr (hσ i) (k' := k) rfl,
      Skein.cableStrand_congr (hσ i) (k' := k') rfl]
    refine image_congr fun q hq => ?_
    have hq' : q.2 ∈ Icc (-1 : ℝ) 1 :=
      ⟨(Skein.cableStrand_mem_Icc k ⟨le_rfl, by norm_num⟩).1.trans hq.2.1,
        hq.2.2.trans (Skein.cableStrand_mem_Icc k' ⟨by norm_num, le_rfl⟩).2⟩
    show F.2.1.toBordismB.outCollar (_, f.symm (Q.interval (σ i) q.2)) = _
    rw [← hint i q.2 hq', f.symm_apply_apply]
    rfl
  dsimp only
  rw [hR]
  exact ⟨hcon, hopen⟩

end PointFilling

end WRT
