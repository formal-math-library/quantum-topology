/-
The maps that homomorphisms of bimodules induce on Hochschild cohomology.
-/
import Canon.Lemmas.Soergel.Yified.HochschildHom
import Canon.Published3.Soergel.HochschildMap

/-!
# Induced maps on Hochschild cohomology

The proofs about Soergel bimodules let every linear map that commutes with both actions of the
variables act on Hochschild cohomology.  A homomorphism of graded bimodules acts by the official
induced map, and any other such map acts on a class by the sum of the official maps of its
homogeneous parts, of which finitely many matter for the class.

## Main results

* `hochschildHom_eq_hochschildTotalMap`: the action of a homogeneous map.
* `hochschildHom_eq_sum`: the action of any map.
-/

noncomputable section

namespace Published3.Links.HochschildHom

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {p q : ℤ}
  {f : M.carrier →ₗ[k] N.carrier}

/-- **Induced maps.**  A homomorphism of graded bimodules, of any degree, induces the official map
on Hochschild cohomology over the variables in `S`. -/
theorem hochschildHom_eq_hochschildTotalMap (hf : IsBimodHom M N p q f) (S : Finset (Fin n)) :
    hochschildHom S M N ⟨f, hf.mem_biHom⟩ = hochschildTotalMap hf S :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The part of bidegree `p` of a linear map between graded bimodules. -/
def homogeneousPart (f : M.carrier →ₗ[k] N.carrier) (p : ℤ × ℤ) : M.carrier →ₗ[k] N.carrier :=
  DirectSum.toModule k (ℤ × ℤ) N.carrier (fun q =>
      Internal.proj (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal (q + p) ∘ₗ f ∘ₗ
        (M.piece q.1 q.2).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun r : ℤ × ℤ => M.piece r.1 r.2)
      M.isInternal).symm.toLinearMap

theorem homogeneousPart_of_mem (p : ℤ × ℤ) {q : ℤ × ℤ} {m : M.carrier}
    (hm : m ∈ M.piece q.1 q.2) : homogeneousPart f p m =
      Internal.proj (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal (q + p) (f m) := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun r : ℤ × ℤ => M.piece r.1 r.2)
      M.isInternal).symm m = DirectSum.lof k (ℤ × ℤ) (fun r => M.piece r.1 r.2) q ⟨m, hm⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change m = DirectSum.coeLinearMap _ _
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  simp only [homogeneousPart, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hsymm,
    DirectSum.toModule_lof]
  rfl

theorem isBimodHom_homogeneousPart (hf : f ∈ biHom M N) (p : ℤ × ℤ) :
    IsBimodHom M N p.1 p.2 (homogeneousPart f p) where
  xl i := LinearMap.congr_fun (f := homogeneousPart f p ∘ₗ M.xl i)
    (g := N.xl i ∘ₗ homogeneousPart f p)
    (Internal.ext_of_isInternal _ M.isInternal fun q m hm => by
      have h := Internal.proj_apply_of_mapsTo (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal
        (Equiv.addRight ((2, 0) : ℤ × ℤ)) (fun r v hv => by simpa using N.xl_mem i r.1 r.2 v hv)
        (q + p) (f m)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, homogeneousPart_of_mem p hm, ← h, ← hf.1,
        homogeneousPart_of_mem (q := q + (2, 0)) p (by simpa using M.xl_mem i q.1 q.2 m hm),
        Equiv.coe_addRight, add_right_comm])
  xr i := LinearMap.congr_fun (f := homogeneousPart f p ∘ₗ M.xr i)
    (g := N.xr i ∘ₗ homogeneousPart f p)
    (Internal.ext_of_isInternal _ M.isInternal fun q m hm => by
      have h := Internal.proj_apply_of_mapsTo (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal
        (Equiv.addRight ((2, 0) : ℤ × ℤ)) (fun r v hv => by simpa using N.xr_mem i r.1 r.2 v hv)
        (q + p) (f m)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, homogeneousPart_of_mem p hm, ← h, ← hf.2,
        homogeneousPart_of_mem (q := q + (2, 0)) p (by simpa using M.xr_mem i q.1 q.2 m hm),
        Equiv.coe_addRight, add_right_comm])
  mem a b m hm := by
    rw [homogeneousPart_of_mem (q := (a, b)) p hm]
    exact Internal.proj_mem (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal ((a, b) + p) (f m)

/-- A linear map is the sum of its homogeneous parts, of which finitely many are not zero at a given
element. -/
theorem exists_forall_eq_sum_homogeneousPart (f : M.carrier →ₗ[k] N.carrier) (m : M.carrier) :
    ∃ T : Finset (ℤ × ℤ), ∀ T', T ⊆ T' → f m = ∑ p ∈ T', homogeneousPart f p m := by
  classical
  refine Internal.induction_of_isInternal _ M.isInternal
    (motive := fun m => ∃ T : Finset (ℤ × ℤ), ∀ T', T ⊆ T' →
      f m = ∑ p ∈ T', homogeneousPart f p m) ⟨∅, by simp⟩ (fun q m hm => ?_) ?_ m
  · obtain ⟨s, hs⟩ := Internal.exists_finset_sum_proj _ N.isInternal (f m)
    refine ⟨s.image (· - q), fun T' hT => ?_⟩
    have h0 r (hr : r ∉ s) :
        Internal.proj (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal r (f m) = 0 := by
      rw [hs, map_sum]
      exact Finset.sum_eq_zero fun i hi => Internal.proj_of_mem_ne _ N.isInternal
        (fun h : r = i => hr (h ▸ hi)) (Internal.proj_mem _ N.isInternal i (f m))
    calc f m = ∑ r ∈ s, Internal.proj (fun r : ℤ × ℤ => N.piece r.1 r.2) N.isInternal r (f m) := hs
      _ = ∑ p ∈ s.image (· - q), homogeneousPart f p m := by
          rw [Finset.sum_image fun _ _ _ _ h => sub_left_injective h]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [homogeneousPart_of_mem _ hm, add_sub_cancel]
      _ = _ := Finset.sum_subset hT fun p _ hp => by
          rw [homogeneousPart_of_mem _ hm]
          exact h0 _ fun h => hp (Finset.mem_image.2 ⟨_, h, by simp⟩)
  · rintro v w ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun T' hT => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs T' (Finset.union_subset_left hT), ht T' (Finset.union_subset_right hT)]

/-- **Maps that are not homogeneous.**  A linear map that commutes with both actions of the
variables acts on a class of Hochschild cohomology by the sum of the official maps that finitely
many of its homogeneous parts induce. -/
theorem hochschildHom_eq_sum (f : biHom M N) (S : Finset (Fin n)) (z : M.HochschildTotal S) :
    ∃ T : Finset (ℤ × ℤ), ∀ T', T ⊆ T' → hochschildHom S M N f z =
      ∑ p ∈ T', hochschildTotalMap (isBimodHom_homogeneousPart f.2 p) S z := by
  classical
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ z
  choose T hT using fun I => exists_forall_eq_sum_homogeneousPart f.1 (v.1 I)
  refine ⟨Finset.univ.biUnion T, fun T' h => ?_⟩
  have key : ∑ p ∈ T', hochschildTotalMap (isBimodHom_homogeneousPart f.2 p) S =
      hochschildHom S M N
        (∑ p ∈ T', ⟨homogeneousPart f.1 p, (isBimodHom_homogeneousPart f.2 p).mem_biHom⟩) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => (hochschildHom_eq_hochschildTotalMap _ S).symm
  rw [← LinearMap.sum_apply, key, ← hv]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
  refine (hT I T' ((Finset.subset_biUnion_of_mem T (Finset.mem_univ I)).trans h)).trans ?_
  change _ = (∑ p ∈ T', (⟨homogeneousPart f.1 p, _⟩ : biHom M N) : biHom M N).1 (v.1 I)
  simp

end Published3.Links.HochschildHom
