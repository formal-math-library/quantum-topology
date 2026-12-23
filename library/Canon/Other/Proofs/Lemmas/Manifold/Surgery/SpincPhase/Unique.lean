import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryQuadratic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldWinding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Position

/-!
# The phase does not depend on the presentation

Two presentations of a manifold with charges of one field are put in general position. The linking
numbers of the carried cores and zeros then relate the lifts, the linking matrices and the charges,
and these relations give one value of the quadratic linking function modulo one.

## Main results

* `Canon.SpatialFramedLink.IsSpincPhase.unique`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The quadratic linking function of a spinᶜ structure has one value on all presentations. -/
theorem SpatialFramedLink.IsSpincPhase.unique {M : Type} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    {o : ManifoldOrientation (𝓡 3) M} {u : NonsingularVectorField 3 M}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {F F' : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} {k : Fin F.numComponents → ℤ}
    {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M}
    {σ' : Fin F'.numComponents → ℝ × ℂ → M} {k' : Fin F'.numComponents → ℤ}
    {q q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (h : F.IsSpincPhase o τ ψ σ u k c q)
    (h' : F'.IsSpincPhase o τ' ψ' σ' u k' c q') : q = q' := by
  classical
  obtain ⟨hF, ⟨g, v, w, C, hL, hv, hc, hkC⟩, a, ha, rfl⟩ := h
  obtain ⟨hF', ⟨g', v', w', C', hL', hv', hc', hkC'⟩, a', ha', rfl⟩ := h'
  obtain ⟨ψ₁, σ₁, v₁, w₁, g₁, hc₁, hN, hhom, hK, hZ, hlift⟩ :=
    exists_positioned_presentation g g' hv hv' hc hc' c
  -- general position
  have hd : ∀ i t, σ₁ i (t, 0) ∈ exteriorDomain ψ σ := by
    rintro i t (e | e)
    · exact g₁.apply_ne_northPole.1 i t (e.trans hN.symm)
    · exact (hK i t).1 e
  have hd' : ∀ l t, σ l (t, 0) ∈ exteriorDomain ψ₁ σ₁ := by
    rintro l t (e | e)
    · exact g.apply_ne_northPole.1 l t (e.trans hN)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 e
      exact (hK i s).1 (mem_iUnion.2 ⟨l, t, hs.symm⟩)
  have hdC : ∀ j t, ψ₁ (toSphereThree (C'.curve j t)) ∈ exteriorDomain ψ σ := by
    rintro j t (e | e)
    · exact g₁.apply_ne_northPole.2 _ (hc₁.2.2.2.1 j t) (e.trans hN.symm)
    · exact (hZ j t).1 e
  let A : Set M := ⋃ j, range fun t => ψ₁ (toSphereThree (C'.curve j t))
  have hA : IsClosed A := by
    have := g.t2Space
    refine (isCompact_iUnion fun j => Periodic.compact_of_continuous (fun t => ?_) one_ne_zero
      (continuous_iff_continuousAt.2 fun t => ?_)).isClosed
    · simp only [C'.periodic j t]
    · exact (g₁.isLocalDiffeomorphAt_exterior (hc₁.2.2.2.1 j t)).contMDiffAt.continuousAt.comp
        (C'.smooth j).continuous.continuousAt
  have hAd : ∀ l t, σ l (t, 0) ∉ A := fun l t e => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 e
    exact (hZ j s).1 (mem_iUnion.2 ⟨l, t, hs.symm⟩)
  obtain ⟨δ, hδ, hδ1, hin, hT⟩ := g₁.exists_coresTube g hd' hA hAd
  have hdisj : ∀ (A B : Link), (∀ i t, A.curve i t ∉ B.image) →
      ∀ i j, AreDisjointLoops (A.curve i) (B.curve j) := fun A B h i j =>
    ⟨(A.smooth i).of_le (by simp), (B.smooth j).of_le (by simp), A.periodic i, B.periodic j,
      fun t s e => h i t (mem_iUnion.2 ⟨j, s, e.symm⟩)⟩
  have hX := hdisj (g₁.coresLink g hd') F'.toLink (g₁.coresLink_notMem g hd')
  have hP := hdisj (g.coresLink g₁ hd) F.toLink (g.coresLink_notMem g₁ hd)
  have hQ := hdisj (g.carriedLink g₁ C' hc₁.2.2.2.1 hdC) F.toLink fun j t =>
    (g.exteriorCoord_spec (hdC j t)).1
  have hY := hdisj (g₁.coresLink g hd') C' fun l t e => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 e
    refine hAd l (-tubeSign (τ l) * t) (mem_iUnion.2 ⟨j, s, ?_⟩)
    show ψ₁ (toSphereThree (C'.curve j s)) = _
    rw [hs]
    exact (g₁.exteriorCoord_spec (hd' l _)).2.1
  -- the relations
  choose m hm using ha.exists_linkingMatrix_sum_eq hF g
  obtain ⟨a'', ha'', hrow, hcol, hcore, hloop⟩ := exists_transferred_lifts g g₁ hN hd hd' hF hF'
    ha hm hδ (fun l t z hz => (hin l t z hz).1) hT hX
  obtain ⟨d, hB, hpar⟩ := SpatialFramedLink.exists_winding_relations g g₁ hF hc hc₁ hN hhom hd hd'
    hdC (fun j t => (hZ j t).2) (fun j t => (hK j t).2) hδ hδ1 (fun l t z hz => (hin l t z hz).1)
    (fun l t z hz j s e => (hin l t z hz).2 (mem_iUnion.2 ⟨j, s, e.symm⟩)) hT hL hP hQ hX hY
  have hsymm := F.isSymm_linkingMatrix
  have hk : ∑ l, a l * ((k l : ℂ) - 1) = ∑ j, a'' j * ((k' j : ℂ) - 1) +
      2 * ∑ l, (m l : ℂ) * ((∑ j, Canon.linkingNumber (hY l j) : ℤ) : ℂ) +
        2 * ∑ l, (m l : ℂ) * (d l : ℂ) := by
    have h1 : ∀ l, (k l : ℂ) - 1 = (∑ j, (Canon.linkingNumber (hP j l) : ℂ)) +
        (∑ j, (Canon.linkingNumber (hQ j l) : ℂ)) + ∑ i, (F.linkingMatrix l i : ℂ) * (d i : ℂ) :=
      fun l => by
        have h : (∑ j, (Canon.linkingNumber (hP j l) : ℂ)) +
            (∑ j, (Canon.linkingNumber (hQ j l) : ℂ)) =
              (k l : ℂ) - 1 - ∑ i, (F.linkingMatrix l i : ℂ) * (d i : ℂ) := by
          rw [hkC l]
          exact_mod_cast hB l
        linear_combination -h
    have hPa : ∑ l, a l * (∑ j, (Canon.linkingNumber (hP j l) : ℂ)) = -∑ j, a'' j := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hcore j (hP j)]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hQa : ∑ l, a l * (∑ j, (Canon.linkingNumber (hQ j l) : ℂ)) = ∑ i, a'' i * (k' i : ℂ) +
        2 * ∑ l, (m l : ℂ) * ((∑ j, Canon.linkingNumber (hY l j) : ℤ) : ℂ) := by
      have hj : ∀ j, ∑ l, a l * (Canon.linkingNumber (hQ j l) : ℂ) =
          ∑ i, a'' i * (Canon.linkingNumber (hL' i j) : ℂ) +
            ∑ l, 2 * ((m l : ℂ) * (Canon.linkingNumber (hY l j) : ℂ)) := fun j => by
        rw [show ∑ l, a l * (Canon.linkingNumber (hQ j l) : ℂ) =
            ∑ l, (Canon.linkingNumber (hQ j l) : ℂ) * a l from
              Finset.sum_congr rfl fun l _ => mul_comm _ _]
        refine (hloop (C'.curve j) ((C'.smooth j).of_le (by simp)) (C'.periodic j)
          (fun i => hL' i j) (fun l => (hY l j).symm) (hQ j)).trans (congrArg₂ _ ?_ ?_)
        · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun l _ => by rw [linkingNumber_comm (hY l j)]; ring
      rw [Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib,
        Finset.sum_comm, Finset.sum_comm (f := fun j l => 2 * ((m l : ℂ) * _))]
      refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_
      · rw [hkC' i, Link.locusCharge]
        push_cast
        rw [Finset.mul_sum]
        rfl
      · push_cast
        simp only [Finset.mul_sum]
        rfl
    have hda : ∑ l, a l * (∑ i, (F.linkingMatrix l i : ℂ) * (d i : ℂ)) =
        2 * ∑ i, (m i : ℂ) * (d i : ℂ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← hm i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [hsymm.apply i l]; ring
    have h3 : ∑ j, a'' j * ((k' j : ℂ) - 1) = (∑ j, a'' j * (k' j : ℂ)) - ∑ j, a'' j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [h1 l, mul_add, mul_add], Finset.sum_add_distrib,
      Finset.sum_add_distrib, hPa, hQa, hda, h3]
    ring
  have hcharge : F'.toLink.HasCharge o τ' ψ₁ σ₁ v₁ k' :=
    ⟨g₁, v₁, w₁, C', hL', ⟨ψ northPole, hhom.trans hhom.symm⟩, hc₁, hkC'⟩
  refine (surgeryQuadratic_eq_of_transfer hsymm F'.isSymm_linkingMatrix
    hT.framedTubes.isSymm_linkingMatrix (fun l j => Canon.linkingNumber (hX l j))
    (fun l => ∑ j, Canon.linkingNumber (hY l j)) d k m k' a a'' hm hrow hcol hk fun l => ?_).trans
      (F'.surgeryQuadratic_eq_of_isMeridianLift hF' hcharge (hlift a' ha') ha'')
  push_cast
  exact hpar l

end Canon

end
