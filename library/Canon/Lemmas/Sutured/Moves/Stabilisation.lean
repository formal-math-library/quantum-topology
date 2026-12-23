/-
A stabilisation between arbitrary diagrams can be made between admissible ones.
-/
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Moves.StabilisationAdmissible

/-!
# Stabilisations and admissible position

An isotopy that puts the smaller diagram of a stabilisation in admissible position can be taken
with support away from the ball.  It then acts on the surface of the larger diagram, and carries
the stabilisation to a stabilisation of an admissible diagram.

## Main results

* `Sutured.BalancedDiagram.exists_admissible_stabilisation`: the admissible stabilisation.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (circleSet)
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A stabilisation may be given with a number for the size of the smaller diagram. -/
theorem isStabilisation_of_size {E E' : BalancedDiagram γ} {n : ℕ} (hn : E.size = n)
    (hn' : E'.size = n + 1) {B : Set M} (hB : IsInteriorBall B)
    (hd : IsDiscReplacement (range E.inclusion) (range E'.inclusion) B)
    (a e : Fin (n + 1) ≃ Fin (n + 1))
    (hold : ∀ i : Fin n, Disjoint (range (E.lowerInM (Fin.cast hn.symm i))) B ∧
      Disjoint (range (E.upperInM (Fin.cast hn.symm i))) B ∧
      range (E'.lowerInM (Fin.cast hn'.symm (a i.castSucc))) =
        range (E.lowerInM (Fin.cast hn.symm i)) ∧
      range (E'.upperInM (Fin.cast hn'.symm (e i.castSucc))) =
        range (E.upperInM (Fin.cast hn.symm i)))
    (hnew : MeetOnceInside B (range (E'.lowerInM (Fin.cast hn'.symm (a (Fin.last _)))))
      (range (E'.upperInM (Fin.cast hn'.symm (e (Fin.last _)))))) :
    IsStabilisation E E' := by
  subst hn
  exact ⟨hn', B, hB, hd, a, e, hold, hnew⟩

/-- **A stabilisation is refined by an admissible one**: it is a stabilisation between admissible
diagrams preceded and followed by isotopies. -/
theorem exists_admissible_stabilisation {D D' : BalancedDiagram γ} (hst : IsStabilisation D D') :
    ∃ E E' : BalancedDiagram γ, E.IsAdmissible ∧ E'.IsAdmissible ∧ IsIsotopy D E ∧
      IsIsotopy D' E' ∧ IsStabilisation E E' := by
  obtain ⟨h, B, hB, ⟨hdisc, hout⟩, a, e, hold, hnew⟩ := hst
  obtain ⟨hne, hPc, hPp, hPsep⟩ := D.exists_disc_of_replacement hdisc
  have hne' : Nonempty D'.Surface := ⟨D'.lower (Fin.cast h.symm (a (Fin.last _))) 1⟩
  have hBc : IsClosed B := hB.isClosed
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : T2Space D'.Surface := D'.t2Space_surface
  have : SecondCountableTopology D'.Surface := D'.secondCountableTopology_surface
  have : LocallyCompactSpace D'.Surface := ChartedSpace.locallyCompactSpace ℂ D'.Surface
  set P := D.inclusion ⁻¹' B
  have hPl : ∀ i, Disjoint P (range (D.lower i)) := fun i => disjoint_left.2 fun x hx hxi =>
    disjoint_left.1 (hold i).1 (by
      obtain ⟨u, rfl⟩ := hxi
      exact ⟨u, rfl⟩) hx
  have hPu : ∀ i, Disjoint P (range (D.upper i)) := fun i => disjoint_left.2 fun x hx hxi =>
    disjoint_left.1 (hold i).2.1 (by
      obtain ⟨u, rfl⟩ := hxi
      exact ⟨u, rfl⟩) hx
  -- admissible position with support away from the ball
  obtain ⟨L₀, -, Φ, hΦ⟩ := D.exists_admissible_isotopy_of_families (a := fun _ : Unit => D.lower)
    (fun _ => D.lower_isSmoothEmbedding) (fun _ => D.lower_pairwise_disjoint)
    (fun _ p hp => ⟨hp, D.lower_reaches p hp⟩) D.upper_isSmoothEmbedding D.upper_pairwise_disjoint
    (fun p hp => ⟨hp, D.upper_reaches p hp⟩) hPc hPp hPsep
    (fun _ => disjoint_iUnion_right.2 hPl) (disjoint_iUnion_right.2 hPu)
  obtain ⟨L, hL, hLP, Ψ, hΨ⟩ := (Φ.restrict (P := P) subset_union_left).exists_clear
    (hBc.preimage D.isEmbedding.continuous) D.upper_isSmoothEmbedding D.upper_pairwise_disjoint
    fun i => (hPu i).symm
  have hΨΦ : (fun i => Ψ.map 1 ∘ D.upper i) = fun i => Φ.map 1 ∘ D.upper i :=
    funext fun i => funext fun u => hΨ i u
  obtain ⟨hcr, hadm, -⟩ := hΦ ()
  rw [← hΨΦ] at hcr hadm
  obtain ⟨E, hEa, hEi, hEn, hEr, hEl, hEu⟩ := exists_isotoped_of_range_eq (D' := D) rfl hL Ψ rfl
    D.lower_isSmoothEmbedding D.upper_isSmoothEmbedding (fun i => range_comp _ _)
    (fun i => range_comp _ _) hcr hadm
  -- the same isotopy on the larger surface
  have hLB : D.inclusion '' L ⊆ Bᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact fun hxB => disjoint_left.1 hLP hx hxB
  have hV : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ := by
    ext q
    refine ⟨fun ⟨hq, hqB⟩ => ⟨?_, hqB⟩, fun ⟨hq, hqB⟩ => ⟨?_, hqB⟩⟩
    · exact (hout.symm.subset ⟨hq, fun h => hqB (interior_subset h)⟩).1
    · exact (hout.subset ⟨hq, fun h => hqB (interior_subset h)⟩).1
  obtain ⟨L', hL', hL'eq, Ψ', hΨ'⟩ := Ψ.exists_transfer D.contMDiff D'.contMDiff D.isEmbedding
    D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv hBc.isOpen_compl hV hL hLB
  have hfix : ∀ x', D'.inclusion x' ∈ B → Ψ'.map 1 x' = x' := fun x' hx' =>
    Ψ'.map_eq_self 1 x' fun hxL => by
      rw [hL'eq] at hxL
      exact hLB hxL hx'
  have hkeep : ∀ x, D.inclusion x ∉ B → D.inclusion (Ψ.map 1 x) ∉ B := fun x hx hxB => hx (by
    rwa [(Ψ.map 1).injective (Ψ.map_eq_self 1 (Ψ.map 1 x) fun hL => disjoint_left.1 hLP hL hxB)]
      at hxB)
  set la : Fin (D.size + 1) → Fin D'.size := fun k => Fin.cast h.symm (a k)
  set lb : Fin (D.size + 1) → Fin D'.size := fun k => Fin.cast h.symm (e k)
  have hold' : ∀ i : Fin D.size, ∀ u, D.inclusion (D.upper i u) ∉ B := fun i u hu =>
    disjoint_left.1 (hold i).2.1 ⟨u, rfl⟩ hu
  have himgU : ∀ i : Fin D.size,
      D'.inclusion '' (Ψ'.map 1 '' range (D'.upper (lb i.castSucc))) =
        D.inclusion '' (Ψ.map 1 '' range (D.upper i)) := fun i => by
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨v, hv⟩ := (hold i).2.2.2.subset ⟨u, rfl⟩
      exact ⟨_, mem_image_of_mem _ (mem_range_self v),
        (hΨ' 1 (D.upper i v) _ hv.symm).symm⟩
    · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨u, hu⟩ := (hold i).2.2.2.symm.subset ⟨v, rfl⟩
      exact ⟨_, mem_image_of_mem _ (mem_range_self u), hΨ' 1 (D.upper i v) _ hu⟩
  have hnewU : ∀ u, Ψ'.map 1 (D'.upper (lb (Fin.last _)) u) = D'.upper (lb (Fin.last _)) u :=
    fun u => hfix _ (interior_subset (hnew.2.1 ⟨u, rfl⟩))
  -- transversality on the larger surface
  have hcr' : Crosses D'.lower fun J => Ψ'.map 1 ∘ D'.upper J := by
    obtain ⟨j, hjs, -, hjι, -, hjsm, hjd⟩ := exists_overlap D.contMDiff D'.contMDiff D.isEmbedding
      D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv hBc.isOpen_compl hV
    have hsa : ∀ i u, D.lower i u ∈ j.source := fun i u => by
      rw [hjs]
      exact fun hu => disjoint_left.1 (hold i).1 ⟨u, rfl⟩ hu
    have hsb : ∀ i u, (Ψ.map 1 ∘ D.upper i) u ∈ j.source := fun i u => by
      rw [hjs]
      exact hkeep _ (hold' i u)
    obtain ⟨hea, heb, hov⟩ := exists_circles_overlap hjsm hjd D.lower_isSmoothEmbedding
      (fun i => (D.upper_isSmoothEmbedding i).diffeomorph_comp (Ψ.map 1)) hsa hsb hcr
    have hrA : ∀ i, range (D'.lower (la i.castSucc)) = range (j ∘ D.lower i) := fun i =>
      D'.isEmbedding.injective.image_injective (by
        rw [← range_comp, ← range_comp]
        refine (hold i).2.2.1.trans (congrArg range (funext fun u => ?_))
        exact (hjι _ (hsa i u)).symm)
    have hrB : ∀ i, range (Ψ'.map 1 ∘ D'.upper (lb i.castSucc)) =
        range (j ∘ (Ψ.map 1 ∘ D.upper i)) := fun i =>
      D'.isEmbedding.injective.image_injective (by
        rw [range_comp (Ψ'.map 1), himgU i, ← range_comp (D'.inclusion),
          ← range_comp (Ψ.map 1), ← range_comp D.inclusion]
        exact congrArg range (funext fun u => (hjι _ (hsb i u)).symm))
    have holdcr := crosses_of_range_eq (a' := fun i => D'.lower (la i.castSucc))
      (b' := fun i => Ψ'.map 1 ∘ D'.upper (lb i.castSucc)) hea heb
      (fun i => D'.lower_isSmoothEmbedding _)
      (fun i => (D'.upper_isSmoothEmbedding _).diffeomorph_comp (Ψ'.map 1)) id hrA hrB hov
    intro I J s t hst
    obtain ⟨k, rfl⟩ : ∃ k, la k = I := ⟨a.symm (Fin.cast h I), by simp [la]⟩
    obtain ⟨l, rfl⟩ : ∃ l, lb l = J := ⟨e.symm (Fin.cast h J), by simp [lb]⟩
    obtain ⟨i, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
    · obtain ⟨i', rfl⟩ | rfl := l.eq_castSucc_or_eq_last
      · exact holdcr i i' s t hst
      · obtain ⟨v, hv⟩ := (hold i).2.2.1.subset ⟨s, rfl⟩
        have hmem : D'.inclusion (D'.lower (la i.castSucc) s) ∈ range (D.lowerInM i) := ⟨v, hv⟩
        refine absurd ?_ (disjoint_left.1 (hold i).1 hmem)
        rw [hst]
        simp only [Function.comp_apply, hnewU]
        exact interior_subset (hnew.2.1 ⟨t, rfl⟩)
    · obtain ⟨i', rfl⟩ | rfl := l.eq_castSucc_or_eq_last
      · have hmem : D'.inclusion (Ψ'.map 1 (D'.upper (lb i'.castSucc) t)) ∈
            D.inclusion '' (Ψ.map 1 '' range (D.upper i')) :=
          (himgU i').subset (mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self t)))
        obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hmem
        refine absurd ?_ (hkeep _ (hold' i' v))
        rw [hv]
        exact interior_subset (hnew.1 ⟨s, congrArg D'.inclusion hst⟩)
      · have heq : (fun J => Ψ'.map 1 ∘ D'.upper J) (lb (Fin.last _)) =
            D'.upper (lb (Fin.last _)) := funext hnewU
        rw [heq] at hst ⊢
        exact D'.transverse _ _ s t hst
  obtain ⟨E', hE'i, hE'n, hE'r, hE'l, hE'u, -⟩ := D'.exists_isotoped_upper hL' Ψ' hcr'
  have hst' : IsStabilisation E E' := by
    refine isStabilisation_of_size hEn (hE'n.trans h) hB ?_ a e (fun i => ?_) ?_
    · rw [hEr, hE'r]
      exact ⟨hdisc, hout⟩
    · have hl : range (E.lowerInM (Fin.cast hEn.symm i)) = range (D.lowerInM i) := by
        rw [hEl, ← range_comp]
        rfl
      have hu : range (E.upperInM (Fin.cast hEn.symm i)) =
          D.inclusion '' (Ψ.map 1 '' range (D.upper i)) := by
        rw [hEu]
        rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hl]
        exact (hold i).1
      · rw [hu, disjoint_left]
        rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
        exact hkeep _ (hold' i v)
      · rw [hl, hE'l]
        exact (hold i).2.2.1
      · rw [hu, hE'u]
        exact himgU i
    · obtain ⟨h1, h2, h3⟩ := hnew
      have hu : D'.inclusion '' (Ψ'.map 1 '' range (D'.upper (lb (Fin.last _)))) =
          range (D'.upperInM (lb (Fin.last _))) := by
        rw [← range_comp, ← range_comp]
        exact congrArg range (funext fun u => congrArg D'.inclusion (hnewU u))
      refine ⟨?_, ?_, ?_⟩
      · rw [hE'l]
        exact h1
      · rw [hE'u]
        exact hu.trans_subset h2
      · rw [hE'l, hE'u]
        exact (show D'.inclusion '' (Ψ'.map 1 '' range (D'.upper (lb (Fin.last _)))) = _ from hu) ▸ h3
  exact ⟨E, E', hEa, hst'.isAdmissible hEa, hEi, hE'i, hst'⟩

end Sutured.BalancedDiagram
