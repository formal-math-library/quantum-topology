/-
A pass is a handle slide over a core, up to isotopy off the cores.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.PassLinkTube
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Kirby.SlideLink

/-!
# A pass is a handle slide

The knot after a pass is isotopic off the cores to a band sum of the knot before it with a
parallel of one core, so the framed link of that knot and the cores arises by a handle slide of
the knot over the core.

## Main statements

* `SkeinStructure.NullType.IsPass.exists_isHandleSlideAt`: the slide.
-/

open Real Metric Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

variable {ι : Type*} {κ : ι → ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}

/-- **A pass is a handle slide.** Let the components `i.succ` of the framed link `L` be the cores,
framed by the parallels of the solid tori, and its component `0` the knot before a pass.  Then,
after an isotopy off the cores, the knot after the pass is the component `0` of a handle slide
of `L` of that component over a core, run in the direction of the old one; its framing is
`n₀ + nᵢ + 2 σ lk` with `σ = ±1` the sense of the turn. -/
theorem IsPass.exists_isHandleSlideAt
    (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ) (e : Fin m ≃ ι)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    (hK : L.toLink 0 = K 0)
    (hcore : ∀ i t, L.toLink i.succ t = κ (e i) (t, 0))
    (hfr : ∀ (i : Fin m) (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (w : ℂ),
      w ≠ 0 → ‖w‖ < 1 →
      (∀ t, P 0 t = κ (e i) (t, 0)) → (∀ t, P 1 t = κ (e i) (t, w)) →
      P.sphereLinkingNumber 0 1 = L.framing i.succ)
    (h : IsPass κ K K') :
    ∃ (i : Fin m) (K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (σ : ℤ),
      IsotopicOff κ K' K₂ ∧ L'.toLink 0 = K₂ 0 ∧ (σ = 1 ∨ σ = -1) ∧
      L'.framing 0 =
        L.framing 0 + L.framing i.succ + 2 * σ * L.toLink.sphereLinkingNumber 0 i.succ ∧
      Kirby.IsHandleSlideAt (Equiv.refl (Fin (m + 1))) 0 i.succ L L' ∧
      Kirby.Codirected (L'.toLink.component 0) (L.toLink.component 0) := by
  obtain ⟨A⟩ := h.nonempty_passArc hk
  obtain ⟨T, hT⟩ := A.exists_tube e L.toLink hK hcore
  set i := e.symm A.tube with hi
  have hne : ∀ k : Fin (m + 1), k ≠ 0 → ∀ s t, A.banded 0 s ≠ L.toLink k t := by
    refine Fin.cases (fun h => absurd rfl h) fun j _ s t he => ?_
    exact A.curve_notMem_tubeCores 1 s (mem_iUnion.2 ⟨e j, t, (hcore j t).symm.trans he.symm⟩)
  have hP : ∀ t, T.parallel i.succ 0 t = A.parallelCurve t := fun t => by
    change T i.succ (t, 1) = _
    rw [hT, hi, Equiv.apply_symm_apply, PassArc.coreMap, A.coreDisc_one]
    rfl
  have hcomp : (L.toLink.reorient (A.senses m)).component 0 = K := by
    rw [Knot.Link.component_reorient_of_eq_false _ (show A.senses m 0 = false from rfl)]
    exact Knot.Link.ext fun l t => (congrFun hK t).trans (by rw [Fin.fin_one_eq_zero l])
  have hL0 : L.toLink.component 0 = K :=
    Knot.Link.ext fun l t => (congrFun hK t).trans (by rw [Fin.fin_one_eq_zero l])
  obtain ⟨σ, hσ, hlk⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (L.toLink.reorient (A.senses m)).sphereLinkingNumber 0 i.succ =
        σ * L.toLink.sphereLinkingNumber 0 i.succ := by
    rw [Knot.Link.sphereLinkingNumber_reorient]
    cases hb : A.senses m i.succ
    · exact ⟨1, Or.inl rfl, by simp [show A.senses m 0 = false from rfl]⟩
    · exact ⟨-1, Or.inr rfl, by simp [show A.senses m 0 = false from rfl]⟩
  set L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1) :=
    ⟨L.toLink.replaceComponent 0 A.banded hne, Function.update L.framing 0
      (L.framing 0 + L.framing i.succ +
        2 * (L.toLink.reorient (A.senses m)).sphereLinkingNumber 0 i.succ)⟩ with hL'
  have hnew : L'.toLink.component 0 = A.banded :=
    Knot.Link.component_replaceComponent L.toLink 0 A.banded hne
  refine ⟨i, A.banded, L', σ, A.isotopicOff,
    L.toLink.replaceComponent_self 0 A.banded hne, hσ, ?_, ?_, ?_⟩
  · rw [hL']
    simp only [Function.update_self]
    rw [hlk, mul_assoc]
  · refine ⟨(Fin.succ_ne_zero i).symm, fun k hk => ⟨L.toLink.replaceComponent_of_ne _ hne hk,
      Function.update_of_ne hk _ _⟩, A.senses m, T, A.band, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · set P := (T.corePair i.succ).reorient fun _ => A.senses m i.succ
      have hflip : ∀ t, A.sign * Knot.Link.flip (A.senses m i.succ) t = t := fun t => by
        rw [A.flip_senses, ← mul_assoc, A.sign_mul_self, one_mul]
      rw [← (T.corePair i.succ).sphereLinkingNumber_reorient_of_eq
        (ε := fun _ => A.senses m i.succ) (i := 0) (j := 1) rfl]
      refine hfr i P (A.coreDisc 1) ?_ ?_ (fun t => ?_) (fun t => ?_)
      · rw [A.coreDisc_one, ← norm_pos_iff, norm_passPoint A.radius_pos A.radius_lt]
        exact (passRadius_mem A.radius_pos A.radius_lt 1).1
      · exact ((A.norm_coreDisc_le 1).trans_lt A.outerRadius_lt).trans A.radius_lt
      · change T i.succ (Knot.Link.flip (A.senses m i.succ) t, ((0 : ℕ) : ℂ)) = _
        rw [hT, PassArc.coreMap, hflip, Nat.cast_zero, A.coreDisc_zero]
      · change T i.succ (Knot.Link.flip (A.senses m i.succ) t, ((1 : ℕ) : ℂ)) = _
        rw [hT, PassArc.coreMap, hflip, Nat.cast_one]
    · intro p hp k hk
      rintro ⟨t, ht⟩
      revert hk ht
      refine Fin.cases (fun hk => absurd rfl hk) (fun j _ ht => ?_) k
      exact passTube_notMem_tubeCores A.framed A.tube A.radius_pos A.radius_lt (A.bandCoord p)
        (mem_iUnion.2 ⟨e j, t, (hcore j t).symm.trans ht⟩)
    · rintro p hp ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩
      rw [hT, hi, Equiv.apply_symm_apply, PassArc.band, passTube] at he
      obtain ⟨-, hdisc, -⟩ := (A.framed.apply_eq_iff (A.norm_coreMap_snd (t, w)).le
        (norm_passMap_snd A.radius_pos A.radius_lt _).le).1 he
      have h1 := A.norm_coreDisc_lt_innerRadius (mem_ball_zero_iff.1 hw)
      change A.coreDisc w = _ at hdisc
      change ‖A.coreDisc w‖ < _ at h1
      rw [hdisc, passMap, norm_passPoint A.radius_pos A.radius_lt] at h1
      exact (not_le.2 h1) ((strictAnti_passRadius A.radius_pos A.radius_lt).antitone
        (Kirby.mem_unitSquare.1 hp).1.2)
    · rw [hcomp, Equiv.refl_apply, hnew]
      exact A.isBandSum_banded hP
    · rw [hcomp, Equiv.refl_apply, hnew]
      exact A.codirected_banded_knot
    · rw [Equiv.refl_apply, hnew]
      exact A.codirected_banded_parallel hP
    · simp [hL']
  · rw [hnew, hL0]
    exact A.codirected_banded_knot

end SkeinStructure.NullType

end
