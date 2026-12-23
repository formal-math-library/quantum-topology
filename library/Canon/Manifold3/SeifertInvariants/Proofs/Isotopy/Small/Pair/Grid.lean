/-
Two circles without bigons are the grid of an unrolled level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Straighten
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridLift
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridReturns
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridWord

/-!
# The grid

On a level unrolled along a circle `c₂` a second circle `c` crosses `c₂` twice or more, has no
bigon with it and does not separate the level. If killing both makes the group of the level off
the curve commutative, all crossings of a lift of `c` go one way, and a homeomorphism of the plane
straightens the lifts to the upright lines: the two circles are in grid position.

## Main results

* `Manifold3.SeifertIsotopy.exists_gridPosition_of_gridMap`
* `Manifold3.SeifertIsotopy.UnrolledPosition.exists_gridPosition`
-/

open Set Function Topology Jordan
open scoped commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {L γ c c₂ : Set M} {Ψ : ℝ × ℝ → M}

/-- The holes of the cut data are periodic. -/
theorem add_mem_holes_cutData_iff {y : ℝ × ℝ} {w : ℤ × ℤ} :
    y + (2 * (w.1 : ℝ), (w.2 : ℝ)) ∈ cutData.holes ↔ y ∈ cutData.holes :=
  (mem_holes_cutData_iff (z := (⟨y.1, y.2⟩ : ℂ) + gridShift w)).trans
    (isCentre_add_gridShift.trans (mem_holes_cutData_iff (z := ⟨y.1, y.2⟩)).symm)

/-- The holes of the cut data form a closed set. -/
theorem isClosed_holes_cutData : IsClosed cutData.holes := by
  have e : cutData.holes = {z : ℝ × ℝ | Real.cos (Real.pi * z.1) = 0} ∩
      Prod.snd ⁻¹' range fun k : ℤ => (k : ℝ) + 1 / 2 := by
    ext z
    rw [show (z ∈ cutData.holes ↔ IsCentre ⟨z.1, z.2⟩) from
      mem_holes_cutData_iff (z := (⟨z.1, z.2⟩ : ℂ))]
    simp [IsCentre, eq_comm]
  rw [e]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.preimage continuous_snd
    (((Homeomorph.addRight (1 / 2 : ℝ)).isClosedMap.comp
      Int.isClosedEmbedding_coe_real.isClosedMap).isClosed_range))

/-- **From a map of the plane to the grid.** -/
theorem exists_gridPosition_of_gridMap {F : Set M}
    (hΨ : UnrolledPosition L F c₂ cutData Ψ) {ℓ : ℝ → ℂ}
    (hline : ∀ z, ¬ IsCentre z → (IsLinePoint ℓ z ↔ Ψ (z.re, z.im) ∈ c))
    {N d : ℤ} {G : ℂ ≃ₜ ℂ} {a b : ℤ}
    (hper : ∀ z w, G (z + gridPeriod N d w) = G z + gridShift w)
    (him : ∀ z, (∃ n : ℤ, (G z).im = n) ↔ ∃ n : ℤ, z.im = n)
    (hre : ∀ z, IsLinePoint ℓ (G z) ↔ ∃ n : ℤ, z.re = n)
    (ha : G ⟨a + 1 / 2, 1 / 2⟩ = rowCentre 0 false 0)
    (hb : G ⟨b + 1 / 2, 1 / 2⟩ = rowCentre 0 true 0) :
    ∃ g Ψ', GridPosition L F c c₂ g Ψ' := by
  let per : ℤ × ℤ →+ ℤ × ℤ :=
    { toFun := fun w => (N * w.1 - d * w.2, w.2)
      map_zero' := by simp
      map_add' := fun v w => by ext <;> simp; ring }
  let g : GridData := ⟨per.range, (a, 0), (b, 0)⟩
  let e : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  let K : ℝ × ℝ ≃ₜ ℝ × ℝ := (e.trans G).trans e.symm
  have hKre : ∀ z : ℝ × ℝ, (e z).re = z.1 ∧ (e z).im = z.2 := fun z => ⟨rfl, rfl⟩
  have hK : ∀ z : ℝ × ℝ, K z = ((G (e z)).re, (G (e z)).im) := fun z => rfl
  have hshift : ∀ (z : ℝ × ℝ) (w : ℤ × ℤ),
      K (z + (((per w).1 : ℝ), ((per w).2 : ℝ))) = K z + (2 * (w.1 : ℝ), (w.2 : ℝ)) := by
    intro z w
    have he : e (z + (((per w).1 : ℝ), ((per w).2 : ℝ))) = e z + gridPeriod N d w := by
      refine Complex.ext ?_ ?_ <;> simp [hKre, gridPeriod, per]
    rw [hK, hK, he, hper]
    simp
  have hholes : ∀ z, z ∈ g.holes ↔ K z ∈ cutData.holes := by
    have hcentre : ∀ (k : ℤ) (c : Bool), G ⟨k + 1 / 2, 1 / 2⟩ = rowCentre 0 c 0 → ∀ w z,
        z = squareCentre ((k, 0) + per w) → G (e z) = rowCentre w.2 c w.1 := by
      intro k c hk w z hz
      have he : e z = ⟨k + 1 / 2, 1 / 2⟩ + gridPeriod N d w := by
        subst hz
        refine Complex.ext ?_ ?_ <;> simp [hKre, gridPeriod, per, squareCentre] <;> ring
      rw [he, hper, hk, rowCentre_add_gridShift, zero_add, zero_add]
    intro z
    rw [hK, mem_holes_cutData_iff]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, h | h⟩
      · rw [hcentre a false ha w z h]; exact isCentre_rowCentre _ _ _
      · rw [hcentre b true hb w z h]; exact isCentre_rowCentre _ _ _
    · intro hz
      obtain ⟨r, c, j, hrc⟩ := exists_eq_rowCentre hz
      refine ⟨per (j, r), ⟨_, rfl⟩, ?_⟩
      cases c
      · exact Or.inl (e.injective (G.injective (hrc.trans (hcentre a false ha (j, r) _ rfl).symm)))
      · exact Or.inr (e.injective (G.injective (hrc.trans (hcentre b true hb (j, r) _ rfl).symm)))
  have hoff : ∀ z ∉ g.holes, ¬ IsCentre (G (e z)) := fun z hz h => hz <| by
    rw [hholes, hK]
    exact mem_holes_cutData_iff.2 h
  refine ⟨g, Ψ ∘ K, ⟨?_, ?_, ?_, fun z w hz hw => ?_, fun U hU hUo => ?_, fun r hr => ?_,
    fun z hz => ?_⟩, fun z hz => ?_⟩
  · rintro ⟨w, hw⟩
    have h : G (⟨a + 1 / 2, 1 / 2⟩ + gridPeriod N d w) = rowCentre 0 true 0 := by
      rw [← hb]
      congr 1
      simp only [g, per, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_sub_mk, Prod.mk.injEq,
        sub_zero] at hw
      refine Complex.ext ?_ ?_
      · simp [gridPeriod]
        have := congrArg (Int.cast : ℤ → ℝ) hw.1
        push_cast at this
        linarith
      · simp [gridPeriod, hw.2]
    rw [hper, ha, rowCentre_add_gridShift] at h
    have := congrArg Complex.re h
    simp [rowCentre] at this
    have h' : (4 * w.1 : ℤ) = (2 : ℤ) := by exact_mod_cast (show (4 * (w.1 : ℝ)) = 2 by linarith)
    omega
  · exact hΨ.continuousOn.comp K.continuous.continuousOn fun z hz h => hz ((hholes z).2 h)
  · rw [image_comp]
    convert hΨ.image_eq using 2
    ext y
    refine ⟨?_, fun hy => ⟨K.symm y, fun h => hy ?_, K.apply_symm_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩ h
      exact hz ((hholes z).2 h)
    · simpa using (hholes _).1 h
  · refine (hΨ.apply_eq_iff _ _ (fun h => hz ((hholes z).2 h))
      fun h => hw ((hholes w).2 h)).trans ⟨?_, ?_⟩
    · rintro ⟨⟨p, q⟩, ⟨⟨i, hi⟩, -⟩, h⟩
      refine ⟨per (i, q), ⟨_, rfl⟩, K.injective ?_⟩
      rw [h, hshift]
      have : (p : ℝ) = 2 * i := by
        simp only [smul_eq_mul] at hi
        rw [← hi]; push_cast; ring
      simp [this]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨(2 * u.1, u.2), ⟨⟨u.1, by simp [mul_comm]⟩, trivial⟩, by rw [hshift]; simp⟩
  · rw [image_comp]
    exact hΨ.isOpen_image _ (by rintro _ ⟨z, hz, rfl⟩ h; exact hU hz ((hholes z).2 h))
      (K.isOpenMap U hUo)
  · -- the far points go far from the centres
    set S := {z : ℝ × ℝ | ∀ h ∈ g.holes, r ≤ dist z h}
    have hSc : IsClosed S := by
      simp only [S, ofPred_forall]
      exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hinv : ∀ (w : ℤ × ℤ) y, y ∈ K '' S → y + (2 * (w.1 : ℝ), (w.2 : ℝ)) ∈ K '' S := by
      rintro w _ ⟨z, hz, rfl⟩
      refine ⟨_, fun h hh => ?_, hshift z w⟩
      have hh' : h + (((per (-w)).1 : ℝ), ((per (-w)).2 : ℝ)) ∈ g.holes := by
        rw [hholes, hshift]
        exact add_mem_holes_cutData_iff.2 ((hholes h).1 hh)
      refine (hz _ hh').trans_eq ?_
      rw [map_neg, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Int.cast_neg, ← Prod.neg_mk,
        ← sub_eq_add_neg, dist_comm, dist_eq_norm, dist_eq_norm, ← norm_neg]
      congr 1
      abel
    obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ : ℝ, 0 < ρ ∧
        K '' S ⊆ {y | ∀ h ∈ cutData.holes, ρ ≤ dist y h} := by
      have hbase : ∀ c, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ K '' S,
          ρ ≤ dist y ((rowCentre 0 c 0).re, (rowCentre 0 c 0).im) := by
        intro c
        have hn : ((rowCentre 0 c 0).re, (rowCentre 0 c 0).im) ∈ (K '' S)ᶜ := by
          rintro ⟨z, hz, hze⟩
          have := hz z ((hholes z).2 (hze ▸ mem_holes_cutData_iff.2 (isCentre_rowCentre 0 c 0)))
          rw [dist_self] at this
          linarith
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (K.isClosedMap S hSc).isOpen_compl _ hn
        exact ⟨ρ, hρ, fun y hy => not_lt.1 fun hlt => hball hlt hy⟩
      choose ρ hρ hρ' using hbase
      refine ⟨min (ρ false) (ρ true), lt_min (hρ _) (hρ _), fun y hy h hh => ?_⟩
      obtain ⟨r', c, j, hrc⟩ := exists_eq_rowCentre
        ((mem_holes_cutData_iff (z := (⟨h.1, h.2⟩ : ℂ))).1 hh)
      have h1 := congrArg Complex.re hrc
      have h2 := congrArg Complex.im hrc
      simp only [rowCentre] at h1 h2
      have hle := hρ' c _ (hinv (-j, -r') y hy)
      have e1 : dist (y + (2 * ((-j : ℤ) : ℝ), ((-r' : ℤ) : ℝ)))
          ((rowCentre 0 c 0).re, (rowCentre 0 c 0).im) = dist y h := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        refine Prod.ext ?_ ?_ <;> simp [rowCentre] <;> linarith
      refine le_trans ?_ (hle.trans_eq e1)
      cases c
      exacts [min_le_left _ _, min_le_right _ _]
    obtain ⟨O, hO, hOe⟩ := hΨ.isOpen_image ((K '' S)ᶜ ∩ cutData.holesᶜ) inter_subset_right
      ((K.isClosedMap S hSc).isOpen_compl.inter isClosed_holes_cutData.isOpen_compl)
    rw [image_comp]
    convert IsCompact.diff (hΨ.isCompact_image ρ hρ) hO using 1
    have hne : ∀ y ∈ K '' S, y ∉ cutData.holes := fun y hy h => by
      have := hfar hy y h
      rw [dist_self] at this
      linarith
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hfar hy, rfl⟩, fun hx => ?_⟩
      obtain ⟨O', -, hO'⟩ := hΨ.isOpen_image _ Subset.rfl isClosed_holes_cutData.isOpen_compl
      have hxL : Ψ y ∈ L := (hO'.subset (mem_image_of_mem Ψ (hne y hy))).2
      obtain ⟨y', ⟨hy', hy'h⟩, hye⟩ := hOe.ge ⟨hx, hxL⟩
      obtain ⟨⟨p, q⟩, ⟨⟨i, hi⟩, -⟩, h⟩ := (hΨ.apply_eq_iff _ _ (hne y hy) hy'h).1 hye.symm
      refine hy' ?_
      have hp : (p : ℝ) = 2 * i := by
        simp only [smul_eq_mul] at hi
        rw [← hi]; push_cast; ring
      rw [h, show ((p : ℝ), (q : ℝ)) = (2 * (i : ℝ), (q : ℝ)) by rw [hp]]
      exact hinv (i, q) y hy
    · rintro ⟨⟨y, hy, rfl⟩, hxO⟩
      by_contra hn
      refine hxO (hOe.subset ⟨y, ⟨fun h => hn (mem_image_of_mem Ψ h), fun h => ?_⟩, rfl⟩).1
      have := hy y h
      rw [dist_self] at this
      linarith
  · refine (hΨ.preimage_level _ fun h => hz ((hholes z).2 h)).trans ?_
    rw [hK, him, (hKre z).2]
  · rw [Function.comp_apply, hK, ← hline _ (hoff z hz), hre, (hKre z).1]

/-- **The grid of two circles without bigons.** -/
theorem UnrolledPosition.exists_gridPosition [T2Space M]
    (hΨ : UnrolledPosition L (L \ γ) c₂ cutData Ψ) (hγ : γ.Nonempty) (hsub : γ ⊆ L)
    (hc : ∃ e : C(Circle, M), Injective e ∧ range e = c) (hcF : c ⊆ L \ γ)
    (hconn : IsPreconnected (L \ c)) (hfin : (c ∩ c₂).Finite) (htwo : (c ∩ c₂).Nontrivial)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' c₂ : Set ↥(L \ γ)) (Subtype.val ⁻¹' c))
    (hbig : ¬ Surface.HasBigon (L \ γ) c c₂) (hcomm : IsCommutativeOff (L \ γ) c c₂) :
    ∃ g Ψ', GridPosition L (L \ γ) c c₂ g Ψ' := by
  obtain ⟨ℓ, s, row, N, v, h, hN, hline⟩ :=
    hΨ.exists_cutLine sdiff_subset hc hcF hfin htwo htr
  have hall := h.rowRises_eq (hΨ.noFreeReturn h.off hline hbig)
    (hΨ.commutator_mem_normalClosure sdiff_subset h hline hcomm)
    fun hv hJ => hΨ.not_enclosed_iff h.off hline h.eq_add_shift
      (fun t => by rw [h.apply_add_one, hv, gridShift_zero, add_zero]) hγ hsub hcF hconn hJ
  obtain ⟨hrev, hpts, hrises⟩ := h.reverse
  obtain ⟨ℓ', s', row', v', h', hline', hup⟩ : ∃ ℓ' s' row' v',
      CutLine ℓ' s' row' N v' ∧
        (∀ z, ¬ IsCentre z → (IsLinePoint ℓ' z ↔ Ψ (z.re, z.im) ∈ c)) ∧
        ∀ i, rowRises row' i = true := by
    cases h0 : rowRises row 0
    · exact ⟨_, _, _, _, hrev, fun z hz => (hpts z).trans (hline z hz),
        hrises fun i => (hall i).trans h0⟩
    · exact ⟨_, _, _, _, h, hline, fun i => (hall i).trans h0⟩
  obtain ⟨P, d, G, a, b, -, hper, him, hre, ha, hb⟩ := h'.exists_gridMap hup hN
    (hΨ.commutator_mem_normalClosure sdiff_subset h' hline' hcomm)
  exact exists_gridPosition_of_gridMap hΨ hline' hper him hre ha hb

end Manifold3.SeifertIsotopy

end
