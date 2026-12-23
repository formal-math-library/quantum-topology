/-
Slow families of paths without discs of low index have no strips of index zero.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.SlowChains
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.HatLimits
import Canon.StatementNotions.SignedPerturbation

/-!
# Strips of slow families

On a diagram with one basepoint let a family of paths lead from one path to another, and let no path
of the family have non-constant discs of index at most zero into which a disc of the hat complex can
break.  Strips of index zero that miss the basepoint, for the family run through slowly, converge to
chains of discs of single paths, each of index at least one.  So these strips are constant, when the
family is slow enough.

## Main definitions

* `RefinedNotions.SignedNaturality.slowJoining`: a perturbed family, run through slowly.

## Main results

* `RefinedNotions.SignedNaturality.eventually_const_slow`: the strips are constant.
-/

open Set Filter Metric FloerAnalysis FloerAnalysis.Continuation HeegaardFloer StatementNotions
open FloerAnalysis.Degeneration FurtherProofs.ContactClass
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {b : Fin D.k}

/-- A non-constant disc in a hat piece, for a path without low discs, has index at least one. -/
theorem one_le_of_hasNoLowDiscs
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) (D.w b) (Subtype.val '' S) J)
    {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hφ : IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w b) (Subtype.val '' S) φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) (hne : ∃ c c', u c ≠ u c') : 1 ≤ μ := by
  by_contra hlt
  obtain ⟨x', hx', y', hy', ψ, hψ, hz, hle⟩ := hφ
  have hc := h x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ φ μ (by omega) hμ
    ⟨x', hx', y', hy', ψ, hψ, ⟨0, rfl, 0, rfl, hz⟩, hle⟩ u hu
  obtain ⟨z, z', hz'⟩ := hne
  exact hz' ((hc z).trans (hc z').symm)

variable {m : ℕ} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}

/-- The member of the parameters `c` for the family `J` run through at the speed `ε`. -/
abbrev slowJoining
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (h : ℕ → ℝ × ℝ → ℝ) (c : ℕ → Fin m → ℝ) (ε : ℝ) :
    ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
  member (fun t => J (ε * t)) Y (fun k z => h k (slowPoint (ε, 0) z)) c

/-- As structures over the strip it is the slow member. -/
theorem pointFamily_slowJoining (c : ℕ → Fin m → ℝ) (ε : ℝ) :
    pointFamily (slowJoining J Y h c ε) = slowMember J Y h (c, ε, 0) := by
  funext z x
  exact congrArg (fun t => perturbed Y (series h c (slowPoint (ε, 0) z)) (J t z.1) x)
    (add_zero (ε * z.2)).symm

variable (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O)
  (hlow : ∀ t, HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) (D.w b) (Subtype.val '' S)
    (J t)) (hk : D.k = 1)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
include H hlow hk hS

/-- **One domain.**  Non-constant strips of index zero that miss the basepoint, with one exponent at
the marked points, do not exist for a sequence of families that become slow. -/
theorem false_of_slow_discs {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)
    {c : ℕ → ℕ → Fin m → ℝ} (hc : Tendsto c atTop (𝓝 0)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) {x y : D.Generator}
    (hx : x ∈ S) {k : Fin l →₀ ℕ} {φ : ℕ → Cls D.lower D.upper x y}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) 0)
    (hz : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w b) (φ n) 0)
    (hexp : ∀ n, exponent D.lower D.upper w (φ n) = k)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ familyPoints (slowJoining J Y h (c n) (ε n)) x y (φ n))
    (hne : ∀ n, ∃ z z', u n z ≠ u n z') : False := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hoff := A.mem_offCurves_of_range_eq hw
  have Hs := fun n => isPerturbation_slow H (hε0 n) (hε1 n)
  have hjoin := fun n => (Hs n).isPathJoining_member (c n)
  have hpath := fun n => (Hs n).isPath_member (c n)
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  obtain ⟨C₁, hC₁, htame⟩ := exists_isTamedWith_member H
  have htame' : ∀ n t, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedWith A.toNearlySymmetricData C₁
      (slowJoining J Y h (c n) (ε n) t s) := fun n t s hs => by
    have := htame (c n) (slowPoint (ε n, 0) (s, t)) hs
    rwa [show pointFamily (member J Y h (c n)) (slowPoint (ε n, 0) (s, t)) =
      slowJoining J Y h (c n) (ε n) t s from (congrFun (pointFamily_slowJoining (c n) (ε n))
        (s, t)).symm] at this
  obtain ⟨C, hC⟩ := exists_dirichletIntegral_le_mul_of_tamed A hC₁ Tg.contMDiff
  have hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤
      ENNReal.ofReal ((C * ((∑ j, k j : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) := fun n => by
    refine hC (hjoin n) (hpath n) (htame' n) x y (φ n) (u n) (hu n) (∑ j, k j) fun z hz a ha => ?_
    obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain A (hpath n) (hu n)
    have h1 := exponent_apply hoff (φ := φ n) ha
    rw [hexp n] at h1
    have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h3 := (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
    omega
  have hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n) := fun n i a => by
    have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
    rw [Subsingleton.elim i b]
    exact ⟨fun ha => (existsUnique_mult (φ n) (D.w_notMem b)).unique ha (hz n), fun ha => ha ▸ hz n⟩
  have hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      fun n => pointFamily (slowJoining J Y h (c n) (ε n)) := by
    simp only [pointFamily_slowJoining]
    exact isStructureFamily_slow (H.isStructureFamily_member c) (fun n => n)
      (a := fun n => (ε n, 0)) fun n => abs_le.2 ⟨by linarith [hε0 n], hε1 n⟩
  obtain ⟨G, hG⟩ := exists_isBoundedSolution_of_tamed A hC₁ Tg hjoin hpath htame' hfam
    (x := fun _ => x) (y := fun _ => y) hfree hu hB
  simp only [pointFamily_slowJoining] at hG
  choose hW hφ using fun n => (hu n).2
  obtain ⟨σ, r, p, t, v, a, hσ, hp, hp0, hpl, hv, hlim⟩ := exists_slow_chain H Tg hc hε
    (fun n => ⟨(hε0 n).le, hε1 n⟩) (NNReal.coe_nonneg _) hW hG
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun q q' => (SymmetricProductSpace.mk_eq_mk_iff q q').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  subst hp0 hpl
  choose ψ hψ using fun i => (hv i).1
  choose hWv hclass hholv using fun i => (hψ i).2
  match r with
  | 0 =>
    obtain ⟨n, hn⟩ := (hlim.eventually_classEquiv_eq P Tg.isClosedEmbedding.continuous
      Tg.isClosedEmbedding.injective hp (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    rw [(hφ (σ n)).1, Path.concat_zero, Path.Homotopic.Quotient.mk_refl] at hn
    have hj := (juxtapose_refl (hp 0) (hp 0) (φ (σ n))).1
    rw [← (Equiv.eq_symm_apply _).2 hn] at hj
    -- its class has no multiplicities
    have h0 : dirichletIntegral (e ∘ stripForm (u (σ n))) univ = 0 := by
      refine le_antisymm ((hC (hjoin _) (hpath _) (htame' _) _ _ _ _ (hu (σ n)) 0
        fun q hq a ha => ?_).trans (by simp)) zero_le
      obtain ⟨j, rfl⟩ : q ∈ range w := hw.symm ▸ hq
      have h2 := isClassMultiplicity_juxtapose (hoff j) (hp 0) (hp 0) (hp 0) ha ha
      rw [hj] at h2
      have := (existsUnique_mult (x := ⟨p 0, hp _⟩) (y := ⟨p 0, hp _⟩) (φ (σ n)) (hoff j)).unique ha
        h2
      omega
    obtain ⟨z, z', hz'⟩ := hne (σ n)
    have hconst := TR.eq_const_of_eqOn_openStrip (u := u (σ n)) fun q hq =>
      Tg.isClosedEmbedding.injective (eqOn_const_of_dirichletIntegral_eq_zero
        (((hG (σ n)).contDiffOn Tg.contMDiff).of_le (by simp)) h0 q
          ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩ (0, 0) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
    exact hz' ((hconst z).trans (hconst z').symm)
  | r + 1 =>
    obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P Tg.isClosedEmbedding.continuous
      Tg.isClosedEmbedding.injective hp (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    have hchain : φ (σ n) = GLUA.juxtaposeChain p ψ := (hφ (σ n)).1.symm.trans (hn.trans
      (congrArg (GLUA.juxtaposeChain p) (funext hclass)))
    have hmem : ∀ j, (⟨p j, hp j⟩ : D.Generator) ∈ S := fun j => by
      induction j using Fin.induction with
      | zero => exact hx
      | succ j hj => exact hS _ hj _ ⟨ψ j⟩
    -- every member is a hat piece
    have hpc : ∀ i, IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w b) (Subtype.val '' S)
        (ψ i) := by
      refine fun i => ⟨_, ⟨_, hmem 0, rfl⟩, _, ⟨_, hmem (Fin.last _), rfl⟩, φ (σ n), .inl (hμ _),
        hz _, fun q hq a b ha hb => ?_⟩
      have hq' : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h =>
        hq (by rwa [iUnion_union_distrib])
      choose d hd hdu using fun j => existsUnique_mult (x := ⟨p j.castSucc, hp _⟩)
        (y := ⟨p (Fin.succ j), hp _⟩) (ψ j) hq'
      have h1 := GLUA.isClassMultiplicity_juxtaposeChain hq' hp hd
      rw [hdu i a ha, (existsUnique_mult (x := ⟨p 0, hp _⟩) (y := ⟨p (Fin.last _), hp _⟩) (φ (σ n))
        hq').unique hb (hchain ▸ h1)]
      exact Finset.single_le_sum (f := d) (fun j _ => GLUA.isClassMultiplicity_nonneg
        A.toNearlySymmetricData (H.isPath (t j)) (hψ j) hq' (hd j)) (Finset.mem_univ i)
    -- so every member has index at least one
    choose ν hν _ using fun i => TR.existsUnique_isMaslovIndex (x := ⟨p i.castSucc, hp _⟩)
      (y := ⟨p i.succ, hp _⟩) (ψ i)
    have hsum : ∑ i, ν i = 0 := (TR.existsUnique_isMaslovIndex (x := ⟨p 0, hp _⟩)
      (y := ⟨p (Fin.last _), hp _⟩) (φ (σ n))).unique (hchain ▸ GLUA.isMaslovIndex_juxtaposeChain
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hp hν) (hμ _)
    have hle : ((Fintype.card (Fin (r + 1)) : ℕ) : ℤ) ≤ ∑ i, ν i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        one_le_of_hasNoLowDiscs (hlow (t i)) (hmem i.castSucc) (hmem i.succ) (hν i) (hpc i) (hψ i)
          (hv i).2
    rw [Fintype.card_fin, hsum] at hle
    omega

/-- **Slow families have constant strips only**, of index zero and off the basepoint. -/
theorem eventually_const_slow (hanti : FlavourLevels.HasDomainAntichain D S)
    {c : ℕ → ℕ → Fin m → ℝ} (hc : Tendsto c atTop (𝓝 0)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) :
    ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w b) φ 0 →
      ∀ u ∈ familyPoints (slowJoining J Y h (c n) (ε n)) x y φ, ∀ z z', u z = u z' := by
  have := D.finite_generator
  suffices key : ∀ x : ↥S, ∀ y : ↥S, ∀ᶠ n in atTop, ∀ φ : Cls D.lower D.upper x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w b) φ 0 →
      ∀ u ∈ familyPoints (slowJoining J Y h (c n) (ε n)) x.1 y.1 φ, ∀ z z', u z = u z' by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x)] with n hn x hx y hy
    exact hn ⟨x, hx⟩ ⟨y, hy⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  by_contra hnot
  obtain ⟨ρ, hρ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ hz u hu q q' hne using hbad
  have hmem : ∀ n, exponent D.lower D.upper w (φ n) ∈ {k | ∃ φ : Cls D.lower D.upper x y,
      IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w b) (Subtype.val '' S) φ ∧
      (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r) ∧
      exponent D.lower D.upper w φ = k} := fun n => by
    obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain A
      ((isPerturbation_slow H (hε0 (ρ n)) (hε1 (ρ n))).isPath_member (c (ρ n))) (hu n)
    refine ⟨φ n, ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, φ n, .inl (hμ n), hz n,
      fun p hp a b ha hb => ?_⟩, fun j a ha => (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j), rfl⟩
    exact ((existsUnique_mult (φ n) fun h => hp (by rwa [iUnion_union_distrib])).unique ha hb).le
  obtain ⟨k, hk'⟩ : ∃ k, ∃ᶠ n in atTop, exponent D.lower D.upper w (φ n) = k := by
    by_contra! hcon
    obtain ⟨n, hn⟩ := ((finite_exponent_isHatPiece hk b hanti hw x
      y).eventually_all.2 fun k _ => hcon k).exists
    exact hn _ (hmem n) rfl
  obtain ⟨σ, hσ, hσk⟩ := extraction_of_frequently_atTop hk'
  have hρσ := (hρ.comp hσ).tendsto_atTop
  exact false_of_slow_discs H hlow hk hS hw (hc.comp hρσ) (hε.comp hρσ) (fun n => hε0 _)
    (fun n => hε1 _) hx (fun n => hμ (σ n)) (fun n => hz (σ n)) hσk (fun n => hu (σ n))
    fun n => ⟨_, _, hne (σ n)⟩

end RefinedNotions.SignedNaturality
