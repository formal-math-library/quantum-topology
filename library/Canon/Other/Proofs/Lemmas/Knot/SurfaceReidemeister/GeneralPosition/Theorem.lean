import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Classification

/-!
# General position of a moving link over a surface

Almost every small perturbation by pushes in finitely many discs that cover the shadows avoids
the degenerations, so a moving link that is generic at both ends has small perturbations, equal
to it at both ends, that are in general position.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p} (G : SurfaceFamily A)

omit [T2Space F] in
/-- Finitely many discs cover the shadows at the times of the interval. -/
lemma exists_covering_discs :
    ∃ (n : ℕ) (W : Fin n → A.Disc),
      ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∃ a, G.shadow i (τ, t) ∈ (W a).inner := by
  let K : Set F := ⋃ i, G.shadow i '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (G.contMDiff_shadow i).continuous
  have hint : ∀ x ∈ K, ∃ W : A.Disc, x ∈ W.inner := fun x hx => by
    obtain ⟨i, ⟨τ, t⟩, ⟨hτ, -⟩, rfl⟩ := mem_iUnion.1 hx
    exact A.exists_disc (G.isInteriorPoint τ hτ i t)
  choose W hW using fun x : K => hint x x.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => (W x).inner)
    (fun x => (W x).isOpen_inner) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩
  refine ⟨s.card, fun a => W (s.equivFin.symm a).1, fun i τ hτ t => ?_⟩
  have hmem : G.shadow i (τ, Int.fract t) ∈ K :=
    mem_iUnion.2 ⟨i, _, ⟨hτ, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.1 (hs hmem)
  refine ⟨s.equivFin ⟨x, hxs⟩, ?_⟩
  show G.shadow i (τ, t) ∈ (W (s.equivFin.symm (s.equivFin ⟨x, hxs⟩)).1).inner
  rw [Equiv.symm_apply_apply, ← Int.fract_add_floor t, shadow_add_int]
  exact hx

/-- Few movable perturbations have one of the excluded degenerations. -/
theorem dimH_setOf_not_isNondegenerate_le {n : ℕ} (W : Fin n → A.Disc) {S : Set F}
    (hS : S.Countable) {Q : Set (G.Coefficients n)} (hQo : IsOpen Q)
    (hQ : ∀ q ∈ Q, ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      ∃ a, G.IsMovable W i a (G.pushParam q i (τ, t), (τ, t))) :
    dimH {q | q ∈ Q ∧ ∃ h : G.IsAdmissible W q, ¬(G.perturb q h).IsNondegenerate S} ≤
      ((finrank ℝ (G.Coefficients n) - 1 : ℕ) : ENNReal) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    CurveFamily.forall_degenerations (P := fun Eq => dimH {q | q ∈ Q ∧
        ∃ h : G.IsAdmissible W q, ¬(G.perturb q h).Avoids S Eq} ≤
          ((finrank ℝ (G.Coefficients n) - 1 : ℕ) : ENNReal))
      fun _ _ _ _ _ hk hd hs he => G.dimH_setOf_not_avoids_le W hS hk he hs hd hQo hQ
  refine le_trans (dimH_mono fun q ⟨hq, h, hp⟩ => ?_) (((dimH_union _ _).trans_le
    (max_le h1 ((dimH_union _ _).trans_le (max_le h2 ((dimH_union _ _).trans_le
    (max_le h3 ((dimH_union _ _).trans_le (max_le h4 ((dimH_union _ _).trans_le
    (max_le h5 ((dimH_union _ _).trans_le (max_le h6 ((dimH_union _ _).trans_le
    (max_le h7 ((dimH_union _ _).trans_le (max_le h8 ((dimH_union _ _).trans_le
    (max_le h9 ((dimH_union _ _).trans_le (max_le h10 ((dimH_union _ _).trans_le
    (max_le h11 ((dimH_union _ _).trans_le (max_le h12 ((dimH_union _ _).trans_le
    (max_le h13 ((dimH_union _ _).trans_le (max_le h14 h15)))))))))))))))))))))))))))))
  by_contra hno
  simp only [mem_union, Set.mem_ofPred_eq, not_or, not_and, not_exists, not_not] at hno
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := hno
  exact hp ⟨a1 hq h, a2 hq h, a3 hq h, a4 hq h, a5 hq h, a6 hq h, a7 hq h, a8 hq h, a9 hq h,
    a10 hq h, a11 hq h, a12 hq h, a13 hq h, a14 hq h, a15 hq h⟩

/-- A moving link with the same curves at a time is generic there if the other is. -/
lemma IsGenericAt.perturb {n : ℕ} {W : Fin n → A.Disc} {q : G.Coefficients n}
    (h : G.IsAdmissible W q) {τ : ℝ} (hτ : τ * (1 - τ) = 0) (hgen : G.IsGenericAt τ) :
    (G.perturb q h).IsGenericAt τ := by
  have hs : ∀ i t, (G.perturb q h).shadow i (τ, t) = G.shadow i (τ, t) := fun i t =>
    congrArg p (G.perturbCurve_of_mul_eq_zero W q i hτ t)
  have hv : ∀ a, (G.perturb q h).velocity τ a = G.velocity τ a := fun a =>
    show curveVelocity I (fun u => (G.perturb q h).shadow a.1 (τ, u)) a.2 =
      curveVelocity I (fun u => G.shadow a.1 (τ, u)) a.2 by rw [funext (hs a.1)]
  have hm : ∀ a b, (G.perturb q h).IsMeeting τ a b → G.IsMeeting τ a b := fun a b hab =>
    ⟨(hs a.1 a.2).symm.trans (hab.1.trans (hs b.1 b.2)), hab.2⟩
  exact ⟨fun a => hv a ▸ hgen.immersed a, fun a b hab => by
    rw [hv, hv]; exact hgen.transverse a b (hm a b hab),
    fun a b c hab hac => hgen.noTriple a b c (hm a b hab) (hm a c hac)⟩

/-- If discs cover the shadows of a moving link with components, then every condition that holds
for all small perturbations holds for one without the degenerations, read in countably many base
sets that cover the surface. -/
theorem exists_perturb_isNondegenerate [SecondCountableTopology F] [T2Space M]
    [Nonempty (Fin G.numComponents)] {n : ℕ} (W : Fin n → A.Disc)
    (hW : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∃ a, G.shadow i (τ, t) ∈ (W a).inner)
    {P : G.Coefficients n → Prop} (hP : ∀ᶠ q in 𝓝 0, P q) :
    ∃ (q : G.Coefficients n) (h : G.IsAdmissible W q) (T : Set F),
      (∀ x, ∃ c ∈ T, x ∈ A.base c) ∧ P q ∧ (G.perturb q h).IsNondegenerate T := by
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable A.base A.isOpen_base
  have hS : ∀ x, ∃ c ∈ T, x ∈ A.base c := fun x => by
    have h : x ∈ ⋃ i, A.base i := mem_iUnion.2 ⟨x, A.mem_base x⟩
    rw [← hTu] at h
    simpa using h
  have hev := (G.eventually_exists_isMovable W
    (fun i τ hτ t => G.isInteriorPoint τ hτ i t) hW).and ((G.eventually_isAdmissible W).and hP)
  obtain ⟨Q, hQ, hQo, hQ0⟩ := mem_nhds_iff.1 hev
  obtain ⟨i₀⟩ := ‹Nonempty (Fin G.numComponents)›
  obtain ⟨a, -⟩ := hW i₀ 0 ⟨le_rfl, zero_le_one⟩ 0
  have hdim : 0 < finrank ℝ (G.Coefficients n) := by
    have : Nonempty (Fin n) := ⟨a⟩
    have : Nontrivial (PerturbCoefficients G.numComponents) := inferInstance
    have : Nontrivial (G.Coefficients n) := Pi.nontrivial_at a
    exact finrank_pos
  have hlt : dimH {q | q ∈ Q ∧ ∃ h : G.IsAdmissible W q, ¬(G.perturb q h).IsNondegenerate T} <
      finrank ℝ (G.Coefficients n) :=
    (G.dimH_setOf_not_isNondegenerate_le W hT hQo fun q hq => (hQ hq).1).trans_lt
      (Nat.cast_lt.2 (by omega))
  obtain ⟨q, hqQ, hq⟩ :=
    (dense_compl_of_dimH_lt_finrank hlt).inter_open_nonempty Q hQo ⟨0, hQ0⟩
  have hadm : G.IsAdmissible W q := (hQ hqQ).2.1
  have hnd : (G.perturb q hadm).IsNondegenerate T := by
    by_contra h
    exact hq ⟨hqQ, hadm, h⟩
  exact ⟨q, hadm, T, hS, (hQ hqQ).2.2, hnd⟩

/-- If discs cover the shadows of a moving link that is generic at both ends, then every condition
that holds for all small perturbations holds for one that is in general position. -/
theorem exists_perturb_isInGeneralPosition [SecondCountableTopology F] [T2Space M]
    (h₀ : G.IsGenericAt 0) (h₁ : G.IsGenericAt 1) {n : ℕ} (W : Fin n → A.Disc)
    (hW : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∃ a, G.shadow i (τ, t) ∈ (W a).inner)
    {P : G.Coefficients n → Prop} (hP : ∀ᶠ q in 𝓝 0, P q) :
    ∃ (q : G.Coefficients n) (h : G.IsAdmissible W q),
      P q ∧ (G.perturb q h).IsInGeneralPosition := by
  rcases isEmpty_or_nonempty (Fin G.numComponents) with hem | hne
  · obtain ⟨hq, hadm⟩ := (hP.and (G.eventually_isAdmissible W)).self_of_nhds
    have : IsEmpty (Fin (G.perturb 0 hadm).numComponents) := hem
    exact ⟨0, hadm, hq, fun τ _ => Or.inl
      ⟨fun a => isEmptyElim a.1, fun a => isEmptyElim a.1, fun a => isEmptyElim a.1⟩⟩
  obtain ⟨q, hadm, T, hS, hPq, hnd⟩ := G.exists_perturb_isNondegenerate W hW hP
  refine ⟨q, hadm, hPq, fun τ hτ => ?_⟩
  rcases eq_or_ne τ 0 with rfl | hτ₀
  · exact Or.inl (h₀.perturb G hadm (by simp))
  rcases eq_or_ne τ 1 with rfl | hτ₁
  · exact Or.inl (h₁.perturb G hadm (by simp))
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1.lt_of_ne hτ₀.symm, hτ.2.lt_of_ne hτ₁⟩
  exact (hnd.isGenericAt_or_event hS hτ').imp id fun h => ⟨hτ', h⟩

end SurfaceFamily

end Canon
