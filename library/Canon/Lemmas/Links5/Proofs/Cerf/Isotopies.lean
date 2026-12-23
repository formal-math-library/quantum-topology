/-
Isotopies of attaching links in a four-manifold and those of the nodes of the proof.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.ProofIsotopies
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Published5.Cerf.Move

/-!
# Isotopies of attaching links

The isotopies of the manifold, the isotopies of the solid tori in the level and the changes of
parametrisations of attaching links are those of the nodes of the proof which show them, up to
isotopies of the tubes.

## Main definitions

* `Links5.Cerf.IsIsotopy`: the isotopies and reparametrisations of attaching links.

## Main results

* `Links5.Cerf.eqvGen_isIsotopy_iff`: both generate the same equivalence.
* `Links5.Cerf.exists_iff_of_shows`: moves which give each other up to isotopies agree up to
  isotopies.
-/

open Set Filter Manifold HandleCalculus.Cerf
open Published5.Cerf (IsTubeFamily)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {A B : Node M} {N N' : Published5.Cerf.AttachingLink M} {h : M → ℝ} {n : ℕ}

/-- The part below the level of a node is the interior of the part that is not above it. -/
theorem neg_iff_mem_interior (N : Published5.Cerf.AttachingLink M) (x : M) :
    N.cut x < 0 ↔ x ∈ interior {y | N.cut y ≤ 0} := by
  refine ⟨fun h => interior_maximal (fun y hy => le_of_lt hy)
    (isOpen_lt N.contMDiff_cut.continuous continuous_const) h,
    fun h => lt_of_le_of_ne (interior_subset (s := {y | N.cut y ≤ 0}) h) fun h0 => ?_⟩
  have hc := (Canon.isCriticalPoint_of_isLocalExtr N.contMDiff_cut
    BoundarylessManifold.isInteriorPoint (.inr (by
      filter_upwards [mem_interior_iff_mem_nhds.1 h] with y hy
      exact hy.trans_eq h0.symm))).2
  obtain ⟨v, hv⟩ := (N.isRegularValue_cut x h0).2 (1 : ℝ)
  exact one_ne_zero (α := ℝ) (hv.symm.trans (DFunLike.congr_fun hc v))

/-- An isotopy of the manifold carries a node of the proof which shows the first node to one which
shows the second. -/
theorem Shows.exists_isAmbient (hA : Shows A N) (h : N.IsAmbientIsotopic N') :
    ∃ A', Shows A' N' ∧ A.IsAmbient A' := by
  obtain ⟨ψ, ⟨hψ, h0, K, hK, hKψ⟩, hc, σ, hσ⟩ := h
  obtain ⟨e, he⟩ := hA.exists_equiv
  have hneg : ∀ x, N'.cut (ψ 1 x) < 0 ↔ N.cut x < 0 := fun x => by
    rw [neg_iff_mem_interior, neg_iff_mem_interior]
    have := (ψ 1).toHomeomorph.preimage_interior {y | N'.cut y ≤ 0}
    rw [show (ψ 1).toHomeomorph ⁻¹' {y | N'.cut y ≤ 0} = {y | N.cut y ≤ 0} from
      Set.ext fun y => hc y] at this
    rw [← this]
    rfl
  have hzero : ∀ x, N'.cut (ψ 1 x) = 0 ↔ N.cut x = 0 := fun x => by
    have h1 := hneg x
    have h2 := hc x
    constructor <;> intro h
    · exact le_antisymm (h2.1 h.le) (not_lt.1 fun h' => (h1.2 h').ne h)
    · exact le_antisymm (h2.2 h.le) (not_lt.1 fun h' => (h1.1 h').ne h)
  refine ⟨A.map (ψ 1), ⟨hA.isRegular.map _, ?_, ?_, σ.symm.trans e, fun i t w hw => ?_⟩,
    ψ 1, Equiv.refl _, ⟨ψ, hψ, fun q => contMDiffAt_symm_family hψ
      BoundarylessManifold.isInteriorPoint, fun x => by rw [h0]; rfl, rfl, K, hK, subset_univ K,
      hKψ⟩, (Node.low_map _).symm, (Node.level_map _).symm, fun i p => rfl⟩
  · rw [Node.low_map, hA.low_eq]
    refine Set.ext fun y => ⟨fun ⟨x, hx, e⟩ => e ▸ (hneg x).2 hx, fun hy =>
      ⟨(ψ 1).symm y, (hneg _).1 ?_, (ψ 1).apply_symm_apply y⟩⟩
    rwa [(ψ 1).apply_symm_apply]
  · rw [Node.level_map, hA.level_eq]
    refine Set.ext fun y => ⟨fun ⟨x, hx, e⟩ => e ▸ (hzero x).2 hx, fun hy =>
      ⟨(ψ 1).symm y, (hzero _).1 ?_, (ψ 1).apply_symm_apply y⟩⟩
    rwa [(ψ 1).apply_symm_apply]
  · obtain ⟨i, rfl⟩ := σ.surjective i
    rw [@hσ i (t, w) hw, Function.comp_apply, ← he i t w hw]
    show ψ 1 (A.tube (e (σ.symm (σ i))) (t, w)) = _
    rw [σ.symm_apply_apply]

/-- Nodes shown by nodes of the proof which flows carry to each other are isotopic. -/
theorem Shows.isAmbientIsotopic (hA : Shows A N) (hB : Shows B N') (h : A.IsAmbient B) :
    N.IsAmbientIsotopic N' := by
  obtain ⟨ψ, e, ⟨Φ, hΦ, -, hΦ0, rfl, K, hK, -, hKΦ⟩, hlow, hlev, ht⟩ := h
  obtain ⟨a, ha⟩ := hA.exists_equiv
  obtain ⟨b, hb⟩ := hB.exists_equiv
  refine ⟨Φ, ⟨hΦ, Diffeomorph.ext hΦ0, K, hK, hKΦ⟩, fun x => ?_, (a.trans e).trans b.symm,
    fun i ⟨t, w⟩ hw => ?_⟩
  · rw [hA.low_eq, hB.low_eq] at hlow
    rw [hA.level_eq, hB.level_eq] at hlev
    have h1 : N'.cut (Φ 1 x) < 0 ↔ N.cut x < 0 := by
      rw [show N'.cut (Φ 1 x) < 0 ↔ Φ 1 x ∈ {y | N'.cut y < 0} from Iff.rfl, ← hlow]
      exact (Φ 1).injective.mem_set_image
    have h2 : N'.cut (Φ 1 x) = 0 ↔ N.cut x = 0 := by
      rw [show N'.cut (Φ 1 x) = 0 ↔ Φ 1 x ∈ {y | N'.cut y = 0} from Iff.rfl, ← hlev]
      exact (Φ 1).injective.mem_set_image
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]
  · rw [Function.comp_apply, ← ha i t w hw, ← ht, ← hb _ t w hw]
    simp

/-- An isotopy of solid tori between nodes is one of tubes. -/
theorem Shows.isTubeIsotopy_of_isTubeIsotopic (hA : Shows A N) (hB : Shows B N')
    (h : N.IsTubeIsotopic N') : A.IsTubeIsotopy B := by
  obtain ⟨hc, T, σ, hs, hT, hσ⟩ := h
  obtain ⟨a, ha⟩ := hA.exists_equiv
  obtain ⟨b, hb⟩ := hB.exists_equiv
  obtain ⟨ψ, hψ, hψ1, hTψ⟩ := exists_squeeze hs hT
  have hlow : B.low = A.low := by rw [hA.low_eq, hB.low_eq, hc]
  have hlev : B.level = A.level := by rw [hA.level_eq, hB.level_eq, hc]
  have hx : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine isTubeIsotopy_of_areIsotopicTubes hlow hlev a (σ.trans b) ?_
  have key : AreIsotopicTubes A.level (fun i p => T 0 i (p.1, ψ p.2))
      fun i p => T 1 i (p.1, ψ p.2) := by
    refine ⟨fun s i p => T (Real.smoothTransition s) i (p.1, ψ p.2), fun i => ?_, fun s => ?_,
      by simp, by simp⟩
    · exact (hs i).comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        ((contMDiff_fst.comp contMDiff_snd).prodMk
          (hψ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))))
    · rw [hA.level_eq]
      exact hTψ _ (hx s)
  refine ((areIsotopicTubes_of_eq (hA.isRegular.isTubeSystem.reindex a) ?_ fun i t w hw => ?_).trans
    key).trans (areIsotopicTubes_of_eq ?_ (hlev ▸ hB.isRegular.isTubeSystem.reindex (σ.trans b))
      fun i t w hw => ?_)
  · rw [hA.level_eq]
    exact hTψ 0 (left_mem_Icc.2 zero_le_one)
  · rw [ha i t w hw, hψ1 w hw, @(hσ i).1 (t, w) hw]
  · rw [hA.level_eq]
    exact hTψ 1 (right_mem_Icc.2 zero_le_one)
  · simp only [Equiv.trans_apply]
    rw [hb _ t w hw, hψ1 w hw, @(hσ i).2 (t, w) hw]

/-- A family of closed solid tori in the level which starts and ends at those of two attaching links
with one function makes them isotopic. -/
theorem isTubeIsotopic_of_family (hc : N'.cut = N.cut) (σ : Fin N.numTubes ≃ Fin N'.numTubes)
    {T : ℝ → Fin N.numTubes → ℝ × ℂ → M}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun p : ℝ × ℝ × ℂ => T p.1 i p.2)
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, IsTubeFamily N.cut (T s))
    (h0 : ∀ i t w, ‖w‖ ≤ 1 → T 0 i (t, w) = N.tube i (t, w))
    (h1 : ∀ i t w, ‖w‖ ≤ 1 → N'.tube (σ i) (t, w) = T 1 i (t, w)) : N.IsTubeIsotopic N' := by
  refine ⟨hc, fun s => T (Real.smoothTransition s), σ, fun i => (hs i).comp
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun s => hT _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩,
    fun i => ⟨fun ⟨t, w⟩ hw => ?_, fun ⟨t, w⟩ hw => ?_⟩⟩
  · simpa using h0 i t w hw
  · simpa using (h1 i t w hw).symm

/-- An isotopy of tubes gives one of the solid tori of nodes with one function. -/
theorem Shows.isTubeIsotopic (hA : Shows A N) (hB : Shows B N') (hc : N'.cut = N.cut)
    (h : A.IsTubeIsotopy B) : N.IsTubeIsotopic N' := by
  obtain ⟨-, -, e, H, hs, hH, h0, h1⟩ := h
  obtain ⟨a, ha⟩ := hA.exists_equiv
  obtain ⟨b, hb⟩ := hB.exists_equiv
  refine isTubeIsotopic_of_family hc ((a.trans e).trans b.symm) (T := fun s i => H s (a i))
    (fun i => hs (a i)) (fun s _ => isTubeFamily_of_isTubeSystem
      (hA.level_eq ▸ (hH s).reindex a)) (fun i t w hw => ?_) fun i t w hw => ?_
  · rw [h0, ha i t w hw]
  · rw [← hb _ t w hw, h1]
    simp

/-- Nodes shown by one node of the proof are isotopic. -/
theorem Shows.isAmbientIsotopic_self (h : Shows A N) (h' : Shows A N') : N.IsAmbientIsotopic N' :=
  h.isAmbientIsotopic h' ⟨id, Equiv.refl _, Canon.IsIsotopicToIdIn.id, image_id _, image_id _,
    fun _ _ => rfl⟩

theorem cond_neg_eq (b : Bool) (t : ℝ) : (bif b then -t else t) = sign b * t := by
  cases b <;> simp [sign]

/-- A change of parametrisations of a node is one of any node of the proof which shows it. -/
theorem Shows.exists_isReparam (hA : Shows A N) (h : N.IsReparametrisation N') :
    ∃ A', Shows A' N' ∧ A.IsReparam A' := by
  obtain ⟨hc, σ, x, y, hσ⟩ := h
  obtain ⟨a, ha⟩ := hA.exists_equiv
  refine ⟨⟨A.cut, A.count, fun i p =>
    A.tube i (0 + sign (x (a.symm i)) * p.1, reflection (y (a.symm i)) p.2)⟩,
    ⟨⟨hA.isRegular.contMDiff_cut, hA.isRegular.mfderiv_ne_zero, ?_⟩, ?_, ?_, σ.symm.trans a,
      fun i t w hw => ?_⟩, rfl, rfl, Equiv.refl _, fun i => ⟨0, _, _, sign_eq _,
      reflection_eq (y (a.symm i)), fun s w => rfl⟩⟩
  · exact hA.isRegular.isTubeSystem.comp_normals (fun _ => 0) (fun i => sign_eq (x (a.symm i)))
      (fun i => (reflection (y (a.symm i))).contDiff) (fun i => (reflection _).injective)
      fun i w => by
        rw [ContinuousLinearEquiv.fderiv]
        exact (reflection _).injective
  · rw [hc]
    exact hA.low_eq
  · rw [hc]
    exact hA.level_eq
  · obtain ⟨i, rfl⟩ := σ.surjective i
    rw [@hσ i (t, w) hw]
    dsimp only
    rw [cond_neg_eq, ← reflection_apply, ← ha i _ _ ((norm_reflection _ _).trans_le hw)]
    show A.tube (a (σ.symm (σ i))) _ = _
    simp

/-- The function of a node can be replaced by that of another one with the same level. -/
theorem Shows.exists_cut_eq (hA : Shows A N) (hlow : {x | N'.cut x < 0} = A.low)
    (hlev : {x | N'.cut x = 0} = A.level) :
    ∃ N₁ : Published5.Cerf.AttachingLink M,
      N.IsAmbientIsotopic N₁ ∧ N₁.cut = N'.cut ∧ Shows A N₁ := by
  have hT : IsTubeFamily N'.cut N.tube :=
    ⟨N.isTubeFamily.contMDiff, N.isTubeFamily.periodic, fun i p => by
      have : N.tube i p ∈ {x | N.cut x = 0} := N.isTubeFamily.apply_eq_zero i p
      rwa [← hA.level_eq, ← hlev] at this, N.isTubeFamily.mfderiv_injective,
      N.isTubeFamily.injective⟩
  have h₁ : Shows A (withTube N' hT) := ⟨hA.isRegular, hlow.symm, hlev.symm, hA.exists_equiv⟩
  exact ⟨_, hA.isAmbientIsotopic_self h₁, rfl, h₁⟩

/-- An isotopy of tubes gives one of the solid tori, after a change of the function. -/
theorem Shows.exists_isTubeIsotopic (hA : Shows A N) (hB : Shows B N') (h : A.IsTubeIsotopy B) :
    ∃ N₁, N.IsAmbientIsotopic N₁ ∧ N₁.IsTubeIsotopic N' := by
  obtain ⟨N₁, h₁, hc, hA₁⟩ := hA.exists_cut_eq (N' := N') (hB.low_eq.symm.trans h.1)
    (hB.level_eq.symm.trans h.2.1)
  exact ⟨N₁, h₁, hA₁.isTubeIsotopic hB hc.symm h⟩

/-- A change of parametrisations of the tubes gives one of the solid tori, after a change of the
function and up to rotations of the solid tori. -/
theorem Shows.exists_isReparametrisation (hA : Shows A N) (hB : Shows B N') (h : A.IsReparam B) :
    ∃ N₁ N₂, N.IsAmbientIsotopic N₁ ∧ N₁.IsReparametrisation N₂ ∧ N₂.IsTubeIsotopic N' := by
  obtain ⟨N₁, h₁, hc, hA₁⟩ := hA.exists_cut_eq (N' := N') (hB.low_eq.symm.trans h.1)
    (hB.level_eq.symm.trans h.2.1)
  obtain ⟨-, -, e, he⟩ := h
  obtain ⟨a, ha⟩ := hA₁.exists_equiv
  obtain ⟨b, hb⟩ := hB.exists_equiv
  have he' : ∀ i, ∃ (α : ℝ) (x y : Bool), ∀ s w,
      B.tube (e i) (s, w) = A.tube i (α + sign x * s, reflection y w) := fun i => by
    obtain ⟨α, ε, σ, hε, hσ, H⟩ := he i
    obtain ⟨x, rfl⟩ : ∃ x, ε = sign x := by
      rcases hε with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨y, rfl⟩ : ∃ y, σ = reflection y := by
      rcases hσ with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    exact ⟨α, x, y, H⟩
  choose α x y H using he'
  have hT : ∀ s : ℝ, IsTubeFamily N₁.cut fun i p =>
      N₁.tube i (s * α (a i) + sign (x (a i)) * p.1, reflection (y (a i)) p.2) := fun s =>
    isTubeFamily_comp_normals N₁.isTubeFamily (fun i => s * α (a i)) (fun i => sign_eq _)
      (fun i => (reflection (y (a i))).contDiff) (fun i => (reflection _).injective.injOn)
      (fun i w _ => by
        rw [ContinuousLinearEquiv.fderiv]
        exact (reflection _).injective)
      fun i w hw => (norm_reflection _ _).trans_le hw
  refine ⟨N₁, withTube N₁ (hT 0), h₁,
    ⟨rfl, Equiv.refl _, fun i => x (a i), fun i => y (a i), fun i ⟨t, w⟩ _ => ?_⟩,
    isTubeIsotopic_of_family hc.symm ((a.trans e).trans b.symm) (T := fun s i p =>
      N₁.tube i (s * α (a i) + sign (x (a i)) * p.1, reflection (y (a i)) p.2)) (fun i => ?_)
      (fun s _ => hT s) (fun _ _ _ _ => rfl) fun i t w hw => ?_⟩
  · dsimp only
    rw [cond_neg_eq, ← reflection_apply]
    show N₁.tube i (0 * α (a i) + sign (x (a i)) * t, _) = _
    rw [zero_mul, zero_add]
    rfl
  · exact (N₁.isTubeFamily.contMDiff i).comp (((contMDiff_fst.mul contMDiff_const).add
      (contMDiff_const.mul (contMDiff_fst.comp contMDiff_snd))).prodMk
        ((reflection _).contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
  · rw [← hb _ t w hw, ← ha i _ _ ((norm_reflection _ _).trans_le hw), one_mul, ← H]
    exact congrArg (fun j => B.tube j (t, w)) (b.apply_symm_apply _)

/-- The first node goes over into the second by an isotopy of the manifold or of the solid tori, or
by a change of parametrisations. -/
def IsIsotopy (N N' : Published5.Cerf.AttachingLink M) : Prop :=
  N.IsAmbientIsotopic N' ∨ N.IsTubeIsotopic N' ∨ N.IsReparametrisation N'

/-- **Isotopies of nodes are those of the nodes of the proof**: two nodes are joined by isotopies
and changes of parametrisations if and only if the nodes of the proof which show them are. -/
theorem eqvGen_isIsotopy_iff (hA : Shows A N) (hB : Shows B N') :
    Relation.EqvGen IsIsotopy N N' ↔ Relation.EqvGen IsProofIsotopy A B := by
  have hself : ∀ (N : Published5.Cerf.AttachingLink M) (A B : Node M), Shows A N → Shows B N →
      Relation.EqvGen IsProofIsotopy A B := fun N A B hA hB =>
    .rel _ _ ⟨hA.isRegular, hB.isRegular, .inr (.inl (hA.isTubeIsotopy hB))⟩
  refine eqvGen_iff_of_correspondence (fun N => (exists_shows N).imp fun _ h => h.1) hself
    (fun A N N' h h' => .rel _ _ (.inl (h.isAmbientIsotopic_self h'))) (fun N N' h => ?_)
    (fun N A B hN h => ?_) (fun N A B hN h => (exists_shows_of_isProofIsotopy h).2 ⟨N, hN⟩) hA hB
  · obtain ⟨A, hA, -⟩ := exists_shows N
    rcases h with h | h | h
    · obtain ⟨B, hB, h⟩ := hA.exists_isAmbient h
      exact ⟨A, B, hA, hB, .rel _ _ ⟨hA.isRegular, hB.isRegular, .inl h⟩⟩
    · obtain ⟨B, hB, -⟩ := exists_shows N'
      exact ⟨A, B, hA, hB, .rel _ _ ⟨hA.isRegular, hB.isRegular,
        .inr (.inl (hA.isTubeIsotopy_of_isTubeIsotopic hB h))⟩⟩
    · obtain ⟨B, hB, h⟩ := hA.exists_isReparam h
      exact ⟨A, B, hA, hB, .rel _ _ ⟨hA.isRegular, hB.isRegular, .inr (.inr h)⟩⟩
  · obtain ⟨N', hN'⟩ := (exists_shows_of_isProofIsotopy h).1 ⟨N, hN⟩
    refine ⟨N', hN', ?_⟩
    obtain ⟨hA, hB, h | h | h⟩ := h
    · exact .rel _ _ (.inl (hN.isAmbientIsotopic hN' h))
    · obtain ⟨N₁, h₁, h₂⟩ := hN.exists_isTubeIsotopic hN' h
      exact .trans _ _ _ (.rel _ _ (.inl h₁)) (.rel _ _ (.inr (.inl h₂)))
    · obtain ⟨N₁, N₂, h₁, h₂, h₃⟩ := hN.exists_isReparametrisation hN' h
      exact .trans _ _ _ (.rel _ _ (.inl h₁))
        (.trans _ _ _ (.rel _ _ (.inr (.inr h₂))) (.rel _ _ (.inr (.inl h₃))))

/-- **Moves which give each other up to isotopies agree up to isotopies**: two attaching links
differ by isotopies and one move if and only if the nodes of the proof which show them do. -/
theorem exists_iff_of_shows
    {P : Published5.Cerf.AttachingLink M → Published5.Cerf.AttachingLink M → Prop}
    {Q : Node M → Node M → Prop}
    (hPQ : ∀ {A B N N'}, Shows A N → Shows B N' → P N N' → ∃ A₁ B₁,
      Relation.EqvGen IsProofIsotopy A A₁ ∧ Q A₁ B₁ ∧ Relation.EqvGen IsProofIsotopy B₁ B)
    (hQP : ∀ {A B N N'}, Shows A N → Shows B N' → Q A B → ∃ N₁ N₂,
      Relation.EqvGen IsIsotopy N N₁ ∧ P N₁ N₂ ∧ Relation.EqvGen IsIsotopy N₂ N')
    (hA : Shows A N) (hB : Shows B N') :
    (∃ N₁ N₂, Relation.EqvGen IsIsotopy N N₁ ∧ P N₁ N₂ ∧ Relation.EqvGen IsIsotopy N₂ N') ↔
    ∃ A₁ B₁, Relation.EqvGen IsProofIsotopy A A₁ ∧ Q A₁ B₁ ∧
      Relation.EqvGen IsProofIsotopy B₁ B := by
  constructor
  · rintro ⟨N₁, N₂, h₁, h, h₂⟩
    obtain ⟨A₁, hA₁, -⟩ := exists_shows N₁
    obtain ⟨B₁, hB₁, -⟩ := exists_shows N₂
    obtain ⟨A₂, B₂, h₃, h', h₄⟩ := hPQ hA₁ hB₁ h
    exact ⟨A₂, B₂, .trans _ _ _ ((eqvGen_isIsotopy_iff hA hA₁).1 h₁) h₃, h',
      .trans _ _ _ h₄ ((eqvGen_isIsotopy_iff hB₁ hB).1 h₂)⟩
  · rintro ⟨A₁, B₁, h₁, h, h₂⟩
    obtain ⟨N₁, hN₁⟩ := (exists_shows_of_eqvGen h₁).1 ⟨N, hA⟩
    obtain ⟨N₂, hN₂⟩ := (exists_shows_of_eqvGen h₂).2 ⟨N', hB⟩
    obtain ⟨N₃, N₄, h₃, h', h₄⟩ := hQP hN₁ hN₂ h
    exact ⟨N₃, N₄, .trans _ _ _ ((eqvGen_isIsotopy_iff hA hN₁).2 h₁) h₃, h',
      .trans _ _ _ h₄ ((eqvGen_isIsotopy_iff hN₂ hB).2 h₂)⟩

end Links5.Cerf
