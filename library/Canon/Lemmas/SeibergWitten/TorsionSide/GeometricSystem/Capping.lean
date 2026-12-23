/-
Manifolds with torus ends as drillings.
-/
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.DrillFilling
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Pullback
import Canon.Surface.Torus

/-!
# Capping ends by solid tori

Gluing an open solid torus less its core onto an end gives a manifold with one end less, of
which the given one is the drilling along the new solid torus.  In the end every manifold with
torus ends is the drilling of a closed one.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_drilling_end`: one end is capped.
* `SeibergWitten.TorsionSide.Drilling.exists_trans`: two drillings compose.
* `SeibergWitten.TorsionSide.TorusManifold.exists_drilling_closed`: all ends are capped.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

/-- An oriented open solid torus, charted over Euclidean space. -/
private theorem exists_solidTorusModel :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N),
      Nonempty (Manifold.Orientation (𝓡 3) N) ∧
        Nonempty ((Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), 𝓡 3⟯ N) := by
  obtain ⟨N, _, _, _, ⟨Ψ⟩⟩ := exists_diffeomorph_euclideanSpace ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (n := 3) (by simp [Module.finrank_prod, Complex.finrank_real_complex]) ∞ (Circle × ℂ)
  refine ⟨N, inferInstance, inferInstance, inferInstance, ⟨?_⟩, ⟨Ψ⟩⟩
  exact (Manifold.Orientation.prod Surface.circleOrientation
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)).comap Ψ.symm
    (Ψ.symm.contMDiff.of_le (by exact_mod_cast le_top))
    fun x => (Ψ.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp) |>.bijective

namespace TorusManifold

/-- **One end is capped.**  A manifold with torus ends is, at any end, the drilling of a
manifold along one solid torus. -/
theorem exists_drilling_end (E : TorusManifold) (i : Fin E.numEnds) :
    ∃ (M : TorusManifold) (T : TorusTubes M 1) (d : Drilling T E), d.endEquiv (Sum.inl 0) = i := by
  classical
  obtain ⟨N, _, _, _, ⟨oN⟩, ⟨Ψ⟩⟩ := exists_solidTorusModel
  have : T2Space N := Ψ.toHomeomorph.t2Space
  have : SecondCountableTopology N := Ψ.toHomeomorph.symm.secondCountableTopology
  have : Nonempty N := ⟨Ψ (1, 0)⟩
  let j : Torus × ℝ → N := fun p => Ψ (coreCoordinates p)
  let σ : N → E.carrier := fun y =>
    E.torusEnd i (Function.invFun coreCoordinates (Ψ.symm y))
  have hj : IsLocalDiffeomorph endModel (𝓡 3) ∞ j :=
    Ψ.isLocalDiffeomorph.comp' isLocalDiffeomorph_coreCoordinates
  have hσj : ∀ p, σ (j p) = E.torusEnd i p := fun p => by
    show E.torusEnd i (Function.invFun coreCoordinates (Ψ.symm (Ψ (coreCoordinates p)))) = _
    rw [Ψ.symm_apply_apply, Function.leftInverse_invFun injective_coreCoordinates p]
  have hjo : IsOpen (range j) := hj.isOpen_range
  let U : TopologicalSpace.Opens N := ⟨range j, hjo⟩
  have hU : ∀ q : Circle × ℂ, Ψ q ∈ U ↔ q.2 ≠ 0 := fun q => by
    constructor
    · rintro ⟨p, hp⟩
      rw [← Ψ.injective hp]
      exact snd_coreCoordinates_ne_zero p
    · intro hq
      obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
      exact ⟨p, rfl⟩
  have hσl : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ σ y := by
    rintro _ ⟨p, rfl⟩
    refine isLocalDiffeomorphAt_of_comp_right (hj p) ?_
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (E.isLocalDiffeomorph_torusEnd i p)
      (Filter.Eventually.of_forall fun q => (hσj q).symm)
  have hσi : InjOn σ U := by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ h
    rw [hσj, hσj] at h
    rw [(E.isOpenEmbedding_torusEnd i).injective h]
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 3) N,
      ∀ y ∈ U, o'.PreservesAt E.orientation σ y := by
    rcases oN.forall_preservesAt_or_forall_neg E.orientation (n := ∞) (by simp)
      (isPreconnected_range hj.contMDiff.continuous) hσl with h | h
    · exact ⟨oN, h⟩
    · refine ⟨-oN, fun y hy => ?_⟩
      rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg]
      exact h y hy
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡 3) (n := ∞) U σ hσi hσl
  have hV : (D.V : Set E.carrier) = range (E.torusEnd i) := by
    rw [hDV]
    show σ '' range j = _
    rw [← range_comp]
    exact congrArg range (funext hσj)
  have hD1 : D.IsSmooth (𝓡 3) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by exact_mod_cast le_top),
      fun y hy => (hD.2 y hy).of_le (by exact_mod_cast le_top)⟩
  have : IsManifold (𝓡 3) ∞ D.Space := OpenGluing.isManifold hD
  have hinl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D.inl :=
    fun y => OpenGluing.isLocalDiffeomorphAt_inl hD y
  have hinr : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D.inr :=
    fun y => OpenGluing.isLocalDiffeomorphAt_inr hD y
  obtain ⟨oS, hoN, hoE⟩ := OpenGluing.exists_orientation hD1 o' E.orientation
    fun x hx => by rw [hDσ]; exact ho' x (hDU ▸ hx)
  -- what is glued
  have hglue : ∀ p, D.inr (E.torusEnd i p) = D.inl (j p) := fun p => by
    refine (D.inl_eq_inr_iff.2 ⟨?_, ?_⟩).symm
    · rw [hDU]
      exact mem_range_self p
    · rw [hDσ, hσj]
  have hmeet : ∀ (q : Circle × ℂ) (y : E.carrier), D.inl (Ψ q) = D.inr y →
      ∃ p, coreCoordinates p = q ∧ E.torusEnd i p = y := fun q y h => by
    obtain ⟨hq, hy⟩ := D.inl_eq_inr_iff.1 h
    rw [hDU] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, Ψ.injective hp, ?_⟩
    rw [← hy, hDσ, ← hp, hσj]
  have hoff : ∀ k ≠ i, ∀ (p : Torus × ℝ) (q : Circle × ℂ),
      D.inl (Ψ q) ≠ D.inr (E.torusEnd k p) := fun k hk p q h => by
    obtain ⟨p', -, h'⟩ := hmeet q _ h
    exact disjoint_left.1 (E.disjoint_torusEnd hk) ⟨p, rfl⟩ ⟨p', h'⟩
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    obtain ⟨q, rfl⟩ := Ψ.surjective x
    have hq : q.2 = 0 := by_contra fun h => hx (hDU ▸ (hU q).2 h)
    refine ⟨Ψ '' {q | ‖q.2‖ < 1}, (E.torusEnd i '' {p | 0 ≤ p.2})ᶜ,
      Ψ.toHomeomorph.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const),
      (E.isClosed_image_torusEnd i).isOpen_compl, ⟨q, by simp [hq], rfl⟩, ?_, ?_⟩
    · rintro ⟨p, -, rfl⟩
      exact hy (hV.ge (mem_range_self p))
    · rintro _ ⟨r, hr, rfl⟩ hrU
      rw [hDU] at hrU
      obtain ⟨p, hp⟩ := hrU
      rw [hDσ, ← hp, hσj, notMem_compl_iff]
      refine ⟨p, ?_, rfl⟩
      have h1 : ‖(coreCoordinates p).2‖ < 1 := by rw [Ψ.injective hp]; exact hr
      rw [norm_snd_coreCoordinates, Real.exp_lt_one_iff] at h1
      show 0 ≤ p.2
      linarith
  let e := Fintype.equivFin {k : Fin E.numEnds // k ≠ i}
  let endMap : Fin (Fintype.card {k : Fin E.numEnds // k ≠ i}) → C(Torus × ℝ, D.Space) :=
    fun k => ⟨fun p => D.inr (E.torusEnd (e.symm k).1 p),
      D.continuous_inr.comp (E.torusEnd _).continuous⟩
  let M : TorusManifold :=
    { carrier := D.Space
      secondCountable := D.secondCountableTopology
      orientation := oS
      numEnds := Fintype.card {k : Fin E.numEnds // k ≠ i}
      torusEnd := endMap
      isOpenEmbedding_torusEnd := fun k =>
        D.isOpenEmbedding_inr.comp (E.isOpenEmbedding_torusEnd _)
      isLocalDiffeomorph_torusEnd := fun k =>
        hinr.comp' (E.isLocalDiffeomorph_torusEnd _)
      disjoint_torusEnd := fun k l hkl => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
        disjoint_left.1 (E.disjoint_torusEnd fun h => hkl (e.symm.injective (Subtype.ext h)))
          ⟨p, rfl⟩ ⟨p', D.inr_injective (hp'.trans hp.symm)⟩
      isClosed_image_torusEnd := fun k => by
        rw [← isOpen_compl_iff, D.isOpen_iff]
        constructor
        · convert isOpen_univ using 1
          refine eq_univ_of_forall fun x => ?_
          obtain ⟨q, rfl⟩ := Ψ.surjective x
          rintro ⟨p, -, hp⟩
          exact hoff _ (e.symm k).2 p q hp.symm
        · rw [show endMap k '' {p | 0 ≤ p.2} =
            D.inr '' (E.torusEnd (e.symm k).1 '' {p | 0 ≤ p.2}) from image_comp D.inr _ _,
            preimage_compl, preimage_image_eq _ D.inr_injective]
          exact (E.isClosed_image_torusEnd (e.symm k).1).isOpen_compl
      isCompact_compl := by
        refine IsCompact.of_isClosed_subset
          ((((isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 1)).image
            Ψ.toHomeomorph.continuous).image D.continuous_inl |>.union
              (E.isCompact_compl.image D.continuous_inr)) ?_ ?_
        · exact (isOpen_iUnion fun k => (D.isOpenEmbedding_inr.comp
            (E.isOpenEmbedding_torusEnd _)).isOpenMap _
              (isOpen_lt continuous_const continuous_snd)).isClosed_compl
        · intro z hz
          obtain ⟨x | y, rfl⟩ := D.surjective_proj z
          · obtain ⟨q, rfl⟩ := Ψ.surjective x
            by_cases hq : ‖q.2‖ ≤ 1
            · exact Or.inl ⟨Ψ q, ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩, rfl⟩, rfl⟩
            obtain ⟨p, rfl⟩ := range_coreCoordinates.ge
              (show q.2 ≠ 0 from fun h => hq (by simp [h]))
            refine Or.inr ⟨E.torusEnd i p, fun h => ?_, hglue p⟩
            obtain ⟨k, p', hp', hk⟩ := mem_iUnion.1 h
            obtain rfl : k = i := by_contra fun hne =>
              disjoint_left.1 (E.disjoint_torusEnd hne) ⟨p', hk⟩ ⟨p, rfl⟩
            rw [(E.isOpenEmbedding_torusEnd k).injective hk] at hp'
            rw [norm_snd_coreCoordinates, Real.exp_le_one_iff, neg_nonpos] at hq
            exact hq (le_of_lt hp')
          · by_cases hy : y ∈ (⋃ k, E.torusEnd k '' {p | 0 < p.2})ᶜ
            · exact Or.inr ⟨y, hy, rfl⟩
            obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (notMem_compl_iff.1 hy)
            by_cases hk : k = i
            · have hk' : D.inl (j p) = D.inr (E.torusEnd k p) := hk ▸ (hglue p).symm
              refine Or.inl ⟨j p, ⟨coreCoordinates p, ⟨mem_univ _, ?_⟩, rfl⟩, hk'⟩
              rw [mem_closedBall_zero_iff, norm_snd_coreCoordinates, Real.exp_le_one_iff,
                neg_nonpos]
              exact le_of_lt hp
            · have hk' : (e.symm (e (⟨k, hk⟩ : {l // l ≠ i}))).1 = k := by
                rw [Equiv.symm_apply_apply]
              refine absurd ?_ hz
              exact mem_iUnion.2 ⟨e (⟨k, hk⟩ : {l // l ≠ i}), p, hp,
                congrArg (fun l => D.inr (E.torusEnd l p)) hk'⟩ }
  let T : TorusTubes M 1 :=
    { tube := fun _ => ⟨fun q => D.inl (Ψ q), D.continuous_inl.comp Ψ.toHomeomorph.continuous⟩
      isOpenEmbedding_tube := fun _ =>
        D.isOpenEmbedding_inl.comp Ψ.toHomeomorph.isOpenEmbedding
      isLocalDiffeomorph_tube := fun _ =>
        hinl.comp' Ψ.isLocalDiffeomorph
      disjoint_tube := fun k l h => absurd (Subsingleton.elim k l) h
      disjoint_tube_torusEnd := fun _ k => disjoint_left.2 fun x hx hx' => by
        obtain ⟨q, hq⟩ := hx
        obtain ⟨p, hp⟩ := hx'
        exact hoff _ (e.symm k).2 p q (hq.trans hp.symm) }
  let endEquiv : Fin 1 ⊕ Fin M.numEnds ≃ Fin E.numEnds :=
    (Equiv.sumCongr
      ({ toFun := fun _ => ⟨i, rfl⟩, invFun := fun _ => 0,
         left_inv := fun _ => Subsingleton.elim _ _,
         right_inv := fun x => Subtype.ext x.2.symm } : Fin 1 ≃ {k // k = i}) e.symm).trans
      (Equiv.sumCompl fun k => k = i)
  refine ⟨M, T,
    { incl := ⟨D.inr, D.continuous_inr⟩
      isOpenEmbedding_incl := D.isOpenEmbedding_inr
      isLocalDiffeomorph_incl := hinr
      preserves_incl := hoE
      range_incl := ?_
      endEquiv := endEquiv
      incl_torusEnd := ?_ }, rfl⟩
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, rfl⟩ h
      obtain ⟨_, q, hq, h'⟩ := mem_iUnion.1 h
      obtain ⟨p, hp, -⟩ := hmeet q y h'
      exact snd_coreCoordinates_ne_zero p (hp ▸ hq)
    · obtain ⟨x | y, rfl⟩ := D.surjective_proj z
      · obtain ⟨q, rfl⟩ := Ψ.surjective x
        obtain ⟨p, rfl⟩ := range_coreCoordinates.ge
          (show q.2 ≠ 0 from fun h => hz (mem_iUnion.2 ⟨0, q, h, rfl⟩))
        exact ⟨E.torusEnd i p, hglue p⟩
      · exact ⟨y, rfl⟩
  · rintro (k | k) p
    · exact hglue p
    · rfl

end TorusManifold

namespace Drilling

variable {M E Y : TorusManifold} {n : ℕ} {T : TorusTubes M 1} {T' : TorusTubes Y n}

/-- **Drillings compose.** -/
theorem exists_trans (d : Drilling T E) (d' : Drilling T' M) :
    ∃ T'' : TorusTubes Y (n + 1), Nonempty (Drilling T'' E) := by
  have hmeet : ∀ k q q', T'.tube k q ≠ d'.incl (T.tube 0 q') := fun k q q' h => by
    have hq : q.2 ≠ 0 := fun h0 => d'.range_incl.le ⟨_, h.symm⟩ (mem_iUnion.2 ⟨k, q, h0, rfl⟩)
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
    exact disjoint_left.1 (T.disjoint_tube_torusEnd 0 (d'.endEquiv (Sum.inl k))) ⟨q', rfl⟩
      ⟨p, d'.isOpenEmbedding_incl.injective ((d'.incl_torusEnd _ p).trans h)⟩
  let T'' : TorusTubes Y (n + 1) :=
    { tube := Fin.cons (d'.incl.comp (T.tube 0)) T'.tube
      isOpenEmbedding_tube := Fin.cases
        (d'.isOpenEmbedding_incl.comp (T.isOpenEmbedding_tube 0)) T'.isOpenEmbedding_tube
      isLocalDiffeomorph_tube := Fin.cases
        (d'.isLocalDiffeomorph_incl.comp' (T.isLocalDiffeomorph_tube 0))
        T'.isLocalDiffeomorph_tube
      disjoint_tube := by
        intro k l h
        cases k using Fin.cases with
        | zero =>
          cases l using Fin.cases with
          | zero => exact absurd rfl h
          | succ l =>
            exact disjoint_left.2 fun _ ⟨q', hq'⟩ ⟨q, hq⟩ => hmeet l q q' (hq.trans hq'.symm)
        | succ k =>
          cases l using Fin.cases with
          | zero =>
            exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ => hmeet k q q' (hq.trans hq'.symm)
          | succ l => exact T'.disjoint_tube fun e => h (congrArg Fin.succ e)
      disjoint_tube_torusEnd := fun k j => by
        cases k using Fin.cases with
        | zero =>
          exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨p, hp⟩ => disjoint_left.1
            (T.disjoint_tube_torusEnd 0 (d'.endEquiv (Sum.inr j))) ⟨q, rfl⟩
              ⟨p, d'.isOpenEmbedding_incl.injective
                (((d'.incl_torusEnd (Sum.inr j) p).trans hp).trans hq.symm)⟩
        | succ k => exact T'.disjoint_tube_torusEnd k j }
  let g : Fin (n + 1) ⊕ Fin Y.numEnds → Fin E.numEnds :=
    Sum.elim
      (Fin.cases (d.endEquiv (Sum.inl 0)) fun k => d.endEquiv (Sum.inr (d'.endEquiv (Sum.inl k))))
      fun j => d.endEquiv (Sum.inr (d'.endEquiv (Sum.inr j)))
  have hg : Function.Bijective g := by
    refine ⟨?_, fun y => ?_⟩
    · rintro (k | k) (l | l) h
      · cases k using Fin.cases <;> cases l using Fin.cases <;> simp [g] at h ⊢
        exact h
      · cases k using Fin.cases <;> simp [g] at h
      · cases l using Fin.cases <;> simp [g] at h
      · simp [g] at h ⊢
        exact h
    · obtain ⟨x | x, rfl⟩ := d.endEquiv.surjective y
      · obtain rfl : x = 0 := Subsingleton.elim _ _
        exact ⟨Sum.inl 0, rfl⟩
      · obtain ⟨k | j, rfl⟩ := d'.endEquiv.surjective x
        · exact ⟨Sum.inl k.succ, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩
  refine ⟨T'', ⟨
    { incl := d'.incl.comp d.incl
      isOpenEmbedding_incl := d'.isOpenEmbedding_incl.comp d.isOpenEmbedding_incl
      isLocalDiffeomorph_incl := d'.isLocalDiffeomorph_incl.comp' d.isLocalDiffeomorph_incl
      preserves_incl := d'.preserves_incl.comp d.preserves_incl
        (d'.isLocalDiffeomorph_incl.mdifferentiable (by simp))
        (d.isLocalDiffeomorph_incl.mdifferentiable (by simp))
      range_incl := ?_
      endEquiv := Equiv.ofBijective g hg
      incl_torusEnd := ?_ }⟩⟩
  · show range (d'.incl ∘ d.incl) = _
    rw [range_comp, d.range_incl,
      image_compl_eq_range_sdiff_image d'.isOpenEmbedding_incl.injective, d'.range_incl]
    simp only [T'', TorusTubes.coreSet, image_iUnion]
    ext y
    simp only [mem_sdiff, mem_compl_iff, mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff,
      Fin.cons_zero, Fin.cons_succ, ContinuousMap.coe_comp, image_comp, not_or, not_false_iff,
      and_true]
    exact and_comm
  · rintro (k | j) p
    · cases k using Fin.cases with
      | zero => exact congrArg d'.incl (d.incl_torusEnd (Sum.inl 0) p)
      | succ k => exact (congrArg d'.incl (d.incl_torusEnd _ p)).trans (d'.incl_torusEnd _ p)
    · exact (congrArg d'.incl (d.incl_torusEnd _ p)).trans (d'.incl_torusEnd _ p)

end Drilling

namespace TorusManifold

/-- **All ends are capped.**  A manifold with torus ends is the drilling of a closed manifold,
which is connected if the given one is. -/
theorem exists_drilling_closed (E : TorusManifold) :
    ∃ (Y : TorusManifold) (T : TorusTubes Y E.numEnds), Nonempty (Drilling T E) ∧
      Y.numEnds = 0 ∧ (PathConnectedSpace E.carrier → PathConnectedSpace Y.carrier) := by
  suffices h : ∀ (m : ℕ) (E : TorusManifold), E.numEnds = m →
      ∃ (Y : TorusManifold) (T : TorusTubes Y m), Nonempty (Drilling T E) ∧
        Y.numEnds = 0 ∧ (PathConnectedSpace E.carrier → PathConnectedSpace Y.carrier) from
    h _ E rfl
  intro m
  induction m with
  | zero =>
    intro E hE
    let T : TorusTubes E 0 :=
      { tube := Fin.elim0
        isOpenEmbedding_tube := fun k => k.elim0
        isLocalDiffeomorph_tube := fun k => k.elim0
        disjoint_tube := fun k => k.elim0
        disjoint_tube_torusEnd := fun k => k.elim0 }
    exact ⟨E, T, ⟨Drilling.refl T⟩, hE, id⟩
  | succ m ih =>
    intro E hE
    obtain ⟨M, T, d, -⟩ := E.exists_drilling_end ⟨0, by omega⟩
    have hM : M.numEnds = m := by
      have h := Fintype.card_congr d.endEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      omega
    obtain ⟨Y, T', ⟨d'⟩, hY, hconn⟩ := ih M hM
    obtain ⟨T'', hT''⟩ := d.exists_trans d'
    exact ⟨Y, T'', hT'', hY, fun _ => hconn (d.filling (Drilling.refl _)).pathConnectedSpace⟩

end TorusManifold

end SeibergWitten.TorsionSide

end
