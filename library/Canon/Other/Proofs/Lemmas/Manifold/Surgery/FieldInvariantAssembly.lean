import Canon.Other.Proofs.Lemmas.Manifold.Curve.BallAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SmoothBallSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Lemmas.Topology.PuncturedStarRegion
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ChainSupport
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism

/-!
# The invariant of a nonsingular field compared with that of a singular one

An invariant of a continuous field without zeros on a closed set and a chain off it bounding the
indices of its zeros, with values in an abelian group, is local when homotopies of fields off
punctured regions missing the set, with changes of the chain inside them, keep it, and when a
cycle added to the chain changes it by a fixed homomorphism of first homology. For such an
invariant a nonsingular field that is homotopic, off a coordinate ball, to a singular one has the
value of any field homotopic to that one off thin regions plus the class of the chains compared.
The fixed set may be any thin enough compact neighbourhood of a set on curves: an isotopy carries
the curves off the ball and the regions, and then a neighbourhood goes with them.

## Main definitions

* `Canon.IsAdmissibleField`
* `Canon.IsLocalFieldInvariant`

## Main results

* `Canon.IsLocalFieldInvariant.eq_add_class`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- A continuous field without zeros on `A`, with a chain off `A` whose boundary is a chain of the
indices of its zeros in the sense `Ind`. -/
def IsAdmissibleField (A : Set M)
    (Ind : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 0 → Prop)
    (X : ∀ x : M, TangentSpace (𝓡 3) x) (η : singularChains M 1) : Prop :=
  Continuous (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧ (∀ x ∈ A, X x ≠ 0) ∧
    η ∈ chainsWithin Aᶜ 1 ∧ Ind X (singularBoundary M 0 η)

/-- The rules of an invariant of admissible fields: the chains of the indices are carried by
diffeomorphisms isotopic to the identity, a cycle adds its class under `f`, and the invariant is
kept by homotopies of fields and changes of chains off and in punctured regions that miss `A`. -/
structure IsLocalFieldInvariant (A : Set M)
    (Ind : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 0 → Prop) {G : Type*} [AddCommGroup G]
    (f : singularHomology 1 M →+ G)
    (J : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 1 → G) : Prop where
  indices_map : ∀ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsIsotopicToIdIn (𝓡 3) univ φ →
    ∀ X, Continuous (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) → ∀ d, Ind X d →
      Ind (pushforwardField φ X) (pushChain ⟨φ, φ.continuous⟩ 0 d)
  add_cycle : ∀ X η, IsAdmissibleField A Ind X η → ∀ z : singularCycles M 0,
    z.1 ∈ chainsWithin Aᶜ 1 → J X (η + z.1) = J X η + f (cycleClass M 0 z)
  eq_of_areHomotopicOn : ∀ (ι : Type) [Finite ι] (R K : ι → Set M),
    (∀ i, IsPuncturedRegion (R i) (K i) ∧ Disjoint (R i) A) →
    Pairwise (fun i j => Disjoint (R i) (R j)) →
    ∀ X Y η η', IsAdmissibleField A Ind X η → IsAdmissibleField A Ind Y η' →
      AreHomotopicOn (⋃ i, K i)ᶜ X Y → η' - η ∈ chainsWithin (⋃ i, K i) 1 → J X η = J Y η'

namespace IsLocalFieldInvariant

variable [T2Space M] [ConnectedSpace M] {A : Set M}
  {Ind : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 0 → Prop} {G : Type*} [AddCommGroup G]
  {f : singularHomology 1 M →+ G}
  {J : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 1 → G}

omit [T2Space M] [ConnectedSpace M] in
/-- The invariant of a field under one punctured region. -/
theorem eq_of_region (hJ : IsLocalFieldInvariant A Ind f J) {R K : Set M}
    (hR : IsPuncturedRegion R K) (hRA : Disjoint R A) {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    {η η' : singularChains M 1} (hX : IsAdmissibleField A Ind X η)
    (hY : IsAdmissibleField A Ind Y η') (hh : AreHomotopicOn Kᶜ X Y)
    (hη : η' - η ∈ chainsWithin K 1) : J X η = J Y η' :=
  hJ.eq_of_areHomotopicOn Unit (fun _ => R) (fun _ => K) (fun _ => ⟨hR, hRA⟩)
    (fun i j h => absurd (Subsingleton.elim i j) h) X Y η η' hX hY
    (by rwa [iUnion_const]) (by rwa [iUnion_const])

/-- A nonsingular field `v` homotopic, off a coordinate ball holding a chain `s` of indices, to a
field `X`, which is homotopic off arbitrarily thin regions about finitely many segments to a field
`Y` with finitely many zeros, has the invariant of `Y` with any chain `ξ` of indices plus the
class of the cycle `s + t - ξ`, where `t` is the change of the chain in the segments. The values
are those of local invariants that fix sets in arbitrary neighbourhoods of the curves. -/
theorem eq_add_class {κ : Type*} [Countable κ] {γ : κ → ℝ → M} {S : κ → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i))
    (hA : IsCompact A) (hAγ : A ⊆ ⋃ i, γ i '' S i)
    {v : NonsingularVectorField 3 M} (hv : Ind v.toFun 0)
    {u : NonsingularVectorField 3 M} (huv : u.IsHomologous v)
    {Y : ∀ x : M, TangentSpace (𝓡 3) x} {ξ : singularChains M 1} {gv gY : G}
    (hJ : ∀ O : Set M, IsOpen O → A ⊆ O → ∃ (A' : Set M)
      (J : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 1 → G),
      IsCompact A' ∧ A' ⊆ O ∧ IsLocalFieldInvariant A' Ind f J ∧ J v.toFun 0 = gv ∧ J Y ξ = gY)
    {e : E3 → M} (he : IsOpenEmbedding e) (hel : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hXc : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hX0 : ∀ x, X x = 0 → x ∈ e '' closedBall 0 1)
    (hXu : AreHomotopicOn (e '' closedBall 0 1)ᶜ X u.toFun)
    {s : singularChains M 1} (hs : s ∈ chainsWithin (e '' closedBall 0 1) 1)
    (hsX : Ind X (singularBoundary M 0 s))
    {ι : Type*} [Finite ι] {σ : ι → ℝ → M}
    (hσ : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (σ j) (Icc 0 1))
    (hregions : ∀ C : Set M, IsClosed C → Disjoint C (⋃ j, σ j '' Icc 0 1) →
      ∃ (κ' : Type) (_ : Finite κ') (R K : κ' → Set M),
        (∀ i, IsPuncturedRegion (R i) (K i) ∧ Disjoint (R i) C) ∧
        Pairwise (fun i j => Disjoint (R i) (R j)) ∧
        (⋃ j, σ j '' Icc 0 1) ⊆ ⋃ i, K i ∧ AreHomotopicOn (⋃ i, K i)ᶜ X Y)
    {t : singularChains M 1} (ht : t ∈ chainsWithin (⋃ j, σ j '' Icc 0 1) 1)
    (hYc : Continuous fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    {P : Set M} (hP : P.Finite) (hPe : P ⊆ e '' closedBall 0 1) (hPA : Disjoint P A)
    (hY0 : ∀ x, Y x = 0 → x ∈ P) (hdP : singularBoundary M 0 (s + t) ∈ chainsWithin P 0)
    (hstY : Ind Y (singularBoundary M 0 (s + t))) (hξ : ξ ∈ chainsWithin Aᶜ 1)
    (hξY : singularBoundary M 0 ξ = singularBoundary M 0 (s + t)) :
    gv = gY + f (cycleClass M 0 ⟨s + t - ξ,
      show singularBoundary M 0 (s + t - ξ) = 0 by rw [map_sub, hξY, sub_self]⟩) := by
  classical
  obtain ⟨c, hc, Φ, hΦ, hΦ', hΦ0, ⟨K₀, hK₀, hΦK⟩, hdisj, hseg, -⟩ :=
    exists_radial_isotopy_disjoint hel he hS hγ hA hAγ hP hPA hσ
  set φ := Φ 1
  set B := e '' closedBall 0 1
  set H := ⋃ j, σ j '' Icc (0 : ℝ) 1
  have hBH : Disjoint (φ '' A) (B ∪ H ∪ P) := hdisj
  -- a compact set that the thin neighbourhood avoids
  obtain ⟨r, hr, hrA⟩ : ∃ r > 1, Disjoint (φ '' A) (e '' closedBall 0 r) := by
    obtain ⟨d, hd, hsub⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
      ((hA.image φ.continuous).isClosed.isOpen_compl.preimage he.continuous)
      fun x hx h => Set.disjoint_left.1 hBH h (Or.inl (Or.inl (mem_image_of_mem e hx)))
    rw [cthickening_closedBall hd.le zero_le_one] at hsub
    exact ⟨d + 1, by linarith, Set.disjoint_left.2 fun _ hy ⟨x, hx, hxy⟩ => hsub hx (hxy ▸ hy)⟩
  obtain ⟨Kξ, hKξ, hKξA, hξK⟩ := exists_isCompact_mem_chainsWithin hξ
  let Q := (hP.preimage he.injective.injOn).toFinset
  have hQ : ∀ {x}, x ∈ Q ↔ e x ∈ P := fun {x} => (hP.preimage he.injective.injOn).mem_toFinset
  set D₁ := e '' closedBall 0 r ∪ H ∪ P
  set D₂ := P ∪ Kξ ∪ e '' ⋃ x ∈ Q, segment ℝ c x
  have hHc : IsCompact H := isCompact_iUnion fun j =>
    isCompact_Icc.image_of_continuousOn (hσ j).continuousOn
  have hD₁ : IsCompact D₁ := (((isCompact_closedBall _ _).image he.continuous).union hHc).union
    hP.isCompact
  have hD₂ : IsCompact D₂ := (hP.isCompact.union hKξ).union
    ((Q.finite_toSet.isCompact_biUnion (f := fun x => segment ℝ c x) fun x _ =>
      (segment_eq_image' ℝ c x) ▸ isCompact_Icc.image (by fun_prop)).image he.continuous)
  obtain ⟨A', J, hA', hA'D, hJ', hgv, hgY⟩ := hJ (φ.symm '' D₁ ∪ D₂)ᶜ
    ((hD₁.image φ.symm.continuous).union hD₂).isClosed.isOpen_compl fun x hx hmem => by
      rcases hmem with ⟨y, hy, rfl⟩ | (hP' | hK') | ⟨y, hy, rfl⟩
      · have h := mem_image_of_mem φ hx
        rw [φ.apply_symm_apply] at h
        rcases hy with (hy | hy) | hy
        · exact Set.disjoint_left.1 hrA h hy
        · exact Set.disjoint_left.1 hBH h (Or.inl (Or.inr hy))
        · exact Set.disjoint_left.1 hBH h (Or.inr hy)
      · exact Set.disjoint_left.1 hPA hP' hx
      · exact hKξA hK' hx
      · obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
        exact Set.disjoint_left.1 (hseg q (hQ.1 hq)).2.1 hx (mem_image_of_mem e hy)
  have hA'₁ : Disjoint (φ '' A') D₁ := Set.disjoint_left.2 fun _ ⟨x, hx, hxy⟩ hy =>
    hA'D hx (Or.inl ⟨_, hy, by rw [← hxy, φ.symm_apply_apply]⟩)
  have hA'₂ : ∀ {x}, x ∈ D₂ → x ∉ A' := fun {x} h hx => hA'D hx (Or.inr h)
  have hpre : ∀ {U : Set M}, Disjoint (φ '' A') U → Disjoint (φ.symm '' U) A' := fun {U} h => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ha
    exact Set.disjoint_left.1 h ⟨_, ha, φ.apply_symm_apply x⟩ hx
  have hfix : ∀ r x, Φ r x = x → (Φ r).symm x = x := fun r x h =>
    (congrArg (Φ r).symm h).symm.trans ((Φ r).symm_apply_apply x)
  have hback : IsIsotopicToIdIn (𝓡 3) univ φ.symm :=
    ⟨fun r => (Φ r).symm, hΦ', hΦ, fun x => hfix 0 x (hΦ0 x), rfl, K₀, hK₀, subset_univ _,
      fun r x hx => hfix r x (hΦK r x hx)⟩
  let q : C(M, M) := ⟨φ.symm, φ.symm.continuous⟩
  have hq : ∀ {U : Set M} {n : ℕ} {d : singularChains M n}, d ∈ chainsWithin U n →
      pushChain q n d ∈ chainsWithin (φ.symm '' U) n :=
    fun h => pushChain_mem_chainsWithin q (mapsTo_image _ _) h
  -- fields carried back
  have hadm : ∀ {Z : ∀ x : M, TangentSpace (𝓡 3) x} {η : singularChains M 1} {U : Set M},
      Continuous (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, Z x = 0 → x ∈ U) →
      η ∈ chainsWithin U 1 → Disjoint (φ '' A') U → Ind Z (singularBoundary M 0 η) →
      IsAdmissibleField A' Ind (pushforwardField φ.symm Z) (pushChain q 1 η) := by
    intro Z η U hZ hZ0 hη hU hb
    refine ⟨continuous_pushforwardField _ hZ, fun x hx h => ?_,
      chainsWithin_mono (subset_compl_iff_disjoint_right.2 (hpre hU)) (hq hη), ?_⟩
    · have h0 : Z (φ.symm.symm x) = 0 := by
        by_contra hne
        exact mfderiv_diffeomorph_ne_zero φ.symm _ hne h
      exact Set.disjoint_left.1 hU ⟨x, hx, rfl⟩ (hZ0 _ h0)
    · rw [← pushChain_singularBoundary]
      exact hJ'.indices_map _ hback _ hZ _ hb
  -- across the ball
  have hB₁ : B ⊆ D₁ := (image_mono (closedBall_subset_closedBall hr.le)).trans
    (subset_union_left.trans subset_union_left)
  have hadmX := hadm hXc hX0 hs (hA'₁.mono_right hB₁) hsX
  have hsymm : IsOpenEmbedding φ.symm := φ.symm.toHomeomorph.isOpenEmbedding
  have hball : IsPuncturedRegion (φ.symm '' (e '' ball 0 r)) (φ.symm '' B) :=
    ((isPuncturedRegion_ball (0 : E3) one_pos hr).image he).image hsymm
  have step1 : J v.toFun 0 = J (pushforwardField φ.symm X) (pushChain q 1 s) := by
    refine hJ'.eq_of_region hball (hpre (hA'₁.mono_right ((image_mono ball_subset_closedBall).trans
        (subset_union_left.trans subset_union_left))))
      ⟨v.continuous_toFun, fun x _ => v.ne_zero x, zero_mem _, by rw [map_zero]; exact hv⟩
      hadmX ?_ (by rw [sub_zero]; exact hq hs)
    have hvu := (huv.areHomotopicOn (φ.symm (e 0))).symm.mono (B := (φ.symm '' B)ᶜ)
      fun y hy h => hy (h ▸ mem_image_of_mem _ ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
    exact (hvu.trans ((areHomotopicOn_map hback u).mono (subset_univ _))).trans
      (hXu.symm.map φ.symm fun y hy hB => hy ⟨_, hB, φ.symm.apply_symm_apply y⟩)
  -- across the segments
  obtain ⟨κ', hκ', R, K, hRK, hdisR, hHK, hXY⟩ := hregions (φ '' A')
    (hA'.image φ.continuous).isClosed (hA'₁.mono_right (subset_union_right.trans subset_union_left))
  have hadmY := hadm hYc (U := D₁) (fun x h => Or.inr (hY0 x h))
    (add_mem (chainsWithin_mono hB₁ hs)
      (chainsWithin_mono (subset_union_right.trans subset_union_left) ht)) hA'₁ hstY
  have step2 : J (pushforwardField φ.symm X) (pushChain q 1 s) =
      J (pushforwardField φ.symm Y) (pushChain q 1 (s + t)) := by
    refine hJ'.eq_of_areHomotopicOn κ' (fun i => φ.symm '' R i) (fun i => φ.symm '' K i)
      (fun i => ⟨(hRK i).1.image hsymm, hpre (hRK i).2.symm⟩)
      (fun i j h => (disjoint_image_iff φ.symm.injective).2 (hdisR h)) _ _ _ _ hadmX hadmY ?_ ?_
    · rw [← image_iUnion]
      exact hXY.map φ.symm fun y hy hK => hy ⟨_, hK, φ.symm.apply_symm_apply y⟩
    · rw [← map_sub, add_sub_cancel_left, ← image_iUnion]
      exact hq (chainsWithin_mono hHK ht)
  -- along the tracks of the zeros
  have hA'O : IsOpen (e ⁻¹' A'ᶜ) := hA'.isClosed.isOpen_compl.preimage he.continuous
  have hQA : ∀ x ∈ Q, segment ℝ c x ⊆ e ⁻¹' A'ᶜ := fun x hx y hy =>
    hA'₂ (Or.inr ⟨y, mem_iUnion₂.2 ⟨x, hx, hy⟩, rfl⟩)
  obtain ⟨κ₃, hκ₃, R₃, K₃, hRK₃, hdis₃, htrack⟩ : ∃ (κ₃ : Type) (_ : Finite κ₃)
      (R₃ K₃ : κ₃ → Set M), (∀ i, IsPuncturedRegion (R₃ i) (K₃ i) ∧ Disjoint (R₃ i) A') ∧
      Pairwise (fun i j => Disjoint (R₃ i) (R₃ j)) ∧
      ∀ x ∈ P, ∀ r, (Φ r).symm x ∈ ⋃ i, K₃ i := by
    rcases P.eq_empty_or_nonempty with hP' | ⟨p, hp⟩
    · exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
        fun i => i.elim, fun x hx => absurd hx (by simp [hP'])⟩
    obtain ⟨p', -, rfl⟩ := hPe hp
    have hcA : e c ∈ A'ᶜ := hQA p' (hQ.2 hp) (left_mem_segment ℝ c p')
    obtain ⟨R', K', hR'K', hR'A, -, hK'seg⟩ :=
      exists_isPuncturedRegion_segments c Q hA'O hcA hQA
    refine ⟨Unit, inferInstance, fun _ => e '' R', fun _ => e '' K',
      fun _ => ⟨hR'K'.image he, Set.disjoint_left.2 fun _ ⟨y, hy, hye⟩ h => hR'A hy (hye ▸ h)⟩,
      fun i j h => absurd (Subsingleton.elim i j) h, fun x hx r => mem_iUnion.2 ⟨(), ?_⟩⟩
    obtain ⟨y, -, rfl⟩ := hPe hx
    obtain ⟨w, hw, hwy⟩ := (hseg y hx).2.2.2.2 r
    refine ⟨_, hK'seg y (hQ.2 hx) ?_, hwy.symm⟩
    rw [segment_eq_image']
    exact ⟨w, ⟨hw.1.le, hw.2⟩, rfl⟩
  let Hm : C(M × ℝ, M) := ⟨fun w => (Φ (projIcc 0 1 zero_le_one w.2)).symm w.1,
    hΦ'.continuous.comp
      (f := fun w : M × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one w.2 : ℝ), w.1))
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        continuous_fst)⟩
  let η₃ := -pushChain Hm 1 (prismChain M 1 0 (singularBoundary M 0 (s + t)))
  have hη₃ : η₃ ∈ chainsWithin (⋃ i, K₃ i) 1 := by
    refine neg_mem (pushChain_mem_chainsWithin Hm ?_ (prismChain_mem_chainsWithin 1 hdP))
    exact fun w hw => htrack _ hw.1 _
  have hcomp1 : Hm.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const _ 1)) = q :=
    ContinuousMap.ext fun x => by simp [Hm, q, φ]
  have hcomp0 : Hm.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const _ 0)) =
      ContinuousMap.id M :=
    ContinuousMap.ext fun x => by simpa [Hm, projIcc_of_le_left] using hfix 0 x (hΦ0 x)
  have hprism : singularBoundary M 1 (pushChain Hm 2 (prismChain M 1 1 (s + t))) =
      pushChain q 1 (s + t) + η₃ - (s + t) := by
    rw [← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
      ← pushChain_comp, ← pushChain_comp, hcomp1, hcomp0, pushChain_id]
    simp only [η₃]; abel
  have hηA : pushChain q 1 (s + t) + η₃ ∈ chainsWithin A'ᶜ 1 :=
    add_mem hadmY.2.2.1 (chainsWithin_mono (iUnion_subset fun i _ hy =>
      Set.disjoint_left.1 (hRK₃ i).2 ((hRK₃ i).1.2.2.2.1 hy)) hη₃)
  have hbη : singularBoundary M 0 (pushChain q 1 (s + t) + η₃) =
      singularBoundary M 0 (s + t) := by
    have := congrArg (singularBoundary M 0) hprism
    rw [singularBoundary_boundary, map_sub] at this
    exact sub_eq_zero.1 this.symm
  have hξA' : ξ ∈ chainsWithin A'ᶜ 1 :=
    chainsWithin_mono (fun x hx => hA'₂ (Or.inl (Or.inr hx))) hξK
  have hYA : IsAdmissibleField A' Ind Y ξ :=
    ⟨hYc, fun x hx h => hA'₂ (Or.inl (Or.inl (hY0 x h))) hx, hξA', by rwa [hξY]⟩
  have step3 : J (pushforwardField φ.symm Y) (pushChain q 1 (s + t)) =
      J Y (pushChain q 1 (s + t) + η₃) := by
    refine hJ'.eq_of_areHomotopicOn κ₃ R₃ K₃ hRK₃ hdis₃ _ _ _ _ hadmY
      ⟨hYc, hYA.2.1, hηA, by rwa [hbη]⟩ ?_ (by rw [add_sub_cancel_left]; exact hη₃)
    exact (areHomotopicOn_map_of_tracks (Φ := fun r => (Φ r).symm) hΦ' hΦ
        (fun x => hfix 0 x (hΦ0 x)) hYc
        fun x hx r _ => htrack x (hY0 x hx) r).symm
  have hz : pushChain q 1 (s + t) + η₃ - ξ ∈ singularCycles M 0 :=
    (map_sub _ _ _).trans (by rw [hbη, hξY, sub_self])
  have hclass : cycleClass M 0 ⟨_, hz⟩ = cycleClass M 0 ⟨s + t - ξ,
      show singularBoundary M 0 (s + t - ξ) = 0 by rw [map_sub, hξY, sub_self]⟩ := by
    rw [← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]
    exact ⟨_, hprism.trans (by simp only [AddSubgroup.coe_sub]; abel)⟩
  rw [← hgv, ← hgY, step1, step2, step3, ← hclass,
    ← hJ'.add_cycle Y ξ hYA ⟨_, hz⟩ (sub_mem hηA hξA'), add_sub_cancel]

end IsLocalFieldInvariant

end Canon

end
