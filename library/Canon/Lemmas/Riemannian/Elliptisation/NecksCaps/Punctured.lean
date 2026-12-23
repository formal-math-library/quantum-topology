/-
Pieces modelled on a closed space less finitely many coordinate balls.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Cap
import Canon.Lemmas.Topology.PathAvoidBall
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Punctured models

A piece of model `Q` is a subset parametrised by `Q` less the open unit balls of finitely many
charts with disjoint closed unit balls; its ends are the images of the unit spheres.  A cap is a
piece with one end.

* `NecksCaps.IsPuncturedAt.union_ball`: a ball glued to a piece along one end fills it in.
* `NecksCaps.IsPuncturedAt.nonempty_homeomorph`: a piece without ends is a copy of its model.
* `NecksCaps.IsPuncturedAt.exists_collar`: an end has a collar in the piece which misses the other
  ends.
* `NecksCaps.IsPuncturedAt.isPreconnected_sdiff`: a piece less one of its ends is connected.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

variable {Q X : Type*} [TopologicalSpace Q] [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F]

variable (Q F) in
/-- The set `K` is the image of an embedding of `Q` less the open unit balls of finitely many
charts with disjoint closed unit balls, and `ends` is the set of the images of their unit
spheres. -/
def IsPuncturedAt (K : Set X) (ends : Set (Set X)) : Prop :=
  ∃ (n : ℕ) (i : Fin n → F → Q) (f : (⋂ j, (i j '' ball 0 1)ᶜ : Set Q) → X),
    (∀ j, IsOpenEmbedding (i j)) ∧
    Pairwise (fun a b => Disjoint (i a '' closedBall 0 1) (i b '' closedBall 0 1)) ∧
    IsEmbedding f ∧ range f = K ∧
    ends = range fun j => f '' {q | (q : Q) ∈ i j '' sphere 0 1}

/-- The unit sphere of each chart of a piece lies in its domain. -/
theorem sphere_subset_iInter_compl_ball {n : ℕ} {i : Fin n → F → Q}
    (hi : ∀ j, IsOpenEmbedding (i j))
    (hd : Pairwise fun a b => Disjoint (i a '' closedBall 0 1) (i b '' closedBall 0 1)) (a : Fin n) :
    i a '' sphere 0 1 ⊆ ⋂ j, (i j '' ball 0 1)ᶜ := by
  rintro _ ⟨v, hv, rfl⟩
  refine mem_iInter.2 fun j ⟨w, hw, hwv⟩ => ?_
  by_cases hja : j = a
  · subst hja
    rw [(hi j).injective hwv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
    exact lt_irrefl _ hw
  · exact disjoint_left.1 (hd hja) ⟨w, ball_subset_closedBall hw, rfl⟩
      ⟨v, sphere_subset_closedBall hv, hwv.symm⟩

variable {K L A B : Set X} {E : Set (Set X)}

/-- The ends of a piece lie in it. -/
theorem IsPuncturedAt.end_subset (h : IsPuncturedAt Q F K E) (hA : A ∈ E) : A ⊆ K := by
  obtain ⟨n, i, f, -, -, -, rfl, rfl⟩ := h
  obtain ⟨a, rfl⟩ := hA
  exact image_subset_range _ _

/-- The ends of a piece are pairwise disjoint. -/
theorem IsPuncturedAt.pairwise_disjoint (h : IsPuncturedAt Q F K E) :
    E.Pairwise Disjoint := by
  obtain ⟨n, i, f, -, hd, hf, rfl, rfl⟩ := h
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  have hne : a ≠ b := fun e => hab (e ▸ rfl)
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  rw [hf.injective hqp] at hq
  exact disjoint_left.1 (hd hne) (image_mono sphere_subset_closedBall hp)
    (image_mono sphere_subset_closedBall hq)

/-- Ends of pieces are not empty. -/
theorem IsPuncturedAt.end_nonempty [Nonempty (sphere (0 : F) 1)] (h : IsPuncturedAt Q F K E)
    (hA : A ∈ E) : A.Nonempty := by
  obtain ⟨n, i, f, hi, hd, -, -, rfl⟩ := h
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨v⟩ := ‹Nonempty (sphere (0 : F) 1)›
  exact ⟨_, ⟨i a v, sphere_subset_iInter_compl_ball hi hd a ⟨v, v.2, rfl⟩⟩, ⟨v, v.2, rfl⟩, rfl⟩

/-- A cap is a piece with one end. -/
theorem IsPuncturedWith.isPuncturedAt (h : IsPuncturedWith Q F K A) :
    IsPuncturedAt Q F K {A} := by
  obtain ⟨i, f, hi, hf, rfl, rfl⟩ := h
  have hset : (⋂ _j : Fin 1, (i '' ball 0 1)ᶜ : Set Q) = (i '' ball 0 1)ᶜ := iInter_const _
  let e := Homeomorph.setCongr hset
  refine ⟨1, fun _ => i, f ∘ e, fun _ => hi,
    fun a b hab => absurd (Subsingleton.elim a b) hab, hf.comp e.isEmbedding,
    e.surjective.range_comp f, ?_⟩
  rw [range_const, image_comp]
  refine congrArg (fun s => ({f '' s} : Set (Set X))) ?_
  ext q
  exact ⟨fun hq => ⟨⟨q, hset.symm.subset q.2⟩, hq, rfl⟩, fun ⟨p, hp, hpq⟩ => hpq ▸ hp⟩

/-- A piece with one end is a cap. -/
theorem IsPuncturedAt.isPuncturedWith [Nonempty (sphere (0 : F) 1)]
    (h : IsPuncturedAt Q F K {A}) : IsPuncturedWith Q F K A := by
  have hne := h.end_nonempty (mem_singleton A)
  obtain ⟨n, i, f, hi, hd, hf, rfl, hA⟩ := h
  obtain ⟨a, ha⟩ : A ∈ range fun j => f '' {q | (q : Q) ∈ i j '' sphere 0 1} :=
    hA.subset (mem_singleton A)
  have huniq : ∀ j, j = a := fun j => by
    by_contra hja
    have hj : f '' {q | (q : Q) ∈ i j '' sphere 0 1} = A := hA.symm.subset (mem_range_self j)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, hpx⟩ := ha.symm.subset hx
    obtain ⟨q, hq, hqx⟩ := hj.symm.subset hx
    rw [hf.injective (hqx.trans hpx.symm)] at hq
    exact disjoint_left.1 (hd hja) (image_mono sphere_subset_closedBall hq)
      (image_mono sphere_subset_closedBall hp)
  have hset : ((i a '' ball 0 1)ᶜ : Set Q) = ⋂ j, (i j '' ball 0 1)ᶜ := by
    refine subset_antisymm (subset_iInter fun j => ?_) (iInter_subset _ a)
    rw [huniq j]
  let e := Homeomorph.setCongr hset
  refine ⟨i a, f ∘ e, hi a, hf.comp e.isEmbedding, e.surjective.range_comp f, ?_⟩
  rw [image_comp, ← ha]
  refine congrArg (f '' ·) ?_
  ext q
  exact ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ hp, fun hq => ⟨⟨q, hset.symm.subset q.2⟩, hq, rfl⟩⟩

/-- A piece is compact. -/
theorem IsPuncturedAt.isCompact [CompactSpace Q] (h : IsPuncturedAt Q F K E) : IsCompact K := by
  obtain ⟨n, i, f, hi, -, hf, rfl, -⟩ := h
  have : CompactSpace (⋂ j, (i j '' ball 0 1)ᶜ : Set Q) := isCompact_iff_compactSpace.1
    (isClosed_iInter fun j => ((hi j).isOpenMap _ isOpen_ball).isClosed_compl).isCompact
  exact isCompact_range hf.continuous

/-- A piece without ends which fills the space is a copy of the model. -/
theorem IsPuncturedAt.nonempty_homeomorph (h : IsPuncturedAt Q F K ∅) (hK : K = univ) :
    Nonempty (Q ≃ₜ X) := by
  obtain ⟨n, i, f, -, -, hf, hfK, hE⟩ := h
  have : IsEmpty (Fin n) := ⟨fun j => (hE.symm.subset (mem_range_self j) : _)⟩
  exact ⟨(Homeomorph.Set.univ Q).symm.trans ((Homeomorph.setCongr
    (iInter_of_empty fun j => ((i j '' ball 0 1)ᶜ : Set Q)).symm).trans (hf.toHomeomorph.trans
      ((Homeomorph.setCongr (hfK.trans hK)).trans (Homeomorph.Set.univ X))))⟩

variable [CompactSpace Q] [T2Space Q] [T2Space X] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A ball glued to a piece along one of its ends fills that end in. -/
theorem IsPuncturedAt.union_ball [Nonempty (sphere (0 : F) 1)] (h₁ : IsPuncturedAt Q F K E) (hA : A ∈ E)
    (h₂ : IsBallWith F L A) (hKL : K ∩ L = A) : IsPuncturedAt Q F (K ∪ L) (E \ {A}) := by
  obtain ⟨n, i, f, hi, hd, hf, rfl, rfl⟩ := h₁
  obtain ⟨b, hb, rfl, hbA⟩ := h₂
  obtain ⟨a, ha⟩ := hA
  obtain _ | n := n
  · exact a.elim0
  have : ProperSpace F := FiniteDimensional.proper_real F
  let W : Set Q := ⋂ j, (i j '' ball 0 1)ᶜ
  set P : Set Q := i a '' closedBall 0 1
  have hS := sphere_subset_iInter_compl_ball hi hd
  let fs : sphere (0 : F) 1 → X := fun θ => f ⟨i a θ, hS a ⟨θ, θ.2, rfl⟩⟩
  let bs : sphere (0 : F) 1 → X := fun θ => b ⟨θ, sphere_subset_closedBall θ.2⟩
  have hfs : IsEmbedding fs := hf.comp (((hi a).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
    W fun θ => hS a ⟨θ, θ.2, rfl⟩)
  have hbs : IsEmbedding bs := hb.comp (IsEmbedding.inclusion sphere_subset_closedBall)
  have hrange : range fs = range bs := by
    rw [hbA, ← ha]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨θ, rfl⟩; exact ⟨_, ⟨θ, θ.2, rfl⟩, rfl⟩
    · rintro _ ⟨⟨q, hq⟩, ⟨v, hv, hvq⟩, rfl⟩
      exact ⟨⟨v, hv⟩, congrArg f (Subtype.ext hvq)⟩
  let η : sphere (0 : F) 1 ≃ₜ sphere (0 : F) 1 :=
    hfs.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans hbs.toHomeomorph.symm)
  have hη : ∀ θ, bs (η θ) = fs θ := fun θ =>
    congrArg Subtype.val (hbs.toHomeomorph.apply_symm_apply _)
  let ePhi : closedBall (0 : F) 1 ≃ₜ P := (hi a).isEmbedding.homeomorphImage (closedBall 0 1)
  let gP : P → X := fun z => b (Homeomorph.radialExtensionClosedBall η (ePhi.symm z))
  have hgP : IsEmbedding gP :=
    hb.comp ((Homeomorph.radialExtensionClosedBall η).isEmbedding.comp ePhi.symm.isEmbedding)
  have hat : ∀ (θ : sphere (0 : F) 1) (h : i a θ ∈ P), gP ⟨i a θ, h⟩ = fs θ := fun θ h => by
    rw [← hη]
    refine congrArg b (Subtype.ext ?_)
    rw [Homeomorph.coe_radialExtensionClosedBall,
      show ePhi.symm ⟨i a θ, h⟩ = ⟨θ, sphere_subset_closedBall θ.2⟩ from
        ePhi.symm_apply_eq.2 (Subtype.ext rfl)]
    exact Homeomorph.radialExtension_of_mem_sphere η θ
  have hWc : IsCompact W :=
    (isClosed_iInter fun j => ((hi j).isOpenMap _ isOpen_ball).isClosed_compl).isCompact
  have hWP : ∀ q ∈ W, q ∈ P → ∃ θ : sphere (0 : F) 1, q = i a θ := by
    rintro q hq ⟨x, hx, rfl⟩
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx)
      (not_lt.1 fun h => mem_iInter.1 hq a ⟨x, mem_ball_zero_iff.2 h, rfl⟩))⟩, rfl⟩
  obtain ⟨k, hk, hkr, hkf, -⟩ := exists_isEmbedding_glue hWc
    ((isCompact_closedBall _ _).image (hi a).continuous) hf hgP
    (fun q h h' => by
      obtain ⟨θ, rfl⟩ := hWP q h h'
      exact (hat θ h').symm)
    fun w z hwz => by
      have hm : f w ∈ A := hKL.le ⟨mem_range_self _, ⟨_, hwz.symm⟩⟩
      rw [← ha] at hm
      obtain ⟨q, ⟨v, hv, hvq⟩, hfq⟩ := hm
      rw [← hf.injective hfq]
      exact ⟨v, sphere_subset_closedBall hv, hvq⟩
  have hset : (⋂ j, (i (a.succAbove j) '' ball 0 1)ᶜ : Set Q) = W ∪ P := by
    ext q
    simp only [mem_iInter, mem_compl_iff]
    constructor
    · intro hq
      by_cases hqa : q ∈ i a '' ball 0 1
      · exact Or.inr (image_mono ball_subset_closedBall hqa)
      · refine Or.inl (mem_iInter.2 fun j => ?_)
        rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨j, rfl⟩
        exacts [hqa, hq j]
    · rintro (hq | hq) j hj
      · exact mem_iInter.1 hq _ hj
      · exact disjoint_left.1 (hd (Fin.succAbove_ne a j).symm) hq
          (image_mono ball_subset_closedBall hj)
  have hgr : range gP = range b :=
    ((Homeomorph.radialExtensionClosedBall η).surjective.comp ePhi.symm.surjective).range_comp b
  let k' : (⋂ j, (i (a.succAbove j) '' ball 0 1)ᶜ : Set Q) → X := k ∘ Homeomorph.setCongr hset
  have himg : ∀ j, k' '' {q | (q : Q) ∈ i (a.succAbove j) '' sphere 0 1} =
      f '' {q | (q : Q) ∈ i (a.succAbove j) '' sphere 0 1} := fun j => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq⟩, hqs, rfl⟩
      exact ⟨⟨q, hS _ hqs⟩, hqs, (hkf ⟨q, hS _ hqs⟩).symm⟩
    · rintro _ ⟨⟨q, hq⟩, hqs, rfl⟩
      exact ⟨⟨q, hset.symm.subset (Or.inl hq)⟩, hqs, hkf ⟨q, hq⟩⟩
  refine ⟨n, fun j => i (a.succAbove j), k', fun j => hi _,
    fun p q hpq => hd fun e => hpq (Fin.succAbove_right_injective e),
    hk.comp (Homeomorph.setCongr hset).isEmbedding, ?_, ?_⟩
  · rw [(Homeomorph.setCongr hset).surjective.range_comp, hkr, hgr]
  · simp only [himg]
    ext Z
    constructor
    · rintro ⟨⟨j, rfl⟩, hZ⟩
      rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨j, rfl⟩
      exacts [absurd ha hZ, ⟨j, rfl⟩]
    · rintro ⟨j, rfl⟩
      refine ⟨mem_range_self _, fun e => ?_⟩
      obtain ⟨v⟩ := ‹Nonempty (sphere (0 : F) 1)›
      obtain ⟨q, hq, hqv⟩ := (e.trans ha.symm).subset
        ⟨⟨i _ v, hS _ ⟨v, v.2, rfl⟩⟩, ⟨v, v.2, rfl⟩, rfl⟩
      rw [hf.injective hqv] at hq
      exact disjoint_left.1 (hd (Fin.succAbove_ne a j).symm)
        (image_mono sphere_subset_closedBall hq) ⟨v, sphere_subset_closedBall v.2, rfl⟩

omit [CompactSpace Q] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [T2Space X] in
/-- One of finitely many disjoint closed balls stays disjoint from the others when slightly
enlarged. -/
theorem exists_enlarged_ball [ProperSpace F] [NormedSpace ℝ F] {n : ℕ} {i : Fin n → F → Q}
    (hi : ∀ j, IsOpenEmbedding (i j))
    (hd : Pairwise fun a b => Disjoint (i a '' closedBall 0 1) (i b '' closedBall 0 1)) (a : Fin n) :
    ∃ R : ℝ, 1 < R ∧ ∀ j ≠ a, Disjoint (i a '' closedBall 0 R) (i j '' closedBall 0 1) := by
  have hC : IsClosed (⋃ j ∈ {j | j ≠ a}, i j '' closedBall 0 1) :=
    (Set.toFinite _).isClosed_biUnion fun j _ =>
      ((isCompact_closedBall _ _).image (hi j).continuous).isClosed
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : F) 1).exists_cthickening_subset_open
    (hC.isOpen_compl.preimage (hi a).continuous) fun v hv hv' => by
      obtain ⟨j, hj, hvj⟩ := mem_iUnion₂.1 hv'
      exact disjoint_left.1 (hd hj) hvj ⟨v, hv, rfl⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  refine ⟨δ + 1, by linarith, fun j hj => disjoint_left.2 ?_⟩
  rintro _ ⟨v, hv, rfl⟩ hvj
  exact hsub hv (mem_iUnion₂.2 ⟨j, hj, hvj⟩)

omit [CompactSpace Q] [T2Space X] in
/-- An end of a piece has a collar in it which misses the other ends. -/
theorem IsPuncturedAt.exists_collar (h : IsPuncturedAt Q F K E) (hA : A ∈ E) :
    ∃ C B, IsProductBetween (sphere (0 : F) 1) C A B ∧ C ⊆ K ∧
      ∀ Z ∈ E, Z ≠ A → Disjoint C Z := by
  obtain ⟨n, i, f, hi, hd, hf, rfl, rfl⟩ := h
  obtain ⟨a, rfl⟩ := hA
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨R, hR, hRd⟩ := exists_enlarged_ball hi hd a
  have hn : ∀ q : sphere (0 : F) 1 × Icc (0 : ℝ) 1,
      ‖(1 + (q.2 : ℝ) * (R - 1)) • (q.1 : F)‖ = 1 + (q.2 : ℝ) * (R - 1) := fun q => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (by nlinarith [q.2.2.1])]
  have hmem : ∀ q : sphere (0 : F) 1 × Icc (0 : ℝ) 1,
      i a ((1 + (q.2 : ℝ) * (R - 1)) • (q.1 : F)) ∈ i a '' closedBall 0 R := fun q =>
    ⟨_, mem_closedBall_zero_iff.2 (by rw [hn]; nlinarith [q.2.2.2]), rfl⟩
  let σ : sphere (0 : F) 1 × Icc (0 : ℝ) 1 → (⋂ j, (i j '' ball 0 1)ᶜ : Set Q) := fun q =>
    ⟨i a ((1 + (q.2 : ℝ) * (R - 1)) • (q.1 : F)), mem_iInter.2 fun j ⟨w, hw, hwq⟩ => by
      by_cases hja : j = a
      · subst hja
        rw [(hi j).injective hwq, mem_ball_zero_iff, hn] at hw
        nlinarith [q.2.2.1]
      · exact disjoint_left.1 (hRd j hja) (hmem q) ⟨w, ball_subset_closedBall hw, hwq⟩⟩
  have hσ : Continuous σ := ((hi a).continuous.comp (by fun_prop)).subtype_mk _
  have hσi : Function.Injective σ := fun p q h => by
    have h' := (hi a).injective (congrArg Subtype.val h)
    have hnn := congrArg norm h'
    simp only [hn] at hnn
    have h2 : (p.2 : ℝ) = q.2 := by nlinarith
    simp only [h2] at h'
    exact Prod.ext (Subtype.ext (smul_right_injective F
      (show 1 + (q.2 : ℝ) * (R - 1) ≠ 0 by nlinarith [q.2.2.1]) h')) (Subtype.ext h2)
  refine ⟨range (f ∘ σ), _, ⟨f ∘ σ, hf.comp (hσ.isClosedEmbedding hσi).isEmbedding, rfl, ?_, rfl⟩,
    range_comp_subset_range _ _, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨θ, rfl⟩
      exact ⟨_, ⟨θ, θ.2, by show i a θ = i a ((1 + (0 : ℝ) * (R - 1)) • (θ : F)); simp⟩, rfl⟩
    · rintro _ ⟨q, ⟨v, hv, hvq⟩, rfl⟩
      refine ⟨⟨v, hv⟩, congrArg f (Subtype.ext ?_)⟩
      show i a ((1 + (0 : ℝ) * (R - 1)) • v) = q
      simpa using hvq
  · rintro _ ⟨j, rfl⟩ hja
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨p, hp, hpq⟩
    rw [hf.injective hpq] at hp
    exact disjoint_left.1 (hRd j fun e => hja (e ▸ rfl)) (hmem q)
      (image_mono sphere_subset_closedBall hp)

omit [CompactSpace Q] [T2Space X] in
/-- Finitely many disjoint closed coordinate balls do not separate. -/
theorem isPreconnected_iInter_compl_closedBall [PreconnectedSpace Q]
    (hF : 1 < Module.rank ℝ F) {n : ℕ} {i : Fin n → F → Q} (hi : ∀ j, IsOpenEmbedding (i j))
    (hd : Pairwise fun a b => Disjoint (i a '' closedBall 0 1) (i b '' closedBall 0 1)) :
    IsPreconnected (⋂ j, (i j '' closedBall 0 1)ᶜ) := by
  classical
  have : ProperSpace F := FiniteDimensional.proper_real F
  suffices key : ∀ s : Finset (Fin n), IsPreconnected (⋂ j ∈ s, (i j '' closedBall 0 1)ᶜ) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert a s has ih =>
    rw [Finset.set_biInter_insert]
    set U : Set Q := ⋂ j ∈ s, (i j '' closedBall 0 1)ᶜ
    obtain ⟨R, hR, hRd⟩ := exists_enlarged_ball hi hd a
    have hball : i a '' closedBall 0 R ⊆ U := fun q hq => mem_iInter₂.2 fun j hj =>
      disjoint_left.1 (hRd j fun e => has (e ▸ hj)) hq
    have hc : IsClosed (i a '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image (hi a).continuous).isClosed
    set T : Set Q := (fun p : F × ℝ => i a (p.2 • p.1)) '' (sphere 0 1 ×ˢ Ioo 1 R)
    have hT : IsPreconnected T :=
      ((isPreconnected_sphere hF 0 1).prod isPreconnected_Ioo).image _
        ((hi a).continuous.comp (by fun_prop)).continuousOn
    have hVT : i a '' ball 0 R \ i a '' closedBall 0 1 ⊆ T := by
      rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      have h1 : 1 < ‖x‖ := not_le.1 fun h => hx' ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨mem_sphere_zero_iff_norm.2 ?_, h1, mem_ball_zero_iff.1 hx⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      · exact congrArg (i a) (by
          show ‖x‖ • ‖x‖⁻¹ • x = x
          rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul])
    have hTU : T ⊆ (i a '' closedBall 0 1)ᶜ ∩ U := by
      rintro _ ⟨⟨v, t⟩, ⟨hv, ht₁, ht₂⟩, rfl⟩
      have hn : ‖t • v‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_of_nonneg (by linarith)]
      refine ⟨fun ⟨w, hw, hwv⟩ => ?_,
        hball ⟨_, mem_closedBall_zero_iff.2 (hn.le.trans ht₂.le), rfl⟩⟩
      rw [(hi a).injective hwv, mem_closedBall_zero_iff, hn] at hw
      linarith
    rintro u v hu hv huv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
    by_contra hne
    wlog hTu : T ⊆ u generalizing u v x y
    · refine this v u hv hu (by rwa [union_comm]) y hy hyv x hx hxu
        (by rwa [inter_comm v u]) ?_
      refine (isPreconnected_iff_subset_of_disjoint.1 hT u v hu hv (hTU.trans huv)
        ?_).resolve_left hTu
      exact eq_empty_of_forall_notMem fun z hz => hne ⟨z, hTU hz.1, hz.2⟩
    obtain ⟨z, hzU, hzu', hzv, hzc⟩ := ih (u ∪ i a '' ball 0 R) (v ∩ (i a '' closedBall 0 1)ᶜ)
      (hu.union ((hi a).isOpenMap _ isOpen_ball)) (hv.inter hc.isOpen_compl)
      (fun z hz => by
        by_cases hzb : z ∈ i a '' closedBall 0 1
        · exact Or.inl (Or.inr (image_mono (closedBall_subset_ball hR) hzb))
        · exact (huv ⟨hzb, hz⟩).imp Or.inl fun h => ⟨h, hzb⟩)
      ⟨x, hx.2, Or.inl hxu⟩ ⟨y, hy.2, hyv, hy.1⟩
    refine hne ⟨z, ⟨hzc, hzU⟩, ?_, hzv⟩
    exact hzu'.elim id fun h => hTu (hVT ⟨h, hzc⟩)

omit [CompactSpace Q] [T2Space X] in
/-- A piece less one of its ends is connected. -/
theorem IsPuncturedAt.isPreconnected_sdiff [PreconnectedSpace Q] (hF : 1 < Module.rank ℝ F)
    (h : IsPuncturedAt Q F K E) (hA : A ∈ E) : IsPreconnected (K \ A) := by
  obtain ⟨n, i, f, hi, hd, hf, rfl, rfl⟩ := h
  obtain ⟨a, rfl⟩ := hA
  have : ProperSpace F := FiniteDimensional.proper_real F
  let W : Set Q := ⋂ j, (i j '' ball 0 1)ᶜ
  set W₀ : Set Q := ⋂ j, (i j '' closedBall 0 1)ᶜ
  have h₀ : W₀ ⊆ W \ i a '' sphere 0 1 := fun q hq =>
    ⟨mem_iInter.2 fun j hj => mem_iInter.1 hq j (image_mono ball_subset_closedBall hj),
      fun hs => mem_iInter.1 hq a (image_mono sphere_subset_closedBall hs)⟩
  have hcl : W ⊆ closure W₀ := fun q hq => by
    by_cases hq₀ : q ∈ W₀
    · exact subset_closure hq₀
    · obtain ⟨j, hj⟩ : ∃ j, q ∈ i j '' closedBall 0 1 := by simpa [W₀] using hq₀
      obtain ⟨v, hv, rfl⟩ := hj
      have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun h => mem_iInter.1 hq j ⟨v, mem_ball_zero_iff.2 h, rfl⟩)
      obtain ⟨R, hR, hRd⟩ := exists_enlarged_ball hi hd j
      refine mem_closure_of_tendsto (b := 𝓝[>] (1 : ℝ)) (f := fun t : ℝ => i j (t • v))
        (((hi j).continuous.comp (by fun_prop)).continuousWithinAt.tendsto.trans (by simp)) ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      have hn : ‖t • v‖ = t := by
        rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      refine mem_iInter.2 fun l ⟨w, hw, hwt⟩ => ?_
      by_cases hlj : l = j
      · subst hlj
        rw [(hi l).injective hwt, mem_closedBall_zero_iff, hn] at hw
        linarith [ht.1]
      · exact disjoint_left.1 (hRd l hlj) ⟨_, mem_closedBall_zero_iff.2 (hn.le.trans ht.2.le), rfl⟩
          ⟨w, hw, hwt⟩
  have hW : IsPreconnected (W \ i a '' sphere 0 1) :=
    (isPreconnected_iInter_compl_closedBall hF hi hd).subset_closure h₀ (sdiff_subset.trans hcl)
  have himg : (range f) \ f '' {q : W | (q : Q) ∈ i a '' sphere 0 1} =
      f '' {q : W | (q : Q) ∈ W \ i a '' sphere 0 1} := by
    rw [← image_univ, ← Set.image_sdiff hf.injective]
    refine congrArg (f '' ·) ?_
    ext q
    exact ⟨fun hq => ⟨q.2, hq.2⟩, fun hq => ⟨trivial, hq.2⟩⟩
  show IsPreconnected (range f \ f '' {q : W | (q : Q) ∈ i a '' sphere 0 1})
  rw [himg]
  refine IsPreconnected.image ?_ f hf.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert hW using 1
  exact subset_antisymm (by rintro _ ⟨q, hq, rfl⟩; exact hq) fun q hq => ⟨⟨q, hq.1⟩, hq, rfl⟩

/-- A cap and a ball with one rim make the model of the cap. -/
theorem IsPuncturedWith.nonempty_homeomorph_of_ball [Nonempty (sphere (0 : F) 1)]
    (h₁ : IsPuncturedWith Q F K A) (h₂ : IsBallWith F L A) (hu : K ∪ L = univ)
    (hi : K ∩ L = A) : Nonempty (Q ≃ₜ X) :=
  (sdiff_self ▸ h₁.isPuncturedAt.union_ball (mem_singleton A) h₂ hi :
    IsPuncturedAt Q F (K ∪ L) ∅).nonempty_homeomorph hu

omit [CompactSpace Q] [T2Space X] in
/-- A cap contains a product region at its rim. -/
theorem IsPuncturedWith.exists_collar (h : IsPuncturedWith Q F K A) :
    ∃ C B, IsProductBetween (sphere (0 : F) 1) C A B ∧ C ⊆ K := by
  obtain ⟨C, B, hC, hCK, -⟩ := h.isPuncturedAt.exists_collar (mem_singleton A)
  exact ⟨C, B, hC, hCK⟩

end NecksCaps

end
