/-
Fine covers of a closed manifold in few colours.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Coloured covers

A closed `n`-manifold has arbitrarily fine finite open covers in `n + 1` colours in which members
of one colour are disjoint.  A cubical grid in a Euclidean space containing the manifold, moved
generically, meets it only in points with at most `n` integral coordinates; the member belonging
to a face of the grid consists of the points nearer to that face than to every other face of the
same dimension.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The points attached to the face of the unit grid with fixed coordinates `S` and integers `r`:
the coordinates in `S` are nearer to their integers than the others are to any integer. -/
def gridStar {N : ℕ} (S : Finset (Fin N)) (r : Fin N → ℤ) : Set (Fin N → ℝ) :=
  {y | (∀ i ∈ S, |y i - r i| < 1 / 2) ∧
    (∀ j ∉ S, (r j : ℝ) < y j ∧ y j < r j + 1) ∧
    ∀ i ∈ S, ∀ j ∉ S, |y i - r i| < y j - r j ∧ |y i - r i| < r j + 1 - y j}

variable {N : ℕ}

/-- The star of a face is open. -/
theorem isOpen_gridStar (S : Finset (Fin N)) (r : Fin N → ℤ) : IsOpen (gridStar S r) := by
  simp only [gridStar, Set.ofPred_and, Set.ofPred_forall]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- A point of the star of a face is within one of its integer point. -/
theorem abs_sub_lt_one_of_mem_gridStar {S : Finset (Fin N)} {r : Fin N → ℤ} {y : Fin N → ℝ}
    (hy : y ∈ gridStar S r) (i : Fin N) : |y i - r i| < 1 := by
  by_cases hi : i ∈ S
  · linarith [hy.1 i hi]
  · obtain ⟨h1, h2⟩ := hy.2.1 i hi
    rw [abs_lt]
    constructor <;> linarith

/-- The stars of two faces of one dimension meet only if the faces are equal. -/
theorem eq_of_mem_gridStar {S S' : Finset (Fin N)} {r r' : Fin N → ℤ} {y : Fin N → ℝ}
    (hcard : S.card = S'.card) (h : y ∈ gridStar S r) (h' : y ∈ gridStar S' r') :
    S = S' ∧ r = r' := by
  have hnear : ∀ (t : ℝ) (a b : ℤ), (b : ℝ) < t → t < b + 1 →
      min (t - b) (b + 1 - t) ≤ |t - a| := by
    intro t a b h1 h2
    rcases le_or_gt a b with hab | hab
    · have : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.2 hab
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))
  have hS : S = S' := by
    by_contra hne
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ S, a ∉ S' := Finset.not_subset.1 fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ S', b ∉ S := Finset.not_subset.1 fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    have h1 := h.2.2 a ha b hb'
    have h2 := h'.2.2 b hb a ha'
    have h3 := hnear (y b) (r' b) (r b) (h.2.1 b hb').1 (h.2.1 b hb').2
    have h4 := hnear (y a) (r a) (r' a) (h'.2.1 a ha').1 (h'.2.1 a ha').2
    linarith [lt_min h1.1 h1.2, lt_min h2.1 h2.2]
  subst hS
  refine ⟨rfl, funext fun i => ?_⟩
  by_cases hi : i ∈ S
  · have h1 := h.1 i hi
    have h2 := h'.1 i hi
    rw [abs_lt] at h1 h2
    have : |((r i : ℝ) - r' i)| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at this
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
  · obtain ⟨h1, h2⟩ := h.2.1 i hi
    obtain ⟨h3, h4⟩ := h'.2.1 i hi
    have : |((r i : ℝ) - r' i)| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at this
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)

open Classical in
/-- Every point lies in the star of the face of its integral coordinates. -/
theorem mem_gridStar_floor (y : Fin N → ℝ) :
    y ∈ gridStar (Finset.univ.filter fun i => (⌊y i⌋ : ℝ) = y i) fun i => ⌊y i⌋ := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun i hi j hj => ?_⟩
  · have := (Finset.mem_filter.1 hi).2
    rw [this, sub_self, abs_zero]
    norm_num
  all_goals
    have hne : (⌊y j⌋ : ℝ) ≠ y j := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hlt := lt_of_le_of_ne (Int.floor_le (y j)) hne
    have hlt' := Int.lt_floor_add_one (y j)
  · exact ⟨hlt, hlt'⟩
  · beta_reduce
    rw [(Finset.mem_filter.1 hi).2, sub_self, abs_zero]
    constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

omit [IsManifold I ∞ M] in
/-- A generic translate of the grid meets a compact manifold only in points with at most as many
integral coordinates as the dimension. -/
theorem exists_generic_shift [IsManifold I 1 M] {f : M → Fin N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, Fin N → ℝ) 1 f) :
    ∃ a : Fin N → ℝ, ∀ x, ∀ S : Finset (Fin N),
      (∀ i ∈ S, ∃ z : ℤ, f x i + a i = z) → S.card ≤ finrank ℝ E := by
  classical
  have : SigmaCompactSpace M := inferInstance
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let J := {S : Finset (Fin N) // finrank ℝ E < S.card}
  let good : (S : J) × (↥(S.1) → ℤ) → Set (Fin N → ℝ) := fun p =>
    {a | ∀ x, (fun i : p.1.1 => (p.2 i : ℝ) - f x i) ≠ fun i : p.1.1 => a i}
  have hgood : ∀ p, IsOpen (good p) ∧ Dense (good p) := by
    rintro ⟨⟨S, hS⟩, z⟩
    set g : M → (S → ℝ) := fun x i => (z i : ℝ) - f x i
    set π : (Fin N → ℝ) →L[ℝ] (S → ℝ) :=
      ContinuousLinearMap.pi fun i : S => ContinuousLinearMap.proj (i : Fin N)
    have hgd : ContMDiff I 𝓘(ℝ, S → ℝ) 1 g := by
      refine (ContDiff.contMDiff (f := fun y : Fin N → ℝ => fun i : S => (z i : ℝ) - y i)
        (by fun_prop)).comp hf
    have he : good ⟨⟨S, hS⟩, z⟩ = π ⁻¹' (g '' univ)ᶜ := by
      ext a
      simp [good, g, π, funext_iff]
    rw [he]
    have hπ : Function.Surjective π := fun b =>
      ⟨fun i => if h : i ∈ S then b ⟨i, h⟩ else 0, funext fun i => by simp [π]⟩
    refine ⟨(isCompact_univ.image hgd.continuous).isClosed.isOpen_compl.preimage π.continuous, ?_⟩
    exact (dense_compl_image_of_contMDiffOn isOpen_univ hgd.contMDiffOn
      (by rw [Module.finrank_pi, Fintype.card_coe]; exact hS)).preimage (π.isOpenMap hπ)
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (fun p => (hgood p).1) fun p => (hgood p).2).nonempty
  refine ⟨a, fun x S hS => le_of_not_gt fun hlt => ?_⟩
  choose z hz using hS
  refine Set.mem_iInter.1 ha ⟨⟨S, hlt⟩, fun i => z i i.2⟩ x (funext fun i => ?_)
  have := hz i i.2
  simp only at this ⊢
  linarith

/-- **Coloured covers.**  A closed manifold has, inside every open cover, a finite open cover in
one colour more than its dimension, with members of one colour disjoint, and a smooth partition
of unity subordinate to it. -/
theorem exists_coloured_cover [T2Space M] [I.Boundaryless] {κ : Type*} (U : κ → Set M)
    (hU : ∀ k, IsOpen (U k)) (hcov : ⋃ k, U k = univ) :
    ∃ (m : ℕ) (col : Fin m → Fin (finrank ℝ E + 1)) (O : Fin m → Set M) (ρ : Fin m → M → ℝ),
      (∀ i, IsOpen (O i)) ∧ (⋃ i, O i) = univ ∧ (∀ i, ∃ k, O i ⊆ U k) ∧
      (∀ i j, i ≠ j → col i = col j → Disjoint (O i) (O j)) ∧
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (ρ i)) ∧ (∀ i, tsupport (ρ i) ⊆ O i) ∧
      (∀ i x, 0 ≤ ρ i x) ∧ ∀ x, ∑ i, ρ i x = 1 := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
      Set.ext fun x => (hM.false x).elim, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun x => (hM.false x).elim⟩
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  set f : M → Fin N → ℝ := fun x => EuclideanSpace.equiv (Fin N) ℝ (e x)
  have hf : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ f :=
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap.contMDiff.comp he
  have hfe : Topology.IsClosedEmbedding f :=
    (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.isClosedEmbedding.comp hemb
  -- sets open in the ambient space
  have hopen : ∀ k, ∃ V : Set (Fin N → ℝ), IsOpen V ∧ f ⁻¹' V = U k := fun k =>
    hfe.isInducing.isOpen_iff.1 (hU k)
  choose V hV hVU using hopen
  have hVcov : range f ⊆ ⋃ k, V k := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ k, U k)
    exact Set.mem_iUnion.2 ⟨k, by rw [← hVU k] at hk; exact hk⟩
  obtain ⟨δ, hδ, hleb⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_range hfe.continuous) hV hVcov
  -- the scale and the shift of the grid
  set g : M → Fin N → ℝ := fun x => (3 / δ) • f x
  have hg : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ g :=
    (ContDiff.contMDiff (contDiff_id.const_smul (3 / δ))).comp hf
  obtain ⟨a, ha⟩ := exists_generic_shift (hg.of_le (by exact_mod_cast le_top))
  -- the members
  let T := {S : Finset (Fin N) // S.card ≤ finrank ℝ E} × (Fin N → ℤ)
  let O : T → Set M := fun t => (fun x => g x + a) ⁻¹' gridStar t.1.1 t.2
  have hOopen : ∀ t, IsOpen (O t) := fun t =>
    (isOpen_gridStar _ _).preimage (hg.continuous.add continuous_const)
  have hOcov : (univ : Set M) ⊆ ⋃ t, O t := fun x _ => by
    refine Set.mem_iUnion.2 ⟨⟨⟨Finset.univ.filter fun i => (⌊(g x + a) i⌋ : ℝ) = (g x + a) i,
      ha x _ fun i hi => ⟨⌊(g x + a) i⌋, (Finset.mem_filter.1 hi).2.symm⟩⟩,
      fun i => ⌊(g x + a) i⌋⟩, mem_gridStar_floor (g x + a)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hOopen hOcov
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : Fin s.card => O (s.equivFin.symm i)) (fun i => hOopen _) fun x hx => by
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hs hx)
      exact Set.mem_iUnion.2 ⟨s.equivFin ⟨t, ht⟩, by simpa using hxt⟩
  refine ⟨s.card, fun i => ⟨(s.equivFin.symm i : T).1.1.card,
      Nat.lt_succ_of_le (s.equivFin.symm i : T).1.2⟩,
    fun i => O (s.equivFin.symm i), fun i x => ρ i x, fun i => hOopen _,
    eq_univ_of_forall fun x => ?_, fun i => ?_, fun i j hij hcol => ?_, fun i => (ρ i).contMDiff,
    hρ, fun i x => ρ.nonneg i x, fun x => ?_⟩
  · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hs (mem_univ x))
    exact Set.mem_iUnion.2 ⟨s.equivFin ⟨t, ht⟩, by simpa using hxt⟩
  · rcases (O (s.equivFin.symm i)).eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
    · obtain ⟨k, -⟩ := Set.mem_iUnion.1 (hcov.symm ▸ mem_univ (hM.some) : hM.some ∈ ⋃ k, U k)
      exact ⟨k, by beta_reduce; rw [hE]; exact empty_subset _⟩
    obtain ⟨k, hk⟩ := hleb (f x₀) (mem_range_self _)
    refine ⟨k, fun x hx => ?_⟩
    rw [← hVU k]
    refine hk (mem_ball_iff_norm.2 ((pi_norm_lt_iff hδ).2 fun c => ?_))
    have h1 := abs_sub_lt_one_of_mem_gridStar hx c
    have h2 := abs_sub_lt_one_of_mem_gridStar hx₀ c
    rw [abs_lt] at h1 h2
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    have hlt : |3 / δ * (f x c - f x₀ c)| < 3 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) hδ), div_mul_eq_mul_div, div_lt_iff₀ hδ] at hlt
    constructor <;> nlinarith [abs_nonneg (f x c - f x₀ c), le_abs_self (f x c - f x₀ c),
      neg_abs_le (f x c - f x₀ c)]
  · refine Set.disjoint_left.2 fun x hxi hxj => hij ?_
    obtain ⟨h1, h2⟩ := eq_of_mem_gridStar (congrArg Fin.val hcol) hxi hxj
    exact s.equivFin.symm.injective (Subtype.ext (Prod.ext (Subtype.ext h1) h2))
  · rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)

end Manifold
