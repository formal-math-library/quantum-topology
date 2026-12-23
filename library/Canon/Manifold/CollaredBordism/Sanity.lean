/-
Tests for collared bordisms.
-/
import Canon.Manifold.CollaredBordism
import Canon.Manifold.BordismMorse.Sanity
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfLine

/-!
# Tests for `Manifold.IsCollaredBordism`

General properties.  A smooth open embedding of `Y × J` is injective and continuous on `Y × J`
and sends the sets open in `Y × J` to open sets; for empty `Y` every map is one; changing the
sign of the parameter carries one to one.  In a collared bordism the image of each collar is a
neighbourhood of its end, the zero level of each collar is its end and lies in the boundary, and
a collared bordism read backwards is a collared bordism.

The interval `[0, 1]`, from its end point `0` to its end point `1`, is a collared bordism with
the collars `t ↦ t` on `[0, 1)` and `t ↦ 1 + t` on `(-1, 0]`.  Non-examples on the interval: a
constant map in place of either collar; the embedding `t ↦ 1 - t` of `[0, 1)`, which is a collar
of the wrong end; `t ↦ 1/4 + t/2`, whose image is not open; `t ↦ t²`, whose inverse is not
smooth, so that the interval with it as the collar of `0` is not a collared bordism; `t ↦ √t`,
which is not smooth at `0`.  Non-examples that fail as bordisms, whatever the collars: the
interval with only its end point `0` marked (the ends do not make up the boundary), two points
on the two end points together with a third point on the end point `1` (the ends overlap), and
two points on the end point `0` (an end that is not embedded).  However the interval is made a
collared bordism, its ends have two points in all.  In every collared bordism the boundary is
the disjoint union of the zero levels of the two collars.

An oriented bordism with collars in the sense of `BordismB` is a collared bordism, so the
cylinder over a closed oriented manifold of any dimension is one.

The collars of a collared bordism are injective on `Y₀ × [0, 1)` and on `Y₁ × (-1, 0]`, and
being a collared bordism only depends on the restrictions of the collars to these sets.
-/

namespace Manifold

namespace CollaredBordismSanity

open scoped Manifold ContDiff
open Set Topology

section General

variable {m n : ℕ} [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₀]
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]
  {θ₀ : Y₀ → X} {θ₁ : Y₁ → X} {c₀ : Y₀ × ℝ → X} {c₁ : Y₁ × ℝ → X} {c : Y × ℝ → X} {J : Set ℝ}

/-- Property. A smooth open embedding of `Y × J` is injective on `Y × J`. -/
theorem injOn_of_isCollarEmbedding (h : IsCollarEmbedding m n c J) :
    InjOn c (univ ×ˢ J) := by
  intro p hp q hq hpq
  obtain ⟨g, -, hg⟩ := h.2.2 ⟨p.1⟩
  rw [← hg p hp, ← hg q hq, hpq]

/-- Property. A smooth open embedding of `Y × J` is continuous on `Y × J`. -/
theorem continuousOn_of_isCollarEmbedding (h : IsCollarEmbedding m n c J) :
    ContinuousOn c (univ ×ˢ J) :=
  h.2.1.continuousOn

/-- Property. A smooth open embedding of `Y × J` sends the sets that are open in `Y × J` to
open sets of `X`. -/
theorem isOpen_image_of_isCollarEmbedding (h : IsCollarEmbedding m n c J) {U : Set (Y × ℝ)}
    (hU : IsOpen U) : IsOpen (c '' (U ∩ univ ×ˢ J)) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hempty : c '' (U ∩ univ ×ˢ J) = ∅ := by
      rw [image_eq_empty]
      ext p
      exact iff_of_false (fun _ => hY.false p.1) (notMem_empty p)
    rw [hempty]
    exact isOpen_empty
  obtain ⟨hopen, -, hinv⟩ := h
  obtain ⟨g, hgs, hg⟩ := hinv hY
  have hpre : c '' (U ∩ univ ×ˢ J) = c '' (univ ×ˢ J) ∩ g ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨p, ⟨hpU, hpJ⟩, rfl⟩
      exact ⟨⟨p, hpJ, rfl⟩, by rw [mem_preimage, hg p hpJ]; exact hpU⟩
    · rintro ⟨⟨p, hpJ, rfl⟩, hz⟩
      rw [mem_preimage, hg p hpJ] at hz
      exact ⟨p, ⟨hz, hpJ⟩, rfl⟩
  rw [hpre]
  exact hgs.continuousOn.isOpen_inter_preimage hopen hU

/-- Property. For an empty manifold `Y` every map on `Y × ℝ` is a smooth open embedding of
`Y × J`: it is the empty map. -/
theorem isCollarEmbedding_of_isEmpty [IsEmpty Y] : IsCollarEmbedding m n c J := by
  have hempty : (univ : Set Y) ×ˢ J = ∅ := by
    ext p
    exact iff_of_false (fun _ => IsEmpty.false p.1) (notMem_empty p)
  refine ⟨?_, ?_, fun hY => absurd hY (not_nonempty_iff.2 inferInstance)⟩
  · rw [hempty, image_empty]
    exact isOpen_empty
  · rw [hempty]
    exact contMDiffOn_empty

/-- Property. The image of the incoming collar is a neighbourhood of every point of the
incoming end, and the image of the outgoing collar is a neighbourhood of every point of the
outgoing end. -/
theorem image_mem_nhds (h : IsCollaredBordism m n θ₀ θ₁ c₀ c₁) :
    (∀ x, c₀ '' (univ ×ˢ Ico 0 1) ∈ 𝓝 (θ₀ x)) ∧ ∀ y, c₁ '' (univ ×ˢ Ioc (-1) 0) ∈ 𝓝 (θ₁ y) := by
  obtain ⟨-, h₀, h₀', h₁, h₁'⟩ := h
  refine ⟨fun x => h₀.1.mem_nhds ⟨(x, 0), ⟨mem_univ _, by norm_num⟩, h₀' x⟩,
    fun y => h₁.1.mem_nhds ⟨(y, 0), ⟨mem_univ _, by norm_num⟩, h₁' y⟩⟩

/-- Property. The zero level of the incoming collar is the incoming end, and the zero level of
the outgoing collar is the outgoing end. -/
theorem image_zero (h : IsCollaredBordism m n θ₀ θ₁ c₀ c₁) :
    (c₀ '' (univ ×ˢ {0}) = range θ₀) ∧ c₁ '' (univ ×ˢ {0}) = range θ₁ := by
  obtain ⟨-, -, h₀', -, h₁'⟩ := h
  constructor
  · ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨x, (h₀' x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, h₀' x⟩
  · ext z
    constructor
    · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨y, (h₁' y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, h₁' y⟩

/-- Property. The zero level of each collar lies in the boundary of the bordism. -/
theorem mem_boundary (h : IsCollaredBordism m n θ₀ θ₁ c₀ c₁) :
    (∀ x, c₀ (x, 0) ∈ (𝓡∂ n).boundary X) ∧ ∀ y, c₁ (y, 0) ∈ (𝓡∂ n).boundary X := by
  obtain ⟨⟨-, -, -, -, -, -, -, hb⟩, -, h₀', -, h₁'⟩ := h
  rw [hb]
  exact ⟨fun x => Or.inl ⟨x, (h₀' x).symm⟩, fun y => Or.inr ⟨y, (h₁' y).symm⟩⟩

/-- Property. The boundary of a collared bordism is the union of the zero levels of its two
collars, and these two levels are disjoint. -/
theorem boundary_eq_union_image_zero (h : IsCollaredBordism m n θ₀ θ₁ c₀ c₁) :
    (𝓡∂ n).boundary X = c₀ '' (univ ×ˢ {0}) ∪ c₁ '' (univ ×ˢ {0}) ∧
      Disjoint (c₀ '' (univ ×ˢ {0})) (c₁ '' (univ ×ˢ {0})) := by
  obtain ⟨e₀, e₁⟩ := image_zero h
  obtain ⟨-, -, -, -, -, -, hd, hb⟩ := h.1
  rw [e₀, e₁]
  exact ⟨hb, hd⟩

/-- Property. Changing the sign of the real parameter carries a smooth open embedding of
`Y × J` to a smooth open embedding of `Y × J'`, where `J'` consists of the negatives of the
points of `J`. -/
theorem isCollarEmbedding_neg (h : IsCollarEmbedding m n c J) {J' : Set ℝ}
    (hJ : ∀ t, t ∈ J' ↔ -t ∈ J) :
    IsCollarEmbedding m n (fun p : Y × ℝ => c (p.1, -p.2)) J' := by
  obtain ⟨hopen, hc, hinv⟩ := h
  have hν : ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Y × ℝ => (p.1, -p.2)) := contMDiff_fst.prodMk contMDiff_snd.neg
  have himage : (fun p : Y × ℝ => c (p.1, -p.2)) '' (univ ×ˢ J') = c '' (univ ×ˢ J) := by
    ext z
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1, -p.2), ⟨mem_univ _, (hJ _).1 hp⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1, -p.2), ⟨mem_univ _, (hJ _).2 (by rw [neg_neg]; exact hp)⟩, by simp⟩
  refine ⟨himage ▸ hopen, hc.comp hν.contMDiffOn fun p hp => ⟨mem_univ _, (hJ _).1 hp.2⟩,
    fun hY => ?_⟩
  obtain ⟨g, hgs, hg⟩ := hinv hY
  refine ⟨fun z => ((g z).1, -(g z).2), ?_, fun p hp => ?_⟩
  · rw [himage]
    exact hν.comp_contMDiffOn hgs
  · have := hg (p.1, -p.2) ⟨mem_univ _, (hJ _).1 hp.2⟩
    simp only [this, neg_neg]

/-- Property. A collared bordism read backwards is a collared bordism: the two ends and the
two collars are exchanged, and the parameters of the collars change sign. -/
theorem isCollaredBordism_symm (h : IsCollaredBordism m n θ₀ θ₁ c₀ c₁) :
    IsCollaredBordism m n θ₁ θ₀ (fun p : Y₁ × ℝ => c₁ (p.1, -p.2))
      (fun p : Y₀ × ℝ => c₀ (p.1, -p.2)) := by
  obtain ⟨hB, h₀, h₀', h₁, h₁'⟩ := h
  refine ⟨BordismMorseSanity.isBordism_symm hB, isCollarEmbedding_neg h₁ fun t => ?_,
    fun y => by simp only [neg_zero]; exact h₁' y, isCollarEmbedding_neg h₀ fun t => ?_,
    fun x => by simp only [neg_zero]; exact h₀' x⟩
  · simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end General

section Interval

/-- Let `φ` be a smooth real function with a smooth left inverse `ψ` on a set `J`.  If `φ` maps
`J` into `[0, 1]`, onto a set that is open in `[0, 1]`, then `(x, t) ↦ φ t` is a smooth open
embedding of `pt × J` into the interval. -/
theorem isCollarEmbedding_projIcc_comp {φ ψ : ℝ → ℝ} {J : Set ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hJ : ∀ t ∈ J, φ t ∈ Icc (0 : ℝ) 1) (hinv : ∀ t ∈ J, ψ (φ t) = t)
    (hopen : IsOpen {z : Icc (0 : ℝ) 1 | (z : ℝ) ∈ φ '' J}) :
    IsCollarEmbedding 0 1
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (φ p.2)) J := by
  have hval : ∀ t ∈ J, (projIcc (0 : ℝ) 1 zero_le_one (φ t) : ℝ) = φ t := fun t ht => by
    rw [projIcc_of_mem _ (hJ t ht)]
  have himage : (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (φ p.2)) ''
      (univ ×ˢ J) = {z : Icc (0 : ℝ) 1 | (z : ℝ) ∈ φ '' J} := by
    ext z
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨p.2, hp, (hval _ hp).symm⟩
    · rintro ⟨t, ht, hz⟩
      exact ⟨(0, t), ⟨mem_univ _, ht⟩, Subtype.ext ((hval t ht).trans hz)⟩
  refine ⟨himage ▸ hopen, ?_, fun _ => ⟨fun z => (0, ψ z), ?_, fun p hp => ?_⟩⟩
  · exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp
      (hφ.contMDiff.comp contMDiff_snd).contMDiffOn fun p hp => hJ p.2 hp.2
  · exact (contMDiff_const.prodMk (hψ.contMDiff.comp contMDiff_subtypeVal_Icc)).contMDiffOn
  · refine Prod.ext (Subsingleton.elim _ _) ?_
    change ψ (projIcc (0 : ℝ) 1 zero_le_one (φ p.2) : ℝ) = p.2
    rw [hval _ hp.2, hinv _ hp.2]

/-- Example. The interval `[0, 1]`, read as a bordism from its end point `0` to its end point
`1`, is a collared bordism with the collars `t ↦ t` of `0`, for `t` in `[0, 1)`, and
`t ↦ 1 + t` of `1`, for `t` in `(-1, 0]`. -/
theorem isCollaredBordism_Icc :
    IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2)
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 + p.2)) := by
  refine ⟨BordismMorseSanity.isBordism_Icc,
    isCollarEmbedding_projIcc_comp (φ := fun t => t) (ψ := fun t => t) contDiff_id contDiff_id
      (fun t ht => ⟨ht.1, ht.2.le⟩) (fun _ _ => rfl) ?_,
    fun _ => projIcc_left _,
    isCollarEmbedding_projIcc_comp (φ := fun t => 1 + t) (ψ := fun s => s - 1)
      (contDiff_const.add contDiff_id) (contDiff_id.sub contDiff_const)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t _ => by ring) ?_,
    fun _ => ?_⟩
  · have hset : {z : Icc (0 : ℝ) 1 | (z : ℝ) ∈ (fun t : ℝ => t) '' Ico 0 1} =
        {z : Icc (0 : ℝ) 1 | (z : ℝ) < 1} := by
      ext z
      simp only [image_id', mem_ofPred_eq, mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨z.2.1, h⟩⟩
    rw [hset]
    exact isOpen_lt continuous_subtype_val continuous_const
  · have hset : {z : Icc (0 : ℝ) 1 | (z : ℝ) ∈ (fun t : ℝ => 1 + t) '' Ioc (-1) 0} =
        {z : Icc (0 : ℝ) 1 | 0 < (z : ℝ)} := by
      ext z
      simp only [mem_ofPred_eq, mem_image, mem_Ioc]
      constructor
      · rintro ⟨t, ⟨h1, -⟩, hz⟩
        linarith
      · intro h
        exact ⟨(z : ℝ) - 1, ⟨by linarith, by linarith [z.2.2]⟩, by ring⟩
    rw [hset]
    exact isOpen_lt continuous_const continuous_subtype_val
  · change projIcc (0 : ℝ) 1 zero_le_one (1 + 0) = ⊤
    rw [add_zero]
    exact projIcc_right _

/-- Non-example. A constant map is not a collar of the end point `0` of the interval: it is
not injective. -/
theorem not_isCollaredBordism_const_left :
    ¬ IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) × ℝ => (⊥ : Icc (0 : ℝ) 1))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 + p.2)) :=
  fun h => by
    have hinj := injOn_of_isCollarEmbedding h.2.1
    have h0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ (univ : Set _) ×ˢ Ico (0 : ℝ) 1 :=
      ⟨mem_univ _, by norm_num⟩
    have h1 : ((0 : EuclideanSpace ℝ (Fin 0)), (1 / 2 : ℝ)) ∈ (univ : Set _) ×ˢ Ico (0 : ℝ) 1 :=
      ⟨mem_univ _, by norm_num⟩
    have := congrArg Prod.snd (hinj h0 h1 rfl)
    norm_num at this

/-- Non-example. A constant map is not a collar of the end point `1` of the interval. -/
theorem not_isCollaredBordism_const_right :
    ¬ IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2)
      (fun _ : EuclideanSpace ℝ (Fin 0) × ℝ => (⊤ : Icc (0 : ℝ) 1)) :=
  fun h => by
    have hinj := injOn_of_isCollarEmbedding h.2.2.2.1
    have h0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ (univ : Set _) ×ˢ Ioc (-1 : ℝ) 0 :=
      ⟨mem_univ _, by norm_num⟩
    have h1 : ((0 : EuclideanSpace ℝ (Fin 0)), (-1 / 2 : ℝ)) ∈
        (univ : Set _) ×ˢ Ioc (-1 : ℝ) 0 := ⟨mem_univ _, by norm_num⟩
    have := congrArg Prod.snd (hinj h0 h1 rfl)
    norm_num at this

/-- Example. The map `t ↦ 1 - t`, for `t` in `[0, 1)`, is a smooth open embedding into the
interval, onto `(0, 1]`. -/
theorem isCollarEmbedding_one_sub :
    IsCollarEmbedding 0 1
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 - p.2))
      (Ico 0 1) := by
  refine isCollarEmbedding_projIcc_comp (φ := fun t => 1 - t) (ψ := fun s => 1 - s)
    (contDiff_const.sub contDiff_id) (contDiff_const.sub contDiff_id)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun t _ => by ring) ?_
  have hset : {z : Icc (0 : ℝ) 1 | (z : ℝ) ∈ (fun t : ℝ => 1 - t) '' Ico 0 1} =
      {z : Icc (0 : ℝ) 1 | 0 < (z : ℝ)} := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_Ico]
    constructor
    · rintro ⟨t, ⟨-, h1⟩, hz⟩
      linarith
    · intro h
      exact ⟨1 - (z : ℝ), ⟨by linarith [z.2.2], by linarith⟩, by ring⟩
  rw [hset]
  exact isOpen_lt continuous_const continuous_subtype_val

/-- Non-example. The smooth open embedding `t ↦ 1 - t` of `[0, 1)` is not a collar of the end
point `0` of the interval: its zero level is the other end point. -/
theorem not_isCollaredBordism_one_sub :
    ¬ IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 - p.2))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 + p.2)) :=
  fun h => by
    have h0 := congrArg Subtype.val (h.2.2.1 0)
    change (projIcc (0 : ℝ) 1 zero_le_one (1 - 0) : ℝ) = 0 at h0
    rw [sub_zero, projIcc_right] at h0
    exact one_ne_zero h0

/-- Non-example. The map `t ↦ 1/4 + t/2`, for `t` in `[0, 1)`, is smooth with a smooth inverse,
but it is not a smooth open embedding into the interval: its image `[1/4, 3/4)` is not open. -/
theorem not_isCollarEmbedding_quarter :
    ¬ IsCollarEmbedding 0 1
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + p.2 / 2))
      (Ico 0 1) := fun h => by
  have hpre := h.1.preimage (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hmem : (1 / 4 : ℝ) ∈ projIcc (0 : ℝ) 1 zero_le_one ⁻¹'
      ((fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + p.2 / 2)) ''
        (univ ×ˢ Ico 0 1)) :=
    ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, by norm_num⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre _ hmem
  have hs : 1 / 4 - min (ε / 2) (1 / 8) ∈ Metric.ball (1 / 4 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : min (ε / 2) (1 / 8) ≤ ε / 2 := min_le_left _ _
    have h2 : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
    constructor <;> linarith
  obtain ⟨p, ⟨-, hp⟩, hps⟩ := hball hs
  have h1 : min (ε / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  have h2 : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
  have e1 : (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + p.2 / 2) : ℝ) = 1 / 4 + p.2 / 2 := by
    rw [projIcc_of_mem zero_le_one ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  have e2 : (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 - min (ε / 2) (1 / 8)) : ℝ) =
      1 / 4 - min (ε / 2) (1 / 8) := by
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
  have hval : (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + p.2 / 2) : ℝ) =
      (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 - min (ε / 2) (1 / 8)) : ℝ) :=
    congrArg Subtype.val hps
  rw [e1, e2] at hval
  linarith [hp.1]

/-- Non-example. The map `t ↦ t²`, for `t` in `[0, 1)`, is smooth and injective with the open
image `[0, 1)`, but it is not a smooth open embedding into the interval: no inverse of it is
smooth at the end point `0`, where its derivative vanishes. -/
theorem not_isCollarEmbedding_sq :
    ¬ IsCollarEmbedding 0 1
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (p.2 ^ 2))
      (Ico 0 1) := fun h => by
  obtain ⟨hopen, -, hinv⟩ := h
  obtain ⟨g, hgs, hg⟩ := hinv ⟨0⟩
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (p.2 ^ 2)) ''
        (univ ×ˢ Ico 0 1) := by
    refine ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩
    change projIcc (0 : ℝ) 1 zero_le_one ((0 : ℝ) ^ 2) = ⊥
    rw [zero_pow two_ne_zero]
    exact projIcc_left _
  have hgat : ContMDiffAt (𝓡∂ 1) ((𝓡 0).prod 𝓘(ℝ, ℝ)) ∞ g (⊥ : Icc (0 : ℝ) 1) :=
    (hgs _ hbot).contMDiffAt (hopen.mem_nhds hbot)
  have hG : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (g (projIcc (0 : ℝ) 1 zero_le_one s)).2) (Icc 0 1)
      ((⊥ : Icc (0 : ℝ) 1) : ℝ) :=
    (contMDiffWithinAt_comp_projIcc_iff.2 hgat).snd
  have hbot0 : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 0 := rfl
  rw [hbot0] at hG
  have hd := ((contMDiffWithinAt_iff_contDiffWithinAt.1 hG).differentiableWithinAt
    (by simp)).hasDerivWithinAt
  have hsq : HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ 1) (Icc 0 1) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => t ^ 2) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht =>
    ⟨by positivity, by nlinarith [ht.1, ht.2]⟩
  have hcomp := HasDerivWithinAt.scomp (0 : ℝ) (by rw [zero_pow two_ne_zero]; exact hd) hsq hmaps
  have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Icc (0 : ℝ) 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt
  have hev : (fun t : ℝ => t) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0]
      ((fun s : ℝ => (g (projIcc (0 : ℝ) 1 zero_le_one s)).2) ∘ fun t : ℝ => t ^ 2) := by
    have hmem : Iio (1 : ℝ) ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht1 ht
    have := hg (0, t) ⟨mem_univ _, ht.1, ht1⟩
    exact (congrArg Prod.snd this).symm
  have hid' := hid.congr_of_eventuallyEq hev.symm (hev.self_of_nhdsWithin ⟨le_rfl, zero_le_one⟩).symm
  have := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hid' hcomp
  simp at this

/-- Non-example. With the map `t ↦ t²` in place of the collar of the end point `0`, the interval
is not a collared bordism, although the map is smooth and injective on `[0, 1)`, starts at the
end point `0` and has the open image `[0, 1)`: it is not a smooth open embedding, as it has no
smooth inverse. -/
theorem not_isCollaredBordism_sq :
    ¬ IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (p.2 ^ 2))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 + p.2)) :=
  fun h => not_isCollarEmbedding_sq h.2.1

/-- Non-example. With the map `t ↦ √t` in place of the collar of the end point `0`, the interval
is not a collared bordism, although the map is injective on `[0, 1)`, starts at the end point
`0`, has the open image `[0, 1)` and has the smooth inverse `s ↦ s²`: it is not smooth at `0`. -/
theorem not_isCollaredBordism_sqrt :
    ¬ IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sqrt p.2))
      (fun p : EuclideanSpace ℝ (Fin 0) × ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 + p.2)) :=
  fun h => by
    obtain ⟨-, ⟨-, hc, -⟩, -⟩ := h
    have hι : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 0).prod 𝓘(ℝ, ℝ)) ∞
        (fun t : ℝ => ((0 : EuclideanSpace ℝ (Fin 0)), t)) := contMDiff_const.prodMk contMDiff_id
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => (projIcc (0 : ℝ) 1 zero_le_one (Real.sqrt t) : ℝ)) (Ico 0 1) :=
      contMDiff_subtypeVal_Icc.comp_contMDiffOn
        (hc.comp hι.contMDiffOn fun t ht => ⟨mem_univ _, ht⟩)
    have hd := ((contMDiffOn_iff_contDiffOn.1 h1 0 ⟨le_rfl, zero_lt_one⟩).differentiableWithinAt
      (by simp)).hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ 1) (Ico 0 1) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => t ^ 2) (Ico (0 : ℝ) 1) (Ico (0 : ℝ) 1) := fun t ht =>
      ⟨by positivity, by nlinarith [ht.1, ht.2]⟩
    have hcomp := HasDerivWithinAt.scomp (0 : ℝ) (by rw [zero_pow two_ne_zero]; exact hd) hsq
      hmaps
    have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Ico (0 : ℝ) 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt
    have hev : ∀ t ∈ Ico (0 : ℝ) 1,
        ((fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one (Real.sqrt s) : ℝ)) ∘ fun t : ℝ => t ^ 2) t =
          t := fun t ht => by
      change (projIcc (0 : ℝ) 1 zero_le_one (Real.sqrt (t ^ 2)) : ℝ) = t
      rw [Real.sqrt_sq ht.1, projIcc_of_mem zero_le_one ⟨ht.1, ht.2.le⟩]
    have hid' := hid.congr hev (hev 0 ⟨le_rfl, zero_lt_one⟩)
    have := (uniqueDiffOn_Ico (0 : ℝ) 1 0 ⟨le_rfl, zero_lt_one⟩).eq_deriv _ hid' hcomp
    simp at this

/-- Value. However the interval `[0, 1]` is made a collared bordism, its two ends have two
points in all: one point at each end of the interval, or two points at one end of the bordism
and none at the other. -/
theorem card_add_card_eq_two {Y₀ Y₁ : Type*} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y₁]
    {θ₀ : Y₀ → Icc (0 : ℝ) 1} {θ₁ : Y₁ → Icc (0 : ℝ) 1} {c₀ : Y₀ × ℝ → Icc (0 : ℝ) 1}
    {c₁ : Y₁ × ℝ → Icc (0 : ℝ) 1} (h : IsCollaredBordism 0 1 θ₀ θ₁ c₀ c₁) :
    Nat.card Y₀ + Nat.card Y₁ = 2 :=
  BordismMorseSanity.card_add_card_eq_two h.1

/-- Non-example. The interval with only its end point `0` marked is not a collared bordism
from a point to the empty manifold, whatever the collars: the end point `1` is a boundary point
outside the two ends.  The collar `t ↦ t` of the end point `0` and the empty collar satisfy all
the conditions on the collars. -/
theorem not_isCollaredBordism_empty_right (c₀ : EuclideanSpace ℝ (Fin 0) × ℝ → Icc (0 : ℝ) 1)
    (c₁ : Empty × ℝ → Icc (0 : ℝ) 1) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
    ¬ IsCollaredBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun e : Empty => (e.elim : Icc (0 : ℝ) 1)) c₀ c₁ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  intro h
  have hcard := card_add_card_eq_two h
  rw [Nat.card_unique, Nat.card_of_isEmpty] at hcard
  omega

/-- Non-example. Two points sent to the two end points of the interval and a point sent to the
end point `1` do not make the interval a collared bordism, whatever the collars: the two maps
are injective and their ranges make up the boundary, but the end point `1` lies in both
ends. -/
theorem not_isCollaredBordism_overlap (c₀ : Fin 2 × ℝ → Icc (0 : ℝ) 1)
    (c₁ : EuclideanSpace ℝ (Fin 0) × ℝ → Icc (0 : ℝ) 1) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin 2) := ChartedSpace.ofDiscreteTopology
    ¬ IsCollaredBordism 0 1 (fun i : Fin 2 => if i = 0 then (⊥ : Icc (0 : ℝ) 1) else ⊤)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1)) c₀ c₁ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin 2) := ChartedSpace.ofDiscreteTopology
  intro h
  have hcard := card_add_card_eq_two h
  rw [Nat.card_fin, Nat.card_unique] at hcard
  omega

/-- Non-example. Two points sent to the end point `0` of the interval and a point sent to the
end point `1` do not make the interval a collared bordism, whatever the collars: the two
ranges are disjoint and make up the boundary, but the first map is not injective. -/
theorem not_isCollaredBordism_collapse (c₀ : Fin 2 × ℝ → Icc (0 : ℝ) 1)
    (c₁ : EuclideanSpace ℝ (Fin 0) × ℝ → Icc (0 : ℝ) 1) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin 2) := ChartedSpace.ofDiscreteTopology
    ¬ IsCollaredBordism 0 1 (fun _ : Fin 2 => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1)) c₀ c₁ :=
  fun h => BordismMorseSanity.not_isBordism_collapse h.1

end Interval

section Collared

variable {m : ℕ}

/-- A collar in the sense of `BordismB`, an injective local diffeomorphism `k` of `[0, ∞) × P`
into a manifold with boundary, restricts to a smooth open embedding of `P × [0, 1)` in the
sense of this file. -/
theorem isCollarEmbedding_of_isLocalDiffeomorph {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) Z] {k : EuclideanHalfSpace 1 × P → Z}
    (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ k)
    (hinj : Function.Injective k) :
    IsCollarEmbedding m (m + 1) (fun p : P × ℝ => k (halfLineMk p.2, p.1)) (Ico 0 1) := by
  have himage : (fun p : P × ℝ => k (halfLineMk p.2, p.1)) '' (univ ×ˢ Ico 0 1) =
      k '' {q | halfLineCoord q.1 < 1} := by
    ext z
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      refine ⟨(halfLineMk p.2, p.1), ?_, rfl⟩
      change halfLineCoord (halfLineMk p.2) < 1
      rw [halfLineCoord_mk_of_nonneg hp.1]
      exact hp.2
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(q.2, halfLineCoord q.1), ⟨mem_univ _, halfLineCoord_nonneg _, hq⟩, ?_⟩
      change k (halfLineMk (halfLineCoord q.1), q.2) = k q
      rw [halfLineMk_coord]
  have hσ : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun p : P × ℝ => (halfLineMk p.2, p.1)) (univ ×ˢ Ico 0 1) := by
    refine ContMDiffOn.prodMk (contMDiffOn_iff_halfLineCoord_comp.2 ?_) contMDiffOn_fst
    exact contMDiffOn_snd.congr fun p hp => halfLineCoord_mk_of_nonneg hp.2.1
  refine ⟨?_, hk.contMDiff.comp_contMDiffOn hσ, fun hP => ?_⟩
  · rw [himage]
    exact hk.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  · have hτ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : EuclideanHalfSpace 1 × P => (q.2, halfLineCoord q.1)) :=
      contMDiff_snd.prodMk (contMDiff_halfLineCoord.comp contMDiff_fst)
    refine ⟨fun z => ((Function.invFun k z).2, halfLineCoord (Function.invFun k z).1), ?_,
      fun p hp => ?_⟩
    · rintro z ⟨p, -, rfl⟩
      exact (hτ.contMDiffAt.comp _
        (isLocalDiffeomorphAt_invFun hk hinj (halfLineMk p.2, p.1)).contMDiffAt).contMDiffWithinAt
    · change ((Function.invFun k (k (halfLineMk p.2, p.1))).2,
        halfLineCoord (Function.invFun k (k (halfLineMk p.2, p.1))).1) = p
      rw [Function.leftInverse_invFun hinj]
      exact Prod.ext rfl (halfLineCoord_mk_of_nonneg hp.2.1)

variable {M N : BordismB.ClosedOrientedManifold m}

/-- Linking test. An oriented bordism with collars, in the sense of `BordismB`, is a collared
bordism in the sense of this file: the collars are those of `BordismB`, restricted to the half
line coordinates below `1`, the outgoing one read with a parameter in `(-1, 0]`. -/
theorem isCollaredBordism_of_bordismB (W : BordismB M N) :
    IsCollaredBordism m (m + 1) (fun x : M.carrier => W.inCollar (halfLineMk 0, x))
      (fun y : N.carrier => W.outCollar (halfLineMk 0, y))
      (fun p : M.carrier × ℝ => W.inCollar (halfLineMk p.2, p.1))
      (fun p : N.carrier × ℝ => W.outCollar (halfLineMk (-p.2), p.1)) := by
  refine ⟨BordismMorseSanity.isBordism_of_bordismB W,
    isCollarEmbedding_of_isLocalDiffeomorph W.isLocalDiffeomorph_inCollar W.injective_inCollar,
    fun _ => rfl,
    isCollarEmbedding_neg (isCollarEmbedding_of_isLocalDiffeomorph
      W.isLocalDiffeomorph_outCollar W.injective_outCollar) fun t => ?_,
    fun y => by simp only [neg_zero]⟩
  simp only [mem_Ico, mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Example. The cylinder over a closed oriented manifold of any dimension, with its two
product collars, is a collared bordism from the manifold to itself. -/
theorem isCollaredBordism_cylinder (M : BordismB.ClosedOrientedManifold m) :
    IsCollaredBordism m (m + 1)
      (fun x : M.carrier => (BordismB.cylinder M).inCollar (halfLineMk 0, x))
      (fun y : M.carrier => (BordismB.cylinder M).outCollar (halfLineMk 0, y))
      (fun p : M.carrier × ℝ => (BordismB.cylinder M).inCollar (halfLineMk p.2, p.1))
      (fun p : M.carrier × ℝ => (BordismB.cylinder M).outCollar (halfLineMk (-p.2), p.1)) :=
  isCollaredBordism_of_bordismB (BordismB.cylinder M)

end Collared

section Restriction

variable {m n : ℕ} [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₀]
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]
  {θ₀ : Y₀ → X} {θ₁ : Y₁ → X} {c₀ c₀' : Y₀ × ℝ → X} {c₁ c₁' : Y₁ × ℝ → X} {c c' : Y × ℝ → X}
  {J : Set ℝ}

/-- Property. The two collars of a collared bordism are injective where they are constrained:
the incoming one on `Y₀ × [0, 1)` and the outgoing one on `Y₁ × (-1, 0]`. -/
theorem injOn_collars (h : IsCollaredBordism m n θ₀ θ₁ c₀ c₁) :
    InjOn c₀ (univ ×ˢ Ico 0 1) ∧ InjOn c₁ (univ ×ˢ Ioc (-1) 0) :=
  ⟨injOn_of_isCollarEmbedding h.2.1, injOn_of_isCollarEmbedding h.2.2.2.1⟩

/-- A map that agrees on `Y × J` with a smooth open embedding of `Y × J` is one too. -/
theorem isCollarEmbedding_congr (h : IsCollarEmbedding m n c J) (hc : EqOn c' c (univ ×ˢ J)) :
    IsCollarEmbedding m n c' J := by
  obtain ⟨hopen, hsmooth, hinv⟩ := h
  have himage : c' '' (univ ×ˢ J) = c '' (univ ×ˢ J) := image_congr hc
  refine ⟨himage ▸ hopen, hsmooth.congr hc, fun hY => ?_⟩
  obtain ⟨g, hg, hgc⟩ := hinv hY
  exact ⟨g, himage ▸ hg, fun p hp => by rw [hc hp]; exact hgc p hp⟩

/-- Property. Being a collared bordism only depends on the restriction of the incoming collar
to `Y₀ × [0, 1)` and of the outgoing collar to `Y₁ × (-1, 0]`: the values of the two collars
elsewhere play no role. -/
theorem isCollaredBordism_congr (h₀ : EqOn c₀' c₀ (univ ×ˢ Ico 0 1))
    (h₁ : EqOn c₁' c₁ (univ ×ˢ Ioc (-1) 0)) :
    IsCollaredBordism m n θ₀ θ₁ c₀' c₁' ↔ IsCollaredBordism m n θ₀ θ₁ c₀ c₁ := by
  have hz₀ : ∀ x : Y₀, c₀' (x, 0) = c₀ (x, 0) := fun x => h₀ ⟨mem_univ _, by norm_num⟩
  have hz₁ : ∀ y : Y₁, c₁' (y, 0) = c₁ (y, 0) := fun y => h₁ ⟨mem_univ _, by norm_num⟩
  constructor
  · rintro ⟨hB, hc₀, ha₀, hc₁, ha₁⟩
    exact ⟨hB, isCollarEmbedding_congr hc₀ h₀.symm, fun x => by rw [← hz₀ x]; exact ha₀ x,
      isCollarEmbedding_congr hc₁ h₁.symm, fun y => by rw [← hz₁ y]; exact ha₁ y⟩
  · rintro ⟨hB, hc₀, ha₀, hc₁, ha₁⟩
    exact ⟨hB, isCollarEmbedding_congr hc₀ h₀, fun x => by rw [hz₀ x]; exact ha₀ x,
      isCollarEmbedding_congr hc₁ h₁, fun y => by rw [hz₁ y]; exact ha₁ y⟩

end Restriction

end CollaredBordismSanity

end Manifold
