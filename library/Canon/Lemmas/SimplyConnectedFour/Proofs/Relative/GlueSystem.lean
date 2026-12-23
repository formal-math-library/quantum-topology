import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CollarStraighten
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# Surgeries on one piece of a glued bordism

A simultaneous surgery of one piece of a gluing is, after the new spheres are moved by a
diffeomorphism homotopic to the identity, a simultaneous surgery of the gluing.

## Main results

* `SimplyConnectedFour.IsDiffeoOff.desc`: two diffeomorphisms off closed sets which respect the
  collars of the seam glue to one.
* `SimplyConnectedFour.IsSurgerySystem.exists_glue_left`: surgery of the first piece.
* `SimplyConnectedFour.IsSurgerySystem.exists_glue_right`: surgery of the second piece.
-/

open Set Function Filter Topology Manifold
open BordismB (IsGluing)
open HandleCalculus.Wall (CircleModel SphereModel)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

section Desc

variable {m : ℕ} {A B L A' B' : BordismB.ClosedOrientedManifold m}
  {X : BordismB A L} {Y : BordismB L B} {Z : BordismB A B}
  {W : BordismB A' L} {V : BordismB L B'} {Z' : BordismB A' B'}
  {j₁ : X.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier}
  {j₁' : W.carrier → Z'.carrier} {j₂' : V.carrier → Z'.carrier}
  {C : Set X.carrier} {D : Set W.carrier} {K : X.carrier → W.carrier}
  {C' : Set Y.carrier} {D' : Set V.carrier} {K' : Y.carrier → V.carrier}

/-- **Gluing diffeomorphisms off closed sets.**  Maps of the pieces which are diffeomorphisms off
closed sets missing the seam and which respect its collars glue to such a map of the gluings. -/
theorem IsDiffeoOff.desc (hK : IsDiffeoOff X W C D K) (hK' : IsDiffeoOff Y V C' D' K')
    (h : IsGluing X Y Z j₁ j₂) (h' : IsGluing W V Z' j₁' j₂') (hC : IsClosed C)
    (hC' : IsClosed C') (hseam : ∀ y, X.outEnd y ∉ C) (hseam' : ∀ y, Y.inEnd y ∉ C')
    {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p, halfLineCoord p.1 < ε → K (X.outCollar p) = W.outCollar p)
    (hc' : ∀ p, halfLineCoord p.1 < ε → K' (Y.inCollar p) = V.inCollar p) :
    IsDiffeoOff Z Z' (j₁ '' C ∪ j₂ '' C') (j₁' '' D ∪ j₂' '' D')
      (h.desc (j₁' ∘ K) (j₂' ∘ K')) := by
  set f := h.desc (j₁' ∘ K) (j₂' ∘ K') with hf_def
  have hε0 : halfLineCoord (halfLineMk 0) < ε := by
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact hε
  have hagree : ∀ y, (j₁' ∘ K) (X.outCollar (halfLineMk 0, y)) =
      (j₂' ∘ K') (Y.inCollar (halfLineMk 0, y)) := fun y => by
    rw [comp_apply, comp_apply, hc _ hε0, hc' _ hε0]
    exact h'.seam y
  have hf₁ : ∀ w, f (j₁ w) = j₁' (K w) := h.desc_left _ _
  have hf₂ : ∀ w, f (j₂ w) = j₂' (K' w) := h.desc_right hagree
  -- a point off the sets
  have hoff₁ : ∀ w, j₁ w ∉ j₁ '' C ∪ j₂ '' C' → w ∉ C :=
    fun w hw hwC => hw (Or.inl ⟨w, hwC, rfl⟩)
  have hoff₂ : ∀ w, j₂ w ∉ j₁ '' C ∪ j₂ '' C' → w ∉ C' :=
    fun w hw hwC => hw (Or.inr ⟨w, hwC, rfl⟩)
  have hKout : ∀ y, K (X.outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, y) :=
    fun y => hc _ hε0
  have hKin : ∀ y, K' (Y.inCollar (halfLineMk 0, y)) = V.inCollar (halfLineMk 0, y) :=
    fun y => hc' _ hε0
  have hDout : ∀ y, W.outCollar (halfLineMk 0, y) ∉ D := fun y => by
    have : K (X.outCollar (halfLineMk 0, y)) ∈ K '' Cᶜ := ⟨_, hseam y, rfl⟩
    rwa [hKout, hK.image_eq] at this
  have hDin : ∀ y, V.inCollar (halfLineMk 0, y) ∉ D' := fun y => by
    have : K' (Y.inCollar (halfLineMk 0, y)) ∈ K' '' C'ᶜ := ⟨_, hseam' y, rfl⟩
    rwa [hKin, hK'.image_eq] at this
  -- the seam
  have hbic : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (BordismB.bicollar X Y (j₁' ∘ K) (j₂' ∘ K')) (0, y) := by
    intro y
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h'.isLocalDiffeomorphAt_bicollar y) ?_
    have hopen : IsOpen {p : ℝ × L.carrier | |p.1| < ε} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (show |(0 : ℝ)| < ε by simpa using hε)] with p hp
    have hp' := abs_lt.1 (show |p.1| < ε from hp)
    by_cases hp0 : p.1 ≤ 0
    · simp only [BordismB.bicollar, hp0, if_true, comp_apply]
      rw [hc _ (by simp only [halfLineCoord_mk]; exact max_lt (by linarith) hε)]
    · simp only [BordismB.bicollar, hp0, if_false, comp_apply]
      rw [hc' _ (by simp only [halfLineCoord_mk]; exact max_lt (by linarith) hε)]
  have hloc : ∀ z ∉ j₁ '' C ∪ j₂ '' C',
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f z := by
    intro z hz
    rcases h.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ X.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff X w).1 hw
        exact h.isLocalDiffeomorphAt_desc_seam hagree y (hbic y)
      · have hKw : K w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
          intro hKw
          obtain ⟨y, hy⟩ := (IsGluing.mem_outSeam_iff W _).1 hKw
          rw [← hKout] at hy
          exact hw ((IsGluing.mem_outSeam_iff X w).2
            ⟨y, hK.injOn (hoff₁ w hz) (hseam y) hy⟩)
        exact h.isLocalDiffeomorphAt_desc_left hw (IsLocalDiffeomorphAt.comp _ _
          (hK.isLocalDiffeomorphAt w (hoff₁ w hz)) (h'.isLocalDiffeomorphAt_left _ hKw))
    · by_cases hw : w ∈ Y.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff Y w).1 hw
        rw [← h.seam y]
        exact h.isLocalDiffeomorphAt_desc_seam hagree y (hbic y)
      · have hKw : K' w ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
          intro hKw
          obtain ⟨y, hy⟩ := (IsGluing.mem_inSeam_iff V _).1 hKw
          rw [← hKin] at hy
          exact hw ((IsGluing.mem_inSeam_iff Y w).2
            ⟨y, hK'.injOn (hoff₂ w hz) (hseam' y) hy⟩)
        exact h.isLocalDiffeomorphAt_desc_right hagree hw (IsLocalDiffeomorphAt.comp _ _
          (hK'.isLocalDiffeomorphAt w (hoff₂ w hz)) (h'.isLocalDiffeomorphAt_right _ hKw))
  -- orientation off the seam
  have hpres₂ : ∀ w, w ∉ Y.inCollar '' {p | p.1.1 0 = 0} → j₂ w ∉ j₁ '' C ∪ j₂ '' C' →
      Z.orientation.PreservesAt Z'.orientation f (j₂ w) := by
    intro w hw hz
    have hKw : K' w ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
      intro hKw
      obtain ⟨y, hy⟩ := (IsGluing.mem_inSeam_iff V _).1 hKw
      rw [← hKin] at hy
      exact hw ((IsGluing.mem_inSeam_iff Y w).2 ⟨y, hK'.injOn (hoff₂ w hz) (hseam' y) hy⟩)
    refine Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt_right w hw) ?_
      ((hloc _ hz).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
    rw [show f ∘ j₂ = j₂' ∘ K' from funext hf₂]
    exact Manifold.Orientation.PreservesAt.comp (h'.preservesAt_right _ hKw)
      (hK'.preservesAt w (hoff₂ w hz))
      ((h'.isLocalDiffeomorphAt_right _ hKw).mdifferentiableAt (by simp))
      ((hK'.isLocalDiffeomorphAt w (hoff₂ w hz)).mdifferentiableAt (by simp))
  have hseamoff : ∀ y, j₁ (X.outCollar (halfLineMk 0, y)) ∉ j₁ '' C ∪ j₂ '' C' := by
    rintro y (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · exact hseam y (show X.outCollar (halfLineMk 0, y) ∈ C from h.injective_left he ▸ hw)
    · rw [h.seam y] at he
      exact hseam' y (show Y.inCollar (halfLineMk 0, y) ∈ C' from h.injective_right he ▸ hw)
  have hopenoff : IsOpen (j₁ '' C ∪ j₂ '' C')ᶜ :=
    (((hC.isCompact.image h.continuous_left).union
      (hC'.isCompact.image h.continuous_right)).isClosed).isOpen_compl
  refine ⟨hloc, fun z hz => ?_, ?_, ?_⟩
  · rcases h.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ X.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff X w).1 hw
        refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
          (n := ∞) (by simp) (hloc _ hz) ?_
        refine closure_mono ?_
          (hopenoff.inter_closure ⟨hseamoff y, h.seam_mem_closure y⟩)
        rintro _ ⟨hoff, w', hw', rfl⟩
        exact hpres₂ w' hw' hoff
      · have hKw : K w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
          intro hKw
          obtain ⟨y, hy⟩ := (IsGluing.mem_outSeam_iff W _).1 hKw
          rw [← hKout] at hy
          exact hw ((IsGluing.mem_outSeam_iff X w).2 ⟨y, hK.injOn (hoff₁ w hz) (hseam y) hy⟩)
        refine Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt_left w hw) ?_
          ((hloc _ hz).mdifferentiableAt (by simp))
          ((h.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
        rw [show f ∘ j₁ = j₁' ∘ K from funext hf₁]
        exact Manifold.Orientation.PreservesAt.comp (h'.preservesAt_left _ hKw)
          (hK.preservesAt w (hoff₁ w hz))
          ((h'.isLocalDiffeomorphAt_left _ hKw).mdifferentiableAt (by simp))
          ((hK.isLocalDiffeomorphAt w (hoff₁ w hz)).mdifferentiableAt (by simp))
    · by_cases hw : w ∈ Y.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff Y w).1 hw
        rw [← h.seam y] at hz ⊢
        refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
          (n := ∞) (by simp) (hloc _ hz) ?_
        refine closure_mono ?_
          (hopenoff.inter_closure ⟨hseamoff y, h.seam_mem_closure y⟩)
        rintro _ ⟨hoff, w', hw', rfl⟩
        exact hpres₂ w' hw' hoff
      · exact hpres₂ w hw hz
  · -- injectivity
    have hmix : ∀ u v, u ∉ C → v ∉ C' → j₁' (K u) = j₂' (K' v) → j₁ u = j₂ v := by
      intro u v hu hv he
      obtain ⟨y, h1, h2⟩ := (h'.eq_iff _ _).1 he
      refine (h.eq_iff _ _).2 ⟨y, hK.injOn hu (hseam y) ?_, hK'.injOn hv (hseam' y) ?_⟩
      · rw [h1, hKout]
      · rw [h2, hKin]
    intro z hz z' hz' he
    rcases h.exists_eq z with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases h.exists_eq z' with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hf₁, hf₁] at he
      rw [hK.injOn (hoff₁ u hz) (hoff₁ v hz') (h'.injective_left he)]
    · rw [hf₁, hf₂] at he
      exact hmix u v (hoff₁ u hz) (hoff₂ v hz') he
    · rw [hf₁, hf₂] at he
      exact (hmix v u (hoff₁ v hz') (hoff₂ u hz) he.symm).symm
    · rw [hf₂, hf₂] at he
      rw [hK'.injOn (hoff₂ u hz) (hoff₂ v hz') (h'.injective_right he)]
  · -- the image
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun z hz => ?_
    · show f z ∉ _
      rcases h.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have hKw : K w ∉ D := by
          have : K w ∈ K '' Cᶜ := ⟨w, hoff₁ w hz, rfl⟩
          rwa [hK.image_eq] at this
        rintro (⟨d, hd, he⟩ | ⟨d, hd, he⟩) <;> rw [hf₁] at he
        · exact hKw (h'.injective_left he ▸ hd)
        · obtain ⟨y, -, h2⟩ := (h'.eq_iff _ _).1 he.symm
          exact hDin y (h2 ▸ hd)
      · have hKw : K' w ∉ D' := by
          have : K' w ∈ K' '' C'ᶜ := ⟨w, hoff₂ w hz, rfl⟩
          rwa [hK'.image_eq] at this
        rintro (⟨d, hd, he⟩ | ⟨d, hd, he⟩) <;> rw [hf₂] at he
        · obtain ⟨y, h1, -⟩ := (h'.eq_iff _ _).1 he
          exact hDout y (h1 ▸ hd)
        · exact hKw (h'.injective_right he ▸ hd)
    · rcases h'.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have : w ∈ K '' Cᶜ := by
          rw [hK.image_eq]
          exact fun hwD => hz (Or.inl ⟨w, hwD, rfl⟩)
        obtain ⟨u, hu, rfl⟩ := this
        refine ⟨j₁ u, ?_, hf₁ u⟩
        rintro (⟨c, hc0, he⟩ | ⟨c, hc0, he⟩)
        · exact hu (h.injective_left he ▸ hc0)
        · obtain ⟨y, -, h2⟩ := (h.eq_iff _ _).1 he.symm
          exact hseam' y (show Y.inCollar (halfLineMk 0, y) ∈ C' from h2 ▸ hc0)
      · have : w ∈ K' '' C'ᶜ := by
          rw [hK'.image_eq]
          exact fun hwD => hz (Or.inr ⟨w, hwD, rfl⟩)
        obtain ⟨u, hu, rfl⟩ := this
        refine ⟨j₂ u, ?_, hf₂ u⟩
        rintro (⟨c, hc0, he⟩ | ⟨c, hc0, he⟩)
        · obtain ⟨y, h1, -⟩ := (h.eq_iff _ _).1 he
          exact hseam y (show X.outCollar (halfLineMk 0, y) ∈ C from h1 ▸ hc0)
        · exact hu (h.injective_right he ▸ hc0)

end Desc

variable {A B L : BordismB.ClosedOrientedManifold 3} {n : ℕ}

/-- A circle tube misses the boundary. -/
theorem IsCircleTubeIn.notMem_boundary {W : BordismB A B} {T : CircleModel → W.carrier}
    (hT : IsCircleTubeIn W T) (p : CircleModel) : T p ∉ (𝓡∂ 4).boundary W.carrier := fun hb =>
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (((hT.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint) hb

/-- A sphere tube misses the boundary. -/
theorem IsSphereTubeIn.notMem_boundary {W : BordismB A B} {F : SphereModel → W.carrier}
    (hF : IsSphereTubeIn W F) (q : SphereModel) : F q ∉ (𝓡∂ 4).boundary W.carrier := fun hb =>
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (((hF.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint) hb

/-- A circle tube followed by a positive local diffeomorphism into any bordism. -/
theorem IsCircleTubeIn.compTo {A' B' : BordismB.ClosedOrientedManifold 3} {W : BordismB A B}
    {V : BordismB A' B'} {T : CircleModel → W.carrier} (hT : IsCircleTubeIn W T)
    {g : W.carrier → V.carrier}
    (hg : ∀ p, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (T p))
    (ho : ∀ p, W.orientation.PreservesAt V.orientation g (T p)) (hi : InjOn g (range T)) :
    IsCircleTubeIn V (g ∘ T) where
  isLocalDiffeomorph p := IsLocalDiffeomorphAt.comp _ _ (hT.isLocalDiffeomorph p) (hg p)
  injective p q h := hT.injective (hi (mem_range_self p) (mem_range_self q) h)
  preserves p := Manifold.Orientation.PreservesAt.comp (ho p) (hT.preserves p)
    ((hg p).contMDiffAt.mdifferentiableAt (by simp))
    ((hT.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))

/-- A sphere tube followed by a positive local diffeomorphism into any bordism. -/
theorem IsSphereTubeIn.compTo {A' B' : BordismB.ClosedOrientedManifold 3} {W : BordismB A B}
    {V : BordismB A' B'} {F : SphereModel → W.carrier} (hF : IsSphereTubeIn W F)
    {g : W.carrier → V.carrier}
    (hg : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (F q))
    (ho : ∀ q, W.orientation.PreservesAt V.orientation g (F q)) (hi : InjOn g (range F)) :
    IsSphereTubeIn V (g ∘ F) where
  isLocalDiffeomorph q := IsLocalDiffeomorphAt.comp _ _ (hF.isLocalDiffeomorph q) (hg q)
  injective p q h := hF.injective (hi (mem_range_self p) (mem_range_self q) h)
  preserves q := Manifold.Orientation.PreservesAt.comp (ho q) (hF.preserves q)
    ((hg q).contMDiffAt.mdifferentiableAt (by simp))
    ((hF.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))

variable {X W : BordismB A B} {U : Fin n → CircleModel → X.carrier}
  {G : Fin n → SphereModel → W.carrier} {K : X.carrier → W.carrier}

/-- The cores of circle tubes form a closed set. -/
theorem isClosed_circleCores_of_forall (hU : ∀ i, IsCircleTubeIn X (U i)) :
    IsClosed (circleCores U) :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hU i).isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed

/-- A simultaneous surgery is a diffeomorphism off the cores. -/
theorem IsSurgerySystem.isDiffeoOff (h : IsSurgerySystem X W U G K) :
    IsDiffeoOff X W (circleCores U) (sphereCores G) K :=
  ⟨h.isLocalDiffeomorphAt, h.preservesAt, h.injOn, h.image_eq⟩

/-- The cores of moved circle tubes. -/
theorem circleCores_comp {α β : Type*} (U : Fin n → CircleModel → α) (j : α → β) :
    circleCores (fun i => j ∘ U i) = j '' circleCores U := by
  simp only [circleCores, image_iUnion, ← range_comp]
  rfl

/-- The cores of moved sphere tubes. -/
theorem sphereCores_comp {α β : Type*} (G : Fin n → SphereModel → α) (j : α → β) :
    sphereCores (fun i => j ∘ G i) = j '' sphereCores G := by
  simp only [sphereCores, image_iUnion, ← range_comp]
  rfl

/-- Injective maps keep ranges apart. -/
private theorem disjoint_range_comp {α α' β γ : Type*} {f : β → γ} (hf : Injective f)
    {a : α → β} {b : α' → β} (h : Disjoint (range a) (range b)) :
    Disjoint (range (f ∘ a)) (range (f ∘ b)) := by
  rw [range_comp, range_comp]
  exact disjoint_image_of_injective hf h

/-- An empty image may be left out on the right. -/
private theorem union_image_empty {α β : Type*} (s : Set β) (f : α → β) : s ∪ f '' ∅ = s := by
  simp

/-- An empty image may be left out on the left. -/
private theorem image_empty_union {α β : Type*} (s : Set β) (f : α → β) : f '' ∅ ∪ s = s := by
  simp

/-- A point of the boundary is off the cores. -/
theorem IsSurgerySystem.notMem_circleCores_of_boundary (h : IsSurgerySystem X W U G K)
    {x : X.carrier} (hx : x ∈ (𝓡∂ 4).boundary X.carrier) : x ∉ circleCores U := fun hc => by
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hc
  exact (h.circleTube i).notMem_boundary _ hx

/-- **Surgery of the first piece** of a glued bordism. -/
theorem IsSurgerySystem.exists_glue_left (h : IsSurgerySystem X W U G K) {Y : BordismB B L}
    {Z Z' : BordismB A L} {j₁ : X.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier}
    {j₁' : W.carrier → Z'.carrier} {j₂' : Y.carrier → Z'.carrier}
    (hg : IsGluing X Y Z j₁ j₂) (hg' : IsGluing W Y Z' j₁' j₂') :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier)
      (K₁ : Z.carrier → Z'.carrier),
      (⟨Φ, Φ.continuous⟩ : C(W.carrier, W.carrier)).Homotopic (ContinuousMap.id _) ∧
      IsSurgerySystem Z Z' (fun i => j₁ ∘ U i)
        (fun i => j₁' ∘ Φ ∘ G i) K₁ ∧
      (∀ x, K₁ (j₁ x) = j₁' (Φ (K x))) ∧
      ∀ y, K₁ (j₂ y) = j₂' y := by
  have hout : ∀ y, X.outEnd y ∉ circleCores U := fun y =>
    h.notMem_circleCores_of_boundary (BordismB.outEnd_mem_boundary X y)
  have hC := isClosed_circleCores_of_forall h.circleTube
  obtain ⟨Φ, ε, hε, hΦ, hc, hfix, hfix0, hhom⟩ := h.isDiffeoOff.exists_straighten hC
    X.isLocalDiffeomorph_outCollar X.injective_outCollar W.isLocalDiffeomorph_outCollar
    W.injective_outCollar (Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar) hout
    h.map_outEnd
  have hD := (h.isDiffeoOff.comp_left Φ hΦ).desc (isDiffeoOff_id Y) hg hg' hC isClosed_empty
    hout (fun _ => notMem_empty _) hε hc (fun _ _ => rfl)
  have e₁ : circleCores (fun i => j₁ ∘ U i) =
      j₁ '' circleCores U ∪ j₂ '' ∅ :=
    (circleCores_comp U _).trans (union_image_empty _ _).symm
  have e₂ : sphereCores (fun i => j₁' ∘ Φ ∘ G i) =
      j₁' '' (Φ '' sphereCores G) ∪ j₂' '' ∅ :=
    ((sphereCores_comp (fun i => Φ ∘ G i) _).trans
      (congrArg _ (sphereCores_comp G _))).trans (union_image_empty _ _).symm
  set K₁ := hg.desc (j₁' ∘ Φ ∘ K) (j₂' ∘ id) with hK₁
  have hagree : ∀ y, (j₁' ∘ Φ ∘ K) (X.outCollar (halfLineMk 0, y)) =
      (j₂' ∘ id) (Y.inCollar (halfLineMk 0, y)) := fun y => by
    simp only [comp_apply, id]
    rw [hc _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε)]
    exact hg'.seam y
  have hl : ∀ x, K₁ (j₁ x) = j₁' (Φ (K x)) := hg.desc_left _ _
  have hr : ∀ y, K₁ (j₂ y) = j₂' y := hg.desc_right hagree
  have hnU : ∀ i p, U i p ∉ X.outCollar '' {p | p.1.1 0 = 0} := fun i p hp =>
    (h.circleTube i).notMem_boundary p (by rw [X.boundary_eq]; exact Or.inr hp)
  have hΦG : ∀ i, IsSphereTubeIn W (Φ ∘ G i) := fun i =>
    (h.sphereTube i).comp (fun q => Φ.isLocalDiffeomorph _) (fun q => hΦ _) Φ.injective.injOn
  have hnG : ∀ i q, Φ (G i q) ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun i q hq =>
    (hΦG i).notMem_boundary q (by rw [W.boundary_eq]; exact Or.inr hq)
  refine ⟨Φ, K₁, hhom,
    { circleTube := fun i => (h.circleTube i).compTo
        (fun p => hg.isLocalDiffeomorphAt_left _ (hnU i p))
        (fun p => hg.preservesAt_left _ (hnU i p)) hg.injective_left.injOn
      sphereTube := fun i => (hΦG i).compTo (fun q => hg'.isLocalDiffeomorphAt_left _ (hnG i q))
        (fun q => hg'.preservesAt_left _ (hnG i q)) hg'.injective_left.injOn
      disjoint_circles := fun i j hij =>
        disjoint_range_comp hg.injective_left (h.disjoint_circles hij)
      disjoint_spheres := fun i j hij =>
        disjoint_range_comp hg'.injective_left
          (disjoint_range_comp Φ.injective (h.disjoint_spheres hij))
      isLocalDiffeomorphAt := fun z hz =>
        hD.isLocalDiffeomorphAt z (e₁ ▸ hz)
      preservesAt := fun z hz => hD.preservesAt z (e₁ ▸ hz)
      injOn := e₁ ▸ hD.injOn
      image_eq := (congrArg (fun s => K₁ '' sᶜ) e₁).trans
        (hD.image_eq.trans (congrArg compl e₂.symm))
      map_tube := fun i a ha θ => by
        show K₁ (j₁ (U i (a, θ))) = j₁' (Φ (G i _))
        rw [hl, h.map_tube i a ha θ]
      map_inEnd := fun a => ?_
      map_outEnd := fun b => by
        show K₁ (Z.outCollar (halfLineMk 0, b)) = Z'.outCollar (halfLineMk 0, b)
        rw [← hg.outCollar_zero b, ← hg'.outCollar_zero b, hr] }, hl, hr⟩
  show K₁ (Z.inCollar (halfLineMk 0, a)) = Z'.inCollar (halfLineMk 0, a)
  rw [← hg.inCollar_zero a, ← hg'.inCollar_zero a]
  show K₁ (j₁ (X.inEnd a)) = j₁' (W.inEnd a)
  rw [hl, h.map_inEnd]
  refine congrArg _ (hfix _ fun ⟨p, hp⟩ => ?_)
  exact W.inCollar_ne_outCollar _ p hp.symm

/-- **Surgery of the second piece** of a glued bordism. -/
theorem IsSurgerySystem.exists_glue_right (h : IsSurgerySystem X W U G K) {Y : BordismB L A}
    {Z Z' : BordismB L B} {j₁ : Y.carrier → Z.carrier} {j₂ : X.carrier → Z.carrier}
    {j₁' : Y.carrier → Z'.carrier} {j₂' : W.carrier → Z'.carrier}
    (hg : IsGluing Y X Z j₁ j₂) (hg' : IsGluing Y W Z' j₁' j₂') :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier)
      (K₁ : Z.carrier → Z'.carrier),
      (⟨Φ, Φ.continuous⟩ : C(W.carrier, W.carrier)).Homotopic (ContinuousMap.id _) ∧
      IsSurgerySystem Z Z' (fun i => j₂ ∘ U i)
        (fun i => j₂' ∘ Φ ∘ G i) K₁ ∧
      (∀ y, K₁ (j₁ y) = j₁' y) ∧
      ∀ x, K₁ (j₂ x) = j₂' (Φ (K x)) := by
  have hin : ∀ a, X.inEnd a ∉ circleCores U := fun a =>
    h.notMem_circleCores_of_boundary (BordismB.inEnd_mem_boundary X a)
  have hC := isClosed_circleCores_of_forall h.circleTube
  obtain ⟨Φ, ε, hε, hΦ, hc, hfix, hfix0, hhom⟩ := h.isDiffeoOff.exists_straighten hC
    X.isLocalDiffeomorph_inCollar X.injective_inCollar W.isLocalDiffeomorph_inCollar
    W.injective_inCollar W.preserves_inCollar hin h.map_inEnd
  have hD := (isDiffeoOff_id Y).desc (h.isDiffeoOff.comp_left Φ hΦ) hg hg' isClosed_empty hC
    (fun _ => notMem_empty _) hin hε (fun _ _ => rfl) hc
  have e₁ : circleCores (fun i => j₂ ∘ U i) =
      j₁ '' ∅ ∪ j₂ '' circleCores U :=
    (circleCores_comp U _).trans (image_empty_union _ _).symm
  have e₂ : sphereCores (fun i => j₂' ∘ Φ ∘ G i) =
      j₁' '' ∅ ∪ j₂' '' (Φ '' sphereCores G) :=
    ((sphereCores_comp (fun i => Φ ∘ G i) _).trans
      (congrArg _ (sphereCores_comp G _))).trans (image_empty_union _ _).symm
  set K₁ := hg.desc (j₁' ∘ id) (j₂' ∘ Φ ∘ K) with hK₁
  have hagree : ∀ y, (j₁' ∘ id) (Y.outCollar (halfLineMk 0, y)) =
      (j₂' ∘ Φ ∘ K) (X.inCollar (halfLineMk 0, y)) := fun y => by
    simp only [comp_apply, id]
    rw [hc _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε)]
    exact hg'.seam y
  have hl : ∀ y, K₁ (j₁ y) = j₁' y := hg.desc_left _ _
  have hr : ∀ x, K₁ (j₂ x) = j₂' (Φ (K x)) := hg.desc_right hagree
  have hnU : ∀ i p, U i p ∉ X.inCollar '' {p | p.1.1 0 = 0} := fun i p hp =>
    (h.circleTube i).notMem_boundary p (by rw [X.boundary_eq]; exact Or.inl hp)
  have hΦG : ∀ i, IsSphereTubeIn W (Φ ∘ G i) := fun i =>
    (h.sphereTube i).comp (fun q => Φ.isLocalDiffeomorph _) (fun q => hΦ _) Φ.injective.injOn
  have hnG : ∀ i q, Φ (G i q) ∉ W.inCollar '' {p | p.1.1 0 = 0} := fun i q hq =>
    (hΦG i).notMem_boundary q (by rw [W.boundary_eq]; exact Or.inl hq)
  refine ⟨Φ, K₁, hhom,
    { circleTube := fun i => (h.circleTube i).compTo
        (fun p => hg.isLocalDiffeomorphAt_right _ (hnU i p))
        (fun p => hg.preservesAt_right _ (hnU i p)) hg.injective_right.injOn
      sphereTube := fun i => (hΦG i).compTo (fun q => hg'.isLocalDiffeomorphAt_right _ (hnG i q))
        (fun q => hg'.preservesAt_right _ (hnG i q)) hg'.injective_right.injOn
      disjoint_circles := fun i j hij =>
        disjoint_range_comp hg.injective_right (h.disjoint_circles hij)
      disjoint_spheres := fun i j hij =>
        disjoint_range_comp hg'.injective_right
          (disjoint_range_comp Φ.injective (h.disjoint_spheres hij))
      isLocalDiffeomorphAt := fun z hz =>
        hD.isLocalDiffeomorphAt z (e₁ ▸ hz)
      preservesAt := fun z hz => hD.preservesAt z (e₁ ▸ hz)
      injOn := e₁ ▸ hD.injOn
      image_eq := (congrArg (fun s => K₁ '' sᶜ) e₁).trans
        (hD.image_eq.trans (congrArg compl e₂.symm))
      map_tube := fun i a ha θ => by
        show K₁ (j₂ (U i (a, θ))) = j₂' (Φ (G i _))
        rw [hr, h.map_tube i a ha θ]
      map_inEnd := fun a => by
        show K₁ (Z.inCollar (halfLineMk 0, a)) = Z'.inCollar (halfLineMk 0, a)
        rw [← hg.inCollar_zero a, ← hg'.inCollar_zero a, hl]
      map_outEnd := fun b => ?_ }, hl, hr⟩
  show K₁ (Z.outCollar (halfLineMk 0, b)) = Z'.outCollar (halfLineMk 0, b)
  rw [← hg.outCollar_zero b, ← hg'.outCollar_zero b]
  show K₁ (j₂ (X.outEnd b)) = j₂' (W.outEnd b)
  rw [hr, h.map_outEnd]
  refine congrArg _ (hfix _ fun ⟨p, hp⟩ => ?_)
  exact W.inCollar_ne_outCollar p _ hp

end SimplyConnectedFour
