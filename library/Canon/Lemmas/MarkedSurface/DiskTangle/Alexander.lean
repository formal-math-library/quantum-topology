/-
The Alexander trick in an embedded disc of a marked surface.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.MarkedSurface.Skein

/-!
# The Alexander trick in an embedded disc

Let `D` be a closed disc in a Hausdorff space `S`, with boundary circle `C` and with interior
`D \ C` open in `S`.  A homeomorphism `g` of `S` that moves only points of the interior of the
disc is the end of an isotopy of `S` that starts at the identity and never moves a point outside
the interior of the disc: in a parametrisation `f` of the disc by the closed unit disc, `g` is a
homeomorphism of the unit disc that fixes the unit circle, the Alexander trick joins it to the
identity, and every stage is extended by the identity of `S`.  If `g` fixes the centre `f 0` of
the disc, so does every stage.

## Main results

* `MarkedSurface.exists_isotopy_of_isEmbedding_closedBall`: the isotopy.
* `MarkedSurface.IsDisk.ambientIsotopic_image`: if the marked points of the disc lie on its
  boundary circle, `g` moves every subset of `S` by an ambient isotopy of the marked surface.
-/

open Topology Metric Set

namespace MarkedSurface

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Alexander family of a self-map `k` of the closed unit ball that fixes the unit sphere,
as a map of the ball depending on a time in the unit interval: the identity at time `0`, and
`x ↦ t • k (t⁻¹ • x)` on the ball of radius `t`, the identity outside it, at a time `t > 0`. -/
noncomputable def alexanderStage (k : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
    (p : unitInterval × closedBall (0 : E) 1) : closedBall (0 : E) 1 :=
  ⟨AlexanderTrick.family k ((p.1 : ℝ), (p.2 : E)), mem_closedBall_zero_iff.2
    (AlexanderTrick.norm_family_le hk p.1.2.1 p.1.2.2 (mem_closedBall_zero_iff.1 p.2.2))⟩

/-- The Alexander family of a continuous map is continuous in time and point together. -/
theorem continuous_alexanderStage {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (hkc : Continuous k) :
    Continuous (alexanderStage k hk) := by
  refine Continuous.subtype_mk ((AlexanderTrick.continuous_family hkc).comp ?_) _
  fun_prop

/-- The Alexander family starts at the identity. -/
theorem alexanderStage_zero (k : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (x : closedBall (0 : E) 1) :
    alexanderStage k hk (0, x) = x :=
  Subtype.ext (AlexanderTrick.family_zero k (x : E))

/-- The Alexander family ends at the given map. -/
theorem alexanderStage_one (k : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (x : closedBall (0 : E) 1) :
    alexanderStage k hk (1, x) = k x := by
  apply Subtype.ext
  show AlexanderTrick.family k ((1 : ℝ), (x : E)) = k x
  rw [AlexanderTrick.family_one, AlexanderTrick.ext_of_norm_le k (mem_closedBall_zero_iff.1 x.2)]

/-- Every stage of the Alexander family fixes the unit sphere. -/
theorem alexanderStage_of_norm_eq_one (k : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (t : unitInterval)
    {x : closedBall (0 : E) 1} (hx : ‖(x : E)‖ = 1) : alexanderStage k hk (t, x) = x :=
  Subtype.ext (AlexanderTrick.family_of_norm_eq_one hk t.2.1 t.2.2 hx)

/-- The stages at one time of the Alexander families of two maps that are inverse to each other
are inverse to each other. -/
theorem alexanderStage_alexanderStage {k k' : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
    (hk' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k' x = x) (h : k ∘ k' = id)
    (t : unitInterval) (x : closedBall (0 : E) 1) :
    alexanderStage k hk (t, alexanderStage k' hk' (t, x)) = x := by
  apply Subtype.ext
  show AlexanderTrick.family k ((t : ℝ), AlexanderTrick.family k' ((t : ℝ), (x : E))) = x
  rw [AlexanderTrick.family_comp hk hk', h]
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · rw [h0, AlexanderTrick.family_zero]
  · rw [AlexanderTrick.family_of_ne_zero _ h0, AlexanderTrick.ext_id, smul_smul,
      mul_inv_cancel₀ h0, one_smul]

/-- If the map fixes the centre of the ball, so does every stage of its Alexander family. -/
theorem alexanderStage_center (k : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
    (h0 : k ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩)
    (t : unitInterval) :
    alexanderStage k hk (t, ⟨0, mem_closedBall_self zero_le_one⟩) =
      ⟨0, mem_closedBall_self zero_le_one⟩ := by
  apply Subtype.ext
  show AlexanderTrick.family k ((t : ℝ), (0 : E)) = 0
  have h1 : AlexanderTrick.disp k (0 : E) = 0 := by
    rw [AlexanderTrick.disp_of_norm_le k (by simp), h0, sub_zero]
  simp only [AlexanderTrick.family, smul_zero, zero_add, h1]

end Ball

variable {S : Type*} [TopologicalSpace S]

/-- A map of the closed unit disc to itself, depending on a time, carried to the image of an
embedding `f` of the disc in `S` and extended by the identity of `S`. -/
noncomputable def discExtend (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    (Φ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1)
    (p : unitInterval × S) : S :=
  open Classical in
  if hx : p.2 ∈ range f then f (Φ (p.1, hf.toHomeomorph.symm ⟨p.2, hx⟩)) else p.2

/-- The extended map at a point `f z` of the disc. -/
theorem discExtend_apply (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    (Φ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (t : unitInterval)
    (z : closedBall (0 : ℂ) 1) : discExtend f hf Φ (t, f z) = f (Φ (t, z)) := by
  rw [discExtend, dif_pos (mem_range_self z), hf.toHomeomorph_symm_apply]

/-- The extended map is the identity off the disc. -/
theorem discExtend_of_notMem (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    (Φ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (t : unitInterval)
    {x : S} (hx : x ∉ range f) : discExtend f hf Φ (t, x) = x := by
  rw [discExtend, dif_neg hx]

/-- If every stage fixes the unit circle, the extended map moves only points of the interior
of the disc. -/
theorem discExtend_of_notMem_diff (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    {Φ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}
    (hΦ : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → Φ (t, z) = z)
    (t : unitInterval) {x : S} (hx : x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1}) :
    discExtend f hf Φ (t, x) = x := by
  by_cases hxD : x ∈ range f
  · have hxC : x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
      by_contra h
      exact hx ⟨hxD, h⟩
    obtain ⟨z, hz, rfl⟩ := hxC
    rw [discExtend_apply, hΦ t z hz]
  · exact discExtend_of_notMem f hf Φ t hxD

/-- The extensions of two families whose stages are inverse to each other have stages inverse
to each other. -/
theorem discExtend_discExtend (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    {Φ Ψ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}
    (h : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), Ψ (t, Φ (t, z)) = z)
    (t : unitInterval) (x : S) : discExtend f hf Ψ (t, discExtend f hf Φ (t, x)) = x := by
  by_cases hxD : x ∈ range f
  · obtain ⟨z, rfl⟩ := hxD
    rw [discExtend_apply, discExtend_apply, h]
  · rw [discExtend_of_notMem f hf Φ t hxD, discExtend_of_notMem f hf Ψ t hxD]

/-- The extension of a continuous family whose stages fix the unit circle is continuous in
time and point together, when the interior of the disc is open in `S`. -/
theorem continuous_discExtend [T2Space S] (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    (hDo : IsOpen (range f \ f '' {z | ‖(z : ℂ)‖ = 1}))
    {Φ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hΦc : Continuous Φ)
    (hΦ : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → Φ (t, z) = z) :
    Continuous (discExtend f hf Φ) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hD : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hA : IsClosed (Prod.snd ⁻¹' range f : Set (unitInterval × S)) :=
    hD.preimage continuous_snd
  have hB : IsClosed
      (Prod.snd ⁻¹' (range f \ f '' {z | ‖(z : ℂ)‖ = 1})ᶜ : Set (unitInterval × S)) :=
    hDo.isClosed_compl.preimage continuous_snd
  have hcA : ContinuousOn (discExtend f hf Φ) (Prod.snd ⁻¹' range f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Prod.snd ⁻¹' range f : Set (unitInterval × S)).domRestrict
        (discExtend f hf Φ) = fun p => f (Φ (p.1.1, hf.toHomeomorph.symm ⟨p.1.2, p.2⟩)) := by
      funext p
      exact dif_pos p.2
    rw [heq]
    exact hf.continuous.comp (hΦc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (hf.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
  have hcB : ContinuousOn (discExtend f hf Φ)
      (Prod.snd ⁻¹' (range f \ f '' {z | ‖(z : ℂ)‖ = 1})ᶜ) :=
    continuousOn_snd.congr fun p hp => discExtend_of_notMem_diff f hf hΦ p.1 hp
  have hcover : (Prod.snd ⁻¹' range f : Set (unitInterval × S)) ∪
      Prod.snd ⁻¹' (range f \ f '' {z | ‖(z : ℂ)‖ = 1})ᶜ = univ := by
    ext p
    simp only [mem_union, mem_preimage, mem_compl_iff, mem_sdiff, mem_univ, iff_true]
    by_cases hp : p.2 ∈ range f
    · exact Or.inl hp
    · exact Or.inr fun h => hp h.1
  rw [← continuousOn_univ, ← hcover]
  exact hcA.union_of_isClosed hcB hA hB

/-- A self-map `e` of `S` that maps the image of an embedding `f` of the closed unit disc to
itself, read in the parametrisation `f`: the self-map `z ↦ f⁻¹ (e (f z))` of the disc. -/
noncomputable def discConj (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f) (e : S → S)
    (he : ∀ z, e (f z) ∈ range f) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  hf.toHomeomorph.symm ⟨e (f z), he z⟩

/-- The parametrisation carries the map read in it back to the map. -/
theorem apply_discConj (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f) (e : S → S)
    (he : ∀ z, e (f z) ∈ range f) (z : closedBall (0 : ℂ) 1) :
    f (discConj f hf e he z) = e (f z) :=
  congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨e (f z), he z⟩)

/-- A continuous map reads as a continuous map of the disc. -/
theorem continuous_discConj (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f) {e : S → S}
    (hec : Continuous e) (he : ∀ z, e (f z) ∈ range f) : Continuous (discConj f hf e he) :=
  hf.toHomeomorph.symm.continuous.comp ((hec.comp hf.continuous).subtype_mk _)

/-- A homeomorphism of `S` that moves only points of a set `U` maps `U` to itself. -/
theorem apply_mem_of_forall_notMem {U : Set S} (e : S ≃ₜ S) (he : ∀ x, x ∉ U → e x = x) {x : S}
    (hx : x ∈ U) : e x ∈ U := by
  by_contra hn
  have h : e x = x := e.injective (he _ hn)
  exact hn (by rw [h]; exact hx)

/-- **The Alexander trick in an embedded disc.**  Let `f` embed the closed unit disc in a
Hausdorff space `S` so that the image of the open disc is open, and let `g` be a homeomorphism
of `S` that moves only points of that image.  Then there are homeomorphisms `h t` of `S`,
depending continuously on a time `t` in the unit interval, from the identity to `g`, each of
which moves only points of the image of the open disc, and each of which fixes the centre
`f 0` if `g` does. -/
theorem exists_isotopy_of_isEmbedding_closedBall [T2Space S] (f : closedBall (0 : ℂ) 1 → S)
    (hf : IsEmbedding f) (hDo : IsOpen (range f \ f '' {z | ‖(z : ℂ)‖ = 1})) (g : S ≃ₜ S)
    (hg : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → g x = x) :
    ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
      h 0 = Homeomorph.refl S ∧ h 1 = g ∧
      (∀ t x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → h t x = x) ∧
      (g (f ⟨0, mem_closedBall_self zero_le_one⟩) = f ⟨0, mem_closedBall_self zero_le_one⟩ →
        ∀ t, h t (f ⟨0, mem_closedBall_self zero_le_one⟩) =
          f ⟨0, mem_closedBall_self zero_le_one⟩) := by
  -- `g` and its inverse map the disc to itself
  have hg' : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → g.symm x = x := fun x hx =>
    g.symm_apply_eq.2 (hg x hx).symm
  have hmem : ∀ e : S ≃ₜ S, (∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e x = x) →
      ∀ z, e (f z) ∈ range f := by
    intro e he z
    by_cases hz : f z ∈ range f \ f '' {z | ‖(z : ℂ)‖ = 1}
    · exact (apply_mem_of_forall_notMem e he hz).1
    · rw [he _ hz]
      exact mem_range_self z
  -- the two maps in the parametrisation of the disc fix the unit circle
  have hfix : ∀ (e : S ≃ₜ S) (he : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e x = x)
      (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → discConj f hf e (hmem e he) z = z := by
    intro e he z hz
    apply hf.injective
    rw [apply_discConj f hf]
    exact he _ fun h => h.2 ⟨z, hz, rfl⟩
  have hcomp : ∀ (e e' : S ≃ₜ S)
      (he : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e x = x)
      (he' : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e' x = x),
      (∀ x, e (e' x) = x) →
        discConj f hf e (hmem e he) ∘ discConj f hf e' (hmem e' he') = id := by
    intro e e' he he' hee
    funext z
    apply hf.injective
    rw [Function.comp_apply, apply_discConj f hf, apply_discConj f hf, hee, id]
  -- the Alexander families of the two maps, extended by the identity
  have hinv : ∀ (e e' : S ≃ₜ S)
      (he : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e x = x)
      (he' : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e' x = x),
      (∀ x, e (e' x) = x) → ∀ t x,
        discExtend f hf (alexanderStage (discConj f hf e (hmem e he)) (hfix e he))
          (t, discExtend f hf (alexanderStage (discConj f hf e' (hmem e' he')) (hfix e' he'))
            (t, x)) = x :=
    fun e e' he he' hee t x => discExtend_discExtend f hf
      (fun t z => alexanderStage_alexanderStage _ _ (hcomp e e' he he' hee) t z) t x
  have hcont : ∀ (e : S ≃ₜ S)
      (he : ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → e x = x),
      Continuous (discExtend f hf (alexanderStage (discConj f hf e (hmem e he)) (hfix e he))) :=
    fun e he => continuous_discExtend f hf hDo
      (continuous_alexanderStage _ (continuous_discConj f hf e.continuous _))
      fun t z hz => alexanderStage_of_norm_eq_one _ _ t hz
  refine ⟨fun t =>
    { toFun := fun x =>
        discExtend f hf (alexanderStage (discConj f hf g (hmem g hg)) (hfix g hg)) (t, x)
      invFun := fun x =>
        discExtend f hf (alexanderStage (discConj f hf g.symm (hmem g.symm hg'))
          (hfix g.symm hg')) (t, x)
      left_inv := fun x => hinv g.symm g hg' hg g.symm_apply_apply t x
      right_inv := fun x => hinv g g.symm hg hg' g.apply_symm_apply t x
      continuous_toFun := (hcont g hg).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hcont g.symm hg').comp (continuous_const.prodMk continuous_id) },
    hcont g hg, ?_, ?_, ?_, ?_⟩
  · ext x
    show discExtend f hf (alexanderStage (discConj f hf g (hmem g hg)) (hfix g hg)) (0, x) = x
    by_cases hxD : x ∈ range f
    · obtain ⟨z, rfl⟩ := hxD
      rw [discExtend_apply, alexanderStage_zero]
    · exact discExtend_of_notMem f hf _ 0 hxD
  · ext x
    show discExtend f hf (alexanderStage (discConj f hf g (hmem g hg)) (hfix g hg)) (1, x) = g x
    by_cases hxD : x ∈ range f
    · obtain ⟨z, rfl⟩ := hxD
      rw [discExtend_apply, alexanderStage_one, apply_discConj f hf]
    · rw [discExtend_of_notMem f hf _ 1 hxD, hg x fun h => hxD h.1]
  · intro t x hx
    exact discExtend_of_notMem_diff f hf (fun t z hz => alexanderStage_of_norm_eq_one _ _ t hz)
      t hx
  · intro h0 t
    show discExtend f hf (alexanderStage (discConj f hf g (hmem g hg)) (hfix g hg))
      (t, f ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [discExtend_apply, alexanderStage_center _ _
      (hf.injective (by rw [apply_discConj f hf, h0])) t]

variable [T2Space S] {M : Set S}

/-- **The Alexander trick for a disc of a marked surface.**  A homeomorphism of `S` that moves
only points in the interior of a disc `D` whose marked points lie on its boundary circle moves
every set by an ambient isotopy. -/
theorem IsDisk.ambientIsotopic_image {D C : Set S} (hD : IsDisk D C) (hDo : IsOpen (D \ C))
    (hDM : D ∩ M ⊆ C) (g : S ≃ₜ S) (hg : ∀ x, x ∉ D \ C → g x = x) (A : Set S) :
    AmbientIsotopic M A (g '' A) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  obtain ⟨h, hc, h0, h1, hfix, -⟩ := exists_isotopy_of_isEmbedding_closedBall f hf hDo g hg
  refine ⟨h, hc, h0, fun t x hx => hfix t x fun hxD => hxD.2 (hDM ⟨hxD.1, hx⟩), ?_⟩
  rw [h1]

end MarkedSurface
