/-
The disjoint union of two triangulations and of two surfaces closed by discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Merge
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Triangulation.StdSimplexMap
import Canon.Triangulation.Basic

/-!
# Disjoint unions of triangulations and of closures by discs

Two triangulated spaces with monotone keys on their vertices make a triangulation of their
disjoint union whose vertices are numbered by the merge of the two orders.  Two surfaces closed
by discs that lie in a complex as subcomplexes without a common vertex covering it make a surface
closed by discs on it, which is their disjoint union.

## Main results

* `ShortProofs.TuraevViro.exists_sum_triangulation`: the triangulation of the union.
* `ShortProofs.TuraevViro.exists_unionClosure`: the surface closed by discs of the union.
-/

noncomputable section

open Set Function

namespace ShortProofs.TuraevViro

open PreAbstractSimplicialComplex
open _root_.TuraevViro

section Realisation

variable {m n : ℕ} {f : Fin m → Fin n}

/-- An injective map of vertices keeps the coordinates of a point. -/
theorem map_coordinate (hf : Injective f) (x : stdSimplex ℝ (Fin m)) (i : Fin m) :
    stdSimplex.map f x (f i) = x i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single i]
  · exact fun j hj hne => absurd (hf (Finset.mem_filter.1 hj).2) hne
  · simp

/-- A point pushed forward vanishes away from the images of the vertices. -/
theorem map_coordinate_eq_zero (x : stdSimplex ℝ (Fin m)) {i : Fin n} (hi : i ∉ range f) :
    stdSimplex.map f x i = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun j hj => absurd ⟨j, (Finset.mem_filter.1 hj).2⟩ hi

/-- A point that vanishes outside the image of a face comes from a point of that face. -/
theorem exists_map_eq_of_vanishes (hf : Injective f) {t : Finset (Fin m)} {w : Fin n → ℝ}
    (hw : w ∈ AbstractSimplicialComplex.closedFace (t.image f)) :
    ∃ x : stdSimplex ℝ (Fin m), (x : Fin m → ℝ) ∈ AbstractSimplicialComplex.closedFace t ∧
      (stdSimplex.map f x : Fin n → ℝ) = w := by
  have hzero : ∀ i, i ∉ range f → w i = 0 := fun i hi => hw.2 i fun h => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact hi ⟨j, hj⟩
  have hx : (fun i => w (f i)) ∈ stdSimplex ℝ (Fin m) :=
    ⟨fun i => hw.1.1 (f i),
      (Fintype.sum_of_injective f hf _ _ (fun i hi => hzero i hi) fun i => rfl).trans hw.1.2⟩
  refine ⟨⟨_, hx⟩, ⟨hx, fun i hi => hw.2 (f i) fun h => ?_⟩, funext fun i => ?_⟩
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h
    exact hi (hf he ▸ hj)
  · by_cases hi : i ∈ range f
    · obtain ⟨j, rfl⟩ := hi
      exact map_coordinate hf ⟨_, hx⟩ j
    · exact (map_coordinate_eq_zero _ hi).trans (hzero i hi).symm

/-- A point of a face goes to a point of the image of the face. -/
theorem map_mem_closedFace (hf : Injective f) {t : Finset (Fin m)} {x : stdSimplex ℝ (Fin m)}
    (hx : (x : Fin m → ℝ) ∈ AbstractSimplicialComplex.closedFace t) :
    (stdSimplex.map f x : Fin n → ℝ) ∈ AbstractSimplicialComplex.closedFace (t.image f) := by
  refine ⟨(stdSimplex.map f x).2, fun i hi => ?_⟩
  by_cases h : i ∈ range f
  · obtain ⟨j, rfl⟩ := h
    exact (map_coordinate hf x j).trans (hx.2 j fun hj => hi (Finset.mem_image_of_mem f hj))
  · exact map_coordinate_eq_zero x h

/-- The realisation of a finite complex is compact. -/
theorem isCompact_realisation (F : Set (Finset (Fin n))) :
    IsCompact (⋃ s ∈ F, AbstractSimplicialComplex.closedFace s) :=
  (Set.toFinite F).isCompact_biUnion fun s _ =>
    (isCompact_stdSimplex ℝ (Fin n)).of_isClosed_subset
      (by
        simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
        exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const))
      fun x hx => hx.1

end Realisation

section Triangulation

variable {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]

/-- **Two triangulations triangulate the disjoint union**, on their complexes, with the vertices
merged by the keys. -/
theorem exists_sum_triangulation (TA : TriangulationB A) (TB : TriangulationB B)
    (e : A ⊕ B ≃ₜ Z) {κA : Fin TA.numVertices → ℕ} {κB : Fin TB.numVertices → ℕ}
    (hκA : Monotone κA) (hκB : Monotone κB) :
    ∃ (T : TriangulationB Z) (f : Fin TA.numVertices → Fin T.numVertices)
      (g : Fin TB.numVertices → Fin T.numVertices),
      StrictMono f ∧ StrictMono g ∧ ((∀ x y, f x ≠ g y) ∧ ∀ x y, f x < g y ↔ κA x ≤ κB y) ∧
      (∀ w, w ∈ range f ∨ w ∈ range g) ∧
      (∀ s, s ∈ T.faces ↔
        (∃ t ∈ TA.faces, t.image f = s) ∨ ∃ t ∈ TB.faces, t.image g = s) ∧
      (∀ (x : stdSimplex ℝ (Fin TA.numVertices))
        (hx : (x : Fin TA.numVertices → ℝ) ∈ TA.complex.stdRealization)
        (hy : (stdSimplex.map f x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
        T.toHomeomorph ⟨_, hy⟩ = e (Sum.inl (TA.toHomeomorph ⟨_, hx⟩))) ∧
      ∀ (x : stdSimplex ℝ (Fin TB.numVertices))
        (hx : (x : Fin TB.numVertices → ℝ) ∈ TB.complex.stdRealization)
        (hy : (stdSimplex.map g x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
        T.toHomeomorph ⟨_, hy⟩ = e (Sum.inr (TB.toHomeomorph ⟨_, hx⟩)) := by
  classical
  obtain ⟨f, g, hf, hg, hdis, hcov, hord⟩ := exists_merge hκA hκB
  let L : AbstractSimplicialComplex (Fin (TA.numVertices + TB.numVertices)) :=
    { faces := {s | (∃ t ∈ TA.faces, t.image f = s) ∨ ∃ t ∈ TB.faces, t.image g = s}
      isRelLowerSet_faces := by
        rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · refine ⟨(TA.nonempty_of_mem t ht).image f, fun u hus hu => ?_⟩
          obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hus
          exact Or.inl ⟨t', TA.down_closed t ht t' ht' (Finset.image_nonempty.1 hu), rfl⟩
        · refine ⟨(TB.nonempty_of_mem t ht).image g, fun u hus hu => ?_⟩
          obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hus
          exact Or.inr ⟨t', TB.down_closed t ht t' ht' (Finset.image_nonempty.1 hu), rfl⟩
      singleton_mem := fun w => (hcov w).elim
        (fun ⟨x, hx⟩ => Or.inl ⟨{x}, TA.singleton_mem x, by simp [hx]⟩)
        fun ⟨y, hy⟩ => Or.inr ⟨{y}, TB.singleton_mem y, by simp [hy]⟩ }
  let RA := ↥(⋃ s ∈ TA.faces, AbstractSimplicialComplex.closedFace s)
  let RB := ↥(⋃ s ∈ TB.faces, AbstractSimplicialComplex.closedFace s)
  let ptA : RA → stdSimplex ℝ (Fin TA.numVertices) := fun x => ⟨x.1, by
    obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2
    exact hx.1⟩
  let ptB : RB → stdSimplex ℝ (Fin TB.numVertices) := fun x => ⟨x.1, by
    obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2
    exact hx.1⟩
  have hA : ∀ x : RA, (stdSimplex.map f (ptA x) : Fin _ → ℝ) ∈ L.stdRealization := fun x => by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact mem_iUnion₂.2 ⟨_, Or.inl ⟨s, hs, rfl⟩, map_mem_closedFace hf.injective hx⟩
  have hB : ∀ x : RB, (stdSimplex.map g (ptB x) : Fin _ → ℝ) ∈ L.stdRealization := fun x => by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact mem_iUnion₂.2 ⟨_, Or.inr ⟨s, hs, rfl⟩, map_mem_closedFace hg.injective hx⟩
  let ι : RA ⊕ RB → L.stdRealization :=
    Sum.elim (fun x => ⟨_, hA x⟩) fun x => ⟨_, hB x⟩
  have hιc : Continuous ι := Continuous.sumElim
    ((continuous_subtype_val.comp ((stdSimplex.continuous_map f).comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _)
    ((continuous_subtype_val.comp ((stdSimplex.continuous_map g).comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _)
  have hcross : ∀ (x : RA) (y : RB), ι (Sum.inl x) ≠ ι (Sum.inr y) := fun x y h => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((ptA x).2.2.trans_ne (one_ne_zero (α := ℝ)))
    have h' := congrFun (congrArg Subtype.val h) (f i)
    change stdSimplex.map f (ptA x) (f i) = stdSimplex.map g (ptB y) (f i) at h'
    rw [map_coordinate hf.injective, map_coordinate_eq_zero _ (by
      rintro ⟨j, hj⟩
      exact hdis i j hj.symm)] at h'
    exact hi h'
  have hιi : Injective ι := by
    rintro (x | x) (y | y) h
    · refine congrArg Sum.inl (Subtype.ext (funext fun i => ?_))
      have h' := congrFun (congrArg Subtype.val h) (f i)
      exact ((map_coordinate hf.injective (ptA x) i).symm.trans h').trans
        (map_coordinate hf.injective (ptA y) i)
    · exact (hcross x y h).elim
    · exact (hcross y x h.symm).elim
    · refine congrArg Sum.inr (Subtype.ext (funext fun i => ?_))
      have h' := congrFun (congrArg Subtype.val h) (g i)
      exact ((map_coordinate hg.injective (ptB x) i).symm.trans h').trans
        (map_coordinate hg.injective (ptB y) i)
  have hιs : Surjective ι := by
    rintro ⟨w, hw⟩
    obtain ⟨s, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, hws⟩ := mem_iUnion₂.1 hw
    · obtain ⟨x, hxt, hx⟩ := exists_map_eq_of_vanishes hf.injective hws
      exact ⟨Sum.inl ⟨_, mem_iUnion₂.2 ⟨t, ht, hxt⟩⟩, Subtype.ext hx⟩
    · obtain ⟨x, hxt, hx⟩ := exists_map_eq_of_vanishes hg.injective hws
      exact ⟨Sum.inr ⟨_, mem_iUnion₂.2 ⟨t, ht, hxt⟩⟩, Subtype.ext hx⟩
  have : CompactSpace RA := isCompact_iff_compactSpace.1 (isCompact_realisation TA.faces)
  have : CompactSpace RB := isCompact_iff_compactSpace.1 (isCompact_realisation TB.faces)
  let G : RA ⊕ RB ≃ₜ L.stdRealization := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ι ⟨hιi, hιs⟩) hιc
  refine ⟨TriangulationB.ofHomeomorph L
      (G.symm.trans ((TA.toHomeomorph.sumCongr TB.toHomeomorph).trans e)),
    f, g, hf, hg, ⟨hdis, hord⟩, hcov, fun s => Iff.rfl, fun x hx hy => ?_, fun x hx hy => ?_⟩
  · have h : G (Sum.inl (⟨_, hx⟩ : RA)) = ⟨_, hy⟩ := rfl
    show e ((TA.toHomeomorph.sumCongr TB.toHomeomorph) (G.symm ⟨_, hy⟩)) = _
    rw [← h, G.symm_apply_apply]
    rfl
  · have h : G (Sum.inr (⟨_, hx⟩ : RB)) = ⟨_, hy⟩ := rfl
    show e ((TA.toHomeomorph.sumCongr TB.toHomeomorph) (G.symm ⟨_, hy⟩)) = _
    rw [← h, G.symm_apply_apply]
    rfl

end Triangulation

section Cycles

variable {α β γ : Type*}

/-- A conjugated permutation has the carried cycles. -/
theorem sameCycle_permCongr_iff (e : α ≃ γ) (σ : Equiv.Perm α) (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have h : ∀ i : ℤ, ((e.permCongr σ) ^ i) (e x) = e ((σ ^ i) x) := fun i => by
    rw [show (e.permCongr σ) ^ i = e.permCongr (σ ^ i) from (map_zpow e.permCongrHom σ i).symm,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact exists_congr fun i => by rw [h, e.apply_eq_iff_eq]

/-- The powers of a permutation of a sum given by permutations of the summands. -/
theorem sumCongr_zpow (σ : Equiv.Perm α) (τ : Equiv.Perm β) (i : ℤ) :
    (Equiv.Perm.sumCongr σ τ) ^ i = Equiv.Perm.sumCongr (σ ^ i) (τ ^ i) :=
  (map_zpow (Equiv.Perm.sumCongrHom α β) (σ, τ) i).symm

/-- The cycles of a permutation of a sum given by permutations of the summands. -/
theorem sameCycle_sumCongr_iff (σ : Equiv.Perm α) (τ : Equiv.Perm β) (x y : α ⊕ β) :
    (Equiv.Perm.sumCongr σ τ).SameCycle x y ↔
      (∃ a a', x = Sum.inl a ∧ y = Sum.inl a' ∧ σ.SameCycle a a') ∨
        ∃ b b', x = Sum.inr b ∧ y = Sum.inr b' ∧ τ.SameCycle b b' := by
  rcases x with a | b
  · refine ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
    · rw [sumCongr_zpow] at hi
      exact Or.inl ⟨a, (σ ^ i) a, rfl, hi.symm, i, rfl⟩
    · rintro (⟨c, c', hc, rfl, i, rfl⟩ | ⟨_, _, hc, -⟩)
      · cases hc
        exact ⟨i, by rw [sumCongr_zpow]; rfl⟩
      · exact (Sum.inl_ne_inr hc).elim
  · refine ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
    · rw [sumCongr_zpow] at hi
      exact Or.inr ⟨b, (τ ^ i) b, rfl, hi.symm, i, rfl⟩
    · rintro (⟨_, _, hc, -⟩ | ⟨c, c', hc, rfl, i, rfl⟩)
      · exact (Sum.inr_ne_inl hc).elim
      · cases hc
        exact ⟨i, by rw [sumCongr_zpow]; rfl⟩

end Cycles

section Closure

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- **Two surfaces closed by discs make the closure of their disjoint union.** -/
theorem exists_unionClosure (S₁ : DiscClosure K₁ P₁ v₁) (S₂ : DiscClosure K₂ P₂ v₂)
    (hi₁ : StrictMono i₁) (hi₂ : StrictMono i₂) (hdis : ∀ x y, i₁ x ≠ i₂ y)
    (hcov : ∀ x, x ∈ range i₁ ∨ x ∈ range i₂)
    (hfaces : ∀ s, s ∈ K.faces ↔
      (∃ a ∈ K₁.faces, a.image i₁ = s) ∨ ∃ b ∈ K₂.faces, b.image i₂ = s)
    (horient₁ : ∀ t : K₁.OrdTriangle,
      ![i₁ t.1.1, i₁ t.1.2.1, i₁ t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁)
    (horient₂ : ∀ t : K₂.OrdTriangle,
      ![i₂ t.1.1, i₂ t.1.2.1, i₂ t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₂)
    (hj : Bijective (Sum.elim j₁ j₂)) (hv₁ : ∀ a, v (j₁ a) = i₁ (v₁ a))
    (hv₂ : ∀ b, v (j₂ b) = i₂ (v₂ b)) :
    ∃ S : DiscClosure K P v, IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂ := by
  classical
  have hmem₁ : ∀ s ∈ K₁.faces, s.image i₁ ∈ K.faces := fun s hs =>
    (hfaces _).2 (Or.inl ⟨s, hs, rfl⟩)
  have hmem₂ : ∀ s ∈ K₂.faces, s.image i₂ ∈ K.faces := fun s hs =>
    (hfaces _).2 (Or.inr ⟨s, hs, rfl⟩)
  let md₁ : K₁.Dart → K.Dart := fun d =>
    ⟨(i₁ d.1.1, i₁ d.1.2), fun e => d.2.1 (hi₁.injective e), by simpa using hmem₁ _ d.2.2⟩
  let md₂ : K₂.Dart → K.Dart := fun d =>
    ⟨(i₂ d.1.1, i₂ d.1.2), fun e => d.2.1 (hi₂.injective e), by simpa using hmem₂ _ d.2.2⟩
  let mt₁ : K₁.OrdTriangle → K.OrdTriangle := RelativeComplex.mapTriangle i₁ hi₁ hmem₁
  let mt₂ : K₂.OrdTriangle → K.OrdTriangle := RelativeComplex.mapTriangle i₂ hi₂ hmem₂
  have hmd : Bijective (Sum.elim md₁ md₂) := by
    refine ⟨?_, ?_⟩
    · refine Injective.sumElim ?_ ?_ fun a b h => hdis _ _ (congrArg (fun x : K.Dart => x.1.1) h)
      · exact fun a b h => Subtype.ext (Prod.ext
          (hi₁.injective (congrArg (fun x : K.Dart => x.1.1) h))
          (hi₁.injective (congrArg (fun x : K.Dart => x.1.2) h)))
      · exact fun a b h => Subtype.ext (Prod.ext
          (hi₂.injective (congrArg (fun x : K.Dart => x.1.1) h))
          (hi₂.injective (congrArg (fun x : K.Dart => x.1.2) h)))
    · rintro ⟨⟨a, b⟩, hab, hd⟩
      rcases (hfaces _).1 hd with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_self a {b}))
        obtain ⟨y, hy, rfl⟩ :=
          Finset.mem_image.1 (he.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        refine ⟨Sum.inl ⟨(x, y), fun e => hab (congrArg i₁ e), ?_⟩, rfl⟩
        rwa [show ({x, y} : Finset (Fin n₁)) = u from Finset.image_injective hi₁.injective
          ((Finset.image_insert i₁ x {y}).trans (by rw [Finset.image_singleton, he]))]
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_self a {b}))
        obtain ⟨y, hy, rfl⟩ :=
          Finset.mem_image.1 (he.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        refine ⟨Sum.inr ⟨(x, y), fun e => hab (congrArg i₂ e), ?_⟩, rfl⟩
        rwa [show ({x, y} : Finset (Fin n₂)) = u from Finset.image_injective hi₂.injective
          ((Finset.image_insert i₂ x {y}).trans (by rw [Finset.image_singleton, he]))]
  have hmt : Bijective (Sum.elim mt₁ mt₂) := by
    refine ⟨?_, ?_⟩
    · refine Injective.sumElim ?_ ?_ fun a b h =>
        hdis _ _ (congrArg (fun x : K.OrdTriangle => x.1.1) h)
      · intro a b h
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
        exacts [hi₁.injective (congrArg (fun x : K.OrdTriangle => x.1.1) h),
          hi₁.injective (congrArg (fun x : K.OrdTriangle => x.1.2.1) h),
          hi₁.injective (congrArg (fun x : K.OrdTriangle => x.1.2.2) h)]
      · intro a b h
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
        exacts [hi₂.injective (congrArg (fun x : K.OrdTriangle => x.1.1) h),
          hi₂.injective (congrArg (fun x : K.OrdTriangle => x.1.2.1) h),
          hi₂.injective (congrArg (fun x : K.OrdTriangle => x.1.2.2) h)]
    · rintro ⟨⟨a, b, c⟩, hab, hbc, hd⟩
      rcases (hfaces _).1 hd with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_self a {b, c}))
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
          (he.ge (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})))
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))
        refine ⟨Sum.inl ⟨(x, y, z), hi₁.lt_iff_lt.1 hab, hi₁.lt_iff_lt.1 hbc, ?_⟩, rfl⟩
        rwa [show ({x, y, z} : Finset (Fin n₁)) = u from Finset.image_injective hi₁.injective
          (by rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, he])]
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_self a {b, c}))
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
          (he.ge (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})))
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))
        refine ⟨Sum.inr ⟨(x, y, z), hi₂.lt_iff_lt.1 hab, hi₂.lt_iff_lt.1 hbc, ?_⟩, rfl⟩
        rwa [show ({x, y, z} : Finset (Fin n₂)) = u from Finset.image_injective hi₂.injective
          (by rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, he])]
  let eD : K₁.Dart ⊕ K₂.Dart ≃ K.Dart := Equiv.ofBijective _ hmd
  let eF : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) → K.OrdTriangle ⊕ ι :=
    Sum.elim (Sum.map mt₁ j₁) (Sum.map mt₂ j₂)
  have hF : Injective eF := by
    rintro ((t | a) | (t | a)) ((t' | a') | (t' | a')) h <;> simp [eF] at h
    all_goals first
      | exact congrArg (fun z => Sum.inl (Sum.inl z)) (Sum.inl_injective
          (hmt.1 (a₁ := Sum.inl t) (a₂ := Sum.inl t') h))
      | exact congrArg (fun z => Sum.inr (Sum.inl z)) (Sum.inr_injective
          (hmt.1 (a₁ := Sum.inr t) (a₂ := Sum.inr t') h))
      | exact congrArg (fun z => Sum.inl (Sum.inr z)) (Sum.inl_injective
          (hj.1 (a₁ := Sum.inl a) (a₂ := Sum.inl a') h))
      | exact congrArg (fun z => Sum.inr (Sum.inr z)) (Sum.inr_injective
          (hj.1 (a₁ := Sum.inr a) (a₂ := Sum.inr a') h))
      | exact absurd (hmt.1 (a₁ := Sum.inl t) (a₂ := Sum.inr t') h) Sum.inl_ne_inr
      | exact absurd (hmt.1 (a₁ := Sum.inr t) (a₂ := Sum.inl t') h) Sum.inr_ne_inl
      | exact absurd (hj.1 (a₁ := Sum.inl a) (a₂ := Sum.inr a') h) Sum.inl_ne_inr
      | exact absurd (hj.1 (a₁ := Sum.inr a) (a₂ := Sum.inl a') h) Sum.inr_ne_inl
  let rot : Equiv.Perm K.Dart := eD.permCongr (Equiv.Perm.sumCongr S₁.rot S₂.rot)
  have hflip : Dart.flip K = eD.permCongr (Equiv.Perm.sumCongr (Dart.flip K₁) (Dart.flip K₂)) := by
    refine Equiv.ext fun d => ?_
    obtain ⟨d, rfl⟩ := eD.surjective d
    rw [Equiv.permCongr_apply, eD.symm_apply_apply]
    rcases d with d | d <;> rfl
  have hwalk : rot⁻¹ * Dart.flip K = eD.permCongr
      (Equiv.Perm.sumCongr (S₁.rot⁻¹ * Dart.flip K₁) (S₂.rot⁻¹ * Dart.flip K₂)) := by
    rw [hflip, ← Equiv.Perm.sumCongr_mul, ← Equiv.Perm.sumCongr_inv]
    exact ((map_mul eD.permCongrHom _ _).trans
      (congrArg (· * _) (map_inv eD.permCongrHom _))).symm
  have happ : ∀ (σ : Equiv.Perm (K₁.Dart ⊕ K₂.Dart)) (x), eD.permCongr σ (eD x) = eD (σ x) :=
    fun σ x => by rw [Equiv.permCongr_apply, eD.symm_apply_apply]
  let face : K.Dart → K.OrdTriangle ⊕ ι := fun d => eF (Sum.map S₁.face S₂.face (eD.symm d))
  have hface : ∀ x, face (eD x) = eF (Sum.map S₁.face S₂.face x) := fun x => by
    simp only [face, eD.symm_apply_apply]
  let eJ : ι₁ ⊕ ι₂ ≃ ι := Equiv.ofBijective _ hj
  have hside₁ : ∀ (t : K₁.OrdTriangle) (b : Bool) (i : Fin 3),
      (mt₁ t).side b i = eD (Sum.inl (t.side b i)) := fun t b i => by
    cases b <;> fin_cases i <;> rfl
  have hside₂ : ∀ (t : K₂.OrdTriangle) (b : Bool) (i : Fin 3),
      (mt₂ t).side b i = eD (Sum.inr (t.side b i)) := fun t b i => by
    cases b <;> fin_cases i <;> rfl
  let S : DiscClosure K P v :=
    { rot := rot
      face := face
      discBase := fun j => eD (Sum.map S₁.discBase S₂.discBase (eJ.symm j))
      vert_surjective := fun x => by
        rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · obtain ⟨d, hd⟩ := S₁.vert_surjective y
          exact ⟨eD (Sum.inl d), congrArg i₁ hd⟩
        · obtain ⟨d, hd⟩ := S₂.vert_surjective y
          exact ⟨eD (Sum.inr d), congrArg i₂ hd⟩
      card_le_three := fun s hs => by
        rcases (hfaces s).1 hs with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        exacts [Finset.card_image_le.trans (S₁.card_le_three a ha),
          Finset.card_image_le.trans (S₂.card_le_three a ha)]
      vert_eq_iff := fun d d' => by
        obtain ⟨d, rfl⟩ := eD.surjective d
        obtain ⟨d', rfl⟩ := eD.surjective d'
        rw [sameCycle_permCongr_iff, sameCycle_sumCongr_iff]
        rcases d with a | b <;> rcases d' with a' | b'
        · exact (hi₁.injective.eq_iff.trans (S₁.vert_eq_iff a a')).trans
            ⟨fun h => Or.inl ⟨a, a', rfl, rfl, h⟩, by simp⟩
        · exact iff_of_false (hdis _ _) (by simp)
        · exact iff_of_false (fun h => hdis _ _ h.symm) (by simp)
        · exact (hi₂.injective.eq_iff.trans (S₂.vert_eq_iff b b')).trans
            ⟨fun h => Or.inr ⟨b, b', rfl, rfl, h⟩, by simp⟩
      face_eq_iff := fun d d' => by
        obtain ⟨d, rfl⟩ := eD.surjective d
        obtain ⟨d', rfl⟩ := eD.surjective d'
        rw [hwalk, sameCycle_permCongr_iff, sameCycle_sumCongr_iff, hface, hface, hF.eq_iff]
        rcases d with a | b <;> rcases d' with a' | b' <;>
          simp [S₁.face_eq_iff, S₂.face_eq_iff]
      face_side := fun t => by
        obtain ⟨t | t, rfl⟩ := hmt.2 t
        · simp only [Sum.elim_inl]
          refine (congrArg (fun b => face ((mt₁ t).side b 0))
            (decide_eq_decide.2 (horient₁ t) :
              _ = decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁))).trans ?_
          rw [hside₁, hface]
          exact congrArg (Sum.map mt₁ j₁) (S₁.face_side t)
        · simp only [Sum.elim_inr]
          refine (congrArg (fun b => face ((mt₂ t).side b 0))
            (decide_eq_decide.2 (horient₂ t) :
              _ = decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₂))).trans ?_
          rw [hside₂, hface]
          exact congrArg (Sum.map mt₂ j₂) (S₂.face_side t)
      next_side := fun t i => by
        rw [hwalk]
        obtain ⟨t | t, rfl⟩ := hmt.2 t
        · simp only [Sum.elim_inl]
          refine (congrArg (fun b => eD.permCongr _ ((mt₁ t).side b i))
            (decide_eq_decide.2 (horient₁ t) :
              _ = decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁))).trans (Eq.trans ?_ (congrArg
            (fun b => (mt₁ t).side b (i + 1)) (decide_eq_decide.2 (horient₁ t) :
              _ = decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁))).symm)
          rw [hside₁, hside₁, happ]
          exact congrArg (fun z => eD (Sum.inl z)) (S₁.next_side t i)
        · simp only [Sum.elim_inr]
          refine (congrArg (fun b => eD.permCongr _ ((mt₂ t).side b i))
            (decide_eq_decide.2 (horient₂ t) :
              _ = decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₂))).trans (Eq.trans ?_ (congrArg
            (fun b => (mt₂ t).side b (i + 1)) (decide_eq_decide.2 (horient₂ t) :
              _ = decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₂))).symm)
          rw [hside₂, hside₂, happ]
          exact congrArg (fun z => eD (Sum.inr z)) (S₂.next_side t i)
      face_discBase := fun j => by
        obtain ⟨j, rfl⟩ := eJ.surjective j
        rw [eJ.symm_apply_apply, hface]
        rcases j with a | b
        exacts [congrArg (Sum.map mt₁ j₁) (S₁.face_discBase a),
          congrArg (Sum.map mt₂ j₂) (S₂.face_discBase b)]
      vert_discBase := fun j => by
        obtain ⟨j, rfl⟩ := eJ.surjective j
        rw [eJ.symm_apply_apply]
        rcases j with a | b
        exacts [(congrArg i₁ (S₁.vert_discBase a)).trans (hv₁ a).symm,
          (congrArg i₂ (S₂.vert_discBase b)).trans (hv₂ b).symm]
      disc_vertex_inj := fun d d' j j' h h' he => by
        obtain ⟨d, rfl⟩ := eD.surjective d
        obtain ⟨d', rfl⟩ := eD.surjective d'
        rw [hface] at h h'
        rcases d with a | b <;> rcases d' with a' | b'
        · rcases hf : S₁.face a with t | l <;> simp [eF, hf] at h
          rcases hf' : S₁.face a' with t' | l' <;> simp [eF, hf'] at h'
          rw [S₁.disc_vertex_inj a a' l l' hf hf' (hi₁.injective he)]
        · exact (hdis _ _ he).elim
        · exact (hdis _ _ he.symm).elim
        · rcases hf : S₂.face b with t | l <;> simp [eF, hf] at h
          rcases hf' : S₂.face b' with t' | l' <;> simp [eF, hf'] at h'
          rw [S₂.disc_vertex_inj b b' l l' hf hf' (hi₂.injective he)]
      disc_opposite := fun d j h => by
        obtain ⟨d, rfl⟩ := eD.surjective d
        rw [hface] at h
        have hs : (eD d).swap = eD (Sum.map Dart.swap Dart.swap d) := by
          rcases d with a | b <;> rfl
        rw [hs, hface]
        rcases d with a | b
        · rcases hf : S₁.face a with t | l <;> simp [eF, hf] at h
          obtain ⟨t, ht⟩ := S₁.disc_opposite a l hf
          exact ⟨mt₁ t, congrArg (Sum.map mt₁ j₁) ht⟩
        · rcases hf : S₂.face b with t | l <;> simp [eF, hf] at h
          obtain ⟨t, ht⟩ := S₂.disc_opposite b l hf
          exact ⟨mt₂ t, congrArg (Sum.map mt₂ j₂) ht⟩ }
  refine ⟨S, ⟨⟨hi₁, hmem₁, horient₁, fun d d' hd => ?_, fun a => ?_⟩,
    ⟨hi₂, hmem₂, horient₂, fun d d' hd => ?_, fun b => ?_⟩, hdis,
    fun s hs => (hfaces s).1 hs, hj⟩⟩
  · rw [show d' = eD (Sum.inl d) from Subtype.ext hd]
    show (eD.permCongr _ _).1 = _
    rw [happ]
    rfl
  · show (eD (Sum.map S₁.discBase S₂.discBase (eJ.symm (eJ (Sum.inl a))))).1 = _
    rw [eJ.symm_apply_apply]
    rfl
  · rw [show d' = eD (Sum.inr d) from Subtype.ext hd]
    show (eD.permCongr _ _).1 = _
    rw [happ]
    rfl
  · show (eD (Sum.map S₁.discBase S₂.discBase (eJ.symm (eJ (Sum.inr b))))).1 = _
    rw [eJ.symm_apply_apply]
    rfl

end Closure

end ShortProofs.TuraevViro
