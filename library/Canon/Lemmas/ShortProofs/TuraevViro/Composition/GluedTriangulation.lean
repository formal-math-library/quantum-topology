/-
Two triangulated spaces glued along a common subcomplex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Amalgam
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Triangulation.StdSimplexMap
import Canon.Triangulation.Basic

/-!
# Gluing two triangulations along a common subcomplex

Let increasing maps of vertices make one complex a subcomplex of two triangulations, such that a
set of its vertices which spans a simplex in both is one of its simplices.  If a space is the
union of the two triangulated spaces and they meet exactly in the subcomplex, then it is
triangulated by the union of the two complexes, the vertices numbered in an order that extends
both orders.

## Main results

* `exists_glued_triangulation`: the triangulation of the union.
-/

noncomputable section

open Set Function Topology

namespace ShortProofs.TuraevViroExtended

variable {m n : ℕ} {f : Fin m → Fin n}

/-- An injective map of vertices keeps the coordinates. -/
theorem map_apply_injective (hf : Injective f) (x : stdSimplex ℝ (Fin m)) (i : Fin m) :
    stdSimplex.map f x (f i) = x i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single i]
  · exact fun j hj hne => absurd (hf (Finset.mem_filter.1 hj).2) hne
  · simp

/-- A point pushed forward has weight at images of vertices only. -/
theorem exists_of_map_ne_zero {x : stdSimplex ℝ (Fin m)} {i : Fin n}
    (h : stdSimplex.map f x i ≠ 0) : ∃ j, f j = i ∧ x j ≠ 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, (Finset.mem_filter.1 hj).2, hj'⟩

/-- The carrier of a point of a standard simplex. -/
def carrier (x : stdSimplex ℝ (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => x i ≠ 0

/-- The carrier consists of the vertices of nonzero weight. -/
theorem mem_carrier {x : stdSimplex ℝ (Fin m)} {i : Fin m} : i ∈ carrier x ↔ x i ≠ 0 := by
  classical
  simp [carrier]

/-- The carrier of a point is not empty. -/
theorem carrier_nonempty (x : stdSimplex ℝ (Fin m)) : (carrier x).Nonempty := by
  by_contra h
  have h0 : ∀ i, x i = 0 := fun i => by_contra fun hi => h ⟨i, mem_carrier.2 hi⟩
  exact one_ne_zero (α := ℝ) (x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => h0 i))

/-- An injective map of vertices carries carriers to carriers. -/
theorem carrier_map (hf : Injective f) (x : stdSimplex ℝ (Fin m)) :
    carrier (stdSimplex.map f x) = (carrier x).image f := by
  ext i
  rw [mem_carrier, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨j, hj, hx⟩ := exists_of_map_ne_zero h
    exact ⟨j, mem_carrier.2 hx, hj⟩
  · rintro ⟨j, hj, rfl⟩
    rw [map_apply_injective hf]
    exact mem_carrier.1 hj

/-- A point of a realisation is carried by a simplex. -/
theorem mem_stdRealization_iff (K : AbstractSimplicialComplex (Fin m))
    (x : stdSimplex ℝ (Fin m)) :
    (x : Fin m → ℝ) ∈ K.stdRealization ↔ carrier x ∈ K.faces := by
  simp only [AbstractSimplicialComplex.stdRealization, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, -, hx⟩
    exact (K.isRelLowerSet_faces hs).2
      (fun i hi => by_contra fun h => mem_carrier.1 hi (hx i h)) (carrier_nonempty x)
  · exact fun h => ⟨_, h, x.2, fun i hi => by_contra fun hx => hi (mem_carrier.2 hx)⟩

/-- A map of vertices that carries simplices into simplices carries realisations into
realisations. -/
theorem map_mem_stdRealization {K : AbstractSimplicialComplex (Fin m)}
    {L : AbstractSimplicialComplex (Fin n)} (hf : Injective f)
    (hK : ∀ s ∈ K.faces, s.image f ∈ L.faces) {x : stdSimplex ℝ (Fin m)}
    (hx : (x : Fin m → ℝ) ∈ K.stdRealization) :
    (stdSimplex.map f x : Fin n → ℝ) ∈ L.stdRealization := by
  rw [mem_stdRealization_iff, carrier_map hf]
  exact hK _ ((mem_stdRealization_iff K x).1 hx)

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

/-- **Two triangulations glued along a common subcomplex triangulate the union of the spaces.** -/
theorem exists_glued_triangulation [T2Space X] (TA : TriangulationB A) (TB : TriangulationB B)
    {c : ℕ} (C : AbstractSimplicialComplex (Fin c)) {a : Fin c → Fin TA.numVertices}
    {b : Fin c → Fin TB.numVertices} (ha : StrictMono a) (hb : StrictMono b)
    (hcommon : ∀ u : Finset (Fin c), u.image a ∈ TA.faces → u.image b ∈ TB.faces → u ∈ C.faces)
    {Φ : A → X} {Φ' : B → X} (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (hi : Injective Φ)
    (hi' : Injective Φ') (hcov : range Φ ∪ range Φ' = univ)
    (hmeet : ∀ x y, Φ (TA.toHomeomorph x) = Φ' (TB.toHomeomorph y) ↔
      ∃ z : stdSimplex ℝ (Fin c), (z : Fin c → ℝ) ∈ C.stdRealization ∧
        (stdSimplex.map a z : Fin TA.numVertices → ℝ) = x ∧
        (stdSimplex.map b z : Fin TB.numVertices → ℝ) = y) :
    ∃ (T : TriangulationB X) (f : Fin TA.numVertices → Fin T.numVertices)
      (g : Fin TB.numVertices → Fin T.numVertices),
      StrictMono f ∧ StrictMono g ∧ (∀ z, f (a z) = g (b z)) ∧
      (∀ x y, f x = g y → ∃ z, a z = x ∧ b z = y) ∧
      (∀ w, w ∈ range f ∨ w ∈ range g) ∧
      (∀ s, s ∈ T.faces ↔
        (∃ t ∈ TA.faces, t.image f = s) ∨ ∃ t ∈ TB.faces, t.image g = s) ∧
      (∀ (x : stdSimplex ℝ (Fin TA.numVertices))
        (hx : (x : Fin TA.numVertices → ℝ) ∈ TA.complex.stdRealization)
        (hy : (stdSimplex.map f x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
        T.toHomeomorph ⟨_, hy⟩ = Φ (TA.toHomeomorph ⟨_, hx⟩)) ∧
      (∀ (x : stdSimplex ℝ (Fin TB.numVertices))
        (hx : (x : Fin TB.numVertices → ℝ) ∈ TB.complex.stdRealization)
        (hy : (stdSimplex.map g x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
        T.toHomeomorph ⟨_, hy⟩ = Φ' (TB.toHomeomorph ⟨_, hx⟩)) ∧
      ∀ x y, ((∀ z, x < a z) → f x < g y) ∧ (0 < c → (∀ z, a z < x) → g y < f x) := by
  classical
  obtain ⟨r, f, g, hf, hg, hfg, hmeetv, hcovv, hlt⟩ := TuraevViro.Excision.exists_amalgam ha hb
  let L : AbstractSimplicialComplex (Fin r) :=
    { faces := {s | (∃ t ∈ TA.faces, t.image f = s) ∨ ∃ t ∈ TB.faces, t.image g = s}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨?_, fun u hus hu => ?_⟩
        · rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          exacts [(TA.nonempty_of_mem t ht).image f, (TB.nonempty_of_mem t ht).image g]
        · rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hus
            exact Or.inl ⟨t', TA.down_closed t ht t' ht' (Finset.image_nonempty.1 hu), rfl⟩
          · obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hus
            exact Or.inr ⟨t', TB.down_closed t ht t' ht' (Finset.image_nonempty.1 hu), rfl⟩
      singleton_mem := fun w => (hcovv w).elim
        (fun ⟨x, hx⟩ => Or.inl ⟨{x}, TA.singleton_mem x, by simp [hx]⟩)
        fun ⟨y, hy⟩ => Or.inr ⟨{y}, TB.singleton_mem y, by simp [hy]⟩ }
  have hA : ∀ s ∈ TA.complex.faces, s.image f ∈ L.faces := fun s hs => Or.inl ⟨s, hs, rfl⟩
  have hB : ∀ s ∈ TB.complex.faces, s.image g ∈ L.faces := fun s hs => Or.inr ⟨s, hs, rfl⟩
  -- points of a realisation as points of the standard simplex
  let pt : ∀ {k : ℕ} {K : AbstractSimplicialComplex (Fin k)},
      K.stdRealization → stdSimplex ℝ (Fin k) := fun {k} {K} x => ⟨x.1, by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact hx.1⟩
  have : CompactSpace TA.complex.stdRealization :=
    isCompact_iff_compactSpace.1 ((Set.toFinite TA.complex.faces).isCompact_biUnion fun s _ =>
      (isCompact_stdSimplex ℝ (Fin TA.numVertices)).of_isClosed_subset
        (by
          simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
          exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const))
        fun x hx => hx.1)
  have : CompactSpace TB.complex.stdRealization :=
    isCompact_iff_compactSpace.1 ((Set.toFinite TB.complex.faces).isCompact_biUnion fun s _ =>
      (isCompact_stdSimplex ℝ (Fin TB.numVertices)).of_isClosed_subset
        (by
          simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
          exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const))
        fun x hx => hx.1)
  let ι : TA.complex.stdRealization ⊕ TB.complex.stdRealization → L.stdRealization :=
    Sum.elim
      (fun x => ⟨_, map_mem_stdRealization hf.injective hA (x := pt x) x.2⟩)
      fun y => ⟨_, map_mem_stdRealization hg.injective hB (x := pt y) y.2⟩
  let q : TA.complex.stdRealization ⊕ TB.complex.stdRealization → X :=
    Sum.elim (fun x => Φ (TA.toHomeomorph x)) fun y => Φ' (TB.toHomeomorph y)
  have hιc : Continuous ι :=
    Continuous.sumElim
      ((continuous_subtype_val.comp ((stdSimplex.continuous_map f).comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _)
      ((continuous_subtype_val.comp ((stdSimplex.continuous_map g).comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _)
  have hqc : Continuous q :=
    Continuous.sumElim (hΦ.comp TA.toHomeomorph.continuous) (hΦ'.comp TB.toHomeomorph.continuous)
  have hqs : Surjective q := by
    intro w
    rcases hcov.ge (mem_univ w) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl (TA.toHomeomorph.symm x), congrArg Φ (TA.toHomeomorph.apply_symm_apply x)⟩
    · exact ⟨Sum.inr (TB.toHomeomorph.symm y), congrArg Φ' (TB.toHomeomorph.apply_symm_apply y)⟩
  have hιs : Surjective ι := by
    intro w
    have hw := (mem_stdRealization_iff L (pt w)).1 w.2
    rcases hw with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · have hx : (fun i => w.1 (f i)) ∈ stdSimplex ℝ (Fin TA.numVertices) := by
        refine ⟨fun i => (pt w).2.1 (f i), ?_⟩
        refine Eq.trans ?_ (pt w).2.2
        refine Fintype.sum_of_injective f hf.injective _ _ (fun i hi => ?_) fun i => rfl
        exact by_contra fun h => hi (by
          obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he.ge (mem_carrier.2 h))
          exact ⟨j, hj⟩)
      have hmap : stdSimplex.map f ⟨_, hx⟩ = pt w := by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ range f
        · obtain ⟨j, rfl⟩ := hi
          exact map_apply_injective hf.injective ⟨_, hx⟩ j
        · have h1 : stdSimplex.map f ⟨_, hx⟩ i = 0 := by_contra fun h =>
            hi (let ⟨j, hj, _⟩ := exists_of_map_ne_zero h; ⟨j, hj⟩)
          have h2 : pt w i = 0 := by_contra fun h => hi (by
            obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he.ge (mem_carrier.2 h))
            exact ⟨j, hj⟩)
          exact h1.trans h2.symm
      refine ⟨Sum.inl ⟨_, (mem_stdRealization_iff TA.complex ⟨_, hx⟩).2 ?_⟩,
        Subtype.ext (congrArg (fun v : stdSimplex ℝ (Fin r) => (v : Fin r → ℝ)) hmap)⟩
      have hc := carrier_map hf.injective (⟨_, hx⟩ : stdSimplex ℝ (Fin TA.numVertices))
      rw [hmap, ← he] at hc
      exact Finset.image_injective hf.injective hc ▸ ht
    · have hx : (fun i => w.1 (g i)) ∈ stdSimplex ℝ (Fin TB.numVertices) := by
        refine ⟨fun i => (pt w).2.1 (g i), ?_⟩
        refine Eq.trans ?_ (pt w).2.2
        refine Fintype.sum_of_injective g hg.injective _ _ (fun i hi => ?_) fun i => rfl
        exact by_contra fun h => hi (by
          obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he.ge (mem_carrier.2 h))
          exact ⟨j, hj⟩)
      have hmap : stdSimplex.map g ⟨_, hx⟩ = pt w := by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ range g
        · obtain ⟨j, rfl⟩ := hi
          exact map_apply_injective hg.injective ⟨_, hx⟩ j
        · have h1 : stdSimplex.map g ⟨_, hx⟩ i = 0 := by_contra fun h =>
            hi (let ⟨j, hj, _⟩ := exists_of_map_ne_zero h; ⟨j, hj⟩)
          have h2 : pt w i = 0 := by_contra fun h => hi (by
            obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he.ge (mem_carrier.2 h))
            exact ⟨j, hj⟩)
          exact h1.trans h2.symm
      refine ⟨Sum.inr ⟨_, (mem_stdRealization_iff TB.complex ⟨_, hx⟩).2 ?_⟩,
        Subtype.ext (congrArg (fun v : stdSimplex ℝ (Fin r) => (v : Fin r → ℝ)) hmap)⟩
      have hc := carrier_map hg.injective (⟨_, hx⟩ : stdSimplex ℝ (Fin TB.numVertices))
      rw [hmap, ← he] at hc
      exact Finset.image_injective hg.injective hc ▸ ht
  -- the two quotient maps have the same fibres
  have hmix : ∀ (x : TA.complex.stdRealization) (y : TB.complex.stdRealization),
      ι (Sum.inl x) = ι (Sum.inr y) ↔ q (Sum.inl x) = q (Sum.inr y) := by
    intro x y
    refine Iff.trans ⟨fun h => ?_, ?_⟩ (hmeet x y).symm
    · have he : stdSimplex.map f (pt x) = stdSimplex.map g (pt y) :=
        Subtype.ext (congrArg (fun v : L.stdRealization => v.1) h)
      have hc := congrArg carrier he
      rw [carrier_map hf.injective, carrier_map hg.injective] at hc
      have hsub : ∀ i ∈ carrier (pt x), i ∈ range a := fun i hi => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hc.le (Finset.mem_image_of_mem f hi))
        obtain ⟨z, hz, -⟩ := hmeetv i j hj.symm
        exact ⟨z, hz⟩
      let u : Finset (Fin c) := Finset.univ.filter fun z => a z ∈ carrier (pt x)
      have hua : u.image a = carrier (pt x) := by
        ext i
        refine ⟨fun hi => ?_, fun hi => ?_⟩
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
          exact (Finset.mem_filter.1 hz).2
        · obtain ⟨z, rfl⟩ := hsub i hi
          exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ z, hi⟩, rfl⟩
      have hub : u.image b = carrier (pt y) := by
        refine Finset.image_injective hg.injective ?_
        rw [← hc, ← hua, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun z _ => (hfg z).symm
      have hu : u ∈ C.faces := hcommon u
        (hua ▸ (mem_stdRealization_iff TA.complex (pt x)).1 x.2)
        (hub ▸ (mem_stdRealization_iff TB.complex (pt y)).1 y.2)
      have hz : (fun z => pt x (a z)) ∈ stdSimplex ℝ (Fin c) := by
        refine ⟨fun z => (pt x).2.1 _, ?_⟩
        refine Eq.trans ?_ (pt x).2.2
        exact Fintype.sum_of_injective a ha.injective _ _
          (fun i hi => by_contra fun h => hi (hsub i (mem_carrier.2 h))) fun i => rfl
      refine ⟨⟨_, hz⟩, ?_, ?_, ?_⟩
      · rw [mem_stdRealization_iff]
        convert hu using 1
        ext z
        simp only [mem_carrier, u, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      · funext i
        by_cases hi : i ∈ range a
        · obtain ⟨z, rfl⟩ := hi
          exact map_apply_injective ha.injective ⟨_, hz⟩ z
        · exact (by_contra fun h => hi (let ⟨j, hj, _⟩ := exists_of_map_ne_zero h; ⟨j, hj⟩) :
            stdSimplex.map a ⟨_, hz⟩ i = 0).trans
              (by_contra fun h => hi (hsub i (mem_carrier.2 (fun h0 => h h0.symm))))
      · funext i
        by_cases hi : i ∈ range b
        · obtain ⟨z, rfl⟩ := hi
          refine (map_apply_injective hb.injective ⟨_, hz⟩ z).trans ?_
          have := congrArg (fun v : stdSimplex ℝ (Fin r) => v (f (a z))) he
          simp only [map_apply_injective hf.injective] at this
          rw [hfg, map_apply_injective hg.injective] at this
          exact this
        · exact (by_contra fun h => hi (let ⟨j, hj, _⟩ := exists_of_map_ne_zero h; ⟨j, hj⟩) :
            stdSimplex.map b ⟨_, hz⟩ i = 0).trans (by_contra fun h => hi (by
              obtain ⟨z, -, hz'⟩ := Finset.mem_image.1
                (hub.ge (mem_carrier.2 fun h0 => h h0.symm))
              exact ⟨z, hz'⟩))
    · rintro ⟨z, -, hza, hzb⟩
      refine Subtype.ext ?_
      show (stdSimplex.map f (pt x) : Fin r → ℝ) = stdSimplex.map g (pt y)
      rw [show pt x = stdSimplex.map a z from Subtype.ext hza.symm,
        show pt y = stdSimplex.map b z from Subtype.ext hzb.symm,
        stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, show f ∘ a = g ∘ b from funext hfg]
  have hfib : ∀ u v, ι u = ι v ↔ q u = q v := by
    rintro (x | x) (y | y)
    · refine ⟨fun h => ?_, fun h => by rw [TA.toHomeomorph.injective (hi h)]⟩
      have he : pt x = pt y := Subtype.ext (funext fun i => by
        have := congrFun (congrArg Subtype.val h) (f i)
        exact (map_apply_injective hf.injective (pt x) i).symm.trans
          (this.trans (map_apply_injective hf.injective (pt y) i)))
      rw [show x = y from Subtype.ext (congrArg (fun v : stdSimplex ℝ _ => v.1) he)]
    · exact hmix x y
    · exact eq_comm.trans ((hmix y x).trans eq_comm)
    · refine ⟨fun h => ?_, fun h => by rw [TB.toHomeomorph.injective (hi' h)]⟩
      have he : pt x = pt y := Subtype.ext (funext fun i => by
        have := congrFun (congrArg Subtype.val h) (g i)
        exact (map_apply_injective hg.injective (pt x) i).symm.trans
          (this.trans (map_apply_injective hg.injective (pt y) i)))
      rw [show x = y from Subtype.ext (congrArg (fun v : stdSimplex ℝ _ => v.1) he)]
  have hqι := IsQuotientMap.of_compact_t2 hιc hιs
  have hqq := IsQuotientMap.of_compact_t2 hqc hqs
  let G : L.stdRealization ≃ₜ X := hqι.homeomorphOfKerEq hqq hfib
  refine ⟨TriangulationB.ofHomeomorph L G, f, g, hf, hg, hfg, hmeetv, hcovv, fun s => Iff.rfl,
    fun x hx hy => ?_, fun x hx hy => ?_, hlt⟩
  · exact IsQuotientMap.homeomorphOfKerEq_apply hqι hqq hfib (Sum.inl ⟨_, hx⟩)
  · exact IsQuotientMap.homeomorphOfKerEq_apply hqι hqq hfib (Sum.inr ⟨_, hx⟩)

end ShortProofs.TuraevViroExtended
