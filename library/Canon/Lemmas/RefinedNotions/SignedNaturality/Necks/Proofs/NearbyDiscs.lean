/-
The signed counts of discs near a path whose discs have positive index.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedMatching
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularDisc
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.NearbyDiscs

/-!
# Signed counts near a path whose discs have positive index

On a diagram with one basepoint let the non-constant discs of a path of the data have index at least
one, between generators in a set that is closed under classes of discs.  Where its discs of index
one between two of these generators are regular, nearby paths have the same signed numbers of them
in each class, for every system of orientations of the discs of all tame paths.  So the signed
numbers of all discs of index one agree too, with any weights of the classes.

## Main results

* `RefinedNotions.SignedNaturality.eventually_finsum_diskSign_eq`: the signed counts of all classes.
* `RefinedNotions.SignedNaturality.eventually_levelCount_eq`: the signed counts with weights.
* `RefinedNotions.SignedNaturality.eventually_forall_levelCount_eq`: those near a long neck.
-/

open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
  FloerAnalysis.Stab
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Orientation (IsTamedPath)
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Classes

variable {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E] {d : ℕ}
  {α β : Fin d → Circle → E} {x y : Gen α β}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace E d)}

/-- Finitely many discs in finitely many classes of a kind are finitely many discs of this kind. -/
theorem finite_disc_of_kind {Q : Cls α β x y → Prop}
    (hC : {φ : Cls α β x y | IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧ Q φ ∧
      (Orbits α β P φ).Nonempty}.Finite)
    (hf : ∀ φ : Cls α β x y, IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 → Q φ →
      (Orbits α β P φ).Finite) :
    Finite {t : Disc α β P x y // Q t.1.1} := by
  set F := {φ : Cls α β x y | IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧ Q φ ∧
    (Orbits α β P φ).Nonempty}
  have := hC.to_subtype
  have := fun φ : F => (hf φ.1 φ.2.1 φ.2.2.1).to_subtype
  exact Finite.of_surjective (fun t : Σ φ : F, Orbits α β P φ.1 =>
    (⟨⟨⟨t.1.1, t.1.2.1⟩, t.2⟩, t.1.2.2.1⟩ : {t : Disc α β P x y // Q t.1.1}))
    fun t => ⟨⟨⟨t.1.1.1, t.1.1.2, t.2, ⟨t.1.2.1, t.1.2.2⟩⟩, t.1.2⟩, rfl⟩

/-- Finitely many discs in finitely many classes are finitely many discs. -/
theorem finite_disc_of_classes
    (hC : {φ : Cls α β x y | IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧
      (Orbits α β P φ).Nonempty}.Finite)
    (hf : ∀ φ : Cls α β x y, IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 → (Orbits α β P φ).Finite) :
    Finite (Disc α β P x y) :=
  have := finite_disc_of_kind (Q := fun _ => True) (hC.subset fun _ h => ⟨h.1, h.2.2⟩)
    fun φ h _ => hf φ h
  Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)

/-- **Counts of discs by classes.** -/
theorem levelCount_eq_finsum
    (s : Cls α β x y → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace E d) → ℤ)
    (w : Cls α β x y → ℤ) (Q : Cls α β x y → ℤ → Prop) (n : ℤ)
    [Finite {t : Disc α β P x y // Q t.1.1 n}] :
    levelCount (fun t : Disc α β P x y => w t.1.1 * s t.1.1 t.2.1) (fun t => Q t.1.1) n =
      ∑ᶠ (φ : Cls α β x y) (_ : IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧ Q φ n),
        w φ * ∑ᶠ O ∈ Orbits α β P φ, s φ O := by
  classical
  unfold FloerTheory.SignedRectangles.levelCount
  rw [FarFloer.Signs.Degeneration.finsum_eq_finsum_fibres
    fun t : {t : Disc α β P x y // Q t.1.1 n} => t.1.1.1]
  refine finsum_congr fun φ => ?_
  rw [finsum_eq_if]
  split_ifs with hφ
  · rw [mul_finsum_mem, ← finsum_set_coe_eq_finsum_mem]
    refine (finsum_eq_of_bijective (fun O : Orbits α β P φ =>
      (⟨⟨⟨⟨φ, hφ.1⟩, O⟩, hφ.2⟩, rfl⟩ : {t : {t : Disc α β P x y // Q t.1.1 n} // t.1.1.1 = φ}))
      ⟨fun O O' h => ?_, ?_⟩ fun O => rfl).symm
    · exact eq_of_heq (Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 (Subtype.ext_iff.1 h))).2
    rintro ⟨⟨⟨⟨φ, h1⟩, O⟩, h2⟩, rfl⟩
    exact ⟨O, rfl⟩
  · have : IsEmpty {t : {t : Disc α β P x y // Q t.1.1 n} // t.1.1.1 = φ} :=
      ⟨fun t => hφ (t.2 ▸ ⟨t.1.1.1.2, t.1.2⟩)⟩
    exact finsum_of_isEmpty _

end Classes

section Paths

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {ι : Type*}
  {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  [l.IsCountablyGenerated] (h : IsPositivePath S J₀) (hJ₀ : A.IsPath J₀)
  (hF : Tendsto F l (𝓝 J₀)) (hpath : ∀ᶠ i in l, A.IsPath (F i)) (hk : D.k = 1)
  {x y : D.Generator} (hx : x ∈ S) {b : ℕ} (hb : HasLowDiscBound A x y b)
  [Fact ((1 : ℝ≥0∞) ≤ 4)]
  (hreg : ∀ φ : Cls D.lower D.upper x y, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, TR.IsRegularDisc 4 J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 u)

include h hJ₀ hF hpath hk hx hb hreg

/-- **The signed counts persist in all classes** between two generators whose discs of index one for
the limit path are regular. -/
theorem eventually_finsum_diskSign_eq :
    ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (F i) φ).Finite ∧ (Orbits D.lower D.upper J₀ φ).Finite ∧
      ((Orbits D.lower D.upper (F i) φ).Nonempty → (Orbits D.lower D.upper J₀ φ).Nonempty) ∧
      ∀ o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
        ∑ᶠ O ∈ Orbits D.lower D.upper (F i) φ, o.diskSign (x := x) (y := y) (F i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign (x := x) (y := y) J₀ φ O := by
  have h2 : (2 : ℝ≥0∞) < 4 := Orientation.two_lt_four
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := Orientation.four_ne_top
  have hone := fun {ψ : Cls D.lower D.upper x y}
      (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) =>
    h.eventually_ncard_eq_of_class hJ₀ hF hpath hk h2 h4 hx hb hψ (hreg ψ hψ)
  have hseq := fun {i : ℕ → ι} (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y}
      (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) 1)
      {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F (i n)) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 (φ n)) =>
    h.exists_tendsto_translate hJ₀ hF hpath hk hx hb hi hμ (fun _ => le_rfl) hu fun n =>
      CPT.not_forall_eq_of_isMaslovIndex_one
        (fun ν hν => (TR.existsUnique_isMaslovIndex (φ n)).unique hν (hμ n)) (hu n).2.choose
        (hu n).2.choose_spec.1
  -- finitely many discs, and none where the limit has none
  have hne : ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (F i) φ).Nonempty → (Orbits D.lower D.upper J₀ φ).Nonempty := by
    by_contra hnot
    obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
    push Not at hbad
    choose φ hμ hφ h₀ using hbad
    choose O u hu _ using hφ
    obtain ⟨σ, ψ, -, v₀, -, hψ, hv₀, -⟩ := hseq hi hμ hu
    obtain rfl := hψ 0
    exact (h₀ (σ 0)).subset ⟨v₀, hv₀, rfl⟩
  have hsign : ∀ {ψ : Cls D.lower D.upper x y},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 → ∀ᶠ i in l,
        (Orbits D.lower D.upper (F i) ψ).Finite →
        ∀ o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
          ∑ᶠ O ∈ Orbits D.lower D.upper (F i) ψ, o.diskSign (x := x) (y := y) (F i) ψ O =
            ∑ᶠ O ∈ Orbits D.lower D.upper J₀ ψ, o.diskSign (x := x) (y := y) J₀ ψ O := by
    intro ψ hψ
    rcases l.eq_or_neBot with hl | hl
    · simp [hl]
    exact FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_isPath A hJ₀ hψ
      (hpath.mono fun i hi => FarFloer.Signs.isTamedPath_of_isPath hi) hF
      (hpath.mono fun i hi u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hi
        hu.2.choose hu.2.choose_spec.2) (hreg ψ hψ) (hone hψ).exists.choose_spec.1
      ((hone hψ).mono fun i hi => hi.2)
  have hfin : ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (F i) φ).Finite ∧ (Orbits D.lower D.upper J₀ φ).Finite := by
    rcases l.eq_or_neBot with hl | hl
    · simp [hl]
    filter_upwards [hne, h.eventually_ncard_eq hJ₀ hF hpath hk h2 h4 hx hb hreg] with i hi hc φ hμ
    have h₀ := (hone hμ).exists.choose_spec.1
    refine ⟨?_, h₀⟩
    rcases (Orbits D.lower D.upper (F i) φ).eq_empty_or_nonempty with he | he
    · rw [he]
      exact finite_empty
    · exact finite_of_ncard_ne_zero (hc φ hμ ▸ ((ncard_pos h₀).2 (hi φ hμ he)).ne')
  suffices key : ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
        ∑ᶠ O ∈ Orbits D.lower D.upper (F i) φ, o.diskSign (x := x) (y := y) (F i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign (x := x) (y := y) J₀ φ O by
    filter_upwards [hne, hfin, key] with i h1 h3 h5 φ hμ
    exact ⟨(h3 φ hμ).1, (h3 φ hμ).2, h1 φ hμ, h5 φ hμ⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hnot).and_eventually
    (hfin.and (h.eventually_ncard_eq hJ₀ hF hpath hk h2 h4 hx hb hreg)))
  choose hbad hf hcard using hbad
  push Not at hbad
  choose φ hμ o hneq using hbad
  have hnon : ∀ n, (Orbits D.lower D.upper (F (i n)) (φ n)).Nonempty := fun n => by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty] at h₀
    have h₁ := (ncard_eq_zero (hf n (φ n) (hμ n)).2).1
      ((hcard n (φ n) (hμ n)).symm.trans (by rw [h₀, ncard_empty]))
    exact hneq n (by rw [h₀, h₁, finsum_mem_empty, finsum_mem_empty])
  choose O u hu _ using hnon
  obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := hseq hi hμ hu
  obtain ⟨n, hn⟩ := ((hi.comp hσ.tendsto_atTop).eventually (hsign (hψ 0 ▸ hμ (σ 0)))).exists
  obtain rfl := hψ n
  exact hneq (σ n) (hn (hf (σ n) _ (hμ _)).1 _)

omit hF hpath hreg [Fact ((1 : ℝ≥0∞) ≤ 4)] in
/-- The discs of index one of the limit path are in finitely many classes. -/
theorem finite_classes_of_index_one :
    {φ : Cls D.lower D.upper x y | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (Orbits D.lower D.upper J₀ φ).Nonempty}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  choose O u hu _ using fun n => (e n).2.2
  obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := h.exists_tendsto_translate hJ₀ (F := fun _ : ℕ => J₀)
    (l := atTop) tendsto_const_nhds (Eventually.of_forall fun _ => hJ₀) hk hx hb (i := id)
    tendsto_id (φ := fun n => (e n).1) (μ := fun _ => 1) (fun n => (e n).2.1) (fun _ => le_rfl) hu
    fun n => CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex _).unique hν (e n).2.1) (hu n).2.choose
      (hu n).2.choose_spec.1
  exact (hσ zero_lt_one).ne (e.injective (Subtype.ext ((hψ 0).trans (hψ 1).symm)))

/-- **The signed counts with weights persist** between two generators whose discs of index one for
the limit path are regular. -/
theorem eventually_levelCount_eq :
    ∀ᶠ i in l, Finite (Disc D.lower D.upper (F i) x y) ∧
      ∀ (o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
        (w : Cls D.lower D.upper x y → ℤ) (Q : Cls D.lower D.upper x y → ℤ → Prop) (n : ℤ),
        levelCount (fun t : Disc D.lower D.upper (F i) x y =>
            w t.1.1 * o.diskSign (x := x) (y := y) (F i) t.1.1 t.2.1) (fun t => Q t.1.1) n =
          levelCount (fun t : Disc D.lower D.upper J₀ x y =>
            w t.1.1 * o.diskSign (x := x) (y := y) J₀ t.1.1 t.2.1) (fun t => Q t.1.1) n := by
  have hC := finite_classes_of_index_one h hJ₀ hk hx hb
  filter_upwards [eventually_finsum_diskSign_eq h hJ₀ hF hpath hk hx hb hreg] with i hi
  have hfin : Finite (Disc D.lower D.upper (F i) x y) := finite_disc_of_classes
    (hC.subset fun φ hφ => ⟨hφ.1, (hi φ hφ.1).2.2.1 hφ.2⟩) fun φ hφ => (hi φ hφ).1
  have hfin₀ : Finite (Disc D.lower D.upper J₀ x y) :=
    finite_disc_of_classes hC fun φ hφ => (hi φ hφ).2.1
  refine ⟨hfin, fun o w Q n => ?_⟩
  rw [levelCount_eq_finsum (fun φ O => o.diskSign (x := x) (y := y) (F i) φ O) w Q n,
    levelCount_eq_finsum (fun φ O => o.diskSign (x := x) (y := y) J₀ φ O) w Q n]
  exact finsum_congr fun φ => finsum_congr fun hφ => by rw [(hi φ hφ.1).2.2.2 o]

end Paths

section Necks

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **The signed counts of nearby paths** are those of the path of the neck, between all generators
over selected ones, for every system of orientations and all weights of the classes. -/
theorem eventually_forall_levelCount_eq (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
    (hs : HasSplitDiscs S hc hdis J' Θ) (hT : T.HasSimpleDiscs) {b : ℕ → ℕ} (hold : T.HasOldDiscs b)
    (hk : D.k = 1) (hρ : ρ ≤ 2 * T.radius) {i j : Fin 3} (hij : i < j) {N : ℕ}
    (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N) (hpos : ∀ p q, -1 ≤ T.discIndex i j p q)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ (p q : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
        (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), 0 ≤ T.discIndex i j p q →
      ∀ (o : CoherentOrientation
          {L | IsTamedPath (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
            (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) L}
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)))
        (w : Cls ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
          (overGenerator hc hdis T.isTorusSystem x hp)
          (overGenerator hc hdis T.isTorusSystem y hq) → ℤ)
        (Q : Cls ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
          (overGenerator hc hdis T.isTorusSystem x hp)
          (overGenerator hc hdis T.isTorusSystem y hq) → ℤ → Prop) (n : ℤ),
        levelCount (fun t : Disc _ _ P _ _ => w t.1.1 * o.diskSign P t.1.1 t.2.1)
            (fun t => Q t.1.1) n =
          levelCount (fun t : Disc _ _ (J' i j) _ _ => w t.1.1 * o.diskSign (J' i j) t.1.1 t.2.1)
            (fun t => Q t.1.1) n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hJ' : (Δ'.pairData i j hij.ne).IsPath (J' i j) := h.path i j hij
  have : (nearPaths Δ' hij.ne (J' i j)).IsCountablyGenerated :=
    (Δ'.pairData i j hij.ne).isCountablyGenerated_nhdsWithin_isPath hJ'
  have : Finite ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j) :=
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).finite_generator
  have key : ∀ x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j,
      ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ (p q : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
        (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), 0 ≤ T.discIndex i j p q →
      x' = overGenerator hc hdis T.isTorusSystem x hp →
      y' = overGenerator hc hdis T.isTorusSystem y hq →
      ∀ (o : CoherentOrientation
          {L | IsTamedPath (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
            (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) L}
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)))
        (w : Cls ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) x' y' → ℤ)
        (Q : Cls ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) x' y' → ℤ → Prop) (n : ℤ),
        levelCount (fun t : Disc _ _ P _ _ =>
            w t.1.1 * o.diskSign (x := x') (y := y') P t.1.1 t.2.1) (fun t => Q t.1.1) n =
          levelCount (fun t : Disc _ _ (J' i j) _ _ =>
              w t.1.1 * o.diskSign (x := x') (y := y') (J' i j) t.1.1 t.2.1)
            (fun t => Q t.1.1) n := by
    intro x' y'
    obtain ⟨x₀, p₀, hp₀, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
    obtain ⟨y₀, q₀, hq₀, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y'
    by_cases hcase : x₀ ∈ V i j ∧ y₀ ∈ V i j ∧ 0 ≤ T.discIndex i j p₀ q₀
    · obtain ⟨hx, hy, hpq⟩ := hcase
      have hreg : ∀ φ : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass
          (overGenerator hc hdis T.isTorusSystem x₀ hp₀)
          (overGenerator hc hdis T.isTorusSystem y₀ hq₀),
          IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ 1 →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
            (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
            (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) _ _ φ,
            TR.IsRegularDisc 4 (J' i j)
              (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
              (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
              (overGenerator hc hdis T.isTorusSystem x₀ hp₀).1
              (overGenerator hc hdis T.isTorusSystem y₀ hq₀).1 u := by
        intro φ hμ u hu
        have hd := (TR.mem_moduliSpace_iff_isDisc (A := Δ'.pairData i j hij.ne)
          (J := ⟨J' i j, hJ'⟩)).1 hu
        exact (Published2.Links.RegularDisc.isRegularDisc_iff_isRegular (Δ'.pairData i j hij.ne)
          Orientation.two_lt_four Orientation.four_ne_top ⟨J' i j, hJ'⟩ hd.1).2
          ((Published2.Links.RegularDisc.isRegularDisc_iff_isRegular (Δ'.pairData i j hij.ne)
            (by norm_num) ENNReal.ofNat_ne_top ⟨J' i j, hJ'⟩ hd.1).1
            (h.index_eq_one hs hT hold hk hρ hij rfl rfl hx hy hpq hμ le_rfl hu
              (exists_ne_of_index_eq_one hij hμ hu)).1.2)
      filter_upwards [eventually_levelCount_eq
        (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne)
        (h.isPositivePath hs hT hold hk hρ hij hpos hV) hJ'
        (l := nearPaths Δ' hij.ne (J' i j)) (F := fun P => P)
        (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin hk
        (x := overGenerator hc hdis T.isTorusSystem x₀ hp₀)
        (y := overGenerator hc hdis T.isTorusSystem y₀ hq₀) ⟨p₀, x₀, hx, rfl⟩
        (hold.hasLowDiscBound hk hij rfl rfl hx hy hpq hN Δ') hreg] with P hP
      intro x hx y hy p q hp hq hpq hxe hye
      exact hP.2
    · refine Eventually.of_forall fun P x hx y hy p q hp hq hpq hxe hye => absurd ?_ hcase
      obtain ⟨rfl, rfl⟩ := overGenerator_inj hc hdis T.isTorusSystem hxe
      obtain ⟨rfl, rfl⟩ := overGenerator_inj hc hdis T.isTorusSystem hye
      exact ⟨hx, hy, hpq⟩
  exact (eventually_all.2 fun x' => eventually_all.2 (key x')).mono
    fun P hP x hx y hy p q hp hq hpq => hP _ _ x hx y hy p q hp hq hpq rfl rfl

end Necks

end RefinedNotions.SignedNaturality
