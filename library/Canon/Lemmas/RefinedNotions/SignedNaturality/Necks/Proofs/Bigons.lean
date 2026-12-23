/-
The two lenses over one generator of a long neck cancel over the integers.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.BigonDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NearbyDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.PairCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.ScaledDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.ThinLenses
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinTriples

/-!
# The two lenses over a generator

Two thin circles of the torus bound two lenses, which lead from one crossing to the other.  Over a
generator of the surface each lens is one disc of the model with a long neck, and these are all the
discs of index one between the two crossings.  At the complex structure the signs of the two discs
are opposite, at the path of the neck too, so with signs their number is zero; and the same holds
for all paths near that of the neck.

## Main definitions

* `RefinedNotions.SignedNecks.classesOver`: the classes of the discs over a generator.

## Main results

* `RefinedNotions.SignedNecks.levelCount_eq_zero`: the numbers for the path of the neck.
* `RefinedNotions.SignedNecks.eventually_discs_eq_zero`: the numbers for all paths near it.
* `RefinedNotions.SignedNecks.eventually_classTwist_discs_eq_zero`: the same with signs twisted by maps
  to the circle.
-/

open Set Function Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Cls Disc)
open FloerAnalysis.Orientation (IsTamedPath complexPath exists_param_of_mem_torus)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNecks

section Complex

variable {D : MultiDiagram 3} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}

/-- **The two lenses over a generator** have opposite signs for the complex structure. -/
theorem eq_neg_of_areLenses {p q : AngleTorus} {e : Bool → C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hL : AreLenses T p q e) (he : ∀ s z, e s z ∈ crossNbhd 1) {x : D.Generator 0 1}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
    (hxy : x' ≠ y')
    {u : Bool → C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : ∀ s z, u s z = gluePoint (oldMap c) (x.1, newMap c (e s z)))
    {φ : Bool → (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'} {ε : Bool → ℤ}
    {o : CoherentOrientation {J | IsTamedPath
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0))
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)) J}
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1))}
    (ho : FarFloer.Signs.IsCoordinateSystem o)
    (hε : ∀ s, o.HasDiskSign (x := x') (y := y')
      (complexPath (D.d + 1) (SymmetricProductSpace (ModelSurface c) (D.d + 1))) (φ s)
      {v | IsTranslate (u s) v} (ε s)) : ε false = -ε true := by
  obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus x.2.1
  have hold : ∀ k, oldMap c (D.curve 0 k (σ k)) ∈ (oldMap c).target := fun k =>
    (oldMap c).map_source (by
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 0 k _))
  have hnew : ∀ s z, e s z ∈ (newMap c).source := fun s z =>
    (mem_newMap_source_crossNbhd hc (he s z)).1
  have hglue : ∀ r, gluePoint (oldMap c) (x.1, newMap c r) = SymmetricProductSpace.mk
      (Fin.snoc (α := fun _ => ModelSurface c) (fun k => oldMap c (D.curve 0 k (σ k)))
        (newMap c r)) := fun r => by
    rw [← hσ]
    exact gluePoint_mk_eq (fun k => Fin.snoc_castSucc _ _ k) (Fin.snoc_last _ _)
  refine FarFloer.Signs.eq_neg_of_bigonDiscs
    (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide)) (x := x') (y := y')
    (i := Fin.last D.d) ho hxy
    (Q := Fin.snoc (α := fun _ => ModelSurface c) (fun k => oldMap c (D.curve 0 k (σ k)))
      (newMap c p)) ((hglue p).symm.trans hx.symm)
    (L := fun s => newMap c '' range (e s)) (fun s => ?_) (fun s => ?_) (fun s k hk => ?_)
    (p := newMap c p) (q := newMap c q) (fun r _ hr hr' => ?_) hε fun s z => ?_
  · exact ((isCompact_range (e s).continuous).image_of_continuousOn
      ((newMap c).continuousOn.mono (range_subset_iff.2 (hnew s)))).isClosed
  · obtain ⟨z, hz⟩ := hL.subset_chart s
    have h1 : newMap c '' range (e s) ⊆ (chartAt ℂ (newMap c (e s z))).source := by
      rw [chartAt_newMap c hc fun h' =>
        disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) h' (he s z)]
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨(newMap c).map_source (hnew s w), (congrArg (· ∈ (chartAt ℂ (e s z)).source)
        ((newMap c).left_inv (hnew s w))).mpr (hz (mem_range_self w))⟩
    exact ⟨_, IsManifold.chart_mem_maximalAtlas _, h1⟩
  · obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
    rw [Fin.snoc_castSucc]
    rintro ⟨_, ⟨z, rfl⟩, hz⟩
    exact (mem_newMap_source_crossNbhd hc (he s z)).2 (hz ▸ hold l)
  · obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hr
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hr'
    have hzw := (newMap c).injOn (hnew false w) (hnew true z) hw
    exact (hL.eq_or_eq _ (mem_range_self z) ⟨w, hzw⟩).imp (congrArg _) (congrArg _)
  · have h1 : SymmetricProductSpace.mk (Fin.snoc (α := fun _ => ModelSurface c)
        (fun k => oldMap c (D.curve 0 k (σ k))) (newMap c (e s z))) ∈ FarFloer.Signs.boxSet
          (update (fun k : Fin (D.d + 1) => ({Fin.snoc (α := fun _ => ModelSurface c)
            (fun k => oldMap c (D.curve 0 k (σ k))) (newMap c p) k} : Set (ModelSurface c)))
              (Fin.last D.d) (newMap c '' range (e s))) := by
      refine ⟨_, fun k => ?_, rfl⟩
      refine Fin.lastCases ?_ (fun l => ?_) k
      · rw [Fin.snoc_last, update_self]
        exact mem_image_of_mem _ (mem_range_self z)
      · rw [Fin.snoc_castSucc, update_of_ne (Fin.castSucc_ne_last l), Fin.snoc_castSucc]
        rfl
    exact (congrArg (· ∈ FarFloer.Signs.boxSet _) ((hu s z).trans (hglue _))).mpr h1

end Complex

/-- A sum over two points with opposite values vanishes. -/
theorem finsum_eq_zero_of_two {A : Type*} {f : A → ℤ} {t : Bool → A} (ht : ∀ a, ∃ s, a = t s)
    (h : f (t false) = -f (t true)) : ∑ᶠ a, f a = 0 := by
  by_cases he : t false = t true
  · have h0 : ∀ a, f a = 0 := fun a => by
      have h1 : f (t true) = 0 := by
        rw [he] at h
        omega
      obtain ⟨s, rfl⟩ := ht a
      cases s
      exacts [he ▸ h1, h1]
    simp [h0]
  · have hb : Bijective t := ⟨fun s s' hs => by
      cases s <;> cases s' <;> simp_all, fun a => (ht a).imp fun _ h => h.symm⟩
    rw [← finsum_eq_of_bijective t hb fun _ => rfl, finsum_eq_sum_of_fintype, Fintype.sum_bool, h,
      add_neg_cancel]

section Neck

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {i j : Fin 3} {p q : AngleTorus}

/-- The classes of the pairs of a generator and a disc of the torus. -/
def classesOver (T : MarkedCircles) (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (x : D.Generator i j)
    (p q : AngleTorus) (x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j) :
    Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y') :=
  {φ | ∃ e ∈ T.discs i j p q, ∃ (u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (ModelSurface c) (D.d + 1)))
    (hu : IsWhitneyDisk (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 u),
      (∀ z, u z = gluePoint (oldMap c) (x.1, newMap c (e z))) ∧ φ = Quot.mk _ ⟨u, hu⟩}

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ ≤ 2 * T.radius) (hij : i < j)
include h hs hT hk hρ hij

/-- **The discs between different crossings cancel** with their signs, for weights that agree on the
classes over each generator. -/
theorem levelCount_eq_zero {x y : D.Generator i j} (hx : x ∈ V i j) (hy : y ∈ V i j)
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) (hpq : p ≠ q) (h0 : 0 ≤ T.discIndex i j p q)
    {o : CoherentOrientation {J | IsTamedPath
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) J}
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))}
    (ho : FarFloer.Signs.IsCoordinateSystem o)
    {w : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) → ℤ}
    (hw : ∀ φ ∈ classesOver T c hc hdis x p q _ _, ∀ φ' ∈ classesOver T c hc hdis x p q _ _,
      w φ = w φ') {a : D.Surface} (ha : a ∉ (S.coord.coord 0).symm '' closedBall 0 2)
    (hac : a ∉ circleUnion D) (n : ℤ) :
    levelCount (fun t : Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (J' i j)
        (overGenerator hc hdis T.isTorusSystem x hp)
        (overGenerator hc hdis T.isTorusSystem y hq) =>
          w t.1.1 * o.diskSign (J' i j) t.1.1 t.2.1)
      (fun t => IsClassMultiplicity
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) t.1.1) n =
      0 := by
  have hTs := hT.hasSimpleDiscs
  have hold : T.HasOldDiscs fun K => K + 1 := hT.hasOldDiscs
  -- a disc is the pair of a generator and a disc of the torus
  have hcase : ∀ t : Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (J' i j)
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq),
      x = y ∧ ∃ e ∈ T.discs i j p q, ∃ u, IsPairDisc Θ (.const _ x.1) e u ∧
        u ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
          (overGenerator hc hdis T.isTorusSystem x hp).1
          (overGenerator hc hdis T.isTorusSystem y hq).1 t.1.1 ∧
        t.2.1 = {v | IsTranslate u v} := by
    rintro ⟨⟨φ, hμ⟩, O, u, hu, rfl⟩
    obtain ⟨-, v, e, hv, ⟨hpq', -⟩ | ⟨hxy, hvx, he, -⟩⟩ := h.index_eq_one hs hTs hold hk hρ hij rfl
      rfl hx hy h0 hμ le_rfl hu (exists_ne_of_index_eq_one hij hμ hu)
    · exact absurd hpq' hpq
    · obtain rfl : v = .const _ x.1 := ContinuousMap.ext hvx
      exact ⟨hxy, e, he, u, hv, hu, rfl⟩
  unfold FloerTheory.SignedRectangles.levelCount
  rcases isEmpty_or_nonempty {t : Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (J' i j)
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) //
      IsClassMultiplicity (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) t.1.1 n} with
    hem | ⟨⟨t₀, ht₀⟩⟩
  · exact finsum_of_isEmpty _
  obtain ⟨p₀, q₀, e, hL⟩ : ∃ p₀ q₀ e, AreLenses T p₀ q₀ e := by
    obtain ⟨b, R, m, hb, hb', hm, rfl⟩ := hT.exists_eq
    exact ⟨_, _, exists_areLenses hb hb' hm⟩
  obtain ⟨rfl, e₀, he₀, u₀, hu₀, hu₀', -⟩ := hcase t₀
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hL.isTranslate i j hij p q hpq e₀ he₀
  have hcross := fun s => hTs.mem_crossNbhd 0 1 hij p q _ (hL.mem_discs s)
  have hglue := fun s z => h.apply_of_mem_torus x.2.1 (hcross s z)
  choose u hu using fun s => exists_isPairDisc_image (Θ := Θ) (u := .const _ x.1) (e := e s)
    fun z => (hglue s z).1
  obtain ⟨⟨φ₀, hφ₀⟩, -⟩ := (h.exists_mem_moduliSpace_iff hTs hij rfl rfl hu₀ hρ).1 ⟨_, hu₀'⟩
  choose φ hφ using fun s => (h.exists_mem_moduliSpace_iff hTs hij
    (x' := overGenerator hc hdis T.isTorusSystem x hp)
    (y' := overGenerator hc hdis T.isTorusSystem x hq) rfl rfl (hu s) hρ).2
      ⟨⟨φ₀, hφ₀⟩, hL.mem_discs s⟩
  have hn := ((h.class_iff hij rfl rfl hu₀ hold hk hφ₀ hu₀').2 a ha hac n).2 ht₀
  have hcl := fun s => h.class_iff hij rfl rfl (hu s) hold hk hφ₀ (hφ s)
  have hd : T.discIndex 0 1 p q = 1 := ((hTs.constant_or_injective 0 1 hij p q _
    (hL.mem_discs true)).resolve_left fun hcon => hpq (((hL.mem_discs true).1.1
      ⟨-Complex.I, by simp⟩ rfl).symm.trans ((hcon.1 _ _).trans ((hL.mem_discs true).1.2.1
        ⟨Complex.I, by simp⟩ rfl)))).2
  have hμ : ∀ s, IsMaslovIndex
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1) (φ s) 1 := fun s => by
    have h1 := ((hcl s).1 0).1 (class_of_const hij hφ₀ fun _ _ => rfl).2.2.1
    rwa [hd, zero_add] at h1
  -- the signs
  have hcomplex := fun s => diskSign_eq_complexPath h hij (hu s) hρ
    (h.corner_eq hTs hij (x' := overGenerator hc hdis T.isTorusSystem x hp) rfl).2.2.2.symm
    (h.corner_eq hTs hij (x' := overGenerator hc hdis T.isTorusSystem x hq) rfl).2.2.2.symm
    (hμ s) (hφ s) ⟨⟨p, q, hd.le, (hL.mem_discs s).1⟩, (hL.mem_discs s).2⟩ (hL.injective s)
    (hL.mem_discs s).1 o
  have hsign : o.diskSign (J' 0 1) (φ false) {v | IsTranslate (u false) v} =
      -o.diskSign (J' 0 1) (φ true) {v | IsTranslate (u true) v} := by
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hone := fun s => FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc
      (Δ'.pairData 0 1 hij.ne) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
      (fun K hK => FarFloer.Signs.isTamedPath_of_isPath hK) o (h.path 0 1 hij) (hμ s)
      (fun v hv => (h.index_eq_one hs hTs hold hk hρ hij rfl rfl hx hx h0 (hμ s) le_rfl hv
        (exists_ne_of_index_eq_one hij (hμ s) hv)).1.2) ⟨u s, hφ s, rfl⟩
    rw [hcomplex, hcomplex]
    refine eq_neg_of_areLenses (φ := φ) (ε := fun s => o.diskSign
      (complexPath (D.d + 1) (SymmetricProductSpace (ModelSurface c) (D.d + 1))) (φ s)
      {v | IsTranslate (u s) v}) hL hcross rfl
      (fun hxy => hpq (overGenerator_inj hc hdis T.isTorusSystem hxy).2)
      (fun s z => ((hu s).apply z).trans (hglue s z).2) ho fun s => ?_
    have h1 := (hone s).imp (hcomplex s).symm.trans (hcomplex s).symm.trans
    unfold CoherentOrientation.diskSign at h1 ⊢
    split_ifs at h1 ⊢ with h2 h3
    exacts [h2, h3, by simp at h1]
  refine finsum_eq_zero_of_two (t := fun s => ⟨⟨⟨φ s, hμ s⟩, ⟨{v | IsTranslate (u s) v}, u s, hφ s,
    rfl⟩⟩, ((hcl s).2 a ha hac n).1 hn⟩) (fun ⟨t, ht⟩ => ?_) ?_
  · obtain ⟨-, e₁, he₁, u₁, hu₁, hu₁', hO⟩ := hcase t
    obtain ⟨-, -, -, -, s, hs⟩ := hL.isTranslate 0 1 hij p q hpq e₁ he₁
    have hv : IsTranslate (u s) u₁ := by
      obtain ⟨r, hr, rfl⟩ := hs.exists_eq_comp_diskTranslation
      have h1 : u₁ = (u s).comp (diskTranslation r hr) := ContinuousMap.ext fun z =>
        (hu₁.apply z).trans ((hu s).apply (diskTranslation r hr z)).symm
      exact h1 ▸ isTranslate_comp_diskTranslation _ hr
    have hc : t.1.1 = φ s := by
      obtain ⟨-, hW, hWφ, -⟩ := hu₁'
      obtain ⟨-, hW', hWφ', -⟩ := hφ s
      exact hWφ.symm.trans ((hv.whitneyClass_eq hW' hW).symm.trans hWφ')
    refine ⟨s, Subtype.ext ?_⟩
    obtain ⟨⟨ψ, hψ⟩, O', hO'⟩ := t
    obtain rfl : ψ = φ s := hc
    obtain rfl : O' = _ := hO.trans hv.setOf_eq
    rfl
  · have hov : ∀ s, φ s ∈ classesOver T c hc hdis x p q _ _ := fun s => by
      obtain ⟨-, hW, hWφ, -⟩ := hφ s
      exact ⟨e s, hL.mem_discs s, u s, hW, fun z => ((hu s).apply z).trans (hglue s z).2, hWφ.symm⟩
    show w (φ false) * o.diskSign (J' 0 1) (φ false) {v | IsTranslate (u false) v} =
      -(w (φ true) * o.diskSign (J' 0 1) (φ true) {v | IsTranslate (u true) v})
    rw [hw _ (hov false) _ (hov true), hsign, mul_neg]

variable {N : ℕ} (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
  (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
include hN hV

/-- **The discs between different crossings cancel** for all paths near that of a long neck, for
rules whose signs are the absolute ones with weights that agree on the classes over a generator. -/
theorem eventually_discs_eq_zero :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ x ∈ V i j, ∀ y ∈ V i j, ∀ (p q : AngleTorus)
      (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
      (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), p ≠ q → 0 ≤ T.discIndex i j p q →
      ∀ (σ : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
          (modelMultiDiagram D c hc hdis T.isTorusSystem).d)
        (w : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass
          (overGenerator hc hdis T.isTorusSystem x hp)
          (overGenerator hc hdis T.isTorusSystem y hq) → ℤ),
        (∀ t : Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) P
          (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq),
          σ.disc t = w t.1.1 * (absoluteRule _ _).disc t) →
        (∀ φ ∈ classesOver T c hc hdis x p q _ _, ∀ φ' ∈ classesOver T c hc hdis x p q _ _,
          w φ = w φ') →
        ∀ m, σ.discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
          (overGenerator hc hdis T.isTorusSystem x hp)
          (overGenerator hc hdis T.isTorusSystem y hq) = 0 := by
  have hA := areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)
  filter_upwards [eventually_forall_levelCount_eq h hs hT.hasSimpleDiscs hT.hasOldDiscs hk hρ hij hN
    (hT.neg_one_le_discIndex i j) hV] with P hP x hx y hy p q hp hq hpq h0 σ w hσ hw m
  have hm := fun h => disjoint_right.1 S.disjoint (mem_union_right _ (mem_range_self m)) h
  have key := levelCount_eq_zero h hs hT hk hρ hij hx hy hp hq hpq h0
    (isCoordinateSystem_discOrientation (hA.isSmoothFamily i) (hA.isSmoothFamily j)
      (hA.crosses i j hij)) hw (a := D.w m)
    (fun ⟨v, hv, e⟩ => hm (e ▸ (S.coord.coord 0).map_target
      (S.target ▸ closedBall_subset_ball (by norm_num) hv))) (fun h' => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 h'
        exact D.w_notMem m a ha) 0
  have hd : ∀ t : Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) P
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq),
      σ.disc t = w t.1.1 * (discOrientation (hA.isSmoothFamily i) (hA.isSmoothFamily j)
        (hA.crosses i j hij)).diskSign P t.1.1 t.2.1 := fun t => (hσ t).trans (congrArg _
    (dif_pos ⟨hA.isSmoothFamily i, hA.isSmoothFamily j, hA.crosses i j hij⟩))
  simp only [SignRule.discs, SignRule.discCount, hd]
  exact Eq.trans (hP x hx y hy p q hp hq h0 _ w (IsClassMultiplicity
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c (D.w m))) 0) key

/-- **The discs between different crossings cancel** for all paths near that of a long neck, with
the absolute signs twisted by maps to the circle that are trivial on the circles of the torus. -/
theorem eventually_classTwist_discs_eq_zero :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ {W : C(D.Surface, Circle)}
      {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)},
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      ∀ {A : Set (Fin D.d → Circle → D.Surface)}
        {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
          (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)},
        (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
        ∀ (m : Fin D.k) {p q : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
          (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), p ≠ q → 0 ≤ T.discIndex i j p q →
          ∀ {x y : D.Generator i j}, x ∈ V i j → y ∈ V i j →
            ((absoluteRule _ _).twist (classTwist W' A')).discs
              (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
              (overGenerator hc hdis T.isTorusSystem x hp)
              (overGenerator hc hdis T.isTorusSystem y hq) = 0 := by
  filter_upwards [eventually_discs_eq_zero h hs hT hk hρ hij hN hV] with P hP W W' hW hW' A A' hA
    m p q hp hq hpq h0 x y hx hy
  have hx' : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 x.1
      (.const _ x.1) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  have hval : ∀ φ ∈ classesOver T c hc hdis x p q (overGenerator hc hdis T.isTorusSystem x hp)
      (overGenerator hc hdis T.isTorusSystem y hq), (classTwist W' A').disc φ =
        (classTwist W A).disc (x := x) (x' := x) (Quot.mk _ ⟨_, hx'⟩) := by
    rintro _ ⟨e, he, u, hu, hue, rfl⟩
    have hglue := fun z => h.apply_of_mem_torus x.2.1
      (hT.hasSimpleDiscs.mem_crossNbhd i j hij p q e he z)
    have hpair : IsPairDisc Θ (.const _ x.1) e u := ⟨fun z => (hglue z).1, fun z => (hue z).trans
      (hglue z).2.symm⟩
    exact disc_classTwist_pair h hW hW' hA hpair hx' hu
  exact hP x hx y hy p q hp hq hpq h0 _ (fun φ => (classTwist W' A').disc φ) (fun _ => rfl)
    (fun φ hφ φ' hφ' => congrArg _ ((hval φ hφ).trans (hval φ' hφ').symm)) m

end Neck

end RefinedNotions.SignedNecks
