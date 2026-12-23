import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Exact
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.SmallStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.SphereCaps
import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.RelabelVertices
import Canon.NormalSurfaces.Knottedness.Proofs.StartProgram
import Canon.NormalSurfaces.Knottedness.Proofs.StartUseful
import Canon.NormalSurfaces.Knottedness.Proofs.TubeListing
import Canon.NormalSurfaces.Knottedness.Proofs.TubeNodup
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.OfDiagram
import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation

/-!
# A knotted diagram has a good start

The tetrahedra of the exterior of a knot can be ordered coherently, by interchanging two vertices
in some of them, as the exterior is oriented. The first stage is then good and small, with
potential polynomial in the length of the code.

## Main results

* `NormalSurfaces.Knottedness.exists_swap_isStageData`.
* `NormalSurfaces.Knottedness.exists_startProgram_isGoodStage`.
-/

namespace NormalSurfaces.Knottedness

open Equiv Canon Diagram Stage

/-- The vertices of an ordered tetrahedron by their places in increasing order. -/
theorem exists_perm_comp_eq {V : Type*} [LinearOrder V] {f : Fin 4 → V}
    (hf : Function.Injective f) :
    ∃ (o : Fin 4 → V) (ρ : Perm (Fin 4)), StrictMono o ∧ ∀ a, f a = o (ρ a) := by
  have hc : (Finset.univ.image f).card = 4 := by
    simp [Finset.card_image_of_injective _ hf]
  let o := (Finset.univ.image f).orderEmbOfFin hc
  have hex : ∀ a, ∃ k, o k = f a := fun a => by
    have hm : f a ∈ Finset.univ.image o := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem f (Finset.mem_univ a)
    simpa using hm
  choose ρ hρ using hex
  have hinj : Function.Injective ρ := fun a b e => hf (by rw [← hρ a, ← hρ b, e])
  exact ⟨o, Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hinj), o.strictMono,
    fun a => (hρ a).symm⟩

/-- An order of a face carried into another, opposite vertex to opposite vertex, is even when the
places of the opposite vertices have one parity. -/
theorem sign_of_monotone_off : ∀ (π : Perm (Fin 4)) (a : Fin 4),
    (∀ x y, x ≠ a → y ≠ a → x < y → π x < π y) →
      Perm.sign π = if ((a : ℕ) + (π a : ℕ)) % 2 = 0 then 1 else -1 := by
  decide +kernel

/-- The place of a vertex counts the earlier vertices of the opposite face. -/
theorem sum_lt_eq_place : ∀ a : Fin 4,
    (∑ k ∈ Finset.univ.erase a, if k < a then (1 : ZMod 2) else 0) = ((a : ℕ) : ZMod 2) := by
  decide +kernel

/-- Opposite orientations turn the parities into an odd sign. -/
theorem sign_mul_eq_neg_one : ∀ (e e' : ZMod 2) (a b : Fin 4),
    e + ((a : ℕ) : ZMod 2) + (e' + ((b : ℕ) : ZMod 2)) = 1 →
      (if e' = 0 then (1 : ℤˣ) else -1) * (if ((a : ℕ) + (b : ℕ)) % 2 = 0 then 1 else -1) *
        (if e = 0 then 1 else -1) = -1 := by
  decide +kernel

/-- A sign is had after interchanging the first two vertices, or without. -/
theorem exists_sign_mul_swap : ∀ (ρ : Perm (Fin 4)) (e : ZMod 2), ∃ c : Bool,
    Perm.sign (ρ * if c then swap 0 1 else 1) = if e = 0 then 1 else -1 := by
  decide +kernel

/-- **Oriented tetrahedra become coherent by interchanging the first two vertices in some.** -/
theorem exists_swap_isStageData {V : Type*} [LinearOrder V] {n : ℕ} {w : Fin n → Fin 4 → V}
    {K : TetraComplex V} (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hw : IsListing w K) :
    ∃ c : Fin n → Bool,
      IsStageData fun i a => w i ((if c i then swap 0 1 else 1 : Perm (Fin 4)) a) := by
  have hmem : ∀ i, Finset.univ.image (w i) ∈ K.tets := fun i =>
    hw.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hinj : ∀ i, Function.Injective (w i) := fun i => Set.injOn_univ.1 (by
    simpa using Finset.card_image_iff.1 ((K.card_of_mem _ (hmem i)).trans (Finset.card_fin 4).symm))
  choose o ρ ho hρ using fun i => exists_perm_comp_eq (hinj i)
  choose c hc using fun i => exists_sign_mul_swap (ρ i) (ε (Finset.univ.image (w i)))
  refine ⟨c, ?_⟩
  set R : Fin n → Perm (Fin 4) := fun i => ρ i * if c i then swap 0 1 else 1
  set u : Fin n → Fin 4 → V := fun i a => w i ((if c i then swap 0 1 else 1 : Perm (Fin 4)) a)
  have hu : ∀ i a, u i a = o i (R i a) := fun i a => hρ i _
  have huinj : ∀ i, Function.Injective (u i) := fun i =>
    (hinj i).comp (Equiv.injective _)
  have huimage : ∀ i, Finset.univ.image (u i) = Finset.univ.image (w i) := fun i => by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩,
      fun ⟨a, ha⟩ => ⟨(if c i then swap 0 1 else 1 : Perm (Fin 4))⁻¹ a, by simpa using ha⟩⟩
  have hface : ∀ p, (faceSet u p).card = 3 ∧ faceSet u p ⊆ Finset.univ.image (w p.1) := fun p => by
    refine ⟨?_, huimage p.1 ▸ Finset.image_subset_image (Finset.subset_univ _)⟩
    rw [faceSet, Finset.card_image_of_injective _ (huinj _),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have htri : ∀ p, faceSet u p ∈ K.triangles := fun p =>
    K.mem_triangles.2 ⟨_, hmem p.1, (hface p).2, (hface p).1⟩
  have hat : ∀ p q, Matched u p q →
      Finset.univ.image (w q.1) ∈ K.tetsAt (faceSet u p) := fun p q e =>
    Finset.mem_filter.2 ⟨hmem q.1, e.2 ▸ (hface q).2⟩
  have hown : ∀ p, Finset.univ.image (w p.1) ∈ K.tetsAt (faceSet u p) := fun p =>
    Finset.mem_filter.2 ⟨hmem p.1, (hface p).2⟩
  have hfs : ∀ i a, faceSet u (i, a) = (Finset.univ.erase (R i a)).image (o i) := fun i a => by
    rw [faceSet, show u i = o i ∘ R i from funext (hu i), ← Finset.image_image,
      Finset.image_erase (R i).injective, Finset.image_univ_equiv]
  have hsign : ∀ i a, TetraComplex.faceSign (Finset.univ.image (w i)) (faceSet u (i, a)) =
      ((R i a : ℕ) : ZMod 2) := fun i a => by
    have hs : Finset.univ.image (w i) = Finset.univ.image (o i) := by
      rw [← huimage, show u i = o i ∘ R i from funext (hu i), ← Finset.image_image,
        Finset.image_univ_equiv]
    rw [TetraComplex.faceSign, hs, hfs, ← Finset.image_sdiff _ _ (ho i).injective,
      Finset.sdiff_erase_self (Finset.mem_univ _), Finset.image_singleton, Finset.sum_singleton,
      Finset.sum_image (ho i).injective.injOn]
    simp only [(ho i).lt_iff_lt]
    exact sum_lt_eq_place _
  refine ⟨huinj, fun p q q' e e' => ?_, fun ⟨i, a⟩ ⟨j, b⟩ e π hπ hv => ?_⟩
  · have hq : q.1 = q'.1 := hw.inj <| by_contra fun hne => by
      have h3 : ({Finset.univ.image (w p.1), Finset.univ.image (w q.1),
          Finset.univ.image (w q'.1)} : Finset (Finset V)) ⊆ K.tetsAt (faceSet u p) := by
        simp [Finset.insert_subset_iff, hown p, hat p q e, hat p q' e']
      have := (Finset.card_le_card h3).trans (hK.card_tetsAt_le _ (htri p))
      rw [Finset.card_insert_of_notMem (by simp [hw.inj.eq_iff, e.1.symm, e'.1.symm]),
        Finset.card_pair hne] at this
      omega
    obtain ⟨i, a⟩ := q
    obtain ⟨j, b⟩ := q'
    obtain rfl : i = j := hq
    have he := (Finset.image_injective (huinj i)) (e.2.trans e'.2.symm)
    exact congrArg _ ((Finset.erase_inj _ (Finset.mem_univ a)).1 he)
  · have hne : Finset.univ.image (w i) ≠ Finset.univ.image (w j) := fun he => e.1 (hw.inj he).symm
    have hor := hε _ (htri (i, a)) _ (hown (i, a)) _ (hat _ _ e) hne
    rw [hsign, ← e.2, hsign] at hor
    have hmono : ∀ x y, x ≠ R i a → y ≠ R i a → x < y →
        (R j * π * (R i)⁻¹) x < (R j * π * (R i)⁻¹) y := by
      intro x y hx hy hxy
      have hval : ∀ x, x ≠ R i a → o j ((R j * π * (R i)⁻¹) x) = o i x := fun x hx => by
        have := hv ((R i)⁻¹ x) fun he => hx <| by
          have he' : (R i)⁻¹ x = a := he
          rw [← he']
          simp
        simpa [hu, u] using this
      rw [← (ho j).lt_iff_lt, hval x hx, hval y hy]
      exact (ho i).lt_iff_lt.2 hxy
    have hπ0 := sign_of_monotone_off _ _ hmono
    have hb : (R j * π * (R i)⁻¹) (R i a) = R j b := by simp [show π a = b from hπ]
    rw [hb] at hπ0
    have hkey : Perm.sign π =
        Perm.sign (R j) * Perm.sign (R j * π * (R i)⁻¹) * Perm.sign (R i) := by
      have h1 : ∀ x y : ℤˣ, x * (x * y * Perm.sign (R i)) * Perm.sign (R i) = y := fun x y => by
        rcases Int.units_eq_one_or x with rfl | rfl <;>
          rcases Int.units_eq_one_or (Perm.sign (R i)) with h | h <;> simp [h]
      simp only [map_mul, Perm.sign_inv, h1]
    rw [hkey, hπ0, hc, hc]
    exact sign_mul_eq_neg_one _ _ _ _ hor

/-- An oriented list interchanges the first two vertices where the number is not zero. -/
theorem vertexAt_oriented (ts : List (List ℕ)) (v : List ℕ) {i : ℕ} (hi : i < ts.length)
    (a : Fin 4) : StageList.vertexAt (StageList.oriented ts v) i a =
      StageList.vertexAt ts i ((if v.getD i 0 = 0 then 1 else swap 0 1 : Perm (Fin 4)) a) := by
  have hlen : i < (StageList.oriented ts v).length := by simpa [StageList.oriented] using hi
  have hget : (StageList.oriented ts v).getD i [] = if v.getD i 0 = 0 then ts.getD i []
      else [StageList.vertexAt ts i 1, StageList.vertexAt ts i 0, StageList.vertexAt ts i 2,
        StageList.vertexAt ts i 3] := by
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [StageList.oriented, List.getElem_map, List.getElem_range]
  rw [StageList.vertexAt, hget]
  by_cases h0 : v.getD i 0 = 0
  · rw [if_pos h0, if_pos h0]
    rfl
  · rw [if_neg h0, if_neg h0]
    fin_cases a <;> rfl

/-- The tetrahedra written by a triangulation of a tube exterior have coherent orders. -/
theorem exists_isStageData_oriented {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (T : Triangulation (knotExterior τ)) {K : ℕ} {ts : List (List ℕ)}
    (hT : T.IsListedBy (compactFaceList K ts)) (hts : ∀ t ∈ ts, t.Pairwise (· < ·))
    (hlt : ∀ t ∈ ts, ∀ u ∈ t, u < K) (h4 : ∀ t ∈ ts, t.length = 4) (hnd : ts.Nodup) :
    ∃ v : List ℕ, v.length = ts.length ∧ (∀ x ∈ v, x ≤ 1) ∧
      IsStageData (StageList.vertices (StageList.oriented ts v)) := by
  have hM :=
    hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  have := hτ.compactSpace_knotExterior
  obtain ⟨w, hw, hiff⟩ := exists_isListing_oriented T hT hts hlt h4 hnd []
  obtain ⟨ε, hε⟩ := exists_isOrientation_tetraComplex T
  obtain ⟨c, hc⟩ := exists_swap_isStageData (T.isPseudoManifold_tetraComplex hM) hε hw
  refine ⟨List.ofFn fun i => if c i then 1 else 0, by simp [StageList.oriented], fun x hx => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    split <;> omega
  generalize hv : (List.ofFn fun i => if c i then 1 else 0) = v
  have hl : (StageList.oriented ts v).length = (StageList.oriented ts []).length := by
    simp [StageList.oriented]
  have hcast : ∀ {m k : ℕ} {u : Fin k → Fin 4 → Fin T.numVertices} (e : m = k),
      IsStageData u → IsStageData fun i => u (Fin.cast e i) := by
    intro m k u e h
    subst e
    exact h
  refine (hcast hl hc).relabel fun i a j b => ?_
  rw [hiff]
  have key : ∀ (i : Fin (StageList.oriented ts v).length) (a : Fin 4),
      StageList.vertices (StageList.oriented ts v) i a =
        StageList.vertices (StageList.oriented ts []) (Fin.cast hl i)
          ((if c (Fin.cast hl i) then swap 0 1 else 1 : Perm (Fin 4)) a) := fun i a => by
    have hi : (i : ℕ) < ts.length := by simpa [StageList.oriented] using i.isLt
    show StageList.vertexAt _ i a = StageList.vertexAt _ i _
    have hd : v.getD i 0 = if c (Fin.cast hl i) then 1 else 0 := by
      subst hv
      rw [List.getD_eq_getElem _ _ (by simp [StageList.oriented, hi]), List.getElem_ofFn]
      rfl
    rw [vertexAt_oriented ts v hi, hd]
    refine Eq.trans ?_ (vertexAt_oriented ts [] hi _).symm
    simp only [List.getD_nil, if_true]
    cases c (Fin.cast hl i) <;> simp
  rw [key, key]

/-- **A knotted diagram has a good small start of polynomial potential.** -/
theorem exists_startProgram_isGoodStage :
    ∃ p : Polynomial ℕ, ∀ D : PD, D.IsKnotDiagram → ¬ D.IsUnknotted →
      ∃ (v : List ℕ) (C : PatternedComplex),
        v.length ≤ p.eval D.toUnoriented.code.length ∧
        (∀ x ∈ v, x < 2 ^ p.eval D.toUnoriented.code.length) ∧
        startProgram D.toUnoriented.code v = some C.table ∧ C.IsGoodStage ∧ C.IsSmallStage ∧
        (∀ d, C.IsCore d) ∧ C.stagePotential ≤ p.eval D.toUnoriented.code.length := by
  obtain ⟨q, hq⟩ := exists_length_tubeTetrahedra_le
  obtain ⟨B, hB⟩ : ∃ B, B = PatternedComplex.potentialBase ^ (256 ^ 6) := ⟨_, rfl⟩
  refine ⟨q * Polynomial.C (B + 1) + 1, fun D hD hknot => ?_⟩
  obtain ⟨k, m, vs, hvs⟩ := D.isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o, L, hL, -⟩ := hvs.exists_isDiagramOf_ambientIsotopic
  have hr := PD.exists_isDiagramOf_iff_represents.1 ⟨o, hL⟩
  have hk := PD.isKnotDiagram_iff_toUnoriented.1 hD
  obtain rfl : k = 1 := hr.numComponents_eq.symm.trans hk
  obtain ⟨f, hf, hfs, hfd, hfK⟩ :=
    Knot.exists_isSmoothTube ⟨L.toPeriodOne, hr.numComponents_eq.symm.trans hk⟩
  let σ : SolidTorus → SphereThree := fun p => f (p.1, p.2)
  have hσ : IsSmoothTube σ := ⟨f, hf, hfs, hfd, fun _ => rfl⟩
  have hσt : IsTube σ := ⟨f, hf, fun _ => rfl⟩
  have hσK : tubeCore σ = L.toPeriodOne.sphereImage :=
    (congrArg Set.range (funext fun _ => rfl)).trans hfK
  have hnot : ¬ IsUnknotInSphere (tubeCore σ) := fun hu => hknot <| by
    rw [hσK, Knot.Link.sphereImage_toPeriodOne] at hu
    exact PD.isUnknotted_iff_toUnoriented.2 ⟨hk, L.toPeriodOne, hr,
      Knot.Link.isUnknot_toPeriodOne_iff.2 (Knot.Link.isotopic_of_isotopic_toSphere
        (Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2 hu))⟩
  have hplan := D.isPlanar_toUnoriented
  have hspec := (UnorientedDiagram.layoutRuns_spec hplan).2
  set R := D.toUnoriented.layoutRuns
  obtain ⟨T₀, hT, -⟩ := RunTube.exists_triangulation_exterior (R := R)
    (fun r hr => (hspec r hr).1) fun r hr => (hspec r hr).2
  obtain ⟨e⟩ := hr.nonempty_homeomorph_exterior_layoutRuns hplan hk hσ hσK
  let T : Triangulation (knotExterior σ) := { T₀ with homeo := T₀.homeo.trans e }
  have hts := fun t (ht : t ∈ RunTube.tetrahedra R) => RunTube.tetrahedra_increasing ht
  obtain ⟨v, hlen, hbit, hst⟩ := exists_isStageData_oriented hσt T
    (K := RunTube.poleVertex R + 1) (ts := RunTube.tetrahedra R) hT (fun t ht => (hts t ht).1)
    (fun t ht => (hts t ht).2.1) (fun t ht => (hts t ht).2.2) (RunTubeList.nodup_tetrahedra _)
  obtain ⟨w, hw, hiff⟩ := exists_isListing_oriented T (K := RunTube.poleVertex R + 1)
    (ts := RunTube.tetrahedra R) hT (fun t ht => (hts t ht).1) (fun t ht => (hts t ht).2.1)
    (fun t ht => (hts t ht).2.2) (RunTubeList.nodup_tetrahedra _) v
  have h' := hst.relabel hiff
  have hX := isExteriorData_of_isListing hσt h' hw
  have hval : (RunTube.tetrahedra R).length ≤ q.eval D.toUnoriented.code.length := by
    have := hq D.toUnoriented.code
    rwa [Canon.Complexity.runsIn_code] at this
  have hp : (q * Polynomial.C (B + 1) + 1).eval D.toUnoriented.code.length =
      q.eval D.toUnoriented.code.length * (B + 1) + 1 := by simp
  refine ⟨v, hst.start, ?_, fun x hx => ?_, ?_, ?_, hst.isSmallStage_start,
    fun d => hst.not_isPrismCell_start d, ?_⟩
  · rw [hp, hlen]
    exact (hval.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))).trans (Nat.le_succ _)
  · refine (hbit x hx).trans_lt ?_
    rw [hp]
    exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  · refine startProgram_eq_some_iff.2 ?_
    rw [Canon.Complexity.runsIn_code]
    exact ⟨hst, rfl⟩
  · rw [← IsStageData.start_relabel hiff hst h']
    exact ⟨h'.isSpherical_start, h'.isVertexCapped_start, h'.isBridgeless_start,
      h'.hasSteadyBridges_start, h'.hasSeparateCaps_start, h'.hasRegularVertices_start,
      h'.hasDiscLinks_start, h'.hasSphereCaps_start hX, h'.hasConnectedBoundary_start hX,
      h'.isExact_start hX, fun d hd => by simp [h'.mark_start d] at hd, h'.hasClosedMarks_start,
      isUseful_start_of_not_isUnknotInSphere hσt h' hw hnot, h'.hasEmbeddedRegions_start⟩
  · have hn : (StageList.oriented (RunTube.tetrahedra R) v).length ≤
        q.eval D.toUnoriented.code.length := by
      simpa [StageList.oriented] using hval
    rw [hp]
    refine hst.stagePotential_start_le.trans ?_
    rw [← hB]
    exact ((Nat.mul_le_mul_right B hn).trans (Nat.mul_le_mul_left _ (Nat.le_succ B))).trans
      (Nat.le_succ _)

end NormalSurfaces.Knottedness
