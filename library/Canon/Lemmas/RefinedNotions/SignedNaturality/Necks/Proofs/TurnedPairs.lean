/-
Pairs of rigid triangles of a long neck with the vertices permuted.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.Proofs.TurnedFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckSign

/-!
# Rigid pairs in the cyclic order

A rigid triangle of a long neck that is the pair of one of the surface and one of the torus
continues to the families with coordinates moved in the ends, and its rotation is such a pair again.
So the signs by which the orientations change in the cyclic order are compared on pairs.

## Main definitions

* `RefinedNotions.SignedNecks.IsRigidPair`: pairs of regular rigid triangles of a long neck.

## Main results

* `RefinedNotions.SignedNaturality.AreTurnSigns.eventually_exists_triangle`: rigid triangles in the
  cyclic order.
* `RefinedNotions.SignedNecks.IsRigidPair.exists_turn`: **rigid pairs in the cyclic order**.
* `RefinedNotions.SignedNecks.exists_isRigidPair_sign_turn`: the signs of these pairs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

open FarFloer.Signs (isTamedPath_of_isPath)
open FloerAnalysis.Orientation (IsTamedPath)

section Turn

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {h₁ : AreCrossing ![D.curve i, D.curve j, D.curve l]}
  {h₂ : AreCrossing ![D.curve l, D.curve i, D.curve j]}
  {ε ε' : SymmetricProductSpace D.Surface D.d → ℤˣ}

/-- **Rigid triangles in the cyclic order**, with their absolute signs. -/
theorem AreTurnSigns.eventually_exists_triangle (hε : AreTurnSigns Δ h₁ h₂ ε ε') (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {P : Fin 3 → D.PathOn}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {G : D.FamilyOn} {τ : ℝ} (hτ : 1 ≤ τ)
    (hG : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) τ G)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l}
    {s : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v}
    (hs : IsRegularTriangle p G (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 s.2.1)
    {u : ℝ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Tendsto u atTop (𝓝 s.2.1))
    (hmem : ∀ᶠ a in atTop, u a ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (moveEnds a (vertexPaths (P 0) (P 1) (P 2)) G) s.1.1 ∧
      IsRegularTriangle p (moveEnds a (vertexPaths (P 0) (P 1) (P 2)) G) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u a)) :
    ∀ᶠ a in atTop, (∃ P' : Fin 3 → D.PathOn,
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P' k)) ∧
        ∃ τ', 1 ≤ τ' ∧ IsTriangleFamily (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j)
          Δ.marked Δ.nearDiagonal Δ.metric (P' 0) (P' 1) (P' 2) τ'
          (rotateFamily (moveEnds a (vertexPaths (P 0) (P 1) (P 2)) G))) ∧
      ∃ r : Weighted.Triangle (D.curve l) (D.curve i) (D.curve j)
          (rotateFamily (moveEnds a (vertexPaths (P 0) (P 1) (P 2)) G)) (swapGenerator v) x
          (swapGenerator y),
        r.2.1 = rotateTriangle (u a) ∧
        IsRegularTriangle p (rotateFamily (moveEnds a (vertexPaths (P 0) (P 1) (P 2)) G))
          (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          v.1 x.1 y.1 r.2.1 ∧
        (absoluteRule _ _).triangle r = ε v.1 * ε' y.1 * (absoluteRule _ _).triangle s := by
  have hex : AreCrossing ![D.curve i, D.curve j, D.curve l] ∧
      ∃ J, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J :=
    ⟨h₁, P 0, isTamedPath_of_isPath (A := Δ.pairData i j hij) (hP 0)⟩
  have hr := fun k => isNearlySymmetricPathFor_reverse Δ (hP k)
  have hex' : AreCrossing ![D.curve l, D.curve i, D.curve j] ∧
      ∃ J, IsTamedPath (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) J :=
    ⟨h₂, _, isTamedPath_of_isPath (A := Δ.pairData l i hil.symm) (hr 2)⟩
  filter_upwards [hmem, hε (hP 0) (hP 1) (hP 2) hG hτ hp hp' s.1.2 s.2.2 hs hu
    (hmem.mono fun _ h => h.1) hex.2.choose_spec hex'.2.choose_spec, eventually_gt_atTop τ]
    with a ha hsign hτa
  refine ⟨⟨![fun s => P 2 (1 - s), P 0, fun s => P 1 (1 - s)], fun k => by
    fin_cases k
    exacts [hr 2, hP 0, hr 1], a + 2, by linarith, isTriangleFamily_rotateFamily_moveEnds Δ (hP 0)
      (hP 1) (hP 2) hG hτ hτa⟩, ⟨⟨rotateClass s.1.1, (isTriangleIndex_rotateClass_iff
        (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
        (D.transverse i j hij) (D.transverse i l hil) (D.transverse j l hjl)).2 s.1.2⟩,
      rotateTriangle (u a), rotateTriangle_mem_of_moveEnds Δ hG hτ hτa.le ha.1⟩, rfl,
    isRegularTriangle_rotate_moveEnds Δ hij hjl hil (hP 0) (hP 1) (hP 2) hG hτ hτa hp hp' ha.1 ha.2,
    ?_⟩
  have e : (absoluteRule _ _).triangle s = _ := dif_pos hex
  exact (dif_pos hex').trans (hsign.trans (congrArg _ e.symm))

end Turn

end RefinedNotions.SignedNaturality

namespace RefinedNotions.SignedNecks

open RefinedNotions.SignedNaturality HeegaardFloer.CurveFamily
open FloerTheory.TorusTwist (pointDiffeo)

section Pairs

variable {X : Type*} [TopologicalSpace X] [Nonempty X] {Y : Type*} [TopologicalSpace Y] {d : ℕ}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) Y}
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {u' : C(closedBall (0 : ℂ) 1, Y)}

/-- **Pairs continue**: maps near the first part of a pair form pairs that are near it. -/
theorem exists_tendsto_isPairDisc (h : IsPairDisc Θ u₀ e u') {ι : Type*} {l : Filter ι}
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)} (hu : Tendsto u l (𝓝 u₀)) :
    ∃ w : ι → C(closedBall (0 : ℂ) 1, Y), Tendsto w l (𝓝 u') ∧
      ∀ᶠ n in l, IsPairDisc Θ (u n) e (w n) := by
  obtain ⟨G, hG, hGv⟩ := exists_sumTuple_symm (X := X) (d := d)
  let F : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d) × closedBall (0 : ℂ) 1 →
    SymmetricProductSpace (X ⊕ AngleTorus) (d + 1) := fun q => sumTuple (q.1 q.2) (e q.2)
  have hF : Continuous F := by
    simp_rw [F, ← hGv (_, _)]
    exact G.continuousOn.comp_continuous (continuous_eval.prodMk (e.continuous.comp continuous_snd))
      fun z => hG ▸ mem_univ _
  have key : ∀ {K : Set (closedBall (0 : ℂ) 1)} {W : Set _}, IsCompact K → IsOpen W →
      (∀ z ∈ K, F (u₀, z) ∈ W) → ∀ᶠ n in l, ∀ z ∈ K, F (u n, z) ∈ W :=
    fun {K W} hK hW h => hu.eventually (hK.eventually_forall_of_forall_eventually
      (P := fun v z => F (v, z) ∈ W) fun z hz => hF.continuousAt.eventually_mem
        (hW.mem_nhds (h z hz)))
  classical
  set w : ι → C(closedBall (0 : ℂ) 1, Y) := fun n =>
    if h : ∀ z, sumTuple (u n z) (e z) ∈ Θ.source then (exists_isPairDisc_image h).choose else u'
  have hw : ∀ᶠ n in l, IsPairDisc Θ (u n) e (w n) := by
    filter_upwards [key isCompact_univ Θ.open_source fun z _ => h.mem_source z] with n hn
    have hn' : ∀ z, sumTuple (u n z) (e z) ∈ Θ.source := fun z => hn z (mem_univ z)
    have e : w n = (exists_isPairDisc_image hn').choose := dif_pos hn'
    exact e ▸ (exists_isPairDisc_image hn').choose_spec
  refine ⟨w, ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_, hw⟩
  filter_upwards [hw, key hK (Θ.isOpen_inter_preimage hU) fun z hz =>
    ⟨h.mem_source z, mem_preimage.2 (h.apply z ▸ hKU hz)⟩] with n hn hn' z hz
  rw [hn.apply z]
  exact (hn' z hz).2

/-- The rotated pair. -/
theorem isPairDisc_rotate (h : IsPairDisc Θ u₀ e u') :
    IsPairDisc Θ (rotateTriangle u₀) (rotateTriangle e) (rotateTriangle u') :=
  ⟨fun z => h.mem_source (vertexShift z), fun z => h.apply (vertexShift z)⟩

end Pairs

/-- Pairs of families with coordinates moved in the ends. -/
theorem moveEnds_prodMk {α β : Type*} (T : ℝ) (P : Fin 3 → ℝ → α) (P' : Fin 3 → ℝ → β) (K : ℂ → α)
    (K' : ℂ → β) (z : ℂ) :
    moveEnds T (fun k s => (P k s, P' k s)) (fun z => (K z, K' z)) z =
      (moveEnds T P K z, moveEnds T P' K' z) := by
  unfold moveEnds
  split_ifs <;> rfl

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

section Families

variable {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {G : D.FamilyOn}
  {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}

/-- The rotated families of a long neck. -/
theorem isNeckFamily_rotate (hG : IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G') :
    IsNeckFamily S C O t χ c hc hdis β Δ' Θ (rotateTriangle e) (rotateFamily G) (rotateFamily G') :=
  ⟨fun _ hz => hG.isNearlySymmetric _ (vertexShiftFun_mem_puncturedTriangle hz),
    fun _ hz => hG.isMarkedStructure _ (vertexShiftFun_mem_puncturedTriangle hz),
    fun z hz => hG.eq_I (vertexShift z) hz⟩

/-- **Families of a long neck with moved coordinates**, sufficiently deep in the ends. -/
theorem eventually_isNeckFamily_moveEnds (hG : IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G')
    (he : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ puncturedTriangle → ∃ i, e z ∈ range (T.circle i))
    {P : Fin 3 → D.PathOn} {P' : Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    {R : ℝ} (hR : 1 ≤ R)
    (hP : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
      G z = P k (stripCoordinate (vertexTurn k * z)))
    (hP' : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
      G' z = P' k (stripCoordinate (vertexTurn k * z))) :
    ∀ᶠ τ in atTop, IsNeckFamily S C O t χ c hc hdis β Δ' Θ e (moveEnds τ P G)
      (moveEnds τ P' G') := by
  have hM := (isCompact_markDiscs T.mark (2 * T.radius))
  have hZ : IsCompact (Subtype.val '' (e ⁻¹' markDiscs T.mark (2 * T.radius))) :=
    (hM.isClosed.preimage e.continuous).isCompact.image continuous_subtype_val
  filter_upwards [eventually_ge_atTop R, eventually_moveEnds_eq_self (P := P) (K := G) (by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    obtain ⟨i, hi⟩ := he z hn
    exact disjoint_left.1 (T.markDiscs_disjoint i) hz hi) hZ] with τ hτ hself
  have hval : ∀ z ∈ puncturedTriangle, ∃ z' ∈ puncturedTriangle,
      moveEnds τ P G z = G z' ∧ moveEnds τ P' G' z = G' z' := fun z hz => by
    obtain ⟨z', hz', h⟩ := exists_moveEnds_eq (P := fun k s => (P k s, P' k s))
      (K := fun z => (G z, G' z)) hR hτ (fun k z hz h => Prod.ext (hP k z hz h) (hP' k z hz h)) hz
    rw [moveEnds_prodMk] at h
    exact ⟨z', hz', congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨z', hz', h, -⟩ := hval z hz
    exact h ▸ hG.isNearlySymmetric z' hz'
  · obtain ⟨z', hz', h, h'⟩ := hval z hz
    rw [h, h']
    exact hG.isMarkedStructure z' hz'
  · rw [hself z ⟨z, hz, rfl⟩]
    exact hG.eq_I z hz

end Families

variable (S C O t χ c hc hdis β Δ' Θ) in
/-- `s` and `s'` are regular rigid triangles of families of the surface and of a long neck, for the
circles in the order `i`, `j`, `l`, and `s'` is the pair of `s` and the map `e` to the torus. -/
structure IsRigidPair [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin 3}
    (e : C(closedBall (0 : ℂ) 1, AngleTorus)) {G : D.FamilyOn}
    {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn} {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j l}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i l}
    (s : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v)
    (s' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) G' x' y' v') : Prop where
  /-- The families are those of a long neck, for the map to the torus. -/
  isNeckFamily : IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G'
  /-- That of the surface settles at nearly symmetric paths. -/
  family : ∃ P : Fin 3 → D.PathOn,
    (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k)) ∧
      ∃ τ, 1 ≤ τ ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) τ G
  /-- So does that of the neck. -/
  neck_family : ∃ P : Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn,
    (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric (P k)) ∧
      ∃ τ, 1 ≤ τ ∧ IsTriangleFamily
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)
        Δ'.marked Δ'.nearDiagonal Δ'.metric (P 0) (P 1) (P 2) τ G'
  /-- The triangle of the surface is regular. -/
  isRegularTriangle : IsRegularTriangle 3 G (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 s.2.1
  /-- So is that of the neck. -/
  neck_isRegularTriangle : IsRegularTriangle 3 G'
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)) x'.1 y'.1 v'.1 s'.2.1
  /-- It is the pair. -/
  isPairDisc : IsPairDisc Θ s.2.1 e s'.2.1

section Turn

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {i j l : Fin 3} {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {G : D.FamilyOn}
  {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn} {x : D.Generator i j}
  {y : D.Generator j l} {v : D.Generator i l}
  {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j l}
  {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i l}
  {s : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v}
  {s' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) G' x' y' v'}
include h

/-- **Rigid pairs in the cyclic order**, with the signs of the triangles. -/
theorem IsRigidPair.exists_turn (hρ : ρ ≤ 2 * T.radius) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hs : IsRigidPair S C O t χ c hc hdis β Δ' Θ e s s')
    {h₁ : AreCrossing ![D.curve i, D.curve j, D.curve l]}
    {h₂ : AreCrossing ![D.curve l, D.curve i, D.curve j]}
    {ε ε' : SymmetricProductSpace D.Surface D.d → ℤˣ} (hε : AreTurnSigns Δ h₁ h₂ ε ε')
    {h₁' : AreCrossing ![(modelMultiDiagram D c hc hdis T.isTorusSystem).curve i,
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j,
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l]}
    {h₂' : AreCrossing ![(modelMultiDiagram D c hc hdis T.isTorusSystem).curve l,
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i,
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j]}
    {η η' : SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℤˣ}
    (hη : AreTurnSigns Δ' h₁' h₂' η η') :
    ∃ (H : D.FamilyOn) (H' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn)
      (r : Weighted.Triangle (D.curve l) (D.curve i) (D.curve j) H (swapGenerator v) x
        (swapGenerator y))
      (r' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) H' (swapGenerator v') x'
        (swapGenerator y')),
      IsRigidPair S C O t χ c hc hdis β Δ' Θ (rotateTriangle e) r r' ∧
      (absoluteRule _ _).triangle r = ε v.1 * ε' y.1 * (absoluteRule _ _).triangle s ∧
      (absoluteRule _ _).triangle r' = η v'.1 * η' y'.1 * (absoluteRule _ _).triangle s' := by
  obtain ⟨P, hP, τ, hτ, hG⟩ := hs.family
  obtain ⟨P', hP', τ', hτ', hG'⟩ := hs.neck_family
  set F := fun a => moveEnds a (vertexPaths (P 0) (P 1) (P 2)) G
  set F' := fun a => moveEnds a (vertexPaths (P' 0) (P' 1) (P' 2)) G'
  obtain ⟨U₀, -, u, hu, hev⟩ := exists_tendsto_moveEnds Δ (hP 0) (hP 1) (hP 2) hG hτ hij hjl hil
    (p := 3) (by norm_num) ENNReal.ofNat_ne_top s.1.2 s.2.2 hs.isRegularTriangle
  obtain ⟨U, hU, w, hw, hev'⟩ := exists_tendsto_moveEnds Δ' (hP' 0) (hP' 1) (hP' 2) hG' hτ' hij hjl
    hil (p := 3) (by norm_num) ENNReal.ofNat_ne_top s'.1.2 s'.2.2 hs.neck_isRegularTriangle
  obtain ⟨u', hu', hpair⟩ := exists_tendsto_isPairDisc hs.isPairDisc hu
  -- the corners and the map to the torus
  obtain ⟨hW, -, -⟩ := id s.2.2
  obtain ⟨hW', hψ', hd'⟩ := id s'.2.2
  have hcorner : ∀ {z : closedBall (0 : ℂ) 1} {a : SymmetricProductSpace D.Surface D.d}
      {a' : SymmetricProductSpace (ModelSurface c) (D.d + 1)}, s.2.1 z = a → s'.2.1 z = a' →
      sumTuple a (e z) ∈ Θ.source ∧ a' = Θ (sumTuple a (e z)) := fun ha ha' =>
    ⟨ha ▸ hs.isPairDisc.mem_source _, ha'.symm.trans ((hs.isPairDisc.apply _).trans (by rw [ha]))⟩
  have hI : (-Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI' : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨hx, ex⟩ := hcorner (hW.1 ⟨_, hI⟩ rfl) (hW'.1 ⟨_, hI⟩ rfl)
  obtain ⟨hy, ey⟩ := hcorner (hW.2.1 ⟨_, h1⟩ rfl) (hW'.2.1 ⟨_, h1⟩ rfl)
  obtain ⟨hv, ev⟩ := hcorner (hW.2.2.1 ⟨_, hI'⟩ rfl) (hW'.2.2.1 ⟨_, hI'⟩ rfl)
  have hWe := ((h.isWhitneyTriangle_iff hs.isPairDisc hx hy hv i j l).1 (by
    rw [← ex, ← ey, ← ev]
    exact hW')).2
  have he := ((hs.isPairDisc.isFamilyDisc_iff h.contMDiffOn h.contMDiffOn_symm (F' := G')
    fun z hz => (hs.isNeckFamily.isMarkedStructure z
      (mem_puncturedTriangle_of_mem_ball hz)).intertwines).1 hd').2
  have hN := eventually_isNeckFamily_moveEnds hs.isNeckFamily (R := max τ τ')
    (P := vertexPaths (P 0) (P 1) (P 2)) (P' := vertexPaths (P' 0) (P' 1) (P' 2)) (fun z hz => by
      have hz' : (z : ℂ) = -Complex.I ∨ (z : ℂ) = -1 ∨ (z : ℂ) = Complex.I := by
        by_contra hn
        exact hz ⟨z.2, fun h => hn h⟩
      rcases hz' with h | h | h
      · exact ⟨i, hWe.2.2.2.1 z (by simp [h]) (by simp [h])⟩
      · exact ⟨j, hWe.2.2.2.2.1 z (by simp [h]) (by simp [h]) (by simp [h])⟩
      · exact ⟨i, hWe.2.2.2.1 z (by simp [h]) (by simp [h])⟩) (hτ.trans (le_max_left _ _))
    (fun k z hz hk => eq_vertexPaths (zero_le_one.trans hτ) hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 k hz
      ((le_max_left _ _).trans_lt hk))
    (fun k z hz hk => eq_vertexPaths (zero_le_one.trans hτ') hG'.2.2.1 hG'.2.2.2.1 hG'.2.2.2.2 k hz
      ((le_max_right _ _).trans_lt hk))
  obtain ⟨N, hNo, hNd, hN'⟩ := (modelMultiDiagram D c hc hdis T.isTorusSystem).exists_joinsCloseMaps
    (i := i) (j := j) (l := l)
  have hmem : ∀ᶠ a in atTop, u' a ∈ triangleModuli
      𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (F' a) s'.1.1 := by
    filter_upwards [hev, hpair, hN, hu'.eventually (eventually_triangleClass_eq hN' hNo hNd hW')]
      with a ha hp hNa hcl
    obtain ⟨hWa, -, hd⟩ := ha.1
    have hWa' := (h.isWhitneyTriangle_iff hp hx hy hv i j l).2 ⟨hWa, hWe⟩
    rw [← ex, ← ey, ← ev] at hWa'
    exact ⟨hWa', (hcl hWa').symm.trans hψ',
      (h.isFamilyDisc_iff_of_isNeckFamily hp hρ hNa he).2 hd⟩
  have hreg : ∀ᶠ a in atTop, IsRegularTriangle 3 (F' a)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)) x'.1 y'.1 v'.1
      (u' a) := by
    filter_upwards [hmem, hev', hu'.eventually hU] with a ha hwa hUa
    exact hwa.2.2 _ hUa ha ▸ hwa.2.1
  obtain ⟨a, ⟨⟨⟨hF, r, hr, hrr, hε⟩, hF', r', hr', hrr', hη⟩, hpa⟩, hNa⟩ :=
    (((hε.eventually_exists_triangle hij hjl hil hP hτ hG (by norm_num) ENNReal.ofNat_ne_top
      hs.isRegularTriangle hu (hev.mono fun _ h => ⟨h.1, h.2.1⟩)).and
    (hη.eventually_exists_triangle hij hjl hil hP' hτ' hG' (by norm_num) ENNReal.ofNat_ne_top
      hs.neck_isRegularTriangle hu' (hmem.and hreg))).and hpair |>.and hN).exists
  exact ⟨_, _, r, r', ⟨isNeckFamily_rotate hNa, hF, hF', hrr, hrr', by
    rw [hr, hr']
    exact isPairDisc_rotate hpa⟩, hε, hη⟩

end Turn

section Signs

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hρ : ρ < 2 * T.radius)
  [Fact (1 ≤ (3 : ℝ≥0∞))] [NeZero D.d] (hT : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {i j l : Fin 3}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p q r : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  (hq : q ∈ range (T.circle j) ∩ range (T.circle l))
  (hr : r ∈ range (T.circle i) ∩ range (T.circle l)) {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
  (hw : ∀ z, w z = pointDiffeo.symm (e z)) (hfac : IsTorusFactor T i j l (pointDiffeo.symm p)
    (pointDiffeo.symm q) (pointDiffeo.symm r) w)

include h hρ hT hw hfac

/-- **The signs of rigid pairs** with one triangle of the torus: the triangle of the neck has the
sign of that of the surface, up to one sign and those of the corners. -/
theorem exists_isRigidPair_sign :
    ∃ κ : ℤˣ, ∀ {G : D.FamilyOn} {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
      {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {s : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v}
      {s' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) G'
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
        (overGenerator hc hdis T.isTorusSystem v hr)},
      IsRigidPair S C O t χ c hc hdis β Δ' Θ e s s' →
        (absoluteRule _ _).triangle s' =
          κ * factorSign D.d (pointDiffeo.symm p) (pointDiffeo.symm q) (pointDiffeo.symm r)
              (circleTriple T hij hjl hil) (crossingFrame (D.curve i) (D.curve j) x.1).1
              (crossingFrame (D.curve j) (D.curve l) y.1).1
              (crossingFrame (D.curve i) (D.curve l) v.1).1 * (absoluteRule _ _).triangle s := by
  obtain ⟨κ, hκ⟩ := exists_absoluteRule_pair h hT hρ hij hjl hil hw hfac
  refine ⟨κ, fun {G G' x y v s s'} hs => ?_⟩
  obtain ⟨P, hP, τ, -, hG⟩ := hs.family
  obtain ⟨P', hP', τ', -, hG'⟩ := hs.neck_family
  exact hκ hs.isNeckFamily hP hP' hG hG' x y v _ _ _
    (h.apply_of_mem_torus x.2.1 (hT _ hp.1)).2.symm (h.apply_of_mem_torus y.2.1 (hT _ hq.1)).2.symm
    (h.apply_of_mem_torus v.2.1 (hT _ hr.1)).2.symm s s' hs.isRegularTriangle hs.isPairDisc

variable {h₁ : AreCrossing ![D.curve i, D.curve j, D.curve l]}
  {h₂ : AreCrossing ![D.curve l, D.curve i, D.curve j]}
  {ε ε' : SymmetricProductSpace D.Surface D.d → ℤˣ} (hε : AreTurnSigns Δ h₁ h₂ ε ε')
  {h₁' : AreCrossing ![(modelMultiDiagram D c hc hdis T.isTorusSystem).curve i,
    (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j,
    (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l]}
  {h₂' : AreCrossing ![(modelMultiDiagram D c hc hdis T.isTorusSystem).curve l,
    (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i,
    (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j]}
  {η η' : SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℤˣ}
  (hη : AreTurnSigns Δ' h₁' h₂' η η')

include hε hη

/-- **The signs of rigid pairs in the cyclic order**: so it is for the rotated triangles, when both
signs are changed as their orientations are. -/
theorem exists_isRigidPair_sign_turn :
    ∃ κ : ℤˣ, ∀ {G : D.FamilyOn} {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
      {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {s : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v}
      {s' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) G'
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
        (overGenerator hc hdis T.isTorusSystem v hr)},
      IsRigidPair S C O t χ c hc hdis β Δ' Θ e s s' →
        (η (overGenerator hc hdis T.isTorusSystem v hr).1 *
            η' (overGenerator hc hdis T.isTorusSystem y hq).1 : ℤˣ) *
            (absoluteRule _ _).triangle s' =
          (κ * factorSign D.d (pointDiffeo.symm r) (pointDiffeo.symm p) (pointDiffeo.symm q)
              (circleTriple T hil.symm hij hjl.symm) (crossingFrame (D.curve l) (D.curve i) v.1).1
              (crossingFrame (D.curve i) (D.curve j) x.1).1
              (crossingFrame (D.curve l) (D.curve j) y.1).1 : ℤˣ) *
            ((ε v.1 * ε' y.1 : ℤˣ) * (absoluteRule _ _).triangle s) := by
  obtain ⟨κ, hκ⟩ := exists_isRigidPair_sign h hρ hT hil.symm hij hjl.symm hr.symm hp hq.symm
    (e := rotateTriangle e) (w := rotateTriangle w) (fun z => hw (vertexShift z))
    (hfac.rotate hij hjl hil)
  refine ⟨κ, fun {G G' x y v s s'} hs => ?_⟩
  obtain ⟨H, H', r, r', hr, e₁, e₂⟩ := hs.exists_turn h hρ.le hij hjl hil hε hη
  have := hκ (s := r) (s' := r') hr
  exact e₂.symm.trans (this.trans (congrArg _ e₁))

/-- **The signs of rigid pairs in the order that begins with the second family.** -/
theorem exists_isRigidPair_sign_turn_twice
    {h₃ : AreCrossing ![D.curve j, D.curve l, D.curve i]}
    {δ δ' : SymmetricProductSpace D.Surface D.d → ℤˣ} (hδ : AreTurnSigns Δ h₂ h₃ δ δ')
    {h₃' : AreCrossing ![(modelMultiDiagram D c hc hdis T.isTorusSystem).curve j,
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l,
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i]}
    {ζ ζ' : SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℤˣ}
    (hζ : AreTurnSigns Δ' h₂' h₃' ζ ζ') :
    ∃ κ : ℤˣ, ∀ {G : D.FamilyOn} {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
      {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {s : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) G x y v}
      {s' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve l) G'
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
        (overGenerator hc hdis T.isTorusSystem v hr)},
      IsRigidPair S C O t χ c hc hdis β Δ' Θ e s s' →
        (ζ (overGenerator hc hdis T.isTorusSystem y hq).1 *
            ζ' (overGenerator hc hdis T.isTorusSystem x hp).1 *
            (η (overGenerator hc hdis T.isTorusSystem v hr).1 *
              η' (overGenerator hc hdis T.isTorusSystem y hq).1) : ℤˣ) *
            (absoluteRule _ _).triangle s' =
          (κ * factorSign D.d (pointDiffeo.symm q) (pointDiffeo.symm r) (pointDiffeo.symm p)
              (circleTriple T hjl hil.symm hij.symm) (crossingFrame (D.curve j) (D.curve l) y.1).1
              (crossingFrame (D.curve l) (D.curve i) v.1).1
              (crossingFrame (D.curve j) (D.curve i) x.1).1 : ℤˣ) *
            ((δ y.1 * δ' x.1 * (ε v.1 * ε' y.1) : ℤˣ) * (absoluteRule _ _).triangle s) := by
  obtain ⟨κ, hκ⟩ := exists_isRigidPair_sign_turn h hρ hT hil.symm hij hjl.symm hr.symm hp hq.symm
    (e := rotateTriangle e) (w := rotateTriangle w) (fun z => hw (vertexShift z))
    (hfac.rotate hij hjl hil) hδ hζ
  refine ⟨κ, fun {G G' x y v s s'} hs => ?_⟩
  obtain ⟨H, H', r, r', hr, e₁, e₂⟩ := hs.exists_turn h hρ.le hij hjl hil hε hη
  have := hκ (s := r) (s' := r') hr
  exact (mul_assoc _ _ _).trans ((congrArg _ e₂.symm).trans (this.trans
    (congrArg _ ((congrArg _ e₁).trans (mul_assoc _ _ _).symm))))

end Signs

end RefinedNotions.SignedNecks
