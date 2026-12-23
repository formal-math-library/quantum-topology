/-
Changes of the upper circles near a long neck, for the hat complexes.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatCounts
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.NeckPairings
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps

/-!
# Triangle maps of hat complexes near a long neck

Let an admissible triple of families of circles be stabilised in the region of the basepoint, with a
long neck.  In the hat complexes only the discs and triangles count that avoid the basepoint, and
near the neck these are the ones of the triple, whatever the domains of the other ones are.  So the
inclusion commutes with the changes of the upper circles, up to homotopy, without a bound for the
domains of the pairs with the third family.

## Main results

* `RefinedNotions.levelMap_hat_comp_chainsOn`: maps of hat complexes with given coefficients.
* `RefinedNotions.eventually_discs_eq`: the discs near a long neck.
* `RefinedNotions.eventually_exists_isRegularFamily_hat`: regular families with the triangles of the
  triple.
* `RefinedNotions.eventually_upper_comp_hat`: changes of the upper circles commute with the inclusion.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles triangles_of_neg)
open FloerTheory.TriangleEdges (cornerSum)
open FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles FurtherProofs.ContactClass
open scoped NNReal ENNReal TensorProduct

noncomputable section

namespace RefinedNotions

section Levels

variable {R A A' B B' C C' : Type*} [CommRing R]

/-- **Maps of hat complexes** with the coefficients of others on the generators over some. -/
theorem levelMap_hat_comp_chainsOn {ι : A → A'} {κ : C → C'} (hκ : Bijective κ)
    {c : A → C → ℤ → R} {c' : A' → C' → ℤ → R} (h : ∀ x v, c' (ι x) (κ v) 0 = c x v 0) :
    levelMap c' Flavour.hat.levels ∘ₗ chainsOn R Flavour.hat.levels ι =
      chainsOn R Flavour.hat.levels κ ∘ₗ levelMap c Flavour.hat.levels := by
  rw [levelMap_hat_congr (a := c) (b := fun x v _ => c x v 0) fun _ _ => rfl,
    levelMap_hat_congr (a := c') (b := fun x v _ => c' x v 0) fun _ _ => rfl]
  exact levelMap_comp_chainsOn hκ fun x v _ => h x v

/-- Products with a chain over another one, in multiplicity zero, for counts that vanish in negative
multiplicities. -/
theorem cornerSum_chainsOn_zero {β : B → B'} {a : A → B → C → ℤ → R} {a' : A' → B' → C' → ℤ → R}
    {x : A} {x' : A'} {v : C} {v' : C'} (ha : ∀ y n, n < 0 → a x y v n = 0)
    (ha' : ∀ y n, n < 0 → a' x' y v' n = 0) (h : ∀ y, a' x' (β y) v' 0 = a x y v 0)
    (u : B × ↥(Iic (0 : ℤ)) →₀ R) :
    cornerSum a' (chainsOn R (Iic 0) β u) x' v' 0 = cornerSum a u x v 0 := by
  refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
    (Finsupp.sum_congr fun q _ => congrArg (u q * ·) ?_)
  show a' x' (β q.1) v' (0 + (q.2 : ℤ)) = a x q.1 v (0 + (q.2 : ℤ))
  rw [zero_add]
  rcases (show (q.2 : ℤ) ≤ 0 from q.2.2).lt_or_eq with hq | hq
  · rw [ha _ _ hq, ha' _ _ hq]
  · rw [hq, h]

end Levels

/-- The numbers of discs of multiplicity zero are the entries of the hat differential. -/
theorem discs_zero {N : ℕ} {D : MultiDiagram N} (hk : D.k = 1) (m : Fin D.k) {i j : Fin N}
    (hij : i ≠ j) (P : D.PathOn) (x y : D.Generator i j) :
    discs m P x y 0 = (D.pair i j hij).hatDifferential P (Finsupp.single x 1) y := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  exact (MinusTriangle.levelCount_zero D.w m P x y).symm

section Lift

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {T : MarkedCircles}
  {i j : Fin 3} {m : Fin D.k} {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))

/-- **The inclusion is a map of hat complexes**, for families in the other order and reversed paths,
when the discs without the basepoint are those of the triple. -/
theorem isEquivariantChainMap_hat (hij : i ≠ j) {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p)
    (H : ∀ x y : D.Generator i j, discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hp) 0 =
        discs m J x y 0) {S : Set (D.Generator j i)}
    {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j i)}
    (hS : AreAbove hc hdis T.isTorusSystem S S') :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S Flavour.hat.levels)
      (pathDifferential m .hat S fun s => J (1 - s)) (lowerLevel (ZMod 2) S' Flavour.hat.levels)
      (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m .hat S'
        fun s => P (1 - s)) (chainsOn (ZMod 2) Flavour.hat.levels (hS.lift hp.symm)) :=
  ⟨(lowerLevel_comp_chainsOn _).symm, (levelMap_hat_comp_chainsOn (hS.bijective_lift hp.symm
    fun r hr => hall r hr.symm) fun x y => (discs_reverse (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) hij P (overGenerator hc hdis T.isTorusSystem (swapGenerator y.1) hp)
      (overGenerator hc hdis T.isTorusSystem (swapGenerator x.1) hp) 0).trans
        ((H _ _).trans (discs_reverse hij J _ _ 0).symm)).symm⟩

/-- Products with a chain over one of torsion generators, in hat complexes. -/
theorem levelMap_cornerSum_hat
    (hS : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m i j)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j))
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hθ : ofBlock _ _ (torsionPart m θ) = θ)
    {A A' C C' : Type*} {ι : A → A'} {κ : C → C'} (hκ : Bijective κ)
    {a : A → torsionGenerators D m i j → C → ℤ → ZMod 2}
    {a' : A' → torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j → C' → ℤ →
      ZMod 2} (ha : ∀ y x v n, n < 0 → a y x v n = 0) (ha' : ∀ y x v n, n < 0 → a' y x v n = 0)
    (h : ∀ y x v, a' (ι y) (hS.lift hp x) (κ v) 0 = a y x v 0) :
    levelMap (cornerSum a' (torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
        (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp) θ)))
          Flavour.hat.levels ∘ₗ chainsOn (ZMod 2) Flavour.hat.levels ι =
      chainsOn (ZMod 2) Flavour.hat.levels κ ∘ₗ
        levelMap (cornerSum a (torsionPart m θ)) Flavour.hat.levels := by
  rw [torsionPart_chainsOn hS hp hθ]
  exact levelMap_hat_comp_chainsOn hκ fun y v => cornerSum_chainsOn_zero (fun _ _ => ha _ _ _ _)
    (fun _ _ => ha' _ _ _ _) (fun x => h y x v) _

end Lift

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
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hT : T.IsThinTriple) (hk : D.k = 1)
  (hρ : ρ < 2 * T.radius)
  (hw : ∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0))
  (hD' : (modelMultiDiagram D c hc hdis T.isTorusSystem).IsAdmissible) {m : Fin D.k}
include h hT hk hρ hw hD'

/-- **The discs near a long neck** without the basepoint are those of the triple. -/
theorem eventually_discs_eq (hD : D.IsAdmissible) {i j : Fin 3} (hij : i < j) {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ x y : D.Generator i j,
      discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hp)
          0 = discs m (J i j) x y 0 := by
  filter_upwards [eventually_hatDifferential_eq Δ' hD' hij.ne (h.path i j hij)
    (isLowHatRegular_neck h hT hk hρ hw hij)] with P hP x y
  exact (discs_zero (D := modelMultiDiagram D c hc hdis T.isTorusSystem) hk m hij.ne P _ _).trans
    ((DFunLike.congr_fun (LinearMap.congr_fun hP _) _).trans
      (((hatDifferential_neck_apply h hT hk hρ hw hD hij x y hp hp).1 rfl).trans
        (discs_zero hk m hij.ne _ x y).symm))

/-- **Regular families near a long neck**: over all paths near those of the neck at two vertices
there are a regular path at the first vertex, with the top generator over a given one, and a regular
family with the triangles of the triple that avoid the basepoint. -/
theorem eventually_exists_isRegularFamily_hat (hd : HasSplitDiscs S hc hdis J' Θ) {n : ℕ}
    (hn : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hVm : V 0 1 = torsionGenerators D m 0 1)
    {θ : D.Generator 0 1 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) (J 0 1) θ)
    {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide))
      .minus (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1)) :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      ∃ P₀ L, Δ'.IsRegularPath 3 0 1 (by decide) P₀ ∧
        IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) P₀ (chainsOn (ZMod 2) (Iic 0)
            (fun x => overGenerator hc hdis T.isTorusSystem x hT.crossing_mem) θ) ∧
        Δ'.IsRegularFamily 3 (trianglePaths 0 2 P₀ P.1 P.2) 0 1 2 L ∧
        ∀ x y v, triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
          (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
          (overGenerator hc hdis T.isTorusSystem y hq)
          (overGenerator hc hdis T.isTorusSystem v hr) 0 = triangles m K x y v 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨l, hl, hfam⟩ := h.family
  have h₁ := eventually_exists_isFamilyOver Δ' hD' h01 (by decide) h02 (h.path 0 1 (by decide))
    (h.path 1 2 (by decide)) (h.path 0 2 (by decide))
    (isLowHatRegular_neck h hT hk hρ hw (by decide))
    (isLowHatRegular_neck h hT hk hρ hw (by decide))
    (isLowHatRegular_neck h hT hk hρ hw (by decide)) hl hfam (isHatRegularFamily_neck h hT hk hρ hw)
  have h₂ := eventually_hasCountsAbove (i := 0) (j := 1) h hd hT.hasSimpleDiscs hT.hasOldDiscs hk
    hρ.le (by decide) hn (hT.neg_one_le_discIndex 0 1)
    (hVm ▸ fun x hx y hxy => (isClassClosed_torsionGenerators m h01 x y hxy).1 hx) m
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 h₁
  obtain ⟨P₀, hP₀, hP₀A, hP₀c⟩ := ((frequently_isRegularPath Δ' h01
    (h.path 0 1 (by decide))).and_eventually (hA.and h₂)).exists
  filter_upwards [hE] with P hP
  obtain ⟨L, hL, e⟩ := hAE hP₀A hP
  refine ⟨P₀, L, hP₀, ?_, hL, fun x y v => ?_⟩
  · rw [hVm] at hP₀c
    exact hP₀c.isTopGenerator hT.hasOldDiscs hk (by decide) hτ hset hP₀ hT.crossing_mem hlow hθ
  · refine (triangleMap_single_apply (D := modelMultiDiagram D c hc hdis T.isTorusSystem) hk m h02 L
      _ _ _).symm.trans ((DFunLike.congr_fun (LinearMap.congr_fun e _) _).trans
        ((triangleMap_neck_apply h hT hk hρ hw x y v hT.crossing_mem hq hr).trans ?_))
    rw [(hT.triangles_eq hq hr).1, Nat.cast_one, mul_one]
    exact triangleMap_single_apply hk m h02 K x y v

/-- **Changes of the upper circles commute with the inclusion** of hat complexes near a long
neck. -/
theorem eventually_upper_comp_hat (hd : HasSplitDiscs S hc hdis J' Θ) (hD : D.IsAdmissible) {n : ℕ}
    (hn : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hVm : V 0 1 = torsionGenerators D m 0 1)
    {θ : D.Generator 0 1 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) (J 0 1) θ)
    {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)) {S₁ : Set (D.Generator 2 0)}
    {S₃ : Set (D.Generator 2 1)}
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 0)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 1)}
    (h₁ : AreAbove hc hdis T.isTorusSystem S₁ S₁') (h₃ : AreAbove hc hdis T.isTorusSystem S₃ S₃')
    (H : IsProductSetting D m .hat .minus .hat S₁ (torsionGenerators D m 0 1) S₃)
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m .hat .minus .hat S₁'
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1) S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ φ φ', IsUpperMap Δ m .hat H.ne.2.1 (fun s => J 0 2 (1 - s)) (fun s => J 1 2 (1 - s)) φ →
        IsUpperMap Δ' m .hat H.ne.2.1 (fun s => P.2 (1 - s)) (fun s => P.1 (1 - s)) φ' →
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S₁ Flavour.hat.levels)
          (pathDifferential m .hat S₁ fun s => J 0 2 (1 - s))
          (lowerLevel (ZMod 2) S₃' Flavour.hat.levels)
          (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m .hat S₃'
            fun s => P.1 (1 - s))
          (φ' ∘ₗ chainsOn (ZMod 2) Flavour.hat.levels (h₁.lift hr.symm))
          (chainsOn (ZMod 2) Flavour.hat.levels (h₃.lift hq.symm) ∘ₗ φ) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  filter_upwards [eventually_exists_isRegularFamily_hat h hT hk hρ hw hD' hd hn hVm hθ hq hr H'.snd,
    (eventually_discs_eq h hT hk hρ hw hD' (m := m) hD (by decide) hq).prod_inl _,
    (eventually_discs_eq h hT hk hρ hw hD' (m := m) hD (by decide) hr).prod_inr _]
    with P hP k₂ k₃ hP₁ hP₂ φ φ' hφ hφ'
  obtain ⟨P₀, L, hP₀, hθ', hL, hcount⟩ := hP
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (by decide) hT.exists_isCrossingDegree.choose_spec.1
  have hφ₀ := isUpperMap_turned H (S.regular_path 0 1 (by decide)) (S.regular_path 1 2 (by decide))
    (S.regular_path 0 2 (by decide)) S.regular_family hθ
  have hφ₀' := isUpperMap_turned H' (J := trianglePaths 0 2 P₀ P.1 P.2) hP₀ hP₁ hP₂ hL hθ'
  have e := levelMap_cornerSum_hat hT.crossing_mem hS (ofBlock_torsionPart H.ne.2.1 hθ)
    (h₃.bijective_lift hq.symm fun s hs => hT.crossing_eq h12 hs.symm hq) (ι := h₁.lift hr.symm)
    (a := fun (y : S₁) (x : torsionGenerators D m 0 1) (v : S₃) =>
      triangles m K x.1 (swapGenerator v.1) (swapGenerator y.1)) (a' := fun (y : S₁')
        (x : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1) (v : S₃') =>
      triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L x.1
        (swapGenerator v.1) (swapGenerator y.1))
    (fun _ _ _ _ => triangles_of_neg S.regular_family m _ _ _)
    (fun _ _ _ _ => triangles_of_neg hL m _ _ _)
    fun y x v => hcount x.1 (swapGenerator v.1) (swapGenerator y.1)
  exact ((hφ'.areHomotopicAt H' (isRegularPath_reverse hP₂) (isRegularPath_reverse hP₁)
    hφ₀').comp_right (isEquivariantChainMap_hat hr h02 (fun s hs => hT.crossing_eq h02 hs hr) k₃
      h₁)).trans (e ▸ (hφ₀.areHomotopicAt H
        (isRegularPath_reverse (S.regular_path 0 2 (by decide)))
        (isRegularPath_reverse (S.regular_path 1 2 (by decide))) hφ).comp_left
          (isEquivariantChainMap_hat hq h12 (fun s hs => hT.crossing_eq h12 hs hq) k₂ h₃))

end RefinedNotions

end
