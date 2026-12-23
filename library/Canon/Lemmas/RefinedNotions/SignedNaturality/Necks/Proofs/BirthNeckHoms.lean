/-
The exchange of the circles of a thin pair near a long neck, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.QuotientCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.LowerNeckHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.UpperNeckHoms

/-!
# Births near a long neck

The second family of a long neck is that of the lower circles, and the other two are upper ones.
The circles of the torus in the first two families cross twice.  The generators over the upper
crossing make a quotient of the complex of the model, and with this projection the morphism of a hat
top of the third and the first family is that of the surface.

## Main results

* `RefinedNotions.SignedNaturality.eventually_isMap_partChains`: the quotient near a long neck.
* `RefinedNotions.SignedNaturality.eventually_mono_isUpperHom`: the monomorphism.
-/

open CategoryTheory Set Metric Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {m : Fin D.k}
  {σ : SignRule D.Surface D.d}
  {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
    (modelMultiDiagram D c hc hdis T.isTorusSystem).d}

/-- **The torsion generators of the model** for the two families in the other order. -/
theorem areAbove_torsionGenerators_symm {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    {i j : Fin 3} (hij : i < j) {τ : AngleTorus → ℤ} (hτ : T.IsCrossingDegree i j τ) :
    AreAbove hc hdis T.isTorusSystem (torsionGenerators D m j i)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m j i) := fun x _ hp =>
  (swapGenerator_mem_torsionGenerators_iff (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
    hij.ne (x := overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm)).trans
      ((areAbove_torsionGenerators hold hk hij hτ _ _ _).trans
        (swapGenerator_mem_torsionGenerators_iff m hij.ne'))

/-- **The hat top near a long neck** for the two families in the other order, when the circles of
the torus cross once. -/
theorem SignRule.HasCountsAbove.isHatTop_symm {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    {i j : Fin 3} (hij : i < j) {τ : AngleTorus → ℤ} (hτ : T.IsCrossingDegree i j τ)
    {ε : AngleTorus → D.Generator j i → ℤˣ} {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T σ σ' m (torsionGenerators D m j i) ε J P) {p : AngleTorus}
    (hp : p ∈ range (T.circle j) ∩ range (T.circle i))
    (hall : ∀ r ∈ range (T.circle j) ∩ range (T.circle i), r = p)
    {θ : torsionGenerators D m j i →₀ ℤ} (hθ : σ.IsHatTop m J θ) :
    σ'.IsHatTop (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P (signedChains
      ((areAbove_torsionGenerators_symm hold hk hij hτ).lift hp) (fun x => ε p x.1) θ) :=
  hθ.signedChains (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) hk hk hij.ne' hij.ne'
    (hasDegreeDifference_overGenerator_symm_iff hold hk hij hτ hp.symm)
    (bijective_overGenerator hp hall) ((H.exists_unit hp).imp fun _ hu x y => hu x.1 x.2 y.1 y.2)

variable {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
  {V : ∀ i j, Set (D.Generator i j)} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) {N : ℕ} {W : C(D.Surface, Circle)}
  {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)}
  (hW : ∀ x ∈ circleUnion D, W' (oldMap c x) = W x)
  (hW' : ∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1)
  {A : Set (Fin D.d → Circle → D.Surface)}
  {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
    (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)}
  (hA : ∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A')
  (hσ : σ = (absoluteRule _ _).twist (classTwist W A))
  (hσ' : σ' = (absoluteRule _ _).twist (classTwist W' A'))

/-- Generators over different ones are different. -/
theorem injective_lift_crossing {S' : Set ((modelMultiDiagram D c hc hdis
    T.isTorusSystem).Generator 1 0)} {V₀ : Set (D.Generator 1 0)}
    (hS : AreAbove hc hdis T.isTorusSystem V₀ S') (hT : T.IsThinTriple) :
    Injective (hS.lift hT.crossing_mem.symm) :=
  fun _ _ e => (hS.lift_inj hT.crossing_mem.symm hT.crossing_mem.symm e).1

include h hd hT hk hW hW' hA hσ hσ'

/-- **The quotient near a long neck**: the generators over the upper crossing of the first two
families, in the other order. -/
theorem eventually_isMap_partChains (hρ : ρ ≤ 2 * T.radius)
    (hN : HasLowDomainBound (D.pair 0 1 (by decide)) (V 0 1) N)
    (hV : ∀ x ∈ V 0 1, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V 0 1)
    {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0)}
    (hS : AreAbove hc hdis T.isTorusSystem (swapSet (V 0 1)) S') :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 0) (by decide) fun s => J' 0 1 (1 - s),
      (σ'.pathComplex (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P S').IsMap
        (σ.pathComplex m (fun s => J 0 1 (1 - s)) (swapSet (V 0 1)))
        (ClassComplex.partChains (injective_lift_crossing hS hT) fun x =>
          SignedNecks.neckSign T (AngleTorus.proj (-(π / 2 : ℝ))) x.1) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  subst hσ hσ'
  filter_upwards [eventually_discs_neck_reverse h hd hT hk hρ h01 hN hV,
    eventually_classTwist_discs_reverse_eq_zero h hd hT hk hρ h01 hN hV] with P hP hP'
  refine ClassComplex.isMap_partChains _ (fun x y hxy => ?_) (fun x y => ?_) fun v y hv => ?_
  · exact (joinedPoints_overGenerator_iff_swap hT.hasOldDiscs hk h01 hτ hT.crossing_mem.symm
      hT.crossing_mem.symm).1 hxy
  · refine (SignRule.differential_single_one (D := modelMultiDiagram D c hc hdis T.isTorusSystem)
      h01.ne' _ m P _ _).trans ((hP hW hW' hA m hT.crossing_mem _ y.2 _ x.2).trans ?_)
    exact congrArg (_ * ·) (SignRule.differential_single_one h01.ne' _ m _ x y).symm
  · obtain ⟨x, q, hq, rfl⟩ := hS.exists_eq_lift v
    by_cases hqp : q = AngleTorus.proj (-(π / 2 : ℝ))
    · subst hqp
      exact ⟨x, rfl⟩
    · refine absurd ((SignRule.differential_single_one (D := modelMultiDiagram D c hc hdis
        T.isTorusSystem) h01.ne' _ m P _ _).trans (hP' hW hW' hA m hT.crossing_mem hq.symm
          (Ne.symm hqp) ?_ y.2 x.2)) hv
      rw [hτ.discIndex_eq, (hlow q hq.symm hqp).1]
      omega

/-- **Births**: near a long neck the morphism of a hat top of the third and the first family is a
monomorphism if that of the surface is one. -/
theorem eventually_mono_isUpperHom [Fact (1 ≤ (3 : ℝ≥0∞))] (hs : HasSplitTriangles S hc hdis K' Θ)
    (hρ : ρ < 2 * T.radius) (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    (hVm : V 0 2 = torsionGenerators D m 0 2)
    (htop : σ.HasHatTop m 2 0 fun s => J 0 2 (1 - s))
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (V 1 2) S₁')
    (h₃ : AreAbove hc hdis T.isTorusSystem (swapSet (V 0 1)) S₃')
    (H : IsUpperCorner D m (V 1 2) (swapSet (V 0 1)))
    (H' : IsUpperCorner (modelMultiDiagram D c hc hdis T.isTorusSystem) m S₁' S₃')
    (hmono : ∀ φ : (σ.pathComplex m (J 1 2) (V 1 2)).group ⟶
      (σ.pathComplex m (fun s => J 0 1 (1 - s)) (swapSet (V 0 1))).group,
      σ.IsUpperHom Δ m H.product.ne.2.1 (J 1 2) (fun s => J 0 1 (1 - s)) φ → Mono φ) :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 1) (j := 0) (by decide) (fun s => J' 0 1 (1 - s)),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 1 0 (by decide) P.2 →
      SignRule.HasMonoUpperHom (D := modelMultiDiagram D c hc hdis T.isTorusSystem) σ' Δ' m
        H.product.ne.2.1 S₁' S₃' P.1 P.2 := by
  have h12 : (1 : Fin 3) < 2 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have hlaw : σ.IsLawful m := hσ ▸ isLawful_twist_absoluteRule _ m
  have hlaw' : σ'.IsLawful (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m :=
    hσ' ▸ isLawful_twist_absoluteRule (D := modelMultiDiagram D c hc hdis T.isTorusSystem) _ m
  obtain ⟨q, hq, hq'⟩ := hT.exists_crossing h12.ne
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing h02.ne
  obtain ⟨τ, hτ⟩ := hT.exists_isCrossingDegree_of_lt h02
  obtain ⟨θ, hθ⟩ := htop
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ZMod 2) = ((⌊SignedNecks.crossAngle T 1 2 q / π⌋ : ℤ) : ZMod 2) :=
    ⟨_, ZMod.natCast_zmod_val _⟩
  have hr₂ := isRegularPath_reverse (S.regular_path 0 2 h02)
  have hθf := hθ.involution_pow (J := fun _ _ s => J 0 2 (1 - s)) hlaw hr₂ f
  have hS₂ := areAbove_torsionGenerators_symm (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    h02 hτ
  have hV₂ : swapSet (V 0 2) = torsionGenerators D m 2 0 := by
    rw [hVm]
    exact Set.ext fun _ => swapGenerator_mem_torsionGenerators_iff m h02.ne'
  obtain ⟨κ, G, hG, hκ⟩ := exists_unit_eventually_exists_isRegularFamily_turned_twice h hs hd hT hk
    hρ hN hV hq hr
  have key := hκ W W' A A' hW hW' hA (fun P => σ'.IsHatTop (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) m P (signedChains (hS₂.lift hr.symm) (fun x => SignedNecks.neckSign T r x.1)
        ((σ.involution _ ^ f) θ))) (by
    filter_upwards [eventually_hasCountsAbove_reverse h hd hT hk hρ.le h02 (hN' 0 2 h02)
      (hV 0 2 h02) rfl] with P hP _
    have hcount := hP hW hW' hA m
    rw [← hσ, ← hσ', hV₂] at hcount
    exact hcount.isHatTop_symm hT.hasOldDiscs hk h02 hτ hr.symm (fun s hs => hr' s hs.symm) hθf)
  filter_upwards [key, (eventually_isCarriedBy_lift h hd hT hk hW hW' hA hσ hσ' (m := m) h12 hρ.le
      (hN' 1 2 h12) (hV 1 2 h12) h₁ hq hq').prod_inl _,
    (eventually_isMap_partChains h hd hT hk hW hW' hA hσ hσ' (m := m) hρ.le (hN' 0 1 (by decide))
      (hV 0 1 (by decide)) h₃).prod_inr _] with P hP k₁ k₃ hP₁ hP₂
  obtain ⟨P₀, L, hP₀, hθ', hL, hcount⟩ := hP hP₁ hP₂
  refine SignRule.hasMonoUpperHom (D' := modelMultiDiagram D c hc hdis T.isTorusSystem)
    (J := trianglePaths 1 0 (J 1 2) (fun s => J 0 2 (1 - s)) fun s => J 0 1 (1 - s))
    (J' := trianglePaths 1 0 P.1 P₀ P.2) hlaw hlaw' H H' (S.regular_path 1 2 h12) hr₂
    (isRegularPath_reverse (S.regular_path 0 1 (by decide))) hG hP₁ hP₀ hP₂ hL
    (ι₂ := hS₂.lift hr.symm) (κ := κ) (ε₂ := fun x => SignedNecks.neckSign T r x.1 *
      (-1) ^ ((f : ZMod 2) * σ.parity _ _ x.1).val) (fun x y v => ?_) k₁
    (h₁.bijective_lift hq hq').2 k₃ hθ (signedChains_involution_pow f θ ▸ hθ') hmono
  have e : ∀ {a b : Fin 3} (z : D.Generator a b), swapGenerator (swapGenerator z) = z :=
    fun _ => rfl
  have hxyv := hcount (swapGenerator v.1) v.2 x.1 x.2 (swapGenerator y.1) (hV₂.symm.subset y.2) m
  rw [e, e] at hxyv
  subst hσ hσ'
  rw [hf]
  exact hxyv

end RefinedNotions.SignedNaturality
