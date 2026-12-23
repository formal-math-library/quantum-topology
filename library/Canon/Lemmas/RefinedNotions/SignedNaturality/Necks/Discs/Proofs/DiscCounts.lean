/-
The signed number of the discs of a long neck with a constant crossing of the torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.TurnedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.PairCharacters
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathCounts

/-!
# Signed counts of the discs of a long neck

The discs of index one of a long neck on a triple between two generators with one crossing of the
circles of the torus correspond to the discs of the triple.  They have the same signs up to the
signs of the two generators with the crossing added.  So the signed numbers of discs are those of
the triple up to these signs, also for the reversed paths.

## Main definitions

* `RefinedNotions.SignedNecks.IsPairing`: discs correspond.

## Main results

* `RefinedNotions.SignedNecks.exists_isPairing`: the discs of a long neck.
* `RefinedNotions.SignedNecks.discs_neck`, `RefinedNotions.SignedNecks.discs_neck_reverse`: their signed
  numbers.
-/

open Set Metric Topology Filter Function SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.Orientation FarFloer.Signs
open FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FurtherProofs.FloerNaturality (swapGenerator isRegularPath_reverse
  isNearlySymmetricPathFor_reverse)
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Disc Gen Cls)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNecks

section Disc

variable {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E] {d : ℕ}
  {α β : Fin d → Circle → E} {x y : Gen α β}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace E d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace E d)}

/-- A map of a disc up to translation is in the moduli space of its class. -/
theorem mem_moduliSpace_of_mem {t : Disc α β P x y} (h : u ∈ t.2.1) :
    u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) P (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1 t.1.1 := by
  obtain ⟨φ, -, w, hw, rfl⟩ := t
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  exact translate_mem_moduliSpace hw τ

/-- A disc up to translation consists of the translates of any of its maps. -/
theorem eq_setOf_isTranslate {t : Disc α β P x y} (h : u ∈ t.2.1) :
    t.2.1 = {v | IsTranslate u v} := by
  obtain ⟨φ, -, w, hw, rfl⟩ := t
  exact (IsTranslate.setOf_eq h).symm

/-- Two discs up to translation with a common map are equal. -/
theorem disc_eq_of_mem {t t' : Disc α β P x y} (h : u ∈ t.2.1) (h' : u ∈ t'.2.1) : t = t' := by
  have hO := (eq_setOf_isTranslate h).trans (eq_setOf_isTranslate h').symm
  obtain ⟨-, hW, hφ, -⟩ := mem_moduliSpace_of_mem h
  obtain ⟨-, hW', hφ', -⟩ := mem_moduliSpace_of_mem h'
  obtain ⟨⟨φ, _⟩, O, hO₁⟩ := t
  obtain ⟨⟨φ', _⟩, O', hO₂⟩ := t'
  obtain rfl : φ = φ' := hφ.symm.trans hφ'
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hO))

end Disc

/-- The absolute signs of the discs of a multi-diagram. -/
theorem absoluteRule_disc_curve {n : ℕ} {D : MultiDiagram n} {i j : Fin n} (hij : i ≠ j)
    {P : D.PathOn} {x y : D.Generator i j} (t : Disc (D.curve i) (D.curve j) P x y) :
    (absoluteRule D.Surface D.d).disc t = (multiOrientation D hij).diskSign P t.1.1 t.2.1 :=
  dif_pos ⟨(areCrossing_curve D).isSmoothFamily i, (areCrossing_curve D).isSmoothFamily j,
    D.transverse i j hij⟩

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
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) {i j : Fin 3} {x y : D.Generator i j}
  {p : AngleTorus} {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  {P : D.PathOn} {P' : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}

/-- A map of the rigid discs of a triple to those of the model is a *pairing* with the crossing `p`
if it is bijective, discs that correspond are pairs with `p`, and they avoid the same basepoints. -/
structure IsPairing (Θ : OpenPartialHomeomorph
    (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))) (p : AngleTorus)
    (F : Disc (D.curve i) (D.curve j) P x y →
      Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) P' x' y') : Prop where
  bijective : Bijective F
  exists_pair : ∀ t, ∃ u ∈ t.2.1, ∃ u' ∈ (F t).2.1, IsPairDisc Θ u (.const _ p) u'
  multiplicity_iff : ∀ t m, IsClassMultiplicity
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) (F t).1.1 0 ↔
    IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1 0

/-- The discs of the reversed paths have a pairing as well. -/
theorem IsPairing.exists_reverse {F : Disc (D.curve i) (D.curve j) P x y →
      Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) P' x' y'}
    (hF : IsPairing Θ p F) (hij : i ≠ j) :
    ∃ F' : Disc (D.curve j) (D.curve i) (fun s => P (1 - s)) (swapGenerator y) (swapGenerator x) →
      Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) (fun s => P' (1 - s))
        (swapGenerator y') (swapGenerator x'), IsPairing Θ p F' := by
  set e := Equiv.ofBijective _ (bijective_turnDisc (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) (P := P) (x := x) (x' := y))
  set e' := Equiv.ofBijective _ (bijective_turnDisc
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij) (P := P') (x := x')
    (x' := y'))
  have he : ∀ t, (e' ∘ F ∘ e.symm) (e t) = e' (F t) := fun t =>
    congrArg (fun t => e' (F t)) (e.symm_apply_apply t)
  refine ⟨e' ∘ F ∘ e.symm, e'.bijective.comp (hF.bijective.comp e.symm.bijective),
    e.surjective.forall.2 fun t => ?_, e.surjective.forall.2 fun t m => ?_⟩
  · obtain ⟨u, hu, u', hu', h⟩ := hF.exists_pair t
    rw [he]
    exact ⟨_, mem_image_of_mem _ hu, _, mem_image_of_mem _ hu', fun z => h.mem_source _,
      fun z => h.apply _⟩
  · rw [he]
    exact (Duality.hasClassMultiplicity_classEquiv_iff _ 0).trans ((hF.multiplicity_iff t m).trans
      (Duality.hasClassMultiplicity_classEquiv_iff _ 0).symm)

include h in
/-- **The sign of a disc of a long neck** with a crossing of the torus. -/
theorem diskSign_pair (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1) (hρ : ρ ≤ 2 * T.radius)
    {hij : i ≠ j} (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hP : Δ.IsRegularPath 3 i j hij P) (hP' : (Δ'.pairData i j hij).IsPath P')
    (hst : ∀ s ∈ Icc (0 : ℝ) 1,
      IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (P s) (P' s))
    (hx : Θ (sumTuple x.1 p) = x'.1) (hy : Θ (sumTuple y.1 p) = y'.1) {φ : D.DiscClass x y}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ)
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      P' (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (hpair : IsPairDisc Θ u (.const _ p) u') :
    (multiOrientation (modelMultiDiagram D c hc hdis T.isTorusSystem) hij).diskSign P' φ'
        {v | IsTranslate u' v} = neckSign T p x * neckSign T p y *
      (multiOrientation D hij).diskSign P φ {v | IsTranslate u v} := by
  have hunit := diskSign_eq_one_or_of_isRegularDisc (Δ.pairData i j hij) (by norm_num)
    ENNReal.ofNat_ne_top (fun _ hK => isTamedPath_of_isPath hK) (multiOrientation D hij) hP.path hφ
      (fun v hv => hP.isMinusRegular x y φ v hv <| by
        obtain ⟨z, z', hz⟩ := CPT.not_forall_eq_of_isMaslovIndex_one (D := D.pair i j hij)
          (fun ν hν => (TR.existsUnique_isMaslovIndex (D := D.pair i j hij) φ).unique hν hφ)
          hv.2.choose hv.2.choose_spec.1
        by_contra! hc
        exact hz ((hc z).trans (hc z').symm)) ⟨u, hu, rfl⟩
  have hsg : ∀ ε : ℤ, (multiOrientation D hij).diskSign P φ {v | IsTranslate u v} = ε →
      (ε = 1 ∨ ε = -1) → (multiOrientation D hij).HasDiskSign P φ {v | IsTranslate u v} ε := by
    rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
      split_ifs at hd with h1 h2 <;> first | assumption | norm_num at hd
  exact Orientation.diskSign_eq _ (hasDiskSign_neck h hcross hij hρ hp hP.path hP' hst hx hy hu hu'
    hpair (hsg _ rfl hunit))

include h in
/-- **The signed number of the discs** that avoid the basepoint, for two paths with a pairing and
for characters that agree on discs that correspond. -/
theorem IsPairing.discs_eq {F : Disc (D.curve i) (D.curve j) P x y →
      Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) P' x' y'}
    (hF : IsPairing Θ p F) (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1)
    (hρ : ρ ≤ 2 * T.radius) {hij : i ≠ j} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    [Fact (1 ≤ (3 : ℝ≥0∞))] (hP : Δ.IsRegularPath 3 i j hij P)
    (hP' : (Δ'.pairData i j hij).IsPath P') (hst : ∀ s ∈ Icc (0 : ℝ) 1,
      IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (P s) (P' s))
    (hx : Θ (sumTuple x.1 p) = x'.1) (hy : Θ (sumTuple y.1 p) = y'.1)
    {τ : ClassCharacter D.Surface D.d}
    {τ' : ClassCharacter (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d}
    (hτ : ∀ t, τ'.disc (F t).1.1 = τ.disc t.1.1) (m : Fin D.k) :
    ((absoluteRule _ _).twist τ').discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P'
        x' y' = neckSign T p x * neckSign T p y * ((absoluteRule _ _).twist τ).discs m P x y := by
  have hsign : ∀ t, ((absoluteRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d).twist τ').disc (F t) =
      neckSign T p x * neckSign T p y * ((absoluteRule _ _).twist τ).disc t := fun t => by
    obtain ⟨u, hu, u', hu', hpair⟩ := hF.exists_pair t
    have h1 := diskSign_pair h hcross hρ hp hP hP' hst hx hy t.1.2 (mem_moduliSpace_of_mem hu)
      (mem_moduliSpace_of_mem hu') hpair
    have h2 := (congrArg ((multiOrientation (modelMultiDiagram D c hc hdis
      T.isTorusSystem) hij).diskSign P' (F t).1.1 ·) (eq_setOf_isTranslate hu')).trans h1
    rw [← eq_setOf_isTranslate hu, ← absoluteRule_disc_curve, ← absoluteRule_disc_curve] at h2
    exact (congrArg₂ (fun (a : ℤˣ) (b : ℤ) => (a : ℤ) * b) (hτ t) h2).trans (mul_left_comm _ _ _)
  refine Eq.trans ?_ (mul_finsum _ _).symm
  exact (finsum_eq_of_bijective _ ((Equiv.ofBijective _ hF.bijective).subtypeEquiv
    fun t => (hF.multiplicity_iff t m).symm).bijective fun s => (hsign s.1).symm).symm

include h in
/-- The characters of maps to the circle agree on discs that correspond. -/
theorem IsPairing.disc_classTwist {F : Disc (D.curve i) (D.curve j) P x y →
      Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) P' x' y'}
    (hF : IsPairing Θ p F) {W : C(D.Surface, Circle)}
    {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)}
    (hW : ∀ x ∈ circleUnion D, W' (oldMap c x) = W x)
    (hW' : ∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1)
    {A : Set (Fin D.d → Circle → D.Surface)}
    {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)}
    (hA : ∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A')
    (t : Disc (D.curve i) (D.curve j) P x y) :
    (classTwist W' A').disc (F t).1.1 = (classTwist W A).disc t.1.1 := by
  obtain ⟨u, hu, u', hu', hpair⟩ := hF.exists_pair t
  obtain ⟨-, hD, hφ, -⟩ := mem_moduliSpace_of_mem hu
  obtain ⟨-, hD', hφ', -⟩ := mem_moduliSpace_of_mem hu'
  rw [← hφ, ← hφ']
  exact disc_classTwist_pair h hW hW' hA hpair hD hD'

variable (hs : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.HasSimpleDiscs) {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
  (hρ : ρ ≤ 2 * T.radius) (hij : i < j)
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
  (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c p)) (hxV : x ∈ V i j) (hyV : y ∈ V i j)

include h hs hT hold hk hρ hij hx hy hxV hyV

/-- **The discs of a long neck** between two generators with one crossing of the torus are the pairs
of a disc of the triple and the crossing. -/
theorem exists_isPairing :
    ∃ F : Disc (D.curve i) (D.curve j) (J i j) x y →
      Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (J' i j) x' y',
      IsPairing Θ p F := by
  obtain ⟨hpi, hpj, -, -⟩ := h.corner_eq hT hij hx
  obtain ⟨hconst, -⟩ := hT.crossing_mem hij hpi hpj
  have h0 : T.discIndex i j p p = 0 :=
    ((hT.constant_or_injective i j hij p p _ hconst).resolve_right fun hc => by
      simpa using congrArg Subtype.val (@hc.1 ⟨1, by simp⟩ ⟨0, by simp⟩ rfl)).2
  have hex : ∀ t : Disc (D.curve i) (D.curve j) (J i j) x y,
      ∃ t' : Disc ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (J' i j) x' y',
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 y.1 t.1.1,
        ∃ u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1
            t'.1.1,
        IsPairDisc Θ u (.const _ p) u' ∧ t.2.1 = {v | IsTranslate u v} ∧
          t'.2.1 = {v | IsTranslate u' v} := by
    rintro ⟨⟨φ, hμ⟩, -, u, hu, rfl⟩
    obtain ⟨u', hp⟩ := exists_isPairDisc_image (e := .const _ p) (hs.mem_source i j hij u
      ⟨exists_ne_of_index_eq_one hij hμ hu, x, hxV, y, hyV, φ, 1, hμ, le_rfl, hu⟩ p hpi hpj)
    obtain ⟨φ', hu'⟩ := (h.exists_mem_moduliSpace_iff hT hij hx hy hp hρ).2 ⟨⟨φ, hu⟩, hconst⟩
    have hμ' := ((h.class_iff hij hx hy hp hold hk hu hu').1 1).1 hμ
    rw [h0, add_zero] at hμ'
    exact ⟨⟨⟨φ', hμ'⟩, _, u', hu', rfl⟩, u, hu, u', hu', hp, rfl, rfl⟩
  choose F u hu u' hu' hp ht ht' using hex
  refine ⟨F, ⟨fun t₁ t₂ hF => ?_, fun t' => ?_⟩, fun t => ⟨u t, ht t ▸ IsTranslate.refl (u t),
    u' t, ht' t ▸ IsTranslate.refl (u' t), hp t⟩, fun t m => ?_⟩
  · have h1 : u' t₂ ∈ {v | IsTranslate (u' t₁) v} :=
      ht' t₁ ▸ hF ▸ (ht' t₂).symm ▸ IsTranslate.refl (u' t₂)
    obtain ⟨τ, hτ, e⟩ := IsTranslate.exists_eq_comp_diskTranslation h1
    have h2 : IsPairDisc Θ ((u t₁).comp (diskTranslation τ hτ)) (.const _ p) (u' t₂) :=
      ⟨fun z => (hp t₁).mem_source _, fun z => e ▸ (hp t₁).apply _⟩
    refine disc_eq_of_mem (u := u t₂) (ht t₁ ▸ ?_) (ht t₂ ▸ IsTranslate.refl (u t₂))
    exact (h2.eq_of_isPairDisc (hp t₂)).1 ▸ isTranslate_comp_diskTranslation _ hτ
  · obtain ⟨⟨φ', hμ'⟩, -, w', hw', rfl⟩ := t'
    have hne := exists_ne_of_index_eq_one hij hμ' hw'
    obtain ⟨w, e, hq⟩ := h.exists_isPairDisc_of_mem (hs.mem_target i j hij p p 1 le_rfl (by omega)
      w' ⟨hne, x', ⟨x, hxV, hx⟩, y', ⟨y, hyV, hy⟩, φ', 1, hμ', le_rfl, hw'⟩)
    obtain ⟨-, ⟨-, he, φ, hμ, hw⟩ | ⟨-, -, he, hinj⟩⟩ := h.index_eq_one_of_pair hT hij hx hy hq
      hold hk hρ h0.ge hμ' le_rfl hw' hne
    · set t : Disc (D.curve i) (D.curve j) (J i j) x y := ⟨⟨φ, hμ⟩, _, w, hw, rfl⟩
      have h1 : u t ∈ t.2.1 := (ht t).symm ▸ IsTranslate.refl (u t)
      obtain ⟨τ, hτ, e'⟩ := IsTranslate.exists_eq_comp_diskTranslation h1
      refine ⟨t, disc_eq_of_mem (u := u' t) ((ht' t).symm ▸ IsTranslate.refl (u' t)) ?_⟩
      have h2 : u' t = w'.comp (diskTranslation τ hτ) := ContinuousMap.ext fun z =>
        ((hp t).apply z).trans (Eq.trans (by rw [e', he]; rfl) (hq.apply _).symm)
      exact h2 ▸ isTranslate_comp_diskTranslation w' hτ
    · have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im) (hinj
        ((he.1.1 ⟨-Complex.I, by simp⟩ rfl).trans (he.1.2.1 ⟨Complex.I, by simp⟩ rfl).symm))
      norm_num at this
  · exact ((h.class_iff hij hx hy (hp t) hold hk (hu t) (hu' t)).2 (D.w m) (fun ⟨v, hv, e⟩ =>
      disjoint_right.1 S.disjoint (mem_union_right _ (mem_range_self m)) (e ▸
        (S.coord.coord 0).map_target (S.target ▸ closedBall_subset_ball (by norm_num) hv)))
          (fun h => by
            obtain ⟨a, ha⟩ := mem_iUnion.1 h
            exact D.w_notMem m a ha) 0).symm

variable (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {W : C(D.Surface, Circle)}
  {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)}
  (hW : ∀ x ∈ circleUnion D, W' (oldMap c x) = W x)
  (hW' : ∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1)
  {A : Set (Fin D.d → Circle → D.Surface)}
  {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
    (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)}
  (hA : ∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A')
  (m : Fin D.k)

include hcross hW hW' hA

/-- **The signed number of the discs of a long neck** between two generators with one crossing. -/
theorem discs_neck :
    ((absoluteRule _ _).twist (classTwist W' A')).discs
        (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (J' i j) x' y' =
      neckSign T p x * neckSign T p y *
        ((absoluteRule _ _).twist (classTwist W A)).discs m (J i j) x y := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hpi, hpj, -, hxv⟩ := h.corner_eq hT hij hx
  obtain ⟨-, -, -, hyv⟩ := h.corner_eq hT hij hy
  obtain ⟨F, hF⟩ := exists_isPairing h hs hT hold hk hρ hij hx hy hxV hyV
  exact hF.discs_eq h hcross hρ ⟨hpi, hpj⟩ (S.regular_path i j hij) (h.path i j hij)
    (h.structure_path i j hij) hxv hyv (hF.disc_classTwist h hW hW' hA) m

/-- **The signed number of the reversed discs of a long neck** between two generators with one
crossing. -/
theorem discs_neck_reverse :
    ((absoluteRule _ _).twist (classTwist W' A')).discs
        (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (fun s => J' i j (1 - s))
        (swapGenerator y') (swapGenerator x') =
      neckSign T p (swapGenerator y) * neckSign T p (swapGenerator x) *
        ((absoluteRule _ _).twist (classTwist W A)).discs m (fun s => J i j (1 - s))
          (swapGenerator y) (swapGenerator x) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hpi, hpj, -, hxv⟩ := h.corner_eq hT hij hx
  obtain ⟨-, -, -, hyv⟩ := h.corner_eq hT hij hy
  obtain ⟨F, hF⟩ := exists_isPairing h hs hT hold hk hρ hij hx hy hxV hyV
  obtain ⟨F, hF⟩ := hF.exists_reverse hij.ne
  exact hF.discs_eq h hcross hρ ⟨hpj, hpi⟩ (isRegularPath_reverse (S.regular_path i j hij))
    (isNearlySymmetricPathFor_reverse Δ' (h.path i j hij))
    (fun s hs => h.structure_path i j hij (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) hyv hxv
    (hF.disc_classTwist h hW hW' hA) m

end RefinedNotions.SignedNecks
