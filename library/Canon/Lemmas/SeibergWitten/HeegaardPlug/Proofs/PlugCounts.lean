/-
The complexes of fine fields show the numbers of holomorphic discs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FunctionalCounts
import Canon.Lemmas.MonopoleFloer.Lines.OtherPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineMaps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscs

/-!
# Numbers of discs in the complexes of fine fields

For each generator `x` of a Heegaard diagram there is a static field whose complex has single
generators near `x`.  Its differential is a sum over rigid discs that end at `x`, and its action
leads along the generators.  So the complex of the field of the plug shows the numbers of discs.

## Main results

* `SeibergWitten.HeegaardPlug.holdsForLabels_hasOfficialCounts`: the numbers modulo two.
* `SeibergWitten.HeegaardPlug.holdsForLabels_hasDiscCounts`: numbers in the complex of the plug.
-/

open Filter Finsupp FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) {a : ℝ}
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {m : Y → Fin 3 → ℝ}
  (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {or : E.Orientations} {R : Type*} [CommRing R]
include hD hF ht hv hw hA ha hx' hm1

/-- **The numbers of discs modulo two**, if the differentials are sums over rigid discs and the
actions lead along the generators. -/
theorem holdsForLabels_hasOfficialCounts [IsDomain R] [Fact (∀ u : Rˣ, u * u = 1)]
    (hE : IsGenericDiagram E) (hz : c.symm 0 = E.basepoint)
    (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1) (h2 : (2 : R) = 0)
    (hsum : HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab => ∀ x,
      HasDiscSums (A := fun x : E.spinGenerators s => (F n).action x.1.1) Q.opposite r x
        (r • (G x).field) lab a)
    (hshift : HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab => ∀ x,
      HasShifts (A := fun x : E.spinGenerators s => (F n).action x.1.1) Q.opposite r x
        (r • (G x).field) lab a) :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G _ d lab =>
      HasOfficialCounts (A := fun x : E.spinGenerators s => (F n).action x.1.1) or R Q.opposite r
        (r • G₀.field) (fun x => r • (G x).field) d lab a := by
  obtain h0 | h0 := isEmpty_or_nonempty (E.spinGenerators s)
  · refine hsum.mono fun _ q₀ q _ _ _ _ => .of_forall fun i => ?_
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun X₀ X _ _ => ⟨isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, fun y _ => ⟨1, 1, fun _ => rfl, isEmptyElim, isEmptyElim,
        fun l => isEmptyElim l.1⟩⟩⟩
  refine ((hsum.and hshift).and (holdsForLabels_isOfficial hD hF ht hv hw hA ha hx' hm1)).mono ?_
  rintro n Q r G₀ G N d lab ⟨⟨hsum, hshift⟩, -, η, η', hη, hη', hoff⟩ q₀ q hq₀ hq h₀ hadm
  have := AnalyticBridge.finite_generator E
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq0 (x : E.spinGenerators s) : (Q.opposite.datum r).TendsToForm q₀
      (r • (G₀.field + (0 : ℝ) • ((G x).field - G₀.field))) := by rwa [zero_smul, add_zero]
  have hq1 (x : E.spinGenerators s) : (Q.opposite.datum r).TendsToForm (q x)
      (r • (G₀.field + (1 : ℝ) • ((G x).field - G₀.field))) := by
    rw [one_smul, add_sub_cancel]
    exact hq x
  filter_upwards [eventually_all.2 fun x => hsum x (q x) (hq x) (hadm x),
    eventually_all.2 fun x => hshift x (q x) (hq x) (hadm x),
    eventually_all.2 fun x => ((hoff x).2 0 hzero q₀ (hq0 x)).2.1,
    eventually_all.2 fun x => ((hoff x).2 1 hone (q x) (hq1 x)).2.1,
    eventually_all.2 fun x => ((hoff x).2 1 hone (q x) (hq1 x)).2.2 1 (fun _ _ => one_pos) 1 hone
      (q x) (hq1 x),
    eventually_all.2 fun x => ((hoff x).2 1 hone (q x) (hq1 x)).2.2 1 (fun _ _ => one_pos) 0 hzero
      q₀ (hq0 x),
    eventually_all.2 fun x => ((hoff x).2 0 hzero q₀ (hq0 x)).2.2 1 (fun _ _ => one_pos) 1 hone
      (q x) (hq1 x)] with i hZ hU hδ₀ hδ hH hK hP
  choose Z hZq hZ using hZ
  choose p τ hτ hU using hU
  refine ⟨p, τ, hτ, fun X₀ X hX₀ hX => ?_⟩
  choose K hK using fun x => hK x (X x) X₀ (hX x).1 hX₀
  choose P hP using fun x => hP x X₀ (X x) hX₀ (hX x).1
  refine ⟨K, P, fun x => (hK x).isEquiv, fun x => (hP x).isEquiv, fun y hy => ⟨1, 1, fun _ => rfl,
    fun x => ?_, fun x k hk => ?_, fun l m hl hm => ?_⟩⟩
  · exact (hU x (X x) (hX x).1 (hX x).2.1 (hX x).2.2).1
  · have h1 := (hU x (X x) (hX x).1 (hX x).2.1 (hX x).2.2).2 k _ _ hk
      (hy x (k + 1) (by push_cast; exact hk)).1 (hy x k (by linarith)).1
    simp [intCast_eq_one_of_isUnit h2 h1]
  obtain ⟨K₁', hK₁⟩ := (hK l.1).isEquiv.exists_inverse
  obtain ⟨K₂', hK₂⟩ := (hK m.1).isEquiv.exists_inverse
  obtain ⟨P', hP⟩ := (hP m.1).isEquiv.exists_inverse
  by_cases hlm : (F n).action m.1.1.1 + m.2 < (F n).action l.1.1.1 + l.2
  · obtain ⟨t, ht⟩ := SliceDatum.LabelledDatum.exists_single (X := X m.1) (Y := Z m.1)
      ((hZq m.1).trans (hX m.1).1.symm) hm (hy m.1 m.2 hm)
    obtain ⟨_, ε, ζ, h⟩ := hZ m.1 m.2 l t hlm hl ht.1 ht.2.1 ht.2.2
    obtain ⟨H, hH⟩ := hH m.1 (X m.1) (Z m.1) (hX m.1).1 (hZq m.1)
    obtain ⟨H', hH⟩ := hH.isEquiv.exists_inverse
    have h1 := h.intCast_mul_eq_card h2 (hδ m.1 (Z m.1) (hZq m.1)).1 (hδ l.1 (X l.1) (hX l.1).1).1
      (hδ m.1 (X m.1) (hX m.1).1).1 hK₁ hK₂ hP hH hl (hy l.1 l.2 hl) hm (hy m.1 m.2 hm) ht
    refine h1.trans ?_
    rw [← Nat.card_eq_fintype_card, ← hE.discCount_eq_natCard or l.1 m.1 _ h2]
    simp
  · have h1 : P m.1 (X₀.counted.differential (K l.1 (single (y l.1 l.2) 1))) (y m.1 m.2) = 0 := by
      by_contra h1
      obtain ⟨hl1, hl2, -⟩ := hy l.1 l.2 hl
      obtain ⟨hm1, hm2, -⟩ := hy m.1 m.2 hm
      obtain ⟨-, h2⟩ | ⟨h2, -⟩ := ((hK₁.isClusterMap.comp (hδ₀ l.1 X₀ hX₀).1).comp hP.isClusterMap)
        (y l.1 l.2) (by rw [hl1]; exact hl) (y m.1 m.2) h1
      · omega
      · rw [hl1, hm1] at h2
        exact hlm h2
    have h3 : discCount or s l.1 m.1 (l.2 - m.2) = 0 := by
      by_contra h3
      have h4 := (F 0).lt_of_discCount_ne_zero hD hz or hshort h3
      rw [hF.action_eq n] at hlm
      push_cast at h4
      exact hlm (by linarith)
    rw [h1, h3]
    simp

/-- **The numbers of discs in the complexes of the plug**, if degrees are even or odd.  If the
complexes for the fields `G x` have single generators near those of the diagram, then these show the
numbers in that of the plug. -/
theorem holdsForLabels_hasDiscCounts
    (hcount : HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G N d lab => Even N →
      HasOfficialCounts (A := fun x : E.spinGenerators s => (F n).action x.1.1) or R Q.opposite r
        (r • G₀.field) (fun x => r • (G x).field) d lab a) :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G N d lab => Even N →
      let D := Q.opposite.datum r
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      (∀ x q (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)), D.TendsToForm q (r • (G x).field) →
        ∀ᶠ i in atTop, ∀ l deg, ((D.perturb (hq i)).upTo ⌊r⌋).HasClusters lab a l deg →
          ∃ y : ℕ → ((D.perturb (hq i)).upTo ⌊r⌋).CriticalClass, ∀ k : ℕ,
            (F n).action x.1.1 + k ≤ a →
              l (y k) = (x, k) ∧ deg (y k) = 0 ∧ ∀ z, l z = (x, k) → z = y k) →
      ∀ q₀, D.TendsToForm q₀ (r • G₀.field) →
        (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q₀ i)) → ∀ᶠ i in atTop,
        (∀ (hq : IsTame D.isLocalFrameOn D.field (q₀ i)) {x l},
          IsStationary D.isLocalFrameOn D.field (q₀ i) x → x ∈ lab l → act l.label ≤ a →
            x ∈ ((D.perturb hq).upTo ⌊r⌋).allowed) ∧
        ∀ X₀ : D.LabelledDatum lab a, X₀.perturbation = q₀ i →
          IsClusterMap act a X₀.label X₀.degree X₀.label X₀.degree (-1) X₀.counted.differential ∧
          IsFilteredMap act a X₀.label X₀.label X₀.action ∧
          ∃ (X : E.spinGenerators s → D.LabelledDatum lab a) (K P : _) (y : _) (σ : ZMod N → Rˣ)
            (ε : E.spinGenerators s × ℕ → Rˣ), Function.Periodic σ 2 ∧ (∀ x,
              IsClusterMap act a (X x).label (X x).degree (X x).label (X x).degree (-1)
                (X x).counted.differential ∧ (X x).IsEquiv X₀ (K x) ∧ X₀.IsEquiv (X x) (P x) ∧
              (X x).AreSingle (A := fun x : E.spinGenerators s => (F n).action x.1.1) x (y x)) ∧
            HasDiscCounts (A := fun x : E.spinGenerators s => (F n).action x.1.1) or X₀ X K P y
              (fun l => σ (d l)) ε := by
  obtain h0 | h0 := isEmpty_or_nonempty (E.spinGenerators s)
  · refine hcount.mono fun _ _ => ?_
    intro D act _ q₀ _ _
    exact .of_forall fun i => ⟨fun _ _ l => isEmptyElim l.label.1, fun X₀ _ =>
      ⟨fun g => isEmptyElim (X₀.label g).1,
      fun g => isEmptyElim (X₀.label g).1, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, 1, 1,
      fun _ => rfl, isEmptyElim, isEmptyElim, isEmptyElim, fun l => isEmptyElim l.1⟩⟩
  refine (hcount.and (holdsForLabels_isOfficial hD hF ht hv hw hA ha hx' hm1)).mono ?_
  rintro n Q r G₀ G N d lab ⟨hcount, hlab, ξ, ξ', hξ, hξ', hoff⟩ hN D act hleaf q₀ hq₀ h₀
  have := AnalyticBridge.finite_generator E
  have hv1 (x : E.spinGenerators s) : r • (G₀.field + (1 : ℝ) • ((G x).field - G₀.field)) =
      r • (G x).field := by rw [one_smul, add_sub_cancel]
  choose q hq hadm hlim using fun x => SliceDatum.exists_tendsToForm (D := D)
    (w := r • (G x).field) (((hoff x).1 1).trans (hv1 x) ▸
      ((Q.opposite.exactLine r (hξ x) (hξ' x)).datum 1).isTame)
  have hq1 (x) : D.TendsToForm (q x) (r • (G₀.field + (1 : ℝ) • ((G x).field - G₀.field))) :=
    (hv1 x).symm ▸ hlim x
  have hq0 (x : E.spinGenerators s) :
      D.TendsToForm q₀ (r • (G₀.field + (0 : ℝ) • ((G x).field - G₀.field))) := by
    rwa [zero_smul, add_zero]
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  filter_upwards [hcount hN q₀ q hq₀ hlim h₀ hadm,
    eventually_all.2 fun x => ((hoff x).2 1 hone (q x) (hq1 x)).1,
    eventually_all.2 fun x => hleaf x (q x) (hq x) (hlim x),
    eventually_all.2 fun x => ((hoff x).2 0 hzero q₀ (hq0 x)).1,
    eventually_all.2 fun x => ((hoff x).2 0 hzero q₀ (hq0 x)).2.1,
    eventually_all.2 fun x => ((hoff x).2 1 hone (q x) (hq1 x)).2.1]
    with i ⟨p, τ, hτ, hcount⟩ hreg hleaf hreg₀ hδ₀ hδ
  obtain ⟨x₀⟩ := h0
  refine ⟨fun hq => (hreg₀ x₀ hq (h₀ i)).2, fun X₀ hX₀ => ?_⟩
  choose l deg hcl using fun x => hlab
    { perturbation := q x i, isTame := hq x i, allowed := ((D.perturb (hq x i)).upTo ⌊r⌋).allowed,
      gaugeField_mem := ((D.perturb (hq x i)).upTo ⌊r⌋).gaugeField_mem }
  choose y hy using fun x => hleaf x (l x) (deg x) (hcl x)
  let X (x : E.spinGenerators s) : D.LabelledDatum lab a :=
    { perturbation := q x i
      isTame := hq x i
      allowed := ((D.perturb (hq x i)).upTo ⌊r⌋).allowed
      gaugeField_mem := ((D.perturb (hq x i)).upTo ⌊r⌋).gaugeField_mem
      isAdmissible := hadm x i
      isRegular := (hreg x (hq x i) (hadm x i)).1
      orientation :=
        (nonempty_orientationData D.contMDiff_field D.field_ne_zero (hq x i) (hadm x i).1).some
      point := p x
      cut := ⟨τ x, hτ x⟩
      label := l x
      degree := deg x
      hasClusters := hcl x
      mem_allowed := (hreg x (hq x i) (hadm x i)).2 }
  obtain ⟨K, P, hK, hP, hcount⟩ := hcount X₀ X hX₀ fun x => ⟨rfl, rfl, rfl⟩
  obtain ⟨σ, ε, hσ, hε⟩ := hcount y hy
  exact ⟨(hδ₀ x₀ X₀ hX₀).1, (hδ₀ x₀ X₀ hX₀).2, X, K, P, y, σ, ε, hσ, fun x => ⟨(hδ x (X x) rfl).1,
    hK x, hP x, hy x⟩, hε⟩

end SeibergWitten.HeegaardPlug
