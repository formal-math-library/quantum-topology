/-
Surgery on one more round circle that is framed ±1 and split from the rest of a link.
-/
import Canon.Lemmas.SurgeredRibbon.Surgery.RoundFramingNumber
import Canon.Lemmas.SurgeredRibbon.Surgery.SplitSignature

/-!
# One more round circle

A link of the 3-sphere has a round circle of the cube among its components, inside an open set
that the other components do not meet, and framed `±1`.  Then a surgery along the other components
gives a surgery along the whole link with the same result, which differs from it inside the open set
and the solid tori alone.

## Main results

* `RibbonGraphB.exists_isSurgeryMap_insert`
* `RibbonGraphB.signature_linkingMatrix_insert`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace RibbonGraphB

open Manifold3.UnknotSurgery (S3)

/-- **Surgery along one more round circle.** -/
theorem exists_isSurgeryMap_insert {m n : ℕ} {L : Knot.Link (𝓡 3) S3 m} (A : Knot.Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3)) (k : Fin m) (f : Fin n ↪ Fin m)
    (hf : range f = {k}ᶜ) {q : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hqU : closedBall q ρ ⊆ U)
    (hk : ∀ t, L k t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi)))) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hfr : (A.corePair k).sphereLinkingNumber 0 1 = ε) {V : Set S3}
    (hV : IsOpen V) (hVU : Disjoint V (CGP.sphereChart '' U)) (hLV : ∀ i t, L (f i) t ∈ V)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A₀ : Knot.Tube (L.sublink f)}
    (hA₀ : ∀ i x, A₀ i x = A (f i) x) {φ : S3 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A₀ 0 1 o φ) :
    ∃ φ' : S3 → M, Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o φ' ∧
      ∀ x ∉ CGP.sphereChart '' U, (∀ i p, A i p ≠ x) → φ' x = φ x := by
  have hO : IsOpen (CGP.sphereChart '' U) :=
    (Knot.isOpenEmbedding_stereoInv_triple.comp
      (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.isOpenEmbedding).isOpenMap U hU
  have hfk : ∀ i, f i ≠ k := fun i h => by
    have : f i ∈ range f := mem_range_self i
    rw [hf] at this
    exact this h
  have hcover : ∀ l, l ≠ k → ∃ i, f i = l := fun l hl => show l ∈ range f by rw [hf]; exact hl
  obtain ⟨s, hs, hsO⟩ := Export.SphereGluing.exists_squeeze_subset A
    (O := fun l => if l = k then CGP.sphereChart '' U else V)
    (fun l => by split_ifs <;> assumption) fun l t => by
      by_cases hl : l = k
      · subst hl
        rw [if_pos rfl, hk]
        exact ⟨_, hqU (roundCircle_mem_closedBall q hρ.le _), rfl⟩
      · obtain ⟨i, rfl⟩ := hcover l hl
        rw [if_neg hl]
        exact hLV i t
  let B : Knot.Tube L := A.squeeze s hs
  let ek : Fin 1 ↪ Fin m := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  let T₁ : Knot.Tube (L.sublink ek) :=
    (B.relabel ek fun _ => false).copy (L.sublink ek) fun _ _ => rfl
  have hB : B.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Export.SphereGluing.preservesOrientation_squeeze hA s hs
  have hBf : ∀ l, (B.corePair l).sphereLinkingNumber 0 1 =
      (A.corePair l).sphereLinkingNumber 0 1 :=
    Export.SphereGluing.sphereLinkingNumber_corePair_squeeze A hA s hs
  have hTf : (T₁.corePair 0).sphereLinkingNumber 0 1 = (B.corePair k).sphereLinkingNumber 0 1 := by
    rw [show T₁.corePair 0 = B.corePair k from Knot.Link.ext fun _ _ => rfl]
  obtain ⟨g, hg, hgU⟩ := exists_isSurgeryMap_roundCircle hρ hU hqU (K := L.sublink ek) hk T₁
    (fun _ => hB k) hε (hTf.trans ((hBf k).trans hfr)) fun p => by
      have h := hsO k p
      rwa [if_pos rfl] at h
  have hφ₀ := Export.SphereGluing.isSurgeryMap_squeeze hφ (fun i => s (f i)) fun i => hs (f i)
  have hsplit : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) B 0 1 o (φ ∘ g) :=
    Export.SphereGluing.isSurgeryMap_of_split ek f (fun _ j => (hfk j).symm)
      (fun l => (em (l = k)).imp (fun h => ⟨0, h.symm⟩) (hcover l)) (T₁ := T₁) (fun _ _ => rfl)
      (fun j x => by
        have hx : B (f j) x ∈ V := by simpa [hfk j] using hsO (f j) x
        rw [hgU _ fun h => Set.disjoint_left.1 hVU hx h]
        exact hA₀ j _) hB hg hφ₀
  obtain ⟨φ', hφ', hφe⟩ := Knot.Tube.exists_isSurgeryMap_eqOn A B hA (fun l => (hBf l).symm) hsplit
  refine ⟨φ', hφ', fun x hx hxA => ?_⟩
  rw [hφe x hxA fun l p => by rw [Knot.Tube.squeeze_apply]; exact hxA l _, Function.comp_apply,
    hgU x hx]

/-- **The signature with one more round circle.** -/
theorem signature_linkingMatrix_insert {m n : ℕ} {L : Knot.Link (𝓡 3) S3 m} (A : Knot.Tube L)
    (k : Fin m) (f : Fin n ↪ Fin m) (hf : range f = {k}ᶜ) {q : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hk : ∀ t, L k t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi))))
    (hj : ∀ i t, L (f i) t ∉ CGP.sphereChart '' closedBall q ρ) {A₀ : Knot.Tube (L.sublink f)}
    (hA₀ : ∀ i x, A₀ i x = A (f i) x) :
    ((L.linkingMatrix fun i => (A.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature =
      (((L.sublink f).linkingMatrix fun i => (A₀.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature + ((A.corePair k).sphereLinkingNumber 0 1).sign := by
  rw [L.signature_linkingMatrix_of_split _ hf fun i =>
    sphereLinkingNumber_eq_zero_of_round hρ L hk (hj i)]
  congr 5
  funext i
  rw [show A₀.corePair i = A.corePair (f i) from Knot.Link.ext fun _ _ => hA₀ i _]

end RibbonGraphB
