/-
The product of the tops of the surgery triangle with signs.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.CornerCount
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.TopTriangle
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteUnits
import Canon.Lemmas.RefinedNotions.SignedTriangle.TopCharacter
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ModelTriples

/-!
# The product of the tops with signs

Near the complex structure two triangles at the first two tops of a frame for the surgery triangle
avoid the basepoint, and both end at the third top.  With the absolute signs each of them counts a
unit.  If the two units do not cancel, then they do after a twist by a character that tells the two
triangles apart.

## Main results

* `RefinedNotions.SignedNaturality.top_triangle_cases`: the two kinds of triangles at the tops.
* `RefinedNotions.SignedNaturality.exists_nhds_triangles_tops`: the product is zero.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Weighted
open FloerTheory.RectangleSigns
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {t : ℕ}
  {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16) (hεr : ε ≤ F.radius / 2)
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}

include hε16 hεr in
/-- **A triangle at the first two tops** that avoids the basepoint ends at the third top and lies in
the regions of one of the two corners. -/
theorem top_triangle_cases {Δ : MultiAnalyticData (F.quadruple h hS hc)}
    {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {T : ℝ}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (F.quadruple h hS hc).curve 1)
      (range ∘ (F.quadruple h hS hc).curve 2) (range ∘ (F.quadruple h hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L)
    (T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10))
    (T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10)) {v : (F.quadruple h hS hc).Generator 1 3}
    (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      (h.topFirst hS hc) (h.topSecond hS hc) v) (hs : IsTriangleMultiplicity F.base s.1.1 0) :
    v.1 = F.topThird ∧ ∃ g : S → ℤ,
      (∀ p ∉ F.upperSet hε hε', ∀ n, IsTriangleMultiplicity p s.1.1 n ↔ n = g p) ∧
      (g (F.squeezedTorus ε (1 / 10, 1 / 10)) = 1 ∧ g (F.squeezedTorus ε (7 / 10, 7 / 10)) = 0 ∧
          (∀ p ∉ F.upperSet hε hε', (∀ k, p ∉ T₁.K k) → g p = 0) ∨
        g (F.squeezedTorus ε (1 / 10, 1 / 10)) = 0 ∧ g (F.squeezedTorus ε (7 / 10, 7 / 10)) = 1 ∧
          ∀ p ∉ F.upperSet hε hε', (∀ k, p ∉ T₂.K k) → g p = 0) := by
  have : CompactSpace S := hS.compactSpace
  have hε4 : ε < 1 / 4 := by linarith
  obtain ⟨ψ₁, f₁, -, hμ₁, hf₁, hp₁⟩ := T₁.exists_class h hε4 (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨ψ₂, f₂, -, hμ₂, hf₂, hp₂⟩ := T₂.exists_class h hε4 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hp₁' := fun p hp => hp₁ p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
    (notMem_upperSet_iff.1 hp).2.2
  have hp₂' := fun p hp => hp₂ p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
    (notMem_upperSet_iff.1 hp).2.2
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  obtain ⟨g, hg, hnn, hm⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
  have hmult : ∀ p ∉ F.upperSet hε hε', ∀ n, IsTriangleMultiplicity p s.1.1 n ↔ n = g p :=
    fun p hp => hm p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
      (notMem_upperSet_iff.1 hp).2.2
  obtain ⟨hv, hA, hB, hor⟩ := h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂' v.2
    s.1.2 hg ((hmult _ (notMem_upperSet_iff.2 h.base_notMem.2) 0).1 hs).symm
    (fun p hp => hnn p ⟨⟨trivial, fun e => e.elim (notMem_upperSet_iff.1 hp).1
      (notMem_upperSet_iff.1 hp).2.1⟩, (notMem_upperSet_iff.1 hp).2.2⟩)
    fun p hp => (hmult p hp _).2 rfl
  exact ⟨hv, g, hmult, hor.imp
    (fun e => ⟨(e _ hs₁).trans hA, (e _ hs₂).trans ((hp₁' _ hs₂).2.1 (hsT₁ T₁)),
      fun p hp hk => (e p hp).trans ((hp₁' p hp).2.1 hk)⟩)
    fun e => ⟨(e _ hs₁).trans ((hp₂' _ hs₁).2.1 (hsT₂ T₂)), (e _ hs₂).trans hB,
      fun p hp hk => (e p hp).trans ((hp₂' p hp).2.1 hk)⟩⟩

/-- Of two triangles that avoid the basepoint the signs are added. -/
theorem SignRule.triangles_eq_add {N : ℕ} {D : MultiDiagram N} (σ : SignRule D.Surface D.d)
    {m : Fin D.k} {i j l : Fin N} {L : D.FamilyOn} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {t₁ t₂ : Triangle (D.curve i) (D.curve j) (D.curve l) L x y v}
    (hne : t₁ ≠ t₂) (h₁ : IsTriangleMultiplicity (D.w m) t₁.1.1 0)
    (h₂ : IsTriangleMultiplicity (D.w m) t₂.1.1 0)
    (h : ∀ s : Triangle (D.curve i) (D.curve j) (D.curve l) L x y v,
      IsTriangleMultiplicity (D.w m) s.1.1 0 → s = t₁ ∨ s = t₂) :
    σ.triangles m L x y v = σ.triangle t₁ + σ.triangle t₂ := by
  have e : ({⟨t₁, h₁⟩, ⟨t₂, h₂⟩} : Set {s : Triangle (D.curve i) (D.curve j) (D.curve l) L x y v //
      IsTriangleMultiplicity (D.w m) s.1.1 0}) = univ :=
    eq_univ_of_forall fun s => (h s.1 s.2).imp Subtype.ext Subtype.ext
  exact (finsum_mem_univ _).symm.trans ((congrArg (fun A => ∑ᶠ s ∈ A, σ.triangle s.1) e.symm).trans
    (finsum_mem_pair fun e => hne (congrArg Subtype.val e)))

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

include hε16 hεr in
/-- **The product of the first two tops is zero** with the absolute signs or with these twisted by a
character that tells the two triangles apart. -/
theorem exists_triangles_tops_eq_zero {Δ : MultiAnalyticData (F.quadruple h hS hc)}
    {J : Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn}
    (hJ : ∀ i j (hij : i < j), Δ.IsRegularPath 3 i j hij.ne (J i j))
    {L : (F.quadruple h hS hc).FamilyOn} (hL : Δ.IsRegularFamily 3 J 1 2 3 L)
    (T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10))
    (T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10))
    (hone₁ : Nat.card {s : Triangle ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)
        ((F.quadruple h hS hc).curve 3) L (h.topFirst hS hc) (h.topSecond hS hc)
        ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ ({p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k} : Set (F.quadruple h hS hc).Surface),
        IsTriangleMultiplicity p s.1.1 0} = 1)
    (hone₂ : Nat.card {s : Triangle ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)
        ((F.quadruple h hS hc).curve 3) L (h.topFirst hS hc) (h.topSecond hS hc)
        ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ ({p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k} : Set (F.quadruple h hS hc).Surface),
        IsTriangleMultiplicity p s.1.1 0} = 1)
    (m : Fin (F.quadruple h hS hc).k) {χ : ClassCharacter S (t + 1)}
    (hχ : IsTopCharacter F hε hε' χ) :
    ∃ χ' : ClassCharacter S (t + 1), (χ' = 1 ∨ χ' = χ) ∧ ∀ v,
      ((absoluteRule S (t + 1)).twist χ').triangles (D := F.quadruple h hS hc) m L
        (h.topFirst hS hc) (h.topSecond hS hc) v = 0 := by
  have hε4 : ε < 1 / 4 := by linarith
  obtain ⟨-, T, -, hfam⟩ := id hL
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  have hbase : F.base ∉ F.upperSet hε hε' := notMem_upperSet_iff.2 h.base_notMem.2
  obtain ⟨hu₁, ⟨t₁, ht₁⟩⟩ := Nat.card_eq_one_iff_unique.1 hone₁
  obtain ⟨hu₂, ⟨t₂, ht₂⟩⟩ := Nat.card_eq_one_iff_unique.1 hone₂
  have hb₁ : IsTriangleMultiplicity ((F.quadruple h hS hc).w m) t₁.1.1 0 :=
    ht₁ _ ⟨hbase, T₁.base_notMem hε4 h.le_radius (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hb₂ : IsTriangleMultiplicity ((F.quadruple h hS hc).w m) t₂.1.1 0 :=
    ht₂ _ ⟨hbase, T₂.base_notMem hε4 h.le_radius (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  obtain ⟨-, g₁, hg₁, hc₁⟩ := top_triangle_cases h hε16 hεr hfam T₁ T₂ t₁ hb₁
  obtain ⟨-, g₂, hg₂, hc₂⟩ := top_triangle_cases h hε16 hεr hfam T₁ T₂ t₂ hb₂
  obtain ⟨hA₁, hB₁, -⟩ := hc₁.resolve_right fun e => absurd
    (((hg₁ _ hs₂ 0).1 (ht₁ _ ⟨hs₂, hsT₁ T₁⟩)).trans e.2.1) zero_ne_one
  obtain ⟨hA₂, hB₂, -⟩ := hc₂.resolve_left fun e => absurd
    (((hg₂ _ hs₁ 0).1 (ht₂ _ ⟨hs₁, hsT₂ T₂⟩)).trans e.1) zero_ne_one
  have hsum (χ' : ClassCharacter S (t + 1)) :
      ((absoluteRule S (t + 1)).twist χ').triangles (D := F.quadruple h hS hc) m L
        (h.topFirst hS hc) (h.topSecond hS hc) ⟨F.topThird, F.topThird_mem ε⟩ =
      χ'.triangle t₁.1.1 * (absoluteRule S (t + 1)).triangle t₁ +
        χ'.triangle t₂.1.1 * (absoluteRule S (t + 1)).triangle t₂ := by
    refine SignRule.triangles_eq_add (D := F.quadruple h hS hc) _ (t₁ := t₁) (t₂ := t₂)
      (fun e => ?_) hb₁ hb₂ fun s hs => ?_
    · rw [← e] at hg₂
      exact one_ne_zero (hA₁.symm.trans (((hg₁ _ hs₁ _).1 ((hg₂ _ hs₁ _).2 rfl)).symm.trans hA₂))
    · obtain ⟨-, g, hg, ⟨-, -, h0⟩ | ⟨-, -, h0⟩⟩ := top_triangle_cases h hε16 hεr hfam T₁ T₂ s hs
      · exact Or.inl (congrArg Subtype.val (hu₁.elim
          ⟨s, fun p hp => (hg p hp.1 0).2 (h0 p hp.1 hp.2).symm⟩ ⟨t₁, ht₁⟩))
      · exact Or.inr (congrArg Subtype.val (hu₂.elim
          ⟨s, fun p hp => (hg p hp.1 0).2 (h0 p hp.1 hp.2).symm⟩ ⟨t₂, ht₂⟩))
  have hχt := hχ.tops _ _ ⟨F.topThird, F.topThird_mem ε⟩ t₁.1.1 t₂.1.1 hb₁ hb₂
    ((hg₁ _ hs₁ 1).2 hA₁.symm) ((hg₂ _ hs₁ 0).2 hA₂.symm) ((hg₁ _ hs₂ 0).2 hB₁.symm)
    ((hg₂ _ hs₂ 1).2 hB₂.symm)
  have hu (s : Triangle ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)
      ((F.quadruple h hS hc).curve 3) L (h.topFirst hS hc) (h.topSecond hS hc)
      ⟨F.topThird, F.topThird_mem ε⟩) :=
    Int.isUnit_iff.1 (isUnit_absoluteRule_triangle (hJ 1 2 (by decide)) (hJ 2 3 (by decide))
      (hJ 1 3 (by decide)) hL s)
  obtain ⟨χ', hχ', h0⟩ : ∃ χ' : ClassCharacter S (t + 1), (χ' = 1 ∨ χ' = χ) ∧
      χ'.triangle t₁.1.1 * (absoluteRule S (t + 1)).triangle t₁ +
        χ'.triangle t₂.1.1 * (absoluteRule S (t + 1)).triangle t₂ = 0 := by
    have key {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (u : ℤˣ) :
        a + b = 0 ∨ u * a + ((-u : ℤˣ) : ℤ) * b = 0 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    obtain h0 | h0 := key (hu t₁) (hu t₂) (χ.triangle t₁.1.1)
    · exact ⟨1, Or.inl rfl, (congrArg₂ (· + ·) (one_mul _) (one_mul _)).trans h0⟩
    · exact ⟨χ, Or.inr rfl,
        (congrArg (fun u : ℤˣ => (χ.triangle t₁.1.1 : ℤ) * _ + (u : ℤ) * _) hχt).trans h0⟩
  refine ⟨χ', hχ', fun v => ?_⟩
  by_cases hv : v.1 = F.topThird
  · obtain rfl : v = ⟨F.topThird, F.topThird_mem ε⟩ := Subtype.ext hv
    exact (hsum χ').trans h0
  · exact @finsum_of_isEmpty _ _ _
      ⟨fun s => hv (top_triangle_cases h hε16 hεr hfam T₁ T₂ s.1 s.2).1⟩ _

include hε16 hεr in
/-- **Near the complex structure the product of the first two tops is zero** for a regular family,
with the absolute signs or with these twisted by a character that tells the two triangles apart. -/
theorem exists_nhds_triangles_tops (hM : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k)
    {χ : ClassCharacter S (t + 1)} (hχ : IsTopCharacter F hε hε' χ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (F.quadruple h hS hc).Surface
        (F.quadruple h hS hc).d)), ∀ J : Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn,
      (∀ i j (hij : i < j), Δ.IsRegularPath 3 i j hij.ne (J i j)) → J 1 2 ∈ O → J 2 3 ∈ O →
        J 1 3 ∈ O → ∃ L, Δ.IsRegularFamily 3 J 1 2 3 L ∧
          ∃ χ' : ClassCharacter S (t + 1), (χ' = 1 ∨ χ' = χ) ∧ ∀ v,
            ((absoluteRule S (t + 1)).twist χ').triangles (D := F.quadruple h hS hc) m L
              (h.topFirst hS hc) (h.topSecond hS hc) v = 0 := by
  have : ConnectedSpace S := hS.connectedSpace
  have hε4 : ε < 1 / 4 := by linarith
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hc₁ : IsCorner (-1) 0 (3 / 10) := Or.inl ⟨rfl, rfl, rfl⟩
  have hc₂ : IsCorner 1 1 (7 / 10) := Or.inr ⟨rfl, rfl, rfl⟩
  obtain ⟨T₁⟩ := F.nonempty_topRegions hε hε' hε4 h.le_radius hc₁
  obtain ⟨T₂⟩ := F.nonempty_topRegions hε hε' hε4 h.le_radius hc₂
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h12.ne
    h23.ne h13.ne 1
  have hD {σ : ℝ} {k : ℤ} {c : ℝ} (T : F.TopRegions hε hε' σ k c) :
      (⋃ k, T.K k)ᶜ ⊆ closure {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k} :=
    ((F.quadruple h hS hc).dense_compl_curves.open_subset_closure_inter
      T.toEdgeRegions.isClosed_iUnion.isOpen_compl).trans (closure_mono fun y hy =>
        ⟨notMem_upperSet_iff.2 ⟨fun e => hy.2 (mem_iUnion.2 ⟨1, e⟩),
          fun e => hy.2 (mem_iUnion.2 ⟨2, e⟩), fun e => hy.2 (mem_iUnion.2 ⟨3, e⟩)⟩,
          fun k hk => hy.1 (mem_iUnion.2 ⟨k, hk⟩)⟩)
  have hone {σ : ℝ} {k : ℤ} {c : ℝ} (T : F.TopRegions hε hε' σ k c) (hσ : IsCorner σ k c)
      (J) (hJ) (hlim) (K) (hK) (hKlim) :=
    eventually_ncard_edgeRegions (M := F.quadruple h hS hc) (i := 1) (j := 2) (l := 3)
      T.toEdgeRegions h12.ne h23.ne h13.ne (T.disjoint hε4 h.le_radius hσ) hM hp hp' Δ hfred hindex
      (h.topFirst hS hc) (h.topSecond hS hc) ⟨F.topThird, F.topThird_mem ε⟩ T.top₁ T.top₂ T.top₃
      (D := {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k})
      (range_subset_iff.2 fun _ => ⟨(notMem_upperSet_iff (F := F)).2 h.base_notMem.2,
        T.base_notMem hε4 h.le_radius hσ⟩) (hD T)
      (fun q hq => (notMem_upperSet_iff (F := F)).1 hq.1) (fun q hq => hq.2) (J := J) hJ hlim
      (L := K) hK hKlim
  obtain ⟨O, hO, hex⟩ := exists_nhds_forall_one_triangle Δ h12.ne h23.ne h13.ne (h.topFirst hS hc)
    (h.topSecond hS hc) ⟨F.topThird, F.topThird_mem ε⟩
    (fun b : Bool => bif b then {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}
      else {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k}) (Bool.rec (hone T₁ hc₁) (hone T₂ hc₂))
  refine ⟨O, hO, fun J hJ m₁ m₂ m₃ => ?_⟩
  have p₁ := (hJ 1 2 h12).path
  have p₂ := (hJ 2 3 h23).path
  have p₃ := (hJ 1 3 h13).path
  obtain ⟨L, hL, -, hcount⟩ := hex _ m₁ _ m₂ _ m₃ p₁ p₂ p₃ _
    (FurtherProofs.FloerNaturality.holdsForGenericTriangleFamily_isFamilyOver Δ h12.ne h23.ne
      h13.ne p₁ p₂ p₃)
  exact ⟨L, hL, exists_triangles_tops_eq_zero h hε16 hεr hJ hL T₁ T₂ (hcount false) (hcount true) m
    hχ⟩

end RefinedNotions.SignedNaturality
