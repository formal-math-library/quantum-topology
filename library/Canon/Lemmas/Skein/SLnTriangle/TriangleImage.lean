/-
The image of a banded web of the half-plane in the algebra of the triangle.
-/
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.SLnSkein.TriangleEntries
import Canon.Lemmas.Skein.SLnTriangle.BandMap
import Canon.Lemmas.Skein.SLnTriangle.EndRebracket
import Canon.Lemmas.Skein.SLnTriangle.WebStates

/-!
# The image of a banded web

A web of the half-plane is banded when its ends over the three intervals of the wall are in the
three bands of heights.  The words of its ends in the bands, the morphism of the web and the
transports across two corners give its image, which does not depend on the bracketing.

## Main definitions

* `Skein.SLnTriangle.IsBanded P`, `Skein.SLnTriangle.IsBandWord P A M C`.
* `Skein.SLnTriangle.IsTriangleImage ε T T' P X`: `X` is the image of `P`.

## Main results

* `Skein.SLnTriangle.exists_isTriangleImage`, `Skein.SLnTriangle.IsTriangleImage.unique`.
* `Skein.SLnTriangle.IsTriangleImage.congr`: webs with matching ends and equal evaluations.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

/-- The ends over the three intervals of the wall are in the three bands of heights. -/
def IsBanded {n : ℕ} (P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) : Prop :=
  ∀ z ∈ P.carrier, z.1.1 0 = 0 →
    z.1.1 1 ≠ 0 ∧ z.1.1 1 ≠ -1 ∧ |z.2 - bandValue (z.1.1 1)| < Real.pi / 2

/-- `A`, `M` and `C` list the ends over the three intervals, from the first to the last. -/
structure IsBandWord {n : ℕ} (P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (A M C : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) : Prop where
  /-- Together they list all the ends. -/
  isEndWord : IsEndWord P (.tensor A (.tensor M C))
  /-- The first interval. -/
  first : ∀ p ∈ A.leaves, p.1.1.1 1 < -1
  /-- The middle interval. -/
  middle : ∀ p ∈ M.leaves, -1 < p.1.1.1 1 ∧ p.1.1.1 1 < 0
  /-- The last interval. -/
  last : ∀ p ∈ C.leaves, 0 < p.1.1.1 1

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}
  {P P' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
  {A M C A' M' C' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}

/-- The leaves of a word of ends are points of the web on the wall. -/
theorem IsEndWord.mem_carrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {W : FramedWeb I S n}
    {L : Word ((S × ℝ) × Bool)} (h : IsEndWord W L) {p : (S × ℝ) × Bool} (hp : p ∈ L.leaves) :
    p.1 ∈ W.carrier ∧ p.1.1 ∈ I.boundary S := by
  obtain ⟨-, nC, nE, c, e, -, hw, hL⟩ := h
  obtain ⟨hb, ⟨j, b⟩, hx, -⟩ := (hL p.1 p.2).1 hp
  refine ⟨?_, hb⟩
  rw [FramedWeb.carrier, hw, ← hx]
  refine ⟨⟨(endFrame e (j, b)).proj, (1 : ℝ) • curveVelocity (e j) (Icc 0 1) (endTime b),
    (1 : ℝ) • (e j (endTime b)).2 + (0 : ℝ) • curveVelocity (e j) (Icc 0 1) (endTime b)⟩, ?_, rfl⟩
  exact Or.inr (mem_iUnion.2 ⟨j, endTime b, endTime_mem_Icc b, 1, 1, 0, one_pos, one_pos, rfl⟩)

/-- The wall of the half-plane is connected. -/
theorem isPreconnected_boundary_halfPlane :
    IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  have h : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) =
      (fun t : ℝ => (⟨!₂[0, t], le_refl _⟩ : EuclideanHalfSpace 2)) '' univ := by
    ext p
    rw [mem_boundary_iff]
    refine ⟨fun h => ⟨p.1 1, trivial, Subtype.ext ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [h]
    · rintro ⟨t, -, rfl⟩
      simp
  rw [h]
  exact isPreconnected_univ.image _ (Continuous.subtype_mk (by fun_prop) _).continuousOn

/-- **A list of ends in the bands, ordered by height, splits along the bands.** -/
theorem exists_bandSplit {l : List ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (hs : l.Pairwise fun p q => p.1.2 < q.1.2)
    (hl : ∀ p ∈ l, p.1.1.1 1 ≠ 0 ∧ p.1.1.1 1 ≠ -1 ∧
      |p.1.2 - bandValue (p.1.1.1 1)| < Real.pi / 2) :
    ∃ a b c, l = a ++ (b ++ c) ∧ (∀ p ∈ a, p.1.1.1 1 < -1) ∧
      (∀ p ∈ b, -1 < p.1.1.1 1 ∧ p.1.1.1 1 < 0) ∧ ∀ p ∈ c, 0 < p.1.1.1 1 := by
  have hpi := Real.pi_pos
  let a := l.filter fun p => decide (p.1.1.1 1 < -1)
  let b := l.filter fun p => decide (-1 < p.1.1.1 1 ∧ p.1.1.1 1 < 0)
  let c := l.filter fun p => decide (0 < p.1.1.1 1)
  have hlt : ∀ p ∈ l, ∀ q ∈ l,
      bandValue (p.1.1.1 1) < bandValue (q.1.1.1 1) → p.1.2 < q.1.2 := by
    intro p hp' q hq' hpq
    have h1 := abs_lt.1 (hl p hp').2.2
    have h2 := abs_lt.1 (hl q hq').2.2
    have : bandValue (p.1.1.1 1) + Real.pi ≤ bandValue (q.1.1.1 1) := by
      revert hpq
      unfold bandValue
      split_ifs <;> intro h <;> linarith
    linarith
  have hpw : (a ++ (b ++ c)).Pairwise fun p q => p.1.2 < q.1.2 := by
    refine List.pairwise_append.2 ⟨hs.filter _, List.pairwise_append.2
      ⟨hs.filter _, hs.filter _, fun p hp' q hq => ?_⟩, fun p hp' q hq => ?_⟩
    · simp only [b, c, List.mem_filter, decide_eq_true_eq] at hp' hq
      refine hlt p hp'.1 q hq.1 ?_
      simp [bandValue, hp'.2.1.not_gt, hp'.2.2, hq.2.not_gt,
        (show ¬q.1.1.1 1 < -1 by linarith [hq.2]), Real.pi_pos]
    · simp only [a, List.mem_filter, decide_eq_true_eq] at hp'
      rcases List.mem_append.1 hq with hq | hq <;>
        simp only [b, c, List.mem_filter, decide_eq_true_eq] at hq
      · refine hlt p hp'.1 q hq.1 ?_
        simp [bandValue, hp'.2, hq.2.1.not_gt, hq.2.2, Real.pi_pos]
      · refine hlt p hp'.1 q hq.1 ?_
        simp [bandValue, hp'.2, hq.2.not_gt, (show ¬q.1.1.1 1 < -1 by linarith [hq.2])]
        linarith
  have hmem : ∀ p, p ∈ a ++ (b ++ c) ↔ p ∈ l := fun p => by
    simp only [a, b, c, List.mem_append, List.mem_filter, decide_eq_true_eq]
    refine ⟨by tauto, fun h => ?_⟩
    obtain ⟨h0, h1, -⟩ := hl p h
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · rcases lt_or_gt_of_ne h0 with h0 | h0
      · exact Or.inr (Or.inl ⟨h, h1, h0⟩)
      · exact Or.inr (Or.inr ⟨h, h0⟩)
  have nodup : ∀ {m : List ((EuclideanHalfSpace 2 × ℝ) × Bool)},
      m.Pairwise (fun p q => p.1.2 < q.1.2) → m.Nodup := fun hm =>
    hm.imp fun {p q} (hpq : p.1.2 < q.1.2) (he : p = q) => lt_irrefl p.1.2 (by rwa [← he] at hpq)
  refine ⟨a, b, c, (((List.perm_ext_iff_of_nodup (nodup hs) (nodup hpw)).2 fun p =>
      (hmem p).symm).eq_of_pairwise (fun p q _ _ hpq hqp => absurd hqp (lt_asymm hpq)) hs hpw),
    ?_, ?_, ?_⟩ <;>
    intro p hp' <;> simp only [a, b, c, List.mem_filter, decide_eq_true_eq] at hp' <;>
    exact hp'.2

/-- **A banded web has words of its ends in the bands.** -/
theorem IsBanded.exists_isBandWord (hP : IsBanded P) : ∃ A M C, IsBandWord P A M C := by
  obtain ⟨L, hL⟩ := exists_isEndWord isPreconnected_boundary_halfPlane P
  obtain ⟨a, b, c, hl, ha, hb, hc⟩ := exists_bandSplit hL.1 fun p h =>
    hP _ (hL.mem_carrier h).1 ((mem_boundary_iff _).1 (hL.mem_carrier h).2)
  refine ⟨Word.ofList a, Word.ofList b, Word.ofList c, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [Word.leaves, Word.leaves_ofList, ← hl] using hL.1
  · obtain ⟨-, nC, nE, cc, e, hcp, hw, hL'⟩ := hL
    refine ⟨nC, nE, cc, e, hcp, hw, fun p d => ?_⟩
    simpa [Word.leaves, Word.leaves_ofList, ← hl] using hL' p d
  all_goals simp only [Word.leaves_ofList]; assumption

/-- **The ends in the bands are determined by the web.** -/
theorem IsBandWord.leaves_eq (h : IsBandWord P A M C) (h' : IsBandWord P A' M' C') :
    A.leaves = A'.leaves ∧ M.leaves = M'.leaves ∧ C.leaves = C'.leaves := by
  have key : ∀ {A M C : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}, IsBandWord P A M C →
      let l := (Word.tensor A (.tensor M C)).leaves
      A.leaves = l.filter (fun p => decide (p.1.1.1 1 < -1)) ∧
      M.leaves = l.filter (fun p => decide (-1 < p.1.1.1 1 ∧ p.1.1.1 1 < 0)) ∧
      C.leaves = l.filter (fun p => decide (0 < p.1.1.1 1)) := by
    intro A M C h
    have hA := h.first
    have hM := h.middle
    have hC := h.last
    simp only [Word.leaves, List.filter_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.filter_eq_self.2 fun p hp => decide_eq_true (hA p hp),
        List.filter_eq_nil_iff.2 fun p hp => by simpa using (hM p hp).1.le,
        List.filter_eq_nil_iff.2 fun p hp => by simpa using le_of_lt (lt_trans (by norm_num) (hC p hp))]
      simp
    · rw [List.filter_eq_self.2 fun p hp => decide_eq_true (hM p hp),
        List.filter_eq_nil_iff.2 fun p hp => by simp [(hA p hp).not_gt],
        List.filter_eq_nil_iff.2 fun p hp => by simp [(hC p hp).not_gt]]
      simp
    · rw [List.filter_eq_self.2 fun p hp => decide_eq_true (hC p hp),
        List.filter_eq_nil_iff.2 fun p hp => by simp; linarith [hA p hp],
        List.filter_eq_nil_iff.2 fun p hp => by simp; linarith [(hM p hp).2]]
      simp
  obtain ⟨a₁, a₂, a₃⟩ := key h
  obtain ⟨b₁, b₂, b₃⟩ := key h'
  rw [a₁, a₂, a₃, b₁, b₂, b₃, h.isEndWord.leaves_eq h'.isEndWord]
  exact ⟨rfl, rfl, rfl⟩

variable (ε T T') in
/-- `X` is the image of the banded web `P`. -/
def IsTriangleImage (P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (X : B) : Prop :=
  ∃ (A M C : Word ((EuclideanHalfSpace 2 × ℝ) × Bool))
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨(Word.tensor A (.tensor M C)).map Prod.snd⟩)
    (a : ((vectorBraiding (R := R) n v).val (A.map Prod.snd)).ι)
    (b : ((vectorBraiding (R := R) n v).val (M.map Prod.snd)).ι)
    (c : ((vectorBraiding (R := R) n v).val (C.map Prod.snd)).ι),
    IsBandWord P A M C ∧ IsValue ε P (.tensor A (.tensor M C)) G ∧
      P.states = endStates (R := R) (v := v) (.tensor A (.tensor M C)) (a, (b, c)) ∧
      X = triangleValue T T' (A := A.map Prod.snd) (M := M.map Prod.snd) (C := C.map Prod.snd)
        G a b c

/-- **A banded web has an image.** -/
theorem exists_isTriangleImage (hε : IsEvaluation ε) (hP : IsBanded P) :
    ∃ X, IsTriangleImage ε T T' P X := by
  obtain ⟨A, M, C, hw⟩ := hP.exists_isBandWord
  obtain ⟨G, hG⟩ := hε.exists_isValue P _ hw.isEndWord
  obtain ⟨⟨a, b, c⟩, hj⟩ := hw.isEndWord.exists_states_eq (R := R) (v := v)
  exact ⟨_, A, M, C, G, a, b, c, hw, hG, hj, rfl⟩

/-- A value is determined by the web and the word. -/
theorem IsValue.unique {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord P L)
    {G G' : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨L.map Prod.snd⟩} (hG : IsValue ε P L G)
    (hG' : IsValue ε P L G') : G = G' := by
  refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (RMat.hom_ext fun p j => ?_))
  obtain ⟨⟩ := p
  obtain ⟨W, h₁, h₂, h₃⟩ := hL.exists_restate (R := R) (v := v) j
  exact (hG W j h₁ h₂ h₃).symm.trans (hG' W j h₁ h₂ h₃)

/-- A change of bracketing in the three parts keeps the value. -/
theorem triangleValue_comp_relabel {φ : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ}
    {fA : (⟨A.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨A'.map Prod.snd⟩}
    {fM : (⟨M.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨M'.map Prod.snd⟩}
    {fC : (⟨C.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨C'.map Prod.snd⟩}
    (hA : IsRelabel.{w} v φ A A' fA) (hM : IsRelabel.{w} v φ M M' fM)
    (hC : IsRelabel.{w} v φ C C' fC)
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶
      ⟨.tensor (A.map Prod.snd) (.tensor (M.map Prod.snd) (C.map Prod.snd))⟩)
    (a b c) {a' : ((vectorBraiding (R := R) n v).val (A'.map Prod.snd)).ι}
    {b' : ((vectorBraiding (R := R) n v).val (M'.map Prod.snd)).ι}
    {c' : ((vectorBraiding (R := R) n v).val (C'.map Prod.snd)).ι}
    (ha : mat fA a a' = 1) (hb : mat fM b b' = 1) (hc : mat fC c c' = 1) :
    triangleValue T T' (A := A'.map Prod.snd) (M := M'.map Prod.snd) (C := C'.map Prod.snd)
        (G ≫ (fA ⊗ₘ (fM ⊗ₘ fC))) a' b' c' = triangleValue T T' G a b c := by
  have h1 : ∀ {L L' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
      {f : (⟨L.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨L'.map Prod.snd⟩},
      IsRelabel.{w} v φ L L' f → ∀ {j j'}, mat f j j' = 1 →
        ∀ F : _ → B, ∑ i, mat f i j' • F i = F j := by
    intro L L' f hf j j' hj F
    obtain ⟨e, he, -⟩ := hf.exists_perm
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact (Module.subsingleton R B).elim _ _
    · rw [he] at hj
      have hej : e j = j' := by
        by_contra h
        simp [RMat.perm, h] at hj
      rw [he, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h]
      · simp [RMat.perm, hej]
      · simp [RMat.perm, ← hej, e.injective.eq_iff, hi]
  have hd : G ≫ (fA ⊗ₘ (fM ⊗ₘ fC)) =
      ((G ≫ (fA ⊗ₘ 𝟙 ((⟨M.map Prod.snd⟩ : VectorCat R n v) ⊗ ⟨C.map Prod.snd⟩))) ≫
        (⟨A'.map Prod.snd⟩ : VectorCat R n v) ◁
          (fM ⊗ₘ 𝟙 (⟨C.map Prod.snd⟩ : VectorCat R n v))) ≫
        (⟨A'.map Prod.snd⟩ : VectorCat R n v) ◁
          (𝟙 (⟨M'.map Prod.snd⟩ : VectorCat R n v) ⊗ₘ fC) := by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    erw [Category.id_comp]
  rw [hd, triangleValue_comp_last hC.isFlippable (hC.isEquivariant B _), h1 hC hc,
    triangleValue_comp_middle, h1 hM hb,
    triangleValue_comp_first hA.isFlippable (hA.isEquivariant B _), h1 hA ha]

/-- **Webs with matching ends and the same evaluations have the same image.**  The ends of `P` go
to those of `P'` by `φ`. -/
theorem IsTriangleImage.congr {φ : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ}
    {X X' : B} (hX : IsTriangleImage ε T T' P X) (hX' : IsTriangleImage ε T T' P' X')
    (hs : ∀ k, P'.states k = φ '' P.states k)
    (hw : ∀ A M C, IsBandWord P A M C →
      IsBandWord P' (A.map (Prod.map φ id)) (M.map (Prod.map φ id)) (C.map (Prod.map φ id)))
    (hε : ∀ W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W.frames = P.frames →
      W.vertices = P.vertices → W'.frames = P'.frames → W'.vertices = P'.vertices →
      (∀ k, W'.states k = φ '' W.states k) →
        ε (StatedSLnSkein.mk halfPlaneOrientation R v W) =
          ε (StatedSLnSkein.mk halfPlaneOrientation R v W')) : X = X' := by
  obtain ⟨A, M, C, G, a, b, c, hw₁, hG, hj, rfl⟩ := hX
  obtain ⟨A', M', C', G', a', b', c', hw₂, hG', hj', rfl⟩ := hX'
  obtain ⟨hA, hM, hC⟩ := (hw A M C hw₁).leaves_eq hw₂
  obtain ⟨gA, hgA⟩ := exists_isRelabel_map (R := R) (n := n) (v := v) φ A
  obtain ⟨gM, hgM⟩ := exists_isRelabel_map (R := R) (n := n) (v := v) φ M
  obtain ⟨gC, hgC⟩ := exists_isRelabel_map (R := R) (n := n) (v := v) φ C
  obtain ⟨kA, hkA⟩ := exists_isRelabel_of_leaves_eq (R := R) (n := n) (v := v) hA
  obtain ⟨kM, hkM⟩ := exists_isRelabel_of_leaves_eq (R := R) (n := n) (v := v) hM
  obtain ⟨kC, hkC⟩ := exists_isRelabel_of_leaves_eq (R := R) (n := n) (v := v) hC
  have fA := hgA.comp hkA
  have fM := hgM.comp hkM
  have fC := hgC.comp hkC
  obtain ⟨eA, hmA, hsA⟩ := fA.exists_perm
  obtain ⟨e, hme, hse⟩ := (fA.tensor (fM.tensor fC)).exists_perm
  obtain ⟨eM, hmM, hsM⟩ := fM.exists_perm
  obtain ⟨eC, hmC, hsC⟩ := fC.exists_perm
  have hval : IsValue ε P' (.tensor A' (.tensor M' C'))
      (G ≫ ((gA ≫ kA) ⊗ₘ ((gM ≫ kM) ⊗ₘ (gC ≫ kC)))) := by
    intro W' j h₁ h₂ h₃
    obtain ⟨W, h₁', h₂', h₃'⟩ := hw₁.isEndWord.exists_restate (R := R) (v := v) (e.symm j)
    have hst : ∀ k, W'.states k = φ '' W.states k := fun k => by
      rw [h₃, h₃', ← e.apply_symm_apply j, hse, e.symm_apply_apply]
      rfl
    rw [← hε W W' h₁' h₂' h₁ h₂ hst, hG W (e.symm j) h₁' h₂' h₃']
    show mat G PUnit.unit (e.symm j) =
      (mat G ≫ mat ((gA ≫ kA) ⊗ₘ ((gM ≫ kM) ⊗ₘ (gC ≫ kC)))) PUnit.unit j
    exact ((congrArg (fun m => (mat G ≫ m) PUnit.unit j) hme).trans
      (RMat.comp_perm_apply (mat G) e e.symm e.symm_apply_apply e.apply_symm_apply _ j)).symm
  obtain rfl := IsValue.unique hw₂.isEndWord hG' hval
  have heq : ((eA a, (eM b, eC c)) :
      ((vectorBraiding (R := R) n v).val
        ((Word.tensor A' (.tensor M' C')).map Prod.snd)).ι) = (a', (b', c')) := by
    refine hw₂.isEndWord.endStates_injective ?_
    refine Eq.trans ?_ hj'
    funext k
    rw [hs k, hj]
    show endStates A' (eA a) k ∪ (endStates M' (eM b) k ∪ endStates C' (eC c) k) = _
    rw [hsA, hsM, hsC, ← image_union, ← image_union]
    rfl
  obtain ⟨h₁, h₂, h₃⟩ : eA a = a' ∧ eM b = b' ∧ eC c = c' :=
    ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩
  subst h₁ h₂ h₃
  exact (triangleValue_comp_relabel fA fM fC G a b c (by simp [hmA, RMat.perm])
    (by simp [hmM, RMat.perm]) (by simp [hmC, RMat.perm])).symm

/-- **The image is determined by the web.** -/
theorem IsTriangleImage.unique {X X' : B} (hX : IsTriangleImage ε T T' P X)
    (hX' : IsTriangleImage ε T T' P X') : X = X' := by
  refine hX.congr (φ := id) hX' (fun k => (image_id _).symm) (fun A M C h => ?_) fun W W' _ _ _ _ hs => ?_
  · have hid : ∀ L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool), L.map (Prod.map id id) = L :=
      fun L => by induction L <;> simp_all [Word.map]
    rwa [hid, hid, hid]
  · rw [show W' = W from FramedWeb.ext (by simp_all) (by simp_all)
      (funext fun k => by rw [hs k, image_id])]

end Skein.SLnTriangle
