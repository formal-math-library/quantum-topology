/-
Straight families of pairs of moved resolved drawings.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.Skein.SLnCounit.MovedDrawing
import Canon.RibbonGraph.Deformation

/-!
# Pairs of moved drawings

Two moved resolved drawings form one diagram when their placements are apart: equal changes of
levels, disjoint images of the points below the middle level and disjoint tracks.  The straight
combination of two placements moves the data straight, so pairs that stay apart along straight
combinations have the same value.

## Main definitions

* `Skein.SLnCounit.lowSet`: the points of a resolved drawing below the middle level.
* `Skein.SLnCounit.Placement.combo`: straight combinations of placements.
* `Skein.SLnCounit.Placement.Apart`: placements of two drawings that are apart.
* `Skein.SLnCounit.pairShape`: the data of two moved drawings together.

## Main results

* `Skein.SLnCounit.Placement.exists_pair_diagram`: apart pairs form diagrams.
* `Skein.SLnCounit.Placement.presentedVal_pair_eq`: their value along straight combinations.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe v' u' u

namespace RibbonGraphB.Diagram

variable {V : Type u'} [Category.{v'} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Two diagrams on one coloured graph whose straight combinations are diagrams have the same
value.** -/
theorem presentedVal_eq_of_combination (hθ : TensorCat.IsRibbon θ) {A B : Boundary V}
    (hA : A.IsCentred) (hB : B.IsCentred) {T T' : Diagram A B} {Γ : RibbonGraphB}
    {col : Γ.Colouring V} {γ γ' ν ν' : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {κ κ' : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hT : T.shape = Shape.mk Γ col γ ν κ)
    (hT' : T'.shape = Shape.mk Γ col γ' ν' κ')
    (hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ S : Diagram A B, S.shape = Shape.mk Γ col
      (fun r s => (1 - u) • γ r s + u • γ' r s) (fun r s => (1 - u) • ν r s + u • ν' r s)
      (fun c q => (1 - u) • κ c q + u • κ' c q)) :
    T.presentedVal hθ hA hB = T'.presentedVal hθ hA hB := by
  set T₀ := T.ofShape _ hT
  set T₁ := T'.ofShape _ hT'
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ × ℝ × ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiffOn ℝ ∞ (fun p : ℝ × E => (1 - p.1) • f p.2 + p.1 • g p.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) := fun hf hg =>
    (((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
      (contDiff_fst.smul (hg.comp contDiff_snd))).contDiffOn
  refine IsDeformableTo.presentedVal_eq _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_))
  rw [← T.ofShape_eq _ hT]
  exact ⟨fun r p => (1 - p.1) • γ r p.2 + p.1 • γ' r p.2,
    fun r p => (1 - p.1) • ν r p.2 + p.1 • ν' r p.2,
    fun c p => (1 - p.1) • κ c p.2 + p.1 • κ' c p.2,
    fun r => key (T₀.strand_contDiff r) (T₁.strand_contDiff r),
    fun r => key (T₀.framing_contDiff r) (T₁.framing_contDiff r),
    fun c => key (T₀.plaque_contDiff c) (T₁.plaque_contDiff c),
    hex, by simp [data, ofShape], hT'.trans (by simp [ofShape])⟩

end RibbonGraphB.Diagram

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} [NeZero n] {N N' : Net n}

/-- The points of a resolved drawing below the middle level. -/
def lowSet (D : Drawing N) (C : Choice N) (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  ((⋃ i, D.loop i '' Icc 0 1) ∪
    {p | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, p = resolvedEdge D C η j (edgeTime D j s) ∧ p.2.2 < 1 / 2}) ∪
    ⋃ c, resolvedPlaque D C η c '' unitSquare

namespace Placement

/-- The straight combination of two placements. -/
def combo (P Q : Placement N) (u : ℝ) : Placement N where
  block := (1 - u) • P.block + u • Q.block
  height t := (1 - u) * P.height t + u * Q.height t
  track i t := (1 - u) • P.track i t + u • Q.track i t

omit [NeZero n] in
/-- The combination at `0`. -/
@[simp]
theorem combo_zero (P Q : Placement N) : P.combo Q 0 = P := by
  simp [combo]

omit [NeZero n] in
/-- The combination at `1`. -/
@[simp]
theorem combo_one (P Q : Placement N) : P.combo Q 1 = Q := by
  simp [combo]

/-- The point of a track over a level. -/
def trackPoint (P : Placement N) (i : Fin N.ends) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((P.track i t).1, (P.track i t).2, P.height t)

/-- **Placements of two drawings are apart**: they change the levels alike, the points below the
middle level stay disjoint, and so do the tracks. -/
structure Apart (P : Placement N) (Q : Placement N') (D : Drawing N) (C : Choice N) (η : ℝ)
    (D' : Drawing N') (C' : Choice N') (η' : ℝ) : Prop where
  height_eq : P.height = Q.height
  low : ∀ p ∈ lowSet D C η, ∀ p' ∈ lowSet D' C' η', p.2.2 = p'.2.2 → P.space p ≠ Q.space p'
  high : ∀ i k, ∀ t ∈ Icc (1 / 2 : ℝ) 1, P.track i t ≠ Q.track k t

variable {D : Drawing N} {η : ℝ} {P Q : Placement N}

omit [NeZero n] in
/-- A combination of admissible placements with disjoint tracks is admissible. -/
theorem IsAdmissible.combo (hP : P.IsAdmissible D η) (hQ : Q.IsAdmissible D η) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hinj : ∀ i k, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      (P.combo Q u).track i t = (P.combo Q u).track k t → i = k) :
    (P.combo Q u).IsAdmissible D η where
  isRect := hP.isRect.combo hQ.isRect hu
  height_contDiff := (contDiff_const.mul hP.height_contDiff).add
    (contDiff_const.mul hQ.height_contDiff)
  height_deriv t := by
    have hd : HasDerivAt (fun t => (1 - u) * P.height t + u * Q.height t)
        ((1 - u) * deriv P.height t + u * deriv Q.height t) t :=
      (((hP.height_contDiff.differentiable (by simp) t).hasDerivAt).const_mul (1 - u)).add
        (((hQ.height_contDiff.differentiable (by simp) t).hasDerivAt).const_mul u)
    show 0 < deriv (fun t => (1 - u) * P.height t + u * Q.height t) t
    rw [hd.deriv]
    rcases hu.1.eq_or_lt with h | h
    · subst h; simpa using hP.height_deriv t
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 hu.2) (hP.height_deriv t).le) (mul_pos h (hQ.height_deriv t))
  height_zero := by simp [Placement.combo, hP.height_zero, hQ.height_zero]
  height_one := by simp [Placement.combo, hP.height_one, hQ.height_one]
  track_contDiff i :=
    ((hP.track_contDiff i).const_smul (1 - u)).add ((hQ.track_contDiff i).const_smul u)
  track_low i t ht := by
    simp only [Placement.combo, hP.track_low i t ht, hQ.track_low i t ht]
    ext <;> simp <;> ring
  track_mem i t ht :=
    ⟨MovingPoints.combo_mem_Ioo (hP.track_mem i t ht).1 (hQ.track_mem i t ht).1 hu.1 hu.2,
      MovingPoints.combo_mem_Ioo (hP.track_mem i t ht).2 (hQ.track_mem i t ht).2 hu.1 hu.2⟩
  track_injective := hinj
  track_top := by
    obtain ⟨δ, hδ, h⟩ := hP.track_top
    obtain ⟨δ', hδ', h'⟩ := hQ.track_top
    refine ⟨min δ δ', lt_min hδ hδ', fun i t ht => ?_⟩
    simp only [Placement.combo, h i t (by linarith [min_le_left δ δ']),
      h' i t (by linarith [min_le_right δ δ'])]

omit [NeZero n] in
/-- The map of space of a combination. -/
theorem space_combo (P Q : Placement N) (u : ℝ) (p : ℝ × ℝ × ℝ) :
    (P.combo Q u).space p = (1 - u) • P.space p + u • Q.space p := by
  ext <;> simp [space, combo] <;> ring

omit [NeZero n] in
/-- The map on vectors of a combination. -/
theorem spaceDeriv_combo (hP : P.IsAdmissible D η) (hQ : Q.IsAdmissible D η) (u : ℝ)
    (p w : ℝ × ℝ × ℝ) :
    (P.combo Q u).spaceDeriv p w = (1 - u) • P.spaceDeriv p w + u • Q.spaceDeriv p w := by
  have hd : deriv (P.combo Q u).height p.2.2 =
      (1 - u) * deriv P.height p.2.2 + u * deriv Q.height p.2.2 :=
    ((((hP.height_contDiff.differentiable (by simp) _).hasDerivAt).const_mul (1 - u)).add
      (((hQ.height_contDiff.differentiable (by simp) _).hasDerivAt).const_mul u)).deriv
  simp only [spaceDeriv, hd]
  ext <;> simp [combo] <;> ring

omit [NeZero n] in
/-- The moved ribbons of a combination. -/
theorem movedEdge_combo (hP : P.IsAdmissible D η) (hQ : Q.IsAdmissible D η) (C : Choice N)
    (u : ℝ) (j : Fin N.edges) (σ : ℝ) :
    (P.combo Q u).movedEdge D η C j σ =
        (1 - u) • P.movedEdge D η C j σ + u • Q.movedEdge D η C j σ ∧
      (P.combo Q u).movedFraming D η C j σ =
        (1 - u) • P.movedFraming D η C j σ + u • Q.movedFraming D η C j σ := by
  have hs : ∀ x s, (P.combo Q u).shift D η x s = (1 - u) • P.shift D η x s + u • Q.shift D η x s ∧
      (P.combo Q u).frameShift D x s =
        (1 - u) • P.frameShift D x s + u • Q.frameShift D x s := fun x s => by
    unfold shift frameShift
    cases N.attach x with
    | inl i => constructor <;> ext <;> simp [combo] <;> ring
    | inr c => simp
  constructor
  · simp only [movedEdge, space_combo, (hs _ _).1]
    module
  · simp only [movedFraming, spaceDeriv_combo hP hQ, (hs _ _).2]
    module

variable {R : Type u} [CommRing R] (v : Rˣ) {C : Choice N} {δ δ' : ℝ}
  {r : Fin N.vertices → ℝ} {D' : Drawing N'} {C' : Choice N'} {η' : ℝ}
  {r' : Fin N'.vertices → ℝ}

omit [NeZero n] in
/-- The end points of an admissible placement form a boundary. -/
theorem exists_boundary (hP : P.IsAdmissible D η) :
    ∃ B : Boundary (VectorCat R n v), B.pts = P.targetPts v := by
  refine ⟨{ pts := P.targetPts v, finite := finite_range _, mem_openSquare := ?_,
            framing_ne_zero := ?_, position_injective := ?_ }, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hP.track_mem i 1 (right_mem_Icc.2 (by norm_num))
  · rintro _ ⟨i, rfl⟩
    simp
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ he
    rw [hP.track_injective i k 1 (right_mem_Icc.2 (by norm_num)) he]

/-- A moved diagram consists of moved low points and of points of tracks. -/
theorem support_subset (h : Fits D C η δ r) (hP : P.IsAdmissible D η)
    {B : Boundary (VectorCat R n v)} (T : Diagram (∅ : Boundary (VectorCat R n v)) B)
    (hT : T.shape = movedShape v P D C η) :
    T.support ⊆ P.space '' lowSet D C η ∪ ⋃ i, P.trackPoint i '' Icc (1 / 2 : ℝ) 1 := by
  rw [← T.ofShape_eq _ hT]
  rintro p (hp | hp)
  · obtain ⟨(x : Fin (N.loops + N.edges)), s, hs, rfl⟩ := mem_iUnion.1 hp
    induction x using Fin.addCases with
    | left i =>
      refine Or.inl ⟨D.loop i s, Or.inl (Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩)), ?_⟩
      simp [Diagram.ofShape, movedShape, Shape.mk, Shape.strand]
    | right j =>
      have e : (T.ofShape _ hT).strand (Fin.natAdd N.loops j) s = P.movedEdge D η C j s := by
        simp [Diagram.ofShape, movedShape, Shape.mk, Shape.strand]
      rcases movedEdge_cases h j hs with ⟨b, i, hx, hu, ht⟩ | ⟨hz, hl⟩
      · refine Or.inr (mem_iUnion.2 ⟨i, _, ht, ?_⟩)
        exact (e.trans (movedEdge_collar h hP hx hu.2).1).symm
      · exact Or.inl ⟨_, Or.inl (Or.inr ⟨j, s, hs, rfl, hz⟩),
          (e.trans (movedEdge_eventually h hP hl).self_of_nhds.1).symm⟩
  · obtain ⟨(c : Fin N.vertices), q, hq, rfl⟩ := mem_iUnion.1 hp
    exact Or.inl ⟨_, Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩), rfl⟩

variable {P' Q' : Placement N'}

/-- The data of two moved drawings together. -/
def pairShape (P : Placement N) (P' : Placement N') (D : Drawing N) (C : Choice N) (η : ℝ)
    (D' : Drawing N') (C' : Choice N') (η' : ℝ) : Shape (VectorCat R n v) :=
  Shape.mk ((resolvedGraph C).sum (resolvedGraph C'))
    ((resolvedColouring v C).sum (resolvedColouring v C'))
    (Fin.addCases (movedShape v P D C η).strand (movedShape v P' D' C' η').strand)
    (Fin.addCases (movedShape v P D C η).framing (movedShape v P' D' C' η').framing)
    (Fin.addCases (movedShape v P D C η).plaque (movedShape v P' D' C' η').plaque)

variable (h : Fits D C η δ r) (h' : Fits D' C' η' δ' r')
include h h'

/-- **Two moved drawings whose placements are apart form one diagram.** -/
theorem exists_pair_diagram (hP : P.IsAdmissible D η) (hP' : P'.IsAdmissible D' η')
    (hA : P.Apart P' D C η D' C' η') {B : Boundary (VectorCat R n v)}
    (hB : B.pts = P.targetPts v ∪ P'.targetPts v) :
    ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) B,
      T.shape = pairShape v P P' D C η D' C' η' := by
  obtain ⟨B₁, hB₁⟩ := exists_boundary v hP
  obtain ⟨B₂, hB₂⟩ := exists_boundary v hP'
  obtain ⟨T₁, hT₁⟩ := exists_diagram h hP v hB₁
  obtain ⟨T₂, hT₂⟩ := exists_diagram h' hP' v hB₂
  have hdisj : Disjoint T₁.support T₂.support := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have low_lt : ∀ {M : Net n} {E : Drawing M} {K : Choice M} {e d : ℝ}
        {ρ : Fin M.vertices → ℝ}, Fits E K e d ρ → ∀ p ∈ lowSet E K e, p.2.2 < 1 / 2 := by
      rintro M E K e d ρ hf p ((hp | ⟨j, s, -, -, hp⟩) | hp)
      · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
        exact hf.good.placed.loop_below i s hs
      · exact hp
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact (hf.ball_subset c _ (hf.plaque_mem c q hq)).2
    have hmono := P.strictMono_height hP
    rcases support_subset v h hP T₁ hT₁ hz with ⟨p, hp, rfl⟩ | hz₁ <;>
      rcases support_subset v h' hP' T₂ hT₂ hz' with ⟨p', hp', he⟩ | hz₂
    · have e3 : P'.height p'.2.2 = P.height p.2.2 := congrArg (fun z => z.2.2) he
      rw [← hA.height_eq] at e3
      exact hA.low p hp p' hp' (hmono.injective e3).symm he.symm
    · obtain ⟨k, t, ht, he⟩ := mem_iUnion.1 hz₂
      have e3 : P'.height t = P.height p.2.2 := congrArg (fun z => z.2.2) he
      rw [← hA.height_eq] at e3
      linarith [low_lt h p hp, ht.1, hmono.injective e3]
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz₁
      have e3 : P'.height p'.2.2 = P.height t := congrArg (fun z => z.2.2) he
      rw [← hA.height_eq] at e3
      linarith [low_lt h' p' hp', ht.1, hmono.injective e3]
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz₁
      obtain ⟨k, t', ht', he⟩ := mem_iUnion.1 hz₂
      simp only [trackPoint, Prod.mk.injEq, ← hA.height_eq] at he
      obtain rfl := hmono.injective he.2.2
      exact hA.high i k _ ht (Prod.ext he.1 he.2.1).symm
  obtain ⟨T₁', hT₁', rfl⟩ : ∃ T' : Diagram (∅ : Boundary (VectorCat R n v)) B₁,
      T' = T₁.ofShape _ hT₁ ∧ T' = T₁ := ⟨_, rfl, T₁.ofShape_eq _ hT₁⟩
  obtain ⟨T₂', hT₂', rfl⟩ : ∃ T' : Diagram (∅ : Boundary (VectorCat R n v)) B₂,
      T' = T₂.ofShape _ hT₂ ∧ T' = T₂ := ⟨_, rfl, T₂.ofShape_eq _ hT₂⟩
  rw [hT₁', hT₂'] at hdisj
  exact ⟨Diagram.union _ _ hdisj (Set.union_self _).symm (by rw [hB, hB₁, hB₂]), rfl⟩

/-- **The value of a pair of moved drawings is constant along straight combinations that stay
apart.** -/
theorem presentedVal_pair_eq (hP : P.IsAdmissible D η) (hQ : Q.IsAdmissible D η)
    (hP' : P'.IsAdmissible D' η') (hQ' : Q'.IsAdmissible D' η')
    (hu : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i k, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        (P.combo Q u).track i t = (P.combo Q u).track k t → i = k) ∧
      (∀ i k, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        (P'.combo Q' u).track i t = (P'.combo Q' u).track k t → i = k) ∧
      (P.combo Q u).Apart (P'.combo Q' u) D C η D' C' η')
    (htop : ∀ i, Q.track i 1 = P.track i 1) (htop' : ∀ i, Q'.track i 1 = P'.track i 1)
    {B : Boundary (VectorCat R n v)} (hB : B.IsCentred)
    {T T' : Diagram (∅ : Boundary (VectorCat R n v)) B}
    (hpts : B.pts = P.targetPts v ∪ P'.targetPts v)
    (hT : T.shape = pairShape v P P' D C η D' C' η')
    (hT' : T'.shape = pairShape v Q Q' D C η D' C' η') :
    T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hB =
      T'.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hB := by
  refine Diagram.presentedVal_eq_of_combination _ _ _ hT hT' fun u hu' => ?_
  obtain ⟨h1, h2, h3⟩ := hu u hu'
  have hB' : B.pts = (P.combo Q u).targetPts v ∪ (P'.combo Q' u).targetPts v := by
    have e : ∀ {M : Net n} (A A' : Placement M), (∀ i, A'.track i 1 = A.track i 1) →
        (A.combo A' u).targetPts v = A.targetPts (R := R) v := fun A A' he => by
      refine congrArg Set.range (funext fun i => ?_)
      simp [combo, he, ← add_smul]
    rw [hpts, e P Q htop, e P' Q' htop']
  obtain ⟨S, hS⟩ := exists_pair_diagram v h h' (hP.combo hQ hu' h1) (hP'.combo hQ' hu' h2) h3 hB'
  refine ⟨S, hS.trans ?_⟩
  unfold pairShape
  congr 4 <;> funext x s
  · induction x using Fin.addCases with
    | left x =>
      erw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      induction x using Fin.addCases with
      | left i => simp [movedShape, Shape.mk, Shape.strand, space_combo]
      | right j => simp [movedShape, Shape.mk, Shape.strand, (movedEdge_combo hP hQ C u j s).1]
    | right x =>
      erw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      induction x using Fin.addCases with
      | left i => simp [movedShape, Shape.mk, Shape.strand, space_combo]
      | right j => simp [movedShape, Shape.mk, Shape.strand, (movedEdge_combo hP' hQ' C' u j s).1]
  · induction x using Fin.addCases with
    | left x =>
      erw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      induction x using Fin.addCases with
      | left i => simp [movedShape, Shape.mk, Shape.framing, spaceDeriv_combo hP hQ]
      | right j => simp [movedShape, Shape.mk, Shape.framing, (movedEdge_combo hP hQ C u j s).2]
    | right x =>
      erw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      induction x using Fin.addCases with
      | left i => simp [movedShape, Shape.mk, Shape.framing, spaceDeriv_combo hP' hQ']
      | right j => simp [movedShape, Shape.mk, Shape.framing, (movedEdge_combo hP' hQ' C' u j s).2]
  · induction x using Fin.addCases with
    | left c => simp [movedShape, Shape.mk, Shape.plaque, space_combo]
    | right c => simp [movedShape, Shape.mk, Shape.plaque, space_combo]

end Placement

end Skein.SLnCounit

end
