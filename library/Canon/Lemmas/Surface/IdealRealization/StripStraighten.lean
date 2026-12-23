/-
Straightening an arc onto a side in a covering space glued from translates of ideal triangles.
-/
import Canon.Lemmas.Covering.EquivariantChart
import Canon.Lemmas.Jordan.Straighten
import Canon.Lemmas.Surface.IdealRealization.StripChart
import Canon.Lemmas.Surface.IdealRealization.TreeCover

/-!
# Straightening an arc onto a lifted edge

Let `X = Surface.IdealRealization side'` be glued from copies `(g, f)` of ideal triangles, one
copy of every triangle for every element of a group `G` which acts on `X` by translation of the
copies, and let `p : X → S` be the quotient covering map of this action.  Let the side `k` of
the copy `a` be glued to the side `l` of another copy `b`.

An arc of `X` which lies in the collar of this common side, and which agrees with the side
outside a compact piece, is carried onto the side by a homeomorphism of `X` which commutes with
`G`, moves only points of the translates of a compact part of the collar, and covers a
homeomorphism of `S` isotopic to the identity
(`Surface.IdealRealization.exists_homeomorph_straighten`).  The proof reads the arc in the strip
chart of the square of the two copies, straightens it in the plane
(`Jordan.exists_family_straighten_strip`) and extends the result to `X`
(`IsQuotientCoveringMap.exists_homeomorph_isotopicB_of_chart`); the translates of the collar are
disjoint (`Surface.IdealRealization.eq_one_of_smul_inter_nonempty`).

The common side, as the set `Surface.IdealRealization.sideSet side a k`, is the real axis of the
strip chart (`Surface.IdealRealization.image_symm_stripChart_real`).
-/

open Set Topology unitInterval

namespace Surface

namespace IdealRealization

section Side

variable {F E : Type*} {side : F → Fin 3 → E} {a : F} {k : Fin 3} {b : F} {l : Fin 3}

/-- The side `k` of the face `a` lies in the open square of the faces `a` and `b`. -/
theorem sideSet_subset_image_inner :
    sideSet side a k ⊆ squareChart side a k b l '' SquareChart.inner := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨h0, h1⟩ := idealTriangle_pos_of_side u.2 hu
  exact mk_left_mem h0 h1

/-- A point of the open square of two faces lies on their common side exactly when its strip
chart is real. -/
theorem im_stripChart_eq_zero_iff_mem_sideSet (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l)
    (x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) :
    (stripChart hs hne hab x).im = 0 ↔ (x : IdealRealization side) ∈ sideSet side a k :=
  im_stripChart_eq_zero_iff hs hne hab x

/-- The common side of two faces is the image of the real axis under the inverse of the strip
chart. -/
theorem image_symm_stripChart_real (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) :
    (fun z : ℂ => ((stripChart hs hne hab).symm z : IdealRealization side)) '' {z | z.im = 0} =
      sideSet side a k := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← im_stripChart_eq_zero_iff_mem_sideSet hs hne hab, Homeomorph.apply_symm_apply]
    exact hz
  · intro hx
    refine ⟨stripChart hs hne hab ⟨x, sideSet_subset_image_inner hx⟩, ?_, ?_⟩
    · exact (im_stripChart_eq_zero_iff_mem_sideSet hs hne hab _).2 hx
    · show ((stripChart hs hne hab).symm (stripChart hs hne hab ⟨x, _⟩) :
        IdealRealization side) = x
      rw [Homeomorph.symm_apply_apply]

end Side

section Straighten

variable {G F E S : Type*} [Group G] {side' : G × F → Fin 3 → E}
  [MulAction G (IdealRealization side')] [TopologicalSpace S]
  {p : IdealRealization side' → S} {a b : G × F} {k l : Fin 3}

/-- **Straightening an arc onto a lifted edge.**  Let `p` be the quotient covering map of the
action of `G` by translation of the copies on a glued space of copies `(g, f)` of ideal
triangles in which different copies of one side have different labels, and let the side `k` of
the copy `a` be glued to the side `l` of another copy `b`.  Let `j : ℝ → X` be an injective
continuous map into the collar `|im| < ε` of the common side, read in the strip chart, with
`ε ≤ 1`, which is the inverse of the strip chart on the real numbers of absolute value at least
`R₀`.  Then there are a homeomorphism `Ψ` of the glued space commuting with `G`, covering a
homeomorphism `ψ` of the base isotopic to the identity, and a compact subset `K` of the collar,
such that `Ψ` carries the image of `j` onto the common side and fixes every point none of whose
translates lies in `K`. -/
theorem exists_homeomorph_straighten [T2Space (IdealRealization side')] [T2Space S]
    (hp : IsQuotientCoveringMap p G)
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (hs : SideLeTwo side') (hne : a ≠ b) (hab : side' a k = side' b l)
    {j : ℝ → IdealRealization side'} (hj : Continuous j) (hjinj : Function.Injective j)
    {ε R₀ : ℝ} (hε : ε ≤ 1)
    (hjU : ∀ s, ∃ h : j s ∈ squareChart side' a k b l '' SquareChart.inner,
      |(stripChart hs hne hab ⟨j s, h⟩).im| < ε)
    (hjR : ∀ s : ℝ, R₀ ≤ |s| →
      j s = ((stripChart hs hne hab).symm (s : ℂ) : IdealRealization side')) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S)
      (K : Set (IdealRealization side')),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      Ψ '' range j = sideSet side' a k ∧ IsCompact K ∧
      (∀ x ∈ K, ∃ h : x ∈ squareChart side' a k b l '' SquareChart.inner,
        |(stripChart hs hne hab ⟨x, h⟩).im| < ε) ∧
      ∀ x, (∀ g : G, g • x ∉ K) → Ψ x = x := by
  have hUo : IsOpen (squareChart side' a k b l '' SquareChart.inner) :=
    isOpen_image_squareChart hs hne hab SquareChart.isOpen_inner subset_rfl
  -- the arc in the chart
  have hγ : Continuous fun s : ℝ => stripChart hs hne hab ⟨j s, (hjU s).choose⟩ :=
    (stripChart hs hne hab).continuous.comp (hj.subtype_mk _)
  have hγinj : Function.Injective fun s : ℝ => stripChart hs hne hab ⟨j s, (hjU s).choose⟩ :=
    fun s t h => hjinj (congrArg Subtype.val ((stripChart hs hne hab).injective h))
  have hγR : ∀ s : ℝ, R₀ ≤ |s| → stripChart hs hne hab ⟨j s, (hjU s).choose⟩ = (s : ℂ) := by
    intro s hs'
    have h : (⟨j s, (hjU s).choose⟩ :
        (squareChart side' a k b l '' SquareChart.inner : Set (IdealRealization side'))) =
        (stripChart hs hne hab).symm (s : ℂ) := Subtype.ext (hjR s hs')
    rw [h, Homeomorph.apply_symm_apply]
  have hγε : ∀ s : ℝ, |(stripChart hs hne hab ⟨j s, (hjU s).choose⟩).im| < ε :=
    fun s => (hjU s).choose_spec
  obtain ⟨R, ε', Ψ₀, -, -, hε'ε, hΨ₀c, hΨ₀0, hΨ₀s, hΨ₀γ⟩ :=
    Jordan.exists_family_straighten_strip hγ hγinj hγR hγε
  -- the compact rectangle off which the plane family is the identity
  have hC : IsCompact (Icc (-R) R ×ℂ Icc (-ε') ε') := isCompact_Icc.reProdIm isCompact_Icc
  have hΨ₀C : ∀ t, ∀ z, z ∉ Icc (-R) R ×ℂ Icc (-ε') ε' → Ψ₀ t z = z := by
    intro t z hz
    apply hΨ₀s
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hz ⟨abs_le.1 hcon.1.le, abs_le.1 hcon.2.le⟩
  have hCim : ∀ w ∈ Icc (-R) R ×ℂ Icc (-ε') ε', |w.im| < 1 := fun w hw =>
    lt_of_le_of_lt (abs_le.2 hw.2) (hε'ε.trans_le hε)
  obtain ⟨Ψ, ψ, hΨG, hψ, hΨK, hΨid, hiso⟩ := hp.exists_homeomorph_isotopicB_of_chart hUo
    (stripChart hs hne hab) hC Ψ₀ hΨ₀c hΨ₀0 hΨ₀C
    (eq_one_of_smul_inter_nonempty hinj hmk hs hne hab hCim)
  -- the image of a point of the arc
  have key : ∀ s : ℝ, Ψ (j s) = ((stripChart hs hne hab).symm
      (Ψ₀ 1 (stripChart hs hne hab ⟨j s, (hjU s).choose⟩)) : IdealRealization side') := by
    intro s
    by_cases hsC : stripChart hs hne hab ⟨j s, (hjU s).choose⟩ ∈ Icc (-R) R ×ℂ Icc (-ε') ε'
    · have h1 := hΨK 1 ⟨j s, (hjU s).choose⟩ hsC
      rw [one_smul, one_smul] at h1
      exact h1
    · rw [hΨ₀C 1 _ hsC, Homeomorph.symm_apply_apply]
      apply hΨid
      rintro g ⟨u', hu', hgu'⟩
      have hg1 : g = 1 := eq_one_of_abs_im_stripChart_lt hinj hmk hs hne hab hε
        ⟨j s, (hjU s).choose⟩ u' g hgu'.symm (hγε s)
        (lt_of_le_of_lt (abs_le.2 hu'.2) hε'ε)
      rw [hg1, one_smul] at hgu'
      have h2 : u' = ⟨j s, (hjU s).choose⟩ := Subtype.ext hgu'
      rw [h2] at hu'
      exact hsC hu'
  refine ⟨Ψ, ψ, (fun u : (squareChart side' a k b l '' SquareChart.inner :
      Set (IdealRealization side')) => (u : IdealRealization side')) ''
      (stripChart hs hne hab ⁻¹' (Icc (-R) R ×ℂ Icc (-ε') ε')), hΨG, hψ, hiso, ?_,
    Homeomorph.isCompact_coe_preimage _ hC, ?_, hΨid⟩
  · rw [← image_symm_stripChart_real hs hne hab, ← hΨ₀γ]
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, (key s).symm⟩
    · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j s, ⟨s, rfl⟩, key s⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u.2, lt_of_le_of_lt (abs_le.2 hu.2) hε'ε⟩

end Straighten

end IdealRealization

end Surface
