/-
The development of a lifted cut curve is injective along two consecutive pieces.
-/
import Canon.Lemmas.QuantumTrace.Classical.FaceChain
import Canon.Lemmas.QuantumTrace.Classical.FaceSide

/-!
# The development of two consecutive pieces of a cut curve

Let `dev : X → ℍ` have shear parameters along an ideal triangulation
(`Teichmuller.IsShearCoordinates`).  The triangles developed from two lifted faces that are
glued along the lift of an edge lie on the two sides of a geodesic, which they have in common:
in the normal form of the first triangle the second one is the ideal triangle with vertices `0`,
`x`, `∞`, and the two meet along the imaginary axis, the image of the glued sides.  So `dev` is
injective on the union of the two lifted faces.

For a closed curve with a cut structure and a continuous lift `κ` of it, this gives: if the
curve is injective on the interval of two consecutive pieces, so is the development `dev ∘ κ`
of its lift.  More generally it is enough that the paths of the two pieces in their triangles
are injective and that the two pieces do not form a small circle across one edge.

## Main statements

* `Teichmuller.IsShearCoordinates.injective_dev_faceLift`: a lifted face is developed
  injectively.
* `Teichmuller.IsShearCoordinates.re_eq_zero_of_glued`: the glued side of a face in normal form
  is developed into the imaginary axis.
* `Teichmuller.IsShearCoordinates.eq_of_dev_eq_of_adjacent`: two glued lifted faces are
  developed injectively.
* `Teichmuller.IsShearCoordinates.injOn_dev_lift_of_injOn`,
  `Teichmuller.IsShearCoordinates.injOn_dev_lift`: the development of two consecutive pieces of
  a lifted cut curve is injective.
-/

open UpperHalfPlane Topology Surface
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- A map with shear parameters develops every lifted face injectively. -/
theorem IsShearCoordinates.injective_dev_faceLift {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {f : F}
    {J : idealTriangle → X} (hJ : IsFaceLift T π f J) : Function.Injective fun y => dev (J y) := by
  obtain ⟨g, hg⟩ := h.2.2.2.2.1 f J hJ
  intro y y' e
  exact hg.1 (congrArg (fun w => g • w) e)

/-- Let `J`, `J'` be two lifted faces glued along the lift of an edge, the side `k` of the first
one, and let `N` put the triangle developed from `J` in normal form at the corner `k`.  Then the
side `k` of the first face is developed into the imaginary axis: the triangle developed from
`J'` goes to the ideal triangle with vertices `0`, `x`, `∞`, which meets the standard ideal
triangle in the axis only. -/
theorem IsShearCoordinates.re_eq_zero_of_glued {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {J J' : idealTriangle → X}
    (hJ : IsFaceLift T π f J) (hJ' : IsFaceLift T π f' J')
    (hglue : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {N : SL(2, ℝ)} (hN : IsStandardFace (fun y => N • dev (J y)) k) (z : idealTriangle)
    (hz : (z : Fin 3 → ℝ) (k + 2) = 0) : (N • dev (J z)).re = 0 := by
  obtain ⟨g, hg, hgr⟩ := h.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hglue
  rw [IsStandardFace.smul_eq_smul hN hg]
  obtain ⟨τ, -, rfl⟩ := exists_eq_sidePoint hz
  have e : J (sidePoint k τ) = J' (sidePoint k' (flipParam τ)) :=
    hglue _ _ (sidePoint_add_two k τ) (sidePoint_add_two k' (flipParam τ))
      (faceMap_sidePoint_eq T hne hs τ)
  refine re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle (h.2.2.1 (T.side f k)) ?_ ?_
  · rw [← hg.2.1]
    exact ⟨_, rfl⟩
  · rw [← hgr, e]
    exact ⟨_, rfl⟩

/-- **Two glued lifted faces are developed injectively.**  Let `J`, `J'` be lifts of two faces
that agree along the lift of an edge, the side `k` of the first face and the side `k'` of the
second.  A point of the first lifted face and a point of the second one with the same image
under a map with shear parameters are the same point of the covering space, and it lies on the
lifted edge: the two developed triangles meet along their common side only. -/
theorem IsShearCoordinates.eq_of_dev_eq_of_adjacent {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {J J' : idealTriangle → X}
    (hJ : IsFaceLift T π f J) (hJ' : IsFaceLift T π f' J')
    (hglue : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {z z' : idealTriangle} (e : dev (J z) = dev (J' z')) :
    (z : Fin 3 → ℝ) (k + 2) = 0 ∧ (z' : Fin 3 → ℝ) (k' + 2) = 0 ∧ J z = J' z' := by
  obtain ⟨g, hg, hgr⟩ := h.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hglue
  have hc : Continuous fun y => g • dev (J y) :=
    (continuous_const_smul g).comp (h.2.1.1.comp hJ.1)
  have hside : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (g • dev (J y)).re = 0 :=
    fun y hy => h.re_eq_zero_of_glued hne hs hJ hJ' hglue hg y hy
  have hre : (g • dev (J z)).re = 0 := by
    refine re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle (h.2.2.1 (T.side f k))
      ?_ ?_
    · rw [← hg.2.1]
      exact ⟨z, rfl⟩
    · rw [← hgr, e]
      exact ⟨z', rfl⟩
  have hz : (z : Fin 3 → ℝ) (k + 2) = 0 := (hg.re_eq_zero_iff hc hside z).1 hre
  obtain ⟨τ, -, rfl⟩ := exists_eq_sidePoint hz
  have e2 : J (sidePoint k τ) = J' (sidePoint k' (flipParam τ)) :=
    hglue _ _ (sidePoint_add_two k τ) (sidePoint_add_two k' (flipParam τ))
      (faceMap_sidePoint_eq T hne hs τ)
  have e3 : z' = sidePoint k' (flipParam τ) :=
    h.injective_dev_faceLift hJ' (by simp only [← e, e2])
  refine ⟨hz, ?_, ?_⟩
  · rw [e3]
    exact sidePoint_add_two k' (flipParam τ)
  · rw [e3, e2]

/-- **The development of two consecutive pieces of a lifted cut curve.**  Let `dev` have shear
parameters and let `κ` be a continuous lift of a closed curve with a cut structure.  If the
paths `y j` and `y (j + 1)` of two consecutive pieces are injective and the lift does not come
back, at the end of the second piece, to the point where the first piece starts, then the
development `dev ∘ κ` of the lift is injective on the interval `[t j, t (j + 2)]` of the two
pieces: they are developed in two triangles that meet along a common side only.  The lift does
come back when the two pieces form a small circle across one edge. -/
theorem IsShearCoordinates.injOn_dev_lift_of_injOn {lam : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates lam π dev x) {γ : ℝ → S} {m : ℕ}
    {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X} (hκ : Continuous κ)
    (hκγ : ∀ s, π (κ s) = γ s) (j : ℤ) (h1 : Set.InjOn (y j) (Set.Icc (t j) (t (j + 1))))
    (h2 : Set.InjOn (y (j + 1)) (Set.Icc (t (j + 1)) (t (j + 2))))
    (h3 : κ (t j) ≠ κ (t (j + 2))) :
    Set.InjOn (fun s => dev (κ s)) (Set.Icc (t j) (t (j + 2))) := by
  obtain ⟨J, hJ, hJκ, hglue⟩ := exists_faceLift_chain h.1.2.1 hc hκ hκγ
  have e2 : j + 2 = j + 1 + 1 := by ring
  rw [e2] at h2 h3 ⊢
  have hlt : ∀ i, t i < t (i + 1) := fun i => hc.strictMono (lt_add_one i)
  have hl : ∀ i, t i ∈ Set.Icc (t i) (t (i + 1)) := fun i => ⟨le_rfl, (hlt i).le⟩
  have hr : ∀ i, t (i + 1) ∈ Set.Icc (t i) (t (i + 1)) := fun i => ⟨(hlt i).le, le_rfl⟩
  -- two times of one piece at which the lift takes the same value
  have same : ∀ i : ℤ, Set.InjOn (y i) (Set.Icc (t i) (t (i + 1))) →
      ∀ s ∈ Set.Icc (t i) (t (i + 1)), ∀ s' ∈ Set.Icc (t i) (t (i + 1)),
      dev (κ s) = dev (κ s') → s = s' := by
    intro i hi s hs s' hs' e
    have hm := (hc.lift i s hs).1
    have hm' := (hc.lift i s' hs').1
    rw [← hJκ i s hs hm, ← hJκ i s' hs' hm'] at e
    exact hi hs hs' (congrArg Subtype.val (h.injective_dev_faceLift (hJ i) e))
  -- a time of a piece at which the path is on a side is an end of the piece
  have ends : ∀ (i : ℤ) (k : Fin 3), ∀ s ∈ Set.Icc (t i) (t (i + 1)), y i s k = 0 →
      s = t i ∨ s = t (i + 1) := by
    intro i k s hs hk
    by_contra hcon
    push Not at hcon
    exact (hc.pos_of_mem_Ioo i s ⟨lt_of_le_of_ne hs.1 (Ne.symm hcon.1),
      lt_of_le_of_ne hs.2 hcon.2⟩ k).ne' hk
  -- a time of the first piece and a time of the second
  have cross : ∀ s ∈ Set.Icc (t j) (t (j + 1)), ∀ s' ∈ Set.Icc (t (j + 1)) (t (j + 1 + 1)),
      dev (κ s) = dev (κ s') → s = s' := by
    intro s hs s' hs' e
    have hm := (hc.lift j s hs).1
    have hm' := (hc.lift (j + 1) s' hs').1
    have e' : dev (J j ⟨y j s, hm⟩) = dev (J (j + 1) ⟨y (j + 1) s', hm'⟩) := by
      rw [hJκ j s hs hm, hJκ (j + 1) s' hs' hm']
      exact e
    obtain ⟨hz, hz', hJJ⟩ := h.eq_of_dev_eq_of_adjacent (hc.side_ne j) (hc.side_eq j) (hJ j)
      (hJ (j + 1)) (hglue j) e'
    rw [hJκ j s hs hm, hJκ (j + 1) s' hs' hm'] at hJJ
    rcases ends j _ s hs hz with rfl | rfl <;> rcases ends (j + 1) _ s' hs' hz' with rfl | rfl
    · exact absurd (same j h1 _ (hl j) _ (hr j) (congrArg dev hJJ)) (hlt j).ne
    · exact absurd hJJ h3
    · rfl
    · exact absurd (same (j + 1) h2 _ (hl (j + 1)) _ (hr (j + 1)) (congrArg dev hJJ))
        (hlt (j + 1)).ne
  intro s hs s' hs' e
  rcases le_total s (t (j + 1)) with g1 | g1 <;> rcases le_total s' (t (j + 1)) with g2 | g2
  · exact same j h1 s ⟨hs.1, g1⟩ s' ⟨hs'.1, g2⟩ e
  · exact cross s ⟨hs.1, g1⟩ s' ⟨g2, hs'.2⟩ e
  · exact (cross s' ⟨hs'.1, g2⟩ s ⟨g1, hs.2⟩ e.symm).symm
  · exact same (j + 1) h2 s ⟨g1, hs.2⟩ s' ⟨g2, hs'.2⟩ e

/-- The development of two consecutive pieces of a lifted cut curve, when the curve is
injective on their interval: if the closed curve `γ` is injective on `[t j, t (j + 2)]`, then
so is the development `dev ∘ κ` of its lift `κ`. -/
theorem IsShearCoordinates.injOn_dev_lift {lam : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates lam π dev x) {γ : ℝ → S} {m : ℕ}
    {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X} (hκ : Continuous κ)
    (hκγ : ∀ s, π (κ s) = γ s) (j : ℤ) (hinj : Set.InjOn γ (Set.Icc (t j) (t (j + 2)))) :
    Set.InjOn (fun s => dev (κ s)) (Set.Icc (t j) (t (j + 2))) := by
  have e2 : j + 2 = j + 1 + 1 := by ring
  have h12 : t j < t (j + 1) := hc.strictMono (lt_add_one j)
  have h23 : t (j + 1) < t (j + 2) := hc.strictMono (by omega)
  have hy : ∀ i : ℤ, Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc (t j) (t (j + 2)) →
      Set.InjOn (y i) (Set.Icc (t i) (t (i + 1))) := by
    intro i hi s hs s' hs' e
    obtain ⟨hm, hγ⟩ := hc.lift i s hs
    obtain ⟨hm', hγ'⟩ := hc.lift i s' hs'
    refine hinj (hi hs) (hi hs') ?_
    rw [← hγ, ← hγ']
    exact IdealTriangulation.faceMap_congr lam (f i) e hm hm'
  refine h.injOn_dev_lift_of_injOn hc hκ hκγ j
    (hy j (Set.Icc_subset_Icc le_rfl h23.le)) ?_ ?_
  · have := hy (j + 1) (by rw [← e2]; exact Set.Icc_subset_Icc h12.le le_rfl)
    rwa [← e2] at this
  · intro e
    have e' : γ (t j) = γ (t (j + 2)) := by rw [← hκγ, ← hκγ, e]
    exact (h12.trans h23).ne (hinj ⟨le_rfl, (h12.trans h23).le⟩ ⟨(h12.trans h23).le, le_rfl⟩ e')

end Teichmuller
