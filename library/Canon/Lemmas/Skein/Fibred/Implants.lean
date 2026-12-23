/-
Several maps of space implanted at once through fibre charts.
-/
import Canon.Lemmas.Skein.Fibred.AmbientPush

/-!
# Several implanted maps

A map of `ℝ³` which is the identity outside a compact set `K` is implanted into a three-manifold
through a fibre chart (`Skein.Fibred.implant`).  This file implants several such maps at once,
through fibre charts under which the images of `K` are pairwise disjoint: a point of the image
of `K` under the chart `ψ w` is moved by the implant of the `w`-th map, and the points outside
all these images are fixed.  The result is again smooth in the point and in a parameter
together.

## Main definitions

* `Skein.Fibred.implants ψ K Φ`: the maps `Φ w` of `ℝ³`, implanted through the maps `ψ w`.

## Main results

* `Skein.Fibred.implants_of_forall_notMem`, `Skein.Fibred.implants_eq_implant`: the values of
  the implanted maps.
* `Skein.Fibred.contMDiff_implants`: finitely many smooth families of implanted maps form a
  smooth family of maps of the manifold.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {W : Type*}
  {e : W → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : W → EuclideanSpace ℝ (Fin 3) → M} {K : Set (EuclideanSpace ℝ (Fin 3))}

open Classical in
/-- The maps `Φ w` of `ℝ³` implanted into `M` through the maps `ψ w`, each on the image of the
set `K`: a point of `ψ w '' K` is mapped by the implant of `Φ w` through `ψ w`, and the points
outside all these images are fixed. -/
def implants (ψ : W → EuclideanSpace ℝ (Fin 3) → M) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : W → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : M) : M :=
  if hx : ∃ w, x ∈ ψ w '' K then implant (ψ hx.choose) (Φ hx.choose) x else x

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The implanted maps fix the points outside the images of `K`. -/
theorem implants_of_forall_notMem
    {Φ : W → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : M}
    (hx : ∀ w, x ∉ ψ w '' K) : implants ψ K Φ x = x := by
  unfold implants
  rw [dif_neg]
  rintro ⟨w, hw⟩
  exact hx w hw

/-- At a point outside the images of `K` under all charts but one, the implanted maps are the
implant through that chart. -/
theorem implants_eq_implant (hψ : ∀ w, IsFibreChart o p (e w) (ψ w))
    {Φ : W → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ w q, q ∉ K → Φ w q = q) (w : W) {x : M} (hx : ∀ w', w' ≠ w → x ∉ ψ w' '' K) :
    implants ψ K Φ x = implant (ψ w) (Φ w) x := by
  by_cases hx' : ∃ w', x ∈ ψ w' '' K
  · have hw : hx'.choose = w := by
      by_contra hne
      exact hx _ hne hx'.choose_spec
    unfold implants
    rw [dif_pos hx']
    rw [hw]
  · rw [implants_of_forall_notMem fun w' hw' => hx' ⟨w', hw'⟩,
      (hψ w).implant_of_notMem (hΦ w) fun hw' => hx' ⟨w, hw'⟩]

/-- **Smooth families of several implanted maps.**  Finitely many smooth families of maps of
`ℝ³` which are the identity outside a compact set `K`, implanted through fibre charts under
which the images of `K` are pairwise disjoint, form a smooth family of maps of `M`. -/
theorem contMDiff_implants [T2Space M] [Finite W] (hψ : ∀ w, IsFibreChart o p (e w) (ψ w))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : W → P → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ w, ContDiff ℝ ∞ fun z : P × EuclideanSpace ℝ (Fin 3) => Φ w z.1 z.2)
    (hK : IsCompact K) (hsupp : ∀ w a q, q ∉ K → Φ w a q = q)
    (hdis : ∀ w w', w ≠ w' → Disjoint (ψ w '' K) (ψ w' '' K)) :
    ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun z : P × M => implants ψ K (fun w => Φ w z.1) z.2 := by
  have hcl : ∀ w, IsClosed (ψ w '' K) := fun w =>
    (hK.image (hψ w).contMDiff.continuous).isClosed
  intro z
  by_cases hz : ∃ w, z.2 ∈ ψ w '' K
  · -- near a point of the image of `K` under one chart, only that chart matters
    obtain ⟨w₀, hw₀⟩ := hz
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) I ∞
        (fun z' : P × M => implant (ψ w₀) (Φ w₀ z'.1) z'.2) z :=
      (hψ w₀).contMDiff_implant (hΦ w₀) hK (hsupp w₀) z
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen (⋂ w', ⋂ (_ : w' ≠ w₀), {z' : P × M | z'.2 ∉ ψ w' '' K}) :=
      isOpen_iInter_of_finite fun w' => isOpen_iInter_of_finite fun _ =>
        (hcl w').isOpen_compl.preimage continuous_snd
    have hmem : z ∈ ⋂ w', ⋂ (_ : w' ≠ w₀), {z' : P × M | z'.2 ∉ ψ w' '' K} := by
      simp only [mem_iInter, mem_ofPred_eq]
      exact fun w' hw' hz' => Set.disjoint_left.1 (hdis w' w₀ hw') hz' hw₀
    filter_upwards [hopen.mem_nhds hmem] with z' hz'
    simp only [mem_iInter, mem_ofPred_eq] at hz'
    exact implants_eq_implant hψ (fun w q hq => hsupp w z'.1 q hq) w₀ hz'
  · -- near a point outside all images nothing moves
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) I ∞ (fun z' : P × M => z'.2) z := contMDiffAt_snd
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen (⋂ w, {z' : P × M | z'.2 ∉ ψ w '' K}) :=
      isOpen_iInter_of_finite fun w => (hcl w).isOpen_compl.preimage continuous_snd
    have hmem : z ∈ ⋂ w, {z' : P × M | z'.2 ∉ ψ w '' K} := by
      simp only [mem_iInter, mem_ofPred_eq]
      exact fun w hw => hz ⟨w, hw⟩
    filter_upwards [hopen.mem_nhds hmem] with z' hz'
    simp only [mem_iInter, mem_ofPred_eq] at hz'
    exact implants_of_forall_notMem hz'

end Skein.Fibred
