/-
Flips of the triangulations of two ideal octahedra.
-/
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Subordinate
import Canon.Lemmas.Links3.ThreeDIndex.CellTriangulation
import Canon.Lemmas.Links3.ThreeDIndex.IdealOctahedron

/-!
# Flips of the triangulations of two octahedra

The canonical decomposition of a hyperbolic manifold made of two regular ideal octahedra has two
polyhedra.  Each of them has triangulations around its diagonals, and a flip exchanges the diagonal
of one of them.

## Main results

* `Published3.exists_mem_deckMapsAtInfinity`: translates of a polyhedron.
* `Published3.exists_isFlip_octahedra`: the two octahedra.
-/

noncomputable section

open Set Function Matrix
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open FurtherTheory.OctahedralKnot
open scoped Manifold OnePoint

namespace Published3

/-- Translates of a polyhedron are translates of each other. -/
theorem exists_mem_deckMapsAtInfinity {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {f f' : OnePoint ℂ → OnePoint ℂ} (hf : f ∈ deckMapsAtInfinity S)
    (hf' : f' ∈ deckMapsAtInfinity S) (R : Set (OnePoint ℂ)) :
    ∃ h ∈ deckMapsAtInfinity S, h '' (f '' R) = f' '' R := by
  obtain ⟨γ, hγ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
  obtain ⟨δ, hδ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf'
  refine ⟨_, (mem_deckMapsAtInfinity_iff S).2 ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), rfl⟩, ?_⟩
  rw [image_image]
  refine image_congr fun p _ => ?_
  rw [← sphereMap_mul, inv_mul_cancel_right]

/-- Two choices of triangulations agree on a translate of a polyhedron if and only if they agree on
the polyhedron. -/
theorem IsCellTriangulation.image_eq_iff {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {τ τ' : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ))} (hτ : IsCellTriangulation S g τ)
    (hτ' : IsCellTriangulation S g τ') {P : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P)
    {f : OnePoint ℂ → OnePoint ℂ} (hf : f ∈ deckMapsAtInfinity S) :
    τ' (f '' P) = τ (f '' P) ↔ τ' P = τ P := by
  obtain ⟨γ, -, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
  have hinj : Injective (sphereMap γ) :=
    LeftInverse.injective (g := sphereMap γ⁻¹) (sphereMap_inv_apply γ)
  rw [(hτ P hP).2 _ hf, (hτ' P hP).2 _ hf, hinj.image_injective.image_injective.eq_iff]

/-- The triangulations of two polyhedra that are not translates of each other can be prescribed. -/
theorem exists_isCellTriangulation_eq {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {P Q : Set (OnePoint ℂ)}
    (hP : S.IsCanonicalCell g P) (hQ : S.IsCanonicalCell g Q)
    (hPQ : ∀ f ∈ deckMapsAtInfinity S, f '' P ≠ Q) {T U : Set (Set (OnePoint ℂ))}
    (hT : IsRegularIdealTriangulation P T) (hU : IsRegularIdealTriangulation Q U) :
    ∃ τ, IsCellTriangulation S g τ ∧ τ P = T ∧ τ Q = U := by
  have hid : id ∈ deckMapsAtInfinity S :=
    (mem_deckMapsAtInfinity_iff S).2 ⟨1, one_mem _, (funext sphereMap_one).symm⟩
  obtain ⟨τ₀, h₀⟩ := exists_isCellTriangulation S g
  obtain ⟨τ₁, h₁, e₁, -⟩ := h₀.exists_update hP hT
  obtain ⟨τ, h, e, o⟩ := h₁.exists_update hQ hU
  refine ⟨τ, h, (o P hP fun f hf ef => ?_).trans e₁, e⟩
  obtain ⟨f', hf', e'⟩ := exists_mem_deckMapsAtInfinity hf hid Q
  exact hPQ f' hf' (by rw [← ef, e', image_id])

/-- A polyhedron of a manifold with a cusp has a translate other than itself. -/
theorem exists_image_ne {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsEqualVolumeSystem g) (i : Fin k)
    {P : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P) :
    ∃ f ∈ deckMapsAtInfinity S, f '' P ≠ P := by
  obtain ⟨⟨B, hB, -⟩, -⟩ := hg
  refine ⟨_, (mem_deckMapsAtInfinity_iff S).2 ⟨_, (B.meridian i).2, rfl⟩, fun e => ?_⟩
  obtain ⟨a, b, hab, ha, -⟩ := hB i
  have h1 := ha (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  rw [hP.eq_one (B.meridian i).2 e, IsometryEquiv.coe_one, id] at h1
  exact hab.ne_zero 0 (by simpa [UpperHalfSpace.shift] using
    (congrArg UpperHalfSpace.z (MulAction.injective (g i) h1)).symm)

end Published3

namespace Published3.TwoOctahedra

/-- An isometry moves the points at infinity as it moves their null vectors. -/
theorem sphereMap_idealPoint {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hγ : γ ∈ orientationPreserving) {v : Fin 4 → ℝ} (h : minkowskiPairing v v = 0)
    (h0 : 0 < v 0) : sphereMap γ (idealPoint v) = idealPoint (linearOf γ v) := by
  obtain ⟨A, rfl⟩ := hγ
  obtain ⟨κ, hκ, e⟩ := exists_eq_smul_nullVector h h0
  obtain ⟨μ, hμ, e'⟩ := exists_smul_nullVector A (idealPoint v)
  rw [sphereMap_moebius]
  refine (idealPoint_eq_of_smul (mul_pos hκ hμ) ?_).symm
  rw [linearOf_moebius]
  conv_lhs => rw [e]
  rw [map_smul, e', smul_smul]

variable {F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2}
  {G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {S₀ : CompleteStructure (InteriorSpace triangulation)}
  {γ δ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

variable (hO : IsOctahedralPlacement F G S₀)
include hO

/-- The octahedra are ideal octahedra. -/
theorem isFrame (hγ : γ ∈ S₀.Γ) (l : Bool) :
    IdealOctahedron.IsFrame (linearOf γ ∘ₗ frame F G (l, 0)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun n => (hO.corner_null hγ l n).1,
    fun n => (hO.corner_null hγ l n).2⟩
  have h : ∀ y, minkowskiPairing x y = 0 := fun y => by
    have := minkowskiPairing_linearOf γ (frame F G (l, 0) x) (frame F G (l, 0) y)
    rw [← LinearMap.comp_apply, hx, minkowskiPairing_frame hO.pairing_vec] at this
    simpa [minkowskiPairing] using this.symm
  funext i
  have := h (Pi.single i 1)
  fin_cases i <;> simpa [minkowskiPairing] using this

/-- The translates of an octahedron. -/
theorem image_cornerSet (hγ : γ ∈ S₀.Γ) (hδ : δ ∈ S₀.Γ) (l : Bool) :
    sphereMap γ '' cornerSet F G δ l = cornerSet F G (γ * δ) l := by
  rw [cornerSet, ← range_comp, cornerSet]
  congr 1
  funext n
  obtain ⟨h, h0⟩ := hO.corner_null hδ l n
  rw [Function.comp_apply, sphereMap_idealPoint (hO.group_le hγ) h h0, corner, corner, linearOf_mul,
    LinearMap.comp_apply]

variable [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)]
  {S : CompleteStructure ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))}
  (hproj : ∀ p, (S.proj p : GluedSpace pairing glueMap fun _ _ => True) = (S₀.proj p).1)
  (hΓ : S.Γ = S₀.Γ)
include hproj hΓ

/-- The octahedra of the two layers are not translates of each other. -/
theorem layer_eq (hγ : γ ∈ S₀.Γ) (hδ : δ ∈ S₀.Γ) {l l' : Bool}
    (h : cornerSet F G γ l = cornerSet F G δ l') : l = l' := by
  choose deck hdeck using fun L : triangulation.Lift S =>
    (existsUnique_deckMap (F := F) hO.isPlacement hproj L).exists
  obtain ⟨L, hL, hLv⟩ := exists_octLift hO hproj hΓ hdeck hγ l 0
  have := (placed_eq_of_subset hO hproj hΓ hdeck hδ (l := l') (L := L) (by
    rintro _ ⟨a, rfl⟩
    rw [← h]
    exact ⟨label (l, 0) a, by rw [vertexPoint, hLv]⟩)).1
  rwa [hL] at this

/-- The four tetrahedra of the manifold in an octahedron are those around one diagonal. -/
theorem isRegular_zero (hγ : γ ∈ S₀.Γ) (l : Bool) : IsRegularIdealTriangulation (cornerSet F G γ l)
    (IdealOctahedron.aroundDiagonal (linearOf γ ∘ₗ frame F G (l, 0)) 0) := by
  choose deck hdeck using fun L : triangulation.Lift S =>
    (existsUnique_deckMap (F := F) hO.isPlacement hproj L).exists
  have hlabel : ∀ l, Finset.univ.image (fun k => Finset.univ.image (label (l, k))) =
      IdealOctahedron.tetrahedra 0 := by decide +kernel
  have key : ∀ (L : triangulation.Lift S) (k : Fin 4),
      (∀ a, placed F G (deck L) L.tet a = corner F G γ l (label (l, k) a)) →
      IdealOctahedron.vertex (linearOf γ ∘ₗ frame F G (l, 0)) '' Finset.univ.image (label (l, k)) =
        range (vertexPoint F G deck L) := fun L k h => by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
    exact congrArg range (funext fun a => congrArg idealPoint (h a).symm)
  rw [IsRegularIdealTriangulation, IdealOctahedron.aroundDiagonal, ← hlabel l]
  convert (isTriangulatedCell_cornerSet hO hproj hΓ hdeck hγ l).1 using 1
  ext R
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hσ)
    obtain ⟨L, hL, hLv⟩ := exists_octLift hO hproj hΓ hdeck hγ l k
    exact ⟨L, (isSolidIn_iff hO hproj hΓ hdeck hγ).2
      ⟨by rw [hL], fun a => (hLv a).trans (by rw [hL])⟩, congrArg _ (key L k hLv)⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨h1, h2⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ).1 hL
    exact ⟨_, ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ L.tet.2)), rfl⟩,
      congrArg _ (key L _ fun a => (h2 a).trans (by rw [← h1]))⟩

end Published3.TwoOctahedra

namespace Published3

open TwoOctahedra

/-- **Two ideal octahedra**: a hyperbolic manifold of finite volume whose canonical decomposition has
two polyhedra that are not translates of each other, with two regular ideal triangulations each that
differ by a flip. -/
theorem exists_isFlip_octahedra :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True))
      (S : CompleteStructure ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True)))
      (g : Fin 1 → Matrix.SpecialLinearGroup (Fin 2) ℂ) (P : Bool → Set (OnePoint ℂ))
      (T T' : Bool → Set (Set (OnePoint ℂ))),
      S.volume < ⊤ ∧ S.IsEqualVolumeSystem g ∧
        (∀ f ∈ deckMapsAtInfinity S, f '' P false ≠ P true) ∧
        ∀ l, S.IsCanonicalCell g (P l) ∧ IsRegularIdealTriangulation (P l) (T l) ∧
          IsRegularIdealTriangulation (P l) (T' l) ∧ T l ≠ T' l ∧
          ∃ Z Z', PointConfiguration.IsFlip kleinPoint Z Z' (T l) (T' l) := by
  obtain ⟨F, S₀, G, hvol, hD, hp⟩ := exists_development
  obtain ⟨_, hint⟩ := exists_chartedSpace isOrientedIdeal.1 hD isOrientedIdeal
    (triangulation.cuspAt (false, 0) 0)
  obtain ⟨S', hΓ, hvol', hproj⟩ := exists_conjugate_structure S₀ reflection
  obtain ⟨g, hg⟩ := exists_cuspCoordinate_reflected hD
  set S := S'.transport (Homeomorph.setCongr hint)
  have hO := isOctahedralPlacement_reflected hD hp hΓ hproj
  have hsys : S.IsEqualVolumeSystem fun _ : Fin 1 => g :=
    isEqualVolumeSystem_transport (isEqualVolumeSystem_reflected hD hp hΓ hg) _
  have hcell := isCanonicalCell_iff (S := S) hO rfl (hg.trans (by
    rw [cuspVector, map_smul, placed, linearOf_one, LinearMap.id_apply, linearOf_mul,
      LinearMap.comp_apply])) hsys
  have h1 : (1 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ S'.Γ := one_mem _
  have hc := fun l => (hcell _).2 ⟨1, h1, l, rfl⟩
  have hF := fun l => isFrame hO h1 l
  have h0 := fun l => isRegular_zero hO (S := S) (fun _ => rfl) rfl h1 l
  have h0' := fun l => (hF l).isRegular_succ (h0 l)
  refine ⟨inferInstance, S, fun _ => g, _, _, _, lt_of_eq_of_lt hvol' hvol, hsys, fun f hf e => ?_,
    fun l => ⟨hc l, h0 l, h0' l, (hF l).aroundDiagonal_ne, _, _, (hF l).isFlip⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
  rw [image_cornerSet hO hγ h1] at e
  exact Bool.false_ne_true (layer_eq hO (S := S) (fun _ => rfl) rfl (mul_mem hγ h1) h1 e)

end Published3

end
