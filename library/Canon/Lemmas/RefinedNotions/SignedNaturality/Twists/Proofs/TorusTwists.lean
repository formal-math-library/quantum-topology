/-
Twists of the torus off a thin pair of circles act trivially in a theory of surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.TorusTwists

/-!
# Twists of the torus

A torus takes the place of a disc of a surface. Two families of circles off the disc get one more
circle each: the lower circle of the torus and a thin circle over it. A diffeomorphism of the torus
that is the identity near the disc and near these two circles, for example a twist along them, acts
on the objects of a theory of surfaces as the identifications: it fixes the circles of one vertex,
and over a short neck the two paths are joined by positive ones.

## Main result

* `RefinedNotions.SignedNaturality.SurfaceTheory.carryHom_torusTwist`: twists act as the
  identifications.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab Bruschlinsky
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding vertexIso
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.SurfaceTheory

variable {C : Type u} [Category.{v} C] {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] (T : SurfaceTheory f C)
  {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {m : Fin E.k} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)
  (hflat : ∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z)

include hflat in
/-- **Twists of the torus off a thin pair of circles** act as the identifications. -/
theorem carryHom_torusTwist (hk : E.k = 1)
    {Φ : (N.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (N.model hc).Surface}
    {κ : H1 (N.model hc).Surface} (M : IsSystemMap Φ m κ S' Q' a₀' b₀' m κ S' Q' a₀' b₀')
    (hΦ : Φ = extendTorusDiffeomorph hφ hc.target) {a : Fin 3 → CircleFamily E}
    (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i)) {Δ : MultiAnalyticData H.multi}
    (hΔ : N.IsQuietSet Δ.nearDiagonal) {S : Set (H.multi.Generator 0 1)}
    (hS : FlavourLevels.IsClassClosed (H.multi.pair 0 1 (by decide)) S) {B : ℕ}
    (hB : HasLowDomainBound (H.multi.pair 0 1 (by decide)) S B)
    (hset : Q' .minus ![N.addCircle hc (a 0) torusLower,
      N.addCircle hc (a 1) (thinLower (1 / 8))] {0} {1})
    (hl : AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc (a 0) torusLower))
    (hu : AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc (a 1) (thinLower (1 / 8))))
    (hmem : ∀ x ∈ torus (range ∘ N.addCircle hc (a 0) torusLower) ∩
        torus (range ∘ N.addCircle hc (a 1) (thinLower (1 / 8))),
      x ∈ S' (N.addCircle hc (a 0) torusLower) (N.addCircle hc (a 1) (thinLower (1 / 8))) ↔
        ∃ y ∈ S, ∃ e, x = gluePoint (oldMap c) (y.1, newMap c e))
    (v v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') :
    T.carryHom M hQ' hR' hQ' hR' v v' =
      ((T.on (N.model hc) m κ).vertexIso hQ' hR' v v').hom := by
  have h0 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨R, q, hq, J, hJ, hpos, hI⟩ := exists_isPositivePath_thinMarks Δ hS h0 le_rfl
  let N' : MultiPlace H.multi := ⟨N.coord, N.target, disjoint_left.2 fun x hx hx' => by
    rcases hx' with hx' | hx'
    · obtain ⟨i, j, t, rfl⟩ := mem_iUnion₂.1 hx'
      exact ha i j t hx
    · exact disjoint_left.1 N.disjoint hx (.inr hx')⟩
  have hs := hQ'.isSided hset
  have hd := hs.choose.isDiagramFamily
  have hx := hs.choose.crosses 0 1 (by decide)
  obtain ⟨h₁, h₂⟩ := hs.isStrong (i := 0) (j := 1) rfl rfl (ha := hd 0) (hb := hd 1) (hx := hx)
  subst hΦ
  -- the curve of positive paths
  have key : ∀ G : Set (N'.thinModel hc (thinCircles h0 le_rfl hq)).Generator,
      G = N'.thinGenerators hc (thinCircles h0 le_rfl hq) S →
      FlavourLevels.IsClassClosed (N'.thinModel hc (thinCircles h0 le_rfl hq)) G →
      ∃ (Y : MarkedSurface (ModelSurface c))
        (A : AnalyticData (N'.thinModel hc (thinCircles h0 le_rfl hq)))
        (Q : EndomorphismPath 𝓘(ℝ, Fin (E.d + 1) → ℂ) (SymmetricProductSpace Y.Carrier (E.d + 1)))
        (k₀ : _) (k₁ : _) (k₂ : _) (k₃ : _),
          PositiveDatum.IsJoined (D := N'.thinModel hc (thinCircles h0 le_rfl hq)) (S := G)
            ⟨Y, A, Q, k₀, k₁⟩ ⟨markedThrough (torusMarking (D := H.multi.pair 0 1 (by decide))
              hc.target hφ) Y, A, Q, k₂, k₃⟩ := by
    rintro _ rfl h
    exact N'.exists_isJoined_model h0 le_rfl hq hφ hk hΔ hJ hpos hB hI hflat hc h
  obtain ⟨Y, A, Q, k₀, k₁, k₂, k₃, hj⟩ := key {x | x.1 ∈ S' (N.addCircle hc (a 0) torusLower)
    (N.addCircle hc (a 1) (thinLower (1 / 8)))} (Set.ext fun x => hmem x.1 x.2) h₁
  have hfix : ∀ (i : Fin 3) (_ : i ≠ 2) (k : Fin (E.d + 1)) (t : Circle),
      extendTorusDiffeomorph hφ hc.target (N.addCircle hc (a i) (thinTriple (1 / 8) i) k t) =
        N.addCircle hc (a i) (thinTriple (1 / 8) i) k t := fun i hi k t =>
    N'.extendTorusDiffeomorph_curve h0 le_rfl hq hφ hc hflat hi k t
  have hw : ∀ j, extendTorusDiffeomorph hφ hc.target ((N.model hc).w j) = (N.model hc).w j :=
    fun j => by
      refine extendTorusDiffeomorph_oldMap hφ hc.target ?_
      rw [oldMap_source]
      exact notMem_small_disc c fun h =>
        disjoint_left.1 (disjoint_source_of_shrunk hc N.disjoint) h (.inr ⟨j, rfl⟩)
  obtain ⟨r, q', h, e⟩ := T.exists_carry_eq_transport (P := N.model hc) (m := m) (κ := κ)
    (torusMarking (D := H.multi.pair 0 1 (by decide)) hc.target hφ).isOrientationPreservingOn hw
    (hfix 0 (by decide)) (hfix 1 (by decide)) hj hk h₁ h₂
  -- the two vertices that the twist carries to each other
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' :=
    ⟨_, _, hd 0, hd 1, hx, hl, hu, hQ'.of_minus hset, _, q'⟩
  let u' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := { u with surface := Y, path := r }
  have hu' : ((T.on (N.model hc) m κ).vertexIso hQ' hR' u u').hom = T.carryVertex M.agreeOn h :=
    (((T.on (N.model hc) m κ).isEdgeRelation_vertexIso hQ' hR').transport u r (hk := hk) (hS := h₁)
      (hord := h₂) hset).trans (e _).symm
  rw [T.carryHom_eq M hQ' hR' hQ' hR' v v' (u := u) (x := u') h, ← hu',
    (T.on (N.model hc) m κ).vertexIso_comp, (T.on (N.model hc) m κ).vertexIso_comp]

end RefinedNotions.SignedNaturality.SurfaceTheory
