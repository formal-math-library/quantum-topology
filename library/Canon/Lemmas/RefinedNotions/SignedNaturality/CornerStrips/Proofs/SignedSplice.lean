/-
Triangles followed by strips count the triangles with the other path at the top vertex, with signs.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.QuadrupleSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.Proofs.Generic
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.Proofs.NearSplice
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.WeightedNecks.Proofs.LevelSums
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleSplice

/-!
# Triangles followed by strips, with signs

A family over the triangle followed, after a long neck at its top vertex, by a family over the strip
has the end of the strip as path at this vertex.  Up to each bound on the multiplicity its rigid
triangles are the pairs of a triangle and a strip, and their signs are the products, also when they
are twisted by a character of classes.  So the signed counts of a regular family, convolved with the
signed counts of a regular joining, are those of another regular family.

## Main results

* `RefinedNotions.eventually_triangleWeightCount_insertTop`: the signed numbers of triangles with a
  long neck.
* `RefinedNotions.exists_isRegularFamily_splice`: the convolution with the strips.
-/

open Set Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (convolve IsClassClosed)
open FloerTheory.TriangleLevels (triangleWeightCount)
open FloerAnalysis.DiscLevels (weightCount)
open FloerAnalysis.Orientation (IsSignSystem)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs
open RefinedNotions.SignedNaturality (ClassCharacter)
open FurtherProofs.FloerNaturality (exists_neckInputs hasPositiveIndexOn_of_isLowRegular
  holdsForGenericTriangleFamily_isRegularFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
  {J J' : Fin N → Fin N → D.PathOn} {Pab Pbc Pac Pab' Pbc' Pac' : Set D.PathOn}
  {oab : CoherentOrientation Pab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation Pbc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation Pac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {oab' : CoherentOrientation Pab' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc' : CoherentOrientation Pbc' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac' : CoherentOrientation Pac' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {G G' : Set (D.Generator i j)} {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin D.k}
  {τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) {K | IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G}
  {τ' : TriangleOrientation oab' obc' oac' (J' i j) (J' j l) (J' i l) {K | IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G'}
  {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  {R : FramedTriple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l))}
  (hs : IsSignSystem s) (hins : IsNormalised s) (hsgn : IsTriangleSignSystem s sgn)
  (hR : R.ExtendsLocally)
  (hτ : ∀ ⦃x : D.Generator i j⦄ ⦃y : D.Generator j l⦄ ⦃v : D.Generator i l⦄
    (ψ : D.TriClass x y v) K r b, τ.sign ψ K r b = triangleOrientationSign sgn R x.1 y v K r b)
  (hτ' : ∀ ⦃x : D.Generator i j⦄ ⦃y : D.Generator j l⦄ ⦃v : D.Generator i l⦄
    (ψ : D.TriClass x y v) K r b, τ'.sign ψ K r b = triangleOrientationSign sgn R x.1 y v K r b)
  (eij : J' i j = J i j) (ejl : J' j l = J j l) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤) (χ : ClassCharacter D.Surface D.d)
  {F : D.FamilyOn} {S : ℝ → D.PathOn}

include hs hins hsgn hR hτ hτ' eij ejl hij hjl hil hk hp hp'

/-- **The signed numbers of triangles with a long neck.**  Let the systems `τ` and `τ'` have the
absolute signs of the frames `R`.  Up to a bound on the multiplicity the signed numbers of the
triangles with a long neck are the convolution of those of the triangles and those of the strips. -/
theorem eventually_triangleWeightCount_insertTop {T₀ T' : ℝ} {M : ℕ}
    (H : Δ.NeckInputs p (J i j) (J j l) (J i l) (J' i l) F T₀ S T' G₁ G₂ G₃ M) {b : ℤ}
    (hM : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ≤ b, IsTriangleMultiplicity (D.w m) ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) :
    ∀ᶠ T in atTop, ∀ (x : G₁) (y : G₂) (v : G₃), ∀ n ≤ b,
      triangleWeightCount (K := insertTop T F fun s t => S t s)
          (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 *
            τ'.triangleSign (insertTop T F fun s t => S t s) t.1.1 t.2.1)
          (D.w m) x.1 y.1 v.1 n =
        convolve (fun (x : G₁) (v : G₃) => triangleWeightCount (K := F)
            (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 *
              τ.triangleSign F t.1.1 t.2.1) (D.w m) x.1 y.1 v.1)
          (fun v' v : G₃ => weightCount (fun _ _ t => t.1.1)
            (fun v' v (t : MultiStrips S v' v) => χ.disc t.1.1 *
              memberSign (orientationOfSigns hs hins hR.2.2 fun _ h => h) S t.1.1 t.2.1)
            (D.w m) v'.1 v.1) x v n := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hw : D.w m ∉ ⋃ c, familySet D.curve c := Δ.marked_finite_and_off.2 _ (Δ.w_mem m)
  have hL := Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have htame : ∀ {P T K}, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) P T K → _ :=
    isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (hsm i) (hsm j) (hsm l)
  have hev := (eventually_gt_atTop T₀).mp ((eventually_gt_atTop T').mono fun T h' h =>
    htame (H.family.insertTop hL H.one_le h h'))
  have hI := isTamedPath_complexPath (D.pair i l hil)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hlaw := hasJoiningLaw_insertTop hs hins hsgn (fun _ h => h) hI hR
    (o := τ.toTriangleDeterminantOrientation) hτ (htame H.family)
    (Degeneration.isStraightJoining_of_family (Δ.pairData i l hil) H.joining
      H.path_strip).toIsTamedJoining hev (zero_le_one.trans H.one_le) H.family.2.2.2.2
    (fun t ht => H.joining.eq_bot t ht.le) (J i j) (J j l) (J i l)
  have hττ' : τ'.toTriangleDeterminantOrientation = τ.toTriangleDeterminantOrientation := by
    have : τ'.sign = τ.sign := by
      funext x y v ψ K r b
      exact (hτ' ψ K r b).trans (hτ ψ K r b).symm
    simp only [TriangleOrientation.toTriangleDeterminantOrientation, this]
  refine eventually_triangleWeightCount_eq H hij hjl hil hw m hp hp' hM he
    fun x hx y hy v' hv' v hv t u ht _ => ?_
  obtain ⟨δ, hδ, h⟩ := exists_sign_near_splice H hij hjl hil hp hp' he τ τ' eij ejl hττ' hlaw hI
    (htame H.family) hev hx hy hv' hv t.1.2 ht u.1.2 t.2.2 u.2.2
  refine ⟨δ, hδ, h.mono fun T h => ?_⟩
  rintro ⟨⟨_, _⟩, a, ha⟩ rfl hs
  rw [χ.triangle_third (x := x) (y := y) (v := v) (v' := v'), h a ha hs, Units.val_mul,
    mul_mul_mul_comm]

/-- **Triangles followed by strips, with signs.**  Let the systems `τ` and `τ'` have the absolute
signs of the frames `R`.  Up to each bound on the multiplicity the signed counts of the triangles of
a regular family with the path `J i l` at the top vertex, convolved with those of a joining of this
path to `J' i l` that is regular in low index, are those of a regular family with the path `J' i l`.
-/
theorem exists_isRegularFamily_splice (hF : Δ.IsRegularFamily p J i j l F)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    {T : ℝ} (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S (J i l) (J' i l) T)
    (h₁ : HasPositiveIndexOn D (J i j) G₁) (h₂ : HasPositiveIndexOn D (J j l) G₂)
    (h₃ : IsClassClosed (D.pair i l hil) G₃)
    (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v) (b : ℕ) :
    ∃ K, Δ.IsRegularFamily p J' i j l K ∧ ∀ (x : G₁) (y : G₂) (v : G₃), ∀ n ≤ (b : ℤ),
      triangleWeightCount (K := K) (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 *
          τ'.triangleSign K t.1.1 t.2.1) (D.w m) x.1 y.1 v.1 n =
        convolve (fun (x : G₁) (v : G₃) => triangleWeightCount (K := F)
            (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 *
              τ.triangleSign F t.1.1 t.2.1) (D.w m) x.1 y.1 v.1)
          (fun v' v : G₃ => weightCount (fun _ _ t => t.1.1)
            (fun v' v (t : MultiStrips S v' v) => χ.disc t.1.1 *
              memberSign (orientationOfSigns hs hins hR.2.2 fun _ h => h) S t.1.1 t.2.1)
            (D.w m) v'.1 v.1) x v n := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨T₀, M, H, hM⟩ := exists_neckInputs hk hij hjl hil hp hp' hJij hJjl hF hS h₁ h₂ h₃ hanti
    m b
  obtain ⟨T₁, hT₁, hreg, hTT₀, hTT⟩ := ((eventually_triangleWeightCount_insertTop hs hins hsgn hR hτ
    hτ' eij ejl hij hjl hil hk hp hp' χ H hM).and ((H.eventually_isRegularTriangle hij hjl hil m hp
      hp').and ((eventually_gt_atTop T₀).and (eventually_gt_atTop T)))).exists
  obtain ⟨K, hK, hn⟩ := exists_generic_bijOn τ' m hij hjl hil hp hp'
    (J₀ := ![J i j, J j l, J' i l])
    (Fin.forall_fin_succ.2 ⟨hJij, Fin.forall_fin_two.2 ⟨hJjl, hS.isPath_top⟩⟩)
    (by linarith [H.one_le, le_max_right T 0]) (H.family.insertTop
      (Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip) H.one_le hTT₀ hTT)
    H.fst H.snd H.top hreg (Λ := Iic (b : ℤ)) hM (by
      show HoldsForGenericTriangleFamily _ _ _ _ _ _ (J i j) (J j l) (J' i l) _
      rw [← eij, ← ejl]
      exact holdsForGenericTriangleFamily_isRegularFamily hij hjl hil hp hp' (eij ▸ hJij)
        (ejl ▸ hJjl) hS.isPath_top)
  refine ⟨K, hK, fun x y v n hnb => Eq.trans ?_ (hT₁ x y v n hnb)⟩
  exact finsum_rigidTriangles_eq (P := fun ψ => IsTriangleMultiplicity (D.w m) ψ n)
    (s₀ := fun ψ u => χ.triangle (x := x.1) (y := y.1) (v := v.1) ψ *
      τ'.triangleSign (insertTop T₁ F fun s t => S t s) ψ u)
    (s := fun ψ u => χ.triangle (x := x.1) (y := y.1) (v := v.1) ψ * τ'.triangleSign K ψ u)
    fun ψ hψ hψn => (hn x x.2 y y.2 v v.2 ψ hψ ⟨n, hnb, hψn⟩).imp fun _ he =>
      ⟨he.1, fun u hu => congrArg (_ * ·) (he.2 u hu)⟩

end RefinedNotions
