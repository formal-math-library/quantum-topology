/-
Any systems of orientations for the triangles of a sided triple, compared with the absolute ones.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.AbsoluteSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.Proofs.AbsoluteTriangles

/-!
# Systems for the triangles of a sided triple

On a sided triple of a diagram let any orientations of triangles be coherent with orientations of
discs.  If those at the first two corners are the absolute ones times a character, up to signs of
the generators, then so are those at the last corner.  If those at the three corners are so, then
the triangles have their absolute signs times the character, up to signs at the corners.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasCornerLaw`: the degrees.
* `RefinedNotions.SignedNaturality.exists_hasAbsoluteSigns_of_sided`: the discs at the last corner.
* `RefinedNotions.SignedNaturality.exists_triangleSign_eq`: the triangles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs Supplements.TriangleRatio

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {n : ℕ} {D : MultiDiagram n} {Δ : MultiAnalyticData D} {i j l : Fin n}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : Jab ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric)
  (hbc : Jbc ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric)
  (hac : Jac ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric)
  {𝒥ab 𝒥bc : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (hab' : Jab ∈ 𝒥ab) (hbc' : Jbc ∈ 𝒥bc) (hk : D.k = 1)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x'))
  (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
  (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {G : Set (D.Generator i j)} {χ : ClassCharacter D.Surface D.d} {e : ZMod 2}
  {p : D.Generator i j → ℤˣ} {q : D.Generator j l → ℤˣ} {r : D.Generator i l → ℤˣ}

include hil in
/-- **Two systems for the nearly symmetric paths** have a ratio over each class. -/
theorem exists_hasPathRatio {v v' : D.Generator i l} (φ : D.DiscClass v v') :
    ∃ δ : ℤˣ, ∀ J ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric, HasPathRatio (x := v) (y := v') J
      (discOrientation (isSmoothFamily_curve D i) (isSmoothFamily_curve D l) (D.transverse i l hil))
        oac φ δ := by
  obtain ⟨δ, hδ⟩ := exists_pointedSignRatio (D := D.pair i l hil) (A := Δ.pairData i l hil)
    (restrictPaths (discOrientation (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
      (D.transverse i l hil)) fun _ hJ => StatementNotions.isTamedPath_of_mem Δ hil hJ) oac φ
  exact ⟨δ, fun J hJ r b hr hb => hδ J r hJ hr b hb⟩

include hij hjl hil hab hA in
/-- On joined corners the degrees of any orientations of triangles differ from the parities of the
angles by a constant. -/
theorem exists_hasCornerLaw
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G) :
    ∃ e, ∀ x ∈ A, τ.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x
      (endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 + e) := by
  obtain ⟨g, hg⟩ := τ.exists_isTriangleDegree
  have h := isTriangleDegree_triangleOrientation (areCrossing_curve_triple (D := D) hij hjl hil)
    (StatementNotions.isTamedPath_of_mem Δ hij hab) Jbc Jac
  obtain ⟨e, he⟩ := exists_eq_add_of_isTriangleDegree hij hab hA
    (h.restrict fun K => isTamedTriangleFamily_of_mem Δ) hg
  exact ⟨e, fun x hx => he x hx ▸ hg.corner x⟩

include hij hjl hil hab hbc hac hab' hbc' hk hA hB hC

/-- **Orientations of triangles whose first two corners have the absolute signs** times a character,
with degrees that differ by `e` from the parities of the angles: so has the last corner, if it is
one of a triangle of a sided triple. -/
theorem exists_hasAbsoluteSigns_of_sided
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G)
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) oab χ A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l hjl) obc χ B q)
    (he : ∀ x ∈ A, τ.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x
      (endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 + e))
    {x₀ : D.Generator i j} (hx₀ : x₀ ∈ A) {y₀ : D.Generator j l} (hy₀ : y₀ ∈ B)
    {v₀ : D.Generator i l} (hv₀ : v₀ ∈ C) (ψ₀ : D.TriClass x₀ y₀ v₀)
    (h𝒦 : (families Δ i j l Jab Jbc Jac).Nonempty) : ∃ r : D.Generator i l → ℤˣ,
      HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l) (D.transverse i l hil)
        oac χ C r := by
  have h := areCrossing_curve_triple (D := D) hij hjl hil
  have hJ := StatementNotions.isTamedPath_of_mem Δ hij hab
  have ho := (isTriangleDegree_triangleOrientation h hJ Jbc Jac).restrict
    (𝒦' := families Δ i j l Jab Jbc Jac) fun K => isTamedTriangleFamily_of_mem Δ
  obtain ⟨r, hr⟩ := exists_isClassRatio_of_sided hij hjl hil hab hbc hac hJ
    (StatementNotions.isTamedPath_of_mem Δ hjl hbc) hab' hbc' hk hA hB hC
    ((TripleCharacter.ofSigns p q 1).mul (χ.triple _ _ _))
    (fun x' hx' x hx φ => hp x' hx' x hx φ Jab hab')
    (fun y' hy' y hy φ => hq y' hy' y hy φ Jbc hbc')
    (FloerTheory.TriangleSystems.isIndexParity_endParity _
      (h.extendsLocally_tori (i := 1) (j := 2) (by decide))
      (StatementNotions.isTamedPath_of_mem Δ hjl hbc)) hs ho.incoming τ.hasIncomingLaw
    (fun x _ => ho.corner x) he
  refine ⟨r, fun v hv v' hv' φ J hJ' => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_hasPathRatio (oac := oac) hil φ
  obtain ⟨φ₀⟩ := hC v₀ hv₀ v hv
  obtain ⟨K, hK⟩ := h𝒦
  obtain rfl := (eq_mul_of_sided hij hjl hil hab hbc hac _
    (StatementNotions.isTamedPath_of_mem Δ hil hac) hac ho.outgoing τ.hasOutgoingLaw hr hx₀ hy₀ hv
      hv' (spliceThird ψ₀ φ₀) (hδ Jac hac) hK).trans <|
        (by decide : ∀ c r r' : ℤˣ, 1 * 1 * c * (r * r') = r * r' * c) _ _ _
  exact hδ J hJ'

/-- **The signs of the triangles** for systems with the absolute signs times a character at the
three corners, up to signs of the generators, with degrees that differ by `e` from the parities of
the angles. -/
theorem exists_triangleSign_eq
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve l)) ⊓
        windingSpan (range (range ∘ D.curve i)) ⊔ windingSpan (range (range ∘ D.curve j)))
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G)
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) oab χ A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l hjl) obc χ B q)
    (hr : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
      (D.transverse i l hil) oac χ C r)
    (he : ∀ x ∈ A, τ.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x
      (endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 + e)) :
    ∃ c : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ K ∈ families Δ i j l Jab Jbc Jac,
      ∀ t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v,
        τ.triangleSign (x := x) (y := y) (v := v) K t.1.1 t.2.1 = (c * (p x * q y * r v) *
          ((-1) ^ (endParity (crossingFrame (D.curve j) (D.curve l) y.1).1).val) ^ e.val : ℤˣ) *
            ((absoluteRule _ _).twist χ).triangle t := by
  have h := areCrossing_curve_triple (D := D) hij hjl hil
  have hJ := StatementNotions.isTamedPath_of_mem Δ hij hab
  have h𝒦 : families Δ i j l Jab Jbc Jac ⊆ {K | IsTamedTriangleFamily (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} :=
    fun K => isTamedTriangleFamily_of_mem Δ
  have ho := (isTriangleDegree_triangleOrientation h hJ Jbc Jac).restrict h𝒦
  obtain ⟨c, hc⟩ := exists_isClassRatio_of_split hij hjl hil hab hbc hac hJ
    (StatementNotions.isTamedPath_of_mem Δ hjl hbc) hab' hbc' hk hA hB hC
    ((TripleCharacter.ofSigns p q r).mul (χ.triple _ _ _))
    (fun x' hx' x hx φ => hp x' hx' x hx φ Jab hab')
    (fun y' hy' y hy φ => hq y' hy' y hy φ Jbc hbc')
    (FloerTheory.TriangleSystems.isIndexParity_endParity _
      (h.extendsLocally_tori (i := 1) (j := 2) (by decide))
      (StatementNotions.isTamedPath_of_mem Δ hjl hbc)) hs ho.incoming τ.hasIncomingLaw
    (fun x _ => ho.corner x) he (StatementNotions.isTamedPath_of_mem Δ hil hac) hac ho.outgoing
    τ.hasOutgoingLaw fun v hv v' hv' φ => hr v hv v' hv' φ Jac hac
  refine ⟨c, fun x hx y hy v hv K hK t => ?_⟩
  have hex : ∃ J, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J := ⟨_, hJ⟩
  have hJ₀ := hex.choose_spec
  have e₀ : (absoluteRule D.Surface D.d).triangle t = _ := dif_pos ⟨h, hex⟩
  rw [SignRule.twist_triangle, e₀, ← mul_assoc, ← Units.val_mul]
  refine triangleSign_eq_mul_of_eq (triangleOrientation h hJ₀ hex.choose hex.choose) τ rfl rfl rfl
    rfl rfl rfl (h𝒦 hK) hK t.2.2 t.2.2 fun s hs _ β hβ => ?_
  refine (hc x hx y hy v hv t.1.1 K hK s hs β hβ).trans (congrArg₂ (fun (u : ℤˣ) z => (u : ℤ) * z)
    ((by decide : ∀ w u g c : ℤˣ, w * u * g * c = c * w * g * u) _ _ _ _) ?_)
  exact ((exists_triangleOrientation h hJ Jbc Jac).choose_spec _ K s β).trans
    ((exists_triangleOrientation h hJ₀ hex.choose hex.choose).choose_spec _ K s β).symm

end RefinedNotions.SignedNaturality

end
