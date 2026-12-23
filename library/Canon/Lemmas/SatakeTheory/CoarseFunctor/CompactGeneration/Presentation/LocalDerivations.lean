import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.ConstantAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Frames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalForm

/-!
# Derivations on the local form of the chart

A derivation over a coproduct of the chart of the gerbe that kills a point with a frame and a
generator of the root and is constant on those of the chart acts on the matrix and the unit between
them by the same constants. Such derivations extend to localisations of the point.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.IsFrameChange.base_eq`: the action on the matrix and the
  unit.
* `SatakeTheory.CoarseFunctor.Presentation.exists_ofTarget_eq_of_etale`: extension to localisations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FrameScheme)

namespace SatakeTheory.CoarseFunctor

section Families

open HopfAlgebra (AffineTorsor)
open TwoChartTorsor (twistFrame twistFrame_twistFrame)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {n a : ℕ} {m : ℤ}
  {c : Fin n → Fin n → H}

attribute [local instance] AffineTorsor.rowsModule in
/-- A derivation that kills a frame acts on the matrix from this frame to another one by its matrix
on that one. -/
theorem FamilyDerivation.map_base_eq_mul (x : Atiyah T)
    {v w : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v)
    {U A : Matrix (Fin a) (Fin a) R} (hw : w = T.twistFrame c U v) (hx : ∀ j, x.mapPair (v j) = 0)
    (hA : ∀ j, x.mapPair (w j) = T.twistFrame c A w j) : U.map x.base = A * U := by
  refine Matrix.ext fun i ↦ congr_fun ((T.isFrame_iff.1 hv).1 ?_)
  have h₁ : x.mapPair (w i) = Fintype.linearCombination R v ((U.map x.base) i) := by
    subst hw
    simp only [twistFrame, map_sum, mapPair_baseSMul, hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (congrArg (· + _) (Prod.ext (smul_zero _) (smul_zero _))).trans (zero_add _)
  refine h₁.symm.trans ((hA i).trans ?_)
  subst hw
  rw [twistFrame_twistFrame]
  rfl

end Families

namespace Presentation

open FamilyDerivation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ}
  {a : ℕ} {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {p b d : SquareRootPoint L} {P : Restriction C p.point} {B : Restriction C b.point}
  {D : Restriction C d.point} {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
  {v₀ : Fin a → B.family.P₀.rows c × B.family.P₁.rows c} {δ : p.root} {δ₀ : b.root}
  {i : p ⟶ d} {j : b ⟶ d}

/-- A derivation that kills a point with a frame and a generator of the root and is constant on the
other frame and generator acts in the same way on the matrix and the quotient between them. -/
theorem IsFrameChange.base_eq [CharZero k] (hc : FDComod.IsComatrix (k := k) c)
    {U : Matrix (Fin a) (Fin a) d.point.algebra} {r : d.point.algebra}
    (h : IsFrameChange P v δ B v₀ δ₀ D i j U r)
    (hB : Function.Surjective (B.family.cech c m)) (hv₀ : B.family.IsFrame c m v₀)
    (hδ : Submodule.span ((bunStack X _).p.obj p.point) {δ} = ⊤)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤) {w : Atiyah P.family}
    {A : Matrix (Fin a) (Fin a) p.point.algebra} {t : p.point.algebra}
    (hA : w.mapPair ∘ v = P.family.twistFrame c A v) (ht : (rootForm P hδ).1 w = t)
    {z : Atiyah D.family} (hi : ofSource (P.hom D i.point) w = ofTarget (P.hom D i.point) z)
    (hj : ofTarget (B.hom D j.point) z = 0) :
    U.map z.base = A.map i.point.map.hom * U ∧ z.base r = i.point.map.hom t * r := by
  constructor
  · refine z.map_base_eq_mul ((B.hom D j.point).isFrame hc hB hv₀) h.mapPair_comp (fun l ↦ ?_)
      fun l ↦ ?_
    · exact congrArg (fun x ↦ x.mapPair (v₀ l)) hj
    · have h₁ : z.mapPair ((P.hom D i.point).mapPair (v l)) =
          (P.hom D i.point).mapPair (w.mapPair (v l)) :=
        (congrArg (fun x ↦ x.mapPair (v l)) hi).symm
      refine h₁.trans ((congrArg (P.hom D i.point).mapPair (congrFun hA l)).trans ?_)
      exact congrFun ((P.hom D i.point).mapPair_twistFrame A v) l
  · have h₁ := base_eq_rootForm_sub_mul D (span_root_eq_top i hδ) (span_root_eq_top j hδ₀)
      h.root_eq.symm z
    have h₂ := map_rootForm P D hδ i hi
    have h₃ := map_rootForm B D hδ₀ j ((map_zero (ofSource (B.hom D j.point))).trans hj.symm)
    refine h₁.trans (congrArg (fun x : d.point.algebra ↦ x * r) ?_)
    refine (congrArg₂ (fun x y : d.point.algebra ↦ x - y) h₂.symm h₃.symm).trans ?_
    rw [ht]
    exact (congrArg (_ - ·) ((congrArg j.point.map.hom (map_zero _)).trans (map_zero _))).trans
      (sub_zero _)

/-- Related derivations along two composable maps of bundles are related along the composite. -/
theorem Restriction.ofSource_eq_ofTarget_comp
    {b d d' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b)
    (D : Restriction C d) (D' : Restriction C d') {j : b ⟶ d} {s : d ⟶ d'} {w : Atiyah B.family}
    {z : Atiyah D.family} {z' : Atiyah D'.family}
    (h : ofSource (B.hom D j) w = ofTarget (B.hom D j) z)
    (h' : ofSource (D.hom D' s) z = ofTarget (D.hom D' s) z') :
    ofSource (B.hom D' (j ≫ s)) w = ofTarget (B.hom D' (j ≫ s)) z' :=
  (congrArg (fun φ ↦ ofSource φ w = ofTarget φ z') (B.hom_comp D D' j s)).mpr
    ((congrArg (postcomp (D.hom D' s)) h).trans (congrArg (fun x ↦ x.precomp (B.hom D j)) h'))

/-- Derivations of the source of a map that vanish along a map into it vanish along the composite,
however it is written. -/
theorem Restriction.precomp_eq_zero
    {b b' d d' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B₁ : Restriction C b)
    (B : Restriction C b') (D₁ : Restriction C d) (D : Restriction C d') {j : b ⟶ d} {s : d ⟶ d'}
    {t : b ⟶ b'} {j' : b' ⟶ d'} (hs : j ≫ s = t ≫ j') {z : Atiyah D₁.family} {z' : Atiyah D.family}
    (hz : ofTarget (B₁.hom D₁ j) z = 0) (hz' : ofSource (D₁.hom D s) z = ofTarget (D₁.hom D s) z') :
    (ofTarget (B.hom D j') z').precomp (B₁.hom B t) = 0 := by
  have h₁ : ∀ {q : b ⟶ d'}, q = t ≫ j' → (∀ a, q.map.hom a = j'.map.hom (t.map.hom a)) ∧
      (∀ a, (B₁.hom D q).map₀ a = (B.hom D j').map₀ ((B₁.hom B t).map₀ a)) ∧
      (∀ a, (B₁.hom D q).map₁ a = (B.hom D j').map₁ ((B₁.hom B t).map₁ a)) ∧
      ∀ a, (B₁.hom D q).map a = (B.hom D j').map ((B₁.hom B t).map a) := by
    rintro _ rfl
    have h := B₁.hom_comp B D t j'
    exact ⟨fun _ ↦ rfl, fun a ↦ congrArg (fun φ ↦ φ.map₀ a) h,
      fun a ↦ congrArg (fun φ ↦ φ.map₁ a) h, fun a ↦ congrArg (fun φ ↦ φ.map a) h⟩
  have h₂ := B₁.hom_comp D₁ D j s
  obtain ⟨e, e₀, e₁, e₂⟩ := h₁ hs
  refine FamilyDerivation.ext (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
    (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
  · refine (congrArg z'.base (e a).symm).trans ?_
    refine (LinearMap.congr_fun (congrArg base hz') (j.map.hom a)).symm.trans ?_
    exact (congrArg s.map.hom (LinearMap.congr_fun (congrArg base hz) a)).trans (map_zero _)
  · refine (congrArg z'.map₀ ((e₀ a).symm.trans (congrArg (fun φ ↦ φ.map₀ a) h₂))).trans ?_
    refine (LinearMap.congr_fun (congrArg FamilyDerivation.map₀ hz') _).symm.trans ?_
    exact (congrArg (D₁.hom D s).map₀ (LinearMap.congr_fun
      (congrArg FamilyDerivation.map₀ hz) a)).trans (map_zero _)
  · refine (congrArg z'.map₁ ((e₁ a).symm.trans (congrArg (fun φ ↦ φ.map₁ a) h₂))).trans ?_
    refine (LinearMap.congr_fun (congrArg FamilyDerivation.map₁ hz') _).symm.trans ?_
    exact (congrArg (D₁.hom D s).map₁ (LinearMap.congr_fun
      (congrArg FamilyDerivation.map₁ hz) a)).trans (map_zero _)
  · refine (congrArg z'.map ((e₂ a).symm.trans (congrArg (fun φ ↦ φ.map a) h₂))).trans ?_
    refine (LinearMap.congr_fun (congrArg FamilyDerivation.map hz') _).symm.trans ?_
    exact (congrArg (D₁.hom D s).map (LinearMap.congr_fun
      (congrArg FamilyDerivation.map hz) a)).trans (map_zero _)

/-- Derivations that kill a point extend to a localisation and kill its localisation. -/
theorem exists_ofTarget_eq_of_etale {b' d' : SquareRootPoint L} (B₁ : Restriction C b.point)
    (D₁ : Restriction C d.point) (B : Restriction C b'.point) (D : Restriction C d'.point)
    {j : b ⟶ d} {t : b ⟶ b'} {s : d ⟶ d'} {j' : b' ⟶ d'} (hs : j ≫ s = t ≫ j')
    (ht : t.point.map.hom.toRingHom.FormallyEtale) (hs' : s.point.map.hom.toRingHom.FormallyEtale)
    {z : Atiyah D₁.family} (hz : ofTarget (B₁.hom D₁ j.point) z = 0) :
    ∃ z' : Atiyah D.family, ofSource (D₁.hom D s.point) z = ofTarget (D₁.hom D s.point) z' ∧
      ofTarget (B.hom D j'.point) z' = 0 := by
  have h := (bijective_precomp hs' (D₁.hom D s.point) (TwoChartTorsor.Hom.id D.family)).2
    (ofSource (D₁.hom D s.point) z)
  obtain ⟨z', hz'⟩ := h
  refine ⟨z', hz'.symm, (bijective_precomp ht (B₁.hom B t.point) (B.hom D j'.point)).1 ?_⟩
  exact B₁.precomp_eq_zero B D₁ D (congrArg SquareRootPoint.Hom.point hs) hz hz'.symm

end Presentation

end SatakeTheory.CoarseFunctor

end
