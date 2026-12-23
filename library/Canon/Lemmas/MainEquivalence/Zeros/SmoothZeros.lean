import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpectrum
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularCover
import Canon.Lemmas.MainEquivalence.Zeros.DivisorLine
import Canon.Lemmas.MainEquivalence.Zeros.LiftingCriterion
import Canon.Lemmas.MainEquivalence.Zeros.UniqueLine
import Canon.MainEquivalence.UniversalSection

/-!
# The ordered zeros of the sections of a chart of the Picard stack

Let `ℓ` be a chart of the stack of lines on a curve, and `v` the vector bundle of sections over it.
Where the universal section does not vanish, its zeros with an ordering form a finite scheme over
`v`. This scheme is smooth: along a thickening the zeros lift, as the curve is smooth. The line of
the lifted zeros lifts the given one, and so does its section.

## Main results

* `MainEquivalence.IsUniversalSection.smooth_orderedZeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands

namespace MainEquivalence

section Transport

variable {k : Type u} [CommRing k] {X S Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (lineUnits k) Y} {Q Q' : SchemeTorsor (lineUnits k) (X ⊗ S)}
  {s : SectionOfLine P} {t : SectionOfLine Q} {t' : SectionOfLine Q'} {ι : Type*} [Fintype ι]
  {z : ι → (S ⟶ X)}

/-- Base changes of a section of a line along one map have the same zeros. -/
theorem SectionOfLine.HasZeros.of_mapOver (h : t.HasZeros z) {f f' : X ⊗ S ⟶ Y} (hf : f = f')
    (e : MapOver f Q P) (e' : MapOver f' Q' P) (he : e.hom ≫ s.toFun = t.toFun)
    (he' : e'.hom ≫ s.toFun = t'.toFun) : t'.HasZeros z := by
  let i := e.lift e' (𝟙 _) (by rw [Category.id_comp, hf])
  have hi : i.hom ≫ Q.proj = Q'.proj := i.isPullback.w.trans (Category.comp_id _)
  have hi' : i.hom ≫ t.toFun = t'.toFun := by rw [← he, ← Category.assoc, e.lift_hom_fst, he']
  have h' := congrArg (fun I => I.comap i.hom.left) h
  simp only [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left] at h'
  rwa [hi, hi'] at h'

end Transport

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The ordered zeros of the sections of a chart of the Picard stack are smooth.** -/
theorem IsUniversalSection.smooth_orderedZeros {ℓ v : BunPoint X (lineUnits k)} {m : ℓ ⟶ v}
    {s : SectionOfLine v.torsor} (hs : IsUniversalSection m s) {n : ℕ} {x : Fin n → v.algebra}
    (hx : IsSectionCoordinates m s x) [Algebra.FiniteType k ℓ.algebra]
    (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ) {ι : Type*} [Fintype ι]
    {T : Over (Spec (CommRingCat.of k))}
    {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))} [IsFinite p.left]
    {y : ι → (T ⟶ X)}
    (hp : (s.pullback (X ◁ (p ≫ (algSpec (.of k)).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k v.algebra (UnimodularCover x))).op))).HasZeros y)
    (hT : ∀ {Q : Over (Spec (CommRingCat.of k))} (q : Q ⟶ (algSpec (.of k)).obj
        (op (.of k (UnimodularCover x)))) (z : ι → (Q ⟶ X)),
      (s.pullback (X ◁ (q ≫ (algSpec (.of k)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k v.algebra
          (UnimodularCover x))).op))).HasZeros z →
        ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ y i = z i) : Smooth T.hom := by
  -- the scheme is affine of finite type
  have : IsAffine ((algSpec (.of k)).obj (op (.of k (UnimodularCover x)))).left :=
    inferInstanceAs (IsAffine (Spec _))
  have : IsAffine T.left := isAffine_of_isAffineHom p.left
  obtain ⟨e, -⟩ := hx.isFreeExtension.exists_iso_mvPolynomial
  have : Algebra.FiniteType k (MvPolynomial (Fin n) ℓ.algebra) :=
    .trans (S := ℓ.algebra) ‹_› inferInstance
  have : Algebra.FiniteType k v.algebra :=
    .of_surjective e.hom.hom (CommAlgCat.algEquivOfIso e).surjective
  have : Algebra.FiniteType k (UnimodularCover x) := .trans (S := v.algebra) ‹_› inferInstance
  have := DerivedGeometry.locallyOfFiniteType_algSpec (.of k (UnimodularCover x))
  have : LocallyOfFiniteType T.hom := by
    rw [← Over.w p]
    infer_instance
  refine smooth_of_exists_lift T fun {R R₀} π hπ hsq q₀ => ?_
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let j : v.algebra ⟶ .of k (UnimodularCover x) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k v.algebra (UnimodularCover x))
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : CommAlgCat.of k (UnimodularCover x) ⟶ R₀,
      (algSpec (.of k)).map b₀.op = q₀ ≫ p :=
    ⟨(F.preimage (q₀ ≫ p)).unop, F.map_preimage _⟩
  -- the zeros lift
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hker : IsNilpotent (RingHom.ker π.hom.toRingHom) := by
    refine ⟨2, (Submodule.eq_bot_iff _).2 fun a ha => ?_⟩
    rw [pow_two] at ha
    exact Submodule.mul_induction_on ha (fun b hb c hc => hsq b c hb hc) fun b c hb hc => by
      rw [hb, hc, add_zero]
  have hzero (i : ι) : ∃ z : (algSpec (.of k)).obj (op R) ⟶ X,
      (algSpec (.of k)).map π.op ≫ z = q₀ ≫ y i := by
    obtain ⟨l, hl, hl'⟩ := Smooth.exists_lift_of_surjective X.hom
      (CommRingCat.ofHom π.hom.toRingHom) hπ hker (q₀ ≫ y i).left ((algSpec (.of k)).obj (op R)).hom
      ((Over.w (q₀ ≫ y i)).trans (Over.w ((algSpec (.of k)).map π.op)).symm)
    exact ⟨Over.homMk l hl', Over.OverMorphism.ext hl⟩
  choose z hz using hzero
  -- the line with these zeros lifts the given one
  obtain ⟨D, d, hd⟩ := SectionOfLine.exists_line_hasZeros z
  let w : BunPoint X (lineUnits k) := ⟨R, D⟩
  let w₀ : BunPoint X (lineUnits k) := ⟨R₀, D.pullback (X ◁ (algSpec (.of k)).map π.op)⟩
  let r : w ⟶ w₀ := { map := π, torsor := .ofPullback _ _ }
  let d₀ : SectionOfLine w₀.torsor := d.pullback (X ◁ (algSpec (.of k)).map π.op)
  have hd₀ : d₀.HasZeros fun i => q₀ ≫ y i := by
    simpa only [hz] using hd.pullback ((algSpec (.of k)).map π.op)
  have hs₀ : (s.pullback (X ◁ ((q₀ ≫ p) ≫ (algSpec (.of k)).map j.op))).HasZeros
      fun i => q₀ ≫ y i := (hp.pullback q₀).of_mapOver (P := v.torsor) (s := s)
    (by rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc])
    ((MapOver.ofPullback _ (X ◁ q₀)).comp (.ofPullback _ _)) (.ofPullback _ _)
    (Category.assoc _ _ _) rfl
  obtain ⟨e, he, -⟩ := hd₀.existsUnique_mapOver hs₀
  let f₀ : v ⟶ w₀ :=
    { map := j ≫ b₀
      torsor := e.compOver (.ofPullback _ _) (by
        rw [Category.id_comp, ← hb₀, ← Functor.map_comp, op_comp]) }
  have hf₀ : f₀.torsor.hom ≫ s.toFun = d₀.toFun := (Category.assoc _ _ _).trans he
  obtain ⟨f, hf⟩ : ∃ f : ℓ ⟶ w, f ≫ r = m ≫ f₀ := hℓ (t := w) (t₀ := w₀) r hπ hsq (m ≫ f₀)
  obtain ⟨g, ⟨hg, hgd⟩, -⟩ := hs f d
  have hgr : g ≫ r = f₀ := (hs (m ≫ f₀) d₀).unique ⟨by rw [← Category.assoc, hg, hf],
    (Category.assoc _ _ _).trans (congrArg (r.torsor.hom ≫ ·) hgd)⟩ ⟨rfl, hf₀⟩
  have hπg : g.map ≫ π = j ≫ b₀ := congrArg BunPoint.Hom.map hgr
  -- the point of the cover lifts
  obtain ⟨b, hjb, hbπ⟩ : ∃ b : CommAlgCat.of k (UnimodularCover x) ⟶ R,
      j ≫ b = g.map ∧ b ≫ π = b₀ := by
    let := g.map.hom.toRingHom.toAlgebra
    let := (j ≫ b₀).hom.toRingHom.toAlgebra
    have : IsScalarTower k v.algebra R := .of_algebraMap_eq fun a => (g.map.hom.commutes a).symm
    let π' : R →ₐ[v.algebra] R₀ := { π.hom with
      commutes' := fun a => congrArg (fun h => h.hom a) hπg }
    let β : UnimodularCover x →ₐ[v.algebra] R₀ := { b₀.hom with commutes' := fun _ => rfl }
    let σ := Algebra.FormallySmooth.liftOfSurjective β π' hπ hker
    exact ⟨CommAlgCat.ofHom (σ.restrictScalars k), CommAlgCat.hom_ext (AlgHom.ext σ.commutes),
      CommAlgCat.hom_ext (AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply β π' hπ hker))⟩
  have hbz : (s.pullback (X ◁ ((algSpec (.of k)).map b.op ≫
      (algSpec (.of k)).map j.op))).HasZeros z := by
    refine hd.of_mapOver (P := v.torsor) (s := s) ?_ g.torsor (.ofPullback _ _) hgd rfl
    rw [← Functor.map_comp, ← op_comp, hjb]
  obtain ⟨q, ⟨hqp, hqy⟩, -⟩ := hT ((algSpec (.of k)).map b.op) z hbz
  exact ⟨q, (hT (q₀ ≫ p) (fun i => q₀ ≫ y i) hs₀).unique
    ⟨by rw [Category.assoc, hqp, ← hb₀, ← hbπ, ← Functor.map_comp, op_comp],
      fun i => by rw [Category.assoc, hqy, hz]⟩ ⟨rfl, fun _ => rfl⟩⟩

end MainEquivalence

end
