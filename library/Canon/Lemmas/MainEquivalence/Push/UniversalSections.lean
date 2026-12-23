import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameTwist
import Canon.Lemmas.MainEquivalence.Push.LineSections

/-!
# Existence of universal sections

Let `ℓ` be a line on the product of a curve with `Spec R` whose first cohomology vanishes and whose
sections have a basis `v i`. On the base change of `ℓ` to the polynomial ring `R[x₁, …, xₙ]` the
section `∑ xᵢ vᵢ` is universal.

## Main result

* `MainEquivalence.exists_isUniversalSection`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {D : Picard.TwoChartCurve k} {d n : ℕ} {c : Fin d → Fin d → H}

/-- The image of a combination of sections. -/
theorem Hom.mapPair_sum {f : R →ₐ[k] R'} {T : TwoChartTorsor H D R} {T' : TwoChartTorsor H D R'}
    (h : Hom f T T') (r : Fin n → R) (y : Fin n → T.P₀.rows c × T.P₁.rows c) :
    h.mapPair (∑ i, T.baseSMul c (r i) (y i)) =
      ∑ i, T'.baseSMul c (f (r i)) (h.mapPair (y i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h.mapPair_baseSMul _ _

/-- Zero times a section. -/
theorem zero_baseSMul (T : TwoChartTorsor H D R) (y : T.P₀.rows c × T.P₁.rows c) :
    T.baseSMul c 0 y = 0 := by
  simp [baseSMul]

attribute [local instance] AffineTorsor.rowsModule in
/-- A multiple of a combination of sections. -/
theorem baseSMul_sum (T : TwoChartTorsor H D R) (a : R) (r : Fin n → R)
    (y : Fin n → T.P₀.rows c × T.P₁.rows c) :
    T.baseSMul c a (∑ i, T.baseSMul c (r i) (y i)) = ∑ i, T.baseSMul c (a * r i) (y i) := by
  change a • ∑ i, r i • y i = ∑ i, (a * r i) • y i
  simp only [Finset.smul_sum, mul_smul]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace MainEquivalence

section Maps

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {a b d : BunPoint X G}

/-- Maps out of a base change of a bundle. -/
theorem existsUnique_hom_comp (m : a ⟶ b) {n : a ⟶ d}
    {g : (BunPoint.toAlgebra X G).obj b ⟶ (BunPoint.toAlgebra X G).obj d}
    (h : (BunPoint.toAlgebra X G).map m ≫ g = (BunPoint.toAlgebra X G).map n) :
    ∃! χ : b ⟶ d, χ.map = g ∧ m ≫ χ = n := by
  have := BunPoint.isStronglyCocartesian m
  have := IsHomLift.map (BunPoint.toAlgebra X G) n
  obtain ⟨χ, ⟨hχ, hm⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property
    (BunPoint.toAlgebra X G) _ m g _ h.symm n
  refine ⟨χ, ⟨(IsHomLift.eq_of_isHomLift _ g χ).symm, hm⟩, fun χ' h' ↦ hu χ' ⟨?_, h'.2⟩⟩
  exact h'.1 ▸ IsHomLift.map (BunPoint.toAlgebra X G) χ'

variable (a) in
/-- Base changes of a bundle to polynomial rings. -/
theorem exists_isFreeExtension_map (n : ℕ) :
    ∃ (w : BunPoint X G) (m : a ⟶ w) (x : Fin n → w.algebra),
      BunUnipotent.IsFreeExtension m.map x := by
  obtain ⟨B, j, x, hx, -⟩ := BunUnipotent.exists_isFreeExtension a.algebra n
  exact ⟨⟨B, a.torsor.pullback (X ◁ (algSpec (.of k)).map j.op)⟩, ⟨j, .ofPullback _ _⟩, x, hx⟩

end Maps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {ℓ w u : BunPoint X (lineUnits k)}

section Combination

variable {A : Restriction C ℓ} {W : Restriction C w} {U : Restriction C u} {n : ℕ}
  {v : Fin n → A.family.P₀.rows (lineComatrix k) × A.family.P₁.rows (lineComatrix k)} {m : ℓ ⟶ w}
  {s : SectionOfLine w.torsor} {x : Fin n → w.algebra}

/-- Sections along a composite. -/
theorem mapPair_hom_comp (m : ℓ ⟶ w) (g : w ⟶ u)
    (y : A.family.P₀.rows (lineComatrix k) × A.family.P₁.rows (lineComatrix k)) :
    (A.hom U (m ≫ g)).mapPair y = (W.hom U g).mapPair ((A.hom W m).mapPair y) :=
  (congrArg (fun h ↦ TwoChartTorsor.Hom.mapPair h y) (A.hom_comp W U m g)).trans
    (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

variable (hs : chartPair W s = ∑ i, W.family.baseSMul _ (x i) ((A.hom W m).mapPair (v i)))

include hs in
/-- The inverse images of the section `∑ xᵢ vᵢ`. -/
theorem chartPair_comap_eq_sum {f : ℓ ⟶ u} {g : w ⟶ u} (h : m ≫ g = f) :
    chartPair U (s.comap g.torsor.act_hom) =
      ∑ i, U.family.baseSMul _ (g.map (x i)) ((A.hom U f).mapPair (v i)) := by
  subst h
  refine (chartPair_comap (A := W) (A' := U) g s).trans ?_
  refine (congrArg (W.hom U g).mapPair hs).trans ((TwoChartTorsor.Hom.mapPair_sum _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (U.family.baseSMul _ _) (mapPair_hom_comp m g (v i)).symm

variable (U) in
include hs in
/-- A section is an inverse image of `∑ xᵢ vᵢ` if it has the coordinates. -/
theorem hom_comp_eq_iff {f : ℓ ⟶ u} {g : w ⟶ u} (hg : m ≫ g = f) (t : SectionOfLine u.torsor) :
    g.torsor.hom ≫ s.toFun = t.toFun ↔
      ∑ i, U.family.baseSMul _ (g.map (x i)) ((A.hom U f).mapPair (v i)) = chartPair U t := by
  rw [← chartPair_comap_eq_sum hs hg, (chartPair_injective U).eq_iff]
  exact ⟨fun h ↦ SectionOfLine.ext h, congrArg SectionOfLine.toFun⟩

variable (h : Function.Surjective (A.family.cech (lineComatrix k) 0))
  (hv : A.family.IsFrame (lineComatrix k) 0 v)

include h hv in
/-- A frame of the sections is a frame over every base change. -/
theorem isFrame_hom (f : ℓ ⟶ u) :
    U.family.IsFrame (lineComatrix k) 0 fun i ↦ (A.hom U f).mapPair (v i) :=
  (A.hom U f).isFrame (isComatrix_lineComatrix k) h hv

include hs h hv in
/-- The section `∑ xᵢ vᵢ` is universal. -/
theorem isUniversalSection_of_isFrame (hx : BunUnipotent.IsFreeExtension m.map x) :
    IsUniversalSection m s := by
  intro u f t
  let U := restriction C u
  obtain ⟨b, hb, hb'⟩ := (isFrame_hom (U := U) h hv f).existsUnique _ (chartPair_mem U t)
  obtain ⟨g₀, ⟨hg, hgx⟩, hg'⟩ := hx u.algebra f.map b
  obtain ⟨g, ⟨rfl, hg₂⟩, hu⟩ := existsUnique_hom_comp m hg
  refine ⟨g, ⟨hg₂, (hom_comp_eq_iff U hs hg₂ t).2 ?_⟩, fun g' h' ↦ hu g' ⟨hg' g'.map
    ⟨congrArg BunPoint.Hom.map h'.1, congrFun (hb' (fun i ↦ g'.map (x i)) ?_)⟩, h'.1⟩⟩
  · simp only [hgx]
    exact hb
  · exact (hom_comp_eq_iff U hs h'.1 t).1 h'.2

include hs h hv in
/-- The variables are linear coordinates of the section `∑ xᵢ vᵢ`. -/
theorem isSectionCoordinates_of_isFrame (hx : BunUnipotent.IsFreeExtension m.map x) :
    IsSectionCoordinates m s x where
  isFreeExtension := hx
  map_smul {u f g t a} hfg hf hg i := by
    let U := restriction C u
    have ht := (congrArg (U.family.baseSMul _ a) ((hom_comp_eq_iff U hs rfl t).1 hf)).trans
      (chartPair_smul U a t).symm
    exact congrFun (((isFrame_hom (U := U) h hv (m ≫ f)).existsUnique _
      (chartPair_mem U (t.smul a))).unique ((hom_comp_eq_iff U hs hfg.symm _).1 hg)
        ((U.family.baseSMul_sum a _ _).symm.trans ht)) i

include hs in
/-- At zero the section `∑ xᵢ vᵢ` vanishes. -/
theorem exists_zero_of_isFreeExtension (hx : BunUnipotent.IsFreeExtension m.map x) :
    ∃ (z : w ⟶ ℓ) (s₀ : SectionOfLine ℓ.torsor),
      m ≫ z = 𝟙 ℓ ∧ z.torsor.hom ≫ s.toFun = (s₀.smul 0).toFun := by
  obtain ⟨z₀, ⟨hz, hzx⟩, -⟩ := hx ℓ.algebra (𝟙 _) 0
  obtain ⟨z, ⟨rfl, hz₂⟩, -⟩ := existsUnique_hom_comp m (n := 𝟙 ℓ) hz
  obtain ⟨s₀, -⟩ := exists_chartPair_eq A (Submodule.zero_mem _)
  refine ⟨z, s₀, hz₂, (hom_comp_eq_iff A hs hz₂ _).2 ?_⟩
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans
    ((chartPair_smul A 0 s₀).trans (A.family.zero_baseSMul _)).symm
  exact (congrArg (A.family.baseSMul _ · _) (hzx i)).trans (A.family.zero_baseSMul _)

end Combination

/-- **Universal sections of a line** from a basis of its sections. -/
theorem exists_isUniversalSection (A : Restriction C ℓ)
    (h : Function.Surjective
      (A.family.cech (fun _ _ : Fin 1 ↦ (AddMonoidAlgebra.single (-1) 1)) 0)) {n : ℕ}
    {v : Fin n → _} (hv : A.family.IsFrame (fun _ _ : Fin 1 ↦ .single (-1) 1) 0 v) :
    ∃ (w : BunPoint X (lineUnits k)) (m : ℓ ⟶ w) (s : SectionOfLine w.torsor)
      (x : Fin n → w.algebra) (z : w ⟶ ℓ) (s₀ : SectionOfLine ℓ.torsor),
      IsUniversalSection m s ∧ IsSectionCoordinates m s x ∧ m ≫ z = 𝟙 ℓ ∧
        z.torsor.hom ≫ s.toFun = (s₀.smul 0).toFun := by
  obtain ⟨w, m, x, hx⟩ := exists_isFreeExtension_map ℓ n
  let W := restriction C w
  obtain ⟨s, hs⟩ := exists_chartPair_eq W
    (x := ∑ i, W.family.baseSMul _ (x i) ((A.hom W m).mapPair (v i)))
    (Submodule.sum_mem _ fun i _ ↦ LinearMap.mem_ker.2 (by
      rw [W.family.cech_baseSMul, ((isFrame_hom h hv m).mem i), smul_zero]))
  obtain ⟨z, s₀, hz⟩ := exists_zero_of_isFreeExtension hs hx
  exact ⟨w, m, s, x, z, s₀, isUniversalSection_of_isFrame hs h hv hx,
    isSectionCoordinates_of_isFrame hs h hv hx, hz⟩

end MainEquivalence

end
