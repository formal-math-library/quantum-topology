import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.LoopBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardPoints.CurveCharts

/-!
# Loops of line bundles and of pairs of line bundles with given monodromy

Every automorphism of a line bundle on a curve over `R` is the monodromy of a loop: there is a
bundle over the polynomials with equal values at `0` and `1` whose extension to `R[X]` is the
constant one and whose two values differ by the automorphism.  The same holds for pairs.

See more: Swan, *On seminormality*, J. Algebra 67 (1980), 210–229.

## Main results

* `LanglandsSpectral.RK1.exists_picard_loop`, `LanglandsSpectral.RK1.exists_picardSquare_loop`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Polynomial
  MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands ClassicalLanglands.Picard SatakeTheory.RankOne.ClassicalLanglands.Picard
  _root_.AlgebraicGeometry.LineBundleTensor SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor
  DerivedGeometry
open SatakeTheory.RankOne.LanglandsStatement.RankOne (curveChartFamily)
open scoped TensorProduct CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

section Algebras

variable {k : Type u} [CommRing k]

/-- The polynomials over an algebra. -/
abbrev polyObj (R : CommAlgCat.{u} k) : CommAlgCat.{u} k := CommAlgCat.of k (↥R)[X]

/-- The polynomials with equal values at `0` and `1`. -/
abbrev loopObj (R : CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  CommAlgCat.of k (UnitCocycle.loopAlgebra R)

/-- The inclusion of constants. -/
abbrev constHom (R : CommAlgCat.{u} k) : R ⟶ polyObj R :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (↥R)[X])

/-- The value at a point. -/
abbrev evalHom {R : CommAlgCat.{u} k} (r : R) : polyObj R ⟶ R :=
  CommAlgCat.ofHom ((aeval r).restrictScalars k)

/-- The inclusion of the loop algebra. -/
abbrev loopHom (R : CommAlgCat.{u} k) : loopObj R ⟶ polyObj R :=
  CommAlgCat.ofHom ((UnitCocycle.loopAlgebra R).val.restrictScalars k)

/-- Conjugates of one map by equalities agree. -/
theorem eqToHom_conj_eq {R S A B A' B' : CommAlgCat.{u} k} {f : R ⟶ S} {g : A ⟶ B} (hA : A = R)
    (hB : B = S) (hA' : A' = R) (hB' : B' = S) (hg : g = eqToHom hA ≫ f ≫ eqToHom hB.symm)
    (p : A' = A) (q : B = B') :
    eqToHom hA' ≫ f ≫ eqToHom hB'.symm = eqToHom p ≫ g ≫ eqToHom q := by
  subst hA hB hA' hB' hg
  simp

/-- A constant evaluates to itself. -/
theorem constHom_evalHom {R : CommAlgCat.{u} k} (r : R) : constHom R ≫ evalHom r = 𝟙 R :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => by simp)

/-- A loop has equal values at `0` and `1`. -/
theorem loopHom_evalHom (R : CommAlgCat.{u} k) :
    loopHom R ≫ evalHom (0 : R) = loopHom R ≫ evalHom (1 : R) :=
  CommAlgCat.hom_ext (AlgHom.ext fun f => by
    simpa using UnitCocycle.mem_loopAlgebra.1 f.2)

end Algebras

variable {k : Type u} [Field k]

section Charts

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {E : Type (u + 1)} [Category.{u} E] {F : E ⥤ Scheme.{u}}
  {H : CommAlgCat.{u} k ⥤ Eᵒᵖ} {C : TwoChartCurve k} (T : ChartFamily F H C)

/-- Equal morphisms have equal maps. -/
theorem pointMap_congr {a b : Pseudofunctor.Grothendieck (points F H)} {φ ψ : a ⟶ b} (h : φ = ψ)
    (x : (T.pointBundle a).M) : (T.pointMap φ).map x = (T.pointMap ψ).map x := by
  subst h
  rfl

/-- The map of an idempotent over the identity is the identity on the overlap. -/
theorem pointMap_eq_self {b : Pseudofunctor.Grothendieck (points F H)} (φ : b ⟶ b)
    (hφ : φ ≫ φ = φ) (hbase : φ.base = 𝟙 b.base) (x : (T.pointBundle b).M) :
    (T.pointMap φ).map x = x := by
  have hinj : Function.Injective φ.base.hom := by
    rw [hbase]
    exact fun _ _ h => h
  have h := T.pointMap_comp φ φ x
  rw [pointMap_congr T hφ] at h
  exact (((T.pointMap φ).injective hinj).2.2 h).symm

/-- An identity is idempotent and lies over the identity. -/
theorem grothendieck_id {S : Type (u + 1)} [Category.{u} S]
    {P : LocallyDiscrete S ⥤ᵖ Cat.{u, u + 1}} (b : Pseudofunctor.Grothendieck P) :
    𝟙 b ≫ 𝟙 b = 𝟙 b ∧ (𝟙 b : b ⟶ b).base = 𝟙 b.base :=
  ⟨Category.comp_id _, rfl⟩

/-- The map of an identity is the identity on the overlap. -/
theorem pointMap_id (b : Pseudofunctor.Grothendieck (points F H))
    (x : (T.pointBundle b).M) : (T.pointMap (𝟙 b)).map x = x :=
  pointMap_eq_self T (𝟙 b) (grothendieck_id b).1 (grothendieck_id b).2 x

include T in
/-- The bundle of an automorphism over the identity. -/
theorem exists_iso_of_vertical {R : CommAlgCat.{u} k} {v : (points F H).obj ⟨R⟩}
    (a a' : (⟨R, v⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨R, v⟩)
    (ha : a.base = 𝟙 R) (h : a ≫ a' = 𝟙 _) (h' : a' ≫ a = 𝟙 _) :
    ∃ e : TwoChartCurve.Bundle.Iso (T.pointBundle ⟨R, v⟩) (T.pointBundle ⟨R, v⟩),
      ∀ x, e.equiv x = (T.pointMap a).map x := by
  have id_smul : ∀ (g : (⟨R, v⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨R, v⟩),
      g.base = 𝟙 R → ∀ (A : Type u) [CommRing A] [Algebra k A] (z : R ⊗[k] A),
        TwoChartCurve.paramMap g.base.hom A z = z := by
    intro g hg A _ _ z
    rw [hg]
    simp [TwoChartCurve.paramMap]
  let G := T.pointMap a
  let G' := T.pointMap a'
  have hG : ∀ x, G'.map (G.map x) = x := fun x => by
    rw [← T.pointMap_comp]
    exact (congrArg (fun t => (T.pointMap t).map x) h).trans (pointMap_id T _ x)
  have hG' : ∀ x, G.map (G'.map x) = x := fun x => by
    rw [← T.pointMap_comp]
    exact (congrArg (fun t => (T.pointMap t).map x) h').trans (pointMap_id T _ x)
  let L := T.pointBundle ⟨R, v⟩
  exact ⟨{
    equiv₀ :=
      { toFun := G.map₀
        invFun := G'.map₀
        map_add' := map_add G.map₀
        map_smul' := fun z x => (G.map_smul₀ z x).trans (by rw [id_smul a ha]; rfl)
        left_inv := fun x => L.injective₀ (by rw [← G'.map_ι₀, ← G.map_ι₀, hG])
        right_inv := fun x => L.injective₀ (by rw [← G.map_ι₀, ← G'.map_ι₀, hG']) }
    equiv₁ :=
      { toFun := G.map₁
        invFun := G'.map₁
        map_add' := map_add G.map₁
        map_smul' := fun z x => (G.map_smul₁ z x).trans (by rw [id_smul a ha]; rfl)
        left_inv := fun x => L.injective₁ (by rw [← G'.map_ι₁, ← G.map_ι₁, hG])
        right_inv := fun x => L.injective₁ (by rw [← G.map_ι₁, ← G'.map_ι₁, hG']) }
    equiv :=
      { toFun := G.map
        invFun := G'.map
        map_add' := map_add G.map
        map_smul' := fun z x => (G.map_smul z x).trans (by rw [id_smul a ha]; rfl)
        left_inv := hG
        right_inv := hG' }
    equiv_ι₀ := G.map_ι₀
    equiv_ι₁ := G.map_ι₁ }, fun _ => rfl⟩

include T in
/-- **Every automorphism is the monodromy of a loop**, for bundles on two charts. -/
theorem exists_chart_loop {R : CommAlgCat.{u} k} {v : (points F H).obj ⟨R⟩}
    {b₁ : (points F H).obj ⟨polyObj R⟩}
    (i : (⟨R, v⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨polyObj R, b₁⟩)
    (e₀ e₁ : (⟨polyObj R, b₁⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨R, v⟩)
    (a a' : (⟨R, v⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨R, v⟩)
    (hi : i.base = constHom R) (h₀ : e₀.base = evalHom (0 : R)) (h₁ : e₁.base = evalHom (1 : R))
    (hi₀ : i ≫ e₀ = 𝟙 _) (hi₁ : i ≫ e₁ = 𝟙 _)
    (ha : a.base = 𝟙 R) (h : a ≫ a' = 𝟙 _) (h' : a' ≫ a = 𝟙 _) :
    ∃ (v' : (points F H).obj ⟨loopObj R⟩)
      (χ : (⟨loopObj R, v'⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨polyObj R, b₁⟩),
      χ.base = loopHom R ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a := by
  have cast : ∀ {b c : Pseudofunctor.Grothendieck (points F H)} (φ : b ⟶ c)
      (f : b.base ⟶ c.base), φ.base = f →
      ∃ G : TwoChartCurve.Bundle.SemilinearMap f.hom (T.pointBundle b) (T.pointBundle c),
        ∀ x, G.map x = (T.pointMap φ).map x := fun φ f hf => by
    subst hf
    exact ⟨T.pointMap φ, fun _ => rfl⟩
  obtain ⟨I, hI⟩ := cast i _ hi
  obtain ⟨E₀, hE₀⟩ := cast e₀ _ h₀
  obtain ⟨E₁, hE₁⟩ := cast e₁ _ h₁
  have hIE : ∀ (e : (⟨polyObj R, b₁⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨R, v⟩),
      i ≫ e = 𝟙 _ → ∀ x, (T.pointMap e).map ((T.pointMap i).map x) = x := fun e he x => by
    rw [← T.pointMap_comp]
    exact (congrArg (fun t => (T.pointMap t).map x) he).trans (pointMap_id T _ x)
  obtain ⟨α, hα⟩ := exists_iso_of_vertical T a a' ha h h'
  obtain ⟨L, G, hG⟩ := exists_loopBundle I E₀ E₁
    (fun x => by rw [hE₀, hI]; exact hIE e₀ hi₀ x) (fun x => by rw [hE₁, hI]; exact hIE e₁ hi₁ x) α
  obtain ⟨L', χ, e, hχ, hχm⟩ := T.exists_point_of_semilinearMap (b := ⟨polyObj R, b₁⟩)
    (R := loopObj R) (loopHom R) L G
  refine ⟨⟨⟨L'.1, L'.2⟩⟩, χ, hχ, T.ext_of_pointMap ?_ fun x => ?_⟩
  · change χ.base ≫ e₁.base = (χ.base ≫ e₀.base) ≫ a.base
    rw [hχ, h₀, h₁, ha, Category.comp_id, loopHom_evalHom]
  · rw [T.pointMap_comp, T.pointMap_comp, T.pointMap_comp, hχm, ← hE₀, ← hE₁, hG, hα]

end Charts

/-- **Every automorphism is the monodromy of a loop**, for the prestack of a pseudofunctor with
loops for the automorphisms over identities. -/
theorem exists_prestack_loop_of {P : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
    (hP : ∀ R, IsGroupoid (P.obj R))
    (hloop : ∀ {R : CommAlgCat.{u} k} {v : P.obj ⟨R⟩} {b₁ : P.obj ⟨polyObj R⟩}
      (i : (⟨R, v⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨polyObj R, b₁⟩)
      (e₀ e₁ : (⟨polyObj R, b₁⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨R, v⟩)
      (a a' : (⟨R, v⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨R, v⟩),
      i.base = constHom R → e₀.base = evalHom (0 : R) → e₁.base = evalHom (1 : R) →
      i ≫ e₀ = 𝟙 _ → i ≫ e₁ = 𝟙 _ → a.base = 𝟙 R → a ≫ a' = 𝟙 _ → a' ≫ a = 𝟙 _ →
      ∃ (v' : P.obj ⟨loopObj R⟩)
        (χ : (⟨loopObj R, v'⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨polyObj R, b₁⟩),
        χ.base = loopHom R ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a)
    {R : CommAlgCat.{u} k} {b : (ClassicalPrestack.ofPseudofunctor P hP).obj}
    (hb : (ClassicalPrestack.ofPseudofunctor P hP).p.obj b = R) (a : b ⟶ b)
    (ha : (ClassicalPrestack.ofPseudofunctor P hP).p.map a = 𝟙 _) :
    let N := ClassicalPrestack.ofPseudofunctor P hP
    ∃ (b₁ b' : N.obj) (hb₁ : N.p.obj b₁ = polyObj R)
      (hb' : N.p.obj b' = loopObj R) (i : b ⟶ b₁) (e₀ e₁ : b₁ ⟶ b) (χ : b' ⟶ b₁),
      N.p.map i = eqToHom hb ≫ constHom R ≫ eqToHom hb₁.symm ∧
      N.p.map e₀ = eqToHom hb₁ ≫ evalHom (0 : R) ≫ eqToHom hb.symm ∧
      N.p.map e₁ = eqToHom hb₁ ≫ evalHom (1 : R) ≫ eqToHom hb.symm ∧
      N.p.map χ = eqToHom hb' ≫ loopHom R ≫ eqToHom hb₁.symm ∧
      i ≫ e₀ = 𝟙 b ∧ i ≫ e₁ = 𝟙 b ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a := by
  intro N
  subst hb
  let R := N.p.obj b
  let b₁ : N.obj := ⟨polyObj R, (P.map (constHom R).toLoc).toFunctor.obj b.fiber⟩
  let i : b ⟶ b₁ := { base := constHom R, fiber := 𝟙 _ }
  have key : ∀ r : R, ∃ e : b₁ ⟶ b, N.p.map e = evalHom r ∧ i ≫ e = 𝟙 b := fun r => by
    have hr : N.p.map i ≫ evalHom r = N.p.map (𝟙 b) := by
      rw [CategoryTheory.Functor.map_id]
      exact constHom_evalHom r
    obtain ⟨e, he, -⟩ := ClassicalPrestack.existsUnique_factor N (a := b) (b := b₁)
      i (𝟙 b) (evalHom r) hr
    exact ⟨e, he⟩
  obtain ⟨e₀, he₀, hie₀⟩ := key 0
  obtain ⟨e₁, he₁, hie₁⟩ := key 1
  have : IsIso (N.p.map a) := ha.symm ▸ inferInstance
  have := N.isStronglyCocartesian a
  have : IsIso a := Functor.IsStronglyCocartesian.isIso_of_base_isIso N.p (N.p.map a) a
  obtain ⟨a', haa', ha'a⟩ : ∃ a', a ≫ a' = 𝟙 b ∧ a' ≫ a = 𝟙 b :=
    ⟨inv a, IsIso.hom_inv_id a, IsIso.inv_hom_id a⟩
  obtain ⟨v', χ, hχ, hχe⟩ := hloop (R := R) (v := b.fiber)
    (b₁ := b₁.fiber) i e₀ e₁ a a' rfl he₀ he₁ hie₀ hie₁ ha haa' ha'a
  refine ⟨b₁, ⟨loopObj R, v'⟩, rfl, rfl, i, e₀, e₁, χ, ?_, ?_, ?_, ?_, hie₀, hie₁, hχe⟩
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact he₀.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact he₁.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact hχ.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

section Charts

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- **Every automorphism is the monodromy of a loop**, for a pseudofunctor that is that of line
bundles on two charts. -/
theorem exists_prestack_loop {k : Type u} [fld : Field k] {E : Type (u + 1)} [Category.{u} E]
    {F : E ⥤ Scheme.{u}} {H : CommAlgCat.{u} k ⥤ Eᵒᵖ} {C : TwoChartCurve k}
    (T : ChartFamily F H C) (hF : ∀ R, IsGroupoid ((points F H).obj R)) {inst : CommRing k}
    (hinst : inst = fld.toCommRing) {N : @ClassicalPrestack.{u} k inst}
    (hN : HEq N (@ClassicalPrestack.ofPseudofunctor.{u} k fld.toCommRing (points F H) hF))
    {R : @CommAlgCat.{u} k inst} {b : N.obj} (hb : N.p.obj b = R) (a : b ⟶ b)
    (ha : N.p.map a = 𝟙 _) :
    ∃ (b₁ b' : N.obj) (hb₁ : N.p.obj b₁ = polyObj R)
      (hb' : N.p.obj b' = loopObj R) (i : b ⟶ b₁) (e₀ e₁ : b₁ ⟶ b) (χ : b' ⟶ b₁),
      N.p.map i = eqToHom hb ≫ constHom R ≫ eqToHom hb₁.symm ∧
      N.p.map e₀ = eqToHom hb₁ ≫ evalHom (0 : R) ≫ eqToHom hb.symm ∧
      N.p.map e₁ = eqToHom hb₁ ≫ evalHom (1 : R) ≫ eqToHom hb.symm ∧
      N.p.map χ = eqToHom hb' ≫ loopHom R ≫ eqToHom hb₁.symm ∧
      i ≫ e₀ = 𝟙 b ∧ i ≫ e₁ = 𝟙 b ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a := by
  subst hinst
  obtain rfl := eq_of_heq hN
  exact exists_prestack_loop_of hF
    (fun i e₀ e₁ a a' => exists_chart_loop T i e₀ e₁ a a') hb a ha

end Charts

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Every automorphism of a line bundle on a curve is the monodromy of a loop.** -/
theorem exists_picard_loop {R : CommAlgCat.{u} k} {b : (picardPrestack X).obj}
    (hb : (picardPrestack X).p.obj b = R) (a : b ⟶ b) (ha : (picardPrestack X).p.map a = 𝟙 _) :
    ∃ (b₁ b' : (picardPrestack X).obj) (hb₁ : (picardPrestack X).p.obj b₁ = polyObj R)
      (hb' : (picardPrestack X).p.obj b' = loopObj R) (i : b ⟶ b₁) (e₀ e₁ : b₁ ⟶ b) (χ : b' ⟶ b₁),
      (picardPrestack X).p.map i = eqToHom hb ≫ constHom R ≫ eqToHom hb₁.symm ∧
      (picardPrestack X).p.map e₀ = eqToHom hb₁ ≫ evalHom (0 : R) ≫ eqToHom hb.symm ∧
      (picardPrestack X).p.map e₁ = eqToHom hb₁ ≫ evalHom (1 : R) ≫ eqToHom hb.symm ∧
      (picardPrestack X).p.map χ = eqToHom hb' ≫ loopHom R ≫ eqToHom hb₁.symm ∧
      i ≫ e₀ = 𝟙 b ∧ i ≫ e₁ = 𝟙 b ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact exists_prestack_loop (curveChartFamily C) (isGroupoid_picardPoints X)
    (inst := @CommRingCat.instCommRingObjForgetRingHomCarrier (CommRingCat.of k))
    rfl (N := picardPrestack X) HEq.rfl hb a ha

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Two points over one algebra are a pair. -/
theorem exists_picardSquare_obj {R : CommAlgCat.{u} k} (b c : (picardPrestack X).obj)
    (hb : (picardPrestack X).p.obj b = R) (hc : (picardPrestack X).p.obj c = R) :
    ∃ P : (picardSquare X).obj,
      (picardSquareFst X).obj P = b ∧ (picardSquareSnd X).obj P = c := by
  have h := hb.trans hc.symm
  exact ⟨⟨b, c, eqToIso h, IsHomLift.of_fac' (𝟭 _) _ _ rfl h.symm
    ((Category.id_comp _).trans (Category.id_comp _)).symm⟩, rfl, rfl⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Two morphisms over one map of algebras are a morphism of pairs. -/
theorem exists_picardSquare_hom {P Q : (picardSquare X).obj}
    (f : (picardSquareFst X).obj P ⟶ (picardSquareFst X).obj Q)
    (g : (picardSquareSnd X).obj P ⟶ (picardSquareSnd X).obj Q)
    (h : (picardPrestack X).p.map g =
      eqToHom P.base_eq ≫ (picardPrestack X).p.map f ≫ eqToHom Q.base_eq.symm) :
    ∃ m : P ⟶ Q, (picardSquareFst X).map m = f ∧ (picardSquareSnd X).map m = g := by
  have iso : ∀ Z : (picardSquare X).obj, Z.iso.hom = eqToHom Z.base_eq.symm := fun Z =>
    (@IsHomLift.fac' _ _ _ _ (ClassicalPrestack.base k).p _ _ _ _ (𝟙 _) Z.iso.hom
      Z.isHomLift).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  refine ⟨⟨f, g, ?_⟩, rfl, rfl⟩
  change (picardPrestack X).p.map f ≫ Q.iso.hom = P.iso.hom ≫ (picardPrestack X).p.map g
  rw [iso Q, iso P]
  exact ((congrArg (eqToHom P.base_eq.symm ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (picardPrestack X).p.map f ≫ eqToHom Q.base_eq.symm)
      (eqToHom_trans P.base_eq.symm P.base_eq)).trans (Category.id_comp _)))).symm

/-- A monodromy holds when it holds under two jointly faithful morphisms of prestacks. -/
theorem monodromy_of_components {k : Type u} [CommRing k] {N Y Z : ClassicalPrestack.{u} k}
    (π₁ : N.toBasedCategory ⥤ᵇ Y.toBasedCategory) (π₂ : N.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (hext : ∀ {A B : N.obj} (f g : A ⟶ B), π₁.map f = π₁.map g → π₂.map f = π₂.map g → f = g)
    {P Q S : N.obj} (χ : S ⟶ Q) (f g : Q ⟶ P) (a : P ⟶ P)
    {χ₁ : π₁.obj S ⟶ π₁.obj Q} {f₁ g₁ : π₁.obj Q ⟶ π₁.obj P}
    {χ₂ : π₂.obj S ⟶ π₂.obj Q} {f₂ g₂ : π₂.obj Q ⟶ π₂.obj P}
    (hχ : π₁.map χ = χ₁) (hf : π₁.map f = f₁) (hg : π₁.map g = g₁) (hχ' : π₂.map χ = χ₂)
    (hf' : π₂.map f = f₂) (hg' : π₂.map g = g₂) (h : χ₁ ≫ g₁ = (χ₁ ≫ f₁) ≫ π₁.map a)
    (h' : χ₂ ≫ g₂ = (χ₂ ≫ f₂) ≫ π₂.map a) : χ ≫ g = (χ ≫ f) ≫ a := by
  subst hχ hf hg hχ' hf' hg'
  refine hext _ _ ?_ ?_
  · simpa only [Functor.map_comp] using h
  · simpa only [Functor.map_comp] using h'

/-- A composite is the identity when it is under two jointly faithful morphisms of prestacks. -/
theorem comp_eq_id_of_components {k : Type u} [CommRing k] {N Y Z : ClassicalPrestack.{u} k}
    (π₁ : N.toBasedCategory ⥤ᵇ Y.toBasedCategory) (π₂ : N.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (hext : ∀ {A B : N.obj} (f g : A ⟶ B), π₁.map f = π₁.map g → π₂.map f = π₂.map g → f = g)
    {P Q : N.obj} (f : P ⟶ Q) (g : Q ⟶ P) {a : π₁.obj P ⟶ π₁.obj Q} {b : π₁.obj Q ⟶ π₁.obj P}
    {c : π₂.obj P ⟶ π₂.obj Q} {d : π₂.obj Q ⟶ π₂.obj P}
    (hf : π₁.map f = a) (hg : π₁.map g = b) (hf' : π₂.map f = c) (hg' : π₂.map g = d)
    (h : a ≫ b = 𝟙 _) (h' : c ≫ d = 𝟙 _) : f ≫ g = 𝟙 P := by
  subst hf hg hf' hg'
  refine hext _ _ ?_ ?_
  · simpa only [Functor.map_comp, CategoryTheory.Functor.map_id] using h
  · simpa only [Functor.map_comp, CategoryTheory.Functor.map_id] using h'

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Morphisms of pairs with equal components are equal. -/
theorem picardSquare_hom_ext {P Q : (picardSquare X).obj} (f g : P ⟶ Q)
    (h : (picardSquareFst X).map f = (picardSquareFst X).map g)
    (h' : (picardSquareSnd X).map f = (picardSquareSnd X).map g) : f = g :=
  ClassicalPrestack.FiberProductPoint.Hom.ext h h'

/-- **Every automorphism of a pair of line bundles is the monodromy of a loop.** -/
theorem exists_picardSquare_loop {P : (picardSquare X).obj} (a : P ⟶ P)
    (ha : (picardSquare X).p.map a = 𝟙 _) :
    ∃ (P₁ P' : (picardSquare X).obj)
      (_ : (picardSquare X).p.obj P₁ = polyObj ((picardSquare X).p.obj P))
      (_ : (picardSquare X).p.obj P' = loopObj ((picardSquare X).p.obj P))
      (i : P ⟶ P₁) (e₀ e₁ : P₁ ⟶ P) (χ : P' ⟶ P₁),
      (∃ h : (picardSquare X).p.obj P₁ = polyObj ((picardSquare X).p.obj P),
        (picardSquare X).p.map i = constHom _ ≫ eqToHom h.symm) ∧
      i ≫ e₀ = 𝟙 P ∧ i ≫ e₁ = 𝟙 P ∧ χ ≫ e₁ = (χ ≫ e₀) ≫ a := by
  have ha₂ : (picardPrestack X).p.map a.snd = 𝟙 _ := by
    have h := Functor.congr_hom (picardSquareSnd X).w a
    refine h.trans ?_
    rw [ha]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
  obtain ⟨b₁, b', hb₁, hb', i, e₀, e₁, χ, hi, h₀, h₁, hχ, hi₀, hi₁, hmon⟩ :=
    exists_picard_loop (k := k) (X := X) (R := (picardSquare X).p.obj P)
      (b := (picardSquareFst X).obj P) rfl ((picardSquareFst X).map a) ha
  obtain ⟨c₁, c', hc₁, hc', j, d₀, d₁, ψ, hj, hd₀, hd₁, hψ, hj₀, hj₁, hmon'⟩ :=
    exists_picard_loop (k := k) (X := X) (R := (picardSquare X).p.obj P)
      (b := (picardSquareSnd X).obj P) P.base_eq ((picardSquareSnd X).map a) ha₂
  obtain ⟨P₁, rfl, rfl⟩ := exists_picardSquare_obj b₁ c₁ hb₁ hc₁
  obtain ⟨P', rfl, rfl⟩ := exists_picardSquare_obj b' c' hb' hc'
  obtain ⟨I, hI₁, hI₂⟩ := exists_picardSquare_hom (P := P) (Q := P₁) i j
    (hj.trans (eqToHom_conj_eq rfl hb₁ P.base_eq hc₁ hi _ _))
  obtain ⟨E₀, hE₀, hE₀'⟩ := exists_picardSquare_hom (P := P₁) (Q := P) e₀ d₀
    (hd₀.trans (eqToHom_conj_eq hb₁ rfl hc₁ P.base_eq h₀ _ _))
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_picardSquare_hom (P := P₁) (Q := P) e₁ d₁
    (hd₁.trans (eqToHom_conj_eq hb₁ rfl hc₁ P.base_eq h₁ _ _))
  obtain ⟨Q, hQ, hQ'⟩ := exists_picardSquare_hom (P := P') (Q := P₁) χ ψ
    (hψ.trans (eqToHom_conj_eq hb' hb₁ hc' hc₁ hχ _ _))
  exact ⟨P₁, P', hb₁, hb', I, E₀, E₁, Q,
    ⟨hb₁, ((congrArg (picardPrestack X).p.map hI₁).trans hi).trans (Category.id_comp _)⟩,
    comp_eq_id_of_components (picardSquareFst X) (picardSquareSnd X) picardSquare_hom_ext
      I E₀ hI₁ hE₀ hI₂ hE₀' hi₀ hj₀,
    comp_eq_id_of_components (picardSquareFst X) (picardSquareSnd X) picardSquare_hom_ext
      I E₁ hI₁ hE₁ hI₂ hE₁' hi₁ hj₁,
    monodromy_of_components (picardSquareFst X) (picardSquareSnd X) picardSquare_hom_ext
      Q E₀ E₁ a hQ hE₀ hE₁ hQ' hE₀' hE₁' hmon hmon'⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
