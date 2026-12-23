import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Character
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas

/-!
# The closed forms of a line on the stack of bundles and of its root

A line on the stack of bundles with a generator at a bundle gives a closed form on the Atiyah
algebra of the restriction of the bundle to two charts: a map moved by `ε x` multiplies the image of
the generator by `1 + ε χ x`. A generator of a square root of the line gives half of the form of its
square.

## Main definitions

* `SatakeTheory.CoarseFunctor.lineForm`: the closed form of a generator of a line.
* `SatakeTheory.CoarseFunctor.rootForm`: the closed form of a generator of a square root of the line.

## Main results

* `SatakeTheory.CoarseFunctor.map_eq_lineForm_smul`: the image of the generator under a moved map.
* `SatakeTheory.CoarseFunctor.map_lineForm`, `SatakeTheory.CoarseFunctor.map_rootForm`: naturality.
* `SatakeTheory.CoarseFunctor.base_eq_rootForm_sub_mul`: the quotient of two generators of a root.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (ChartFamily)

namespace SatakeTheory.CoarseFunctor

section Line

variable {k : Type u} [CommRing k] {X : DerivedGeometry.ClassicalPrestack k} (L : StackLine X)
  {a b c : X.obj} {ω : L.module a}

/-- The elements of an invertible module are unique multiples of a generator. -/
theorem existsUnique_smul_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] {e : M} (he : Submodule.span R {e} = ⊤) (x : M) :
    ∃! r : R, r • e = x :=
  (Module.Invertible.bijective_of_surjective (f := LinearMap.toSpanSingleton R M e) fun _ =>
    Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top)).existsUnique x

/-- The unit by which two images of a generator of a line differ. -/
def lineRatio (hω : Submodule.span (X.p.obj a) {ω} = ⊤) (f g : a ⟶ b) : X.p.obj b :=
  (existsUnique_smul_eq (span_singleton_map_eq_top L hω g) (L.map f ω)).choose

variable {L} (hω : Submodule.span (X.p.obj a) {ω} = ⊤)

theorem lineRatio_smul (f g : a ⟶ b) : lineRatio L hω f g • L.map g ω = L.map f ω :=
  (existsUnique_smul_eq (span_singleton_map_eq_top L hω g) (L.map f ω)).choose_spec.1

theorem eq_lineRatio {f g : a ⟶ b} {r : X.p.obj b} (h : r • L.map g ω = L.map f ω) :
    r = lineRatio L hω f g :=
  (existsUnique_smul_eq (span_singleton_map_eq_top L hω g) (L.map f ω)).choose_spec.2 r h

theorem lineRatio_self (f : a ⟶ b) : lineRatio L hω f f = 1 :=
  (eq_lineRatio hω (one_smul _ _)).symm

theorem lineRatio_mul (f g h : a ⟶ b) :
    lineRatio L hω f g * lineRatio L hω g h = lineRatio L hω f h :=
  eq_lineRatio hω (by rw [mul_smul, lineRatio_smul, lineRatio_smul])

theorem map_lineRatio (f g : a ⟶ b) (t : b ⟶ c) :
    (X.p.map t).hom (lineRatio L hω f g) = lineRatio L hω (f ≫ t) (g ≫ t) :=
  eq_lineRatio hω (by rw [L.map_comp, L.map_comp, ← L.map_smul, lineRatio_smul])

/-- The units of the image of a generator. -/
theorem lineRatio_map (i : a ⟶ b) (f g : b ⟶ c) :
    lineRatio L (span_singleton_map_eq_top L hω i) f g = lineRatio L hω (i ≫ f) (i ≫ g) :=
  eq_lineRatio hω (by rw [L.map_comp, L.map_comp, lineRatio_smul])

/-- The units of a multiple of a generator. -/
theorem mul_lineRatio_eq {ω' : L.module a} (hω' : Submodule.span (X.p.obj a) {ω'} = ⊤)
    {v : X.p.obj a} (hv : v • ω' = ω) (f g : a ⟶ b) :
    (X.p.map g).hom v * lineRatio L hω f g = (X.p.map f).hom v * lineRatio L hω' f g := by
  have h : ∀ f : a ⟶ b, L.map f ω = (X.p.map f).hom v • L.map f ω' := fun f => by
    rw [← L.map_smul, hv]
  refine (existsUnique_smul_eq (span_singleton_map_eq_top L hω' g) (L.map f ω)).unique ?_ ?_
  · rw [mul_comm, mul_smul, ← h, lineRatio_smul]
  · rw [mul_smul, lineRatio_smul, ← h]

end Line

open Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {a b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

namespace Presentation.Restriction

/-- The restrictions of a bundle as a family. -/
abbrev obj (B : Restriction C b) : ChartFamily H C.toTwoChartCurve := ⟨b.algebra, B.family⟩

/-- The map of the restrictions, as a map of families. -/
def arrow (A : Restriction C a) (B : Restriction C b) (m : a ⟶ b) : A.obj ⟶ B.obj :=
  ⟨m.map, A.hom B m⟩

theorem arrow_comp (A : Restriction C a) (B : Restriction C b) (D : Restriction C d) (f : a ⟶ b)
    (g : b ⟶ d) : A.arrow D (f ≫ g) = A.arrow B f ≫ B.arrow D g :=
  ChartFamily.hom_ext_of_agrees <|
    (congrArg (TwoChartTorsor.Hom.Agrees · _) (A.hom_comp B D f g)).mpr
      (TwoChartTorsor.Hom.agrees_rfl _)

theorem arrow_bijective (A : Restriction C a) (B : Restriction C b) :
    Function.Bijective (A.arrow B) := by
  refine ⟨fun m m' h => ?_, fun g => ?_⟩
  · obtain ⟨f, t⟩ := m
    obtain ⟨f', t'⟩ := m'
    obtain rfl : f = f' := congrArg ChartFamily.Map.base h
    exact A.eq_of_hom_eq B (eq_of_heq (ChartFamily.Map.mk.inj h).2)
  · obtain ⟨f, φ⟩ := g
    obtain ⟨t, h⟩ := A.exists_hom_eq B φ
    exact ⟨⟨f, t⟩, congrArg (ChartFamily.Map.mk f) h⟩

/-- Every family is the restriction of a bundle. -/
theorem exists_obj_eq (c : ChartFamily H C.toTwoChartCurve) :
    ∃ (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (B : Restriction C b), B.obj = c :=
  let ⟨E, q₀, q₁, h⟩ := exists_isRealisation_torsor c.family
  ⟨⟨c.base, E⟩, ⟨c.family, q₀, q₁, h⟩, rfl⟩

end Presentation.Restriction

variable {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- The units by which the images of a generator of a line at a bundle differ. -/
theorem exists_unitCocycle (B : Restriction C b) {ω : L.module b}
    (hω : Submodule.span ((bunStack X _).p.obj b) {ω} = ⊤) :
    ∃ ρ : UnitCocycle B.obj, ∀ {d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (D : Restriction C d) (f g : b ⟶ d),
      ρ.ratio (B.arrow D f) (B.arrow D g) = lineRatio L hω f g := by
  choose E q₀ q₁ hE using fun d : ChartFamily H C.toTwoChartCurve =>
    exists_isRealisation_torsor (C := C) d.family
  let p (d : ChartFamily H C.toTwoChartCurve) :
      BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨d.base, E d⟩
  let D (d : ChartFamily H C.toTwoChartCurve) : Restriction C (p d) :=
    ⟨d.family, q₀ d, q₁ d, hE d⟩
  choose l hl using fun {d : ChartFamily H C.toTwoChartCurve} (F : B.obj ⟶ d) =>
    (B.arrow_bijective (D d)).surjective F
  refine ⟨⟨fun F G => lineRatio L hω (l F) (l G), fun F => lineRatio_self hω _,
    fun F G F' => lineRatio_mul hω _ _ _, fun {d d'} t F G => ?_⟩, fun {d} D' f g => ?_⟩
  · obtain ⟨t', ht'⟩ := ((D d).arrow_bijective (D d')).surjective t
    have hlt : ∀ F : B.obj ⟶ d, l (F ≫ t) = l F ≫ t' := fun F =>
      (B.arrow_bijective (D d')).injective
        ((hl _).trans ((B.arrow_comp (D d) (D d') _ _).trans (by rw [hl, ht'])).symm)
    subst ht'
    exact (map_lineRatio hω (l F) (l G) t').trans
      (congrArg₂ (lineRatio L hω) (hlt F) (hlt G)).symm
  · obtain ⟨t', ht'⟩ := ((D D'.obj).arrow_bijective D').surjective (𝟙 D'.obj)
    have hlt : ∀ f : b ⟶ d, l (B.arrow D' f) ≫ t' = f := fun f =>
      (B.arrow_bijective D').injective
        ((B.arrow_comp (D D'.obj) D' _ _).trans (by rw [hl, ht', Category.comp_id]))
    have ht : t'.map = 𝟙 d.algebra := congrArg ChartFamily.Map.base ht'
    refine Eq.trans ?_ ((map_lineRatio hω (l (B.arrow D' f)) (l (B.arrow D' g)) t').trans
      (congrArg₂ (lineRatio L hω) (hlt f) (hlt g)))
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ht) _).symm

/-- The units by which the images of a generator of a line at a bundle differ. -/
def lineCocycle (B : Restriction C b) {ω : L.module b}
    (hω : Submodule.span ((bunStack X _).p.obj b) {ω} = ⊤) : UnitCocycle B.obj :=
  (exists_unitCocycle B hω).choose

theorem lineCocycle_ratio (B : Restriction C b) {ω : L.module b}
    (hω : Submodule.span ((bunStack X _).p.obj b) {ω} = ⊤) (D : Restriction C d) (f g : b ⟶ d) :
    (lineCocycle B hω).ratio (B.arrow D f) (B.arrow D g) = lineRatio L hω f g :=
  (exists_unitCocycle B hω).choose_spec D f g

/-- **The closed form of a generator of a line** on the Atiyah algebra of a bundle. -/
def lineForm (B : Restriction C b) {ω : L.module b}
    (hω : Submodule.span ((bunStack X _).p.obj b) {ω} = ⊤) :
    closedForms b.algebra (Atiyah B.family) :=
  ⟨(lineCocycle B hω).character (𝟙 B.obj), (lineCocycle B hω).character_lie⟩

variable (B : Restriction C b) (D : Restriction C d) {ω : L.module b}
  (hω : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b) {ω} = ⊤)

set_option backward.isDefEq.respectTransparency false in
/-- **The image of a generator under a moved map.** -/
theorem map_eq_lineForm_smul {φ ψ : b ⟶ d} {ε : d.algebra} (hε : ε * ε = 0)
    {x : Atiyah B.family}
    (h : IsShift (ε • FamilyDerivation.ofSource (B.hom D φ) x) (B.hom D ψ)) :
    L.map ψ ω = (1 + ε * φ.map.hom ((lineForm B hω).1 x)) • L.map φ ω := by
  have h₁ := (lineCocycle B hω).ratio_eq (φ := 𝟙 B.obj) (B.arrow D φ) hε (x := x)
    (F := B.arrow D ψ) h
  rw [Category.id_comp, lineCocycle_ratio] at h₁
  exact (lineRatio_smul hω ψ φ).symm.trans (congrArg (· • L.map φ ω) h₁)

/-- The units of the image of a generator. -/
theorem lineCocycle_map (f : b ⟶ d) : lineCocycle D (span_singleton_map_eq_top L hω f) =
    (lineCocycle B hω).push (B.arrow D f) := by
  refine UnitCocycle.ext (funext fun c => funext fun F => funext fun G => ?_)
  obtain ⟨e, E, rfl⟩ := Restriction.exists_obj_eq c
  obtain ⟨F, rfl⟩ := (D.arrow_bijective E).surjective F
  obtain ⟨G, rfl⟩ := (D.arrow_bijective E).surjective G
  change _ = (lineCocycle B hω).ratio (_ ≫ _) (_ ≫ _)
  rw [← B.arrow_comp, ← B.arrow_comp, lineCocycle_ratio, lineCocycle_ratio]
  exact lineRatio_map hω f F G

/-- The closed form of a generator is natural. -/
theorem map_lineForm (f : b ⟶ d) {x : Atiyah B.family} {x' : Atiyah D.family}
    (h : FamilyDerivation.ofSource (B.hom D f) x = FamilyDerivation.ofTarget (B.hom D f) x') :
    f.map.hom ((lineForm B hω).1 x) = (lineForm D (span_singleton_map_eq_top L hω f)).1 x' := by
  have h₁ := (lineCocycle B hω).character_postcomp (𝟙 B.obj) (B.arrow D f) x
  have h₂ := (lineCocycle B hω).character_push (B.arrow D f) (𝟙 D.obj) x'
  rw [← lineCocycle_map] at h₂
  exact h₁.symm.trans
    ((congrArg ((lineCocycle B hω).character (B.arrow D f)) h).trans h₂.symm)

/-- **The closed forms of a generator and of its multiple by `v`.** -/
theorem mul_lineForm_eq {ω' : L.module b}
    (hω' : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b) {ω'} = ⊤)
    {v : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b} (hv : v • ω' = ω)
    (x : Atiyah B.family) :
    HMul.hMul (α := b.algebra) v ((lineForm B hω).1 x) =
      HMul.hMul (α := b.algebra) v ((lineForm B hω').1 x) + x.base v :=
  UnitCocycle.character_eq_add (v := v) (ρ := lineCocycle B hω') (ρ' := lineCocycle B hω)
    (fun {c} F G => by
      obtain ⟨e, E, rfl⟩ := Restriction.exists_obj_eq c
      obtain ⟨F, rfl⟩ := (B.arrow_bijective E).surjective F
      obtain ⟨G, rfl⟩ := (B.arrow_bijective E).surjective G
      rw [lineCocycle_ratio, lineCocycle_ratio]
      exact mul_lineRatio_eq hω hω' hv F G) (𝟙 B.obj) x

section Root

variable {P Q : SquareRootPoint L} {δ : P.root} (A : Restriction C P.point)
  (A' : Restriction C Q.point)
  (hδ : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point) {δ} = ⊤)

/-- **The closed form of a generator of a square root of a line** is half of that of its square. -/
def rootForm : closedForms P.point.algebra (Atiyah A.family) :=
  ⟨(2⁻¹ : k) • (lineForm A (span_square_self P hδ)).1, fun x y => by
    simp only [LinearMap.smul_apply, (lineForm A (span_square_self P hδ)).2 x y, smul_sub,
      LieModule.lie_smul]⟩

/-- The closed form of a generator of a root is natural. -/
theorem map_rootForm (f : P ⟶ Q) {x : Atiyah A.family} {x' : Atiyah A'.family}
    (h : FamilyDerivation.ofSource (A.hom A' f.point) x =
      FamilyDerivation.ofTarget (A.hom A' f.point) x') :
    f.point.map.hom ((rootForm A hδ).1 x) = (rootForm A' (span_root_eq_top f hδ)).1 x' := by
  have key : ∀ {ω ω' : L.module Q.point} (hω) (hω'), ω = ω' →
      lineForm A' (ω := ω) hω = lineForm A' (ω := ω') hω' := by
    rintro ω _ hω hω' rfl
    rfl
  refine (map_smul f.point.map.hom (2⁻¹ : k) _).trans (congrArg ((2⁻¹ : k) • ·) ?_)
  exact (map_lineForm A A' (span_square_self P hδ) f.point h).trans
    (congrArg (fun χ => χ.1 x') (key _ _ (f.map_square δ δ)))

/-- The quotient of two numbers from that of their squares. -/
theorem eq_half_sub_mul {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
    {u a b y : S} (hu : IsUnit u) (h : u * u * a = u * u * b + (u * y + u * y)) :
    y = ((2⁻¹ : k) • a - (2⁻¹ : k) • b) * u := by
  have h2 : algebraMap k S 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap k S) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  refine hu.mul_left_cancel ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  linear_combination -(algebraMap k S 2⁻¹) * h - u * y * h2

/-- **The closed forms of two generators of a root** differ by the logarithmic derivative of their
quotient. -/
theorem base_eq_rootForm_sub_mul [CharZero k] {δ' : P.root}
    (hδ' : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point)
      {δ'} = ⊤)
    {u : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point} (hu : u • δ' = δ)
    (x : Atiyah A.family) :
    x.base u = HMul.hMul (β := P.point.algebra) ((rootForm A hδ).1 x - (rootForm A hδ').1 x) u := by
  have hunit : IsUnit u := by
    obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := δ'))
    rw [← mul_smul] at hu
    exact .of_mul_eq_one v ((existsUnique_smul_eq hδ δ).unique hu (one_smul _ _))
  have hsq : (u * u) • P.square δ' δ' = P.square δ δ := by
    rw [← hu, map_smul, LinearMap.map_smul₂, mul_smul]
  exact eq_half_sub_mul hunit ((mul_lineForm_eq A (span_square_self P hδ)
    (span_square_self P hδ') hsq x).trans (congrArg (_ + ·) (x.leibniz u u)))

end Root

end SatakeTheory.CoarseFunctor

end
