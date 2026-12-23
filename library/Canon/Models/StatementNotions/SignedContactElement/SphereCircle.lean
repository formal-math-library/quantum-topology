/-
The contact diagram of the product of the sphere and the circle with two crossings.
-/
import Canon.Lemmas.StatementNotions.ContactElement.AnnulusManifold
import Canon.Lemmas.StatementNotions.SignedContactElement.TwoGenerators
import Canon.Models.StatementNotions.ContactElement.AnnulusDiagram
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.StatementNotions.SignedContactElement

/-!
# The two crossings of the contact diagram of `S² × S¹`

The open book of `S² × S¹` with annular pages has a contact diagram of genus one with two crossings.
The two discs between them cancel modulo two and, for one system of orientations, over the integers.
So the groups are `(ℤ/2)²` and `ℤ²`.

## Main definitions

* `StatementNotions.SphereCircle.IsCancelling n o x y`: the two generators of the diagram have no
  differential, and a disc that misses the basepoint leads from the one to the other.

## Main results

* `StatementNotions.SphereCircle.exists_isCancelling`: the contact diagram of the annulus is of this
  kind, and the second crossing is its distinguished generator.
* `StatementNotions.SphereCircle.exists_contactDiagram`: its group over the integers.
-/

open scoped Manifold ContDiff Polynomial
open Set hiding inclusion
open HeegaardFloer FloerAnalysis FurtherTheory.OrientationSystems
open FurtherTheory.OrientationSystems.SphereCircle
open FloerTheory.SphereCircleVertex (based torusBasepoint_notMem upperRegion)
open FurtherProofs.OpenBook (IsHomogeneousModulo)
open StatementNotions.StepParity (parity diskCoefficient)

noncomputable section

namespace StatementNotions.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The coefficients of the differential modulo two. -/
abbrev twoCoefficient {X : BasedThreeManifold} {s : X.SpinClass} (n : FloerVertex X .hat s)
    (x y : n.diagram.spinGenerators s) (k : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
    n.diagram.basepoint n.path x.1.1 y.1.1 k

/-- The diagram of the vertex `n` has the two generators `x` and `y`, of different parity, and no
differential, modulo two and over the integers for the orientations `o`.  A class of discs with a
non-negative domain that misses the basepoint leads from `x` to `y`. -/
structure IsCancelling {X : BasedThreeManifold} {s : X.SpinClass} (n : FloerVertex X .hat s)
    (o : n.diagram.Orientations) (x y : n.diagram.spinGenerators s) : Prop where
  eq_or_eq : ∀ z, z = x ∨ z = y
  not_parity_modEq : ¬ parity x.1 ≡ parity y.1 [ZMOD ((2 : ℕ) : ℤ)]
  twoCoefficient_eq_zero : ∀ a b k, twoCoefficient n a b k = 0
  diskCoefficient_eq_zero : ∀ a b k,
    diskCoefficient o n.path (n.diagram.spinGenerators s) a b k = 0
  exists_isDomain : ∃ (φ : DiskClass n.diagram x.1 y.1) (f : n.diagram.Surface → ℤ),
    FloerAnalysis.IsDomain (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) φ f ∧
      f n.diagram.basepoint = 0 ∧ ∀ q ∈ offDiagram n.diagram, 0 ≤ f q

/-- **The groups of two crossings that cancel** are `ℤ²` and `(ℤ/2)²`, with the classes of the
crossings as bases, and the second group is the reduction of the first one. -/
theorem IsCancelling.exists_equiv {X : BasedThreeManifold} {s : X.SpinClass}
    {n : FloerVertex X .hat s} {o : n.diagram.Orientations} {x y : n.diagram.spinGenerators s}
    (h : IsCancelling n o x y) :
    ∃ (e : integralGroup n o ≃+ ℤ × ℤ) (e₂ : n.floerGroup ≃+ ZMod 2 × ZMod 2),
      (∀ h, IsGeneratorClass x h ↔ e h = (1, 0)) ∧ (∀ h, IsGeneratorClass y h ↔ e h = (0, 1)) ∧
      (∀ g, IsGeneratorClass x g ↔ e₂ g = (1, 0)) ∧ (∀ g, IsGeneratorClass y g ↔ e₂ g = (0, 1)) ∧
      ∀ h g, IsModTwoReduction h g ↔ e₂ g = (e h).map Int.cast Int.cast := by
  have hxy : x ≠ y := fun e => h.not_parity_modEq (by rw [e])
  obtain ⟨e, he, h1, h2⟩ := exists_equiv_prod h.diskCoefficient_eq_zero hxy h.eq_or_eq
  obtain ⟨e₂, he₂, h3, h4⟩ := exists_equiv_prod h.twoCoefficient_eq_zero hxy h.eq_or_eq
  exact ⟨e, e₂, h1, h2, h3, h4, isModTwoReduction_iff h.twoCoefficient_eq_zero he he₂⟩

/-- The discs of the two bigons cancel modulo two. -/
theorem levelCount_eq_zero (x y : (diagram base).Generator) (k : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ (diagram base).lower)
      (range ∘ (diagram base).upper) (diagram base).basepoint (complexPath base) x.1 y.1 k = 0 := by
  have hd : 0 < (diagram base).genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data (diagram base) hd
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed (diagram base) hd)
  obtain ⟨ha, hb⟩ := curves_eq base
  obtain ⟨-, -, φ, hφ, h⟩ := FloerTheory.SphereCircleVertex.exists_two_classes ha hb
  refine h (complexPath base) (fun ψ ⟨O, v, hv, _⟩ => ?_) (fun i => ?_) _ _ x.2 y.2 k
  · obtain ⟨g, hg, hg0, -⟩ := (hG A _ A.isPath_complexStructurePath (source base) (target base)
      ψ).1 v hv
    exact ⟨g, hg, hg0⟩
  · obtain ⟨-, f, -, hf, -, hf0, -⟩ := hφ i
    obtain ⟨s, hs⟩ := exists_eq_bigon ha hb hf hf0
    obtain ⟨O, hO, -⟩ := exists_orbit base s
    have h1 : Odd (discs base (theta base s)).ncard := by
      rw [hO, ncard_singleton]
      exact odd_one
    exact hs ▸ h1

/-- The two crossings of the diagram of `S² × S¹`. -/
theorem exists_crossings : ∃ (s : based.SpinClass) (o : (vertex s).diagram.Orientations)
    (x y : (vertex s).diagram.spinGenerators s), y.1 = target base ∧
      IsCancelling (vertex s) o x y := by
  obtain ⟨o, h0⟩ := exists_diskCoefficient_eq_zero
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ base
  have hd : ∀ (a b : Fin 1 → Set AngleTorus) (ha : a = range ∘ TorusSlopes.flat)
      (hb : b = range ∘ SineBigon.wave 1), ∃ f : AngleTorus → ℤ,
        FloerAnalysis.IsDomain a b (bigon ha hb true) f ∧
          ∀ q ∈ offCurves a b, (q ∉ upperRegion → f q = 0) ∧ 0 ≤ f q := by
    rintro _ _ rfl rfl
    obtain ⟨f, hf, h⟩ := FloerTheory.SphereCircleVertex.exists_domain_upper
    refine ⟨f, hf, fun q hq => ⟨(h q hq).2, ?_⟩⟩
    by_cases hu : q ∈ upperRegion
    · simp [(h q hq).1 hu]
    · simp [(h q hq).2 hu]
  obtain ⟨f, hf, h⟩ := hd _ _ (curves_eq base).1 (curves_eq base).2
  exact ⟨s, o, ⟨source base, hs ▸ mem_univ _⟩, ⟨target base, hs ▸ mem_univ _⟩, rfl,
    fun z => (eq_source_or_eq_target base z.1).imp Subtype.ext Subtype.ext, not_parity_modEq,
    fun a b => levelCount_eq_zero a.1 b.1, fun a b => h0 ⟨a.1, mem_univ _⟩ ⟨b.1, mem_univ _⟩,
    theta base true, f, hf,
    (h _ (basepoint_mem (D := diagram base))).1 torusBasepoint_notMem.1, fun q hq => (h q hq).2⟩

/-- The crossings of the diagram, on a manifold with an orientation equal to that of the diagram,
and the position of its circles. -/
theorem exists_vertex (o' : Manifold.Orientation (𝓡 3) based.carrier)
    (ho : o' = based.orientation) :
    ∃ (s : based.SpinClass) (n : FloerVertex { based with orientation := o' } .hat s)
      (o : n.diagram.Orientations) (x y : n.diagram.spinGenerators s)
      (p : Fin (n.diagram.genus + 1 - 1) → n.diagram.Surface),
      (n.diagram.genus = 1 ∧ n.diagram.upperBody = Manifold3.SphereCircle.upper ∧
        n.diagram.lowerBody = Manifold3.SphereCircle.lower ∧
        (∀ i, n.diagram.inclusion '' range (n.diagram.upper i) =
          Manifold3.circleSet SphereCircleFinger.upperCircle) ∧
        (∀ i, n.diagram.inclusion '' range (n.diagram.lower i) =
          Manifold3.circleSet SphereCircleFinger.lowerCircle) ∧
        (∀ i, n.diagram.inclusion (p i) = Manifold3.SphereCircle.equator 1 1) ∧
        SymmetricProductSpace.mk p = y.1.1) ∧ IsCancelling n o x y := by
  subst ho
  obtain ⟨s, o, x, y, hy, h⟩ := exists_crossings
  have hc : ∀ {c : Fin 1 → Circle → AngleTorus} {c' : Fin 1 → Circle → SphereCircleModel.Space},
      (∀ k, SphereCircleFinger.inclusion ∘ c k = c' k) →
      ∀ i, SphereCircleFinger.inclusion '' range (c i) = Manifold3.circleSet c' := fun h i => by
    rw [← range_comp, h]
    exact (iUnion_const _).symm.trans (iUnion_congr fun j => by rw [Subsingleton.elim j i])
  refine ⟨s, vertex s, o, x, y, fun _ => AngleTorus.mk SphereCircleFinger.half 1,
    ⟨rfl, rfl, rfl, hc SphereCircleFinger.inclusion_comp_upperCurve,
      hc SphereCircleFinger.inclusion_comp_lowerCurve, fun _ => ?_, ?_⟩, h⟩
  · show SphereCircleFinger.inclusion (AngleTorus.mk SphereCircleFinger.half 1) = _
    simp [SphereCircleFinger.inclusion, AngleTorus.mk, SphereCircleFinger.half_mul_half]
  · rw [hy]
    rfl

/-- **The contact diagram of the annulus** has two crossings without differential, and a disc leads
from the other one to the distinguished one. -/
theorem exists_isCancelling : ∃ (s : annulusManifold.SpinClass)
    (D : ContactDiagram annulusManifold AnnulusBook.form s) (o : D.vertex.diagram.Orientations)
    (y : D.vertex.diagram.spinGenerators s), IsCancelling D.vertex o y D.generator := by
  have ho : - -based.orientation = based.orientation := (Manifold.Orientation.mk.injEq ..).mpr
    (funext fun x => neg_neg (based.orientation.toFun x))
  obtain ⟨s, n, o, x, y, p, ⟨hg, hU, hL, hu, hl, hp, hy⟩, h⟩ := exists_vertex _ ho
  exact ⟨s, ⟨n, y, AnnulusBook.isContactDiagram hg hU hL hu hl n.inclusion_basepoint hp hy⟩, o, x,
    h⟩

/-- **The group of the contact diagram of the annulus**: the classes of the two generators are a
basis of the group `ℤ²` for one system of orientations, and a disc that misses the basepoint leads
from the other one to the distinguished one. -/
theorem exists_contactDiagram : ∃ (s : annulusManifold.SpinClass)
    (D : ContactDiagram annulusManifold AnnulusBook.form s)
    (y : D.vertex.diagram.spinGenerators s) (o : D.vertex.diagram.Orientations)
    (e : integralGroup D.vertex o ≃+ ℤ × ℤ)
    (φ : DiskClass D.vertex.diagram y.1 D.generator.1) (f : D.vertex.diagram.Surface → ℤ),
    (∀ h, IsGeneratorClass y h ↔ e h = (1, 0)) ∧
    (∀ h, IsGeneratorClass D.generator h ↔ e h = (0, 1)) ∧
    (∀ h, IsHomogeneousModulo (fun z : D.vertex.diagram.spinGenerators s => parity z.1) 2 h ↔
      (e h).1 = 0 ∨ (e h).2 = 0) ∧
    FloerAnalysis.IsDomain (range ∘ D.vertex.diagram.lower) (range ∘ D.vertex.diagram.upper) φ f ∧
    f D.vertex.diagram.basepoint = 0 ∧ ∀ q ∈ offDiagram D.vertex.diagram, 0 ≤ f q := by
  obtain ⟨s, D, o, y, h⟩ := exists_isCancelling
  obtain ⟨φ, f, hf⟩ := h.exists_isDomain
  obtain ⟨e, h1, h2, h3⟩ := StepParity.exists_equiv_isHomogeneousModulo_iff
    (M := fun z : D.vertex.diagram.spinGenerators s => parity z.1) h.diskCoefficient_eq_zero
    h.eq_or_eq h.not_parity_modEq
  exact ⟨s, D, y, o, e, φ, f, h1, h2, h3, hf⟩

end StatementNotions.SphereCircle
