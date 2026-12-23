/-
The normalised members of the family over the model curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# Normalised members

The poles are moved in their charts and values are prescribed at test points of the core.  A
member at such a parameter is a function with simple poles at the moved poles on the nodal model
curve with these values; where there is exactly one, it is the member of the normalised family.
The cover of the model curve is the member at the unmoved parameters, and every model curve has
at least as many functions with simple poles as the genus allows.

## Main definitions

* `CoverDiscs.movedPole`, `CoverDiscs.polePoint`.
* `CoverDiscs.IsNormalisedMember`, `CoverDiscs.normalisedFamily`.

## Main results

* `CoverDiscs.Normalises.coverFun_mem_polarFunctions`.
* `CoverDiscs.Normalises.le_finrank_polarFunctions_node`.
-/

open Set Filter Topology Metric Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A function holomorphic off finitely many simple poles, with value `0` there, has simple poles
in the sense of `polarFunctions`. -/
theorem mem_polarFunctions_of_order {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {ι : Type*} [Finite ι] {p : ι → X} {G : X → ℂ}
    (hG : ∀ x ∉ range p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x)
    (hord : ∀ j, RiemannSurface.order G (p j) = ((-1 : ℤ) : WithTop ℤ)) (h0 : ∀ j, G (p j) = 0) :
    G ∈ polarFunctions (κ := Empty) Empty.elim p := by
  have hm : ∀ j, RiemannSurface.MeromorphicAt G (p j) := fun j =>
    meromorphicAt_of_meromorphicOrderAt_ne_zero (f := G ∘ (chartAt ℂ (p j)).symm)
      (x := chartAt ℂ (p j) (p j)) (by
        rw [show meromorphicOrderAt (G ∘ (chartAt ℂ (p j)).symm) (chartAt ℂ (p j) (p j)) =
          ((-1 : ℤ) : WithTop ℤ) from hord j]
        simp)
  choose a ha _ using fun j => exists_residue (hm j) (hord j).ge
  obtain ⟨h, -⟩ := indicator_mem_polarFunctions (p := p) hG ha
  rwa [(indicator_eq_self (s := (range p)ᶜ) (f := G)).2 fun x hx hr => hx (by
    obtain ⟨j, rfl⟩ := hr
    exact h0 j)] at h

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {M : ℕ} (F : CoverDiscs C) (f : C.carrier → ℂ)
  (P : Finset C.carrier) (y : Fin M → C.carrier)

/-- A pole moved in its chart. -/
def movedPole (P : Finset C.carrier) (p : P) (v : (P → ℂ) × (Fin M → ℂ)) : C.carrier :=
  (chartAt ℂ (p : C.carrier)).symm (chartAt ℂ (p : C.carrier) p + v.1 p)

/-- A pole not moved is where it was. -/
theorem movedPole_zero (p : P) : movedPole P p (0 : (P → ℂ) × (Fin M → ℂ)) = p := by
  simp [movedPole, (chartAt ℂ (p : C.carrier)).left_inv (mem_chart_source ℂ _)]

/-- The moved poles depend continuously on the displacements. -/
theorem tendsto_movedPole (p : P) :
    Tendsto (movedPole (M := M) P p) (𝓝 0) (𝓝 (p : C.carrier)) := by
  have h : Tendsto (fun v : (P → ℂ) × (Fin M → ℂ) => chartAt ℂ (p : C.carrier) p + v.1 p) (𝓝 0)
      (𝓝 (chartAt ℂ (p : C.carrier) p)) := by
    simpa using ((continuous_apply p).comp continuous_fst).const_add
      (chartAt ℂ (p : C.carrier) p) |>.tendsto (0 : (P → ℂ) × (Fin M → ℂ))
  have hs := (chartAt ℂ (p : C.carrier)).continuousAt_symm (mem_chart_target ℂ (p : C.carrier))
  rw [ContinuousAt, (chartAt ℂ (p : C.carrier)).left_inv (mem_chart_source ℂ _)] at hs
  exact hs.comp h

open scoped Classical in
/-- A point of the core of `C` as a point of the model curve, and a default point otherwise. -/
def corePoint (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (x : C.carrier) : F.Carrier w hw :=
  if h : x ∈ F.core then F.ofCore w hw ⟨x, h⟩ else F.ofPiece w hw (F.somePiece w hw)

/-- On the core it is the inclusion of the core. -/
theorem corePoint_eq {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) {x : C.carrier}
    (hx : x ∈ F.core) : F.corePoint w hw x = F.ofCore w hw ⟨x, hx⟩ :=
  dif_pos hx

/-- The moved poles on a model curve. -/
def polePoint (q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))) (hq : ‖q.1‖ < 1 / 8) (p : P) :
    F.Carrier q.1 hq :=
  F.corePoint q.1 hq (movedPole P p q.2)

/-- A member at `q`: simple poles at the moved poles, equal values at kept nodes, and at the test
points the values of `f` displaced by `q`. -/
def IsNormalisedMember (q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ)))
    (hq : ‖q.1‖ < 1 / 8) (G : F.Carrier q.1 hq → ℂ) : Prop :=
  G ∈ polarFunctions (F.node q.1 hq) (F.polePoint P q hq) ∧
    ∀ i, G (F.corePoint q.1 hq (y i)) = f (y i) + q.2.2 i

open scoped Classical in
/-- The normalised family: the member, where there is exactly one. -/
def normalisedFamily (q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))) (hq : ‖q.1‖ < 1 / 8) :
    F.Carrier q.1 hq → ℂ :=
  if h : ∃! G, F.IsNormalisedMember f P y q hq G then h.exists.choose else 0

variable {F f P y}

/-- The family is the member where there is exactly one. -/
theorem normalisedFamily_spec {q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))}
    {hq : ‖q.1‖ < 1 / 8} (h : ∃! G, F.IsNormalisedMember f P y q hq G) :
    F.IsNormalisedMember f P y q hq (F.normalisedFamily f P y q hq) ∧
      ∀ G, F.IsNormalisedMember f P y q hq G → G = F.normalisedFamily f P y q hq := by
  rw [normalisedFamily, dif_pos h]
  exact ⟨h.exists.choose_spec, fun G hG => h.unique hG h.exists.choose_spec⟩

variable {r : ℂ} (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
include hF hf0

/-- The cover is a function with simple poles on `C`. -/
theorem Normalises.mem_polarFunctions :
    f ∈ polarFunctions C.node (fun p : P => (p : C.carrier)) := by
  have h := mem_polarFunctions_of_order (p := fun p : P => (p : C.carrier))
    (fun x hx => hF.mdifferentiableAt x fun hP => hx ⟨⟨x, hP⟩, rfl⟩)
    (fun p => hF.order_pole p p.2) fun p => hf0 p p.2
  exact ⟨h.1, h.2.1, h.2.2.1, hF.node_eq⟩

/-- The cover of a model curve is a function with simple poles there. -/
theorem Normalises.coverFun_mem_polarFunctions {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) :
    F.coverFun f r w hw ∈ polarFunctions (F.node w hw)
      fun p : P => F.corePoint w hw p := by
  let _ := F.riemannSurface_carrier w hw
  have hrange : ∀ x, x ∈ range (fun p : P => F.corePoint w hw p) ↔ x ∈ poleSet hw hF := fun x => by
    simp only [poleSet, Finset.mem_image, Finset.mem_attach, true_and, mem_range]
    exact exists_congr fun p => by rw [F.corePoint_eq hw (hF.mem_core p.2)]
  have h := mem_polarFunctions_of_order (p := fun p : P => F.corePoint w hw p)
    (G := F.coverFun f r w hw)
    (fun x hx => Normalises.mdifferentiableAt_coverFun hw hF x fun hP => hx ((hrange x).2 hP))
    (fun p => Normalises.order_pole_coverFun hw hF _ ((hrange _).1 ⟨p, rfl⟩))
    fun p => by rw [F.corePoint_eq hw (hF.mem_core p.2), coverFun_ofCore]; exact hf0 p p.2
  refine ⟨h.1, h.2.1, h.2.2.1, fun l => ?_⟩
  obtain ⟨k, hk, hkl⟩ : ∃ k, (w.2.1 k).2 = 0 ∧ (F.keptEquiv w l).1 = k :=
    ⟨_, (F.keptEquiv w l).2, rfl⟩
  have hval : ∀ b, F.coverFun f r w hw (F.specialPoint w hw (.inr (k, b))) =
      f (F.center (.inl (.inr (k, false)))) + r * (w.2.1 k).1 := fun b => by
    have hs : pieceSource w (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) := by
      simp [pieceSource, hk]
    have h0 : F.specialValue w (.inr (k, b)) = 0 := by
      simpa [hk] using F.specialValue_inr w k b
    have hm := (specialValue_mem hw (F := F) (.inr (k, b))).1
    rw [specialPoint, coverFun_ofPiece hF hw, piecesFun_eq hw (p := .inr (k, b))]
    · simp [specialPiece, hs, h0, pieceFun, hk]
    · simpa [specialPiece, hs] using hm
  show F.coverFun f r w hw (F.specialPoint w hw _) = F.coverFun f r w hw (F.specialPoint w hw _)
  rw [hkl]
  exact (hval false).trans (hval true).symm

omit hf0 in
open scoped Classical in
/-- A model curve has as many functions with simple poles at given points as its genus allows. -/
theorem Normalises.le_finrank_polarFunctions_node
    {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) {q : P → F.Carrier w hw}
    (hq : Injective q) :
    P.card + 1 ≤ finrank ℂ (polarFunctions (F.node w hw) q) + g := by
  let _ := F.riemannSurface_carrier w hw
  have := F.compactSpace_carrier w hw
  have h := le_finrank_polarFunctions (node := F.node w hw) hq
  rw [finrank_holomorphicOneForms_eq_finsum_genus, Fintype.card_coe, Fintype.card_fin] at h
  have h2 := (Normalises.genus_curve hw hF).1
  omega

end CoverDiscs

end StableMappingClass.Moduli
