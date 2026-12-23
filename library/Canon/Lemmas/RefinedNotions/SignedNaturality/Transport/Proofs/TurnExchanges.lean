/-
Two exchanges of the upper circles with signs are one exchange.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.SurfaceExchanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.TopTriples
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleTurnHoms

/-!
# Composites of exchanges of the upper circles

Two exchanges of the upper circles are one exchange, for all paths over one marked surface, when the
product of two integral tops of the three families of upper circles is an integral top there.

## Main results

* `RefinedNotions.SignedNaturality.circleTurnHom_comp`,
  `RefinedNotions.SignedNaturality.circleTurnHom_comp_double`: two exchanges.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {W : C(E.Surface, Circle)} {m : Fin E.k} {N : ℕ}
  {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {Z : MarkedSurface E.Surface}
  {i j l o : Fin N}

section Three

variable {S S' : TupleSystem E} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  (h : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
  (hp : IsProductSetting (markedMulti hc.multi Z) m .hat .hat .hat
    (markedPoint hc.multi Z i j '' hc.gens S i j) (torsionGenerators (markedMulti hc.multi Z) m j l)
    (markedPoint hc.multi Z i l '' hc.gens S' i l))
include h hp

/-- **Turned families** among others have unique morphisms of hat tops. -/
theorem AreTurned.hasChangedHoms_multi : HasChangedHoms (D := markedMulti hc.multi Z)
    (sideTwist (M := hc.multi) W {i} Z) m hij hjl hil (markedPoint hc.multi Z i j '' hc.gens S i j)
      (markedPoint hc.multi Z i l '' hc.gens S' i l) := by
  have he := injective_vec₃ hij hjl hil
  have e : ![c i, c j, c l] = c ∘ ![i, j, l] := funext fun a => by fin_cases a <;> rfl
  rw [e] at h
  have h' := h.hasChangedHoms (i := 0) (j := 1) (l := 2) (hij := by decide) (hjl := by decide)
    (hil := by decide) rfl rfl rfl Z
  rw [sideTwist, image_singleton] at h' ⊢
  exact HasChangedHoms.of_face (D := markedMulti hc.multi Z) (he := he) (hn := by norm_num)
    (a := 0) (b := 1) (c := 2) (hab := by decide) (hbc := by decide) (hac := by decide) h'
    ⟨hp, h'.corner.joined⟩

/-- **The exchanges of regular paths** are classes of signed triangles of any families. -/
theorem AreTurned.isSurfaceUpperHom_multi {Δ : MultiAnalyticData hc.multi}
    {r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z}
    {q : CirclePath S' (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z}
    (hr : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i l hil q.2.1) :
    IsSurfaceUpperHom (M := hc.multi) W {i} m hij hjl hil (hc.gens S i j) (hc.gens S' i l) Δ r.2.1
      q.2.1 (circleTurnHom W m h r q) := by
  obtain ⟨φ, hφ⟩ := (h.hasChangedHoms_multi hc (hij := hij) (hjl := hjl) (hil := hil)
    hp).exists_isSurfaceUpperHom (M := hc.multi) hr hq (mem_singleton i) hij.symm hil.symm
  exact circleTurnHom_eq W m hc h (mem_singleton i) hij.symm hil.symm hr hq hφ ▸ hφ

end Three

section Rectangle

variable {S S' S'' : TupleSystem E} (hij : i ≠ j) (hil : i ≠ l) (hio : i ≠ o)

/-- **Two exchanges of the upper circles** are one exchange, when products of hat tops of the three
families of upper circles are hat tops, up to boundaries. -/
theorem circleTurnHom_comp (H : IsRectangleSetting (markedMulti hc.multi Z)
      (markedPoint hc.multi Z i j '' hc.gens S i j)
      (torsionGenerators (markedMulti hc.multi Z) m j l)
      (torsionGenerators (markedMulti hc.multi Z) m l o)
      (markedPoint hc.multi Z i l '' hc.gens S' i l)
      (torsionGenerators (markedMulti hc.multi Z) m j o)
      (markedPoint hc.multi Z i o '' hc.gens S'' i o))
    (p₁ : IsProductSetting (markedMulti hc.multi Z) m .hat .hat .hat
      (markedPoint hc.multi Z i j '' hc.gens S i j)
      (torsionGenerators (markedMulti hc.multi Z) m j l)
      (markedPoint hc.multi Z i l '' hc.gens S' i l))
    (p₂ : IsProductSetting (markedMulti hc.multi Z) m .hat .hat .hat
      (markedPoint hc.multi Z i l '' hc.gens S' i l)
      (torsionGenerators (markedMulti hc.multi Z) m l o)
      (markedPoint hc.multi Z i o '' hc.gens S'' i o))
    (p₃ : IsProductSetting (markedMulti hc.multi Z) m .hat .hat .hat
      (markedPoint hc.multi Z i j '' hc.gens S i j)
      (torsionGenerators (markedMulti hc.multi Z) m j o)
      (markedPoint hc.multi Z i o '' hc.gens S'' i o))
    (h : ∀ Δ, SignRule.HasTopCycles (D := markedMulti hc.multi Z) (absoluteRule _ _) Δ m j l o)
    (h₁ : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
    (h₂ : AreTurned W m S' S'' ![c i, c l, c o] ![0, 1, 2])
    (h₃ : AreTurned W m S S'' ![c i, c j, c o] ![0, 1, 2])
    (r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z)
    (q : CirclePath S' (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z)
    (t : CirclePath S'' (hc.isDiagramFamily i) (hc.isDiagramFamily o) (hc.crosses i o hio) Z) :
    circleTurnHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = circleTurnHom W m h₃ r t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := hc.multi)
  obtain ⟨r', hr⟩ := exists_circlePath hc Δ hij S Z
  obtain ⟨q', hq⟩ := exists_circlePath hc Δ hil S' Z
  obtain ⟨t', ht⟩ := exists_circlePath hc Δ hio S'' Z
  have e := (h₁.isSurfaceUpperHom_multi hc (hjl := p₁.ne.2.1) p₁ hr hq).comp_eq_double
    (M := hc.multi) H hij.symm hil.symm hio.symm
    (h₃.hasChangedHoms_multi hc (hij := hij) (hjl := p₃.ne.2.1) (hil := hio) p₃).corner
    (h (markedMultiData Z Δ)) hr hq ht
    (h₂.isSurfaceUpperHom_multi hc (hjl := p₂.ne.2.1) p₂ hq ht)
    (h₃.isSurfaceUpperHom_multi hc (hjl := p₃.ne.2.1) p₃ hr ht)
  have s := (h₁.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product
  have s' := (h₂.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product
  exact comp_eq_of_changed e
    (circlePathIso_comp_circleTurnHom W m h₁ (hk := s.one) (hS := s.fst) r r' q)
    (circleTurnHom_comp_circlePathIso W m h₁ (hk := s.one) (hS := s.top) r' q q')
    (circlePathIso_comp_circleTurnHom W m h₂ q q' t)
    (circleTurnHom_comp_circlePathIso W m h₂ (hk := s.one) (hS := s'.top) q' t' t)
    (circleTurnHom_comp_circlePathIso W m h₃ r' t' t)
    (circlePathIso_comp_circleTurnHom W m h₃ r r' t)

end Rectangle

variable {f : Flavour} {U U' U'' U''' : Set (Fin N)} {τ : Fin N → TupleSystem E}

/-- **Two exchanges of the upper circles** are one exchange, when the three families of upper
circles have a product of integral tops. -/
theorem circleTurnHom_comp_double
    (H : IsDoubleExchange hc.multi m f U U' U'' U''' fun a b => hc.gens (τ b) a b) (hi : i ∈ U)
    (hj : j ∈ U') (hl : l ∈ U'') (ho : o ∈ U''') (hij : i ≠ j) (hil : i ≠ l) (hio : i ≠ o)
    (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o) (h : IsIntegralTriple m ![c j, c l, c o] Z)
    (h₁ : AreTurned W m (τ j) (τ l) ![c i, c j, c l] ![0, 1, 2])
    (h₂ : AreTurned W m (τ l) (τ o) ![c i, c l, c o] ![0, 1, 2])
    (h₃ : AreTurned W m (τ j) (τ o) ![c i, c j, c o] ![0, 1, 2])
    (r : CirclePath (τ j) (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z)
    (q : CirclePath (τ l) (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z)
    (t : CirclePath (τ o) (hc.isDiagramFamily i) (hc.isDiagramFamily o) (hc.crosses i o hio) Z) :
    circleTurnHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = circleTurnHom W m h₃ r t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := markedMulti hc.multi Z)
  have H' := H.marked Z
  exact circleTurnHom_comp hc hij hil hio (isRectangleSetting_double H' hi hj hl ho)
    (isProductSetting_hat_of (H'.fst.product Δ hi hj hl))
    (isProductSetting_hat_of (H'.snd.product Δ hi hl ho))
    (isProductSetting_hat_of (H'.both.product Δ hi hj ho))
    (h.hasTopCycles hc H.fst.fst.one hjl hlo hjo ((H.middle j hj l hl o ho).trans
      (sup_le_sup inf_le_right inf_le_right)) (H.snd.pure l hl o ho)) h₁ h₂ h₃ r q t

end RefinedNotions.SignedNaturality
