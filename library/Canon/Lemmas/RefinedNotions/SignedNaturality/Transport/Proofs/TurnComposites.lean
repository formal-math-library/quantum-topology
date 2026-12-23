/-
Composites of exchanges of the upper circles with changes of circles for all paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.SurfaceExchanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleTurnHoms

/-!
# Composites of exchanges and changes of circles

For turned families of circles and any paths over one marked surface, exchanges of the upper circles
compose with changes of the first upper circles and with changes of the second ones, and they
commute with changes of the lower circles.

## Main results

* `RefinedNotions.SignedNaturality.circleUpperHom_comp_circleTurnHom`: changes of the first upper
  circles.
* `RefinedNotions.SignedNaturality.circleTurnHom_comp_circleUpperHom`: changes of the second upper
  circles.
* `RefinedNotions.SignedNaturality.circleLowerHom_comp_circleTurnHom`: changes of the lower circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram} {W : C(E.Surface, Circle)} {m : Fin E.k} {S S' : TupleSystem E}
  {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}

/-- The generators of a family are those of its handlebody. -/
theorem gens_of_eq (hf : AreFamilies E c) (a : Fin N) {b : Fin N} {k : Fin 3} (hb : σ b = k) :
    hf.gens (![S, S, S'] (σ b)) a b = hf.gens (![S, S, S'] k) a b := by
  rw [hb]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

namespace AreTurned

variable (h : AreTurned W m S S' c σ)
include h

/-- Turned families are a signed exchange over the surface itself. -/
theorem isSignedExchange_multi : IsSignedExchange h.areFamilies.multi m (σ ⁻¹' {0}) (σ ⁻¹' {1})
    (σ ⁻¹' {2}) fun a b => h.areFamilies.gens (![S, S, S'] (σ b)) a b := by
  have e (a b : Fin N) (V : Set (h.areFamilies.multi.Generator a b)) :
      markedPoint h.areFamilies.multi (.refl _) a b '' V = V :=
    (image_congr fun x _ => Subtype.ext (SymmetricProductSpace.map_id' _)).trans (image_id V)
  exact (h.isSignedExchange (.refl _)).congr fun a _ b _ => e a b _

/-- The lower circles and the first upper ones. -/
theorem isSideSetting_fst : IsSideSetting h.areFamilies.multi m .hat (σ ⁻¹' {0}) (σ ⁻¹' {1})
    (h.areFamilies.gens S) :=
  h.isSignedExchange_multi.fst.congr fun a _ _ hb => gens_of_eq h.areFamilies a hb

/-- The lower circles and the second upper ones. -/
theorem isSideSetting_snd : IsSideSetting h.areFamilies.multi m .hat (σ ⁻¹' {0}) (σ ⁻¹' {2})
    (h.areFamilies.gens S') :=
  h.isSignedExchange_multi.snd.congr fun a _ _ hb => gens_of_eq h.areFamilies a hb

end AreTurned

variable (h : AreTurned W m S S' c σ) {i i' j j' l l' : Fin N} {Z : MarkedSurface E.Surface}

/-- **The exchanges of regular paths** are classes of signed triangles. -/
theorem AreTurned.isSurfaceUpperHom (hi : σ i = 0) (hj : σ j = 1) (hl : σ l = 2) {hij : i ≠ j}
    {hjl : j ≠ l} {hil : i ≠ l} (h' : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
    {Δ : MultiAnalyticData h.areFamilies.multi} {r : CirclePath S (h.areFamilies.isDiagramFamily i)
      (h.areFamilies.isDiagramFamily j) (h.areFamilies.crosses i j hij) Z}
    {q : CirclePath S' (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily l)
      (h.areFamilies.crosses i l hil) Z}
    (hr : (markedMultiData (M := h.areFamilies.multi) Z Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData (M := h.areFamilies.multi) Z Δ).IsRegularPath 3 i l hil q.2.1) :
    IsSurfaceUpperHom (M := h.areFamilies.multi) W {i} m hij hjl hil (h.areFamilies.gens S i j)
      (h.areFamilies.gens S' i l) Δ r.2.1 q.2.1 (circleTurnHom W m h' r q) := by
  obtain ⟨φ, hφ⟩ := (h.hasChangedHoms (hij := hij) (hjl := hjl) (hil := hil) hi hj hl
    Z).exists_isSurfaceUpperHom (M := h.areFamilies.multi) hr hq (mem_singleton i) hij.symm hil.symm
  exact (circleTurnHom_eq W m h.areFamilies h' (mem_singleton i) hij.symm hil.symm hr hq hφ) ▸ hφ

include h

/-- **Exchanges after changes of the first upper circles** are exchanges. -/
theorem circleUpperHom_comp_circleTurnHom (hi : σ i = 0) (hj : σ j = 1) (hj' : σ j' = 1)
    (hl : σ l = 2) (hij : i ≠ j) (hij' : i ≠ j') (hil : i ≠ l) (hjj' : j ≠ j') (hj'l : j' ≠ l)
    (hjl : j ≠ l) (h₁ : IsSided m .hat S ![c i, c j, c j'] {0} {1, 2})
    (h₂ : AreTurned W m S S' ![c i, c j', c l] ![0, 1, 2])
    (h₃ : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
    (r : CirclePath S (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily j)
      (h.areFamilies.crosses i j hij) Z)
    (q : CirclePath S (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily j')
      (h.areFamilies.crosses i j' hij') Z)
    (t : CirclePath S' (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily l)
      (h.areFamilies.crosses i l hil) Z) :
    circleUpperHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = circleTurnHom W m h₃ r t := by
  have H := h.isSideSetting_fst
  have s := h.isSideSetting_snd.isDiscSetting hi hl hil
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := h.areFamilies.multi)
  obtain ⟨r', hr⟩ := exists_circlePath h.areFamilies Δ hij S Z
  obtain ⟨q', hq⟩ := exists_circlePath h.areFamilies Δ hij' S Z
  obtain ⟨t', ht⟩ := exists_circlePath h.areFamilies Δ hil S' Z
  have e := (h.isSignedExchange Z).comp_first_surface (M := h.areFamilies.multi) (T := {i}) (X := Z)
    (W := W) (hj'l := hj'l) (hjl := hjl) hi hj hj' hl hij.symm hij'.symm hil.symm
    (gens_of_eq h.areFamilies i hj) (gens_of_eq h.areFamilies i hj') (gens_of_eq h.areFamilies i hl)
    hr hq ht (isSurfaceUpperHom_sideUpperHom H W hi hj hj' hij hjj' hij' hr hq)
    (h.isSurfaceUpperHom hi hj' hl h₂ hq ht) (h.isSurfaceUpperHom hi hj hl h₃ hr ht)
  rw [circleUpperHom_eq_sideUpperHom W m h.areFamilies H hi hj hj' hij hjj' hij' h₁ r q]
  exact comp_eq_of_changed e
    (signedPathIso_comp_sideUpperHom H W hi hj hj' hij hjj' hij' (H.isDiscSetting hi hj hij) r r'
      q)
    (sideUpperHom_comp_signedPathIso H W hi hj hj' hij hjj' hij' (H.isDiscSetting hi hj' hij') r'
      q q')
    (circlePathIso_comp_circleTurnHom W m h₂ q q' t)
    (circleTurnHom_comp_circlePathIso W m h₂ (hk := H.one) (hS := s) q' t' t)
    (circleTurnHom_comp_circlePathIso W m h₃ r' t' t)
    (circlePathIso_comp_circleTurnHom W m h₃ r r' t)

/-- **Exchanges before changes of the second upper circles** are exchanges. -/
theorem circleTurnHom_comp_circleUpperHom (hi : σ i = 0) (hj : σ j = 1) (hl : σ l = 2)
    (hl' : σ l' = 2) (hij : i ≠ j) (hil : i ≠ l) (hil' : i ≠ l') (hll' : l ≠ l') (hjl : j ≠ l)
    (hjl' : j ≠ l') (h₁ : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
    (h₂ : IsSided m .hat S' ![c i, c l, c l'] {0} {1, 2})
    (h₃ : AreTurned W m S S' ![c i, c j, c l'] ![0, 1, 2])
    (r : CirclePath S (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily j)
      (h.areFamilies.crosses i j hij) Z)
    (q : CirclePath S' (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily l)
      (h.areFamilies.crosses i l hil) Z)
    (t : CirclePath S' (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily l')
      (h.areFamilies.crosses i l' hil') Z) :
    circleTurnHom W m h₁ r q ≫ circleUpperHom W m h₂ q t = circleTurnHom W m h₃ r t := by
  have H := h.isSideSetting_snd
  have s := h.isSideSetting_fst.isDiscSetting hi hj hij
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := h.areFamilies.multi)
  obtain ⟨r', hr⟩ := exists_circlePath h.areFamilies Δ hij S Z
  obtain ⟨q', hq⟩ := exists_circlePath h.areFamilies Δ hil S' Z
  obtain ⟨t', ht⟩ := exists_circlePath h.areFamilies Δ hil' S' Z
  have e := (h.isSignedExchange Z).comp_second_surface (M := h.areFamilies.multi) (T := {i})
    (X := Z) (W := W) (hjl := hjl) (hjl' := hjl') hi hj hl hl' hij.symm hil.symm hil'.symm
    (gens_of_eq h.areFamilies i hj) (gens_of_eq h.areFamilies i hl) (gens_of_eq h.areFamilies i hl')
    hr hq ht (h.isSurfaceUpperHom hi hj hl h₁ hr hq)
    (isSurfaceUpperHom_sideUpperHom H W hi hl hl' hil hll' hil' hq ht)
    (h.isSurfaceUpperHom hi hj hl' h₃ hr ht)
  rw [circleUpperHom_eq_sideUpperHom W m h.areFamilies H hi hl hl' hil hll' hil' h₂ q t]
  exact comp_eq_of_changed e
    (circlePathIso_comp_circleTurnHom W m h₁ (hk := H.one) (hS := s) r r' q)
    (circleTurnHom_comp_circlePathIso W m h₁ r' q q')
    (signedPathIso_comp_sideUpperHom H W hi hl hl' hil hll' hil' (H.isDiscSetting hi hl hil) q q'
      t)
    (sideUpperHom_comp_signedPathIso H W hi hl hl' hil hll' hil' (H.isDiscSetting hi hl' hil') q'
      t' t)
    (circleTurnHom_comp_circlePathIso W m h₃ r' t' t)
    (circlePathIso_comp_circleTurnHom W m h₃ r r' t)

/-- **Exchanges commute with changes of the lower circles.** -/
theorem circleLowerHom_comp_circleTurnHom (hi : σ i = 0) (hi' : σ i' = 0) (hj : σ j = 1)
    (hl : σ l = 2) (hii' : i ≠ i') (hij : i ≠ j) (hil : i ≠ l) (hi'j : i' ≠ j) (hi'l : i' ≠ l)
    (hjl : j ≠ l) (h₁ : IsSided m .hat S ![c i, c i', c j] {0, 1} {2})
    (h₂ : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
    (h₃ : AreTurned W m S S' ![c i', c j, c l] ![0, 1, 2])
    (h₄ : IsSided m .hat S' ![c i, c i', c l] {0, 1} {2})
    (r : CirclePath S (h.areFamilies.isDiagramFamily i') (h.areFamilies.isDiagramFamily j)
      (h.areFamilies.crosses i' j hi'j) Z)
    (q : CirclePath S (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily j)
      (h.areFamilies.crosses i j hij) Z)
    (q' : CirclePath S' (h.areFamilies.isDiagramFamily i') (h.areFamilies.isDiagramFamily l)
      (h.areFamilies.crosses i' l hi'l) Z)
    (t : CirclePath S' (h.areFamilies.isDiagramFamily i) (h.areFamilies.isDiagramFamily l)
      (h.areFamilies.crosses i l hil) Z) :
    circleLowerHom W m h₁ r q ≫ circleTurnHom W m h₂ q t =
      circleTurnHom W m h₃ r q' ≫ circleLowerHom W m h₄ q' t := by
  have H := h.isSideSetting_fst
  have H' := h.isSideSetting_snd
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := h.areFamilies.multi)
  obtain ⟨r₀, hr⟩ := exists_circlePath h.areFamilies Δ hi'j S Z
  obtain ⟨q₀, hq⟩ := exists_circlePath h.areFamilies Δ hij S Z
  obtain ⟨p₀, hp⟩ := exists_circlePath h.areFamilies Δ hi'l S' Z
  obtain ⟨t₀, ht⟩ := exists_circlePath h.areFamilies Δ hil S' Z
  have hiU : i ∈ ({i, i'} : Set (Fin N)) := by simp
  have hiU' : i' ∈ ({i, i'} : Set (Fin N)) := by simp
  have hjU : j ∉ ({i, i'} : Set (Fin N)) := by simp [hij.symm, hi'j.symm]
  have hlU : l ∉ ({i, i'} : Set (Fin N)) := by simp [hil.symm, hi'l.symm]
  have e := (h.isSignedExchange Z).comp_lower_surface (M := h.areFamilies.multi) (X := Z) (W := W)
    (hjl := hjl) hi hi' hj hl hiU hiU' hjU hlU (gens_of_eq h.areFamilies i' hj)
    (gens_of_eq h.areFamilies i hj) (gens_of_eq h.areFamilies i' hl) (gens_of_eq h.areFamilies i hl)
    hr hq hp ht (fun _ _ k k' => SignRule.HasUpperHoms.eq_surface (M := h.areFamilies.multi)
      (W := W) (T := {i}) (X := Z) (h.hasChangedHoms hi hj hl Z).toHasUpperHoms hq ht hq ht
      (k.congr hiU hjU hlU (mem_singleton i) hij.symm hil.symm)
      (k'.congr hiU hjU hlU (mem_singleton i) hij.symm hil.symm))
    (isSurfaceLowerHom_sideLowerHom H W hi hi' hj hii' hi'j hij hiU hiU' hjU hr hq)
    (isSurfaceLowerHom_sideLowerHom H' W hi hi' hl hii' hi'l hil hiU hiU' hlU hp ht)
    ((h.isSurfaceUpperHom hi' hj hl h₃ hr hp).congr (mem_singleton i') hi'j.symm hi'l.symm hiU'
      hjU hlU)
    ((h.isSurfaceUpperHom hi hj hl h₂ hq ht).congr (mem_singleton i) hij.symm hil.symm hiU hjU
      hlU)
  rw [circleLowerHom_eq_sideLowerHom W m h.areFamilies H hi hi' hj hii' hi'j hij h₁ r q,
    circleLowerHom_eq_sideLowerHom W m h.areFamilies H' hi hi' hl hii' hi'l hil h₄ q' t]
  have s := H.isDiscSetting hi' hj hi'j
  have s' := H'.isDiscSetting hi hl hil
  exact (comp_eq_of_changed e
    (signedPathIso_comp_sideLowerHom H W hi hi' hj hii' hi'j hij s r r₀ q)
    (sideLowerHom_comp_signedPathIso H W hi hi' hj hii' hi'j hij (H.isDiscSetting hi hj hij) r₀ q
      q₀)
    (circlePathIso_comp_circleTurnHom W m h₂ q q₀ t)
    (circleTurnHom_comp_circlePathIso W m h₂ (hk := H.one) (hS := s') q₀ t₀ t) rfl rfl).trans
      (comp_eq_of_changed rfl
        (circlePathIso_comp_circleTurnHom W m h₃ r r₀ q')
        (circleTurnHom_comp_circlePathIso W m h₃ r₀ q' p₀)
        (signedPathIso_comp_sideLowerHom H' W hi hi' hl hii' hi'l hil
          (H'.isDiscSetting hi' hl hi'l) q' p₀ t)
        (sideLowerHom_comp_signedPathIso H' W hi hi' hl hii' hi'l hil s' p₀ t₀ t) rfl rfl).symm

end RefinedNotions.SignedNaturality
