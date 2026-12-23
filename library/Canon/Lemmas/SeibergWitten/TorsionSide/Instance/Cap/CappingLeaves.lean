/-
Matched data on the cut of a capping with the series of the solid tori.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GlueInstance
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusZeros

/-!
# Matched data with the series of the solid tori

Let every datum of the solid torus of a linear filling from coordinates of its end have one sign
on its monopoles: minus a sign `τ` of the filling times the sign of the turn about the core.  Then
in all coordinates which carry a class the solid torus has a datum whose series the core less one
kills to `τ`.  So the cut of a capping has matched data extending any datum of the piece, in which
the series of every solid torus is killed to the sign of its filling.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.Capping.torusSign`: the sign of the filling of a torus.
* `SeibergWitten.TorsionSide.Comparison.HasCapSigns`: the signs on the data of the solid tori.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.prod_torusSign`: their product.
* `SeibergWitten.TorsionSide.Comparison.Capping.exists_matched_data_series_map`: the data, with
  the series in any group; `exists_matched_data_series` in that of the closed manifold.
* `SeibergWitten.TorsionSide.Comparison.Capping.exists_matched_glueData_series`: the same after a
  gluing.
-/

universe v

open scoped Manifold ContDiff
open Set Function Module Manifold GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

open Cylinder

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- The signs of the monopoles of the data of solid tori are, for a sign `τ` of each filling,
minus `τ` times the sign of the turn about the core. -/
def HasCapSigns (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)
    (τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ) : Prop :=
  ∀ {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : IsCapCoordinates A)
    (hpos : f.filling.IsPositiveCoordinates A) (r : ℝ) (hr : 0 < r)
    (b₀ : Basis (Fin 1) ℤ f.filling.solidPiece.H) (hb₀ : b₀ 0 = f.filling.solidPieceCore)
    (δ : ℤˣ), 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 →
    ∀ z, sgn _ ((f.filling.capData hA hpos hr b₀ hb₀).changeBasis f.filling.solidPiece.basisH) z =
      -((δ : ℤ) * (τ f : ℤ))

namespace Capping

/-- The sign of the filling of a solid torus of a capping. -/
def torusSign (τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ) :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E), c.Tori → ℤˣ
  | _, nil _ => Empty.elim
  | _, cons f c => Sum.elim (fun _ => τ f) (torusSign τ c)

/-- **Their product**: with factors `g` which turn them into the signs of the fillings it is the
total sign over the product of these. -/
theorem prod_torusSign (g τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ)
    (h : ∀ {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M),
      g f * τ f = f.sign) :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E),
      (∏ j, c.torusSign g j) * ∏ j, c.torusSign τ j = c.totalSign
  | E, nil hE => by
    have : IsEmpty (nil (K := ofDegree fillSign glueSign) hE).Tori :=
      inferInstanceAs (IsEmpty Empty)
    rw [Fintype.prod_empty, Fintype.prod_empty, one_mul]
    rfl
  | _, cons f c => by
    rw [totalSign, ← h f, ← prod_torusSign g τ h c, ← mul_mul_mul_comm]
    exact congrArg₂ (· * ·)
      ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (Fintype.prod_unique _) rfl))
      ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (Fintype.prod_unique _) rfl))

variable (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)
  {sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ}
  {τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
    (ofDegree fillSign glueSign).Fill E M → ℤˣ}

/-- **A datum of the solid torus of a filling with the series**, in coordinates which carry a
class, which is then not zero on the core. -/
private theorem exists_data_series_solidPiece {E M : (ofDegree fillSign glueSign).Piece}
    (f : (ofDegree fillSign glueSign).Fill E M) (hsign : HasCapSigns sgn τ)
    {e : Fin 3 → f.filling.solidPiece.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ z, ((he.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        f.filling.solidPiece.orientation.toFun z)
    {x : Fin (finrank ℤ f.filling.solidPiece.H) → ℝ} {i : Fin f.filling.solidPiece.numEnds}
    {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hA : f.filling.solidPiece.IsClassCoord he f.filling.solidPiece.basisH x i A) {r : ℝ}
    (hr : 0 < r) :
    f.filling.solidPiece.basisH.constr ℤ x f.filling.solidPieceCore ≠ 0 ∧
      ∃ d : f.filling.solidPiece.Data f.filling.solidPiece.basisH,
        d.periods = x ∧ d.strength = r ∧ d.endCoord i = A ∧
        ∀ {G : Type v} [AddCommGroup G] (φ : f.filling.solidPiece.H →+ G),
          (∀ m : ℕ, m • φ f.filling.solidPieceCore = 0 → m = 0) →
          seriesAction (single (φ f.filling.solidPieceCore) 1 - 1)
              (mapSeries (fun z => φ (d.relClass f.filling.solidPieceCore z)) (sgn _ d)) =
            ⇑(single (0 : G) (τ f : ℤ)).coeff := by
  obtain ⟨hcap, hval⟩ := f.filling.isCapCoordinates_of_isClassCoord hA
  have hpos := f.filling.isPositiveCoordinates_of_isClassCoord ho hA
  obtain ⟨b₀, hb₀⟩ := f.filling.exists_basis_solidPieceCore
  refine ⟨hval ▸ inv_ne_zero hcap.coreTurn_ne_zero,
    (f.filling.capData hcap hpos hr b₀ hb₀).changeBasis _,
    f.filling.periods_changeBasis_capData hcap hpos hr hb₀ hval, rfl, rfl, fun {G} _ φ hφ => ?_⟩
  obtain ⟨δ, hδ, h⟩ :=
    f.filling.exists_seriesAction_mapSeries_capData hcap hpos hr b₀ hb₀ f.filling.solidPiece.basisH
  rw [h φ hφ (hsign f A hcap hpos r hr b₀ hb₀ δ hδ)]
  rcases Int.units_eq_one_or δ with rfl | rfl <;> simp

/-- **A datum of a solid torus of a capping with the series**, in coordinates which carry a
class. -/
theorem exists_data_series (hsign : HasCapSigns sgn τ) :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E) (j : c.Tori)
      {e : Fin 3 → (c.torus (linearTorus hlin) j).Field}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ z, ((he.toBasisAt (mem_univ z)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (c.torus (linearTorus hlin) j).orientation.toFun z) →
      ∀ {x i A}, (c.torus (linearTorus hlin) j).IsClassCoord he
          (c.torus (linearTorus hlin) j).basisH x i A → ∀ {r : ℝ}, 0 < r →
        (c.torus (linearTorus hlin) j).basisH.constr ℤ x (c.torusCore (linearTorus hlin) j) ≠ 0 ∧
          ∃ d : (c.torus (linearTorus hlin) j).Data (c.torus (linearTorus hlin) j).basisH,
            d.periods = x ∧ d.strength = r ∧ d.endCoord i = A ∧
            ∀ {G : Type v} [AddCommGroup G] (φ : (c.torus (linearTorus hlin) j).H →+ G),
              (∀ m : ℕ, m • φ (c.torusCore (linearTorus hlin) j) = 0 → m = 0) →
              seriesAction (single (φ (c.torusCore (linearTorus hlin) j)) 1 - 1)
                  (mapSeries (fun z => φ (d.relClass (c.torusCore (linearTorus hlin) j) z))
                    (sgn _ d)) =
                ⇑(single (0 : G) (c.torusSign τ j : ℤ)).coeff
  | _, nil _, j => j.elim
  | _, cons f c, j => match j with
    | .inl u => by
      intro he ho x i A hA r hr
      have h := exists_data_series_solidPiece (sgn := sgn) (τ := τ) f hsign he ho hA hr
      rw [← f.filling.core_fillingTorus (hlin _ f.sign f.isComparison.2)] at h
      exact h
    | .inr j => exists_data_series hsign c j

variable {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)

/-- A datum of a solid torus of a capping is replaced by one with the same class, strength and
coordinates whose series, pushed forward by a map on which the class does not vanish, is killed
to the sign of the filling. -/
private theorem exists_data_series_of_data {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)
    (hsign : HasCapSigns sgn τ) (j : c.Tori) {G : Type v} [AddCommGroup G] {β : G →+ ℤ} {r₀ r : ℝ}
    (φ : (c.torus (linearTorus hlin) j).H →+ G)
    {e : Fin 3 → (c.torus (linearTorus hlin) j).Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ z, ((he.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (c.torus (linearTorus hlin) j).orientation.toFun z)
    (d : (c.torus (linearTorus hlin) j).Data (c.torus (linearTorus hlin) j).basisH)
    (hd : d.periods = r₀ • intClass (c.torus (linearTorus hlin) j).basisH (β.comp φ))
    (hr : d.strength = r) :
    ∃ d' : (c.torus (linearTorus hlin) j).Data (c.torus (linearTorus hlin) j).basisH,
      d'.periods = d.periods ∧ d'.strength = r ∧ d'.endCoord = d.endCoord ∧
        seriesAction (single (φ (c.torusCore (linearTorus hlin) j)) 1 - 1)
            (mapSeries (fun z => φ (d'.relClass (c.torusCore (linearTorus hlin) j) z))
              (sgn _ d')) =
          ⇑(single (0 : G) (c.torusSign τ j : ℤ)).coeff := by
  obtain ⟨i, hi⟩ := c.exists_torus_end (linearTorus hlin) j
  have hA := d.isClassCoord_endCoord he ho i
  obtain ⟨hne, d', h1, h2, h3, h4⟩ :=
    exists_data_series hlin hsign c j he ho hA (hr ▸ d.strength_pos)
  refine ⟨d', h1, h2, funext fun i' => by rw [hi i', h3], h4 φ fun m hm0 => ?_⟩
  by_contra h0
  refine hne ?_
  rw [hd]
  refine (constr_smul_intClass _ r₀ _ _).trans ?_
  have := congrArg β hm0
  rw [map_nsmul, map_zero, smul_eq_zero] at this
  exact mul_eq_zero_of_right _ (Int.cast_eq_zero.2 (this.resolve_left h0))

/-- **Matched data on the cut of a capping with the series of the solid tori in any group** into
which their classes go with the values of the class, extending a datum of the piece. -/
theorem exists_matched_data_series_map (hsign : HasCapSigns sgn τ)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (d₀ : E.manifold.Data E.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    {G : Type v} [AddCommGroup G] {φ : G →+ ℤ}
    (inclG : ∀ j, (c.torus (linearTorus hlin) j).H →+ G)
    (hφ : ∀ j, φ.comp (inclG j) =
      β.comp (TorusManifold.mapH ((c.cut (linearTorus hlin)).incl (some j))))
    {e : ∀ a, Fin 3 → (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Field}
    (he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ)
    (ho : ∀ a z, (((he a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).orientation.toFun z) :
    ∃ d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH,
      d none = d₀ ∧
      (∀ a, (d a).periods = r₀ •
        intClass (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH
          (β.comp (TorusManifold.mapH ((c.cut (linearTorus hlin)).incl a)))) ∧
      (c.cut (linearTorus hlin)).IsMatched d d₀.strength ∧
      ∀ j, seriesAction (single (inclG j (c.torusCore (linearTorus hlin) j)) 1 - 1)
        (mapSeries (fun z => inclG j
          ((d (some j)).relClass (c.cutCentre (linearTorus hlin) (some j)) z))
            (sgn _ (d (some j)))) =
        ⇑(single (0 : G) (c.torusSign τ j : ℤ)).coeff := by
  obtain ⟨d, hd, hp, hm⟩ := c.exists_matched_data (linearTorus hlin)
    (fun f => f.filling.seamMap_fillingTorus _) d₀ hd₀ he ho fun j i A hA => by
      obtain ⟨-, d, h1, h2, h3, -⟩ :=
        exists_data_series.{v} hlin hsign c j (he (some j)) (ho (some j)) hA d₀.strength_pos
      exact ⟨d, h1, h2, h3⟩
  have hex := fun j => exists_data_series_of_data hlin c hsign j (inclG j) (he (some j))
    (ho (some j)) (d (some j))
    ((hp (some j)).trans (congrArg (fun ψ => r₀ •
      intClass (c.torus (linearTorus hlin) j).basisH ψ) (hφ j).symm))
    (hm.strength_eq (some j))
  choose d' hd'p hd'r hd'e hd's using hex
  let D : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
      (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH
    | none => d none
    | some j => d' j
  have hDe : ∀ a, (D a).endCoord = (d a).endCoord
    | none => rfl
    | some j => hd'e j
  refine ⟨D, hd, fun a => ?_, ⟨fun a => ?_, fun k y => ?_⟩, hd's⟩
  · rcases a with _ | j
    · exact hp none
    · exact (hd'p j).trans (hp (some j))
  · rcases a with _ | j
    · exact hm.strength_eq none
    · exact hd'r j
  · have h := hm.sideMap_flip k y
    simp only [TorusCut.sideMap, hDe] at h ⊢
    exact h

/-- **Matched data on the cut of a capping with the series of the solid tori**, extending a datum
of the piece. -/
theorem exists_matched_data_series (hsign : HasCapSigns sgn τ)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (d₀ : E.manifold.Data E.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    {e : ∀ a, Fin 3 → (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Field}
    (he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ)
    (ho : ∀ a z, (((he a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).orientation.toFun z) :
    ∃ d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH,
      d none = d₀ ∧
      (∀ a, (d a).periods = r₀ •
        intClass (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH
          (β.comp (TorusManifold.mapH ((c.cut (linearTorus hlin)).incl a)))) ∧
      (c.cut (linearTorus hlin)).IsMatched d d₀.strength ∧
      ∀ j, seriesAction (single (c.closedCore (linearTorus hlin) j) 1 - 1)
        (mapSeries (fun z => TorusManifold.mapH ((c.cut (linearTorus hlin)).incl (some j))
          ((d (some j)).relClass (c.cutCentre (linearTorus hlin) (some j)) z))
            (sgn _ (d (some j)))) =
        ⇑(single (0 : c.closed.manifold.H) (c.torusSign τ j : ℤ)).coeff :=
  c.exists_matched_data_series_map hlin hsign d₀ hd₀
    (fun j => TorusManifold.mapH ((c.cut (linearTorus hlin)).incl (some j))) (fun _ => rfl) he ho

variable {E₁ E₂ M : (ofDegree fillSign glueSign).Piece}
  (f : (ofDegree fillSign glueSign).Glue E₁ E₂ M) (c' : Capping M)

/-- **Matched data on the cut of a gluing followed by a capping with the series of the solid
tori**, extending matched data of the factors. -/
theorem exists_matched_glueData_series (hsign : HasCapSigns sgn τ) (hf : f.gluing.IsLinear)
    {β : c'.closed.manifold.H →+ ℤ} {r₀ r : ℝ}
    (d₁ : E₁.manifold.Data E₁.manifold.basisH) (d₂ : E₂.manifold.Data E₂.manifold.basisH)
    (hd₁ : d₁.periods = r₀ • intClass E₁.manifold.basisH
      ((β.comp c'.incl).comp f.gluing.inclH₁))
    (hd₂ : d₂.periods = r₀ • intClass E₂.manifold.basisH
      ((β.comp c'.incl).comp f.gluing.inclH₂))
    (hr₁ : d₁.strength = r) (hr₂ : d₂.strength = r)
    (hflip : ∀ (k : Fin f.gluing.numSeams) (y : Fin 3 → ℝ),
      f.gluing.seamMap k (torusCover (d₁.endCoord (f.gluing.slot₁ k) y)).1 =
        (torusCover (d₂.endCoord (f.gluing.slot₂ k) (seamFlip y))).1)
    {e : ∀ a, Fin 3 → (c'.gluePiece (linearTorus hlin) E₁ E₂ a).Field}
    (he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ)
    (ho : ∀ a z, (((he a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (c'.gluePiece (linearTorus hlin) E₁ E₂ a).orientation.toFun z) :
    ∃ d : ∀ a, (c'.gluePiece (linearTorus hlin) E₁ E₂ a).Data
        (c'.gluePiece (linearTorus hlin) E₁ E₂ a).basisH,
      d none = d₁ ∧ d (some (.inl ())) = d₂ ∧
      (∀ a, (d a).periods = r₀ • intClass (c'.gluePiece (linearTorus hlin) E₁ E₂ a).basisH
        (β.comp (TorusManifold.mapH ((c'.glueCut (linearTorus hlin) f).incl a)))) ∧
      (c'.glueCut (linearTorus hlin) f).IsMatched d r ∧
      ∀ j, seriesAction (single (c'.closedCore (linearTorus hlin) j) 1 - 1)
        (mapSeries (fun z => TorusManifold.mapH
            ((c'.glueCut (linearTorus hlin) f).incl (some (.inr j)))
          ((d (some (.inr j))).relClass
            (c'.glueCentre (linearTorus hlin) E₁ E₂ (some (.inr j))) z))
            (sgn _ (d (some (.inr j))))) =
        ⇑(single (0 : c'.closed.manifold.H) (c'.torusSign τ j : ℤ)).coeff := by
  have hr : 0 < r := hr₁ ▸ d₁.strength_pos
  obtain ⟨d, h₁, h₂, hp, hm⟩ := exists_matched_glueData (linearTorus hlin)
    (fun f => f.filling.seamMap_fillingTorus _) f c' hf d₁ d₂ hd₁ hd₂ hr₁ hr₂ hflip he ho
    fun j i A hA => by
      obtain ⟨-, d, h1, h2, h3, -⟩ :=
        exists_data_series.{0} hlin hsign c' j (he (some (.inr j))) (ho (some (.inr j))) hA hr
      exact ⟨d, h1, h2, h3⟩
  have hex := fun j => exists_data_series_of_data hlin c' hsign j _ (he (some (.inr j)))
    (ho (some (.inr j))) (d (some (.inr j))) (hp (some (.inr j))) (hm.strength_eq _)
  choose d' hd'p hd'r hd'e hd's using hex
  let D : ∀ a, (c'.gluePiece (linearTorus hlin) E₁ E₂ a).Data
      (c'.gluePiece (linearTorus hlin) E₁ E₂ a).basisH
    | none => d none
    | some (.inl u) => d (some (.inl u))
    | some (.inr j) => d' j
  have hDe : ∀ a, (D a).endCoord = (d a).endCoord
    | none => rfl
    | some (.inl u) => rfl
    | some (.inr j) => hd'e j
  refine ⟨D, h₁, h₂, fun a => ?_, ⟨fun a => ?_, fun k y => ?_⟩, hd's⟩
  · rcases a with _ | u | j
    exacts [hp none, hp _, (hd'p j).trans (hp _)]
  · rcases a with _ | u | j
    exacts [hm.strength_eq none, hm.strength_eq _, hd'r j]
  · have h := hm.sideMap_flip k y
    simp only [TorusCut.sideMap, hDe] at h ⊢
    exact h

end Capping

end SeibergWitten.TorsionSide.Comparison

end
