/-
The parities of the fields of the cuts of cappings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingLeaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.FillingLocality
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Telescope
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TurnedGluedParity

/-!
# The parities of the fields of the cuts of cappings

Along a capping every solid torus brings in the sign of its gluing.  So a composite of the chosen
outward fields of the pieces of the cut has the parity of the chosen field of the closed manifold
times these signs, times the sign of the gluing if one comes first.  Fields glued from turned
fields of matched data have the same parity.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.closedParity_eq_prod_cut`: the parity on the cut
  of a capping.
* `SeibergWitten.TorsionSide.Comparison.Capping.closedParity_eq_prod_glueCut`: that on the cut of
  a gluing followed by a capping.
-/

open scoped Manifold ContDiff
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

/-- The product over the solid tori of a filling followed by a capping. -/
private theorem prod_torusSign_cons
    {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (v : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ)
    {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M)
    (c : Capping M) :
    ∏ j, (cons f c).torusSign v j = v f * ∏ j, c.torusSign v j := by
  have key : ∀ {ι : Type} [Fintype ι] (u : Unit ⊕ ι → ℤˣ),
      ∏ j, u j = u (.inl ()) * ∏ j, u (.inr j) := fun u => by
    rw [Fintype.prod_sum_type, Fintype.prod_unique]
  exact key ((cons f c).torusSign v)

section Cut

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (T : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
    (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
      FillingTorus f.filling)
  (g : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece},
    (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M → ℤˣ)
  (hg : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
    (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
      (T f).gluing.HasSign (g f))

include hg in
/-- A field of the piece and the chosen fields of the solid tori have a composite with the parity
of the capped field times the signs. -/
private theorem exists_composite :
    ∀ {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece} (c : Capping E)
      (Q : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).OutwardField),
      (Q none).bound ≤ -1 →
      (∀ j, ∃ h : ∃ R : (c.torus T j).OutwardField, R.bound ≤ -1, Q (some j) = h.choose) →
      ∃ W : c.closed.manifold.Field, (c.cut T).IsSeamComposite Q W ∧
        c.closed.manifold.closedParity W =
          (∏ j, c.torusSign g j) * c.totalSign * c.closing.fieldSign (Q none)
  | E, nil hE => fun Q _ _ => by
    refine ⟨(Q none).toFun, TorusSplit.isSeamComposite_refl E.manifold hE Q, ?_⟩
    have key : ∀ (Y : TorusManifold) (hY : Y.numEnds = 0) (R : Y.OutwardField) {p q : ℤˣ},
        p = 1 → q = 1 →
          Y.closedParity R.toFun = p * q * (TorusManifold.Closing.ofClosed Y hY).fieldSign R :=
      fun Y hY R p q hp hq => by
        rw [hp, hq, one_mul, one_mul, TorusManifold.Closing.fieldSign,
          TorusManifold.Closing.capField_ofClosed, hY, pow_zero, one_mul]
        rfl
    exact key E.manifold hE (Q none) (Finset.prod_eq_one fun j _ => j.elim) rfl
  | _, cons f c => fun Q hQ hT => by
    obtain ⟨h, e⟩ := hT (.inl ())
    have h₂ : (Q (some (.inl ()))).bound ≤ -1 := by
      rw [e]
      exact h.choose_spec
    obtain ⟨W, hW, hpar⟩ := exists_composite c
      (fun a => match a with
        | none => (T f).gluing.seamField (Q none) (Q (some (.inl ()))) hQ h₂
        | some j => Q (some (.inr j)))
      (max_le hQ h₂) fun j => hT (.inr j)
    refine ⟨W, TorusCut.IsSeamComposite.refine (f := (T f).gluing) (h₁ := hQ) (h₂ := h₂) rfl
      (fun _ => rfl) hW, ?_⟩
    have hfield : c.closing.fieldSign
        ((T f).gluing.seamField (Q none) (Q (some (.inl ()))) hQ h₂) =
          g f * f.sign * (cons f c).closing.fieldSign (Q none) :=
      (TorusManifold.Closing.fieldSign_eq_of_toFun_eq c.closing
        (show ((T f).gluing.seamField (Q none) (Q (some (.inl ()))) hQ h₂).toFun =
          ((T f).gluing.seamField (Q none) h.choose hQ h.choose_spec).toFun from
            congrArg (fun R => (T f).gluing.seamFun (Q none) R) e)).trans
        ((T f).fieldSign_seamField hQ (hg f) f.isComparison.2 h c.closing)
    refine hpar.trans ?_
    show _ * c.closing.fieldSign ((T f).gluing.seamField (Q none) _ hQ h₂) =
      _ * (f.sign * c.totalSign) * _
    rw [hfield, prod_torusSign_cons g f c]
    ac_rfl

variable {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
  (c : Capping E)

include hg in
/-- **The chosen fields of the cut of a capping** have a composite with the parity of the chosen
field of the closed manifold times the signs of the gluings of the solid tori. -/
theorem exists_isSeamComposite_cut
    (h : ∀ a, ∃ Q : (TorusManifold.headed E.manifold (c.torus T) a).OutwardField, Q.bound ≤ -1)
    (hc : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1) :
    ∃ W : c.closed.manifold.Field, (c.cut T).IsSeamComposite (fun a => (h a).choose) W ∧
      c.closed.manifold.closedParity W =
        c.closed.manifold.closedParity hc.choose.toFun * ∏ j, c.torusSign g j := by
  obtain ⟨W, hW, hpar⟩ := exists_composite T g hg c (fun a => (h a).choose) (h none).choose_spec
    fun j => ⟨h (some j), rfl⟩
  have hfield : c.closing.fieldSign (h none).choose =
      c.totalSign * c.closed.manifold.closedParity hc.choose.toFun :=
    (TorusManifold.Closing.sign_eq_fieldSign c.closing (h none)).symm.trans (sign_closing_eq c hc)
  refine ⟨W, hW, (hpar.trans (congrArg _ hfield)).trans ?_⟩
  rw [mul_assoc, ← mul_assoc c.totalSign, Int.units_mul_self, one_mul, mul_comm]

include hg in
/-- **The parity on the cut of a capping**: a field glued from the turned chosen fields of matched
data has the parity of the chosen field of the closed manifold times the signs of the gluings of
the solid tori. -/
theorem closedParity_eq_prod_cut
    (h : ∀ a, ∃ Q : (TorusManifold.headed E.manifold (c.torus T) a).OutwardField, Q.bound ≤ -1)
    (hc : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1) {n : Option c.Tori → ℕ}
    {b : ∀ a, Basis (Fin (n a)) ℤ (TorusManifold.headed E.manifold (c.torus T) a).H}
    {d : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).Data (b a)} {r : ℝ}
    (N : (c.cut T).Neck d) (hd : (c.cut T).IsMatched d r) {X : c.closed.manifold.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X ((c.cut T).pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (h a).choose) z) :
    c.closed.manifold.closedParity X =
      c.closed.manifold.closedParity hc.choose.toFun * ∏ j, c.torusSign g j := by
  obtain ⟨W, hW, hpar⟩ := exists_isSeamComposite_cut T g hg c h hc
  exact (N.closedParity_eq_of_isSeamComposite hd (fun a => (h a).choose_spec) hX hX0 hdir
    hW).trans hpar

end Cut

section Glue

variable
  (T : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Piece}
    (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Fill E M), FillingTorus f.filling)
  (g : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Piece},
    (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Fill E M → ℤˣ)
  (hg : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Piece}
    (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Fill E M), (T f).gluing.HasSign (g f))
  {E₁ E₂ M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
    (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Piece}
  (f : Glue _ E₁ E₂ M) (c : Capping M)

include hg in
/-- **The chosen fields of the cut of a gluing followed by a capping** have a composite with the
parity of the chosen field of the closed manifold times the signs of the gluings. -/
theorem exists_isSeamComposite_glueCut
    (h : ∀ a, ∃ Q : (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).OutwardField, Q.bound ≤ -1)
    (hc : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1) :
    ∃ W : c.closed.manifold.Field, (c.glueCut T f).IsSeamComposite (fun a => (h a).choose) W ∧
      c.closed.manifold.closedParity W =
        c.closed.manifold.closedParity hc.choose.toFun * (∏ j, c.torusSign g j) * f.sign := by
  have h₂ : ∃ Q : E₂.manifold.OutwardField, Q.bound ≤ -1 := h (some (.inl ()))
  obtain ⟨W, hW, hpar⟩ := exists_composite T g hg c
    (fun a => match a with
      | none => f.gluing.gluedField (h none) h₂
      | some j => (h (some (.inr j))).choose)
    (max_le (h none).choose_spec h₂.choose_spec) fun j => ⟨h (some (.inr j)), rfl⟩
  refine ⟨W, TorusCut.IsSeamComposite.refine (f := f.gluing) (h₁ := (h none).choose_spec)
    (h₂ := h₂.choose_spec) rfl (fun _ => rfl) hW, hpar.trans ?_⟩
  show _ * c.closing.fieldSign (f.gluing.gluedField (h none) h₂) = _
  rw [fieldSign_gluedField f c (h none) h₂, sign_closing_eq c hc,
    mul_mul_mul_comm _ c.totalSign f.sign, ← mul_assoc c.totalSign c.totalSign, Int.units_mul_self, one_mul]
  ac_rfl

include hg in
/-- **The parity on the cut of a gluing followed by a capping**: that of the chosen field of the
closed manifold times the signs of the gluings. -/
theorem closedParity_eq_prod_glueCut
    (h : ∀ a, ∃ Q : (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).OutwardField, Q.bound ≤ -1)
    (hc : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1)
    {n : Option (Unit ⊕ c.Tori) → ℕ}
    {b : ∀ a, Basis (Fin (n a)) ℤ (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).H}
    {d : ∀ a, (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).Data (b a)} {r : ℝ}
    (N : (c.glueCut T f).Neck d) (hd : (c.glueCut T f).IsMatched d r)
    {X : c.closed.manifold.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X ((c.glueCut T f).pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (h a).choose) z) :
    c.closed.manifold.closedParity X =
      c.closed.manifold.closedParity hc.choose.toFun * (∏ j, c.torusSign g j) * f.sign := by
  obtain ⟨W, hW, hpar⟩ := exists_isSeamComposite_glueCut T g hg f c h hc
  exact (N.closedParity_eq_of_isSeamComposite hd (fun a => (h a).choose_spec) hX hX0 hdir
    hW).trans hpar

end Glue

end SeibergWitten.TorsionSide.Comparison.Capping

end
