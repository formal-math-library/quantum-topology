import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Expressions

/-!
# The weights of the pins

The product of the weights of the pins is an expression in the classes, and it is zero at the
choices that violate a pin.  So a localisation sum over the flag points is a sum over all choices.

## Main results

* `HodgeRiemann.Configuration.IsValid.exists_pinWeight_eq`
* `HodgeRiemann.Configuration.IsValid.pinWeight_eq_zero`
-/

open Finset Polynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) (k : ℕ)

/-- The product of the weights of the pins at a choice. -/
noncomputable def pinWeight (d : c.Choice) : MvPolynomial (c.Param k) ℝ :=
  ∏ g, (match c.pin g with
    | none => 1
    | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
        (c.coord k b - c.coord k (d.1 g))) *
    match c.pinRest g with
    | none => 1
    | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
        ∏ s ∈ (c.span g).erase (d.1 g), (c.coord k b - c.coord k s)

variable {c k} (hc : c.IsValid)

include hc

/-- A pinned choice that violates a pin has weight zero. -/
theorem IsValid.pinWeight_eq_zero {d : c.Choice} (hd : ∀ g, d.1 g ∈ c.span g)
    (h : ¬ ((∀ g r, c.pin g = some r → d.1 g ∈ c.kernel d.2 r) ∧
      ∀ g r, c.pinRest g = some r → (c.span g).erase (d.1 g) ⊆ c.kernel d.2 r)) :
    c.pinWeight k d = 0 := by
  simp only [not_and_or, not_forall] at h
  rcases h with ⟨g, r, hr, hg⟩ | ⟨g, r, hr, hg⟩
  · refine prod_eq_zero (mem_univ g) (mul_eq_zero_of_left ?_ _)
    simp only [hr]
    exact prod_eq_zero (mem_sdiff.2 ⟨hc.span_block g r (Or.inl hr) (hd g), hg⟩) (sub_self _)
  · refine prod_eq_zero (mem_univ g) (mul_eq_zero_of_right _ ?_)
    simp only [hr]
    obtain ⟨s, hs, hsK⟩ := not_subset.1 hg
    exact prod_eq_zero (mem_sdiff.2 ⟨hc.span_block g r (Or.inr hr) (mem_of_mem_erase hs), hsK⟩)
      (prod_eq_zero hs (sub_self _))

/-- The product of the values of a polynomial at the coordinates outside a kernel set is an
expression. -/
theorem IsValid.exists_prod_compl_eq (φ : (c.exprs k c.numNodes)[X]) :
    ∀ r : Fin c.numNodes, ∃ G : c.exprs k c.numNodes, ∀ d : c.Choice, c.IsPick d.2 →
      (G : c.Choice → MvPolynomial (c.Param k) ℝ) d =
        ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
          (φ.map (c.evalAt k _ d).toRingHom).eval (c.coord k b) := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    obtain ⟨G, hG⟩ : ∃ G : c.exprs k c.numNodes, ∀ d : c.Choice, c.IsPick d.2 →
        (G : c.Choice → MvPolynomial (c.Param k) ℝ) d =
          ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.upSet d.2 (c.nodeBlock r) (c.up r),
            (φ.map (c.evalAt k _ d).toRingHom).eval (c.coord k b) := by
      rcases hl : c.up r with _ | s
      · exact ⟨1, fun d _ => by simp [upSet]⟩
      · rw [← hc.up_block r s hl]
        exact ih s (c.up_lt r s hl)
    let a : c.exprs k c.numNodes :=
      ⟨_, sub_mem (chern_mem_exprs (o := some r) (c.nodeBlock r)
          (by rintro _ ⟨⟩; exact ⟨r.isLt, rfl⟩))
        (chern_mem_exprs (o := c.up r) (c.nodeBlock r) fun s hs =>
          ⟨s.isLt, hc.up_block r s hs⟩)⟩
    refine ⟨φ.eval a * G, fun d hd => ?_⟩
    have ha : (c.evalAt k _ d) a = c.coord k (d.2 r) :=
      (hc.coord_pick fun s _ => hd s).symm
    have hup : d.2 r ∈ c.upSet d.2 (c.nodeBlock r) (c.up r) := (mem_sdiff.1 (hd r)).1
    have hblock : d.2 r ∈ c.blockSet (c.nodeBlock r) := by
      rcases hl : c.up r with _ | s
      · rwa [hl] at hup
      · rw [hl] at hup
        rw [← hc.up_block r s hl]
        exact kernel_subset_blockSet hc d.2 s hup
    rw [kernel_eq, sdiff_erase hblock, prod_insert (by simp [hup]), ← hG d hd, ← ha]
    exact congrArg (· * (G : c.Choice → MvPolynomial (c.Param k) ℝ) d)
      (Polynomial.eval_map_apply (c.evalAt k _ d).toRingHom a).symm

/-- The product of the weights of the pins is an expression. -/
theorem IsValid.exists_pinWeight_eq : ∃ G : c.exprs k c.numNodes, ∀ d : c.Choice,
    (∀ g, d.1 g ∈ c.span g) → c.IsPick d.2 →
      (G : c.Choice → MvPolynomial (c.Param k) ℝ) d = c.pinWeight k d := by
  have h : ∀ g, ∃ G : c.exprs k c.numNodes, ∀ d : c.Choice, (∀ g, d.1 g ∈ c.span g) →
      c.IsPick d.2 → (G : c.Choice → MvPolynomial (c.Param k) ℝ) d =
        (match c.pin g with
          | none => 1
          | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
              (c.coord k b - c.coord k (d.1 g))) *
        match c.pinRest g with
          | none => 1
          | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
              ∏ s ∈ (c.span g).erase (d.1 g), (c.coord k b - c.coord k s) := by
    intro g
    let u : c.exprs k c.numNodes := ⟨_, group_mem_exprs _ g⟩
    obtain ⟨A, hA⟩ : ∃ G : c.exprs k c.numNodes, ∀ d : c.Choice, (∀ g, d.1 g ∈ c.span g) →
        c.IsPick d.2 → (G : c.Choice → MvPolynomial (c.Param k) ℝ) d =
        match c.pin g with
          | none => 1
          | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
              (c.coord k b - c.coord k (d.1 g)) := by
      rcases c.pin g with _ | r
      · exact ⟨1, fun _ _ _ => rfl⟩
      · obtain ⟨G, hG⟩ := hc.exists_prod_compl_eq (Polynomial.X - C u) r
        exact ⟨G, fun d _ hd => by rw [hG d hd]; simp [u, evalAt_apply]⟩
    obtain ⟨B, hB⟩ : ∃ G : c.exprs k c.numNodes, ∀ d : c.Choice, (∀ g, d.1 g ∈ c.span g) →
        c.IsPick d.2 → (G : c.Choice → MvPolynomial (c.Param k) ℝ) d =
        match c.pinRest g with
          | none => 1
          | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel d.2 r,
              ∏ s ∈ (c.span g).erase (d.1 g), (c.coord k b - c.coord k s) := by
      rcases c.pinRest g with _ | r
      · exact ⟨1, fun _ _ _ => rfl⟩
      · obtain ⟨G, hG⟩ := hc.exists_prod_compl_eq
          (Lagrange.nodal (c.span g) (fun x => algebraMap _ _ (c.coord k x)) /ₘ
            (Polynomial.X - C u)) r
        refine ⟨G, fun d hg hd => ?_⟩
        rw [hG d hd]
        refine prod_congr rfl fun b _ => ?_
        rw [map_divByMonic _ (monic_X_sub_C u)]
        have hN : (Lagrange.nodal (c.span g) fun x =>
            algebraMap _ (c.exprs k c.numNodes) (c.coord k x)).map
              (c.evalAt k _ d).toRingHom = Lagrange.nodal (c.span g) (c.coord k) := by
          simp [Lagrange.nodal, Polynomial.map_prod]
        rw [hN, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          show (c.evalAt k _ d).toRingHom u = c.coord k (d.1 g) from rfl,
          Lagrange.nodal_eq_mul_nodal_erase (hg g),
          mul_divByMonic_cancel_left _ (monic_X_sub_C _), Lagrange.eval_nodal]
    exact ⟨A * B, fun d hg hd => by simp [hA d hg hd, hB d hg hd]⟩
  choose G hG using h
  refine ⟨∏ g, G g, fun d hg hd => ?_⟩
  rw [pinWeight, SubmonoidClass.coe_finsetProd, Finset.prod_apply]
  exact prod_congr rfl fun g _ => hG g d hg hd

end HodgeRiemann.Configuration
