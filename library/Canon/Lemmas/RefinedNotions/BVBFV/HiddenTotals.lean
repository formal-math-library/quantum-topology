/-
Faces in the bulk that cancel in total.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.FieldTheory.BVBFV.LawfulInteraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.TwoVertexTotal

/-!
# Faces in the bulk that cancel in total

The faces in the bulk enter the modified quantum master equation with a constant and a power of `ħ`
that depend on the number of edges of a graph only, for given vertices.  So they cancel if and only
if, for each number of edges, the faces of all graphs do.

## Main results

* `RefinedNotions.sum_interiorFaces_eq_zero_iff`: faces that cancel for each number of edges.
* `RefinedNotions.sum_eq_zero_of_graphs`: sums that vanish graph by graph.
* `RefinedNotions.interiorFaceSum_eq_zero_of_totals`: **the faces in the bulk cancel.**

This file contains lemmas and an auxiliary definition only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace RefinedNotions

open _root_.BVBFV _root_.BVBFV.FeynmanGraph FieldTheoryResults.BVBFV

section Graphs

/-- The length of a list by the values of a function on it. -/
private theorem length_eq_sum_countP {α β : Type*} [Fintype β] [DecidableEq β] (f : α → β)
    (L : List α) : L.length = ∑ b, L.countP fun a => f a = b := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.countP_cons, Finset.sum_add_distrib, ih]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {V : BFLikeTheory n M (1 : ι → ℤ)} {k m : ℕ}
  {J : Fin m → Bool × List ι}

open Classical in
/-- A sum over Feynman graphs that vanishes for all numbers of edges between the vertices and of
leaves at the vertices vanishes for each number of edges. -/
theorem sum_eq_zero_of_graphs {R : Type*} [AddCommMonoid R] {F : FeynmanGraph V k J → R}
    (h : ∀ (E : Fin k ⊕ Fin m → Fin k ⊕ Fin m → ℕ) (L : Fin k ⊕ Fin m → Bool → ℕ),
      ∑ Γ : FeynmanGraph V k J with
        (∀ a b, Γ.edges.countP (fun e => e.1.vertex = a ∧ e.2.vertex = b) = E a b) ∧
          ∀ a t, Γ.leaves.countP (fun g => g.vertex = a ∧ g.field.isLeft = t) = L a t, F Γ = 0)
    (e : ℕ) : ∑ Γ : FeynmanGraph V k J with Γ.edges.length = e, F Γ = 0 := by
  let E (Γ : FeynmanGraph V k J) (a b : Fin k ⊕ Fin m) : ℕ :=
    Γ.edges.countP fun e => e.1.vertex = a ∧ e.2.vertex = b
  let L (Γ : FeynmanGraph V k J) (a : Fin k ⊕ Fin m) (t : Bool) : ℕ :=
    Γ.leaves.countP fun g => g.vertex = a ∧ g.field.isLeft = t
  have hE (Γ : FeynmanGraph V k J) : Γ.edges.length = ∑ a, ∑ b, E Γ a b := by
    rw [length_eq_sum_countP (fun e => (e.1.vertex, e.2.vertex)) Γ.edges, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, E]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun Γ => (E Γ, L Γ))
    (t := Finset.univ.image fun Γ : FeynmanGraph V k J => (E Γ, L Γ))
    fun Γ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : ∑ a, ∑ b, z.1 a b = e
  · refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (h z.1 z.2)
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, funext_iff, hE]
    exact and_iff_right_of_imp fun h' => by simp only [h'.1, hz]
  · refine Finset.sum_eq_zero fun Γ hΓ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ
    exact absurd (by rw [← hΓ.2, ← hE, hΓ.1]) hz

end Graphs

section Totals

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  (V : BFLikeTheory n P.M (1 : ι → ℤ)) {K : ℕ} (l : List (W.fields ι).Point)

/-- How the face of a graph with `e` edges enters the master equation. -/
private def faceTerm (K : ℕ) (e : ℕ) : ℂ →+ LaurentPolynomial ℂ where
  toFun z := hbarMonomial ((-1) ^ (n + 1) * Complex.I * (Complex.I ^ K *
    (∏ b, blockConstant n (blockAt W.gaugeData l b).1 (blockAt W.gaugeData l b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ e) * z)
    ((e : ℤ) - K - ∑ b, ((blockAt W.gaugeData l b).2.length : ℤ) + 1)
  map_zero' := by simp [hbarMonomial]
  map_add' a b := by rw [mul_add, hbarMonomial, map_add, add_mul]; rfl

/-- Different numbers of edges enter with different powers of `ħ`. -/
private theorem sum_faceTerm_eq_zero_iff (s : Finset ℕ) (f : ℕ → ℂ) :
    ∑ e ∈ s, faceTerm W l K e (f e) = 0 ↔ ∀ e ∈ s, f e = 0 := by
  refine ⟨fun h e he => ?_, fun h => Finset.sum_eq_zero fun e he => by rw [h e he, map_zero]⟩
  have hcoeff (b : ℕ → ℂ) (d : ℤ) :
      (∑ i ∈ s, hbarMonomial (b i) ((i : ℤ) - K - d + 1)).coeff ((e : ℤ) - K - d + 1) = b e := by
    simp [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, he]
  have h := (hcoeff _ _).symm.trans (congrArg (fun p => p.coeff
    ((e : ℤ) - K - ∑ b, ((blockAt W.gaugeData l b).2.length : ℤ) + 1)) h)
  have h0 : ∏ b, blockConstant n (blockAt W.gaugeData l b).1 (blockAt W.gaugeData l b).2.length ≠
      0 := Finset.prod_ne_zero_iff.2 fun b _ => by
    rw [blockConstant]
    split_ifs <;> simp
  simpa [h0] using h

/-- A decorated graph is determined by its pairing. -/
private theorem sigma_next_injective :
    Function.Injective fun z : Σ Γ : FeynmanGraph V K (boundaryWord l), Γ.Decoration =>
      (⟨z.1.monomial, z.2.next⟩ : Σ τ : Fin K → V.Monomial,
        FeynmanGraph.HalfEdge V τ (boundaryWord l) →
          FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length) := by
  rintro ⟨Γ, δ⟩ ⟨Γ', δ'⟩ h
  have hleft {Γ : FeynmanGraph V K (boundaryWord l)} (δ : Γ.Decoration) :
      (fun x => (δ.next x).getLeft?) = Γ.partner := funext fun x => by
    first
    | exact ResidualSpace.getLeft?_next ..
    | (unfold FeynmanGraph.Decoration.next; split <;> simp [*])
  have hδ {Γ : FeynmanGraph V K (boundaryWord l)} {δ δ' : Γ.Decoration}
      (h : δ.next = δ'.next) : δ = δ' := by
    have he (x : {x // Γ.partner x = none}) :=
      open FeynmanGraph ResidualSpace in
      Decoration.next_eq_inr.1 ((congrFun h x.1).symm.trans
        (Decoration.next_eq_inr.2 ⟨x.2, rfl⟩))
    have he' (x : {x // Γ.partner x = none}) := (he x).choose_spec.symm
    first
    | exact funext he'
    | exact Subtype.ext (funext he')
    | exact funext fun x => Subtype.ext (he' x)
    | exact Equiv.ext he'
    | exact Equiv.ext fun x => Subtype.ext (he' x)
    | exact Subtype.ext (Equiv.ext fun x => Subtype.ext (he' x))
    | exact Subtype.ext (funext fun x => Subtype.ext (he' x))
    | (cases δ; cases δ'; congr 1; exact funext he')
    | (cases δ; cases δ'; congr 1; exact Equiv.ext fun x => Subtype.ext (he' x))
  have hp : (⟨Γ.monomial, Γ.partner⟩ : Σ τ : Fin K → V.Monomial,
      FeynmanGraph.HalfEdge V τ (boundaryWord l) →
        Option (FeynmanGraph.HalfEdge V τ (boundaryWord l))) = ⟨Γ'.monomial, Γ'.partner⟩ := by
    rw [← hleft δ, ← hleft δ']
    exact congrArg (fun z : (Σ τ : Fin K → V.Monomial,
      FeynmanGraph.HalfEdge V τ (boundaryWord l) →
        FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length) =>
      (⟨z.1, fun x => (z.2 x).getLeft?⟩ : Σ τ : Fin K → V.Monomial,
        FeynmanGraph.HalfEdge V τ (boundaryWord l) →
          Option (FeynmanGraph.HalfEdge V τ (boundaryWord l)))) h
  have hΓ : Γ = Γ' := by
    clear h δ δ'
    obtain ⟨D, hD⟩ := Γ
    obtain ⟨D', hD'⟩ := Γ'
    cases D
    cases D'
    simp only [Sigma.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    obtain rfl := eq_of_heq hp
    rfl
  subst hΓ
  have hnext : δ.next = δ'.next := eq_of_heq (Sigma.mk.inj h).2
  rw [hδ hnext]

open Classical in
/-- **Faces cancel in the master equation** if and only if they do for each number of edges. -/
theorem sum_interiorFaces_eq_zero_iff {F : Finset (InteriorStratum K)} :
    ∑ T ∈ F, ∑ τ : Fin K → V.toInteraction.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V.toInteraction W.gaugeData τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
            graphFaceValue Γ (Sum.inr T)) (graphExponent Γ + 1) = 0 ↔
      ∀ e, ∑ T ∈ F, ∑ Γ : FeynmanGraph V K (boundaryWord l) with Γ.edges.length = e,
        ∑ δ : Γ.Decoration,
          graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T) = 0 := by
  let I := Finset.univ.image fun Γ : FeynmanGraph V K (boundaryWord l) => Γ.edges.length
  have hI (Γ : FeynmanGraph V K (boundaryWord l)) : Γ.edges.length ∈ I :=
    Finset.mem_image_of_mem _ (Finset.mem_univ Γ)
  have hterm (T : InteriorStratum K) : ∑ τ : Fin K → V.toInteraction.Monomial,
      ∑ Γ ∈ Finset.univ.filter (IsGraph V.toInteraction W.gaugeData τ l),
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          graphFaceValue Γ (Sum.inr T)) (graphExponent Γ + 1) =
      ∑ e ∈ I, faceTerm W l K e (∑ Γ : FeynmanGraph V K (boundaryWord l) with Γ.edges.length = e,
        ∑ δ : Γ.Decoration,
          graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T)) := by
    trans ∑ Γ : FeynmanGraph V K (boundaryWord l), ∑ δ : Γ.Decoration,
      hbarMonomial ((-1) ^ (n + 1) * Complex.I *
        graphConstant (V := V.toInteraction) (G := W.gaugeData) δ.next *
          graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T))
        (graphExponent (V := V.toInteraction) (G := W.gaugeData) δ.next + 1)
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Eq.symm (Finset.sum_nbij
        (fun z : (Σ Γ : FeynmanGraph V K (boundaryWord l), Γ.Decoration) =>
          ⟨z.1.monomial, z.2.next⟩)
        (fun z _ => Finset.mem_sigma.2
          ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isGraph_next z.2⟩⟩)
        (sigma_next_injective W V l).injOn (fun z hz => ?_) fun _ _ => rfl)
      obtain ⟨Γ, δ, h⟩ := W.exists_next_eq
        (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hz)).2).2
      exact ⟨⟨Γ, δ⟩, Finset.mem_coe.2 (Finset.mem_sigma.2
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩), h⟩
    rw [← Finset.sum_fiberwise_of_maps_to fun Γ _ => hI Γ]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [map_sum]
    refine Finset.sum_congr rfl fun Γ hΓ => Finset.sum_congr rfl fun δ _ => ?_
    rw [← (Finset.mem_filter.1 hΓ).2, ← W.edgeCount_next δ]
    rfl
  rw [Finset.sum_congr rfl fun T _ => hterm T, Finset.sum_comm]
  simp only [← map_sum]
  refine (sum_faceTerm_eq_zero_iff W l I _).trans ⟨fun h e => ?_, fun h e _ => h e⟩
  by_cases he : e ∈ I
  · exact h e he
  · exact Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun Γ hΓ =>
      absurd ((Finset.mem_filter.1 hΓ).2 ▸ hI Γ) he

/-- **The faces in the bulk cancel** if, for each number of edges, those where more than two
vertices collapse do in total, and those of two vertices do in total or at each point. -/
theorem interiorFaceSum_eq_zero_of_totals [Fintype ι] [DecidableEq ι]
    (hmany : ∀ e, ∑ T : InteriorStratum K with 2 < T.1.card,
      ∑ Γ : FeynmanGraph V K (boundaryWord l) with Γ.edges.length = e, ∑ δ : Γ.Decoration,
        graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T) = 0)
    (htwo : (∀ e, ∑ T : InteriorStratum K with T.1.card = 2,
      ∑ Γ : FeynmanGraph V K (boundaryWord l) with Γ.edges.length = e, ∑ δ : Γ.Decoration,
        graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T) = 0) ∨
      TwoVertexFacesVanish V.toInteraction W.gaugeData) :
    interiorFaceSum (G := W.gaugeData) V.toInteraction K l = 0 := by
  classical
  simp only [interiorFaceSum, Finset.mul_sum, hbarMonomial_sum]
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm, Finset.sum_comm,
    ← Finset.sum_filter_add_sum_filter_not _ (fun T : InteriorStratum K => T.1.card = 2)]
  refine (congrArg (_ • ·) (congrArg₂ (· + ·) ?_ ((sum_interiorFaces_eq_zero_iff W V l).2
    fun e => ?_))).trans ((congrArg _ (add_zero _)).trans (smul_zero _))
  · rcases htwo with h | h
    · exact (sum_interiorFaces_eq_zero_iff W V l).2 h
    refine Finset.sum_eq_zero fun T hT => sum_graphFaceValue_eq_zero
      (QuantisationTheory.BVBFV.isStokesGaugeData W) V.satisfiesCME_toInteraction l T ?_
    rw [(Finset.mem_filter.1 hT).2]
    exact (QuantisationTheory.BVBFV.twoVertexFacesVanish_iff W.smooth_propagator
      V.satisfiesCME_toInteraction).1 h
  · refine Eq.trans (Finset.sum_congr (Finset.filter_congr fun T _ => ?_) fun _ _ => rfl) (hmany e)
    exact ⟨fun h => lt_of_le_of_ne T.2 (Ne.symm h), fun h => h.ne'⟩

/-- If the faces where more than two vertices collapse vanish at each point, they vanish in total
for each number of edges. -/
theorem sum_graphFaceValue_eq_zero_of_beyondTwo [Fintype ι] [DecidableEq ι]
    (h : HiddenFacesVanishBeyondTwo V.toInteraction W.gaugeData) {T : InteriorStratum K}
    (hT : 2 < T.1.card) (e : ℕ) :
    ∑ Γ : FeynmanGraph V K (boundaryWord l) with Γ.edges.length = e, ∑ δ : Γ.Decoration,
      graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T) = 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hT
  have hT' := sum_graphFaceValue_eq_zero (QuantisationTheory.BVBFV.isStokesGaugeData W)
    V.satisfiesCME_toInteraction l T (fun w x hx q v => by
      rw [show T.1.card - 2 = j + 1 by omega]
      exact QuantisationTheory.BVBFV.hiddenFaceTotal_succ_eq_zero_of_graphs j w x v
        (h j w x hx q v))
  simpa only [Finset.sum_singleton] using
    (sum_interiorFaces_eq_zero_iff W V l (F := {T})).1 (by rwa [Finset.sum_singleton]) e

end Totals

end RefinedNotions
