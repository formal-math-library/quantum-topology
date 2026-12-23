/-
Classes of stable graphs with coloured legs and half-edges.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph

/-!
# Coloured stable graphs

A colouring gives every leg and half-edge of a stable graph a colour.  The vertices get the
classes of the colours at them and the edges the numbers of the colours at their ends; the term of
a graph sums over the colours of its half-edges, those of the legs being given.

## Main definitions

* `StableMappingClass.Recon.IsColouredFamily Φ`: even classes, natural under relabelling.
* `colouredClass`, `colouredWeight`, `colouredTerm`: one colouring and the sum over colourings.

## Main results

* `sum_colourings_eq_of_subset`, `colouredTerm_eq_of_subset`: colours with vanishing classes may
  be left out.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {C : Type} {g n : ℕ}

/-- Classes of coloured points which are even and natural under relabelling. -/
structure IsColouredFamily (Φ : ∀ g m, (Fin m → C) → ComplexCohomology (M.space g m)) : Prop where
  /-- The classes are even. -/
  isEvenClass : ∀ g m, 2 < 2 * g + m → ∀ c, IsEvenClass (Φ g m c)
  /-- They are natural in the labels. -/
  relabel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) c,
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (Φ g m c) = Φ g m (c ∘ σ)

variable (Φ : ∀ g m, (Fin m → C) → ComplexCohomology (M.space g m)) (E : C → C → ℂ)
  (Γ : StableGraph g n)

/-- The class of a colouring: the product over the vertices of their classes. -/
def colouredClass (f : Γ.Slot → C) :
    ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) :=
  (List.ofFn fun w => ComplexCohomology.pullback
    ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
    (Φ (Γ.genus w) (Γ.valence w) (f ∘ Γ.slot w))).prod

/-- The number of a colouring: the product over the edges. -/
def colouredWeight (f : Γ.Slot → C) : ℂ :=
  ∏ e, E (f (.inr (e, false))) (f (.inr (e, true)))

/-- A colouring with a vertex of class zero has class zero. -/
theorem colouredClass_eq_zero {f : Γ.Slot → C} (w : Fin Γ.numVertices)
    (h : Φ (Γ.genus w) (Γ.valence w) (f ∘ Γ.slot w) = 0) : colouredClass Φ Γ f = 0 :=
  List.prod_eq_zero (List.mem_ofFn.2 ⟨w, by rw [h, map_zero]⟩)

variable {Φ} in
/-- The class of a colouring is even. -/
theorem isEvenClass_colouredClass (hΦ : IsColouredFamily Φ) (f : Γ.Slot → C) :
    IsEvenClass (colouredClass Φ Γ f) :=
  IsEvenClass.list_prod fun a ha => by
    obtain ⟨w, rfl⟩ := List.mem_ofFn.1 ha
    exact (hΦ.isEvenClass _ _ (Γ.two_lt_valence w) _).pullback _

/-- The colourings with the given colours at the legs and those of the half-edges in `S`. -/
def colourings (S : Finset C) (p : Fin n → C) : Finset (Γ.Slot → C) :=
  Fintype.piFinset (Sum.elim (fun l => {p l}) fun _ => S)

/-- Membership of the colourings. -/
theorem mem_colourings {S : Finset C} {p : Fin n → C} {f : Γ.Slot → C} :
    f ∈ colourings Γ S p ↔ (∀ l, f (.inl l) = p l) ∧ ∀ h, f (.inr h) ∈ S := by
  rw [colourings, Fintype.mem_piFinset, Sum.forall]
  simp

/-- The sum over the colourings. -/
def colouredTerm (S : Finset C) (p : Fin n → C) :
    ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) :=
  ∑ f ∈ colourings Γ S p, colouredWeight E Γ f • colouredClass Φ Γ f

variable {Φ} in
/-- The sum over the colourings is even. -/
theorem isEvenClass_colouredTerm (hΦ : IsColouredFamily Φ) (S : Finset C) (p : Fin n → C) :
    IsEvenClass (colouredTerm Φ E Γ S p) :=
  IsEvenClass.sum fun f _ => (isEvenClass_colouredClass Γ hΦ f).smul _

/-- **Colours with vanishing classes may be left out**, whatever the numbers of the
colourings. -/
theorem sum_colourings_eq_of_subset {S T : Finset C} (hST : S ⊆ T) (p : Fin n → C)
    (h : ∀ w c a, c a ∉ S → Φ (Γ.genus w) (Γ.valence w) c = 0) (u : (Γ.Slot → C) → ℂ) :
    ∑ f ∈ colourings Γ T p, u f • colouredClass Φ Γ f =
      ∑ f ∈ colourings Γ S p, u f • colouredClass Φ Γ f := by
  refine (Finset.sum_subset (fun f hf => ?_) fun f hf hfS => ?_).symm
  · rw [mem_colourings] at hf ⊢
    exact ⟨hf.1, fun x => hST (hf.2 x)⟩
  · rw [mem_colourings] at hf hfS
    obtain ⟨x, hx⟩ : ∃ x, f (.inr x) ∉ S := by
      by_contra hall
      push Not at hall
      exact hfS ⟨hf.1, hall⟩
    obtain ⟨⟨w, a⟩, ha⟩ := (bijective_slot Γ).2 (.inr x)
    rw [colouredClass_eq_zero Φ Γ w (h w (f ∘ Γ.slot w) a
      (by rw [Function.comp_apply, show Γ.slot w a = .inr x from ha]; exact hx)), smul_zero]

/-- The sum over the colourings does not see colours with vanishing classes. -/
theorem colouredTerm_eq_of_subset {S T : Finset C} (hST : S ⊆ T) (p : Fin n → C)
    (h : ∀ w c a, c a ∉ S → Φ (Γ.genus w) (Γ.valence w) c = 0) :
    colouredTerm Φ E Γ T p = colouredTerm Φ E Γ S p :=
  sum_colourings_eq_of_subset Φ Γ hST p h _

end StableMappingClass.Recon
