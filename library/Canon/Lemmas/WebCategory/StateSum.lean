/-
Evaluation of planar webs by finite state sums.
-/
import Canon.Lemmas.Bicategory.PresentedStrandModel
import Canon.Skein.Spider.PlanarWeb

/-!
# State sums of lists of layers

When the local operator of every piece is a list of weighted states, the operator of a list of
layers is computed by `evalLayers`, so relations between small webs can be checked by evaluation.

* `Skein.StateSum.stateOp_eq_zero_of_evalTerms`: a combination of webs with vanishing coefficients
  has vanishing operator.
* `Skein.PlanarWebCategory.stateOp_eq_of_homMk_eq`: a strand model in which all relations vanish
  gives invariants of morphisms.
-/

universe u v

open PresentedBicategory

namespace Skein.StateSum

variable {K : Type u} [CommRing K] {L : Type} {G : Type} {Λ : Type v}

/-- The combination of a list of weighted states. -/
noncomputable def toFinsupp (l : List (K × List Λ)) : List Λ →₀ K :=
  (l.map fun p => Finsupp.single p.2 p.1).sum

/-- The local operator of a list-valued one. -/
noncomputable def locOf (f : G → List Λ → List (K × List Λ)) (g : G) (t : List Λ) :
    List Λ →₀ K :=
  toFinsupp (f g t)

variable (f : G → List Λ → List (K × List Λ))

/-- The weighted states that a list of layers makes of a state. -/
def evalLayers : List (PresentedBicategory.Layer L G) → List Λ → List (K × List Λ)
  | [], s => [(1, s)]
  | x :: d, s =>
      if x.1.length + x.2.2.length ≤ s.length then
        (f x.2.1 ((s.drop x.1.length).take (s.length - x.2.2.length - x.1.length))).flatMap fun p =>
          (evalLayers d (s.take x.1.length ++ p.2 ++ s.drop (s.length - x.2.2.length))).map
            fun r => (p.1 * r.1, r.2)
      else []

/-- The weighted states of a combination of lists of layers. -/
def evalTerms (d : List (K × List (PresentedBicategory.Layer L G))) (s : List Λ) :
    List (K × List Λ) :=
  d.flatMap fun c => (evalLayers f c.2 s).map fun r => (c.1 * r.1, r.2)

/-- The coefficient of a state in a list of weighted states. -/
def coeffOf [DecidableEq Λ] (l : List (K × List Λ)) (o : List Λ) : K :=
  (l.map fun p => if p.2 = o then p.1 else 0).sum

/-- The combination of two lists of weighted states. -/
theorem toFinsupp_append (l l' : List (K × List Λ)) :
    toFinsupp (l ++ l') = toFinsupp l + toFinsupp l' := by
  simp [toFinsupp]

/-- Scaling a list of weighted states. -/
theorem toFinsupp_map_mul (c : K) (l : List (K × List Λ)) :
    toFinsupp (l.map fun r => (c * r.1, r.2)) = c • toFinsupp l := by
  induction l with
  | nil => simp [toFinsupp]
  | cons a l ih =>
    simp only [toFinsupp, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, Finsupp.smul_single, smul_eq_mul]

/-- The coefficients of the combination. -/
theorem toFinsupp_apply [DecidableEq Λ] (l : List (K × List Λ)) (o : List Λ) :
    toFinsupp l o = coeffOf l o := by
  induction l with
  | nil => simp [toFinsupp, coeffOf]
  | cons a l ih =>
    simp only [toFinsupp, coeffOf, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih, Finsupp.single_apply]

/-- The operator of a list of layers is the state sum. -/
theorem stateOp_prod (d : List (PresentedBicategory.Layer L G)) (s : List Λ) :
    stateOp (locOf f) ((d.map (FreeAlgebra.ι K)).prod) (Finsupp.single s 1) =
      toFinsupp (evalLayers f d s) := by
  induction d generalizing s with
  | nil => simp [evalLayers, toFinsupp]
  | cons x d ih =>
    rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply, stateOp_ι,
      labelOp_single, evalLayers]
    split
    · generalize s.take x.1.length = pre, s.drop (s.length - x.2.2.length) = post
      simp only [locOf]
      generalize f x.2.1 _ = l
      induction l with
      | nil => simp [toFinsupp]
      | cons a l ihl =>
        rw [List.flatMap_cons, toFinsupp_append, toFinsupp_map_mul, ← ihl,
          show a :: l = [a] ++ l from rfl, toFinsupp_append, map_add, map_add]
        congr 1
        rw [← ih]
        simp only [toFinsupp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [← Finsupp.smul_single_one a.2 a.1, map_smul, map_smul, embed_single]
    · simp [toFinsupp]

/-- A combination of webs all whose coefficients vanish has vanishing operator. -/
theorem stateOp_eq_zero_of_evalTerms [DecidableEq Λ] {m : PreCell K L G}
    (d : List (K × List (PresentedBicategory.Layer L G))) (s : List Λ)
    (hm : m = (d.map fun c => c.1 • ((c.2).map (FreeAlgebra.ι K)).prod).sum)
    (h : ∀ o ∈ (evalTerms f d s).map Prod.snd, coeffOf (evalTerms f d s) o = 0) :
    stateOp (locOf f) m (Finsupp.single s 1) = 0 := by
  have e : stateOp (locOf f) m (Finsupp.single s 1) = toFinsupp (evalTerms f d s) := by
    subst hm
    clear h
    induction d with
    | nil => simp [evalTerms, toFinsupp]
    | cons c d ih =>
      rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, ih, stateOp_prod]
      simp only [evalTerms, List.flatMap_cons, toFinsupp_append, toFinsupp_map_mul]
  rw [e]
  ext o
  rw [toFinsupp_apply, Finsupp.coe_zero, Pi.zero_apply]
  by_cases ho : o ∈ (evalTerms f d s).map Prod.snd
  · exact h o ho
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun he => ho (List.mem_map.2 ⟨p, hp, he⟩)

end Skein.StateSum

namespace Skein.PlanarWebCategory

open PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K} {Λ : Type v}

/-- In a strand model in which the isotopy moves and the relations vanish, equal morphisms have
equal operators. -/
theorem stateOp_eq_of_homMk_eq (M : StrandModel K Piece.dom (Piece.cod (S := S)) Λ)
    (hR : ∀ x y ρ, ρ ∈ S.isotopyRelations K x y ∪ rel x y → ρ ∈ webSpan K x y →
      ∀ s ∈ M.states x, stateOp M.loc ρ (Finsupp.single s 1) = 0)
    {s t : PlanarWebCategory S rel} {m n : S.Diagram K} {hm : m ∈ webSpan K s.word t.word}
    {hn : n ∈ webSpan K s.word t.word} (h : (homMk m hm : s ⟶ t) = homMk n hn)
    {σ : List Λ} (hσ : σ ∈ M.states s.word) :
    stateOp M.loc m (Finsupp.single σ 1) = stateOp M.loc n (Finsupp.single σ 1) := by
  have key := M.stateOp_eq_zero (fun _ x y ρ hρ hc => hR x y ρ hρ hc) (Hom₂.mk_eq_mk_iff.1 h)
    (Finsupp.single_mem_supported K 1 hσ)
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at key

/-- Isotopic webs have equal morphisms. -/
theorem homMk_eq_of_isotopic {s t : PlanarWebCategory S rel} {d d' : S.Web s.word t.word}
    (h : Isotopic d d') :
    (homMk (layerProd K d.1) (prod_mem_cells d.2) : s ⟶ t) =
      homMk (layerProd K d'.1) (prod_mem_cells d'.2) := by
  induction h with
  | rel x y h => exact homMk_eq_of_isotopyStep h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Skein.PlanarWebCategory
