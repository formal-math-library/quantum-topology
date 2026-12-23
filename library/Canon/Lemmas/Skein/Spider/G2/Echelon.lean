/-
Webs with prescribed coordinates at the weight paths, in state models of the G2 spider.
-/
import Canon.Lemmas.Bicategory.PresentedStrandModel
import Canon.Lemmas.Skein.Spider.G2.WeightPaths
import Canon.Skein.Spider.G2Web
import Mathlib.Data.Fintype.Vector
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# An echelon of webs

Take a state model of G2 webs on the seven labels in which the pieces keep the weight and a few
coefficients of the cup, the cap and the vertex do not vanish. Then for every weight path to zero
a combination of webs from the empty word is supported below the path and has a nonzero coefficient
at it. So the combinations of webs take arbitrary values at the paths.

* `Skein.G2.LeadingData`: the conditions on the model.
* `Skein.G2.exists_leading`: the leading combinations.
* `Skein.G2.exists_web_coordinates`: prescribed values at the paths.
-/

open PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

variable {K : Type*} [Field K]
  (M : StrandModel K (Piece.dom (S := singleSignature)) (Piece.cod (S := singleSignature)) Label)

/-- The conditions on a state model under which the echelon works. -/
structure LeadingData : Prop where
  /-- Every label is allowed. -/
  ok : ∀ c a, M.ok c a
  /-- A cup has weight zero. -/
  cup_wt : ∀ a b, M.loc (.cup ()) [] [a, b] ≠ 0 → wt a + wt b = 0
  /-- A cap has weight zero. -/
  cap_wt : ∀ a b, M.loc (.cap ()) [a, b] [] ≠ 0 → wt a + wt b = 0
  /-- A vertex has weight zero. -/
  vertex_wt : ∀ a b c, M.loc (.vertex ()) [] [a, b, c] ≠ 0 → wt a + wt b + wt c = 0
  /-- The cap pairs every label with the opposite one. -/
  cap_ne : ∀ a : Label, M.loc (.cap ()) [a, a.rev] [] ≠ 0
  /-- The cup at the highest and the lowest label. -/
  cup_ne : M.loc (.cup ()) [] [0, 6] ≠ 0
  /-- The coefficients of the vertex that lead the forks and the H-webs. -/
  vertex_ne : ∀ t ∈ [[0, 3, 6], [0, 4, 5], [0, 5, 4], [1, 6, 2], [2, 6, 1]],
    M.loc (.vertex ()) [] t ≠ 0
  /-- A vertex and a cup are independent at two pairs of opposite labels. -/
  mixed_ne : M.loc (.vertex ()) [] [1, 5, 3] * M.loc (.cup ()) [] [0, 6] ≠
    M.loc (.vertex ()) [] [0, 6, 3] * M.loc (.cup ()) [] [1, 5]

/-- One strand turns into two at a vertex. -/
def forkWeb : List singleSignature.Layer :=
  [([], .vertex (), [()]), ([(), ()], .cap (), [])]

/-- Two strands become one at a vertex. -/
def joinWeb : List singleSignature.Layer :=
  [([()], .vertex (), [()]), ([(), (), ()], .cap (), []), ([], .cap (), [()])]

/-- Two vertices with an edge between the strands. -/
def hWebLayers : List singleSignature.Layer :=
  whiskLayers [] (strands 1) forkWeb ++ whiskLayers (strands 1) [] joinWeb

/-- The diagram of a picture; in the mixed one the state `[0, 6]` cancels. -/
noncomputable def pictureWeb : Picture → singleSignature.Diagram K
  | .arc => layerProd K [([], .cup (), [])]
  | .fork => layerProd K forkWeb
  | .hWeb => layerProd K hWebLayers
  | .mixed =>
      (M.loc (.cap ()) [6, 0] [] * M.loc (.cup ()) [] [0, 6]) • layerProd K (joinWeb ++ forkWeb) -
      ((M.loc (.vertex ()) [] [0, 3, 6] * M.loc (.cap ()) [6, 0] [] * M.loc (.cap ()) [6, 0] []) *
        (M.loc (.vertex ()) [] [0, 6, 3] * M.loc (.cap ()) [3, 3] [])) •
          layerProd K [([], .cap (), []), ([], .cup (), [])]

/-- The coefficient of a fork. -/
noncomputable def forkCoeff (c a b : Label) : K :=
  M.loc (.vertex ()) [] [a, b, c.rev] * M.loc (.cap ()) [c.rev, c] []

/-- The coefficient of a join. -/
noncomputable def joinCoeff (x y z : Label) : K :=
  M.loc (.vertex ()) [] [x.rev, z, y.rev] * M.loc (.cap ()) [y.rev, y] [] *
    M.loc (.cap ()) [x, x.rev] []

/-- The coefficient of an H-web. -/
noncomputable def hCoeff (a b o o' : Label) : K :=
  ∑ z : Label, forkCoeff M a o z * joinCoeff M z b o'

variable {M}

/-- Opposite labels have opposite weights. -/
theorem wt_rev : ∀ a : Label, wt a.rev = -wt a := by decide

/-- A weight zero pair is a pair of opposite labels. -/
theorem eq_rev_of_wt {a b : Label} (h : wt a + wt b = 0) : b = a.rev :=
  wt_injective (by rw [wt_rev]; exact eq_neg_of_add_eq_zero_right h)

/-- Every list of the right length is a state. -/
theorem LeadingData.mem_states (h : LeadingData M) {k : ℕ} {s : List Label} (hs : s.length = k) :
    s ∈ M.states (strands k) := by
  subst hs
  induction s with
  | nil => exact List.Forall₂.nil
  | cons a s ih =>
    show List.Forall₂ M.ok (List.replicate (s.length + 1) ()) (a :: s)
    exact List.Forall₂.cons (h.ok _ a) ih

variable (M) in
/-- The cap gives the empty state with its coefficient. -/
theorem loc_cap (h : LeadingData M) (a b : Label) :
    M.loc (.cap ()) [a, b] = Finsupp.single [] (M.loc (.cap ()) [a, b] []) := by
  classical
  have hm := M.loc_mem (.cap ()) [a, b] (h.mem_states (k := 2) rfl)
  refine Finsupp.ext fun s => ?_
  rw [Finsupp.single_apply]
  split
  · next hs => rw [hs]
  · next hs =>
    refine (Finsupp.mem_supported' K _).1 hm s fun hs' => hs ?_
    simpa [Piece.cod] using (List.forall₂_nil_left_iff.1 hs').symm

variable (M) in
/-- The cup is the sum over the pairs of labels. -/
theorem loc_cup (h : LeadingData M) : M.loc (.cup ()) [] =
    ∑ p : Label × Label, Finsupp.single [p.1, p.2] (M.loc (.cup ()) [] [p.1, p.2]) := by
  classical
  have hm := M.loc_mem (.cup ()) [] (h.mem_states (k := 0) rfl)
  refine Finsupp.ext fun s => ?_
  rw [Finsupp.finsetSum_apply]
  by_cases hs : s.length = 2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hs
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro p _ hp
      rw [Finsupp.single_apply, if_neg fun e => hp ?_]
      simp only [List.cons.injEq, and_true] at e
      exact Prod.ext e.1 e.2
    · simp
  · rw [(Finsupp.mem_supported' K _).1 hm s fun hs' => hs (M.length_eq hs')]
    exact (Finset.sum_eq_zero fun p _ => Finsupp.single_eq_of_ne
      (fun e => hs (by simp [e]))).symm

variable (M) in
/-- The vertex is the sum over the triples of labels. -/
theorem loc_vertex (h : LeadingData M) : M.loc (.vertex ()) [] =
    ∑ p : Label × Label × Label,
      Finsupp.single [p.1, p.2.1, p.2.2] (M.loc (.vertex ()) [] [p.1, p.2.1, p.2.2]) := by
  classical
  have hm := M.loc_mem (.vertex ()) [] (h.mem_states (k := 0) rfl)
  refine Finsupp.ext fun s => ?_
  rw [Finsupp.finsetSum_apply]
  by_cases hs : s.length = 3
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hs
    rw [Finset.sum_eq_single (a, b, c)]
    · simp
    · intro p _ hp
      rw [Finsupp.single_apply, if_neg fun e => hp ?_]
      simp only [List.cons.injEq, and_true] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
    · simp
  · rw [(Finsupp.mem_supported' K _).1 hm s fun hs' => hs (M.length_eq hs')]
    exact (Finset.sum_eq_zero fun p _ => Finsupp.single_eq_of_ne
      (fun e => hs (by simp [e]))).symm

/-- The operator of one layer on a state cut at the piece. -/
theorem stateOp_layer_apply (l : List singleSignature.Colour) (p : singleSignature.Piece)
    (r : List singleSignature.Colour) (pre t post : List Label) (hpre : pre.length = l.length)
    (hpost : post.length = r.length) :
    stateOp M.loc (FreeAlgebra.ι K (l, p, r)) (Finsupp.single (pre ++ t ++ post) 1) =
      embed K pre post (M.loc p t) := by
  rw [stateOp_ι]
  exact labelOp_single_context M.loc p hpre hpost

/-- A scaled state. -/
theorem single_eq_smul (s : List Label) (c : K) :
    Finsupp.single s c = c • Finsupp.single s 1 := by
  simp

/-- The fork on a label. -/
theorem stateOp_fork (h : LeadingData M) (c : Label) :
    stateOp M.loc (layerProd K forkWeb) (Finsupp.single [c] 1) =
      ∑ a : Label, ∑ b : Label, forkCoeff M c a b • Finsupp.single [a, b] 1 := by
  have e₁ : stateOp M.loc (FreeAlgebra.ι K (([], .vertex (), [()]) : singleSignature.Layer))
      (Finsupp.single [c] 1) = embed K [] [c] (M.loc (.vertex ()) []) :=
    stateOp_layer_apply [] (.vertex ()) [()] [] [] [c] rfl rfl
  have e₂ : ∀ a b t : Label, stateOp M.loc (FreeAlgebra.ι K (([(), ()], .cap (), []) :
      singleSignature.Layer)) (Finsupp.single [a, b, t, c] 1) =
      M.loc (.cap ()) [t, c] [] • Finsupp.single [a, b] 1 := by
    intro a b t
    have := stateOp_layer_apply (M := M) [(), ()] (.cap ()) [] [a, b] [t, c] [] rfl rfl
    simp only [List.cons_append, List.nil_append, List.append_nil] at this
    rw [this, loc_cap M h, embed_single, single_eq_smul]
    simp
  rw [layerProd, forkWeb]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, stateOp_mul,
    LinearMap.comp_apply, e₁]
  rw [loc_vertex M h]
  simp only [map_sum, embed_single, List.nil_append, List.cons_append]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single c.rev]
  · rw [single_eq_smul, map_smul, e₂, smul_smul, forkCoeff]
  · intro t _ ht
    rw [single_eq_smul, map_smul, e₂]
    by_cases h0 : M.loc (.cap ()) [t, c] [] = 0
    · simp [h0]
    · exact absurd (by rw [eq_rev_of_wt (h.cap_wt _ _ h0), Fin.rev_rev]) ht
  · simp

/-- The join on two labels. -/
theorem stateOp_join (h : LeadingData M) (x y : Label) :
    stateOp M.loc (layerProd K joinWeb) (Finsupp.single [x, y] 1) =
      ∑ z : Label, joinCoeff M x y z • Finsupp.single [z] 1 := by
  have e₁ : stateOp M.loc (FreeAlgebra.ι K (([()], .vertex (), [()]) : singleSignature.Layer))
      (Finsupp.single [x, y] 1) = embed K [x] [y] (M.loc (.vertex ()) []) :=
    stateOp_layer_apply [()] (.vertex ()) [()] [x] [] [y] rfl rfl
  have e₂ : ∀ a b t : Label, stateOp M.loc (FreeAlgebra.ι K (([(), (), ()], .cap (), []) :
      singleSignature.Layer)) (Finsupp.single [x, a, b, t, y] 1) =
      M.loc (.cap ()) [t, y] [] • Finsupp.single [x, a, b] 1 := by
    intro a b t
    have := stateOp_layer_apply (M := M) [(), (), ()] (.cap ()) [] [x, a, b] [t, y] [] rfl rfl
    simp only [List.cons_append, List.nil_append, List.append_nil] at this
    rw [this, loc_cap M h, embed_single, single_eq_smul]
    simp
  have e₃ : ∀ a b : Label, stateOp M.loc (FreeAlgebra.ι K (([], .cap (), [()]) :
      singleSignature.Layer)) (Finsupp.single [x, a, b] 1) =
      M.loc (.cap ()) [x, a] [] • Finsupp.single [b] 1 := by
    intro a b
    have := stateOp_layer_apply (M := M) [] (.cap ()) [()] [] [x, a] [b] rfl rfl
    simp only [List.cons_append, List.nil_append] at this
    rw [this, loc_cap M h, embed_single, single_eq_smul]
    simp
  rw [layerProd, joinWeb]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, stateOp_mul,
    LinearMap.comp_apply, e₁]
  rw [loc_vertex M h]
  simp only [map_sum, embed_single, List.nil_append, List.cons_append]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.rev]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single y.rev]
    · rw [single_eq_smul, map_smul, e₂, map_smul, map_smul, e₃, smul_smul, smul_smul, joinCoeff]
    · intro t _ ht
      rw [single_eq_smul, map_smul, e₂]
      by_cases h0 : M.loc (.cap ()) [t, y] [] = 0
      · simp [h0]
      · exact absurd (by rw [eq_rev_of_wt (h.cap_wt _ _ h0), Fin.rev_rev]) ht
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => ?_
    rw [single_eq_smul, map_smul, e₂, map_smul, map_smul, e₃]
    by_cases h0 : M.loc (.cap ()) [x, a] [] = 0
    · simp [h0]
    · exact absurd (eq_rev_of_wt (h.cap_wt _ _ h0)) ha
  · simp

/-- Layers beside further labels. -/
theorem stateOp_whiskLayers (u v : List singleSignature.Colour) (d : List singleSignature.Layer)
    (pre t post : List Label) (hpre : pre.length = u.length) (hpost : post.length = v.length) :
    stateOp M.loc (layerProd K (whiskLayers u v d)) (Finsupp.single (pre ++ t ++ post) 1) =
      embed K pre post (stateOp M.loc (layerProd K d) (Finsupp.single t 1)) := by
  have e : (layerProd K (whiskLayers u v d) : singleSignature.Diagram K) =
      whisk K u v (layerProd K d) := by
    simp [layerProd, whiskLayers, whisk_prod, List.map_map, Function.comp_def]
  rw [e, ← embed_single (k := K)]
  exact LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc u v hpre hpost (layerProd K d))
    (Finsupp.single t 1)

/-- A product of lists of layers. -/
theorem stateOp_layerProd_append (c d : List singleSignature.Layer) (f : List Label →₀ K) :
    stateOp M.loc (layerProd K (c ++ d)) f =
      stateOp M.loc (layerProd K d) (stateOp M.loc (layerProd K c) f) := by
  rw [← LinearMap.comp_apply, ← stateOp_mul]
  simp [layerProd]

/-- The H-web on two labels. -/
theorem stateOp_hWeb (h : LeadingData M) (a b : Label) :
    stateOp M.loc (layerProd K hWebLayers) (Finsupp.single [a, b] 1) =
      ∑ o : Label, ∑ o' : Label, hCoeff M a b o o' • Finsupp.single [o, o'] 1 := by
  rw [hWebLayers, stateOp_layerProd_append,
    show [a, b] = ([] : List Label) ++ [a] ++ [b] from rfl,
    stateOp_whiskLayers [] (strands 1) forkWeb [] [a] [b] rfl rfl, stateOp_fork h]
  simp only [map_sum, map_smul, embed_single, List.nil_append, List.cons_append]
  refine Finset.sum_congr rfl fun o _ => ?_
  have e : ∀ z : Label, stateOp M.loc (layerProd K (whiskLayers (strands 1) [] joinWeb))
      (Finsupp.single [o, z, b] 1) =
      ∑ o' : Label, joinCoeff M z b o' • Finsupp.single [o, o'] 1 := by
    intro z
    rw [show [o, z, b] = [o] ++ [z, b] ++ ([] : List Label) from rfl,
      stateOp_whiskLayers (strands 1) [] joinWeb [o] [z, b] [] rfl rfl, stateOp_join h]
    simp [map_sum]
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [hCoeff, Finset.sum_smul]

/-- The join followed by the fork. -/
theorem stateOp_joinFork (h : LeadingData M) (x y : Label) :
    stateOp M.loc (layerProd K (joinWeb ++ forkWeb)) (Finsupp.single [x, y] 1) =
      ∑ o : Label, ∑ o' : Label,
        (∑ z : Label, joinCoeff M x y z * forkCoeff M z o o') • Finsupp.single [o, o'] 1 := by
  rw [stateOp_layerProd_append, stateOp_join h]
  simp only [map_sum, map_smul, stateOp_fork h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

/-- The arc. -/
theorem stateOp_arc (h : LeadingData M) :
    stateOp M.loc (layerProd K ([([], .cup (), [])] : List singleSignature.Layer))
        (Finsupp.single [] 1) =
      ∑ o : Label, ∑ o' : Label, M.loc (.cup ()) [] [o, o'] • Finsupp.single [o, o'] 1 := by
  rw [layerProd, List.map_singleton, List.prod_singleton,
    show (Finsupp.single ([] : List Label) (1 : K)) = Finsupp.single ([] ++ [] ++ []) 1 from rfl,
    stateOp_layer_apply [] (.cup ()) [] [] [] [] rfl rfl]
  conv_lhs => rw [loc_cup M h, Fintype.sum_prod_type]
  simp only [map_sum, embed_single, List.nil_append, List.append_nil, Finsupp.smul_single_one]

/-- The arc above an arc. -/
theorem stateOp_capCup (h : LeadingData M) (x y : Label) :
    stateOp M.loc
        (layerProd K ([([], .cap (), []), ([], .cup (), [])] : List singleSignature.Layer))
        (Finsupp.single [x, y] 1) =
      ∑ o : Label, ∑ o' : Label,
        (M.loc (.cap ()) [x, y] [] * M.loc (.cup ()) [] [o, o']) • Finsupp.single [o, o'] 1 := by
  rw [show ([([], .cap (), []), ([], .cup (), [])] : List singleSignature.Layer) =
      [([], .cap (), [])] ++ [([], .cup (), [])] from rfl, stateOp_layerProd_append]
  have e : stateOp M.loc (layerProd K ([([], .cap (), [])] : List singleSignature.Layer))
      (Finsupp.single [x, y] 1) = M.loc (.cap ()) [x, y] [] • Finsupp.single [] 1 := by
    rw [layerProd, List.map_singleton, List.prod_singleton,
      show [x, y] = ([] : List Label) ++ [x, y] ++ [] from rfl,
      stateOp_layer_apply [] (.cap ()) [] [] [x, y] [] rfl rfl, loc_cap M h, embed_single]
    simp
  rw [e, map_smul, stateOp_arc h]
  simp only [Finset.smul_sum, smul_smul]

/-- The states that a picture can make of a state, judged by the weights alone; in the mixed one
`[0, 6]` does not come from `[6, 0]`. -/
def Admissible : Picture → List Label → List Label → Prop
  | .arc, [], [o, o'] => wt o + wt o' = 0
  | .fork, [c], [o, o'] => wt o + wt o' = wt c
  | .hWeb, [a, b], [o, o'] => ∃ z, wt o + wt z = wt a ∧ wt z + wt b = wt o'
  | .mixed, [a, b], [o, o'] => wt o + wt o' = wt a + wt b ∧
      ((∃ z, wt a + wt b = wt z) ∨ wt a + wt b = 0) ∧ ([a, b] = [6, 0] → [o, o'] ≠ [0, 6])
  | _, _, _ => False

instance : ∀ P b o, Decidable (Admissible P b o) := by
  intro P b o
  unfold Admissible
  split <;> infer_instance

/-- A coefficient of a fork that does not vanish keeps the weight. -/
theorem forkCoeff_wt (h : LeadingData M) {c a b : Label} (hne : forkCoeff M c a b ≠ 0) :
    wt a + wt b = wt c := by
  have hv := h.vertex_wt a b c.rev (left_ne_zero_of_mul hne)
  rwa [wt_rev, ← sub_eq_add_neg, sub_eq_zero] at hv

/-- A coefficient of a join that does not vanish keeps the weight. -/
theorem joinCoeff_wt (h : LeadingData M) {x y z : Label} (hne : joinCoeff M x y z ≠ 0) :
    wt x + wt y = wt z := by
  have hv := h.vertex_wt x.rev z y.rev (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  rw [wt_rev, wt_rev] at hv
  rw [← sub_eq_zero, ← neg_eq_zero, ← hv]
  abel

/-- The scalars of a picture evaluated at two states. -/
noncomputable def pictureCoeff (M : StrandModel K (Piece.dom (S := singleSignature))
    (Piece.cod (S := singleSignature)) Label) : Picture → List Label → List Label → K
  | .arc, [], [o, o'] => M.loc (.cup ()) [] [o, o']
  | .fork, [c], [o, o'] => forkCoeff M c o o'
  | .hWeb, [a, b], [o, o'] => hCoeff M a b o o'
  | .mixed, [a, b], [o, o'] =>
      (M.loc (.cap ()) [6, 0] [] * M.loc (.cup ()) [] [0, 6]) *
        (∑ z : Label, joinCoeff M a b z * forkCoeff M z o o') -
      ((M.loc (.vertex ()) [] [0, 3, 6] * M.loc (.cap ()) [6, 0] [] * M.loc (.cap ()) [6, 0] []) *
        (M.loc (.vertex ()) [] [0, 6, 3] * M.loc (.cap ()) [3, 3] [])) *
          (M.loc (.cap ()) [a, b] [] * M.loc (.cup ()) [] [o, o'])
  | _, _, _ => 0

/-- Only one label lies between `[6, 0]` and a pair of weight zero. -/
theorem sum_join_fork (h : LeadingData M) (o o' : Label) :
    (∑ z : Label, joinCoeff M 6 0 z * forkCoeff M z o o') =
      joinCoeff M 6 0 3 * forkCoeff M 3 o o' := by
  refine Finset.sum_eq_single 3 (fun z _ hz => ?_) (by simp)
  by_contra h0
  have h1 := joinCoeff_wt h (left_ne_zero_of_mul h0)
  exact hz ((by decide : ∀ z : Label, wt 6 + wt 0 = wt z → z = 3) z h1)

/-- A picture only makes admissible states. -/
theorem admissible_of_pictureCoeff (h : LeadingData M) {P : Picture} {b o : List Label}
    (hne : pictureCoeff M P b o ≠ 0) : Admissible P b o := by
  unfold pictureCoeff at hne
  split at hne
  · exact h.cup_wt _ _ hne
  · exact forkCoeff_wt h hne
  · next a b o o' =>
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨z, forkCoeff_wt h (left_ne_zero_of_mul hz), joinCoeff_wt h (right_ne_zero_of_mul hz)⟩
  · next a b o o' =>
    have key : ∀ z, joinCoeff M a b z * forkCoeff M z o o' ≠ 0 →
        wt o + wt o' = wt a + wt b ∧ wt a + wt b = wt z := fun z hz => by
      have h1 := forkCoeff_wt h (right_ne_zero_of_mul hz)
      have h2 := joinCoeff_wt h (left_ne_zero_of_mul hz)
      exact ⟨h1.trans h2.symm, h2⟩
    refine ⟨?_, ?_, fun hab ho => ?_⟩
    · by_contra hw
      refine hne ?_
      rw [Finset.sum_eq_zero fun z _ => not_not.1 fun hz => hw (key z hz).1]
      by_cases hc : M.loc (.cap ()) [a, b] [] * M.loc (.cup ()) [] [o, o'] = 0
      · simp [hc]
      · exact absurd ((h.cup_wt _ _ (right_ne_zero_of_mul hc)).trans
          (h.cap_wt _ _ (left_ne_zero_of_mul hc)).symm) hw
    · by_contra hw
      push Not at hw
      refine hne ?_
      rw [Finset.sum_eq_zero fun z _ => not_not.1 fun hz => hw.1 z (key z hz).2]
      by_cases hc : M.loc (.cap ()) [a, b] [] = 0
      · simp [hc]
      · exact absurd (h.cap_wt _ _ hc) hw.2
    · simp only [List.cons.injEq, and_true] at hab ho
      obtain ⟨rfl, rfl⟩ := hab
      obtain ⟨rfl, rfl⟩ := ho
      refine hne ?_
      rw [sum_join_fork h]
      simp only [joinCoeff, forkCoeff,
        show Fin.rev (6 : Label) = 0 from rfl, show Fin.rev (0 : Label) = 6 from rfl,
        show Fin.rev (3 : Label) = 3 from rfl]
      ring
  · exact absurd rfl hne

/-- The leading coefficient of each reduction does not vanish. -/
theorem pictureCoeff_leading (h : LeadingData M) {r : Reduction} (hr : r ∈ reductions) :
    pictureCoeff M r.2.2 r.1 r.2.1 ≠ 0 := by
  have hv := h.vertex_ne
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hv
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := hv
  have hfork : ∀ c a b : Label, M.loc (.vertex ()) [] [a, b, c.rev] ≠ 0 →
      forkCoeff M c a b ≠ 0 := fun c a b hne => by
    refine mul_ne_zero hne ?_
    simpa [Fin.rev_rev] using h.cap_ne c.rev
  have hjoin : ∀ x y z : Label, M.loc (.vertex ()) [] [x.rev, z, y.rev] ≠ 0 →
      joinCoeff M x y z ≠ 0 := fun x y z hne => by
    refine mul_ne_zero (mul_ne_zero hne ?_) (h.cap_ne x)
    simpa [Fin.rev_rev] using h.cap_ne y.rev
  have hH : ∀ a b o o' : Label, wt o + wt 6 = wt a → forkCoeff M a o 6 ≠ 0 →
      joinCoeff M 6 b o' ≠ 0 → hCoeff M a b o o' ≠ 0 := fun a b o o' hw h1 h2 => by
    rw [hCoeff, Finset.sum_eq_single 6]
    · exact mul_ne_zero h1 h2
    · intro z _ hz
      by_contra h0
      refine hz (wt_injective ?_)
      have := forkCoeff_wt h (left_ne_zero_of_mul h0)
      exact add_left_cancel (this.trans hw.symm)
    · simp
  fin_cases hr
  · exact h.cup_ne
  · exact hfork _ _ _ v₁
  · exact hfork _ _ _ v₂
  · exact hfork _ _ _ v₃
  · exact hfork _ _ _ v₄
  · exact hfork _ _ _ v₅
  · exact hH _ _ _ _ (by decide) (hfork _ _ _ v₄) (hjoin _ _ _ v₁)
  · exact hH _ _ _ _ (by decide) (hfork _ _ _ v₄) (hjoin _ _ _ v₂)
  · exact hH _ _ _ _ (by decide) (hfork _ _ _ v₅) (hjoin _ _ _ v₁)
  · exact hH _ _ _ _ (by decide) (hfork _ _ _ v₅) (hjoin _ _ _ v₂)
  · exact hH _ _ _ _ (by decide) (hfork _ _ _ v₅) (hjoin _ _ _ v₃)
  · simp only [pictureCoeff, sum_join_fork h]
    simp only [joinCoeff, forkCoeff,
      show Fin.rev (6 : Label) = 0 from rfl, show Fin.rev (0 : Label) = 6 from rfl,
      show Fin.rev (3 : Label) = 3 from rfl]
    intro h0
    have c₆ : M.loc (.cap ()) [6, 0] [] ≠ 0 := h.cap_ne 6
    have c₃ : M.loc (.cap ()) [3, 3] [] ≠ 0 := h.cap_ne 3
    refine h.mixed_ne (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      v₁ c₆) c₆) c₆) c₃) ?_)
    linear_combination h0

/-- The number of lower strands of a picture. -/
def Picture.arity : Picture → ℕ
  | .arc => 0
  | .fork => 1
  | _ => 2

variable (M) in
/-- The operator of a picture on a state. -/
theorem stateOp_picture (h : LeadingData M) (P : Picture) (b : List Label)
    (hb : b.length = P.arity) :
    stateOp M.loc (pictureWeb M P) (Finsupp.single b 1) =
      ∑ o : Label, ∑ o' : Label, pictureCoeff M P b [o, o'] • Finsupp.single [o, o'] 1 := by
  cases P with
  | arc =>
    obtain rfl := List.length_eq_zero_iff.1 hb
    exact stateOp_arc h
  | fork =>
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hb
    exact stateOp_fork h c
  | hWeb =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hb
    exact stateOp_hWeb h x y
  | mixed =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hb
    rw [pictureWeb, map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, stateOp_joinFork h, stateOp_capCup h]
    simp only [Finset.smul_sum, smul_smul, pictureCoeff, sub_smul, Finset.sum_sub_distrib]

/-- A picture is a web from its lower strands to two strands. -/
theorem pictureWeb_mem (P : Picture) :
    pictureWeb M P ∈ webSpan K (S := singleSignature) (strands P.arity) (strands 2) := by
  cases P with
  | arc =>
    exact prod_mem_cells (show singleSignature.IsWeb (strands 0) (strands 2) [([], .cup (), [])] by
      repeat' constructor)
  | fork =>
    exact prod_mem_cells (show singleSignature.IsWeb (strands 1) (strands 2) forkWeb by
      repeat' constructor)
  | hWeb =>
    exact prod_mem_cells (show singleSignature.IsWeb (strands 2) (strands 2) hWebLayers by
      repeat' constructor)
  | mixed =>
    refine sub_mem (Submodule.smul_mem _ _ (prod_mem_cells ?_))
      (Submodule.smul_mem _ _ (prod_mem_cells ?_)) <;>
      (show singleSignature.IsWeb (strands 2) (strands 2) _; repeat' constructor)

/-- The states of the lower strands of a picture. -/
def lowerStates : Picture → List (List Label)
  | .arc => [[]]
  | .fork => (List.finRange 7).map ([·])
  | _ => (List.finRange 7).flatMap fun a => (List.finRange 7).map ([a, ·])

/-- Every state of the lower strands is listed. -/
theorem mem_lowerStates {P : Picture} {b : List Label} (hb : b.length = P.arity) :
    b ∈ lowerStates P := by
  cases P with
  | arc => simp [List.length_eq_zero_iff.1 hb, lowerStates]
  | fork =>
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hb
    simp [lowerStates]
  | hWeb =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hb
    simp [lowerStates]
  | mixed =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hb
    simp [lowerStates]

/-- A coordinate of the difference of the first weights of two lists of at most two labels; for
less than two labels, of their total weights. -/
def gap (p b : List Label) : ℤ × ℤ :=
  match p, b with
  | [x, _], [y, _] => wt x - wt y
  | _, _ => wsum p - wsum b

/-- The pictures of the reductions keep the weight, send a state below the smaller one to states
below the larger one, and make the larger one only from the smaller one or from states that are
not below it. -/
theorem reductions_support : ∀ r ∈ reductions, r.1.length = r.2.2.arity ∧
    ∀ b ∈ lowerStates r.2.2, ∀ o o' : Label, Admissible r.2.2 b [o, o'] →
      wsum [o, o'] = wsum b ∧
      (min (2 * (gap r.1 b).1 + 3 * (gap r.1 b).2) 0 ≤
          2 * (wt (r.2.1.headD 0) - wt o).1 + 3 * (wt (r.2.1.headD 0) - wt o).2 ∧
        min ((gap r.1 b).1 + 2 * (gap r.1 b).2) 0 ≤
          (wt (r.2.1.headD 0) - wt o).1 + 2 * (wt (r.2.1.headD 0) - wt o).2) ∧
      ([o, o'] = r.2.1 → b = r.1 ∨ ¬InCone (gap r.1 b)) := by
  decide +kernel

/-- A picture sends a state below the smaller path to states below the larger path. -/
theorem below_step {r : Reduction} (hr : r ∈ reductions) {a b c u v : List Label}
    (ha : a.length = u.length) (hb : b.length = r.2.2.arity)
    (h : Below 0 (u ++ r.1 ++ v) (a ++ b ++ c)) {o o' : Label}
    (ho : Admissible r.2.2 b [o, o']) : Below 0 (u ++ r.2.1 ++ v) (a ++ [o, o'] ++ c) := by
  obtain ⟨hlen, hs⟩ := reductions_support r hr
  obtain ⟨hw, ⟨hc₁, hc₂⟩, -⟩ := hs b (mem_lowerStates hb) o o' ho
  obtain ⟨hl', hw', -⟩ := reductions_out r hr
  rw [List.append_assoc, List.append_assoc, below_append _ _ ha.symm,
    below_append _ _ (hlen.trans hb.symm)] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [List.append_assoc, List.append_assoc, below_append _ _ ha.symm,
    below_append _ _ (by rw [hl']; rfl)]
  refine ⟨h₁, ?_, by rwa [hw, ← hw']⟩
  obtain ⟨e, e', he⟩ := List.length_eq_two.1 hl'
  rw [he] at hc₁ hc₂ hw' ⊢
  generalize hd : (0 : ℤ × ℤ) + wsum u - wsum a = d at h₂ h₃ ⊢
  have hd0 : InCone d := h₂.inCone
  have hend := h₃.inCone
  have hmid : InCone (d + gap r.1 b) := by
    rcases r1 : r.1 with _ | ⟨x, _ | ⟨x', _ | ⟨x'', l⟩⟩⟩
    · rcases b1 : b with _ | ⟨y, _⟩
      · simpa [gap] using hd0
      · simp [r1, b1] at hlen hb; omega
    · rcases b1 : b with _ | ⟨y, _ | ⟨y', _⟩⟩
      · simp [r1, b1] at hlen hb; omega
      · simpa [gap, r1, b1, add_sub_assoc] using hend
      · simp [r1, b1] at hlen hb; omega
    · rcases b1 : b with _ | ⟨y, _ | ⟨y', _ | ⟨y'', _⟩⟩⟩
      · simp [r1, b1] at hlen hb; omega
      · simp [r1, b1] at hlen hb; omega
      · rw [r1, b1] at h₂
        simpa [gap, add_sub_assoc] using h₂.2.inCone
      · simp [r1, b1] at hlen hb; omega
    · have := (reductions_out r hr).2.2
      simp [r1] at this
  refine ⟨hd0, ?_, ?_⟩
  · simp only [InCone, List.headD_cons, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at hd0 hmid hc₁ hc₂ ⊢
    constructor <;> omega
  · show InCone _
    have e1 : wt e + wt e' = wsum r.1 := by rw [hw']; simp
    have e2 : wt o + wt o' = wsum b := by rw [← hw]; simp
    convert hend using 1
    rw [← e1, ← e2]
    abel

/-- The number of strands of a list of labels. -/
abbrev word (π : List Label) : List singleSignature.Colour :=
  strands π.length

/-- For every weight path to zero a combination of webs is supported below it and does not vanish
at it. -/
theorem exists_leading (h : LeadingData M) (π : List Label) (hf : Fits 0 π 0) :
    ∃ m ∈ webSpan K (S := singleSignature) [] (word π),
      stateOp M.loc m (Finsupp.single [] 1) π ≠ 0 ∧
        ∀ τ ∈ (stateOp M.loc m (Finsupp.single [] 1)).support, Below 0 π τ := by
  classical
  by_cases hπ : π = []
  · subst hπ
    refine ⟨1, one_mem_cells () _, by simp [stateOp_one], fun τ hτ => ?_⟩
    rw [stateOp_one, LinearMap.id_apply] at hτ
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)]
    exact ⟨by simp, by simp⟩
  obtain ⟨u, v, r, hr, he⟩ := exists_reduction hπ hf
  obtain ⟨m₁, hm₁, hv⟩ := fits_append.1 (he ▸ hf)
  obtain ⟨m₀, hu, ho⟩ := fits_append.1 hm₁
  have hf' : Fits 0 (u ++ r.1 ++ v) 0 :=
    fits_append.2 ⟨m₁, fits_append.2 ⟨m₀, hu, reductions_fits hr (hu.nonneg le_rfl) ho⟩, hv⟩
  have hwf : (u ++ r.1 ++ v).length < π.length ∨ (u ++ r.1 ++ v).length = π.length ∧
      (potential 0 (u ++ r.1 ++ v)).toNat < (potential 0 π).toNat := by
    have hnn := hf'.potential_nonneg
    have hw' := (reductions_out r hr).2.1
    rcases reductions_smaller hr (0 + wsum u) with h | ⟨h, h'⟩ <;>
      simp only [he, List.length_append, potential_append, wsum_append, hw'] at hnn h ⊢ <;>
      omega
  obtain ⟨n, hn, hnπ, hns⟩ := exists_leading h (u ++ r.1 ++ v) hf'
  set P : singleSignature.Diagram K := whisk K (word u) (word v) (pictureWeb M r.2.2) with hP
  have hlen := (reductions_support r hr).1
  have hPm : P ∈ webSpan K (S := singleSignature) (word (u ++ r.1 ++ v)) (word π) := by
    have e₁ : word (u ++ r.1 ++ v) = word u ++ strands r.2.2.arity ++ word v := by
      simp only [word, strands, List.length_append, hlen, List.replicate_append_replicate]
    have e₂ : word π = word u ++ strands 2 ++ word v := by
      simp only [he, word, strands, List.length_append, (reductions_out r hr).1,
        List.replicate_append_replicate]
    rw [e₁, e₂]
    exact whisk_mem_cells (word u) (word v) (pictureWeb_mem r.2.2)
  refine ⟨n * P, mul_mem_cells hn hPm, ?_⟩
  rw [stateOp_mul, LinearMap.comp_apply]
  set f := stateOp M.loc n (Finsupp.single [] 1) with hfdef
  have hcut : ∀ τ ∈ f.support, ∃ a b c, τ = a ++ b ++ c ∧ a.length = u.length ∧
      c.length = v.length ∧ b.length = r.2.2.arity ∧ Below 0 (u ++ r.1 ++ v) τ := by
    intro τ hτ
    have hB := hns τ hτ
    have hl := hB.length_eq
    simp only [List.length_append] at hl
    obtain ⟨a, b, c, rfl, ha, hc⟩ :=
      exists_eq_append_append τ (p := u.length) (q := v.length) (by omega)
    refine ⟨a, b, c, rfl, ha, hc, ?_, hB⟩
    simp only [List.length_append] at hl
    omega
  have hP' : ∀ a b c : List Label, a.length = u.length → c.length = v.length →
      b.length = r.2.2.arity → stateOp M.loc P (Finsupp.single (a ++ b ++ c) 1) =
        ∑ o : Label, ∑ o' : Label,
          pictureCoeff M r.2.2 b [o, o'] • Finsupp.single (a ++ [o, o'] ++ c) 1 := by
    intro a b c ha hc hb
    rw [hP, ← embed_single (k := K), ← LinearMap.comp_apply,
      stateOp_whisk_comp_embed M.loc (word u) (word v) (by simpa using ha) (by simpa using hc),
      LinearMap.comp_apply, stateOp_picture M h _ b hb]
    simp only [map_sum, map_smul, embed_single]
  have hsum : stateOp M.loc P f =
      f.sum fun τ x => x • stateOp M.loc P (Finsupp.single τ 1) := by
    conv_lhs => rw [← f.sum_single]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun τ _ => by rw [← map_smul, Finsupp.smul_single_one]
  have hsupp : ∀ τ ∈ f.support, ∀ σ, stateOp M.loc P (Finsupp.single τ 1) σ ≠ 0 →
      ∃ a b c o o', τ = a ++ b ++ c ∧ a.length = u.length ∧ b.length = r.2.2.arity ∧
        Below 0 (u ++ r.1 ++ v) τ ∧ Admissible r.2.2 b [o, o'] ∧ σ = a ++ [o, o'] ++ c := by
    intro τ hτ σ hσ
    obtain ⟨a, b, c, rfl, ha, hc, hb, hB⟩ := hcut τ hτ
    rw [hP' a b c ha hc hb, Finsupp.finsetSum_apply] at hσ
    obtain ⟨o, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
    rw [Finsupp.finsetSum_apply] at hσ
    obtain ⟨o', -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
    rw [Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff, Finsupp.single_apply] at hσ
    refine ⟨a, b, c, o, o', rfl, ha, hb, hB, admissible_of_pictureCoeff h hσ.1, ?_⟩
    by_contra hne
    exact hσ.2 (if_neg (Ne.symm hne))
  obtain ⟨e, e', hee⟩ := List.length_eq_two.1 (reductions_out r hr).1
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [hsum, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (u ++ r.1 ++ v)]
    · rw [Finsupp.smul_apply, smul_eq_mul, hP' u r.1 v rfl rfl hlen, he, hee,
        Finsupp.finsetSum_apply, Finset.sum_eq_single e, Finsupp.finsetSum_apply,
        Finset.sum_eq_single e']
      · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        exact mul_ne_zero hnπ (hee ▸ pictureCoeff_leading h hr)
      · intro o' _ hne
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun hh => hne ?_), smul_zero]
        simpa using hh.symm
      · simp
      · intro o _ hne
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun o' _ => ?_
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun hh => hne ?_), smul_zero]
        exact (List.cons.inj (List.append_cancel_left (List.append_cancel_right hh))).1.symm
      · simp
    · intro τ hτ hne
      by_contra h0
      obtain ⟨a, b, c, o, o', rfl, ha, hb, hB, hadm, hπo⟩ :=
        hsupp τ hτ π (fun h => h0 (by simp [h]))
      obtain ⟨-, -, hsp⟩ := (reductions_support r hr).2 b (mem_lowerStates hb) o o' hadm
      rw [he, List.append_assoc, List.append_assoc] at hπo
      obtain ⟨hua, hrest⟩ := List.append_inj hπo ha.symm
      obtain ⟨hmid, hvc⟩ := List.append_inj hrest ((reductions_out r hr).1.trans rfl)
      subst hua hvc
      rcases hsp hmid.symm with rfl | hcone
      · exact hne rfl
      · rw [List.append_assoc, List.append_assoc, below_append _ _ rfl,
          below_append _ _ (hlen.trans hb.symm)] at hB
        obtain ⟨-, hB₂, hB₃⟩ := hB
        refine hcone ?_
        rcases r1 : r.1 with _ | ⟨x, _ | ⟨x', _ | ⟨x'', l⟩⟩⟩
        · have : b = [] := List.eq_nil_of_length_eq_zero (by rw [hb, ← hlen, r1]; rfl)
          simp [gap, this, InCone]
        · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (by rw [hb, ← hlen, r1]; rfl : b.length = 1)
          simpa [gap, r1] using hB₃.inCone
        · obtain ⟨y, y', rfl⟩ := List.length_eq_two.1 (by rw [hb, ← hlen, r1]; rfl : b.length = 2)
          rw [r1] at hB₂
          simpa [gap] using hB₂.2.inCone
        · have := (reductions_out r hr).2.2
          simp [r1] at this
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_smul]
      rfl
  · rw [hsum] at hσ
    obtain ⟨τ, hτ, hσ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hσ)
    obtain ⟨a, b, c, o, o', rfl, ha, hb, hB, hadm, rfl⟩ :=
      hsupp τ hτ σ (Finsupp.mem_support_iff.1 (Finsupp.support_smul hσ))
    rw [he]
    exact below_step hr ha hb hB hadm
termination_by (π.length, (potential 0 π).toNat)
decreasing_by
  rcases hwf with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · exact h ▸ Prod.Lex.right _ h'

/-- The paths to zero with `k` steps. -/
def IsReturn (k : ℕ) (π : List Label) : Prop :=
  Fits 0 π 0 ∧ π.length = k

/-- Finitely many lists have a given length. -/
instance (k : ℕ) : Finite {π : List Label // IsReturn k π} :=
  Finite.of_injective (β := List.Vector Label k) (fun π => ⟨π.1, π.2.2⟩) fun a b h =>
    Subtype.ext (show a.1 = b.1 from congrArg List.Vector.toList h)

/-- Combinations of webs take arbitrary values at the paths to zero. -/
theorem exists_web_coordinates (h : LeadingData M) (k : ℕ) (g : List Label → K) :
    ∃ m ∈ webSpan K (S := singleSignature) [] (strands k), ∀ π, IsReturn k π →
      stateOp M.loc m (Finsupp.single [] 1) π = g π := by
  classical
  let _ := Fintype.ofFinite {π : List Label // IsReturn k π}
  let F : singleSignature.Diagram K →ₗ[K] ({π : List Label // IsReturn k π} → K) :=
    LinearMap.pi fun π => Finsupp.lapply π.1 ∘ₗ
      (LinearMap.applyₗ (Finsupp.single [] 1)) ∘ₗ stateOp M.loc
  set S := (webSpan K (S := singleSignature) [] (strands k)).map F with hS
  have key : ∀ (n : ℕ) (π : {π : List Label // IsReturn k π}), (potential 0 π.1).toNat = n →
      (Pi.single π 1 : {π : List Label // IsReturn k π} → K) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro π hn
      obtain ⟨m, hm, hmπ, hms⟩ := exists_leading h π.1 π.2.1
      have hm' : m ∈ webSpan K (S := singleSignature) [] (strands k) := by
        simpa [word, π.2.2] using hm
      have hF : F m ∈ S := Submodule.mem_map_of_mem hm'
      have hrest : F m - F m π • Pi.single π 1 ∈ S := by
        rw [show F m - F m π • (Pi.single π 1 : _ → K) =
          ∑ τ ∈ Finset.univ.erase π, F m τ • (Pi.single τ 1 : _ → K) by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
            congr 1
            ext τ
            simp [Finset.sum_apply, Pi.single_apply]]
        refine Submodule.sum_mem _ fun τ hτ => ?_
        by_cases h0 : F m τ = 0
        · simp [h0]
        refine Submodule.smul_mem _ _ (ih _ ?_ τ rfl)
        have hB : Below 0 π.1 τ.1 := hms _ (Finsupp.mem_support_iff.2 h0)
        have hlt := hB.potential_lt (w := 0)
        rw [zero_add] at hlt
        have hne : potential 0 τ.1 ≠ potential 0 π.1 := fun he =>
          (Finset.mem_erase.1 hτ).1 (Subtype.ext (hlt.2 he rfl).symm)
        have hn0 := τ.2.1.potential_nonneg
        omega
      have := Submodule.smul_mem S (F m π)⁻¹ (sub_mem hF hrest)
      rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (show F m π ≠ 0 from hmπ), one_smul] at this
  have hg : (fun π : {π : List Label // IsReturn k π} => g π.1) ∈ S := by
    rw [show (fun π : {π : List Label // IsReturn k π} => g π.1) =
      ∑ π, g π.1 • (Pi.single π 1 : _ → K) by
        ext τ
        simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ (key _ π rfl)
  obtain ⟨m, hm, hmg⟩ := hg
  exact ⟨m, hm, fun π hπ => congrFun hmg ⟨π, hπ⟩⟩

end Skein.G2
