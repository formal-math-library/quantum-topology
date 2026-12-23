/-
Cutting lists of pairs of vertices and shuffling the pieces back.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Cap

/-!
# Alexander–Whitney on lists of vertices

A list of pairs of vertices is cut at each of its entries into the list of first coordinates up
to the cut and the list of second coordinates from it.  For values `G` on pairs of lists the
boundary of the list goes to the coboundary of `G` in the two variables.  Cutting followed by
shuffling is therefore a natural endomorphism of the lists which commutes with the boundary, so
it differs from the identity by a homotopy by coning.

## Main definitions

* `StableMappingClass.Recon.cutList`: the cuts.
* `StableMappingClass.Recon.pairValue`, `StableMappingClass.Recon.pairCoboundary`.
* `StableMappingClass.Recon.cutShuffle`: cutting and shuffling, less the identity.

## Main results

* `StableMappingClass.Recon.pairValue_cutList_boundary`: cutting commutes with the boundary.
* `StableMappingClass.Recon.listBoundary_coneHomotopy_cutShuffle`: the homotopy.
-/

open Finsupp StableMappingClass.Moduli.VertexList

noncomputable section

namespace StableMappingClass.Recon

variable {A B A' B' : Type*} {M : Type*} [AddCommGroup M]

/-- The cuts of a list of pairs. -/
def cutList : List (A × B) → (List A × List B →₀ ℤ)
  | [] => 0
  | x :: l => single ([x.1], (x :: l).map Prod.snd) 1 +
      lmapDomain ℤ ℤ (Prod.map (x.1 :: ·) id) (cutList l)

/-- The linear extension of values on pairs of lists. -/
def pairValue (G : List A → List B → M) : (List A × List B →₀ ℤ) →ₗ[ℤ] M :=
  linearCombination ℤ fun s => G s.1 s.2

/-- The coboundary in the two variables. -/
def pairCoboundary (G : List A → List B → M) (a : List A) (b : List B) : M :=
  linearCombination ℤ (fun a' => G a' b) (boundaryOfList ℤ a) +
    (-1 : ℤ) ^ (a.length + 1) • linearCombination ℤ (G a) (boundaryOfList ℤ b)

/-- The value on the cuts of a list with an entry put in front. -/
theorem pairValue_cutList_cons (G : List A → List B → M) (x : A × B) (l : List (A × B)) :
    pairValue G (cutList (x :: l)) = G [x.1] ((x :: l).map Prod.snd) +
      pairValue (fun a b => G (x.1 :: a) b) (cutList l) := by
  rw [cutList, map_add, pairValue, linearCombination_single, one_smul, lmapDomain_apply,
    linearCombination_mapDomain]
  rfl

/-- **Cutting commutes with the boundary**, up to the value at the empty first list. -/
theorem pairValue_cutList_boundary (G : List A → List B → M) (hG : ∀ a, G a [] = 0)
    (l : List (A × B)) :
    linearCombination ℤ (fun t => pairValue G (cutList t)) (boundaryOfList ℤ l) =
      pairValue (pairCoboundary G) (cutList l) - G [] (l.map Prod.snd) := by
  induction l generalizing G with
  | nil => simp [boundaryOfList, cutList, hG, linearCombination_apply]
  | cons x l ih =>
    set Gx : List A → List B → M := fun a b => G (x.1 :: a) b
    have hxl : boundaryOfList ℤ (x :: l) = single l 1 - consChain ℤ x (boundaryOfList ℤ l) := rfl
    have hsnd : boundaryOfList ℤ (((x :: l).map Prod.snd)) =
        single (l.map Prod.snd) 1 - consChain ℤ x.2 (boundaryOfList ℤ (l.map Prod.snd)) := rfl
    have hmap : boundaryOfList ℤ (l.map Prod.snd) =
        mapList ℤ Prod.snd (boundaryOfList ℤ l) := by
      have := listBoundary_mapList (R := ℤ) Prod.snd (single l 1)
      rwa [mapList_single, listBoundary_single, listBoundary_single, one_smul, one_smul] at this
    -- the lists with the entry put in front
    have hcons : linearCombination ℤ (fun t => pairValue G (cutList t))
        (consChain ℤ x (boundaryOfList ℤ l)) =
        linearCombination ℤ (G [x.1]) (consChain ℤ x.2 (boundaryOfList ℤ (l.map Prod.snd))) +
          (pairValue (pairCoboundary Gx) (cutList l) - G [x.1] (l.map Prod.snd)) := by
      rw [← ih Gx fun a => hG _, hmap]
      simp only [consChain, mapList, lmapDomain_apply, linearCombination_mapDomain]
      generalize boundaryOfList ℤ l = z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']; abel
      | single t c =>
        simp only [linearCombination_single, Function.comp_apply, pairValue_cutList_cons,
          List.map_cons, smul_add]
        rfl
    -- the coboundary at a list with the entry put in front
    have hfront : (fun a b => pairCoboundary G (x.1 :: a) b) =
        fun a b => G a b - pairCoboundary Gx a b := by
      funext a b
      simp only [pairCoboundary, List.length_cons, boundaryOfList, map_sub, consChain,
        lmapDomain_apply, linearCombination_single, one_smul, linearCombination_mapDomain,
        Function.comp_def, pow_succ _ (a.length + 1), mul_neg_one, neg_smul, Gx]
      abel
    rw [hxl, map_sub, linearCombination_single, one_smul, hcons, pairValue_cutList_cons,
      hfront, show pairValue (fun a b => G a b - pairCoboundary Gx a b) (cutList l) =
        pairValue G (cutList l) - pairValue (pairCoboundary Gx) (cutList l) from by
        simp [pairValue, linearCombination_apply, smul_sub, Finsupp.sum_sub]]
    simp only [pairCoboundary, List.length_singleton, boundaryOfList, map_sub, map_zero,
      linearCombination_single, one_smul, sub_zero, hsnd,
      show (-1 : ℤ) ^ (1 + 1) = 1 from rfl]
    abel

/-- Only pairs of non-empty lists of total length one more than the list occur. -/
theorem pairValue_cutList_congr {G G' : List A → List B → M} (l : List (A × B))
    (h : ∀ a b, a ≠ [] → b ≠ [] → a.length + b.length = l.length + 1 → G a b = G' a b) :
    pairValue G (cutList l) = pairValue G' (cutList l) := by
  induction l generalizing G G' with
  | nil => simp [cutList]
  | cons x l ih =>
    rw [pairValue_cutList_cons, pairValue_cutList_cons,
      h [x.1] _ (by simp) (by simp) (by simp; omega),
      ih fun a b ha hb hab => h _ b (by simp) hb (by simp; omega)]

/-- The cuts are natural. -/
theorem pairValue_cutList_map (G : List A → List B → M) (f : A' → A) (g : B' → B)
    (l : List (A' × B')) :
    pairValue G (cutList (l.map (Prod.map f g))) =
      pairValue (fun a b => G (a.map f) (b.map g)) (cutList l) := by
  induction l generalizing G with
  | nil => simp [cutList]
  | cons x l ih =>
    rw [List.map_cons, pairValue_cutList_cons, pairValue_cutList_cons, ih]
    simp [List.map_map, Function.comp_def]

/-- A linear map passes through the extension. -/
theorem map_pairValue {N : Type*} [AddCommGroup N] (φ : M →ₗ[ℤ] N) (G : List A → List B → M)
    (z : List A × List B →₀ ℤ) : φ (pairValue G z) = pairValue (fun a b => φ (G a b)) z :=
  apply_linearCombination _ _ _ _

/-- Cutting and shuffling, less the identity, on the non-empty lists. -/
def cutShuffle : (List (A × B) →₀ ℤ) →ₗ[ℤ] (List (A × B) →₀ ℤ) :=
  linearCombination ℤ (fun l => pairValue shuffle (cutList l)) - eraseNil ℤ

/-- The value on one list. -/
theorem cutShuffle_single (l : List (A × B)) :
    cutShuffle (single l 1) = pairValue shuffle (cutList l) - eraseNil ℤ (single l 1) := by
  rw [cutShuffle, LinearMap.sub_apply, linearCombination_single, one_smul]

/-- It kills the empty list. -/
theorem cutShuffle_nil : cutShuffle (single ([] : List (A × B)) 1) = 0 := by
  rw [cutShuffle_single, eraseNil_nil, cutList, map_zero, sub_zero]

/-- It is natural. -/
theorem cutShuffle_mapList (f : A' → A) (g : B' → B) (z : List (A' × B') →₀ ℤ) :
    cutShuffle (mapList ℤ (Prod.map f g) z) = mapList ℤ (Prod.map f g) (cutShuffle z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | single l c =>
    rw [← smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, mapList_single,
      cutShuffle_single, cutShuffle_single, map_sub, ← eraseNil_mapList, mapList_single,
      pairValue_cutList_map, map_pairValue]
    simp only [mapList_shuffle]

/-- The correction at two single vertices, on the cuts. -/
theorem pairValue_pointTerm_cutList (x : A × B) (l : List (A × B)) :
    pairValue pointTerm (cutList (x :: l)) =
      if l = [] then single ([] : List (A × B)) 1 else 0 := by
  rw [pairValue_cutList_cons, pairValue_cutList_congr (G' := fun _ _ => (0 : List (A × B) →₀ ℤ)) l
    fun a b ha _ _ => by cases a <;> simp_all [pointTerm]]
  cases l <;> simp [pointTerm, pairValue, linearCombination_apply]

/-- It commutes with the boundary. -/
theorem listBoundary_cutShuffle (l : List (A × B)) (hl : l ≠ []) :
    listBoundary ℤ (cutShuffle (single l 1)) = (1 : ℤ) • cutShuffle (boundaryOfList ℤ l) := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hsh : pairValue (fun a b => listBoundary ℤ (shuffle a b)) (cutList (x :: l)) =
      pairValue pointTerm (cutList (x :: l)) +
        pairValue (pairCoboundary shuffle) (cutList (x :: l)) := by
    simp only [pairValue, linearCombination_apply, ← Finsupp.sum_add, ← smul_add,
      listBoundary_shuffle, pairCoboundary, add_assoc]
  have hcut := pairValue_cutList_boundary (shuffle (A := A) (B := B))
    (fun a => shuffle_nil_right a) (x :: l)
  rw [shuffle_nil_left, sub_zero] at hcut
  rw [one_smul, cutShuffle_single, map_sub, map_pairValue, hsh, ← hcut,
    pairValue_pointTerm_cutList, eraseNil_single (List.cons_ne_nil _ _), listBoundary_single,
    one_smul, cutShuffle, LinearMap.sub_apply]
  rcases eq_or_ne l [] with rfl | hne
  · simp [boundaryOfList, eraseNil_nil, cutList]
  · rw [if_neg hne, zero_add]
    congr 1
    rw [boundaryOfList_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, eraseNil_single]
    intro h0
    have h1 := congrArg List.length h0
    rw [List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)] at h1
    rw [List.length_cons, List.length_nil] at h1
    exact hne (List.length_eq_zero_iff.1 (by omega))

/-- **The homotopy** between cutting and shuffling and the identity. -/
theorem listBoundary_coneHomotopy_cutShuffle (l : List (A × B)) :
    listBoundary ℤ (coneHomotopy ℤ cutShuffle 1 l.length l) =
      cutShuffle (single l 1) -
        linearCombination ℤ (coneHomotopy ℤ cutShuffle 1 (l.length - 1)) (boundaryOfList ℤ l) := by
  have h := listBoundary_coneHomotopy (R := ℤ) (cutShuffle (A := A) (B := B)) 1 cutShuffle_nil
    listBoundary_cutShuffle l.length l rfl
  rwa [one_smul] at h

end StableMappingClass.Recon
