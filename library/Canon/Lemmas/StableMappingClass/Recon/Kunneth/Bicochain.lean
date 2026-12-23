/-
Families of functions on pairs of singular simplices as cochains on the product.
-/
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.AlexanderWhitney
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Cycle

/-!
# Functions on pairs of simplices and cochains of a product

A cochain of a product takes values on the cross products of pairs of simplices, and a family of
functions on pairs of simplices gives a cochain of the product by cutting the diagonal.  Both
maps commute with the coboundaries, and composed they differ from the identity on cocycles by a
coboundary.

## Main definitions

* `StableMappingClass.Recon.Bicochain`, `StableMappingClass.Recon.biCoboundary`.
* `StableMappingClass.Recon.crossValue`, `StableMappingClass.Recon.cutValue`.

## Main results

* `StableMappingClass.Recon.biCoboundary_crossValue`.
* `StableMappingClass.Recon.singularCoboundary_cutValue`.
* `StableMappingClass.Recon.exists_sub_cutValue_crossValue`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open StableMappingClass.Moduli StableMappingClass.Moduli.VertexList

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (X Y) in
/-- Functions on pairs of singular simplices, by the two degrees. -/
abbrev Bicochain : Type u :=
  ∀ p q : ℕ, singularCochain X (singularCochain Y ℂ q) p

/-- The coboundary in the first variable. -/
def leftCoboundary (γ : Bicochain X Y) : Bicochain X Y := fun p q =>
  match p with
  | 0 => 0
  | p + 1 => singularCoboundary ℂ X (singularCochain Y ℂ q) p (γ p q)

/-- The coboundary in the second variable. -/
def rightCoboundary (γ : Bicochain X Y) : Bicochain X Y := fun p q =>
  match q with
  | 0 => 0
  | q + 1 => fun σ => singularCoboundary ℂ Y ℂ q (γ p q σ)

/-- The total coboundary. -/
def biCoboundary (γ : Bicochain X Y) : Bicochain X Y :=
  fun p q => leftCoboundary γ p q + (-1 : ℤ) ^ p • rightCoboundary γ p q

/-- The value on a pair of lists of vertices of two simplices. -/
def listPairValue (γ : Bicochain X Y) {m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (a : List (Fin (m + 1)))
    (b : List (Fin (n + 1))) : ℂ :=
  match a, b with
  | x :: a, y :: b => γ a.length b.length (SingularSimplex.reindex (listVertices (x :: a) rfl) σ)
      (SingularSimplex.reindex (listVertices (y :: b) rfl) τ)
  | _, _ => 0

section ListPair

variable (γ : Bicochain X Y) {m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
  (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)

/-- The value on lists of given lengths. -/
theorem listPairValue_eq {p q : ℕ} (a : List (Fin (m + 1))) (b : List (Fin (n + 1)))
    (ha : a.length = p + 1) (hb : b.length = q + 1) :
    listPairValue γ σ τ a b = γ p q (SingularSimplex.reindex (listVertices a ha) σ)
      (SingularSimplex.reindex (listVertices b hb) τ) := by
  match a, b, ha, hb with
  | x :: a, y :: b, ha, hb =>
    obtain rfl : a.length = p := by simpa using ha
    obtain rfl : b.length = q := by simpa using hb
    rfl

/-- Naturality in the simplices. -/
theorem listPairValue_map {m' n' : ℕ} (f : Fin (m' + 1) → Fin (m + 1))
    (g : Fin (n' + 1) → Fin (n + 1)) (a : List (Fin (m' + 1))) (b : List (Fin (n' + 1))) :
    listPairValue γ σ τ (a.map f) (b.map g) =
      listPairValue γ (SingularSimplex.reindex f σ) (SingularSimplex.reindex g τ) a b := by
  match a, b with
  | [], _ => simp [listPairValue]
  | _ :: _, [] => simp [listPairValue]
  | x :: a, y :: b =>
    rw [listPairValue_eq γ σ τ (p := a.length) (q := b.length) _ _ (by simp) (by simp),
      listPairValue_eq γ (SingularSimplex.reindex f σ) (SingularSimplex.reindex g τ)
        (x :: a) (y :: b) rfl rfl,
      SingularSimplex.reindex_reindex, SingularSimplex.reindex_reindex]
    congr 3 <;> funext i <;> simp only [listVertices, List.getElem_map, Function.comp_apply]

/-- The values commute with the coboundaries. -/
theorem pairCoboundary_listPairValue {p q : ℕ} (a : List (Fin (m + 1))) (b : List (Fin (n + 1)))
    (ha : a.length = p + 1) (hb : b.length = q + 1) :
    pairCoboundary (listPairValue γ σ τ) a b = listPairValue (biCoboundary γ) σ τ a b := by
  rw [pairCoboundary, listPairValue_eq (biCoboundary γ) σ τ a b ha hb, biCoboundary,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  congr 1
  · rw [boundaryOfList_eq_sum, map_sum, ha, Finset.sum_range]
    cases p with
    | zero =>
      have : a.eraseIdx 0 = [] := by match a, ha with | [x], _ => rfl
      simp [leftCoboundary, this, listPairValue]
    | succ p =>
      rw [leftCoboundary]
      simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Finsupp.linearCombination_single, one_smul,
        listPairValue_eq γ σ τ (p := p) _ b
          (by rw [List.length_eraseIdx_of_lt (by omega), ha]; omega) hb,
        listVertices_eraseIdx a ha i, ← SingularSimplex.reindex_reindex,
        SingularSimplex.δ_eq_reindex]
  · rw [ha, show (-1 : ℤ) ^ (p + 1 + 1) = (-1) ^ p by ring]
    congr 1
    rw [boundaryOfList_eq_sum, map_sum, hb, Finset.sum_range]
    cases q with
    | zero =>
      have : b.eraseIdx 0 = [] := by match b, hb with | [y], _ => rfl
      have h' : ∀ a : List (Fin (m + 1)), listPairValue γ σ τ a [] = 0 := fun a => by
        cases a <;> rfl
      simp [rightCoboundary, this, h']
    | succ q =>
      rw [rightCoboundary]
      simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Finsupp.linearCombination_single, one_smul,
        listPairValue_eq γ σ τ (q := q) a _ ha
          (by rw [List.length_eraseIdx_of_lt (by omega), hb]; omega),
        listVertices_eraseIdx b hb i, ← SingularSimplex.reindex_reindex,
        SingularSimplex.δ_eq_reindex]

end ListPair

/-! ### The diagonal -/

/-- The diagonal list of a simplex. -/
def diagonalList (r : ℕ) : List (Fin (r + 1) × Fin (r + 1)) :=
  (List.finRange (r + 1)).map fun i => (i, i)

/-- The diagonal list has one entry for each vertex. -/
theorem length_diagonalList (r : ℕ) : (diagonalList r).length = r + 1 := by
  simp [diagonalList]

/-- The faces of the diagonal list. -/
theorem diagonalList_eraseIdx (r : ℕ) (i : Fin (r + 2)) :
    (diagonalList (r + 1)).eraseIdx i =
      (diagonalList r).map (Prod.map i.succAbove i.succAbove) := by
  rw [diagonalList, List.eraseIdx_map, finRange_eraseIdx, diagonalList, List.map_map, List.map_map]
  rfl

/-- The first simplex of a simplex of the product. -/
def fstSimplex {r : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r⦌) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋r⦌ :=
  SingularSimplex.ofMap (ContinuousMap.fst.comp (SingularSimplex.toMap ρ))

/-- The second simplex of a simplex of the product. -/
def sndSimplex {r : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r⦌) :
    (TopCat.toSSet.obj (TopCat.of Y)) _⦋r⦌ :=
  SingularSimplex.ofMap (ContinuousMap.snd.comp (SingularSimplex.toMap ρ))

/-- The first simplex of a face. -/
theorem fstSimplex_δ {r : ℕ} (i : Fin (r + 2))
    (ρ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r + 1⦌) :
    fstSimplex ((TopCat.toSSet.obj (TopCat.of (X × Y))).δ i ρ) =
      SingularSimplex.reindex i.succAbove (fstSimplex ρ) := by
  rw [SingularSimplex.δ_eq_reindex, fstSimplex, fstSimplex, SingularSimplex.reindex,
    SingularSimplex.reindex, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
  rfl

/-- The second simplex of a face. -/
theorem sndSimplex_δ {r : ℕ} (i : Fin (r + 2))
    (ρ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r + 1⦌) :
    sndSimplex ((TopCat.toSSet.obj (TopCat.of (X × Y))).δ i ρ) =
      SingularSimplex.reindex i.succAbove (sndSimplex ρ) := by
  rw [SingularSimplex.δ_eq_reindex, sndSimplex, sndSimplex, SingularSimplex.reindex,
    SingularSimplex.reindex, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
  rfl

/-- The diagonal read in the two simplices of a simplex is the simplex. -/
theorem readList_diagonalList {r : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r⦌) :
    readList r (fstSimplex ρ) (sndSimplex ρ) (Finsupp.single (diagonalList r) 1) =
      Finsupp.single ρ 1 := by
  rw [readList_single _ _ _ _ (length_diagonalList r)]
  have e : listVertices (diagonalList r) (length_diagonalList r) = fun i => (i, i) :=
    funext fun i => by simp [listVertices, diagonalList]
  rw [e, show (Prod.fst ∘ fun i : Fin (r + 1) => (i, i)) = id from rfl,
    show (Prod.snd ∘ fun i : Fin (r + 1) => (i, i)) = id from rfl,
    SingularSimplex.reindex_id, SingularSimplex.reindex_id]
  exact congrArg (fun x => Finsupp.single x (1 : ℤ)) (SingularSimplex.ofMap_toMap ρ)

/-- The cochain of the product given by cutting the diagonal. -/
def cutValue (γ : Bicochain X Y) (r : ℕ) : singularCochain (X × Y) ℂ r :=
  fun ρ => pairValue (listPairValue γ (fstSimplex ρ) (sndSimplex ρ)) (cutList (diagonalList r))

/-- Only the bidegrees of total degree the degree matter. -/
theorem cutValue_congr {γ γ' : Bicochain X Y} {r : ℕ}
    (h : ∀ p q, p + q = r → γ p q = γ' p q) : cutValue γ r = cutValue γ' r := by
  funext ρ
  refine pairValue_cutList_congr _ fun a b ha hb hab => ?_
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
  simp only [List.length_cons, length_diagonalList] at hab
  rw [listPairValue, listPairValue, h _ _ (by omega)]

/-- **Cutting commutes with the coboundaries.** -/
theorem singularCoboundary_cutValue (γ : Bicochain X Y) (r : ℕ) :
    singularCoboundary ℂ (X × Y) ℂ r (cutValue γ r) = cutValue (biCoboundary γ) (r + 1) := by
  funext ρ
  set G := listPairValue γ (fstSimplex ρ) (sndSimplex ρ)
  have h := pairValue_cutList_boundary G
    (fun a => by cases a <;> rfl) (diagonalList (r + 1))
  rw [show G [] ((diagonalList (r + 1)).map Prod.snd) = 0 from rfl, sub_zero,
    boundaryOfList_eq_sum, map_sum, length_diagonalList, Finset.sum_range] at h
  change (∑ i : Fin (r + 2), ((-1) ^ (i : ℕ) : ℤ) •
    cutValue γ r ((TopCat.toSSet.obj (TopCat.of (X × Y))).δ i ρ)) = _
  refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h) ?_
  · rw [map_zsmul, Finsupp.linearCombination_single, one_smul, diagonalList_eraseIdx,
      pairValue_cutList_map, cutValue, fstSimplex_δ, sndSimplex_δ]
    simp only [G, listPairValue_map]
  · refine pairValue_cutList_congr _ fun a b ha hb _ => ?_
    obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
    obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
    exact pairCoboundary_listPairValue γ _ _ _ _ rfl rfl

/-! ### Values on cross products -/

/-- Reading commutes with the boundary. -/
theorem singularChainBoundary_readList' {r m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (x : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) :
    singularChainBoundary (X × Y) (r + 1) (readList (r + 1) σ τ x) =
      readList r σ τ (listBoundary ℤ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l c =>
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      listBoundary_single, one_smul]
    congr 1
    by_cases h : l.length = r + 2
    · exact singularChainBoundary_readList σ τ l h
    · rw [readList, Finsupp.linearCombination_single, dif_neg h, smul_zero, map_zero,
        boundaryOfList_eq_sum, map_sum, Finset.sum_eq_zero fun i hi => ?_]
      rw [map_zsmul, readList, Finsupp.linearCombination_single, dif_neg, smul_zero, smul_zero]
      rw [List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)]
      have := Finset.mem_range.1 hi
      omega

variable {r : ℕ} (φ : singularCochain (X × Y) ℂ r)

/-- The values of a cochain on the cross products of pairs of simplices. -/
def crossValue : Bicochain X Y :=
  fun p q σ τ => Finsupp.linearCombination ℤ φ
    (readList r σ τ (shuffle (List.finRange (p + 1)) (List.finRange (q + 1))))

/-- The value on the cross product of two chains. -/
theorem linearCombination_crossChain {p q : ℕ} (z : singularChain X p) (w : singularChain Y q) :
    Finsupp.linearCombination ℤ φ (crossChain r z w) =
      Finsupp.linearCombination ℤ (Finsupp.linearCombination ℤ (crossValue φ p q) z) w := by
  rw [crossChain]
  induction z using Finsupp.induction_linear with
  | zero => simp [Finsupp.linearCombination_apply]
  | add z z' hz hz' =>
    simp only [map_add, hz, hz']
    simp only [Finsupp.linearCombination_apply, ← Finsupp.sum_add, Pi.add_apply, smul_add]
  | single σ c =>
    rw [Finsupp.linearCombination_single, map_zsmul, Finsupp.apply_linearCombination,
      Finsupp.linearCombination_single]
    simp only [Finsupp.linearCombination_apply, Finsupp.smul_sum, Pi.smul_apply, smul_comm c]
    rfl

/-- The values on a pair of lists of vertices. -/
theorem linearCombination_readList_shuffle {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (a : List (Fin (m + 1))) (b : List (Fin (n + 1))) :
    Finsupp.linearCombination ℤ φ (readList r σ τ (shuffle a b)) =
      listPairValue (crossValue φ) σ τ a b := by
  match a, b with
  | [], b => simp [listPairValue]
  | _ :: _, [] => simp [listPairValue]
  | x :: a, y :: b =>
    have e : ∀ {A : Type} {k : ℕ} (l : List A) (h : l.length = k + 1),
        (List.finRange (k + 1)).map (listVertices l h) = l := fun l h =>
      List.ext_getElem (by simp [h]) fun i _ _ => by simp [listVertices]
    conv_lhs => rw [← e (k := a.length) (x :: a) rfl, ← e (k := b.length) (y :: b) rfl,
      ← mapList_shuffle, readList_mapList]
    rfl

variable {φ}

/-- **The values of a cocycle on cross products are a cocycle.** -/
theorem biCoboundary_crossValue (hφ : φ ∈ singularCocyclesB ℂ (X × Y) ℂ r) {p q : ℕ}
    (h : p + q = r + 1) : biCoboundary (crossValue φ) p q = 0 := by
  funext σ τ
  have h0 : Finsupp.linearCombination ℤ φ (singularChainBoundary (X × Y) (r + 1)
      (readList (r + 1) σ τ (shuffle (List.finRange (p + 1)) (List.finRange (q + 1))))) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℂ), LinearMap.mem_ker.1 hφ]
    simp
  have hpoint : pointTerm (List.finRange (p + 1)) (List.finRange (q + 1)) =
      (0 : List (Fin (p + 1) × Fin (q + 1)) →₀ ℤ) := by
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    all_goals simp [List.finRange_succ, pointTerm]
  rw [singularChainBoundary_readList', listBoundary_shuffle, hpoint, zero_add, map_add, map_add,
    map_zsmul, map_zsmul] at h0
  rw [biCoboundary, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  refine Eq.trans ?_ h0
  rw [List.length_finRange, show (-1 : ℤ) ^ (p + 1 + 1) = (-1) ^ p by ring]
  congr 1
  · cases p with
    | zero => simp [leftCoboundary, List.finRange_succ, boundaryOfList]
    | succ p =>
      rw [readList_faces_left, map_sum, leftCoboundary]
      simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, map_zsmul]
      rfl
  · congr 1
    cases q with
    | zero => simp [rightCoboundary, List.finRange_succ, boundaryOfList]
    | succ q =>
      rw [readList_faces_right, map_sum, rightCoboundary]
      simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_zsmul]
      rfl

/-- **Reconstruction.**  A cocycle differs from the cut values of its cross values by a
coboundary. -/
theorem exists_sub_cutValue_crossValue {n : ℕ} {φ : singularCochain (X × Y) ℂ (n + 1)}
    (hφ : φ ∈ singularCocyclesB ℂ (X × Y) ℂ (n + 1)) :
    ∃ ψ, singularCoboundary ℂ (X × Y) ℂ n ψ = cutValue (crossValue φ) (n + 1) - φ := by
  refine ⟨fun ρ => Finsupp.linearCombination ℤ φ (readList (n + 1) (fstSimplex ρ) (sndSimplex ρ)
    (coneHomotopy ℤ cutShuffle 1 (n + 1) (diagonalList n))), ?_⟩
  funext ρ
  have h := congrArg (fun z => Finsupp.linearCombination ℤ φ
      (readList (n + 1) (fstSimplex ρ) (sndSimplex ρ) z))
    (listBoundary_coneHomotopy_cutShuffle (diagonalList (n + 1)))
  simp only [length_diagonalList, Nat.add_sub_cancel] at h
  rw [← singularChainBoundary_readList', ← linearCombination_singularCoboundary_eq (R := ℂ),
    LinearMap.mem_ker.1 hφ, map_sub, map_sub, cutShuffle_single,
    eraseNil_single (by simp [diagonalList, List.finRange_succ]),
    map_sub, map_sub, map_pairValue, map_pairValue, readList_diagonalList,
    Finsupp.linearCombination_single, one_smul] at h
  have h0 : ∀ z, Finsupp.linearCombination ℤ
      (0 : singularCochain (X × Y) ℂ (n + 1 + 1)) z = 0 := fun z => by
    simp
  simp only [linearCombination_readList_shuffle, h0] at h
  refine Eq.trans ?_ (sub_eq_zero.1 h.symm).symm
  change (∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • _) = _
  rw [boundaryOfList_eq_sum, map_sum, map_sum, map_sum, length_diagonalList, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, Finsupp.linearCombination_single, one_smul,
    diagonalList_eraseIdx, coneHomotopy_map _ (cutShuffle_mapList i.succAbove i.succAbove),
    readList_mapList]
  congr 1

end StableMappingClass.Recon
