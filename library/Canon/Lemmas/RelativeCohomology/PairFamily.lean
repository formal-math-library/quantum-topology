/-
Families of functions on pairs of singular simplices as relative cochains of a product.
-/
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Bicochain

/-!
# Functions on pairs of simplices and relative cochains of a product

A cochain of `X × Y` with coefficients in a commutative ring takes values on the cross products of
pairs of simplices, and a family of functions on pairs of simplices gives a cochain of `X × Y` by
cutting the simplices.  Both maps commute with the coboundaries, and composed they differ from the
identity on cocycles by a coboundary.  All this respects the cochains that vanish on `X × B`, for a
subset `B` of `Y`.

## Main definitions

* `AlgebraicTopology.ProductKunneth.Bicochain`, `biCoboundary`: the families and their coboundary.
* `AlgebraicTopology.ProductKunneth.crossValue`, `cutValue`: the two maps.

## Main results

* `AlgebraicTopology.ProductKunneth.exists_sub_cutValue_crossValue`: the composite is homotopic to
  the identity.
* `AlgebraicTopology.ProductKunneth.cutValue_apply`: the cut values are sums of values on front and
  back faces.
-/

open CategoryTheory Simplicial Opposite
open StableMappingClass.Moduli StableMappingClass.Moduli.VertexList
open StableMappingClass.Recon (cutList pairValue pairCoboundary pairValue_cutList_boundary
  pairValue_cutList_congr pairValue_cutList_map pairValue_cutList_cons map_pairValue cutShuffle
  cutShuffle_single cutShuffle_mapList listBoundary_coneHomotopy_cutShuffle diagonalList
  length_diagonalList diagonalList_eraseIdx fstSimplex sndSimplex fstSimplex_δ sndSimplex_δ
  readList_diagonalList singularChainBoundary_readList')

universe u w

noncomputable section

namespace AlgebraicTopology.ProductKunneth

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (R X Y) in
/-- Functions on pairs of singular simplices, by the two degrees. -/
abbrev Bicochain : Type (max u w) :=
  ∀ p q : ℕ, singularCochain X (singularCochain Y R q) p

/-- The coboundary in the first variable. -/
def leftCoboundary (γ : Bicochain R X Y) : Bicochain R X Y := fun p q =>
  match p with
  | 0 => 0
  | p + 1 => singularCoboundary R X (singularCochain Y R q) p (γ p q)

/-- The coboundary in the second variable. -/
def rightCoboundary (γ : Bicochain R X Y) : Bicochain R X Y := fun p q =>
  match q with
  | 0 => 0
  | q + 1 => fun σ => singularCoboundary R Y R q (γ p q σ)

/-- The total coboundary. -/
def biCoboundary (γ : Bicochain R X Y) : Bicochain R X Y :=
  fun p q => leftCoboundary γ p q + (-1 : ℤ) ^ p • rightCoboundary γ p q

/-- The value on a pair of lists of vertices of two simplices. -/
def listPairValue (γ : Bicochain R X Y) {m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (a : List (Fin (m + 1)))
    (b : List (Fin (n + 1))) : R :=
  match a, b with
  | x :: a, y :: b => γ a.length b.length (SingularSimplex.reindex (listVertices (x :: a) rfl) σ)
      (SingularSimplex.reindex (listVertices (y :: b) rfl) τ)
  | _, _ => 0

section ListPair

variable (γ : Bicochain R X Y) {m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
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

/-- The cochain of the product given by cutting the diagonal. -/
def cutValue (γ : Bicochain R X Y) (r : ℕ) : singularCochain (X × Y) R r :=
  fun ρ => pairValue (listPairValue γ (fstSimplex ρ) (sndSimplex ρ)) (cutList (diagonalList r))

/-- Only the bidegrees of total degree the degree matter. -/
theorem cutValue_congr {γ γ' : Bicochain R X Y} {r : ℕ}
    (h : ∀ p q, p + q = r → γ p q = γ' p q) : cutValue γ r = cutValue γ' r := by
  funext ρ
  refine pairValue_cutList_congr _ fun a b ha hb hab => ?_
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
  simp only [List.length_cons, length_diagonalList] at hab
  rw [listPairValue, listPairValue, h _ _ (by omega)]

/-- **Cutting commutes with the coboundaries.** -/
theorem singularCoboundary_cutValue (γ : Bicochain R X Y) (r : ℕ) :
    singularCoboundary R (X × Y) R r (cutValue γ r) = cutValue (biCoboundary γ) (r + 1) := by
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

variable {r : ℕ} (φ : singularCochain (X × Y) R r)

/-- The values of a cochain on the cross products of pairs of simplices. -/
def crossValue : Bicochain R X Y :=
  fun p q σ τ => Finsupp.linearCombination ℤ φ
    (readList r σ τ (shuffle (List.finRange (p + 1)) (List.finRange (q + 1))))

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
theorem biCoboundary_crossValue (hφ : φ ∈ singularCocyclesB R (X × Y) R r) {p q : ℕ}
    (h : p + q = r + 1) : biCoboundary (crossValue φ) p q = 0 := by
  funext σ τ
  have h0 : Finsupp.linearCombination ℤ φ (singularChainBoundary (X × Y) (r + 1)
      (readList (r + 1) σ τ (shuffle (List.finRange (p + 1)) (List.finRange (q + 1))))) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := R), LinearMap.mem_ker.1 hφ]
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

/-- A cochain vanishing over `B` vanishes on everything read through a simplex in `B`. -/
theorem linearCombination_readList_eq_zero {B : Set Y} {r m n : ℕ} {φ : singularCochain (X × Y) R r}
    (hφ : φ ∈ relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) r)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) {τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌}
    (hτ : ∀ s, SingularSimplex.toMap τ s ∈ B) (x : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) :
    Finsupp.linearCombination ℤ φ (readList r σ τ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single l c =>
    by_cases h : l.length = r + 1
    · rw [readList_single _ _ _ _ h, Finsupp.linearCombination_single,
        mem_relativeCochains_iff_forall.1 hφ _ fun s => ?_, smul_zero]
      rw [pairSimplex, SingularSimplex.toMap_ofMap]
      change SingularSimplex.toMap (SingularSimplex.reindex _ τ) s ∈ B
      rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
      exact hτ _
    · rw [readList, Finsupp.linearCombination_single, dif_neg h, smul_zero, map_zero]

/-- **Reconstruction.**  A relative cocycle differs from the cut values of its cross values by the
coboundary of a relative cochain. -/
theorem exists_sub_cutValue_crossValue {B : Set Y} {n : ℕ} {φ : singularCochain (X × Y) R (n + 1)}
    (hφB : φ ∈ relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) (n + 1))
    (hφ : φ ∈ singularCocyclesB R (X × Y) R (n + 1)) :
    ∃ ψ ∈ relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) n,
      singularCoboundary R (X × Y) R n ψ = cutValue (crossValue φ) (n + 1) - φ := by
  refine ⟨fun ρ => Finsupp.linearCombination ℤ φ (readList (n + 1) (fstSimplex ρ) (sndSimplex ρ)
    (coneHomotopy ℤ cutShuffle 1 (n + 1) (diagonalList n))),
    mem_relativeCochains_iff_forall.2 fun ρ hρ => linearCombination_readList_eq_zero hφB _
      (fun s => by rw [sndSimplex, SingularSimplex.toMap_ofMap]; exact hρ s) _, ?_⟩
  funext ρ
  have h := congrArg (fun z => Finsupp.linearCombination ℤ φ
      (readList (n + 1) (fstSimplex ρ) (sndSimplex ρ) z))
    (listBoundary_coneHomotopy_cutShuffle (diagonalList (n + 1)))
  simp only [length_diagonalList, Nat.add_sub_cancel] at h
  rw [← singularChainBoundary_readList', ← linearCombination_singularCoboundary_eq (R := R),
    LinearMap.mem_ker.1 hφ, map_sub, map_sub, cutShuffle_single,
    eraseNil_single (by simp [diagonalList, List.finRange_succ]),
    map_sub, map_sub, map_pairValue, map_pairValue, readList_diagonalList,
    Finsupp.linearCombination_single, one_smul] at h
  have h0 : ∀ z, Finsupp.linearCombination ℤ
      (0 : singularCochain (X × Y) R (n + 1 + 1)) z = 0 := fun z => by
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

/-! ### Relative families -/

/-- The cross values of a relative cochain are relative cochains of the second factor. -/
theorem crossValue_mem {B : Set Y} {r : ℕ} {φ : singularCochain (X × Y) R r}
    (hφ : φ ∈ relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) r) (p q : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) :
    crossValue φ p q σ ∈ relativeCochains R Y R B q :=
  mem_relativeCochains_iff_forall.2 fun _ hτ => linearCombination_readList_eq_zero hφ σ hτ _

/-- The cut values of relative cochains of the second factor are relative. -/
theorem cutValue_mem {B : Set Y} {γ : Bicochain R X Y}
    (hγ : ∀ p q σ, γ p q σ ∈ relativeCochains R Y R B q) (r : ℕ) :
    cutValue γ r ∈ relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) r := by
  refine mem_relativeCochains_iff_forall.2 fun ρ hρ => ?_
  have h : ∀ a b, listPairValue γ (fstSimplex ρ) (sndSimplex ρ) a b = 0 := fun a b => by
    match a, b with
    | [], _ => simp [listPairValue]
    | _ :: _, [] => simp [listPairValue]
    | x :: a, y :: b =>
      refine mem_relativeCochains_iff_forall.1 (hγ _ _ _) _ fun s => ?_
      rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
      change SingularSimplex.toMap (sndSimplex ρ) _ ∈ B
      rw [sndSimplex, SingularSimplex.toMap_ofMap]
      exact hρ _
  rw [cutValue, pairValue]
  simp [h, Finsupp.linearCombination_apply]

/-! ### The cut values as sums -/

/-- The value on the cuts of a list is the sum over the places of the cut. -/
theorem pairValue_cutList_eq_sum {A B M : Type*} [AddCommGroup M] (G : List A → List B → M)
    (l : List (A × B)) : pairValue G (cutList l) =
      ∑ i ∈ Finset.range l.length, G ((l.take (i + 1)).map Prod.fst) ((l.drop i).map Prod.snd) := by
  induction l generalizing G with
  | nil => simp [cutList]
  | cons x l ih =>
    rw [pairValue_cutList_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

/-- The cut values are sums of values on the front faces and the back faces. -/
theorem cutValue_apply (γ : Bicochain R X Y) (r : ℕ)
    (ρ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r⦌) :
    cutValue γ r ρ = ∑ p ∈ Finset.range (r + 1),
      γ p (r - p) ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p r).op (fstSimplex ρ))
        ((TopCat.toSSet.obj (TopCat.of Y)).map (backFace (r - p) r).op (sndSimplex ρ)) := by
  rw [cutValue, pairValue_cutList_eq_sum, length_diagonalList]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
  have h1 : (((diagonalList r).take (p + 1)).map Prod.fst).length = p + 1 := by
    simp only [List.length_map, List.length_take, length_diagonalList]; omega
  have h2 : (((diagonalList r).drop p).map Prod.snd).length = r - p + 1 := by
    simp only [List.length_map, List.length_drop, length_diagonalList]; omega
  rw [listPairValue_eq γ _ _ _ _ h1 h2]
  have e1 : listVertices (((diagonalList r).take (p + 1)).map Prod.fst) h1 =
      (frontFace p r).toOrderHom := funext fun j => Fin.ext <| by
    have hj : min (j : ℕ) r = j := by have := j.isLt; omega
    simp [listVertices, diagonalList, frontFace_val, hj, List.getElem_take]
  have e2 : listVertices (((diagonalList r).drop p).map Prod.snd) h2 =
      (backFace (r - p) r).toOrderHom := funext fun j => Fin.ext <| by
    have hj : r - (r - p - (j : ℕ)) = p + j := by have := j.isLt; omega
    simp [listVertices, diagonalList, backFace_val, hj, List.getElem_drop]
  rw [e1, e2]
  rfl

end AlgebraicTopology.ProductKunneth
