/-
The state sums of non-elliptic A2 webs are a basis of the invariant tensors.
-/
import Canon.Lemmas.Skein.Spider.A2.Realization
import Canon.Lemmas.Skein.Spider.A2.WebBasis
import Canon.Lemmas.WebCategory.InvariantPaths
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The invariant tensors of words in `V` and `V*`

An invariant tensor is determined by its coordinates at the returning paths, and the state sums
of the non-elliptic webs are as many independent invariants as there are such paths. So they form
a basis, and the interpretation is bijective on the webs out of the empty word.

## Main definitions

* `Skein.A2Layers.pathData`: the weights and ranks of the states.
* `Skein.A2Layers.invariantCoord`: the coordinates of an invariant tensor.

## Main results

* `Skein.A2Layers.span_map_basisWeb`: the non-elliptic webs give all invariants.
* `Skein.A2Layers.bijective_map_empty`: the interpretation is bijective on webs from the empty
  word.
-/

noncomputable section

namespace Skein.A2Layers

open CategoryTheory MonoidalCategory Finsupp QuantumGroup PlanarWebSignature

variable {K : Type} [Field K] (q : Kˣ)

/-- A coefficient of a lowered end. -/
theorem endF_apply (i : Fin 2) (u : End →₀ K) (x : Bool) (j : Fin 3) :
    endF i u (x, j) =
      if j = (node i x).succ then sgn x * u (x, (node i x).castSucc) else 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp [mul_add]
  | single e r =>
    obtain ⟨y, k⟩ := e
    by_cases hy : y = x
    · subst hy
      by_cases hk : k = (node i y).castSucc
      · subst hk
        by_cases hj : j = (node i y).succ
        · subst hj; simp [endF, mul_comm]
        · simp [endF, hj, Finsupp.single_eq_of_ne]
      · simp [endF, hk, Finsupp.single_eq_of_ne, Ne.symm hk]
    · have h₁ : ∀ z : Fin 3, (x, z) ≠ (y, k) := fun z h => hy (congrArg Prod.fst h).symm
      rw [endF, linearCombination_single]
      split_ifs <;> simp [Finsupp.single_eq_of_ne, h₁, Ne.symm hy]

/-- A coefficient of a scaled end. -/
theorem endK_apply (i : Fin 2) (n : ℤ) (u : End →₀ K) (e : End) :
    endK q i n u e = (q : K) ^ (n * comp i (weight e)) * u e := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single e' r =>
    by_cases he : e = e'
    · subst he; simp [endK, mul_comm]
    · simp [endK, he]

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The weights and ranks of the states: a lowering operator raises the number of a state. -/
def pathData : (realization q).PathData where
  wt _ e i := comp i (weight e)
  rank _ e := e.2.val
  Flat _ _ _ := False
  coord_K c i x e := by
    change coordOf q (upOf c) ((repOf q (upOf c)).ρ (Uq.K K q _ (Finsupp.single i 1)) x) e = _
    rw [(coordOf_rho q i (upOf c) x).2.2.1, endK_apply, one_mul,
      show (glCartan 3).d i = 1 from rfl, pow_one, Units.val_zpow_eq_zpow_val]
    rfl
  coord_F c i x e h := by
    change coordOf q (upOf c) ((repOf q (upOf c)).ρ (Uq.F K q _ i) x) e = 0
    rw [(coordOf_rho q i (upOf c) x).2.1]
    obtain ⟨y, j⟩ := e
    rw [endF_apply]
    split_ifs with hj
    · have h' : coordOf q (upOf c) x (y, (node i y).castSucc) = 0 :=
        h (y, (node i y).castSucc) (by simp [hj])
      rw [h', mul_zero]
    · rfl
  flat_wt _ _ _ h := h.elim
  flat_move _ _ _ h := h.elim

omit hq in
/-- A path with dominant initial segments that returns to zero fits. -/
theorem fits_of_prefix {π : List End} : ∀ {w : ℤ × ℤ},
    (∀ a b, π = a ++ b → 0 ≤ w + wsum a) → w + wsum π = 0 → Fits w π 0 := by
  induction π with
  | nil => intro w _ h; simpa [Fits, wsum] using h
  | cons e π ih =>
    intro w hp h
    refine ⟨by simpa [wsum] using hp [e] π rfl, ih (fun a b hab => ?_) ?_⟩
    · simpa [wsum, add_assoc] using hp (e :: a) b (by simp [hab])
    · simpa [wsum, add_assoc] using h

/-- The weight of a list of states on a word. -/
theorem total_pathData : ∀ {x : List A2.signature.Colour} {σ : List End},
    x.length = σ.length → ∀ i : Fin 2, (pathData q).total x σ i = comp i (wsum σ)
  | [], [], _, i => by simp [StrandRealization.PathData.total, wsum, comp]
  | _ :: x, e :: σ, h, i => by
    simp only [StrandRealization.PathData.total]
    rw [total_pathData (Nat.succ.inj h) i]
    change comp i (weight e) + _ = _
    unfold comp
    split_ifs <;> simp [wsum]

/-- The paths of weight zero are the returning paths. -/
theorem fits_of_isPath {x : List A2.signature.Colour} {σ : List End} (hl : x.length = σ.length)
    (hp : (pathData q).IsPath x σ) (h0 : ∀ i, (pathData q).total x σ i = 0) : Fits 0 σ 0 := by
  refine fits_of_prefix (fun a b hab => ?_) ?_
  · subst hab
    obtain ⟨xa, xb, rfl, hxa⟩ : ∃ xa xb, x = xa ++ xb ∧ xa.length = a.length :=
      ⟨x.take a.length, x.drop a.length, (List.take_append_drop _ _).symm, by
        simp only [List.length_take, List.length_append] at hl ⊢; omega⟩
    have hb : xb.length = b.length := by simp only [List.length_append] at hl; omega
    have key : ∀ i : Fin 2, 0 ≤ comp i (wsum a) := fun i =>
      (total_pathData q hxa i) ▸ hp.total_prefix_nonneg hxa i (h0 i)
    exact ⟨by simpa [comp] using key 0, by simpa [comp] using key 1⟩
  · have key : ∀ i : Fin 2, comp i (wsum σ) = 0 := fun i => (total_pathData q hl i) ▸ h0 i
    exact Prod.ext (by simpa [comp] using key 0) (by simpa [comp] using key 1)

/-- The coordinates of an invariant tensor of a word. -/
def invariantCoord (s : List A2.signature.Colour) :
    (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
      tensorWord (realization q).obj s) →ₗ[K] (List End →₀ K) where
  toFun φ := (realization q).wordCoord s (φ.1 (1 : K))
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

/-- An invariant that vanishes at the returning paths vanishes. -/
theorem invariant_eq_zero_of_paths {s : List A2.signature.Colour}
    (φ : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
      tensorWord (realization q).obj s)
    (h : ∀ π : WordPath s, invariantCoord q s φ π.1 = 0) : φ = 0 := by
  refine (pathData q).eq_zero_of_paths hq.out φ fun σ hp h0 => ?_
  by_contra hne
  have hσ : σ ∈ (strands q).states s :=
    (Finsupp.mem_supported K _).1 ((realization q).wordCoord_mem s _)
      (Finsupp.mem_support_iff.2 hne)
  have hl : letters σ = ups s := (mem_states q).1 hσ
  exact hne (h ⟨σ, hl, fits_of_isPath q ((strands q).length_eq hσ).symm hp h0⟩)

/-- There are finitely many paths with given letters. -/
instance (s : List A2.signature.Colour) : Finite (WordPath s) :=
  ((List.finite_length_eq End s.length).subset fun _ h => by
    simpa using congrArg List.length h.1).to_subtype

/-- There are finitely many non-elliptic classes with given ends. -/
instance (s : List A2.signature.Colour) :
    Finite {c : A2.signature.WebClass [] s // A2.IsNonElliptic c} :=
  Finite.of_injective _ pathOf_bijective.1

/-- The map of the interpretation on the webs from the empty word to a word. -/
def mapLin (s : List A2.signature.Colour) :
    ((⟨[]⟩ : A2.Spider q) ⟶ ⟨s⟩) →ₗ[K]
      (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
        tensorWord (realization q).obj s) :=
  haveI : (stateFunctor q).Linear K := StrandRealization.functor_linear _ _
  haveI : (stateFunctor q).Additive := StrandRealization.functor_additive _ _
  Functor.mapLinearMap K (stateFunctor q) (X := ⟨[]⟩) (Y := ⟨s⟩)

/-- The coordinates of the invariant of a web are its state sum. -/
theorem invariantCoord_mapLin {s : List A2.signature.Colour} (c : A2.signature.WebClass [] s) :
    invariantCoord q s (mapLin q s (PlanarWebCategory.ofWebClass (rel := A2.relations q)
      (s := ⟨[]⟩) (t := ⟨s⟩) c)) = webState q c := by
  induction c using Quot.ind with
  | mk d =>
    have h := StrandRealization.realizes_map (exists_realizes_piece q)
      (stateOp_eq_zero_of_mem_ideal q) (X := (⟨[]⟩ : A2.Spider q)) (Y := ⟨s⟩)
      (PresentedBicategory.prod_mem_cells d.2) (1 : K)
    refine h.trans ?_
    rw [webState_mk]
    exact stateOp_layerProd q d.2 List.Forall₂.nil

/-- The invariants of the non-elliptic webs are independent. -/
theorem linearIndependent_map_basisWeb (s : List A2.signature.Colour) :
    LinearIndependent K fun c => mapLin q s (A2.basisWeb q (s := s) c) := by
  refine LinearIndependent.of_comp (invariantCoord q s) ?_
  rw [show invariantCoord q s ∘ (fun c => mapLin q s (A2.basisWeb q (s := s) c)) =
    fun c => webState q c.1 from funext fun c => invariantCoord_mapLin q c.1]
  exact linearIndependent_webState q

/-- The invariants of the non-elliptic webs span all invariants. -/
theorem span_map_basisWeb (s : List A2.signature.Colour) :
    Submodule.span K (Set.range fun c => mapLin q s (A2.basisWeb q (s := s) c)) = ⊤ := by
  cases nonempty_fintype (WordPath s)
  cases nonempty_fintype {c : A2.signature.WebClass [] s // A2.IsNonElliptic c}
  refine (linearIndependent_map_basisWeb q s).span_eq_top_of_card_eq_finrank'
    (le_antisymm (linearIndependent_map_basisWeb q s).fintype_card_le_finrank ?_)
  let ev : (List End →₀ K) →ₗ[K] (WordPath s → K) := LinearMap.pi fun π => Finsupp.lapply π.1
  have hinj : Function.Injective (ev ∘ₗ invariantCoord q s) :=
    (injective_iff_map_eq_zero _).2 fun φ hφ =>
      invariant_eq_zero_of_paths q φ fun π => congrFun hφ π
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
  rw [Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr (Equiv.ofBijective _ (pathOf_bijective (s := s))).symm]

/-- The interpretation is bijective on the webs from the empty word. -/
theorem bijective_mapLin (s : List A2.signature.Colour) : Function.Bijective (mapLin q s) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun φ => ?_⟩
  · have hmem : f ∈ Submodule.span K (Set.range (A2.basisWeb q (s := s))) := by
      rw [span_basisWeb q s]; trivial
    obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    rw [map_finsuppSum] at hf
    simp only [map_smul] at hf
    rw [linearIndependent_iff.1 (linearIndependent_map_basisWeb q s) l
      (by rw [linearCombination_apply]; exact hf)]
    simp
  · have hφ : φ ∈ LinearMap.range (mapLin q s) := by
      have : Submodule.span K (Set.range fun c => mapLin q s (A2.basisWeb q (s := s) c)) ≤
          LinearMap.range (mapLin q s) :=
        Submodule.span_le.2 (by rintro _ ⟨c, rfl⟩; exact ⟨_, rfl⟩)
      exact this (by rw [span_map_basisWeb]; trivial)
    exact hφ

/-- The interpretation is bijective on all morphisms out of the empty word. -/
theorem bijective_map_empty (Y : A2.Spider q) :
    Function.Bijective ((stateFunctor q).map : ((⟨[]⟩ : A2.Spider q) ⟶ Y) → _) :=
  bijective_mapLin q Y.word

end Skein.A2Layers
