/-
Webs give every invariant of the tensor powers of the seven-dimensional module.
-/
import Canon.Lemmas.Skein.Spider.G2.Echelon
import Canon.Lemmas.Skein.Spider.G2.Interpretation
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The invariants of the tensor powers are values of webs

An invariant of `V^{⊗k}` is determined by its coefficients at the weight paths to zero with `k`
steps, and combinations of webs take arbitrary values there.  So the interpretation is surjective
on the webs from the empty word and the invariants are as many as the paths.

* `Skein.G2.leadingData_model`: the model meets the conditions of the echelon.
* `Skein.G2.invariantPaths`: the invariants in coordinates at the paths, an isomorphism.
* `Skein.G2.surjective_mapLin`: every invariant is the value of a combination of webs.
* `Skein.G2.finrank_invariants`: the invariants are as many as the paths.
* `Skein.G2.bijective_mapLin_of_span`: a spanning family no larger than the paths makes the
  interpretation bijective and goes to independent invariants.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

omit hq in
/-- The local operator of the model. -/
theorem model_loc (p : singleSignature.Piece) (t : List Label) :
    (model q).loc p t = B2.Mono.vec q (pieceList p t) := by
  simp [model, StateSum.locOf, B2.Mono.vec]

omit hq in
/-- A nonzero coefficient of the model is listed. -/
theorem exists_mem_of_loc_ne_zero {p : singleSignature.Piece} {t o : List Label}
    (h : (model q).loc p t o ≠ 0) : ∃ x ∈ pieceList p t, x.2 = o := by
  rw [model_loc, vec_apply] at h
  by_contra! hne
  exact h (by rw [List.filter_eq_nil_iff.2 fun x hx => by simpa using hne x hx]; simp)

/-- A monomial with coefficient one or minus one is not zero. -/
theorem eval_ne_zero {m : B2.Mono} (h : m.c = 1 ∨ m.c = -1) : B2.Mono.eval q m ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ (Units.ne_zero _)) (zpow_ne_zero _ (qInt_two_ne_zero q))
  rcases h with h | h <;> simp [h]

/-- A coefficient of the model given by one monomial. -/
theorem loc_ne_zero (p : singleSignature.Piece) (t o : List Label)
    (h : (((pieceList p t).filter fun r => r.2 = o).map fun r => r.1.c.natAbs) = [1]) :
    (model q).loc p t o ≠ 0 := by
  rw [model_loc, vec_apply]
  obtain ⟨x, hl, hx⟩ := List.map_eq_singleton_iff.1 h
  rw [hl]
  simpa using eval_ne_zero q (Int.natAbs_eq_iff.1 hx)

/-- The model meets the conditions of the echelon. -/
theorem leadingData_model : LeadingData (model q) where
  ok _ _ := trivial
  cup_wt a b h := by
    obtain ⟨x, hx, hxo⟩ := exists_mem_of_loc_ne_zero q h
    have key : ∀ x ∈ cupList, wsum x.2 = 0 := by decide +kernel
    simpa [hxo] using key x hx
  cap_wt a b h := by
    obtain ⟨x, hx, -⟩ := exists_mem_of_loc_ne_zero q h
    have key : ∀ a b : Label, capList [a, b] ≠ [] → wt a + wt b = 0 := by decide +kernel
    exact key a b (List.ne_nil_of_mem hx)
  vertex_wt a b c h := by
    obtain ⟨x, hx, hxo⟩ := exists_mem_of_loc_ne_zero q h
    have key : ∀ x ∈ vertexList, wsum x.2 = 0 := by decide +kernel
    simpa [hxo, add_assoc] using key x hx
  cap_ne a := loc_ne_zero q _ _ _ (by revert a; decide +kernel)
  cup_ne := loc_ne_zero q _ _ _ (by decide +kernel)
  vertex_ne t ht := by
    refine loc_ne_zero q _ _ _ ?_
    revert t
    decide +kernel
  mixed_ne := by
    simp only [model_loc, pieceList, vertexList, cupList, vec_apply, List.filter_cons,
      List.filter_nil, List.cons.injEq, Fin.reduceEq, and_true, and_false, decide_false,
      decide_true, if_true, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, B2.Mono.eval_mk, Int.cast_one, Int.cast_neg,
      neg_mul, one_mul, zpow_one]
    intro h
    set a := qInt q 2
    have ha : a ≠ 0 := qInt_two_ne_zero q
    have h4 := hq.out 4 (by norm_num)
    have h' : ((q ^ (21 : ℤ) : Kˣ) : K) = -((q ^ (19 : ℤ) : Kˣ) : K) := by
      refine mul_right_cancel₀ (mul_ne_zero ha ha) ?_
      rw [show (q ^ (21 : ℤ) : Kˣ) = q ^ (11 : ℤ) * q ^ (10 : ℤ) by rw [← zpow_add]; norm_num,
        show (q ^ (19 : ℤ) : Kˣ) = q ^ (10 : ℤ) * q ^ (9 : ℤ) by rw [← zpow_add]; norm_num]
      push_cast at h ⊢
      linear_combination h
    refine h4 (Units.ext ?_)
    have e : (q : K) ^ 19 * ((q : K) ^ 2 + 1) = 0 := by
      simp only [zpow_ofNat, Units.val_pow_eq_pow_val] at h'
      linear_combination h'
    have e2 : (q : K) ^ 2 + 1 = 0 :=
      (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ q.ne_zero)
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((q : K) ^ 2 - 1) * e2

/-- The weights of a list of labels in both notations. -/
theorem wsum_eq_stateWeight : ∀ s : List Label, wsum s = (stateWeight s 0, stateWeight s 1)
  | [] => rfl
  | a :: s => by
    rw [wsum_cons, wsum_eq_stateWeight s]
    simp [stateWeight, wt]

/-- A path of weight zero, read from its start, is a path to zero. -/
theorem fits_of_isPath : ∀ {x : List singleSignature.Colour} {s : List Label},
    (pathData q).IsPath x s → Fits (-wsum s) s 0
  | [], [], _ => by simp [Fits]
  | c :: x, l :: s, h => by
    have hl := (mem_finalSegments q h.1).1
    have ht : ∀ i, stateWeight s i ≤ 0 := fun i =>
      total_eq_stateWeight q hl i ▸ h.1.total_nonpos i
    have e : -wsum (l :: s) + wt l = -wsum s := by
      rw [wsum_cons]
      abel
    refine ⟨?_, fun e3 => ?_, e.symm ▸ fits_of_isPath h.1⟩
    · rw [e, wsum_eq_stateWeight]
      exact Prod.le_def.2 ⟨by simpa using ht 0, by simpa using ht 1⟩
    · have hf : (pathData q).total x s 0 < 0 := h.2.2 0 ⟨e3, rfl⟩
      rw [total_eq_stateWeight q hl] at hf
      subst e3
      rw [wsum_cons, wsum_eq_stateWeight]
      simpa [wt, G2Fundamental.weight] using hf
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The paths of weight zero of the path data are the paths to zero. -/
theorem isReturn_of_isPath {k : ℕ} {s : List Label} (h : (pathData q).IsPath (strands k) s)
    (h0 : ∀ i, (pathData q).total (strands k) s i = 0) : IsReturn k s := by
  have hl := (mem_finalSegments q h).1
  refine ⟨?_, by simpa using hl.symm⟩
  have hw : wsum s = 0 := by
    rw [wsum_eq_stateWeight, ← total_eq_stateWeight q hl, ← total_eq_stateWeight q hl, h0, h0]
    rfl
  simpa [hw] using fits_of_isPath q h

/-- The coordinates of an invariant of `V^{⊗k}` at the paths. -/
def invariantPaths (k : ℕ) :
    (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V q) (strands k)) →ₗ[K] ({π : List Label // IsReturn k π} → K) where
  toFun φ π := (realization q).wordCoord (strands k) (φ.1 (1 : K)) π.1
  map_add' φ ψ := funext fun π =>
    (congrArg (fun w : List Label →₀ K => w π.1)
      (map_add ((realization q).wordCoord (strands k)) (φ.1 (1 : K)) (ψ.1 (1 : K)))).trans
      (Finsupp.add_apply _ _ _)
  map_smul' r φ := funext fun π =>
    (congrArg (fun w : List Label →₀ K => w π.1)
      (map_smul ((realization q).wordCoord (strands k)) r (φ.1 (1 : K)))).trans
      (Finsupp.smul_apply _ _ _)

/-- The interpretation on the webs from the empty word. -/
def mapLin (k : ℕ) : ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) →ₗ[K]
    (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V q) (strands k)) :=
  haveI : (interpretationFunctor q).Additive := StrandRealization.functor_additive _ _
  Functor.mapLinearMap K (interpretationFunctor q) (X := ⟨[]⟩) (Y := ⟨strands k⟩)

/-- An invariant is determined by its coordinates at the paths. -/
theorem invariantPaths_injective (k : ℕ) : Function.Injective (invariantPaths q k) :=
  (injective_iff_map_eq_zero _).2 fun φ hφ =>
    (pathData q).eq_zero_of_paths hq.out φ fun _ hs h0 =>
      congrFun hφ ⟨_, isReturn_of_isPath q hs h0⟩

/-- The values of webs take arbitrary values at the paths. -/
theorem invariantPaths_mapLin_surjective (k : ℕ) :
    Function.Surjective (invariantPaths q k ∘ₗ mapLin q k) := fun g => by
  classical
  obtain ⟨m, hm, hg⟩ := exists_web_coordinates (leadingData_model q) k
    fun π => if h : IsReturn k π then g ⟨π, h⟩ else 0
  refine ⟨PlanarWebCategory.homMk (s := (⟨[]⟩ : Spider q)) (t := ⟨strands k⟩) m hm,
    funext fun π => ?_⟩
  refine (congrArg (fun w : List Label →₀ K => w π.1)
    (wordCoord_map q (X := ⟨[]⟩) (Y := ⟨strands k⟩) hm (1 : K))).trans ?_
  refine (hg π.1 π.2).trans ?_
  rw [dif_pos π.2]

/-- Every invariant is the value of a combination of webs. -/
theorem surjective_mapLin (k : ℕ) : Function.Surjective (mapLin q k) := fun φ => by
  obtain ⟨f, hf⟩ := invariantPaths_mapLin_surjective q k (invariantPaths q k φ)
  exact ⟨f, invariantPaths_injective q k hf⟩

/-- The invariants are as many as the paths. -/
theorem finrank_invariants (k : ℕ) :
    Module.finrank K (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V q) (strands k)) = Nat.card {π : List Label // IsReturn k π} := by
  cases nonempty_fintype {π : List Label // IsReturn k π}
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card K]
  exact (LinearEquiv.ofBijective (invariantPaths q k) ⟨invariantPaths_injective q k,
    fun g => (invariantPaths_mapLin_surjective q k g).elim
      fun f hf => ⟨mapLin q k f, hf⟩⟩).finrank_eq

/-- If a family spans the webs from the empty word and is not larger than the paths, then the
interpretation is bijective on them and the values of the family are a basis of the invariants. -/
theorem bijective_mapLin_of_span (k : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩)) (hb : Submodule.span K (Set.range b) = ⊤)
    (hcard : Fintype.card ι ≤ Nat.card {π : List Label // IsReturn k π}) :
    Function.Bijective (mapLin q k) ∧ LinearIndependent K (fun i => mapLin q k (b i)) ∧
      Submodule.span K (Set.range fun i => mapLin q k (b i)) = ⊤ := by
  have hspan : Submodule.span K (Set.range fun i => mapLin q k (b i)) = ⊤ := by
    rw [Set.range_comp' (mapLin q k) b, Submodule.span_image, hb, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (surjective_mapLin q k)
  have hli : LinearIndependent K fun i => mapLin q k (b i) :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan.ge
      (hcard.trans (finrank_invariants q k).ge)
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, surjective_mapLin q k⟩, hli, hspan⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (show f ∈ Submodule.span K (Set.range b) by rw [hb]; trivial)
  rw [map_sum] at hf
  simp only [map_smul] at hf
  simp [Fintype.linearIndependent_iff.1 hli c hf]

end

end Skein.G2
