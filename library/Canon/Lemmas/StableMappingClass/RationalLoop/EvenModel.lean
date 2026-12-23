import Canon.Lemmas.StableMappingClass.RationalLoop.LineBound
import Canon.Lemmas.StableMappingClass.RationalLoop.ModelLinearPart
import Mathlib.Data.Finsupp.Weight

/-!
# Products of models of even degree

A product of models of degrees among `2, 4, …, 2N` has in degree `d` at most as much rational
homology as there are monomials of weight `d` in `N` variables.

## Main definitions

* `StableMappingClass.RationalLoop.prodMod`: products of simplicial vector spaces.
* `StableMappingClass.RationalLoop.pointMod`: the empty product.

## Main results

* `StableMappingClass.RationalLoop.rank_homol_prodMod_le`: one more factor.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The product of two simplicial vector spaces. -/
def prodMod (V W : SMod) : SMod where
  obj k := ModuleCat.of ℚ (V.obj k × W.obj k)
  map θ := ModuleCat.ofHom ((V.map θ).hom.prodMap (W.map θ).hom)
  map_id k := by
    ext1
    exact LinearMap.ext fun x => Prod.ext (congrArg (fun f => f.hom x.1) (V.map_id k))
      (congrArg (fun f => f.hom x.2) (W.map_id k))
  map_comp θ θ' := by
    ext1
    exact LinearMap.ext fun x => Prod.ext (congrArg (fun f => f.hom x.1) (V.map_comp θ θ'))
      (congrArg (fun f => f.hom x.2) (W.map_comp θ θ'))

/-- The underlying simplicial set of a product is the product. -/
def underlyingProdIso (V W : SMod) : underlying V ⊗ underlying W ≅ underlying (prodMod V W) where
  hom := { app := fun _ => ↾fun x => x }
  inv := { app := fun _ => ↾fun x => x }

/-- The zero simplicial vector space, the empty product. -/
def pointMod : SMod :=
  (SimplicialObject.const _).obj (ModuleCat.of ℚ PUnit)

/-- The monomials of weight `d` in the first `N` variables. -/
def monomials (N d : ℕ) : Set (ℕ →₀ ℕ) :=
  {s | Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d ∧ ∀ j, N ≤ j → s j = 0}

/-- A monomial of weight `d` only involves the first `d` variables, to powers at most `d`. -/
theorem monomial_bound {d : ℕ} {s : ℕ →₀ ℕ}
    (h : Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d) (j : ℕ) :
    s j ≤ d ∧ (d ≤ j → s j = 0) := by
  have e : s j * (2 * (j + 1)) ≤ d := by
    by_cases hj : j ∈ s.support
    · rw [← h, Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun a => s a • (2 * (a + 1))) (fun _ _ => Nat.zero_le _) hj
    · rw [Finsupp.notMem_support_iff.1 hj, Nat.zero_mul]
      exact Nat.zero_le _
  refine ⟨le_trans (Nat.le_mul_of_pos_right _ (by omega)) e, fun hj => ?_⟩
  by_contra h0
  have := Nat.le_mul_of_pos_left (2 * (j + 1)) (Nat.pos_of_ne_zero h0)
  omega

/-- There are finitely many monomials of each weight. -/
theorem finite_monomial (d : ℕ) :
    Finite {s : ℕ →₀ ℕ // Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d} :=
  Finite.of_injective
    (fun s (i : Fin d) => (⟨s.1 i, Nat.lt_succ_of_le (monomial_bound s.2 i).1⟩ : Fin (d + 1)))
    fun s t h => Subtype.ext (Finsupp.ext fun j => by
      rcases Nat.lt_or_ge j d with hj | hj
      · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
      · rw [(monomial_bound s.2 j).2 hj, (monomial_bound t.2 j).2 hj])

instance (N d : ℕ) : Finite (monomials N d) :=
  have := finite_monomial d
  Finite.of_injective
    (fun s : monomials N d => (⟨s.1, s.2.1⟩ :
      {s : ℕ →₀ ℕ // Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d}))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- The monomials in the first variables are among all the monomials. -/
theorem card_monomials_le (N d : ℕ) : Nat.card (monomials N d) ≤ monomialCount d :=
  have := finite_monomial d
  Nat.card_le_card_of_injective
    (fun s : monomials N d => (⟨s.1, s.2.1⟩ :
      {s : ℕ →₀ ℕ // Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d}))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- One more variable. -/
theorem sum_card_monomials_le (N d : ℕ) :
    ∑ i ∈ Finset.range (d + 1),
      Nat.card (monomials N i) * (if 2 * N + 2 ∣ d - i then 1 else 0) ≤
    Nat.card (monomials (N + 1) d) := by
  let ι := {i : Fin (d + 1) // 2 * N + 2 ∣ d - (i : ℕ)}
  let F : (Σ i : ι, monomials N (i.1 : ℕ)) → monomials (N + 1) d := fun p =>
    ⟨p.2.1 + Finsupp.single N ((d - (p.1.1 : ℕ)) / (2 * N + 2)), by
      refine ⟨?_, fun j hj => ?_⟩
      · rw [map_add, p.2.2.1, Finsupp.weight_single, smul_eq_mul,
          show 2 * (N + 1) = 2 * N + 2 by ring, Nat.div_mul_cancel p.1.2]
        have := p.1.1.2
        omega
      · rw [Finsupp.add_apply, p.2.2.2 j (by omega), Finsupp.single_eq_of_ne (by omega),
          add_zero]⟩
  have hF : Function.Injective F := by
    intro p q h
    have hval := congrArg Subtype.val h
    have hs : p.2.1 = q.2.1 := Finsupp.ext fun j => by
      rcases Nat.lt_or_ge j N with hj | hj
      · simpa [F, Finsupp.single_eq_of_ne (show j ≠ N by omega)] using DFunLike.congr_fun hval j
      · rw [p.2.2.2 j hj, q.2.2.2 j hj]
    have hi : p.1 = q.1 := Subtype.ext (Fin.ext (by
      rw [← p.2.2.1, ← q.2.2.1, hs]))
    obtain ⟨i, s⟩ := p
    obtain ⟨i', s'⟩ := q
    subst hi
    exact congrArg (Sigma.mk i) (Subtype.ext hs)
  have key := Nat.card_le_card_of_injective F hF
  classical
  rw [Nat.card_sigma] at key
  refine le_trans (le_of_eq ?_) key
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i hi => (⟨⟨i, (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)⟩,
    (Finset.mem_filter.1 hi).2⟩ : ι)) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg (fun i : ι => (i.1 : ℕ)) h)
    (fun i _ => ⟨(i.1 : ℕ), Finset.mem_filter.2 ⟨Finset.mem_range.2 i.1.2, i.2⟩, rfl⟩)
    fun _ _ => rfl

/-- More variables give more monomials. -/
theorem card_monomials_mono (N d : ℕ) :
    Nat.card (monomials N d) ≤ Nat.card (monomials (N + 1) d) :=
  Nat.card_le_card_of_injective
    (fun s : monomials N d =>
      (⟨s.1, s.2.1, fun j hj => s.2.2 j (Nat.le_of_succ_le hj)⟩ : monomials (N + 1) d))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- The homology of the empty product. -/
theorem rank_homol_pointMod_le (d : ℕ) :
    Module.rank ℚ (homol (freeS.obj (underlying pointMod)) d) ≤
      (Nat.card (monomials 0 d) : Cardinal) := by
  have h : Homotopic (SSet.const (linearMonoid pointMod).one)
      (𝟙 (underlying pointMod)) := Homotopic.of_eq (by
    ext k x
    exact Subsingleton.elim (α := PUnit) _ _)
  rcases d with - | i
  · have : Nonempty (monomials 0 0) := ⟨⟨0, by simp [monomials]⟩⟩
    refine le_trans ?_ (Nat.one_le_cast.2 Nat.card_pos)
    rw [← rank_top ℚ]
    refine (Submodule.rank_mono (t := ℚ ∙ zeroClass (simplexElt (X := underlying pointMod)
      (n := op ⦋0⦌) (linearMonoid pointMod).one)) fun x _ => ?_).trans
      ((rank_span_le _).trans (by simp))
    obtain ⟨z, rfl⟩ := zeroClass_surjective x
    exact Submodule.mem_span_singleton.2
      ⟨_, (zeroClass_eq_smul (zeroClass_eq_of_homotopic_const h) z).symm⟩
  · have : Subsingleton (homol (freeS.obj (underlying pointMod)) (i + 1)) :=
      ⟨fun x y => (homol_eq_zero_of_homotopic_const h i x).trans
        (homol_eq_zero_of_homotopic_const h i y).symm⟩
    exact (rank_subsingleton' ℚ _).le.trans (zero_le)

/-- One more factor gives at most the monomials in one more variable. -/
theorem rank_homol_prodMod_le {V : SMod} {N : ℕ} (hV : ∀ i,
      Module.rank ℚ (homol (freeS.obj (underlying V)) i) ≤ (Nat.card (monomials N i) : Cardinal))
    (d : ℕ) :
    Module.rank ℚ (homol (freeS.obj (underlying (prodMod V (cocycleMod (2 * N + 2))))) d) ≤
      (Nat.card (monomials (N + 1) d) : Cardinal) := by
  let W := cocycleMod (2 * N + 2)
  have hW := rank_homol_le_of_linearPart (V := W) (Nat.succ_pos (2 * N + 1))
    (isConnected_cocycleMod (2 * N + 1)) fun i => rankLE_linearPart_cocycleMod (2 * N + 1) i
  have hid : ∀ {M : SMod} {i r : ℕ}, Module.rank ℚ (homol M i) ≤ (r : Cardinal) →
      RankLE (homolMap (𝟙 M) i) r := fun {M i r} h => by
    rw [homolMap_id]
    unfold RankLE
    rwa [LinearMap.range_id, rank_top]
  obtain ⟨K, hK⟩ := exists_rankLE_pow_tensor d (𝟙 (freeS.obj (underlying V)))
    (𝟙 (freeS.obj (underlying W))) (fun i => Nat.card (monomials N i))
    (fun i => if 2 * N + 2 ∣ i then 1 else 0)
    (fun i _ => hid (hV i)) (fun i _ => hid (hW i))
  rw [id_tensorHom_id, homolMap_id, ← Module.End.one_eq_id, one_pow, Module.End.one_eq_id] at hK
  unfold RankLE at hK
  rw [LinearMap.range_id, rank_top] at hK
  let e : freeS.obj (underlying V) ⊗ freeS.obj (underlying W) ≅
      freeS.obj (underlying (prodMod V W)) :=
    freeTensor _ _ ≪≫ freeS.mapIso (underlyingProdIso V W)
  have he : Function.Surjective (homolMap e.hom d) := fun x => ⟨homolMap e.inv d x, by
    rw [← LinearMap.comp_apply, ← homolMap_comp, e.inv_hom_id, homolMap_id,
      LinearMap.id_apply]⟩
  exact ((LinearMap.rank_le_of_surjective _ he).trans hK).trans
    (Nat.cast_le.2 (sum_card_monomials_le N d))

end StableMappingClass.RationalLoop
