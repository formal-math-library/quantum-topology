import Canon.Lemmas.Soergel.Symmetrizer.TowerWords
import Canon.Lemmas.Soergel.Symmetrizer.KeyLemma
import Canon.Lemmas.Soergel.Symmetrizer.Conjugation
import Canon.Lemmas.Soergel.ExtendSoergel

/-!
# The step of the construction of the symmetrizers

Let `K` be a complex of graded bimodules over `m + 1` variables such that `B_i ⊗ K` is
contractible for every crossing `i` and such that the chain maps `K → K` of negative
homological degree are all null-homotopic. This file constructs a chain map

`ψ : q² (σ_0⁻¹ σ_1⁻¹ ⋯ σ_m⁻¹ · K[y]) → σ_0 σ_1 ⋯ σ_m · K[y]`

over `m + 2` variables whose mapping cone is again killed by the Soergel bimodules of all the
crossings (`Soergel.exists_chainMap_contractible_soergel_tensor_mcone`).

The map is obtained from a chain map `θ : q² F(σ_0⁻¹) → F(σ_0)` whose cone is killed by `B_0`,
tensored with `σ_1 ⋯ σ_m · K[y]`, by lifting it through the crossing changes of the letters
`σ_1, …, σ_m` (`Soergel.exists_lift_crossingChange_of_words`). The obstructions are chain maps
from `K[y]` to a braid acting on `K[y]` in which the last crossing occurs once and positively
(`Soergel.Symmetrizer.evalWord_obstruction`); they vanish by the computation of
`Soergel.nullHom_extend_wordTensor_pos_iff` and the assumption on the chain maps `K → K`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer Garside Braid

variable {k : Type} [CommRing k]

namespace BimoduleComplex

variable {n : ℕ}

/-- Tensoring on the left with the identity of a fixed complex respects differences. -/
theorem tensorMap_id_sub (P : BimoduleComplex k n) {M N : BimoduleComplex k n}
    (f g : M.carrier →ₗ[k] N.carrier)
    (hf : ∀ i m, f (M.xl i m) = N.xl i (f m)) (hg : ∀ i m, g (M.xl i m) = N.xl i (g m))
    (hfg : ∀ i m, (f - g) (M.xl i m) = N.xl i ((f - g) m)) :
    tensorMap (LinearMap.id : P.carrier →ₗ[k] P.carrier) (f - g) (fun _ _ => rfl) hfg =
      tensorMap LinearMap.id f (fun _ _ => rfl) hf -
        tensorMap LinearMap.id g (fun _ _ => rfl) hg :=
  tensor_ext P M fun p m => by
    simp only [LinearMap.sub_apply, tensorMap_tmul, LinearMap.id_coe, id_eq, tmul_sub]

end BimoduleComplex

section Words

variable {n : ℕ}

/-- A Soergel bimodule kills the action of a word `v₁ v₂` on a complex `W` as soon as its
crossing commutes with the braid of `v₁`, the complex `W` absorbs the letters of `v₂`, and the
bimodule kills `W`. -/
theorem contractible_soergel_tensor_wordTensor_word (i : Fin (n - 1)) (v₁ v₂ : List (ℕ × Bool))
    (W : BimoduleComplex k n)
    (hcomm : BraidGroup.σNat n i.val * evalWord (BraidGroup.σNat n) v₁ =
      evalWord (BraidGroup.σNat n) v₁ * BraidGroup.σNat n i.val)
    (hv₂ : ∀ x ∈ word n v₂, Contractible ((soergel k n x.1).tensor W))
    (hW : Contractible ((soergel k n i).tensor W)) :
    Contractible ((soergel k n i).tensor (wordTensor (word n (v₁ ++ v₂)) W)) := by
  rw [word_append, wordTensor_append]
  have e : HtpyEquiv (wordTensor (word n v₁) (wordTensor (word n v₂) W))
      (((rouquierEH k n (word n v₁)).tensor W).shift (-wordExp (word n v₂))
        (wordExp (word n v₂))) :=
    ((HtpyEquiv.wordTensor _ (htpyEquiv_wordTensor_of_contractible hv₂)).trans
      (htpyEquiv_wordTensor_shift W _ _ _)).trans ((htpyEquiv_wordTensor W _).shift _ _)
  refine Contractible.of_htpyEquiv (((HtpyEquiv.refl _).tensor e).trans
    (HtpyEquiv.tensorShift _ _ _ _)).symm (Contractible.shift ?_ _ _)
  exact contractible_soergel_tensor_rouquierEH_tensor (mk_cons_word_eq_mk_word_append hcomm) W hW

end Words

variable {m : ℕ}

/-- The crossing of the first two of `m + 2` strands. -/
def firstCrossing (m : ℕ) : Fin (m + 2 - 1) := ⟨0, by omega⟩

/-- The word `σ_0 σ_1 ⋯ σ_m` on `m + 2` strands begins with the first crossing. -/
theorem cons_posWord_crossings (m : ℕ) :
    (firstCrossing m, true) :: posWord (crossings (m + 2) (List.range' 1 m)) =
      rising (m + 2) 0 (m + 1) true := by
  rw [posWord_crossings_range', cons_word, ← word_risingNat, risingNat_true]
  congr 1

/-- The word `σ_0⁻¹ σ_1⁻¹ ⋯ σ_m⁻¹` on `m + 2` strands begins with the inverse of the first
crossing. -/
theorem cons_negWord_crossings (m : ℕ) :
    (firstCrossing m, false) :: negWord (crossings (m + 2) (List.range' 1 m)) =
      rising (m + 2) 0 (m + 1) false := by
  rw [negWord_crossings, cons_word, ← word_risingNat]
  congr 1
  simp [risingNat, List.range_succ_eq_map, List.range'_eq_map_range, Function.comp_def,
    firstCrossing, Nat.add_comm]

section Step

variable (K : BimoduleComplex k (m + 1))
  (hA : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K))

include hA in
/-- The extension of a complex killed by the Soergel bimodules of all its crossings is killed
by the Soergel bimodules of the same crossings. -/
theorem contractible_soergel_tensor_extend_of_lt (x : Fin (m + 2 - 1)) (hx : x.val < m) :
    Contractible ((soergel k (m + 2) x).tensor K.extend) :=
  contractible_soergel_tensor_extend (⟨x.val, by omega⟩ : Fin (m + 1 - 1)) (hA _)

variable (hE : ∀ a b : ℤ, b < 0 → NullHom K K a b)

include hA hE in
/-- The obstructions to the lifting vanish: for `m = p + 1 + r` the chain maps of homological
degree at most one from `q² (σ_0⁻¹ σ_1 ⋯ σ_p σ_{p+2}⁻¹ ⋯ σ_m⁻¹ · K[y])` to
`σ_0 σ_1 ⋯ σ_m · K[y]` are all null-homotopic. -/
theorem nullHom_obstruction {p r : ℕ} (hm : m = p + 1 + r) (a b : ℤ) (hb : b ≤ 1) :
    NullHom (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
        (wordTensor (word (m + 2) (ascWord 1 p) ++ word (m + 2) (invWord (descWord (p + 2) r)))
          K.extend))
      (wordTensor ((firstCrossing m, true) :: posWord (crossings (m + 2) (List.range' 1 m)))
        K.extend) a b := by
  have hK := contractible_soergel_tensor_extend_of_lt K hA
  -- the source is a shift of a word acting on the extension
  have e0 : HtpyEquiv (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
      (wordTensor (word (m + 2) (ascWord 1 p) ++ word (m + 2) (invWord (descWord (p + 2) r)))
        K.extend))
      ((wordTensor ((firstCrossing m, false) :: (word (m + 2) (ascWord 1 p) ++
        word (m + 2) (invWord (descWord (p + 2) r)))) K.extend).shift 2 0) :=
    ⟨HtpyData.shiftTensor _ _ 2 0⟩
  refine NullHom.of_htpyEquiv_left e0.symm ?_
  rw [NullHom.shift_left_iff, nullHom_wordTensor_left_iff, ← wordTensor_append]
  -- the braid of the word has a word with one positive last crossing
  have hword : BraidGroup.mk (m + 2) (FreeGroup.mk (FreeGroup.invRev
        ((firstCrossing m, false) :: (word (m + 2) (ascWord 1 p) ++
          word (m + 2) (invWord (descWord (p + 2) r)))) ++
        (firstCrossing m, true) :: posWord (crossings (m + 2) (List.range' 1 m)))) =
      BraidGroup.mk (m + 2) (FreeGroup.mk
        (word (m + 2) (invWord (ascWord 1 p) ++ (0, true) :: ascWord 0 m) ++
          (lastCrossing m, true) :: word (m + 2) (descWord (p + 1) r))) := by
    rw [posWord_crossings_range', ← word_append, cons_word, ← word_invWord, cons_word,
      ← word_append, cons_word, ← word_append]
    refine mk_word_eq_of_evalWord_eq ?_
    subst hm
    exact evalWord_obstruction (artinFamily_σNat _) (by omega)
  rw [NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor_of_mk_eq K.extend hword),
    nullHom_extend_wordTensor_pos_iff hK]
  · refine hE _ _ ?_
    have h1 : wordExp (word (m + 2) (invWord (ascWord 1 p) ++ (0, true) :: ascWord 0 m)) =
        -(p : ℤ) + (1 + m) := by
      rw [word_append, wordExp_append, word_invWord, wordExp_invRev,
        wordExp_word_ascWord (by omega), word_cons_of_lt _ _ _ _ (by omega), wordExp_cons,
        wordExp_word_ascWord (by omega)]
      simp
    have h2 : wordExp (word (m + 2) (descWord (p + 1) r)) = r :=
      wordExp_word_descWord (by omega)
    rw [h1, h2]
    have : (m : ℤ) = p + 1 + r := by exact_mod_cast hm
    omega
  · intro x hx
    have hx' := mem_word hx
    rw [List.mem_append, mem_invWord, List.mem_cons, mem_ascWord] at hx'
    rcases hx' with ⟨y, hy, hxy⟩ | hx' | hx'
    · rw [mem_ascWord] at hy
      have : x.1.val = y.1 := (congrArg Prod.fst hxy).symm
      omega
    · have : x.1.val = 0 := congrArg Prod.fst hx'
      omega
    · omega
  · intro x hx
    have hx' := mem_word hx
    rw [mem_descWord] at hx'
    omega

include hA in
/-- The Soergel bimodule of the first crossing kills the complexes of the obstructions: for
`m = p + 1 + r` the complex `B_0 ⊗ q² (σ_0⁻¹ σ_1 ⋯ σ_p σ_{p+2}⁻¹ ⋯ σ_m⁻¹ · K[y])` is
contractible. -/
theorem contractible_obstruction {p r : ℕ} (hm : m = p + 1 + r) :
    Contractible ((soergel k (m + 2) (firstCrossing m)).tensor
      (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
        (wordTensor (word (m + 2) (ascWord 1 p) ++ word (m + 2) (invWord (descWord (p + 2) r)))
          K.extend))) := by
  have hK := contractible_soergel_tensor_extend_of_lt K hA
  have e0 : HtpyEquiv (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
      (wordTensor (word (m + 2) (ascWord 1 p) ++ word (m + 2) (invWord (descWord (p + 2) r)))
        K.extend))
      ((wordTensor ((firstCrossing m, false) :: (word (m + 2) (ascWord 1 p) ++
        word (m + 2) (invWord (descWord (p + 2) r)))) K.extend).shift 2 0) :=
    ⟨HtpyData.shiftTensor _ _ 2 0⟩
  have hword : BraidGroup.mk (m + 2) (FreeGroup.mk ((firstCrossing m, false) ::
        (word (m + 2) (ascWord 1 p) ++ word (m + 2) (invWord (descWord (p + 2) r))))) =
      BraidGroup.mk (m + 2) (FreeGroup.mk
        (word (m + 2) (invWord (descWord (p + 2) r) ++ (0, false) :: ascWord 1 p))) := by
    rw [← word_append, cons_word]
    refine mk_word_eq_of_evalWord_eq ?_
    exact evalWord_obstruction_comm (artinFamily_σNat _) (by omega)
  refine Contractible.of_htpyEquiv (((HtpyEquiv.refl _).tensor (e0.trans
    ((htpyEquiv_wordTensor_of_mk_eq K.extend hword).shift 2 0))).trans
    (HtpyEquiv.tensorShift _ _ 2 0)).symm (Contractible.shift ?_ 2 0)
  refine contractible_soergel_tensor_wordTensor_word _ _ _ _ ?_ (fun x hx => hK x.1 ?_)
    (hK _ (by simp only [firstCrossing]; omega))
  · rw [evalWord_invWord, evalWord_descWord]
    exact ((commute_zero_descRun (artinFamily_σNat (m + 2)) (a := p + 2) (r := r) (by omega)
      (by omega)).inv_right).eq
  · have hx' := mem_word hx
    rw [List.mem_cons, mem_ascWord] at hx'
    rcases hx' with hx' | hx'
    · have : x.1.val = 0 := congrArg Prod.fst hx'
      omega
    · omega

include hA hE in
/-- **The step of the construction of the symmetrizers.** Let `K` be a complex over `m + 1`
variables which is killed by the Soergel bimodules of all its crossings and has no chain maps
`K → K` of negative homological degree up to homotopy, and let `θ : q² F(σ_0⁻¹) → F(σ_0)` be a
chain map over `m + 2` variables whose mapping cone is killed by `B_0`. Then there is a chain
map `ψ : q² (σ_0⁻¹ ⋯ σ_m⁻¹ · K[y]) → σ_0 ⋯ σ_m · K[y]` whose mapping cone is killed by the
Soergel bimodules of all the crossings of `m + 2` strands. -/
theorem exists_chainMap_contractible_soergel_tensor_mcone
    (θ : ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).carrier →ₗ[k]
      (positiveEH k (m + 2) (firstCrossing m)).carrier)
    (hθ : IsChainMap ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0)
      (positiveEH k (m + 2) (firstCrossing m)) 0 0 θ)
    (hθB : Contractible ((soergel k (m + 2) (firstCrossing m)).tensor (mcone θ hθ))) :
    ∃ (ψ : (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor
          K.extend).shift 2 0).carrier →ₗ[k]
        ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend).carrier)
      (hψ : IsChainMap
        (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
        ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend) 0 0 ψ),
      ∀ i : Fin (m + 2 - 1), Contractible ((soergel k (m + 2) i).tensor (mcone ψ hψ)) := by
  have hK := contractible_soergel_tensor_extend_of_lt K hA
  -- the map `θ ⊗ 1` and its lift through the crossing changes
  have hg : IsChainMap
      (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
        (wordTensor (posWord (crossings (m + 2) (List.range' 1 m))) K.extend))
      (wordTensor ((firstCrossing m, true) :: posWord (crossings (m + 2) (List.range' 1 m)))
        K.extend) 0 0 (tensorMap θ LinearMap.id hθ.xr (fun _ _ => rfl)) :=
    hθ.tensorRight _
  obtain ⟨Φ, hΦ, g', hg', hlift, hPΦ⟩ := exists_lift_crossingChange_of_words
    (soergel k (m + 2) (firstCrossing m)) ((negativeEH k (m + 2) (firstCrossing m)).shift 2 0)
    (wordTensor ((firstCrossing m, true) :: posWord (crossings (m + 2) (List.range' 1 m)))
      K.extend) (crossings (m + 2) (List.range' 1 m)) K.extend
    (fun u₁ x u₂ hu => by
      obtain ⟨p, r, hm, -, hu₁, hu₂⟩ := crossings_range'_eq_append_cons (by omega) hu
      rw [hu₁, hu₂, posWord_crossings_range', negWord_crossings_range',
        show 1 + p + 1 = p + 2 by omega]
      exact ⟨nullHom_obstruction K hA hE hm _ _ (by norm_num),
        nullHom_obstruction K hA hE hm _ _ (by norm_num)⟩)
    (fun u₁ x u₂ hu => by
      obtain ⟨p, r, hm, -, hu₁, hu₂⟩ := crossings_range'_eq_append_cons (by omega) hu
      rw [hu₁, hu₂, posWord_crossings_range', negWord_crossings_range',
        show 1 + p + 1 = p + 2 by omega]
      exact contractible_obstruction K hA hm)
    _ hg
  -- the source and the target in terms of the complexes of Rouquier
  have eT : HtpyEquiv (wordTensor ((firstCrossing m, true) ::
        posWord (crossings (m + 2) (List.range' 1 m))) K.extend)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend) := by
    rw [← cons_posWord_crossings]
    exact htpyEquiv_wordTensor K.extend _
  have eS : HtpyEquiv
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
        (wordTensor (negWord (crossings (m + 2) (List.range' 1 m))) K.extend)) := by
    rw [← cons_negWord_crossings]
    have e0 : HtpyEquiv (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
        (wordTensor (negWord (crossings (m + 2) (List.range' 1 m))) K.extend))
        ((wordTensor ((firstCrossing m, false) ::
          negWord (crossings (m + 2) (List.range' 1 m))) K.extend).shift 2 0) :=
      ⟨HtpyData.shiftTensor _ _ 2 0⟩
    exact ((htpyEquiv_wordTensor K.extend _).symm.shift 2 0).trans e0.symm
  obtain ⟨eT⟩ := eT
  obtain ⟨eS⟩ := eS
  have hψ : IsChainMap
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend) 0 0
      (eT.f ∘ₗ g' ∘ₗ eS.f) :=
    (eT.isChainMap_f.comp ((hg'.comp eS.isChainMap_f).congr_deg (add_zero 0)
      (add_zero 0))).congr_deg (add_zero 0) (add_zero 0)
  refine ⟨eT.f ∘ₗ g' ∘ₗ eS.f, hψ, fun i => ?_⟩
  by_cases hi : i.val = 0
  · -- the first crossing: `B_0 ⊗ ψ` is a homotopy equivalence
    obtain rfl : i = firstCrossing m := Fin.ext hi
    rw [contractible_tensor_mcone_iff, tensorMap_id_comp _ eT.f (g' ∘ₗ eS.f) eT.isChainMap_f.xl
      ((hg'.comp eS.isChainMap_f).congr_deg (add_zero 0) (add_zero 0)).xl,
      tensorMap_id_comp _ g' eS.f hg'.xl eS.isChainMap_f.xl]
    refine (IsHtpyEquivMap.tensorLeft _ ⟨eT, rfl⟩).comp
      (IsHtpyEquivMap.comp ?_ (IsHtpyEquivMap.tensorLeft _ ⟨eS, rfl⟩))
    have hPg : IsHtpyEquivMap ((soergel k (m + 2) (firstCrossing m)).tensor
        (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
          (wordTensor (posWord (crossings (m + 2) (List.range' 1 m))) K.extend)))
        ((soergel k (m + 2) (firstCrossing m)).tensor
          (wordTensor ((firstCrossing m, true) ::
            posWord (crossings (m + 2) (List.range' 1 m))) K.extend))
        (tensorMap LinearMap.id (tensorMap θ LinearMap.id hθ.xr (fun _ _ => rfl))
          (fun _ _ => rfl) hg.xl) :=
      (contractible_tensor_mcone_iff _ hg).1 (Contractible.of_htpyEquiv
        ((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor
          (mcone_tensor_htpyEquiv hθ _))) (hθB.tensorRight _))
    have hgΦ : IsChainMap
        (((negativeEH k (m + 2) (firstCrossing m)).shift 2 0).tensor
          (wordTensor (posWord (crossings (m + 2) (List.range' 1 m))) K.extend))
        (wordTensor ((firstCrossing m, true) :: posWord (crossings (m + 2) (List.range' 1 m)))
          K.extend) 0 0 (g' ∘ₗ Φ) :=
      (hg'.comp hΦ).congr_deg (add_zero 0) (add_zero 0)
    refine IsHtpyEquivMap.of_comp_right (hg'.tensorLeft _) hPΦ ?_
    rw [← tensorMap_id_comp _ g' Φ hg'.xl hΦ.xl hgΦ.xl]
    refine hPg.of_isNullHtpy_sub ?_
    have h := IsNullHtpy.tensorLeft (soergel k (m + 2) (firstCrossing m)) hlift
    rwa [tensorMap_id_sub _ (g' ∘ₗ Φ) _ hgΦ.xl hg.xl] at h
  · -- the other crossings move through the two words
    obtain ⟨j, hij⟩ : ∃ j : Fin (m + 2 - 1), i.val = j.val + 1 :=
      ⟨⟨i.val - 1, by omega⟩, by simp only; omega⟩
    have hKj : Contractible ((soergel k (m + 2) j).tensor K.extend) := hK j (by omega)
    refine Contractible.tensor_twist _ ?_ ?_
    · refine Contractible.of_htpyEquiv ((HtpyEquiv.tensorShift _ _ 0 (-1)).trans
        ((HtpyEquiv.tensorShift _ _ 2 0).shift 0 (-1))).symm
        ((Contractible.shift ?_ 2 0).shift 0 (-1))
      exact contractible_soergel_tensor_rouquierEH_tensor
        (mk_cons_rising_false (by omega) hij (by omega)) K.extend hKj
    · exact contractible_soergel_tensor_rouquierEH_tensor
        (mk_cons_rising_true (by omega) hij (by omega)) K.extend hKj

end Step

end Soergel
