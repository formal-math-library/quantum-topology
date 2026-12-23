/-
The closure of a surface complex with a vertex of three triangles removed or put in.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.Models

/-!
# The closure after a merge

Replacing three triangles at a vertex by the triangle on their rim, oriented along it, in a
surface complex closed by discs gives a complex closed by discs with the same sides, and so does the
converse replacement.

## Main results

* `exists_mergeSwap`: the swap of the two parts.
* `exists_mergeClosure`, `exists_splitClosure`: the closures.
-/

open PreAbstractSimplicialComplex TuraevViro TuraevViro.Surfaces TuraevViro.Excision Function

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The places of a few different vertices in their increasing list. -/
theorem exists_places {n m : ℕ} {v : Fin m → Fin n} (hv : Injective v) :
    ∃ (ε : Fin m → Fin n) (σ : Equiv.Perm (Fin m)), StrictMono ε ∧ ∀ i, ε (σ i) = v i := by
  classical
  have hcard : (Finset.univ.image v).card = m := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
  let ε : Fin m → Fin n := (Finset.univ.image v).orderEmbOfFin hcard
  have hmem : ∀ i, ∃ k, ε k = v i := fun i => by
    have : v i ∈ Set.range ε := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem v (Finset.mem_univ i)
    exact this
  choose σ hσ using hmem
  have hinj : Injective σ := fun i j he => hv (by rw [← hσ i, ← hσ j, he])
  exact ⟨ε, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj),
    (Finset.orderEmbOfFin _ hcard).strictMono, hσ⟩

variable {n n' : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P : Set (Fin 3 → Fin n)}
  {P' : Set (Fin 3 → Fin n')} {a b c x : Fin n} {a' b' c' : Fin n'} {φ : Fin n' → Fin n}

/-- **The swap of the three triangles and the one on their rim.** -/
theorem exists_mergeSwap
    (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P')
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x) (hφ : StrictMono φ)
    (hrange : ∀ i, i ∈ Set.range φ ↔ i ≠ x) (hφa : φ a' = a) (hφb : φ b' = b) (hφc : φ c' = c)
    (habx : ![a, b, x] ∈ P) (hbcx : ![b, c, x] ∈ P) (hcax : ![c, a, x] ∈ P)
    (habc' : ![a', b', c'] ∈ P') (habc : {a, b, c} ∉ K.faces)
    (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x})
    (hfaces : ∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces ∨ s.image φ = {a, b, c})
    (hsingle : ∀ y, {y} ∈ K.faces)
    (hkept : ∀ p q r, ({φ p, φ q, φ r} : Finset (Fin n)) ∈ K.faces →
      (![φ p, φ q, φ r] ∈ P ↔ ![p, q, r] ∈ P')) :
    ∃ (LW : PreAbstractSimplicialComplex (Fin 4)) (M : PreAbstractSimplicialComplex (Fin n))
      (KS : PreAbstractSimplicialComplex (Fin 4)) (PS : Set (Fin 3 → Fin 4))
      (KS' : PreAbstractSimplicialComplex (Fin 3)) (PS' : Set (Fin 3 → Fin 3))
      (ε : Fin 4 → Fin n) (ε' : Fin 3 → Fin n') (τ : Fin 3 → Fin 4),
      IsPartSwap KS PS KS' PS' K P K' P' LW M ε ε' id τ id φ ε := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  obtain ⟨ε, σ, hε, hσ⟩ := exists_places (v := ![a, b, c, x]) (fun i k h => by
    fin_cases i <;> fin_cases k <;>
      simp_all [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm])
  obtain ⟨ε', σ', hε', hσ'⟩ := exists_places (v := ![a', b', c']) (Injective.of_comp (f := φ) (by
    rw [comp_vecThree, hφa, hφb, hφc]
    intro i k h
    fin_cases i <;> fin_cases k <;> simp_all [h1.symm, h2.symm, h4.symm]))
  have hφσ : ∀ i, φ (ε' (σ' i)) = ε (σ (Fin.castSucc i)) := fun i => by
    rw [hσ, hσ']
    fin_cases i <;> assumption
  let τ : Fin 3 → Fin 4 := fun i => σ (Fin.castSucc (σ'.symm i))
  have hcomm : ∀ i, φ (ε' i) = ε (τ i) := fun i => by
    show _ = ε (σ (Fin.castSucc (σ'.symm i)))
    rw [← hφσ, σ'.apply_symm_apply]
  have hτ : StrictMono τ := fun i j hij => hε.lt_iff_lt.1 (by
    rw [← hcomm, ← hcomm]; exact hφ (hε' hij))
  have hmem4 : ∀ s : Finset (Fin n), s ⊆ {a, b, c, x} →
      ∃ u : Finset (Fin 4), u.image ε = s := fun s hs =>
    ⟨Finset.univ.filter fun i => ε i ∈ s, Finset.ext fun y => by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, (![a, b, c, x] : Fin 4 → Fin n) i = y := by
        have := hs hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      have hy' : ε (σ i) = y := (hσ i).trans hi
      exact ⟨σ i, hy'.symm ▸ hy, hy'⟩⟩
  have key : ∀ w : Finset (Fin 4), w.Nonempty → w ∉ modelFaces coneOrderings →
      ({0, 1, 2} : Finset (Fin 4)) ⊆ w := by decide
  have key' : ∀ w : Finset (Fin 3), w.Nonempty → w ∈ modelFaces triangleOrderings := by decide
  have e4 : ε (σ 0) = a ∧ ε (σ 1) = b ∧ ε (σ 2) = c ∧ ε (σ 3) = x := ⟨hσ 0, hσ 1, hσ 2, hσ 3⟩
  have e3 : ε' (σ' 0) = a' ∧ ε' (σ' 1) = b' ∧ ε' (σ' 2) = c' := ⟨hσ' 0, hσ' 1, hσ' 2⟩
  suffices h : ∃ LW M KS PS KS' PS', IsPartSwap KS PS KS' PS' K P K' P' LW M ε ε' id τ id φ ε by
    obtain ⟨LW, M, KS, PS, KS', PS', h⟩ := h
    exact ⟨LW, M, KS, PS, KS', PS', ε, ε', τ, h⟩
  refine exists_partSwap (σ := σ) (σ' := σ') (ε := ε) (ε' := ε') (τ := τ) (φ := φ) hP hP'
    isPartModel_cone isPartModel_triangle isModelSwap_cone hε hε' hτ hφ hcomm
    (fun i => congrArg (fun k => σ (Fin.castSucc k)) (σ'.symm_apply_apply i))
    (fun k hk => ?_) hsingle
    (fun y => (hfaces _).2 (Or.inl (by rw [Finset.image_singleton]; exact hsingle _)))
    (fun q hq => ?_) (fun w hw hwF hf => ?_) (fun q hq => ?_) (fun w hw hwF _ => hwF (key' w hw))
    (fun s hs hnot => ?_) (fun t ht hnot => ?_) fun p q r hf _ => hkept p q r hf
  · obtain ⟨i, rfl⟩ := σ.surjective k
    obtain ⟨l, rfl⟩ : ∃ l : Fin 3, Fin.castSucc l = i := by
      induction i using Fin.lastCases with
      | last => exact absurd e4.2.2.2 ((hrange _).1 hk)
      | cast l => exact ⟨l, rfl⟩
    exact ⟨σ' l, congrArg (fun k => σ (Fin.castSucc k)) (σ'.symm_apply_apply l)⟩
  · simp only [coneOrderings, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [e4.1, e4.2.1, e4.2.2.1, e4.2.2.2]
    exacts [habx, hP.rotate _ _ _ habx, hP.rotate _ _ _ (hP.rotate _ _ _ habx), hbcx,
      hP.rotate _ _ _ hbcx, hP.rotate _ _ _ (hP.rotate _ _ _ hbcx), hcax,
      hP.rotate _ _ _ hcax, hP.rotate _ _ _ (hP.rotate _ _ _ hcax)]
  · refine habc ((K.isRelLowerSet_faces hf).2 ?_ (Finset.insert_nonempty _ _))
    simpa [e4.1, e4.2.1, e4.2.2.1] using Finset.image_subset_image (f := ε ∘ σ) (key w hw hwF)
  · simp only [triangleOrderings, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [e3.1, e3.2.1, e3.2.2]
    exacts [habc', hP'.rotate _ _ _ habc', hP'.rotate _ _ _ (hP'.rotate _ _ _ habc')]
  · refine hmem4 s (hstar s hs (by_contra fun hx => ?_))
    refine hnot (Finset.univ.filter fun i => φ i ∈ s) ?_ ?_
    · refine (hfaces _).2 (Or.inl ?_)
      convert hs using 1
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => ?_⟩
      obtain ⟨i, rfl⟩ := (hrange y).2 fun e => hx (e ▸ hy)
      exact ⟨i, hy, rfl⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => ?_⟩
      obtain ⟨i, rfl⟩ := (hrange y).2 fun e => hx (e ▸ hy)
      exact ⟨i, hy, rfl⟩
  · have he := ((hfaces t).1 ht).resolve_left hnot
    refine ⟨Finset.univ, Finset.image_injective hφ.injective ?_⟩
    rw [he, Finset.image_image]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, comp_apply, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun hy => ?_⟩
    · obtain ⟨l, rfl⟩ := σ'.surjective i
      rw [hσ'] at hi
      fin_cases l
      exacts [Or.inl (hi.symm.trans hφa), Or.inr (Or.inl (hi.symm.trans hφb)),
        Or.inr (Or.inr (hi.symm.trans hφc))]
    · rcases hy with rfl | rfl | rfl
      exacts [⟨σ' 0, by rw [e3.1, hφa]⟩, ⟨σ' 1, by rw [e3.2.1, hφb]⟩, ⟨σ' 2, by rw [e3.2.2, hφc]⟩]

/-- **The closure after a merge.** -/
theorem exists_mergeClosure {ι : Type} {v : ι → Fin n} {v' : ι → Fin n'}
    (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P') (S : DiscClosure K P v)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x) (hφ : StrictMono φ)
    (hrange : ∀ i, i ∈ Set.range φ ↔ i ≠ x) (hφa : φ a' = a) (hφb : φ b' = b) (hφc : φ c' = c)
    (habx : ![a, b, x] ∈ P) (hbcx : ![b, c, x] ∈ P) (hcax : ![c, a, x] ∈ P)
    (habc' : ![a', b', c'] ∈ P') (habc : {a, b, c} ∉ K.faces)
    (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x})
    (hfaces : ∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces ∨ s.image φ = {a, b, c})
    (hsingle : ∀ y, {y} ∈ K.faces) (hv : ∀ j, φ (v' j) = v j)
    (hkept : ∀ p q r, ({φ p, φ q, φ r} : Finset (Fin n)) ∈ K.faces →
      (![φ p, φ q, φ r] ∈ P ↔ ![p, q, r] ∈ P')) :
    ∃ S' : DiscClosure K' P' v', ∀ j,
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun y => (y.1.1, y.1.2)) =
        (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map fun y => (φ y.1.1, φ y.1.2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := exists_mergeSwap hP hP' hne hφ hrange hφa hφb hφc habx
    hbcx hcax habc' habc hstar hfaces hsingle hkept
  exact h.exists_discClosure S v' hv

/-- **The closure after a split.**  The merge read backwards. -/
theorem exists_splitClosure {ι : Type} {v : ι → Fin n} {v' : ι → Fin n'}
    (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P') (S' : DiscClosure K' P' v')
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x) (hφ : StrictMono φ)
    (hrange : ∀ i, i ∈ Set.range φ ↔ i ≠ x) (hφa : φ a' = a) (hφb : φ b' = b) (hφc : φ c' = c)
    (habx : ![a, b, x] ∈ P) (hbcx : ![b, c, x] ∈ P) (hcax : ![c, a, x] ∈ P)
    (habc' : ![a', b', c'] ∈ P') (habc : {a, b, c} ∉ K.faces)
    (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x})
    (hfaces : ∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces ∨ s.image φ = {a, b, c})
    (hsingle : ∀ y, {y} ∈ K.faces) (hv : ∀ j, φ (v' j) = v j)
    (hkept : ∀ p q r, ({φ p, φ q, φ r} : Finset (Fin n)) ∈ K.faces →
      (![φ p, φ q, φ r] ∈ P ↔ ![p, q, r] ∈ P')) :
    ∃ S : DiscClosure K P v, ∀ j,
      (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map (fun y => (φ y.1.1, φ y.1.2)) =
        (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map fun y => (y.1.1, y.1.2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := exists_mergeSwap hP hP' hne hφ hrange hφa hφb hφc habx
    hbcx hcax habc' habc hstar hfaces hsingle hkept
  exact h.symm.exists_discClosure S' v fun j => (hv j).symm

end ShortProofs.TuraevViroExtended
