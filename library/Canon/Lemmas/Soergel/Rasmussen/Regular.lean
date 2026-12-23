/-
The page-two equivalence of the filtered complexes under the quotient by a regular sequence of
the operators of the last variables.
-/
import Canon.Lemmas.Soergel.Rasmussen.PageCriterion
import Canon.Lemmas.Soergel.Rasmussen.QuotLast
import Canon.Lemmas.Soergel.Rasmussen.Reindex

/-!
# The filtered complexes of a quotient by a regular sequence

Let `P` be a balanced complex of graded bimodules over the polynomial ring in `n + m` variables
and `Q` a balanced complex over the polynomial ring in the first `n` variables that is the
quotient of `P` by the images of the operators `x ↦ x_s x - x x_s` of the last `m` variables.
If these operators form a regular sequence on `P`, the filtered complexes of Rasmussen of `P`
and of `Q` are joined by maps of filtered complexes that are isomorphisms on the second page
(`Soergel.BimoduleComplex.e2Equiv_rasBFC_of_regular`).

The proof is the induction on `m` of `tripleHomology_equiv_of_regular`: the chain map onto the
quotient by the last variable commutes with the exterior multiplication by the operators `π_i`
and with the signed differential and is bijective on Hochschild homology, so it is an
isomorphism on the second page by the criterion `ChainHom.e2Equiv_rasBFC`.
-/

noncomputable section

open KhovanovRozansky.Rasmussen

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- **Quotient by a regular sequence, for the filtered complexes.** Let `Q` be the quotient of
`P` by the images of the operators `x ↦ x_s x - x x_s` of the last `m` variables, each of them
injective modulo the images of the later ones.  Then the filtered complexes of `P` and `Q`, both
balanced, are isomorphic from the second page on, through a zigzag of maps of filtered
complexes. -/
theorem e2Equiv_rasBFC_of_regular {m : ℕ} (P : BimoduleComplex k (n + m))
    (Q : BimoduleComplex k n) (q : P.carrier →ₗ[k] Q.carrier) (hq : Function.Surjective q)
    (hker : LinearMap.ker q = ⨆ s : Fin m, LinearMap.range (P.theta (Fin.natAdd n s)))
    (hxl : ∀ i x, q (P.xl (Fin.castAdd m i) x) = Q.xl i (q x))
    (hxr : ∀ i x, q (P.xr (Fin.castAdd m i) x) = Q.xr i (q x))
    (hd : ∀ x, q (P.d x) = Q.d (q x))
    (hpiece : ∀ a b, (P.piece a b).map q = Q.piece a b)
    (hreg : ∀ (j : Fin m) (g : P.carrier),
      P.theta (Fin.natAdd n j) g ∈
        (⨆ s ∈ Finset.Ioi j, LinearMap.range (P.theta (Fin.natAdd n s))) →
      g ∈ ⨆ s ∈ Finset.Ioi j, LinearMap.range (P.theta (Fin.natAdd n s)))
    (N : ℕ) (hP : P.IsBalanced N) (hQ : Q.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv (P.rasBFC N hP t₀ u₀ q₀) (Q.rasBFC N hQ t₀ u₀ q₀) := by
  induction m with
  | zero =>
    have hinj : Function.Injective q := by
      rw [← LinearMap.ker_eq_bot, hker]
      simp
    exact e2Equiv_rasBFC_of_linearEquiv (P := P) (LinearEquiv.ofBijective q ⟨hinj, hq⟩)
      (fun i x => hxl i x) (fun i x => hxr i x) hd hpiece N hP hQ t₀ u₀ q₀
  | succ m ih =>
    have hIoi : Finset.Ioi (Fin.last m) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun s hs =>
        absurd (Finset.mem_Ioi.mp hs) (not_lt.mpr (Fin.le_last s))
    have hinj : Function.Injective (P.theta (Fin.last (n + m))) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      have h1 := hreg (Fin.last m) g (by
        rw [show P.theta (Fin.natAdd n (Fin.last m)) g = 0 from hg]
        exact zero_mem _)
      rw [hIoi] at h1
      simpa using h1
    have hiso : P.quotLastHom.IsTripleIso := P.quotLastHom.isTripleIso_of_bijective 1
      (fun f => by
        rw [Units.val_one, one_smul]
        rfl)
      (fun i p b _ _ _ hi hp hb => P.quotLastHom_bijective hinj i p b hi hp hb)
    have h₁ := P.quotLastHom.e2Equiv_rasBFC N hP hP.quotLast (P.quotLastHom_dMinus N)
      P.quotLastHom_vertSigned hiso t₀ u₀ q₀
    rw [show t₀ + 0 + 0 = t₀ by ring, show u₀ + 0 - 2 * (N : ℤ) * 0 = u₀ by ring,
      show q₀ + 2 * 0 = q₀ by ring] at h₁
    have hle : P.lastRange ≤ LinearMap.ker q := by
      rw [hker]
      exact le_iSup (fun s => LinearMap.range (P.theta (Fin.natAdd n s))) (Fin.last m)
    have hmk : ∀ x, P.quotLastLift q hle (P.quotLastMk x) = q x := P.quotLastLift_mk q hle
    have hmapR : ∀ s : Fin m,
        (LinearMap.range (P.theta (Fin.natAdd n s.castSucc))).map P.quotLastMk =
          LinearMap.range (P.quotLast.theta (Fin.natAdd n s)) :=
      fun s => P.map_quotLastMk_range_theta_castSucc (Fin.natAdd n s)
    have hmapL : (LinearMap.range (P.theta (Fin.natAdd n (Fin.last m)))).map P.quotLastMk = ⊥ :=
      P.map_quotLastMk_range_theta_last
    refine h₁.trans (ih P.quotLast (P.quotLastLift q hle) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hP.quotLast)
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨P.quotLastMk x, hmk x⟩
    · rw [ker_quotLastLift, hker, Submodule.map_iSup]
      refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => ?_)
      · refine Fin.lastCases ?_ (fun s' => ?_) s
        · exact hmapL.le.trans bot_le
        · exact (hmapR s').le.trans
            (le_iSup (fun s => LinearMap.range (P.quotLast.theta (Fin.natAdd n s))) s')
      · exact (hmapR s).ge.trans (le_iSup
          (fun s => (LinearMap.range (P.theta (Fin.natAdd n s))).map P.quotLastMk) s.castSucc)
    · intro t z
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      rw [← P.quotLastMk_xl (Fin.castAdd m t) x, hmk, hmk]
      exact hxl t x
    · intro t z
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      rw [← P.quotLastMk_xr (Fin.castAdd m t) x, hmk, hmk]
      exact hxr t x
    · intro z
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      rw [← P.quotLastMk_d, hmk, hmk]
      exact hd x
    · intro a b
      rw [quotLast_piece, ← Submodule.map_comp]
      rw [quotLastLift_comp_mk]
      exact hpiece a b
    · intro j z hz
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      have hmap : (⨆ s ∈ Finset.Ioi j.castSucc,
          LinearMap.range (P.theta (Fin.natAdd n s))).map P.quotLastMk =
          ⨆ s ∈ Finset.Ioi j, LinearMap.range (P.quotLast.theta (Fin.natAdd n s)) := by
        simp only [Submodule.map_iSup]
        refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_)
        · revert hs
          refine Fin.lastCases ?_ (fun s' => ?_) s
          · intro _
            exact hmapL.le.trans bot_le
          · intro hs
            have hs' : s' ∈ Finset.Ioi j :=
              Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_Ioi.mp hs))
            exact (hmapR s').le.trans (le_iSup₂
              (f := fun s (_ : s ∈ Finset.Ioi j) =>
                LinearMap.range (P.quotLast.theta (Fin.natAdd n s))) s' hs')
        · have hs' : s.castSucc ∈ Finset.Ioi j.castSucc :=
            Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hs))
          exact (hmapR s).ge.trans (le_iSup₂
            (f := fun s (_ : s ∈ Finset.Ioi j.castSucc) =>
              (LinearMap.range (P.theta (Fin.natAdd n s))).map P.quotLastMk) s.castSucc hs')
      have hge : LinearMap.ker P.quotLastMk ≤ ⨆ s ∈ Finset.Ioi j.castSucc,
          LinearMap.range (P.theta (Fin.natAdd n s)) := by
        rw [ker_quotLastMk]
        exact le_iSup₂ (f := fun s (_ : s ∈ Finset.Ioi j.castSucc) =>
          LinearMap.range (P.theta (Fin.natAdd n s))) (Fin.last m)
          (Finset.mem_Ioi.mpr (Fin.castSucc_lt_last j))
      have hiff : ∀ x : P.carrier,
          P.quotLastMk x ∈ (⨆ s ∈ Finset.Ioi j,
            LinearMap.range (P.quotLast.theta (Fin.natAdd n s))) ↔
          x ∈ ⨆ s ∈ Finset.Ioi j.castSucc, LinearMap.range (P.theta (Fin.natAdd n s)) := by
        intro x
        rw [← hmap, ← Submodule.mem_comap, Submodule.comap_map_eq, sup_eq_left.mpr hge]
      rw [hiff]
      refine hreg j.castSucc x ?_
      rw [← hiff]
      have h1 : P.quotLastMk (P.theta (Fin.natAdd n j.castSucc) x) =
          P.quotLast.theta (Fin.natAdd n j) (P.quotLastMk x) :=
        P.quotLastMk_theta (Fin.natAdd n j) x
      rw [h1]
      exact hz

end BimoduleComplex

end Soergel
