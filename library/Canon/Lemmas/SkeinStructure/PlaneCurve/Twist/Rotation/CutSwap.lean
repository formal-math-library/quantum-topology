/-
The rotation of a subspace killed by the top coefficient.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Levels
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Subquot

/-!
# Rotation of cuts

An ideal `I` of colength `l` with an invariant `x I ⊆ J ⊆ I` killed by the top coefficient,
`dim J / x I = k`, is the same as an ideal `I'` of colength `l - k` with an invariant
`x I' ⊆ I ⊆ I'`, through `J = x I'`.  The blocks on `J / x I` are those on `I' / I` and the
blocks on `I / J` are those on `I / x I'`.

## Main definitions

* `SkeinStructure.PlaneCurve.IsLowerCut`, `SkeinStructure.PlaneCurve.IsUpperCut`: the two sides.

## Main results

* `SkeinStructure.PlaneCurve.IsLowerCut.rotate`, `SkeinStructure.PlaneCurve.IsUpperCut.rotate`.
* `SkeinStructure.PlaneCurve.IsLowerCut.le_colength`.
-/

open Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {A : Type*} [CommMonoid A] {f : Polynomial (PowerSeries ℂ)}

/-- An ideal of colength `l` with a subspace of dimension `k` modulo the multiples of `x`, killed
by the top coefficient, of given blocks below and above. -/
def IsLowerCut (f : Polynomial (PowerSeries ℂ)) (g g' : ℕ → A) (x y : A) (k l : ℕ)
    (W J : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)) : Prop :=
  W ∈ idealSubspaces f l ∧ W.map (mulX (l + 1) f.natDegree) ≤ J ∧ J ≤ W ∧
    J ≤ J.comap (mulY f (l + 1) f.natDegree) ∧
    J ≤ LinearMap.ker (topCoeff (l + 1) f.natDegree) ∧
    finrank ℂ J + f.natDegree = finrank ℂ W + k ∧
    subquotProd g (mulY f (l + 1) f.natDegree) (W.map (mulX (l + 1) f.natDegree)) J = x ∧
    subquotProd g' (mulY f (l + 1) f.natDegree) J W = y

/-- An ideal of colength `j` with a subspace of codimension `k` above the multiples of `x`, of
given blocks above and below. -/
def IsUpperCut (f : Polynomial (PowerSeries ℂ)) (g g' : ℕ → A) (x y : A) (k j : ℕ)
    (W T : Submodule ℂ (Fin (j + 1) × Fin f.natDegree → ℂ)) : Prop :=
  W ∈ idealSubspaces f j ∧ W.map (mulX (j + 1) f.natDegree) ≤ T ∧ T ≤ W ∧
    T ≤ T.comap (mulY f (j + 1) f.natDegree) ∧
    finrank ℂ T + k = finrank ℂ W ∧
    subquotProd g (mulY f (j + 1) f.natDegree) T W = x ∧
    subquotProd g' (mulY f (j + 1) f.natDegree) (W.map (mulX (j + 1) f.natDegree)) T = y

/-- A map loses exactly its kernel on a subspace that contains it. -/
theorem finrank_map_add_finrank_ker {V V' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V] (φ : V →ₗ[ℂ] V')
    {M : Submodule ℂ V} (h : LinearMap.ker φ ≤ M) :
    finrank ℂ (M.map φ) + finrank ℂ (LinearMap.ker φ) = finrank ℂ M := by
  have h₁ := (φ.domRestrict M).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h₁

/-- The kernel of `x` on the window of an ideal of colength `l` has dimension `n`. -/
theorem finrank_ker_mulX_of_mem (hf : f.Monic) {l : ℕ}
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l) :
    finrank ℂ (LinearMap.ker (mulX (l + 1) f.natDegree)) = f.natDegree := by
  have h₁ := finrank_map_add_finrank_ker (mulX (l + 1) f.natDegree) (ker_mulX_le hW.1 hW.2.2)
  have h₂ := finrank_map_mulX_add hf hW
  omega

/-- What vanishes below `x ^ (j + 1)` is `x` times what vanishes below `x ^ j`. -/
theorem ker_restrictLevel_succ_le {L j n : ℕ} (h : j + 1 ≤ L) :
    LinearMap.ker (restrictLevel n h) ≤
      (LinearMap.ker (restrictLevel n (show j ≤ L by omega))).map (mulX L n) := by
  intro v hv
  have hv' : ∀ (q : Fin L) (p : Fin n), (q : ℕ) ≤ j → v (q, p) = 0 := fun q p hq =>
    congrFun hv (⟨q, by omega⟩, p)
  refine ⟨fun q => if hq : (q.1 : ℕ) + 1 < L then v (⟨q.1 + 1, hq⟩, q.2) else 0, ?_,
    funext fun p => ?_⟩
  · refine funext fun q => ?_
    have := q.1.isLt
    rw [restrictLevel_apply, dif_pos (show ((Fin.castLE _ q.1 : Fin L) : ℕ) + 1 < L by
      simp only [Fin.val_castLE]; omega)]
    exact hv' _ _ (by simp only [Fin.val_castLE]; omega)
  · rw [mulX, LinearMap.pi_apply]
    have := p.1.isLt
    split_ifs with hp
    · rw [LinearMap.proj_apply, dif_pos (by simp only; omega)]
      exact congrArg (fun q => v (q, p.2)) (Fin.ext (by simp only; omega))
    · exact (hv' p.1 p.2 (by omega)).symm

variable {g g' : ℕ → A} {x y : A} {k l : ℕ}

section Lower

variable {W J : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}

/-- The preimage of a lower cut under `x` is an invariant subspace containing the ideal, of
dimension `k` more. -/
theorem IsLowerCut.comap_mulX (hf : f.Monic) (h : IsLowerCut f g g' x y k l W J) :
    W ≤ J.comap (mulX (l + 1) f.natDegree) ∧
      (J.comap (mulX (l + 1) f.natDegree)).map (mulX (l + 1) f.natDegree) = J ∧
      J.comap (mulX (l + 1) f.natDegree) ≤
        (J.comap (mulX (l + 1) f.natDegree)).comap (mulX (l + 1) f.natDegree) ∧
      J.comap (mulX (l + 1) f.natDegree) ≤
        (J.comap (mulX (l + 1) f.natDegree)).comap (mulY f (l + 1) f.natDegree) ∧
      finrank ℂ (J.comap (mulX (l + 1) f.natDegree)) = finrank ℂ W + k := by
  obtain ⟨hW, hWJ, hJW, hJy, hJ0, hdim, -⟩ := h
  have hmap := Submodule.map_comap_eq_self (le_range_mulX_of_le_ker_topCoeff hJy hJ0)
  refine ⟨Submodule.map_le_iff_le_comap.1 hWJ, hmap, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · exact hWJ ⟨_, hJW hv, rfl⟩
  · show mulX (l + 1) f.natDegree (mulY f (l + 1) f.natDegree v) ∈ J
    rw [← mulY_mulX hf]
    exact hJy hv
  · have := finrank_map_add_finrank_ker (mulX (l + 1) f.natDegree) (LinearMap.ker_le_comap _ :
      LinearMap.ker (mulX (l + 1) f.natDegree) ≤ J.comap (mulX (l + 1) f.natDegree))
    rw [hmap, finrank_ker_mulX_of_mem hf hW] at this
    omega

/-- A lower cut has dimension at most the colength. -/
theorem IsLowerCut.le_colength (hf : f.Monic) (h : IsLowerCut f g g' x y k l W J) : k ≤ l := by
  obtain ⟨-, -, -, -, hdim⟩ := h.comap_mulX hf
  have h₁ := Submodule.finrank_le (J.comap (mulX (l + 1) f.natDegree))
  have h₂ := h.1.2.2
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₁
  omega

variable {j : ℕ} (hjl : j + 1 ≤ l + 1)

/-- The rotation of a lower cut is an upper cut, and determines it. -/
theorem IsLowerCut.rotate (hf : f.Monic) (hj : j + k = l) (h : IsLowerCut f g g' x y k l W J) :
    IsUpperCut f g g' x y k j
        ((J.comap (mulX (l + 1) f.natDegree)).map (restrictLevel f.natDegree hjl))
        (W.map (restrictLevel f.natDegree hjl)) ∧
      (W.map (restrictLevel f.natDegree hjl)).comap (restrictLevel f.natDegree hjl) = W ∧
      (((J.comap (mulX (l + 1) f.natDegree)).map (restrictLevel f.natDegree hjl)).comap
        (restrictLevel f.natDegree hjl)).map (mulX (l + 1) f.natDegree) = J := by
  obtain ⟨hWM, hmap, hMx, hMy, hMdim⟩ := h.comap_mulX hf
  obtain ⟨hW, hWJ, hJW, hJy, hJ0, hdim, hx, hy⟩ := h
  set X := mulX (l + 1) f.natDegree
  set M := J.comap X
  set π := restrictLevel f.natDegree hjl
  have hMcol : finrank ℂ M + j = (l + 1) * f.natDegree := by
    have := hW.2.2
    omega
  have hkM : LinearMap.ker π ≤ M := ker_restrictLevel_le hf hjl hMx hMy hMcol (Nat.le_succ j)
  have hkJ : LinearMap.ker π ≤ J := (ker_restrictLevel_succ_le hjl).trans <| by
    rw [← hmap]
    exact Submodule.map_mono (ker_restrictLevel_le hf _ hMx hMy hMcol le_rfl)
  have hkW : LinearMap.ker π ≤ W := hkJ.trans hJW
  have hcM : (M.map π).comap π = M := by rw [Submodule.comap_map_eq, sup_eq_left.2 hkM]
  have hcW : (W.map π).comap π = W := by rw [Submodule.comap_map_eq, sup_eq_left.2 hkW]
  have hπY : ∀ v, π (mulY f (l + 1) f.natDegree v) = mulY f (j + 1) f.natDegree (π v) :=
    restrictLevel_mulY hf hjl
  have hπX : ∀ v, π (X v) = mulX (j + 1) f.natDegree (π v) := restrictLevel_mulX hjl
  have hXW : (M.map π).map (mulX (j + 1) f.natDegree) = J.map π := by
    conv_rhs => rw [← hmap, ← Submodule.map_comp, show π ∘ₗ X =
      mulX (j + 1) f.natDegree ∘ₗ π from LinearMap.ext hπX, Submodule.map_comp]
  have hdM := finrank_comap_restrictLevel hjl (M.map π)
  have hdW := finrank_comap_restrictLevel hjl (W.map π)
  rw [hcM] at hdM
  rw [hcW] at hdW
  refine ⟨⟨⟨?_, ?_, by omega⟩, ?_, Submodule.map_mono hWM, ?_, by omega, ?_, ?_⟩, hcW,
    by rw [hcM, hmap]⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨X v, hMx hv, hπX v⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hMy hv, hπY v⟩
  · rw [hXW]
    exact Submodule.map_mono hJW
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hW.2.1 hv, hπY v⟩
  · rw [subquotProd_map g π hMy hW.2.1 hWM (fun v _ => hπY v) (inf_le_right.trans hkW), ← hx,
      ← subquotProd_map g X hMy hW.2.1 hWM (fun v _ => (mulY_mulX hf v).symm)
        (inf_le_right.trans (ker_mulX_le hW.1 hW.2.2)), hmap]
  · rw [hXW, subquotProd_map g' π hW.2.1 hJy hJW (fun v _ => hπY v) (inf_le_right.trans hkJ), hy]

end Lower

/-- The rotation of an upper cut is a lower cut, and determines it. -/
theorem IsUpperCut.rotate {j : ℕ} (hjl : j + 1 ≤ l + 1) (hf : f.Monic) (hj : j + k = l)
    {W T : Submodule ℂ (Fin (j + 1) × Fin f.natDegree → ℂ)}
    (h : IsUpperCut f g g' x y k j W T) :
    IsLowerCut f g g' x y k l (T.comap (restrictLevel f.natDegree hjl))
        ((W.comap (restrictLevel f.natDegree hjl)).map (mulX (l + 1) f.natDegree)) ∧
      (((W.comap (restrictLevel f.natDegree hjl)).map (mulX (l + 1) f.natDegree)).comap
        (mulX (l + 1) f.natDegree)).map (restrictLevel f.natDegree hjl) = W ∧
      (T.comap (restrictLevel f.natDegree hjl)).map (restrictLevel f.natDegree hjl) = T := by
  obtain ⟨hW, hWT, hTW, hTy, hdim, hx, hy⟩ := h
  set X := mulX (l + 1) f.natDegree
  set π := restrictLevel f.natDegree hjl
  have hπY : ∀ v, π (mulY f (l + 1) f.natDegree v) = mulY f (j + 1) f.natDegree (π v) :=
    restrictLevel_mulY hf hjl
  have hπX : ∀ v, π (X v) = mulX (j + 1) f.natDegree (π v) := restrictLevel_mulX hjl
  have hsurj : Function.Surjective π := restrictLevel_surjective hjl
  have hdM : finrank ℂ (W.comap π) + (j + 1) * f.natDegree = _ :=
    finrank_comap_restrictLevel hjl W
  have hdT : finrank ℂ (T.comap π) + (j + 1) * f.natDegree = _ :=
    finrank_comap_restrictLevel hjl T
  have hWcol := hW.2.2
  have hI : T.comap π ∈ idealSubspaces f l := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, by omega⟩
    · show π (X v) ∈ T
      rw [hπX]
      exact hWT ⟨_, hTW hv, rfl⟩
    · show π _ ∈ T
      rw [hπY]
      exact hTy hv
  have hle : T.comap π ≤ W.comap π := Submodule.comap_mono hTW
  have hMy : W.comap π ≤ (W.comap π).comap (mulY f (l + 1) f.natDegree) := fun v hv => by
    show π _ ∈ W
    rw [hπY]
    exact hW.2.1 hv
  have hkX : LinearMap.ker X ≤ T.comap π := ker_mulX_le hI.1 hI.2.2
  have hJW : (W.comap π).map X ≤ T.comap π := by
    rintro _ ⟨v, hv, rfl⟩
    show π (X v) ∈ T
    rw [hπX]
    exact hWT ⟨_, hv, rfl⟩
  have hJy : (W.comap π).map X ≤ ((W.comap π).map X).comap (mulY f (l + 1) f.natDegree) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hMy hv, (mulY_mulX hf v).symm⟩
  have hdJ := finrank_map_add_finrank_ker X (hkX.trans hle)
  rw [finrank_ker_mulX_of_mem hf hI] at hdJ
  have hπJ : ((W.comap π).map X).map π = W.map (mulX (j + 1) f.natDegree) := by
    rw [← Submodule.map_comp, show π ∘ₗ X = mulX (j + 1) f.natDegree ∘ₗ π from
      LinearMap.ext hπX, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hsurj]
  have hkJ : LinearMap.ker π ≤ (W.comap π).map X := (ker_restrictLevel_succ_le hjl).trans <|
    Submodule.map_mono <| ker_restrictLevel_le hf _ (fun v hv => by
      show π (X v) ∈ W
      rw [hπX]
      exact hW.1 hv) hMy (m := j) (by omega) le_rfl
  refine ⟨⟨hI, Submodule.map_mono hle, hJW, hJy, ?_, by omega, ?_, ?_⟩, ?_,
    Submodule.map_comap_eq_of_surjective hsurj T⟩
  · rintro _ ⟨v, -, rfl⟩
    exact topCoeff_mulX v
  · rw [subquotProd_map g X hMy hI.2.1 hle (fun v _ => (mulY_mulX hf v).symm)
      (inf_le_right.trans hkX), ← hx,
      ← subquotProd_map g π hMy hI.2.1 hle (fun v _ => hπY v)
        (inf_le_right.trans (LinearMap.ker_le_comap π)),
      Submodule.map_comap_eq_of_surjective hsurj, Submodule.map_comap_eq_of_surjective hsurj]
  · rw [← hy, ← subquotProd_map g' π hI.2.1 hJy hJW (fun v _ => hπY v)
      (inf_le_right.trans hkJ), hπJ, Submodule.map_comap_eq_of_surjective hsurj]
  · rw [Submodule.comap_map_eq, sup_eq_left.2 (hkX.trans hle),
      Submodule.map_comap_eq_of_surjective hsurj]

end SkeinStructure.PlaneCurve

end
