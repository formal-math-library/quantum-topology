import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.Comparison
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.RowFamilies

/-!
# The comparison at rows of discs

The comparison of two cocones on the surface of a gluing pattern commutes with the motions of rows
of discs in the front disc, and so with splitting and with forgetting there: splitting is
comparable at the standard families by definition, and the law of the associator moves the split
disc one place to the right.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.comparable_transport_of_rows`
* `Canon.GluingPattern.comparableFuse_rowDiscs`, `Canon.GluingPattern.comparable_unitAt_rowDiscs`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

open DiscCocone (comparablePaths ComparableRelabel ComparableFuse Comparable)
open ModuleCocone (standard)

universe w v u uE

variable {n : ℕ} {P : GluingPattern n} {k : Type w} [CommRing k] {A : Type u} [Category.{v} A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {σ σ' : DiscCocone k A E P.orientation}
  {η : σ.oneDisc P.frontDisc ⟶ σ'.oneDisc P.frontDisc} {q r s : ℕ}

/-- Motions of rows are comparable. -/
theorem comparable_transport_of_rows {e e' : DiscEmbeddings P.orientation r} (p : Path e e')
    (c : unitInterval → DiscConfiguration r 1) (hp : ∀ t, p t = P.rowDiscs (c t))
    (hc : Continuous fun t => (c t).centre) (hrow : ∀ t, (c t).IsRow) (X : Fin r → A) :
    Comparable (comparison η) (σ.value.transport p X) (σ'.value.transport p X) := by
  obtain ⟨h, e⟩ := map_shadow_of_rows p c hp hc hrow
  exact (DiscCocone.comparablePaths_iff p).1
    (comparablePaths_of_straight _ h ((map_pathHom _ p).trans e)) X

/-- Motions of small discs in the discs of a row are comparable. -/
theorem comparable_transportMotion_rowDiscs {c : DiscConfiguration r 1} (hc : c.IsRow)
    (m : DiscMotion s r) (hm : ∀ t, (m.config t).IsRow) {x y : DiscEmbeddings P.orientation s}
    (hx : (m.config 0).precomp (P.rowDiscs c) = x) (hy : (m.config 1).precomp (P.rowDiscs c) = y)
    (X : Fin s → A) :
    Comparable (comparison η) (σ.value.transportMotion m (P.rowDiscs c) hx hy X)
      (σ'.value.transportMotion m (P.rowDiscs c) hx hy X) := by
  refine comparable_transport_of_rows _ (fun t => c.comp (m.config t))
    (fun t => (DiscConfiguration.comp_precomp _ _ _).symm) (continuous_pi fun j => ?_)
    (fun t => hc.comp (hm t)) X
  have := (continuous_apply j).comp m.continuous_centre
  simp only [DiscConfiguration.comp, Function.comp_def, m.target_eq] at this ⊢
  fun_prop

/-- Splitting is comparable at all rows of one order if it is at one. -/
theorem comparableFuse_of_isSortedBy {c c' : DiscConfiguration (r + 1) 1}
    {ν : Equiv.Perm (Fin (r + 1))} (hc : c.IsRow) (hc' : c'.IsRow) (hν : c.IsSortedBy ν)
    (hν' : c'.IsSortedBy ν) (h : ComparableFuse (comparison η) (P.rowDiscs c)) :
    ComparableFuse (comparison η) (P.rowDiscs c') := fun X => by
  let M := DiscMotion.lineMap hc hc' hν hν'
  let p : Path (P.rowDiscs c) (P.rowDiscs c') :=
    M.path P.frontDisc (DiscMotion.lineMap_zero hc hc' hν hν' _)
      (DiscMotion.lineMap_one hc hc' hν hν' _)
  refine Comparable.transfer (DiscValue.isIsotopyNatural_fuseAt σ.fuse X)
    (DiscValue.isIsotopyNatural_fuseAt σ'.fuse X) p (h X) ?_ ?_
  · refine comparable_transport_of_rows _ (fun t => (M.config t).comp (DiscConfiguration.pair r))
      (fun t => (DiscConfiguration.comp_precomp _ _ _).symm) (continuous_pi fun j => ?_)
      (fun t => (DiscMotion.isRow_lineMap hc hc' hν hν' t).comp
        (DiscConfiguration.isRow_pair r)) X
    have h₁ := (continuous_apply ((DiscConfiguration.pair r).target j)).comp M.continuous_centre
    have h₂ := (continuous_apply ((DiscConfiguration.pair r).target j)).comp M.continuous_scale
    simp only [DiscConfiguration.comp, Function.comp_def] at h₁ h₂ ⊢
    fun_prop
  · exact comparable_transport_of_rows _ M.config (fun _ => rfl) M.continuous_centre
      (DiscMotion.isRow_lineMap hc hc' hν hν') _

variable (P) in
/-- The standard families are rows in their order. -/
theorem exists_rowDiscs_eq_standard : ∀ r : ℕ, ∃ c : DiscConfiguration (r + 1) 1,
    c.IsRow ∧ c.IsSortedBy 1 ∧ P.rowDiscs c = (standard P.frontDisc (r + 1)).as
  | 0 => ⟨DiscConfiguration.rowOf 1, DiscConfiguration.isRow_rowOf 1,
      DiscConfiguration.isSortedBy_rowOf 1,
      DiscEmbeddings.ext fun i z => congrArg P.frontDisc.1
        (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by
          simp [DiscConfiguration.toFun, DiscConfiguration.rowOf])))⟩
  | r + 1 => by
    obtain ⟨c, hc, -, e⟩ := exists_rowDiscs_eq_standard r
    obtain ⟨ν, hν⟩ := (hc.comp (DiscConfiguration.isRow_pair r)).exists_isSortedBy
    have e' : P.rowDiscs (c.comp (DiscConfiguration.pair r)) =
        (standard P.frontDisc (r + 2)).as :=
      (DiscConfiguration.comp_precomp _ _ _).trans (congrArg _ e)
    obtain rfl : ν = 1 := by
      rw [← order_shadow_rowDiscs (P := P) hν, e', order_shadow_standard]
    exact ⟨_, hc.comp (DiscConfiguration.isRow_pair r), hν, e'⟩

/-- Splitting is comparable at the standard families. -/
theorem comparableFuse_standard (r : ℕ) :
    ComparableFuse (comparison η) (standard P.frontDisc (r + 1)).as := fun X => by
  have h := congr_app (DiscCocone.standardExtension_fuse (η := η) r) X
  show _ ≫ (comparison η (r + 1) (standard P.frontDisc (r + 1))).app _ =
    (comparison η (r + 2) (standard P.frontDisc (r + 2))).app X ≫ _
  rw [comparison_standard, comparison_standard]
  exact h

theorem comparableFuse_relabel_rowDiscs {c : DiscConfiguration (r + 1) 1}
    (h : ComparableFuse (comparison η) (P.rowDiscs c)) (τ : Equiv.Perm (Fin r)) :
    ComparableFuse (comparison η)
      (P.rowDiscs (c.comp (DiscConfiguration.relabel (fixFirst τ)))) := by
  rw [rowDiscs, DiscConfiguration.comp_precomp]
  exact h.relabel (comparableRelabel_comparison η _ _) (comparableRelabel_comparison η _ _)

/-- Splitting is comparable at rows. -/
theorem comparableFuse_rowDiscs {r : ℕ} {c : DiscConfiguration (r + 1) 1} (hc : c.IsRow) :
    ComparableFuse (comparison η) (P.rowDiscs c) := by
  suffices ∀ (j r : ℕ) (c : DiscConfiguration (r + 1) 1) (ν : Equiv.Perm (Fin (r + 1))),
      c.IsRow → c.IsSortedBy ν → (ν.symm 0 : ℕ) = j →
      ComparableFuse (comparison η) (P.rowDiscs c) by
    obtain ⟨ν, hν⟩ := hc.exists_isSortedBy
    exact this _ r c ν hc hν rfl
  intro j
  induction j with
  | zero =>
    intro r c ν hc hν hj
    obtain ⟨c₀, hc₀, h₀, e⟩ := P.exists_rowDiscs_eq_standard r
    obtain ⟨τ, hτ⟩ := exists_fixFirst_eq (π := ν⁻¹)
      (show ν.symm 0 = 0 from Fin.ext hj)
    refine comparableFuse_of_isSortedBy (hc₀.comp (DiscConfiguration.isRow_relabel _)) hc
      (h₀.relabel (fixFirst τ)) (by rw [hτ, inv_inv, mul_one]; exact hν)
      (comparableFuse_relabel_rowDiscs ?_ τ)
    rw [e]
    exact comparableFuse_standard r
  | succ j ih =>
    intro r c ν hc hν hj
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (ν.symm 0).2; omega⟩
    let m : Fin (r + 2) := ⟨j, by have := (ν.symm 0).2; omega⟩
    have hm₀ : ν (ν.symm 0) = 0 := ν.apply_symm_apply 0
    have hne : ν m ≠ 0 := fun e => by
      have := congrArg Fin.val ((Equiv.eq_symm_apply ν).2 e)
      simp [m, hj] at this
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 hne
    let f : Equiv.Perm (Fin (r + 2)) := fixFirst (Equiv.swap 0 l)
    have hs₁ : swapFirst r 1 = 0 := rfl
    have hs₀ : swapFirst r 0 = 1 := rfl
    -- the disc which comes just before the first one becomes the second one
    obtain ⟨e, μ, he, hμ, hμ₀, hpair⟩ :=
      DiscConfiguration.exists_row_comp_pair_isSortedBy (ν := swapFirst r * (f * ν))
        (m := m) (m' := ν.symm 0) (by simpa [m] using hj) (by
          simp [f, ← hl, hs₁]) (by simp [f, hm₀, hs₀])
    have hp : (((swapFirst r * (f * ν)).symm 0 : Fin (r + 2)) : ℕ) = j := by
      rw [show (swapFirst r * (f * ν)).symm 0 = m from
        (Equiv.symm_apply_eq _).2 (by simp [f, ← hl, hs₁])]
    have hs := DiscCocone.comparable_fuse_of_assoc (ih r e μ he hμ hμ₀)
      (by
        have := ih (r + 1) _ _ (he.comp (DiscConfiguration.isRow_pair r)) hpair hp
        rwa [rowDiscs, DiscConfiguration.comp_precomp] at this)
      (fun X => comparable_transportMotion_rowDiscs he (DiscMotion.assoc r)
        (fun t => DiscMotion.isRow_assoc r t) _ _ X)
      (comparableRelabel_comparison η _ _) (comparableRelabel_comparison η _ _)
    rw [← DiscConfiguration.comp_precomp e, ← DiscConfiguration.comp_precomp] at hs
    have hsorted := (hpair.relabel (swapFirst r)).relabel (fixFirst (Equiv.swap 0 l))
    rw [inv_mul_cancel_left, show (fixFirst (Equiv.swap 0 l))⁻¹ * (f * ν) = ν from
      inv_mul_cancel_left _ _] at hsorted
    have hs' := comparableFuse_relabel_rowDiscs
      (c := (e.comp (DiscConfiguration.pair r)).comp (DiscConfiguration.relabel (swapFirst r)))
      hs (Equiv.swap 0 l)
    exact comparableFuse_of_isSortedBy
      (((he.comp (DiscConfiguration.isRow_pair r)).comp (DiscConfiguration.isRow_relabel _)).comp
        (DiscConfiguration.isRow_relabel _)) hc hsorted hν hs'

/-- Forgetting is comparable beside a row. -/
theorem comparable_unitAt_rowDiscs {c : DiscConfiguration (r + 1) 1} (hc : c.IsRow)
    (X : Fin (r + 1) → A) :
    Comparable (comparison η)
      (DiscValue.unitAt σ.unit ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp (P.rowDiscs c))) X)
      (DiscValue.unitAt σ'.unit ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp (P.rowDiscs c))) X) := by
  obtain ⟨a, T, rfl⟩ : ∃ a T, Fin.cons a T = X := ⟨_, _, Fin.cons_self_tail X⟩
  have h := (DiscCocone.comparable_cast (C := comparison η) rfl
    (DiscTuple.cons_swapFirst _ _ _)).trans ((comparableRelabel_comparison η (swapFirst r)
      ((DiscConfiguration.pair r).precomp (P.rowDiscs c))
      (Fin.cons a (Fin.cons (𝟙_ A) T))).trans ((comparableFuse_rowDiscs hc _).trans
      (DiscCocone.comparable_mapIso _ (DiscTuple.consIso (ρ_ a) T))))
  exact Comparable.of_trans_right (.of_eq (σ.fuse_unit_right _ a T) (σ'.fuse_unit_right _ a T)
    (comparable_transportMotion_rowDiscs hc _ (fun t => DiscMotion.isRow_grow r (by simp) t)
      _ _ _)) h

end Canon.GluingPattern

end
