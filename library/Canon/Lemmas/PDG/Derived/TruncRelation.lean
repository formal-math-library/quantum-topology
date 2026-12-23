import Canon.Lemmas.PDG.Derived.ConeCompact
import Canon.Lemmas.PDG.Derived.ShiftK0
import Canon.Lemmas.PDG.Derived.Trunc

/-!
# The relation of the shift in the Grothendieck group

The truncations `k[∂]/(∂ʲ) ⊗ M` of a compact p-DG module are compact, as each is an extension of
the previous one by a shift of `M` (`PDG.Mod.isExactTriple_trunc`, `PDG.IsCompact.trunc`). The
last one is the cone of `M → 0`, so the classes of the shifts `M{iδ}`, `i < p`, add up to zero
(`PDG.GrothendieckGroup.sum_of_shift_eq_zero`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

namespace Mod

omit [Fact p.Prime] [CharP k p] in
/-- Two trivial modules are isomorphic. -/
theorem nonempty_iso_of_subsingleton (M N : Mod A) [Subsingleton M.carrier]
    [Subsingleton N.carrier] : Nonempty (M ≅ N) :=
  ⟨{ hom := 0
     inv := 0
     hom_inv_id := hom_ext fun _ => Subsingleton.elim _ _
     inv_hom_id := hom_ext fun _ => Subsingleton.elim _ _ }⟩

instance (M : Mod A) (h : 0 ≤ p) : Subsingleton (trunc M 0 h).carrier :=
  inferInstanceAs (Subsingleton (Fin 0 → M.carrier))

omit [Fact p.Prime] [CharP k p] in
/-- The differential of a truncation, componentwise. -/
theorem truncDiag_add_truncStep_apply (M : Mod A) (n : ℕ) (x : Fin n → M.carrier) (i : Fin n) :
    (truncDiag M n + truncStep M n) x i =
      M.d (x i) + if _ : (i : ℕ) = 0 then 0 else x ⟨i - 1, by omega⟩ := by
  simp only [LinearMap.add_apply, Pi.add_apply, truncDiag, truncStep, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  split_ifs <;> rfl

/-- The cone of the map to a trivial module is the last truncation. -/
theorem nonempty_cone_iso_trunc (M Z : Mod A) [Subsingleton Z.carrier] :
    Nonempty (cone (0 : M ⟶ Z) ≅ trunc M (p - 1) (Nat.sub_le p 1)) := by
  refine ⟨{
    hom := ⟨LinearMap.snd A.carrier Z.carrier (Fin (p - 1) → M.carrier),
      fun e x hx => (Submodule.mem_prod.1 hx).2, fun x => ?_⟩
    inv := ⟨LinearMap.inr A.carrier Z.carrier (Fin (p - 1) → M.carrier),
      fun e x hx => Submodule.mem_prod.2 ⟨zero_mem _, hx⟩, fun x => ?_⟩
    hom_inv_id := hom_ext fun x => Prod.ext (Subsingleton.elim _ _) rfl
    inv_hom_id := hom_ext fun x => rfl }⟩
  · funext i
    exact (truncDiag_add_truncStep_apply M _ x.2 i).symm
  · exact Prod.ext (Subsingleton.elim (α := Z.carrier) _ _)
      (funext fun i => truncDiag_add_truncStep_apply M _ x i)

variable {M : Mod A} {j : ℕ}

/-- The truncation at `j + 1` modulo its last layer is the truncation at `j`. -/
theorem nonempty_cone_truncLast_iso (hj : j + 1 ≤ p) (t : ℤ) (ht : t = -(((p : ℤ) - 1 - j) * δ)) :
    Nonempty (toDerived (cone (truncLast M j hj t ht)) ≅
      toDerived (trunc M j (Nat.le_of_succ_le hj))) := by
  obtain ⟨φ, -, hφ⟩ := exists_isIso_of_split (ι := truncLast M j hj t ht)
    (v := truncInit M j hj)
    (r := LinearMap.proj (φ := fun _ : Fin (j + 1) => M.carrier) (Fin.last j))
    (σ := truncExtend M j)
    (fun e x hx => by
      have := Submodule.mem_pi.1 hx (Fin.last j) (Set.mem_univ _)
      rw [Fin.val_last] at this
      change x (Fin.last j) ∈ M.grading (e - t)
      rw [ht, sub_neg_eq_add]
      exact this)
    (fun e x hx => truncExtend_mem M j e hx)
    (fun m => Pi.single_eq_same (M := fun _ : Fin (j + 1) => M.carrier) (Fin.last j) m)
    (fun w => funext fun i => truncExtend_castSucc M j w i)
    fun y => funext fun i => by
      change Pi.single (M := fun _ : Fin (j + 1) => M.carrier) (Fin.last j) (y (Fin.last j)) i +
        truncExtend M j (fun l => y l.castSucc) i = y i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
      · simp [truncExtend_castSucc]
      · simp [truncExtend]
  exact ⟨(derivedQ A).mapIso (@asIso _ _ _ _ _ hφ)⟩

/-- The truncations form exact triples with the shifts. -/
theorem isExactTriple_trunc (hj : j + 1 ≤ p) (t : ℤ) (ht : t = -(((p : ℤ) - 1 - j) * δ)) :
    ∃ f' g' w', IsExactTriple (X := toDerived (M.shift t)) (Y := toDerived (trunc M (j + 1) hj))
      (Z := toDerived (trunc M j (Nat.le_of_succ_le hj))) f' g' w' :=
  exists_isExactTriple (truncLast M j hj t ht) (Iso.refl _) (Iso.refl _)
    (nonempty_cone_truncLast_iso hj t ht).some.symm

end Mod

variable [(quasiIso A).HasLeftCalculusOfFractions] [HasCoproducts.{u} (DerivedCategory A)]
  {M : Mod A}

/-- The truncations of a compact module are compact. -/
theorem IsCompact.trunc (h : IsCompact.{u} (toDerived M)) :
    ∀ (j : ℕ) (hj : j ≤ p), IsCompact.{u} (toDerived (M.trunc j hj))
  | 0, _ => IsCompact.of_subsingleton _
  | j + 1, hj =>
    IsCompact.of_cone (Mod.truncLast M j hj _ rfl) (h.shift _)
      ((h.trunc j (Nat.le_of_succ_le hj)).of_iso
        (Mod.nonempty_cone_truncLast_iso hj _ rfl).some.symm)

namespace GrothendieckGroup

omit [(quasiIso A).HasLeftCalculusOfFractions] [HasCoproducts.{u} (DerivedCategory A)] in
/-- The class of a trivial module is zero. -/
theorem of_eq_zero_of_subsingleton (Z : Mod A) [Subsingleton Z.carrier]
    (h : IsCompact.{u} (toDerived Z)) : of (toDerived Z) h = 0 := by
  have : Subsingleton (Mod.cone (0 : Z ⟶ Z)).carrier :=
    inferInstanceAs (Subsingleton (Z.carrier × (Fin (p - 1) → Z.carrier)))
  have := of_eq_add h h h (exists_isExactTriple (0 : Z ⟶ Z) (Iso.refl _) (Iso.refl _)
    (toDerivedIso (Mod.nonempty_iso_of_subsingleton Z (Mod.cone (0 : Z ⟶ Z))).some))
  rwa [left_eq_add] at this

/-- The classes of the shifts `M{iδ}`, `i < p`, of a compact module add up to zero. -/
theorem sum_of_shift_eq_zero (hM : IsCompact.{u} (toDerived M)) :
    ∑ i ∈ Finset.range p, of (toDerived (M.shift (i * δ))) (hM.shift _) = 0 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have key : ∀ {N : Mod A} (hN : IsCompact.{u} (toDerived N)),
      of (toDerived N) hN + ∑ l ∈ Finset.range (p - 1),
        of (toDerived (N.shift (-(((p : ℤ) - 1 - l) * δ)))) (hN.shift _) = 0 := by
    intro N hN
    have htrunc : ∀ (j : ℕ) (hj : j ≤ p), of (toDerived (N.trunc j hj)) (hN.trunc j hj) =
        ∑ l ∈ Finset.range j,
          of (toDerived (N.shift (-(((p : ℤ) - 1 - l) * δ)))) (hN.shift _) := by
      intro j
      induction j with
      | zero => intro hj; simpa using of_eq_zero_of_subsingleton _ _
      | succ j ih =>
        intro hj
        refine ((of_eq_add (hN.shift _) _ (hN.trunc j _) (Mod.isExactTriple_trunc hj _ rfl)).trans
          ?_).trans (Finset.sum_range_succ _ j).symm
        rw [ih (Nat.le_of_succ_le hj), add_comm]
    rw [← htrunc (p - 1) (Nat.sub_le p 1),
      ← of_eq_add hN (hN.trunc 0 p.zero_le) _ (exists_isExactTriple (0 : N ⟶ N.trunc 0 p.zero_le) (Iso.refl _)
      (Iso.refl _)
      (toDerivedIso (Mod.nonempty_cone_iso_trunc N (N.trunc 0 p.zero_le)).some.symm))]
    exact of_eq_zero_of_subsingleton _ _
  rw [← key (hM.shift (((p - 1 : ℕ) : ℤ) * δ)), show Finset.range p = Finset.range (p - 1 + 1) by
    rw [Nat.sub_add_cancel hp], Finset.sum_range_succ, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => of_eq_of_iso _ _ (toDerivedIso
    (Mod.shiftShiftIso M _ _ _ ?_).symm)
  rw [Nat.cast_sub hp, Nat.cast_one]
  ring

end GrothendieckGroup

end PDG
