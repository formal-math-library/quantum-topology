import Canon.Lemmas.DerivedGeometry.DGModule.ZeroBaseChangeHomology
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Perfect modules that are connective at all residue fields

Let `A` be a commutative dg algebra without elements of negative degree and `M` a retract up to
homotopy of a semifree module on finitely many generators.  Then the lowest homology of `M` is
finitely generated over `H₀(A)`, and its fibres are the lowest homology of the base changes of `M`.
By Nakayama's lemma `M` has no homology in negative degree as soon as its base changes to the
residue fields of `H₀(A)` have none.

## Main results

* `SatakeTheory.Tori.hasFiniteHomology_zero`: finiteness of the lowest homology;
* `SatakeTheory.Tori.connective_of_forall_residue`: connectivity is seen at the residue fields.
-/

universe u v

open CategoryTheory TensorProduct

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry DerivedGeometry.DGModule

/-- A finite module all of whose fibres at maximal ideals vanish is zero. -/
theorem subsingleton_of_forall_fibre {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N]
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ (S : Type u) (_ : CommRing S) (φ : R →+* S) (N' : Type u)
      (_ : AddCommGroup N') (_ : Module S N') (g : N →ₛₗ[φ] N'), g.IsSemilinearBaseChange ∧
        Function.Surjective φ ∧ RingHom.ker φ = m ∧ Subsingleton N') : Subsingleton N := by
  have hann : Module.annihilator R N = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨S, _, φ, N', _, _, g, hg, hφ, rfl, _⟩ := h m hm
    let := φ.toAlgebra
    have := (LinearMap.isSemilinearBaseChange_iff g).1 hg
    have h₁ : Subsingleton (S ⊗[R] N) := this.1.subsingleton
    let e : (R ⧸ RingHom.ker φ) ≃ₗ[R] S :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hφ).toLinearEquiv
    have h₂ : Subsingleton (N ⧸ (RingHom.ker φ • ⊤ : Submodule R N)) :=
      ((TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker φ)).symm ≪≫ₗ
        LinearEquiv.rTensor N e).toEquiv.subsingleton
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (RingHom.ker φ) (⊤ : Submodule R N) Module.Finite.fg_top
        (Submodule.Quotient.subsingleton_iff.1 h₂).ge
    refine hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have := hle (Module.mem_annihilator.2 fun n => hr' n trivial)
    simpa using sub_mem this hr
  exact Module.annihilator_eq_top_iff.1 hann

section Shift

variable {k : Type v} [CommRing k]

/-- Shifts commute with base change. -/
theorem baseChange_shift {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (M : SemifreeModule A) (n : ℤ) :
    (M.shift n).baseChange φ = (M.baseChange φ).shift n := by
  have h : (fun i => (M.shiftDifferential n i).mapRange φ.toAlgHom (map_zero _)) =
      (M.baseChange φ).shiftDifferential n := by
    funext i
    refine Finsupp.ext fun j => ?_
    refine (Finsupp.mapRange_apply ..).trans ?_
    refine (map_zsmul φ.toAlgHom (n.negOnePow : ℤ)
      (Twist.twistPow A n (M.differential i j))).trans ?_
    exact congrArg ((n.negOnePow : ℤ) • ·) (SemifreeModule.twistPow_map φ n _)
  unfold SemifreeModule.shift SemifreeModule.baseChange
  congr 1

end Shift

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {M P : SemifreeModule A.obj}

/-- Vanishing of the homology of a shift. -/
theorem homologyVanishes_shiftModule_iff (n m : ℤ) :
    (M.shift n).toDGModule.HomologyVanishes m ↔ M.toDGModule.HomologyVanishes (m - n) := by
  obtain ⟨i, r, hri, hir⟩ := M.exists_shiftCycles n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HomologyVanishes.of_retract (add_neg_cancel n) r i
      ((homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext hir)))) ?_
    rwa [sub_add_cancel]
  · exact HomologyVanishes.of_retract (neg_add_cancel n) i r
      ((homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri)))) h

/-- The lowest homology of a retract of a finite module is finitely generated. -/
theorem hasFiniteHomology_zero (hA : ∀ m < 0, A.obj.deg m = ⊥)
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) [Finite P.basis] {d b : ℤ} (hab : d + b = 0)
    (i : homCycles M.toDGModule P.toDGModule d) (r : homCycles P.toDGModule M.toDGModule b)
    (h : homComp hab (homClass r) (homClass i) = homId M.toDGModule) :
    M.toDGModule.HasFiniteHomology 0 := by
  classical
  obtain ⟨s, hs, hsid, hsneg⟩ := SemifreeModule.exists_truncation hA hM
  obtain ⟨t, ht, e⟩ := AddSubgroup.mem_map.1 hsid
  have := Fintype.ofFinite P.basis
  let T : Finset P.basis := Finset.univ.filter fun j => P.degree j = d
  have hcyc : ∀ x ∈ M.toDGModule.deg 0, s x ∈ M.toDGModule.cycles 0 := fun x hx => by
    have hD : homD M.toDGModule M.toDGModule 0 s x = 0 := DFunLike.congr_fun hs.2 x
    rw [homD_apply, hsneg (0 - 1) (by norm_num) _ (M.toDGModule.d_mem hx), smul_zero,
      sub_zero] at hD
    exact ⟨by simpa using hs.1.1 hx, hD⟩
  have hr : ∀ j ∈ T, r.1 (P.gen j).val ∈ M.toDGModule.deg 0 := fun j hj => by
    have h₁ := r.2.1.1 (P.gen_mem j)
    rwa [(Finset.mem_filter.1 hj).2, hab] at h₁
  refine ⟨T.image fun j => s (r.1 (P.gen j).val), fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact hcyc _ (hr j hj)
  -- up to boundaries a cycle is the truncation of its image under the retraction
  have h₁ : x - s x ∈ M.toDGModule.boundaries 0 := by
    refine ⟨t x, by simpa using ht.1 hx.1, ?_⟩
    have h' := DFunLike.congr_fun e x
    rw [homD_apply, show M.toDGModule.d x = 0 from hx.2, map_zero, smul_zero, sub_zero] at h'
    exact h'
  have h₂ : s (r.1 (i.1 x)) - s x ∈ M.toDGModule.boundaries 0 := by
    have h' := apply_mem_boundaries (⟨s, hs⟩ : homCycles M.toDGModule M.toDGModule 0)
      (sub_apply_apply_mem_boundaries hab i r h hx)
    rw [add_zero] at h'
    exact (map_sub s _ _).symm ▸ h'
  let y : P.basis →₀ A.obj.carrier := i.1 x
  have hy : ∀ j, y j ∈ A.obj.deg (0 + d - P.degree j) := i.2.1.1 hx.1
  have hsum : i.1 x = ∑ j, y j • (P.gen j).val := by
    refine (y.sum_single.symm.trans (Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _)).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    exact ((Finsupp.smul_single (y j) j (1 : A.obj.carrier)).trans
      (congrArg (Finsupp.single j) (mul_one (y j)))).symm
  have h₃ : s (r.1 (i.1 x)) ∈ AddSubgroup.closure {z | ∃ a ∈ A.obj.deg 0, A.obj.d a = 0 ∧
      ∃ w ∈ T.image fun j => s (r.1 (P.gen j).val), a • w = z} := by
    rw [hsum, map_sum, map_sum]
    refine sum_mem fun j _ => ?_
    rw [r.2.1.2 (hy j), map_zsmul]
    refine zsmul_mem ?_ _
    have hsm := hs.1.2 (hy j) (r.1 (P.gen j).val)
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hsm
    rw [hsm]
    rcases lt_trichotomy (P.degree j) d with hj | hj | hj
    · rw [hsneg _ (by omega) _ (r.2.1.1 (P.gen_mem j)), smul_zero]
      exact zero_mem _
    · have ha : y j ∈ A.obj.deg 0 := by simpa [hj] using hy j
      exact AddSubgroup.subset_closure ⟨y j, ha, (Submodule.mem_bot k).1
        (hA (0 - 1) (by norm_num) ▸ A.obj.d_mem ha), _, Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩), rfl⟩
    · have h0 : y j = 0 := (Submodule.mem_bot k).1 (hA (0 + d - P.degree j) (by omega) ▸ hy j)
      rw [h0, zero_smul]
      exact zero_mem _
  have hx' : x = s (r.1 (i.1 x)) + ((x - s x) - (s (r.1 (i.1 x)) - s x)) := by abel
  rw [hx']
  exact AddSubgroup.add_mem_sup h₃ (sub_mem h₁ h₂)

/-- A retract up to homotopy stays one after a shift. -/
theorem exists_retract_shift (n : ℤ) {i : M.toDGModule.carrier →+ P.toDGModule.carrier}
    (hi : i ∈ homCycles M.toDGModule P.toDGModule 0)
    {r : P.toDGModule.carrier →+ M.toDGModule.carrier}
    (hr : r ∈ homCycles P.toDGModule M.toDGModule 0)
    (h : AddMonoidHom.id _ - r.comp i ∈ homBoundaries M.toDGModule M.toDGModule 0) :
    ∃ (i' : homCycles (M.shift n).toDGModule P.toDGModule (-n))
      (r' : homCycles P.toDGModule (M.shift n).toDGModule n),
      homComp (neg_add_cancel n) (homClass r') (homClass i') = homId (M.shift n).toDGModule := by
  obtain ⟨s, t, hts, -⟩ := M.exists_shiftCycles n
  refine ⟨⟨i.comp s.1, comp_mem_homCycles (add_zero _) hi s.2⟩,
    ⟨t.1.comp r, comp_mem_homCycles (zero_add _) t.2 hr⟩, ?_⟩
  refine (homComp_homClass _ _ _).trans (Eq.symm (QuotientAddGroup.eq_iff_sub_mem.2
    (AddSubgroup.mem_addSubgroupOf.2 ?_)))
  have h' := comp_boundary_right (neg_add_cancel n) t.2 (comp_boundary_left (add_zero _) h s.2)
  convert h' using 1
  ext x
  simp [hts]

/-- **Connectivity is seen at the residue fields**: a perfect module over a connective algebra
whose base changes to the residue fields at maximal ideals are connective is connective. -/
theorem connective_of_forall_residue (hA : ∀ m < 0, A.obj.deg m = ⊥) (hM : M.IsRetractOfFinite)
    (h : ∀ m : Ideal A.zeroHomology, m.IsMaximal → ∃ (B : CommDGAlgCat.{u} k) (φ : A ⟶ B),
      (∀ m < 0, B.obj.deg m = ⊥) ∧ Function.Surjective (CommDGAlgCat.zeroHomologyMap φ) ∧
        RingHom.ker (CommDGAlgCat.zeroHomologyMap φ).toRingHom = m ∧
          ∀ j < 0, (M.baseChange φ.hom).toDGModule.HomologyVanishes j) :
    ∀ j < 0, M.toDGModule.HomologyVanishes j := by
  obtain ⟨P, _, i, hi, r, hr, hri⟩ := hM
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ j, b ≤ P.degree j := (Set.finite_range P.degree).bddBelow.imp
    fun b hb j => hb (Set.mem_range_self j)
  have hP : ∀ m < b, M.toDGModule.HomologyVanishes m := fun m hm => by
    refine HomologyVanishes.of_retract (zero_add 0) ⟨i, hi⟩ ⟨r, hr⟩ ((homComp_homClass _ _ _).trans
      (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 hri)).symm) ?_
    intro (y : P.basis →₀ A.obj.carrier) hy
    have h0 : y = 0 := Finsupp.ext fun j => (Submodule.mem_bot k).1
      (hA (m + 0 - P.degree j) (by have := hb j; omega) ▸ hy.1 j)
    exact h0 ▸ zero_mem _
  suffices key : ∀ n : ℕ, ∀ j < 0, j < b + n → M.toDGModule.HomologyVanishes j from fun j hj =>
    key (j + 1 - b).toNat j hj (by omega)
  intro n
  induction n with
  | zero => exact fun j _ hj => hP j (by simpa using hj)
  | succ n ih =>
    intro j hj hjn
    rcases lt_or_ge j (b + n) with hlt | hge
    · exact ih j hj hlt
    obtain ⟨i', r', h'⟩ := exists_retract_shift (-j) hi hr hri
    have hS : ∀ m < 0, (M.shift (-j)).toDGModule.HomologyVanishes m := fun m hm =>
      (homologyVanishes_shiftModule_iff _ _).2 (ih _ (by omega) (by push_cast at hjn; omega))
    have hfin := (hasFiniteHomology_iff_finite 0).1
      (hasFiniteHomology_zero hA hS (neg_add_cancel (-j)) i' r' h')
    have : Subsingleton ((M.shift (-j)).toDGModule.homology 0) :=
      subsingleton_of_forall_fibre (R := A.zeroHomology) fun m hm => by
        obtain ⟨B, φ, hB, hφ, hk, hv⟩ := h m hm
        refine ⟨_, _, _, _, _, _, SemifreeModule.baseChangeHomology φ (M.shift (-j)) 0,
          SemifreeModule.isSemilinearBaseChange_baseChangeHomology_zero φ hA hB hS, hφ, hk, ?_⟩
        refine (homologyVanishes_iff_subsingleton 0).1 ?_
        rw [baseChange_shift]
        exact (homologyVanishes_shiftModule_iff (M := M.baseChange φ.hom) _ _).2 (hv _ (by omega))
    simpa using (homologyVanishes_shiftModule_iff _ _).1
      ((homologyVanishes_iff_subsingleton 0).2 this)

end SatakeTheory.Tori
