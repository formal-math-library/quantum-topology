import Canon.Lemmas.SSet.CocycleLoop
import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyIso
import Canon.Lemmas.StableMappingClass.Classifying.Cohomology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Weak homotopy equivalences and homology

Maps into the simplicial set of cocycles of an abelian group are cocycles and homotopies of them
are coboundaries, and it is a Kan complex. Hence weak homotopy equivalences are bijective in
cohomology with all coefficients, and over a field in homology, functionals separating classes.

## Main results

* `StableMappingClass.isHomologyIso_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace StableMappingClass

section Group

variable {A : Type u} [AddCommGroup A] {X Y : SSet.{u}}

/-- A cochain is the coboundary of another, or zero in degree zero. -/
def IsCoboundary {n : ℕ} (c : X _⦋n⦌ → A) : Prop :=
  match n, c with
  | 0, c => c = 0
  | m + 1, c => ∃ a : X _⦋m⦌ → A, SSet.coboundary a = c

/-- Homotopic maps pull a cocycle back to cohomologous cocycles. -/
theorem isCoboundary_pull_sub {f g : X ⟶ Y} (H : SSet.Homotopy f g) {n : ℕ} {c : Y _⦋n⦌ → A}
    (hc : SSet.coboundary c = 0) :
    IsCoboundary (SSet.pullCochain g c - SSet.pullCochain f c) := by
  have h₀ : SSet.pullCochain SSet.ι₀ (SSet.pullCochain H.h c) = SSet.pullCochain f c := by
    rw [← SSet.pullCochain_comp, SSet.Homotopy.h₀]
  have h₁ : SSet.pullCochain SSet.ι₁ (SSet.pullCochain H.h c) = SSet.pullCochain g c := by
    rw [← SSet.pullCochain_comp, SSet.Homotopy.h₁]
  have hd : SSet.coboundary (SSet.pullCochain H.h c) = 0 := by
    rw [SSet.coboundary_pullCochain, hc]
    rfl
  cases n with
  | zero =>
    have h := SSet.prismCochain_coboundary_zero (SSet.pullCochain H.h c)
    rw [hd, SSet.prismCochain_zero, h₀, h₁] at h
    exact h.symm
  | succ n =>
    refine ⟨SSet.prismCochain (SSet.pullCochain H.h c), ?_⟩
    rw [SSet.coboundary_prismCochain, hd, SSet.prismCochain_zero, sub_zero, h₀, h₁]

/-- Coboundaries form a group. -/
theorem IsCoboundary.add {n : ℕ} {c c' : X _⦋n⦌ → A} (h : IsCoboundary c)
    (h' : IsCoboundary c') : IsCoboundary (c + c') := by
  cases n with
  | zero => change c + c' = 0; rw [show c = 0 from h, show c' = 0 from h', add_zero]
  | succ n =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨a', rfl⟩ := h'
    exact ⟨a + a', (map_add (SSet.coboundaryHom X n) a a')⟩

/-- The negative of a coboundary is one. -/
theorem IsCoboundary.neg {n : ℕ} {c : X _⦋n⦌ → A} (h : IsCoboundary c) : IsCoboundary (-c) := by
  cases n with
  | zero => change -c = 0; rw [show c = 0 from h, neg_zero]
  | succ n =>
    obtain ⟨a, rfl⟩ := h
    exact ⟨-a, (map_neg (SSet.coboundaryHom X n) a)⟩

/-- Zero is a coboundary. -/
theorem isCoboundary_zero {n : ℕ} : IsCoboundary (0 : X _⦋n⦌ → A) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, SSet.coboundary_zero⟩

/-- Maps of one homotopy class pull a cocycle back to cohomologous cocycles. -/
theorem isCoboundary_pull_sub_of_mk_eq {f g : X ⟶ Y}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) {n : ℕ} {c : Y _⦋n⦌ → A}
    (hc : SSet.coboundary c = 0) :
    IsCoboundary (SSet.pullCochain g c - SSet.pullCochain f c) := by
  induction HomotopyClass.mk_eq_mk_iff.1 h with
  | rel a b hab => exact isCoboundary_pull_sub hab.some hc
  | refl a => rw [sub_self]; exact isCoboundary_zero
  | symm a b hab ih =>
    rw [← neg_sub]
    exact (ih (HomotopyClass.mk_eq_mk_iff.2 hab)).neg
  | trans a b c' hab hbc ih ih' =>
    have := (ih' (HomotopyClass.mk_eq_mk_iff.2 hbc)).add (ih (HomotopyClass.mk_eq_mk_iff.2 hab))
    rwa [sub_add_sub_cancel] at this

/-- Every cocycle on the source of a weak homotopy equivalence is cohomologous to a pullback. -/
theorem exists_pull_sub_isCoboundary {f : X ⟶ Y} (hf : IsWeakEquivalence f) {n : ℕ}
    {c : X _⦋n⦌ → A} (hc : SSet.coboundary c = 0) :
    ∃ c' : Y _⦋n⦌ → A, SSet.coboundary c' = 0 ∧ IsCoboundary (SSet.pullCochain f c' - c) := by
  have := SSet.cocycleSpace.kanComplex (A := A) (n := n)
  obtain ⟨y, hy⟩ := (hf (SSet.cocycleSpace A n)).2
    (HomotopyClass.mk (SSet.cocycleSpace.lift c hc))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective y
  refine ⟨_, SSet.cocycleSpace.coboundary_pullCochain_gen g, ?_⟩
  have h := isCoboundary_pull_sub_of_mk_eq (c := SSet.cocycleSpace.gen (A := A) (n := n))
    (show HomotopyClass.mk (SSet.cocycleSpace.lift c hc) = HomotopyClass.mk (f ≫ g) from hy.symm)
    SSet.cocycleSpace.coboundary_gen
  rwa [SSet.pullCochain_comp, SSet.cocycleSpace.pullCochain_lift] at h

/-- A cocycle pulled back to a coboundary along a weak homotopy equivalence is a coboundary. -/
theorem isCoboundary_of_pull {f : X ⟶ Y} (hf : IsWeakEquivalence f) {n : ℕ}
    {c : Y _⦋n⦌ → A} (hc : SSet.coboundary c = 0) (h : IsCoboundary (SSet.pullCochain f c)) :
    IsCoboundary c := by
  have := SSet.cocycleSpace.kanComplex (A := A) (n := n)
  have hz : SSet.coboundary (0 : Y _⦋n⦌ → A) = 0 := SSet.coboundary_zero
  have key : HomotopyClass.mk (f ≫ SSet.cocycleSpace.lift 0 hz) =
      HomotopyClass.mk (f ≫ SSet.cocycleSpace.lift c hc) := by
    cases n with
    | zero =>
      refine congrArg HomotopyClass.mk (SSet.cocycleSpace.hom_ext ?_)
      rw [SSet.pullCochain_comp, SSet.pullCochain_comp, SSet.cocycleSpace.pullCochain_lift,
        SSet.cocycleSpace.pullCochain_lift, show SSet.pullCochain f c = 0 from h,
        SSet.pullCochain_zero]
    | succ n =>
      obtain ⟨a, ha⟩ := h
      refine HomotopyClass.mk_eq_of_homotopy
        { h := SSet.cocycleSpace.lift (SSet.coboundary (SSet.coneCochain a))
            (SSet.coboundary_coboundary _)
          h₀ := ?_
          h₁ := ?_
          rel := by ext l ⟨z, t⟩; exact (z.2 : False).elim }
      · refine SSet.cocycleSpace.hom_ext ?_
        rw [SSet.pullCochain_comp, SSet.cocycleSpace.pullCochain_lift]
        change _ = SSet.pullCochain (f ≫ SSet.cocycleSpace.lift 0 hz) _
        rw [SSet.pullCochain_comp, SSet.cocycleSpace.pullCochain_lift,
          ← SSet.coboundary_pullCochain, SSet.pullCochain_ι₀_coneCochain, SSet.coboundary_zero,
              SSet.pullCochain_zero]
      · refine SSet.cocycleSpace.hom_ext ?_
        rw [SSet.pullCochain_comp, SSet.cocycleSpace.pullCochain_lift]
        change _ = SSet.pullCochain (f ≫ SSet.cocycleSpace.lift c hc) _
        rw [SSet.pullCochain_comp, SSet.cocycleSpace.pullCochain_lift,
          ← SSet.coboundary_pullCochain, SSet.pullCochain_ι₁_coneCochain, ha]
  have h' := (hf (SSet.cocycleSpace A n)).1
    (show HomotopyClass.precomp f _ (HomotopyClass.mk (SSet.cocycleSpace.lift 0 hz)) =
      HomotopyClass.precomp f _ (HomotopyClass.mk (SSet.cocycleSpace.lift c hc)) from key)
  have h'' := isCoboundary_pull_sub_of_mk_eq (c := SSet.cocycleSpace.gen (A := A) (n := n)) h'
    SSet.cocycleSpace.coboundary_gen
  rwa [SSet.cocycleSpace.pullCochain_lift, SSet.cocycleSpace.pullCochain_lift, sub_zero] at h''

end Group

section Ring

variable {k : Type u} [CommRing k] {X Y : SSet.{u}}

open Classifying

/-- The two notions of coboundary agree. -/
theorem mem_coboundaries_iff {n : ℕ} {c : X _⦋n⦌ → k} :
    c ∈ coboundaries k X n ↔ IsCoboundary c := by
  cases n with
  | zero => exact Submodule.mem_bot k
  | succ n => exact mem_coboundaries_succ

/-- The functional of a cochain composed with the boundary is that of its coboundary. -/
theorem linearCombination_coboundary {n : ℕ} (a : X _⦋n⦌ → k) (z : Chains k X (n + 1)) :
    Finsupp.linearCombination k (SSet.coboundary a) z =
      Finsupp.linearCombination k a (chainBoundary n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single x r =>
    simp [chainBoundary, LinearMap.sum_apply, SSet.coboundary, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The functional of a pullback is the functional on the image. -/
theorem linearCombination_pullCochain (f : X ⟶ Y) {n : ℕ} (a : Y _⦋n⦌ → k) (z : Chains k X n) :
    Finsupp.linearCombination k (SSet.pullCochain f a) z =
      Finsupp.linearCombination k a (chainMap f n z) := by
  rw [chainMap, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

end Ring

section Field

variable {k : Type u} [Field k] {X Y : SSet.{u}}

/-- A linear functional as a cochain. -/
theorem exists_cochain_of_functional {n : ℕ} (φ : Chains k X n →ₗ[k] k) :
    ∃ c : X _⦋n⦌ → k, ∀ z, Finsupp.linearCombination k c z = φ z :=
  ⟨fun x => φ (Finsupp.single x 1), fun z => LinearMap.congr_fun
    (Finsupp.lhom_ext fun x r => by
      rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one] : Finsupp.linearCombination k (fun x => φ (Finsupp.single x 1)) = φ) z⟩

/-- A cochain killing boundaries is a cocycle. -/
theorem coboundary_eq_zero_of_functional {n : ℕ} {c : X _⦋n⦌ → k}
    (h : ∀ e, Finsupp.linearCombination k c (chainBoundary n e) = 0) :
    SSet.coboundary c = 0 := by
  funext x
  have := linearCombination_coboundary c (Finsupp.single x 1)
  rw [h, Finsupp.linearCombination_single, one_smul] at this
  exact this

/-- A cochain killing all cycles is a coboundary. -/
theorem isCoboundary_of_cycles {n : ℕ} {a : X _⦋n⦌ → k}
    (h : ∀ z, IsCycle z → Finsupp.linearCombination k a z = 0) : IsCoboundary a := by
  classical
  cases n with
  | zero =>
    funext x
    simpa using h (Finsupp.single x 1) trivial
  | succ m =>
    obtain ⟨χ, hχ⟩ := LinearMap.exists_extend
      (((LinearMap.ker (chainBoundary (k := k) (K := X) m)).liftQ (Finsupp.linearCombination k a)
        fun z hz => h z (isCycle_succ_iff.2 hz)) ∘ₗ
        (LinearMap.quotKerEquivRange (chainBoundary (k := k) (K := X) m)).symm.toLinearMap)
    obtain ⟨a', ha'⟩ := exists_cochain_of_functional χ
    refine ⟨a', funext fun x => ?_⟩
    have h₁ := linearCombination_coboundary a' (Finsupp.single x 1)
    rw [Finsupp.linearCombination_single, one_smul, ha'] at h₁
    rw [h₁]
    refine (LinearMap.congr_fun hχ ⟨_, LinearMap.mem_range_self _ _⟩).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image]
    exact (Finsupp.linearCombination_single k 1 x).trans (one_smul k (a x))

/-- **Weak homotopy equivalences are isomorphisms in homology** over a field. -/
theorem isHomologyIso_of_isWeakEquivalence {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    IsHomologyIso k f := by
  classical
  refine ⟨fun n c hc => ?_, fun n z hz e he => ?_⟩
  · let Z : Submodule k (Chains k X n) :=
      match n with
      | 0 => ⊤
      | m + 1 => LinearMap.ker (chainBoundary m)
    have hZ : ∀ z, z ∈ Z ↔ IsCycle z := by
      intro z
      cases n with
      | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
      | succ m => exact isCycle_succ_iff.symm
    let W := Z.map (chainMap f n) ⊔ LinearMap.range (chainBoundary n)
    by_cases hcW : c ∈ W
    · obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨e, rfl⟩, h⟩ := Submodule.mem_sup.1 hcW
      exact ⟨z, (hZ z).1 hz, e, by rw [← h, add_sub_cancel_left]⟩
    · exfalso
      obtain ⟨φ, hφc, hφW⟩ := Submodule.exists_le_ker_of_notMem hcW
      obtain ⟨a, ha⟩ := exists_cochain_of_functional φ
      have hWz : ∀ z, IsCycle z → φ (chainMap f n z) = 0 := fun z hz =>
        hφW (Submodule.mem_sup_left ⟨z, (hZ z).2 hz, rfl⟩)
      have hWe : ∀ e, φ (chainBoundary n e) = 0 := fun e =>
        hφW (Submodule.mem_sup_right ⟨e, rfl⟩)
      have hcoc : SSet.coboundary a = 0 :=
        coboundary_eq_zero_of_functional fun e => (ha _).trans (hWe e)
      have hcob : IsCoboundary (SSet.pullCochain f a) := isCoboundary_of_cycles fun z hz =>
        (linearCombination_pullCochain f a z).trans ((ha _).trans (hWz z hz))
      have hac := isCoboundary_of_pull hf hcoc hcob
      refine hφc ?_
      rw [← ha]
      cases n with
      | zero =>
        rw [show a = 0 from hac]
        simp
      | succ m =>
        obtain ⟨a', ha'⟩ := hac
        rw [← ha', linearCombination_coboundary, isCycle_succ_iff.1 hc, map_zero]
  · by_cases hzB : z ∈ LinearMap.range (chainBoundary (k := k) (K := X) n)
    · exact hzB.imp fun e h => h.symm
    · exfalso
      obtain ⟨φ, hφz, hφB⟩ := Submodule.exists_le_ker_of_notMem hzB
      obtain ⟨a, ha⟩ := exists_cochain_of_functional φ
      obtain ⟨a', ha', h⟩ := exists_pull_sub_isCoboundary hf
        (coboundary_eq_zero_of_functional fun e => (ha _).trans (hφB ⟨e, rfl⟩))
      refine hφz ?_
      have h₀ : Finsupp.linearCombination k (SSet.pullCochain f a' - a) z = 0 := by
        cases n with
        | zero => rw [show SSet.pullCochain f a' - a = 0 from h]; simp
        | succ m =>
          obtain ⟨b, hb⟩ := h
          rw [← hb, linearCombination_coboundary, isCycle_succ_iff.1 hz, map_zero]
      have hlin : Finsupp.linearCombination k (SSet.pullCochain f a' - a) z =
          Finsupp.linearCombination k (SSet.pullCochain f a') z -
            Finsupp.linearCombination k a z := by
        simp [Finsupp.linearCombination_apply, mul_sub, Finsupp.sum_sub]
      rw [hlin, linearCombination_pullCochain, he, ← linearCombination_coboundary, ha', ha] at h₀
      simpa using h₀

end Field

end StableMappingClass
