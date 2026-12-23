/-
Two copies of a bordered surface glued along one circle, with the other circles capped.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.CappedWords
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.DoubledGroup

/-!
# Capping two copies of a bordered surface

In a group free on handles and circles, with all peripheral words of one sign, capping all circles
but one leaves the free group on the handles, in which the remaining circle is the inverse of the
product of the commutators.  So two copies glued along a circle of each, with all other circles
capped, form the group of two copies of a surface joined along one circle, and it maps to the
free product of the closed surface groups as the capping does on each copy.

## Main definitions

* `Manifold3.CyclicSurgery.Tower.capAll`, `Manifold3.CyclicSurgery.Tower.capExcept`

## Main results

* `Manifold3.CyclicSurgery.Tower.exists_doubledCapped`
* `Manifold3.CyclicSurgery.Tower.prod_peripheralWord_mem_commutator`

This file contains lemmas and auxiliary definitions only.
-/

open Function Monoid Surface Port.SurfaceWord
open scoped commutatorElement

namespace Manifold3.CyclicSurgery.Tower

variable {g m : ℕ}

/-- A product all of whose factors but one are trivial is that factor. -/
theorem prod_ofFn_eq_single {G : Type*} [Monoid G] {n : ℕ} {f : Fin n → G} (i : Fin n)
    (hf : ∀ k, k ≠ i → f k = 1) : (List.ofFn f).prod = f i := by
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single i f fun k hk _ => hf k hk,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), pow_one]

/-- The handles. -/
def handleHom (g m : ℕ) : FreeGroup (Fin g × Fin 2) →* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
  FreeGroup.map fun a => Sum.inl ((handlePair g).symm a)

theorem handleHom_orientableWord :
    handleHom g m (orientableWord g) = FreeGroup.map Sum.inl (surfaceRelator g) := by
  rw [← map_handlePair_surfaceRelator, handleHom, ← MonoidHom.comp_apply]
  exact DFunLike.congr_fun (show (FreeGroup.map fun a => (Sum.inl ((handlePair g).symm a) :
    (Fin g ⊕ Fin g) ⊕ Fin m)).comp (FreeGroup.map (handlePair g)) = FreeGroup.map Sum.inl by
      ext x; simp) _

/-- All circles but the `i`th are capped. -/
def capExcept (g : ℕ) {m : ℕ} (i : Fin (m + 1)) :
    FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* FreeGroup (Fin g × Fin 2) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.of (handlePair g a))
    fun j => if j.castSucc = i then (orientableWord g)⁻¹ else 1)

/-- All circles are capped. -/
def capAll (g m : ℕ) :
    FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* PresentedGroup {orientableWord g} :=
  FreeGroup.lift (Sum.elim (fun a => PresentedGroup.of (handlePair g a)) fun _ => 1)

theorem capExcept_handleHom (i : Fin (m + 1)) (a : FreeGroup (Fin g × Fin 2)) :
    capExcept g i (handleHom g m a) = a :=
  DFunLike.congr_fun (show (capExcept g i).comp (handleHom g m) = MonoidHom.id _ by
    ext x; simp [capExcept, handleHom]) a

theorem mk_capExcept (i : Fin (m + 1)) (x : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) :
    PresentedGroup.mk {orientableWord g} (capExcept g i x) = capAll g m x :=
  DFunLike.congr_fun (show (PresentedGroup.mk _).comp (capExcept g i) = capAll g m from
    FreeGroup.ext_hom _ _ fun a => by
      rcases a with a | j
      · simp [capExcept, capAll, PresentedGroup.of]
      · simp only [capExcept, capAll, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr]
        split_ifs
        · rw [map_inv, PresentedGroup.one_of_mem (Set.mem_singleton _), inv_one]
        · exact map_one _) x

/-- **The circles with all but one capped**: the one left is the inverse of the product of the
commutators. -/
theorem capExcept_peripheralWord (i k : Fin (m + 1)) :
    capExcept g i (peripheralWord g m k) = if k = i then (orientableWord g)⁻¹ else 1 := by
  induction k using Fin.lastCases with
  | cast j => simp [capExcept]
  | last =>
    have hW : capExcept g i (FreeGroup.map Sum.inl (surfaceRelator g)) = orientableWord g := by
      rw [← handleHom_orientableWord, capExcept_handleHom]
    rw [peripheralWord_last, map_inv, map_mul, hW, map_list_prod, List.map_ofFn]
    induction i using Fin.lastCases with
    | last =>
      rw [if_pos rfl, List.prod_eq_one (l := List.ofFn _) (by
        simp [List.mem_ofFn, capExcept, (Fin.castSucc_lt_last _).ne]), mul_one]
    | cast i =>
      rw [if_neg (Fin.castSucc_lt_last i).ne', inv_eq_one, mul_eq_one_iff_inv_eq, eq_comm]
      have h : (capExcept g i.castSucc ∘ fun j : Fin m =>
          (FreeGroup.of (Sum.inr j) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m))) =
          fun j => if j = i then (orientableWord g)⁻¹ else 1 :=
        funext fun j => by simp [capExcept]
      rw [h, prod_ofFn_eq_single i fun k hk => if_neg hk, if_pos rfl]

theorem capAll_peripheralWord (k : Fin (m + 1)) : capAll g m (peripheralWord g m k) = 1 := by
  rw [← mk_capExcept k, capExcept_peripheralWord, if_pos rfl, map_inv,
    PresentedGroup.one_of_mem (Set.mem_singleton _), inv_one]

/-- The product of all peripheral words is a product of commutators. -/
theorem prod_peripheralWord_mem_commutator (g m : ℕ) :
    (List.ofFn (peripheralWord g m)).prod ∈ commutator (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) := by
  have hW : FreeGroup.map Sum.inl (surfaceRelator g) ∈
      commutator (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) := by
    rw [surfaceRelator, map_list_prod, List.map_ofFn]
    refine list_prod_mem fun z hz => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    rw [Function.comp_apply, ← commutatorElement_def, map_commutatorElement, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    peripheralWord_last]
  simp only [peripheralWord_castSucc, mul_inv_rev]
  rw [mul_inv_cancel_left]
  exact inv_mem hW

/-- What capping all circles but one kills is generated by the capped circles. -/
theorem mul_handleHom_mem {i : Fin (m + 1)} {N : Subgroup (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m))}
    [N.Normal] (hN : ∀ k, k ≠ i → peripheralWord g m k ∈ N)
    (x : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) :
    x * (handleHom g m (capExcept g i x))⁻¹ ∈ N := by
  have h : (QuotientGroup.mk' N).comp ((handleHom g m).comp (capExcept g i)) =
      QuotientGroup.mk' N := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rcases a with a | j
    · simp [capExcept, handleHom]
    simp only [MonoidHom.comp_apply, capExcept, FreeGroup.lift_apply_of, Sum.elim_inr]
    by_cases hj : j.castSucc = i
    · subst hj
      -- the last word ties the kept circle to the handles
      rw [if_pos rfl, map_inv, map_inv, handleHom_orientableWord]
      have hlast := hN (Fin.last m) (Fin.castSucc_lt_last j).ne'
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, peripheralWord_last, map_inv,
        inv_eq_one, map_mul, mul_eq_one_iff_inv_eq] at hlast
      rw [hlast, map_list_prod, List.map_ofFn, prod_ofFn_eq_single j fun k hk => ?_]
      · rfl
      · refine (QuotientGroup.eq_one_iff _).2 ?_
        have := hN _ fun e => hk (Fin.castSucc_inj.1 e)
        rwa [peripheralWord_castSucc] at this
    · rw [if_neg hj, map_one, map_one]
      have := hN _ hj
      rw [peripheralWord_castSucc] at this
      exact ((QuotientGroup.eq_one_iff _).2 this).symm
  have hx := DFunLike.congr_fun h x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at hx
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hx, mul_inv_cancel]

/-- What capping all circles kills is generated by the circles. -/
theorem ker_capAll_le :
    (capAll g m).ker ≤ Subgroup.normalClosure (Set.range (peripheralWord g m)) := by
  intro x hx
  set N := Subgroup.normalClosure (Set.range (peripheralWord g m))
  have h := mul_handleHom_mem (i := Fin.last m) (N := N)
    (fun k _ => Subgroup.subset_normalClosure (Set.mem_range_self k)) x
  have hW : Subgroup.normalClosure {orientableWord g} ≤ N.comap (handleHom g m) := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    have h' := mul_handleHom_mem (i := Fin.last m) (N := N)
      (fun k _ => Subgroup.subset_normalClosure (Set.mem_range_self k))
      (peripheralWord g m (Fin.last m))
    rw [capExcept_peripheralWord, if_pos rfl, map_inv, inv_inv] at h'
    exact (Subgroup.mul_mem_cancel_left _
      (Subgroup.subset_normalClosure (Set.mem_range_self _))).1 h'
  have hk := hW (PresentedGroup.mk_eq_one_iff.1
    (((mk_capExcept (Fin.last m) x).trans hx : PresentedGroup.mk _ _ = 1)))
  simpa using mul_mem h (Subgroup.mem_comap.1 hk)

/-- **Two copies glued along one circle with the others capped.**  A group generated by two images
of a bordered surface group that agree on a circle of each, and universal as such, modulo the
other circles is the group of two copies of a surface joined along one circle, and maps to the
free product of the closed surface groups as the capping does on each copy. -/
theorem exists_doubledCapped {P : Type} [Group P] {D : Type} [Group D]
    (Φ : D ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) {c : Fin (m + 1) → D}
    (hc : ∀ k, Φ (c k) = peripheralWord g m k) (iB iA : D →* P) (a b : Fin (m + 1))
    (hglue : iB (c a) = iA (c b)) (hgen : iB.range ⊔ iA.range = ⊤)
    (hext : ∀ {H : Type} [Group H] (fB fA : D →* H), fB (c a) = fA (c b) →
      ∃ f : P →* H, f.comp iB = fB ∧ f.comp iA = fA)
    (K : Subgroup P) [K.Normal]
    (hK : K = Subgroup.normalClosure ((fun k => iB (c k)) '' {a}ᶜ ∪ (fun k => iA (c k)) '' {b}ᶜ)) :
    ∃ (θB : FreeGroup ((Fin g × Fin 2) ⊕ (Fin g × Fin 2)) →* P ⧸ K)
      (p : P ⧸ K →* Coprod (PresentedGroup {orientableWord g})
        (PresentedGroup {orientableWord g})),
      Surjective θB ∧ θB.ker = Subgroup.normalClosure {doubledRelator g} ∧
      p.comp (θB.comp (FreeGroup.map Sum.inl)) =
        Coprod.inl.comp (PresentedGroup.mk {orientableWord g}) ∧
      p.comp (θB.comp (FreeGroup.map Sum.inr)) =
        Coprod.inr.comp (PresentedGroup.mk {orientableWord g}) ∧
      (∀ d, p (iB d) = Coprod.inl (capAll g m (Φ d))) ∧
      (∀ d, p (iA d) = Coprod.inr (capAll g m (Φ d))) ∧
      (QuotientGroup.mk' K (iB (c a)) = (θB (FreeGroup.map Sum.inl (orientableWord g)))⁻¹) := by
  let σ : FreeGroup (Fin g × Fin 2) →* D := Φ.symm.toMonoidHom.comp (handleHom g m)
  have hσ : ∀ i x, capExcept g i (Φ (σ x)) = x := fun i x => by
    simp [σ, capExcept_handleHom]
  set π := QuotientGroup.mk' K
  -- on each copy the group only sees the handles
  have hred : ∀ (f : D →* P) (i : Fin (m + 1)), (∀ k, k ≠ i → f (c k) ∈ K) →
      ∀ d, π (f d) = π (f (σ (capExcept g i (Φ d)))) := fun f i hf d => by
    have := (inferInstance : K.Normal).comap f
    have h := mul_handleHom_mem (i := i) (N := (K.comap f).comap Φ.symm.toMonoidHom)
      (fun k hk => by
        show f (Φ.symm _) ∈ K
        rw [← hc k, Φ.symm_apply_apply]
        exact hf k hk) (Φ d)
    rw [Subgroup.mem_comap, Subgroup.mem_comap] at h
    have h' : π (f (Φ.symm.toMonoidHom (Φ d * (handleHom g m (capExcept g i (Φ d)))⁻¹))) = 1 :=
      (QuotientGroup.eq_one_iff _).2 h
    simpa [map_mul, map_inv, σ, mul_inv_eq_one] using h'
  have hB : ∀ d, π (iB d) = π (iB (σ (capExcept g a (Φ d)))) := hred iB a fun k hk =>
    hK ▸ Subgroup.subset_normalClosure (Or.inl ⟨k, hk, rfl⟩)
  have hA : ∀ d, π (iA d) = π (iA (σ (capExcept g b (Φ d)))) := hred iA b fun k hk =>
    hK ▸ Subgroup.subset_normalClosure (Or.inr ⟨k, hk, rfl⟩)
  let θB : FreeGroup ((Fin g × Fin 2) ⊕ (Fin g × Fin 2)) →* P ⧸ K :=
    FreeGroup.lift (Sum.elim (fun x => π (iB (σ (FreeGroup.of x))))
      fun x => π (iA (σ (FreeGroup.of x))))
  have hl : θB.comp (FreeGroup.map Sum.inl) = π.comp (iB.comp σ) :=
    FreeGroup.ext_hom _ _ fun x => by simp [θB]
  have hr : θB.comp (FreeGroup.map Sum.inr) = π.comp (iA.comp σ) :=
    FreeGroup.ext_hom _ _ fun x => by simp [θB]
  have hl' : ∀ x, θB (FreeGroup.map Sum.inl x) = π (iB (σ x)) := DFunLike.congr_fun hl
  have hr' : ∀ x, θB (FreeGroup.map Sum.inr x) = π (iA (σ x)) := DFunLike.congr_fun hr
  set W := orientableWord g
  have hWa : π (iB (c a)) = (θB (FreeGroup.map Sum.inl W))⁻¹ := by
    rw [hB, hc, capExcept_peripheralWord, if_pos rfl, hl', ← map_inv, ← map_inv, ← map_inv]
  have hWb : π (iA (c b)) = (θB (FreeGroup.map Sum.inr W))⁻¹ := by
    rw [hA, hc, capExcept_peripheralWord, if_pos rfl, hr', ← map_inv, ← map_inv, ← map_inv]
  have hrel : θB (doubledRelator g) = 1 := by
    rw [doubledRelator, map_mul, map_inv, ← hWb, ← hglue, hWa, mul_inv_cancel]
  have hs : Surjective θB := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective K), MonoidHom.range_eq_map π,
      ← hgen, Subgroup.map_sup, sup_le_iff]
    constructor <;> rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    exacts [⟨_, (hl' _).trans (hB d).symm⟩, ⟨_, (hr' _).trans (hA d).symm⟩]
  -- and back
  let q := PresentedGroup.mk {doubledRelator g}
  let fB : D →* PresentedGroup {doubledRelator g} :=
    q.comp ((FreeGroup.map Sum.inl).comp ((capExcept g a).comp Φ.toMonoidHom))
  let fA : D →* PresentedGroup {doubledRelator g} :=
    q.comp ((FreeGroup.map Sum.inr).comp ((capExcept g b).comp Φ.toMonoidHom))
  obtain ⟨Ψ, hΨB, hΨA⟩ := hext fB fA (by
    simp only [fB, fA, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hc,
      capExcept_peripheralWord, if_true, map_inv, inv_inj]
    have h : q (FreeGroup.map Sum.inl W * (FreeGroup.map Sum.inr W)⁻¹) = 1 :=
      PresentedGroup.one_of_mem rfl
    rwa [map_mul, map_inv, mul_inv_eq_one] at h)
  have hKΨ : K ≤ Ψ.ker := by
    rw [hK]
    refine Subgroup.normalClosure_le_normal (Set.union_subset ?_ ?_) <;> rintro _ ⟨k, hk, rfl⟩ <;>
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
    · rw [← MonoidHom.comp_apply, hΨB]
      simp [fB, hc, capExcept_peripheralWord, show k ≠ a from hk]
    · rw [← MonoidHom.comp_apply, hΨA]
      simp [fA, hc, capExcept_peripheralWord, show k ≠ b from hk]
  let Ψ' : P ⧸ K →* PresentedGroup {doubledRelator g} := QuotientGroup.lift K Ψ hKΨ
  have hback : Ψ'.comp θB = q := FreeGroup.ext_hom _ _ fun x => by
    rcases x with x | x
    · show Ψ' (θB (FreeGroup.of (Sum.inl x))) = _
      rw [show θB (FreeGroup.of (Sum.inl x)) = π (iB (σ (FreeGroup.of x))) by simp [θB]]
      show Ψ (iB _) = _
      rw [← MonoidHom.comp_apply, hΨB]
      simp [fB, hσ]
    · show Ψ' (θB (FreeGroup.of (Sum.inr x))) = _
      rw [show θB (FreeGroup.of (Sum.inr x)) = π (iA (σ (FreeGroup.of x))) by simp [θB]]
      show Ψ (iA _) = _
      rw [← MonoidHom.comp_apply, hΨA]
      simp [fA, hσ]
  have hker : θB.ker = Subgroup.normalClosure {doubledRelator g} :=
    le_antisymm (fun x hx => PresentedGroup.mk_eq_one_iff.1 (by
      show q x = 1
      rw [← hback, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hrel))
  -- the map to the free product
  set C := PresentedGroup {orientableWord g}
  obtain ⟨p₀, hp₀B, hp₀A⟩ := hext
    ((Coprod.inl : C →* Coprod C C).comp ((capAll g m).comp Φ.toMonoidHom))
    ((Coprod.inr : C →* Coprod C C).comp ((capAll g m).comp Φ.toMonoidHom))
    (by simp [hc, capAll_peripheralWord])
  have hKp : K ≤ p₀.ker := by
    rw [hK]
    refine Subgroup.normalClosure_le_normal (Set.union_subset ?_ ?_) <;> rintro _ ⟨k, -, rfl⟩ <;>
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← MonoidHom.comp_apply]
    · rw [hp₀B]; simp [hc, capAll_peripheralWord]
    · rw [hp₀A]; simp [hc, capAll_peripheralWord]
  let p : P ⧸ K →* Coprod C C := QuotientGroup.lift K p₀ hKp
  have hpB : ∀ d, p (iB d) = Coprod.inl (capAll g m (Φ d)) := DFunLike.congr_fun hp₀B
  have hpA : ∀ d, p (iA d) = Coprod.inr (capAll g m (Φ d)) := DFunLike.congr_fun hp₀A
  have hσall : ∀ x, capAll g m (Φ (σ x)) = PresentedGroup.mk {orientableWord g} x := fun x => by
    rw [← mk_capExcept a, hσ]
  refine ⟨θB, p, hs, hker, ?_, ?_, hpB, hpA, hWa⟩
  · rw [hl]
    exact MonoidHom.ext fun x => (hpB _).trans (congrArg Coprod.inl (hσall x))
  · rw [hr]
    exact MonoidHom.ext fun x => (hpA _).trans (congrArg Coprod.inr (hσall x))

end Manifold3.CyclicSurgery.Tower
