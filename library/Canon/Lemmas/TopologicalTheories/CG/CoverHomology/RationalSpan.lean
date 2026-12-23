/-
Rational rank of the homology of infinite cyclic coverings.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.OpenCover

/-!
# Ranks of infinite cyclic coverings from rational homology of the base

Let `E` be an infinite cyclic covering of `Y` with shift finitely generated homology.  If the
projection of every class of degree one is a torsion class, a polynomial not zero at `1` kills
`H₁(E)`; if moreover `b` classes span `H₂(Y)` rationally, such a polynomial moves `H₂(E)` into the
span of the translates of `b` classes.  Spans over two open sets combine over their union.

## Main definitions

* `FarTopology.CG.translateSpan`: the span of the translates of some classes.

## Main results

* `FarTopology.CG.exists_kill_of_isTorsion_proj`, `FarTopology.CG.exists_translateSpan_of_rational`.
* `FarTopology.CG.exists_translateSpan_of_openCover`: two open sets.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering CassonGordon Polynomial Set
open scoped Polynomial

noncomputable section

namespace FarTopology.CG

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- The span of the translates of some classes. -/
def translateSpan {ι : Type*} {k : ℕ} (c : ι → (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))) : AddSubgroup ((((singularHomologyFunctor
          (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))) :=
  AddSubgroup.closure (range fun v : ι × ℤ => shiftHom (deck hp v.2) k (c v.1))

/-- Deck transformations compose on homology. -/
theorem shiftHom_deck_deck (i j : ℤ) (k : ℕ) (x : (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))) :
    shiftHom (deck hp i) k (shiftHom (deck hp j) k x) = shiftHom (deck hp (i + j)) k x := by
  have e : TopCat.ofHom (deck hp j) ≫ TopCat.ofHom (deck hp i) = TopCat.ofHom (deck hp
      (i + j)) := by
    ext y
    exact (add_vadd i j y).symm
  have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).map f).hom x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- The span of the translates is stable. -/
theorem isShiftStable_translateSpan {ι : Type*} {k : ℕ} (c : ι → (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))) :
    (translateSpan hp c).IsShiftStable (shiftHom (deck hp 1) k) := by
  let sh : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) := shiftHom (deck hp 1) k
  have himg : (translateSpan hp c).map sh = translateSpan hp c := by
    simp only [translateSpan, AddMonoidHom.map_closure]
    rw [← range_comp]
    refine congrArg AddSubgroup.closure (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨⟨l, j⟩, rfl⟩
      exact ⟨(l, 1 + j), (shiftHom_deck_deck hp 1 j k (c l)).symm⟩
    · rintro ⟨⟨l, j⟩, rfl⟩
      refine ⟨(l, j - 1), (shiftHom_deck_deck hp 1 _ k (c l)).trans ?_⟩
      rw [add_sub_cancel]
  intro x
  conv_lhs => rw [← himg]
  exact AddSubgroup.mem_map_iff_mem (f := sh) (bijective_shiftHom_deck hp k).1

/-- **A uniform multiple.**  If a multiple of each element lies in a stable subgroup plus the image
of `t - 1`, a polynomial not zero at `1` moves every element into the subgroup. -/
theorem exists_aeval_mem_of_rational {G : Type*} [AddCommGroup G] {t : AddMonoid.End G}
    (ht : Function.Bijective t) (hfg : (⊤ : AddSubgroup G).IsShiftFG t) {N : AddSubgroup G}
    (hN : N.IsShiftStable t)
    (h : ∀ x : G, ∃ m : ℤ, m ≠ 0 ∧ ∃ z ∈ N, ∃ v, m • x = z + (t v - v)) :
    ∃ P : ℤ[X], P.eval 1 ≠ 0 ∧ ∀ x, aeval t P x ∈ N := by
  classical
  obtain ⟨s, hs⟩ := id hfg
  choose m hm z hz v hv using h
  set M : ℤ := ∏ x ∈ s, m x with hMdef
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hm x
  let A : AddSubgroup G :=
    { carrier := {x | ∃ z ∈ N, ∃ v, M • x = z + (t v - v)}
      zero_mem' := ⟨0, zero_mem _, 0, by rw [zsmul_zero, map_zero, sub_zero, add_zero]⟩
      add_mem' := fun {a b} ⟨z, hz, v, hv⟩ ⟨z', hz', v', hv'⟩ =>
        ⟨z + z', add_mem hz hz', v + v', by rw [zsmul_add, hv, hv', map_add]; abel⟩
      neg_mem' := fun {a} ⟨z, hz, v, hv⟩ =>
        ⟨-z, neg_mem hz, -v, by rw [zsmul_neg, hv, map_neg]; abel⟩ }
  let f : G →+ G := t
  have hA : A.IsShiftStable t := fun x => by
    constructor
    · rintro ⟨z, hz, v, hv⟩
      obtain ⟨z', rfl⟩ := ht.2 z
      obtain ⟨v', rfl⟩ := ht.2 v
      refine ⟨z', (hN z').1 hz, v', ht.1 ?_⟩
      show f (M • x) = f (z' + (f v' - v'))
      rw [map_zsmul, map_add, map_sub]
      exact hv
    · rintro ⟨z, hz, v, hv⟩
      refine ⟨t z, (hN z).2 hz, t v, ?_⟩
      show M • f x = f z + (f (f v) - f v)
      rw [← map_zsmul, show M • x = z + (f v - v) from hv, map_add, map_sub]
  have hall : ∀ x, x ∈ A := fun x => hs A hA (fun y hy => by
    refine ⟨(∏ w ∈ s.erase y, m w) • z y, zsmul_mem (hz y) _, (∏ w ∈ s.erase y, m w) • v y, ?_⟩
    rw [hMdef, ← Finset.prod_erase_mul s m (Finset.mem_coe.1 hy), mul_smul, hv, map_zsmul,
      zsmul_add, zsmul_sub]) (AddSubgroup.mem_top x)
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (M.natAbs + 1)
  have := Fact.mk hqp
  obtain ⟨P, hP, hP'⟩ := exists_aeval_mem_of_sub_one q ht hfg hN (m := M)
    (fun hd => by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hM) (Int.natCast_dvd.1 hd)
      omega) fun x => hall x
  exact ⟨P, fun h0 => hP (by rw [h0]; exact dvd_zero _), hP'⟩

variable (hfg : ∀ k, (⊤ : AddSubgroup ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)))).IsShiftFG (shiftHom (deck hp 1) k))
  (h₁ : ∀ x : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)), ∃ m : ℤ, m ≠ 0 ∧
    m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (proj hp))).hom x = 0)

include hfg h₁ in
/-- **Degree one.** -/
theorem exists_kill_of_isTorsion_proj :
    ∃ P : ℤ[X], P.eval 1 ≠ 0 ∧ ∀ x, aeval (shiftHom (deck hp 1) 1) P x = 0 := by
  have hN : (⊥ : AddSubgroup ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)))).IsShiftStable (shiftHom (deck hp 1) 1) := fun x => by
    rw [AddSubgroup.mem_bot, AddSubgroup.mem_bot]
    exact map_eq_zero_iff _ (bijective_shiftHom_deck hp 1).1
  obtain ⟨P, hP, hP'⟩ := exists_aeval_mem_of_rational (bijective_shiftHom_deck hp 1) (hfg 1) hN
    fun x => by
    obtain ⟨m, hm, hmx⟩ := h₁ x
    obtain ⟨z, rfl⟩ := classHom_surjective 0 x
    have hz : chainPush (proj hp) 1 z.1 ∈ (chainD Y 0).ker :=
      chainPush_mem_ker _ (AddMonoidHom.mem_ker.1 z.2)
    rw [classHom_chainPush (proj hp) 0 z hz, ← map_zsmul] at hmx
    obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero hmx
    obtain ⟨W, hW⟩ := surjective_singularChainMap_proj hp 2 w
    obtain ⟨v, hv⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hp 1
      (m • z.1 - chainD E 1 W) (by
        show chainPush (proj hp) 1 _ = 0
        rw [map_sub, chainPush_chainD, show chainPush (proj hp) 2 W = _ from hW, map_zsmul, hw]
        exact sub_self _)
    have hv0 : v ∈ (chainD E 0).ker := eq_zero_of_singularChainMap_deck_eq hp _ _ (by
      have h := congrArg (chainD E 0) hv
      rw [map_sub, map_sub, map_zsmul, chainD_chainD, AddMonoidHom.mem_ker.1 z.2, zsmul_zero,
        sub_zero] at h
      exact (chainPush_chainD (deck hp 1) 0 v).trans (sub_eq_zero.1 h.symm))
    have hsv := chainPush_mem_ker (deck hp 1) (AddMonoidHom.mem_ker.1 hv0)
    refine ⟨m, hm, 0, zero_mem _, classHom E 0 ⟨v, hv0⟩, ?_⟩
    rw [zero_add (shiftHom (deck hp 1) 1 _ - _),
      show shiftHom (deck hp 1) 1 (classHom E 0 ⟨v, hv0⟩) = classHom E 0 ⟨_, hsv⟩ from
        classHom_chainPush _ 0 ⟨v, hv0⟩ hsv, ← map_sub, ← map_zsmul, ← sub_eq_zero, ← map_sub]
    refine classHom_eq_zero_of_chainD_eq (w := W) ?_
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul]
    rw [← show m • z.1 - chainD E 1 W = chainPush (deck hp 1) 1 v - v from hv]
    abel
  exact ⟨P, hP, fun x => AddSubgroup.mem_bot.1 (hP' x)⟩

include hfg h₁ in
/-- **Degree two.** -/
theorem exists_translateSpan_of_rational {b : ℕ} (g : Fin b → (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)))
    (hg : ∀ y, ∃ l : ℤ, l ≠ 0 ∧ ∃ a : Fin b → ℤ, l • y = ∑ i, a i • g i) :
    ∃ (F : ℤ[X]) (c : Fin b → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))), F.eval 1 ≠ 0 ∧
      ∀ x, aeval (shiftHom (deck hp 1) 2) F x ∈ translateSpan hp c := by
  obtain ⟨P₁, hP₁, hP₁'⟩ := exists_kill_of_isTorsion_proj hp hfg h₁
  have hkill : ∀ x, chainD E 0 x = 0 →
      ∃ w, chainD E 1 w = aeval (chainShift (deck hp 1) 1) P₁ x := fun x hx =>
    exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, by
      rw [AddMonoidHom.mem_ker, chainD_aeval, hx, map_zero]⟩)
      ((classHom_aeval (deck hp 1) P₁ 0 ⟨x, hx⟩ _).trans (hP₁' _))
  choose ζ hζ using fun i => classHom_surjective 1 (g i)
  choose c hc hcπ using fun i => exists_cycle_lift hp hkill (ζ i).1 (ζ i).2
  let c' : Fin b → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) := fun i => classHom E 1 ⟨c i, hc i⟩
  have hle : translatesClasses hp hc ≤ translateSpan hp c' := by
    simp only [translatesClasses, AddMonoidHom.map_closure]
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact AddSubgroup.subset_closure ⟨v, classHom_chainPush (deck hp v.2) 1 ⟨c v.1, hc v.1⟩ _⟩
  obtain ⟨P₂, hP₂, hP₂'⟩ := exists_aeval_mem_of_rational (bijective_shiftHom_deck hp 2) (hfg 2)
    (isShiftStable_translateSpan hp c') fun x => by
    obtain ⟨l, hl, a, ha⟩ := hg ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x)
    obtain ⟨z, hz, v, hv⟩ := exists_zsmul_eq_add_sub hp hc hcπ (x := l • x) ⟨a, by
      rw [map_zsmul, ha]
      exact Finset.sum_congr rfl fun i _ => by rw [hζ]⟩
    exact ⟨P₁.eval 1 * l, mul_ne_zero hP₁ hl, z, hle hz, v, by rw [mul_smul, hv]⟩
  exact ⟨P₂, c', hP₂, hP₂'⟩

omit hfg h₁

/-- **Two open sets.**  Spans over two open sets and a polynomial killing the previous degree over
their intersection give one over the union. -/
theorem exists_translateSpan_of_openCover {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) {k a b : ℕ} {FN FA FB : ℤ[X]} (cA : Fin a → (((singularHomologyFunctor
        (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)))
    (cB : Fin b → (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)))
    (hN : ∀ x, aeval (shiftOver hp (A ∩ B) k) FN x = 0)
    (hSA : ∀ x, overHom p A (k + 1) (aeval (shiftOver hp A (k + 1)) FA x) ∈ translateSpan hp cA)
    (hSB : ∀ x, overHom p B (k + 1) (aeval (shiftOver hp B (k + 1)) FB x) ∈ translateSpan hp cB)
    (x : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))) :
    aeval (shiftHom (deck hp 1) (k + 1)) (FA * FB * FN) x ∈
      translateSpan hp (Fin.append cA cB) := by
  refine aeval_mem_of_openCover hp hA hB hAB
    (fun s hs => (isShiftStable_translateSpan hp _ s).2 hs) hN (fun y => ?_) (fun y => ?_) x
  · refine AddSubgroup.closure_mono ?_ (hSA y)
    rintro _ ⟨⟨l, j⟩, rfl⟩
    exact ⟨(Fin.castAdd b l, j), by simp only [Fin.append_left]⟩
  · refine AddSubgroup.closure_mono ?_ (hSB y)
    rintro _ ⟨⟨l, j⟩, rfl⟩
    exact ⟨(Fin.natAdd a l, j), by simp only [Fin.append_right]⟩

end FarTopology.CG

end
