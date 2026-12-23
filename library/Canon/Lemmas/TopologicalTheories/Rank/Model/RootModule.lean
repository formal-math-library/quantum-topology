/-
The Alexander module over the complex numbers of a surgery on the closed braid of the model.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalFour.InfiniteRank.Model.BraidModule

/-!
# The root module of a quotient of the braid group

The group of the braid of `8₂₀` has crossed homomorphisms, over the degree and with values in a
module over `ℂ[ℤ]`, that are determined on the kernel of the degree by the value at `x₀ x₁⁻¹`,
which is killed by `p²`, where `p = t - 1 + t⁻¹`.  As `t - 1` is invertible modulo `p²`, they
factor through a quotient by an element of degree zero that commutes with one of degree one.

## Main results

* `FarTopology.Rank.hasCyclicRootModule_of_surjective`: the module of such a quotient.
-/

open LaurentPolynomial Multiplicative SemidirectProduct TopologicalFour.InfiniteRank.Model

noncomputable section

namespace FarTopology.Rank

/-- The complex group ring of the integers, as a ring over the integral Laurent polynomials. -/
def laurentMap : ℤ[T;T⁻¹] →+* MonoidAlgebra ℂ (Multiplicative ℤ) :=
  LaurentPolynomial.eval₂ (Int.castRingHom _)
    (Units.map (MonoidAlgebra.of ℂ (Multiplicative ℤ)) (toUnits (ofAdd (1 : ℤ))))

/-- The variable goes to the generator of the infinite cyclic group. -/
theorem laurentMap_T (n : ℤ) : laurentMap (T n) = MonoidAlgebra.single (ofAdd n) 1 := by
  rw [laurentMap, eval₂_T, ← map_zpow, ← map_zpow, Units.coe_map, ← ofAdd_zsmul, smul_eq_mul,
    mul_one]
  rfl

/-- The root polynomial goes to the root element. -/
theorem laurentMap_rootPoly : laurentMap rootPoly = rootElement := by
  rw [rootPoly, map_sub, map_add, map_one, laurentMap_T, laurentMap_T, rootElement]
  abel

section

variable {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]

/-- The values at the generators after a word move with a common translation. -/
theorem wordValue_add_const {n : ℕ} (w : List (Fin (n - 1) × Bool)) (a : Fin n → A) (v : A) :
    wordValue w (fun k => a k + v) = fun k => wordValue w a k + v := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    funext k
    simp only [wordValue, ih, letterValue]
    split_ifs <;> module

/-- A root of `t - 1` or of `t⁻¹ - 1` that is killed by `p²` is zero. -/
theorem eq_zero_of_T_smul_eq_self {x : A} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hx : (T ε : ℤ[T;T⁻¹]) • x = x) (hp : rootPoly ^ 2 • x = 0) : x = 0 := by
  have h : ∀ δ : ℤ, δ = 1 ∨ δ = -1 → (T δ : ℤ[T;T⁻¹]) • x = x := by
    rintro δ (rfl | rfl) <;> rcases hε with rfl | rfl <;> first
      | exact hx
      | (nth_rw 1 [← hx]; rw [smul_smul, ← T_add]; norm_num)
  have hpx : rootPoly • x = x := by
    rw [rootPoly, sub_smul, add_smul, h 1 (.inl rfl), h (-1) (.inr rfl), one_smul]
    abel
  rwa [pow_two, mul_smul, hpx, hpx] at hp

/-- A homomorphism of the group of the braid to the group of values that has meridian values on
the generators is controlled by the difference of the first two values. -/
theorem hom_values_of_braid (F : BraidGroupOf →* Values A)
    (hF : SemidirectProduct.rightHom.comp F = degree) :
    (rootPoly ^ 2 • ((F (generatorLoop : BraidGroupOf)).left.toAdd) = 0) ∧
      ((F (generatorLoop : BraidGroupOf)).left.toAdd = 0 →
        ∀ g, degree g = 1 → (F g).left.toAdd = 0) := by
  set a : Fin 3 → A := fun k => (F (PresentedGroup.of k)).left.toAdd with ha
  have hof : ∀ k, F (PresentedGroup.of k) = meridianValue (a k) := fun k =>
    SemidirectProduct.ext rfl ((DFunLike.congr_fun hF _).trans (degree_of k))
  have hfix : wordValue braidWord a = a := by
    funext k
    have hhom : F.comp (PresentedGroup.mk _) = FreeGroup.lift fun j => meridianValue (a j) :=
      FreeGroup.ext_hom _ _ fun j => (hof j).trans (FreeGroup.lift_apply_of).symm
    have hr : F (PresentedGroup.mk _ (Braid.artinRelator braidWord k)) = 1 := by
      rw [PresentedGroup.one_of_mem (Set.mem_range_self k), map_one]
    rw [← MonoidHom.comp_apply, hhom, Braid.artinRelator, map_mul, map_inv,
      FreeGroup.lift_apply_of, inv_mul_eq_one, lift_artinWordEquiv] at hr
    exact (congrArg (fun x : Values A => x.left.toAdd) hr).symm
  set b : Fin 3 → A := ![a 0 - a 1, 0, a 2 - a 1] with hb
  have hab : (fun k => b k + a 1) = a := by
    funext k; fin_cases k <;> simp [hb]
  have hbfix : wordValue braidWord b = b := by
    funext k
    have h := congrFun (wordValue_add_const braidWord b (a 1)) k
    rw [hab, hfix, ← congrFun hab k] at h
    exact (add_right_cancel h).symm
  obtain ⟨hb2, hu⟩ := (wordValue_braidWord_iff _ _).1 hbfix
  have hloop : (F (generatorLoop : BraidGroupOf)).left.toAdd = a 0 - a 1 := by
    simp [generatorLoop, hof, meridianValue, sub_eq_add_neg]
  rw [hloop]
  refine ⟨hu, fun h0 g hg => ?_⟩
  have hconst : ∀ k, a k = a 1 := fun k => by
    fin_cases k
    exacts [sub_eq_zero.1 h0, rfl, sub_eq_zero.1 (hb2.trans (by rw [h0, smul_zero, neg_zero]))]
  have hz : F = (zpowersHom _ (meridianValue (a 1))).comp degree := PresentedGroup.ext fun k => by
    rw [hof, hconst, MonoidHom.comp_apply, degree_of, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rw [hz, MonoidHom.comp_apply, hg, map_one]
  rfl

end

/-- **The module of a quotient of the braid group.** If the fundamental group is a quotient of
the group of the braid by an element of degree zero that commutes with one of degree `± 1`, and
the class of `α` is the image of `x₀ x₁⁻¹`, then the Alexander module is cyclic on `α` with
annihilator `p²`. -/
theorem hasCyclicRootModule_of_surjective {M : Type} [TopologicalSpace M] (α : C(Circle, M))
    (q : BraidGroupOf →* FundamentalGroup M (α 1)) (hq : Function.Surjective q)
    (hα : q (generatorLoop : BraidGroupOf) = loopClass α) (l μ : BraidGroupOf)
    (hl : degree l = 1) (hμ : toAdd (degree μ) = 1 ∨ toAdd (degree μ) = -1) (hc : μ * l = l * μ)
    (hker : q.ker ≤ Subgroup.normalClosure {l}) :
    HasCyclicRootModule M α := by
  have hdker : q.ker ≤ degree.ker :=
    hker.trans (Subgroup.normalClosure_le_normal (by simpa using hl))
  set d := q.liftOfSurjective hq ⟨degree, hdker⟩ with hd
  have hdq : ∀ x, d (q x) = degree x := fun x =>
    q.liftOfRightInverse_comp_apply _ _ ⟨degree, hdker⟩ x
  refine ⟨d, fun n => ⟨q (PresentedGroup.of (0 : Fin 3) ^ n.toAdd), ?_⟩, ?_, ?_, ?_⟩
  · rw [hdq]; exact toAdd.injective (by simp)
  · rw [← hα, hdq]; exact generatorLoop.2
  · intro A _ _ c hcr
    let _ : Module ℤ[T;T⁻¹] A := Module.compHom A laurentMap
    have hsmul : ∀ (p : ℤ[T;T⁻¹]) (x : A), p • x = laurentMap p • x := fun _ _ => rfl
    let F₀ : FundamentalGroup M (α 1) →* Values A := MonoidHom.mk' (fun g => ⟨ofAdd (c g), d g⟩)
      fun g h => SemidirectProduct.ext (toAdd.injective (by
        rw [hcr, mul_left, toAdd_mul, Alexander.tAut_apply]
        simp [hsmul, laurentMap_T])) (map_mul d g h)
    obtain ⟨h₁, h₂⟩ := hom_values_of_braid (F₀.comp q) (MonoidHom.ext fun x => hdq x)
    rw [MonoidHom.comp_apply, hα] at h₁ h₂
    refine ⟨?_, fun h0 g hg => ?_⟩
    · rw [← laurentMap_rootPoly, ← map_mul, ← pow_two]
      exact h₁
    · obtain ⟨x, rfl⟩ := hq g
      exact h₂ h0 x (hdq x ▸ hg)
  · set I := Ideal.span {rootElement * rootElement}
    set A := MonoidAlgebra ℂ (Multiplicative ℤ) ⧸ I
    let _ : Module ℤ[T;T⁻¹] A := Module.compHom A laurentMap
    have hsmul : ∀ (p : ℤ[T;T⁻¹]) (x : A), p • x = laurentMap p • x := fun _ _ => rfl
    have hpp : ∀ x : A, rootPoly ^ 2 • x = 0 := fun x => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I x
      rw [hsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pow_two, map_mul,
        laurentMap_rootPoly]
      exact I.mul_mem_right y (Ideal.mem_span_singleton_self _)
    set one : A := Submodule.Quotient.mk 1 with hone
    set a : Fin 3 → A := ![one, 0, -(rootPoly • one)]
    have hfix : wordValue braidWord a = a :=
      (wordValue_braidWord_iff _ _).2 ⟨rfl, hpp one⟩
    let f : BraidGroupOf →* Values A :=
      PresentedGroup.toGroup (f := fun k => meridianValue (a k)) (by
        rintro _ ⟨k, rfl⟩
        rw [Braid.artinRelator, map_mul, map_inv, FreeGroup.lift_apply_of, inv_mul_eq_one,
          lift_artinWordEquiv, hfix])
    have hfr : ∀ x, (f x).right = degree x := fun x => DFunLike.congr_fun
      (show SemidirectProduct.rightHom.comp f =
        TopologicalFour.InfiniteRank.Model.degree from
        PresentedGroup.ext fun k => by simp [f, meridianValue]) x
    have hfl : f l = 1 := by
      refine SemidirectProduct.ext (toAdd.injective ?_) (by rw [hfr, hl]; rfl)
      refine eq_zero_of_T_smul_eq_self hμ ?_ (hpp _)
      have h := congrArg (fun x => (f x).left.toAdd) hc
      simp only [map_mul, mul_left, toAdd_mul, Alexander.tAut_apply, toAdd_ofAdd, hfr, hl,
        toAdd_one, T_zero, one_smul] at h
      rw [add_comm (f l).left.toAdd] at h
      exact add_left_cancel h
    have hfker : q.ker ≤ f.ker :=
      hker.trans (Subgroup.normalClosure_le_normal (by simpa using hfl))
    set Φ := q.liftOfSurjective hq ⟨f, hfker⟩
    have hΦq : ∀ x, Φ (q x) = f x := fun x =>
      q.liftOfRightInverse_comp_apply _ _ ⟨f, hfker⟩ x
    refine ⟨fun g => (Φ g).left.toAdd, fun g h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hq g
      simp only
      rw [map_mul, hΦq, hdq, mul_left, toAdd_mul, Alexander.tAut_apply, toAdd_ofAdd, hfr, hsmul,
        laurentMap_T]
      rfl
    · rw [← hα]
      show (Φ (q (generatorLoop : BraidGroupOf))).left.toAdd = _
      rw [hΦq]
      show _ = one
      simp [f, generatorLoop, meridianValue, a]

end FarTopology.Rank

end
