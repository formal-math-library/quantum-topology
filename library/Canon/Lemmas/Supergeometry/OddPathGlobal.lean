/-
Global functions on families of odd lines over a manifold.
-/
import Canon.Lemmas.Supergeometry.OddPathPoint
import Mathlib.Algebra.BigOperators.Fin

/-!
# The pullback of global functions along a family of odd lines

A family `P : S × ℝ^{0|1} → X` pulls a global smooth function `f` back to `f₀ + θ f₁`. This file
records how `f₀` and `f₁` behave under the operations on families, and that two functions on `S`
agree when they agree after multiplication by the `f₀` of bump functions around every point.

## Main definitions

* `Supermanifold.OddPath.monomial`: the product `f₀ g₁₁ ⋯ g_{k1}`.

## Main results

* `Supermanifold.OddPath.ext_of_const_mul`: equality of functions on `S` is local on `X`.
* `Supermanifold.OddPath.monomial_reparam`: monomials under a change of the odd coordinate.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Supermanifold

/-- A global function on a supermanifold is determined by its restrictions near the points. -/
theorem eq_of_locally {S : Supermanifold.{u}} {a b : S.functions ⊤}
    (h : ∀ x : S.space, ∃ V : Opens S.space, x ∈ V ∧
      S.restrict (le_top : V ≤ ⊤) a = S.restrict (le_top : V ≤ ⊤) b) : a = b := by
  choose V hxV hV using h
  have hi : (⊤ : Opens S.space) ≤ iSup V := fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩
  obtain ⟨c, -, hc⟩ := S.glue V (fun x => S.restrict le_top a)
    fun x y => by rw [S.restrict_restrict, S.restrict_restrict]
  have ha : S.restrict (le_top : iSup V ≤ ⊤) a = c := hc _ fun x => by rw [S.restrict_restrict]
  have hb : S.restrict (le_top : iSup V ≤ ⊤) b = c := hc _ fun x => by
    rw [S.restrict_restrict]
    exact (hV x).symm
  have key := congrArg (S.restrict hi) (ha.trans hb.symm)
  rwa [S.restrict_restrict, S.restrict_restrict, S.restrict_refl, S.restrict_refl] at key

/-- The pullback of global functions along a composite. -/
theorem Hom.onGlobal_comp_apply {L M N : Supermanifold.{u}} (g : Hom M N) (f : Hom L M)
    (a : N.functions ⊤) : (g.comp f).onGlobal a = f.onGlobal (g.onGlobal a) := by
  change L.restrict _ (f.pullback _ (g.pullback ⊤ a)) =
    L.restrict _ (f.pullback ⊤ (M.restrict _ (g.pullback ⊤ a)))
  rw [f.pullback_restrict, L.restrict_restrict]

/-- The pullback along the identity. -/
theorem Hom.onGlobal_id_apply {M : Supermanifold.{u}} (a : M.functions ⊤) :
    (Hom.id M).onGlobal a = a :=
  M.restrict_refl _ a

namespace OddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
  {S T : Supermanifold.{u}} (P : OddPath I X S) {k : ℕ}

/-- The pullback of a global function is even. -/
theorem parity_onGlobal (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (S.functions ⊤).parity (P.onGlobal f).const = (P.onGlobal f).const ∧
      (S.functions ⊤).parity (P.onGlobal f).coeff = -(P.onGlobal f).coeff :=
  ⟨P.parity_constGlobal f, P.parity_coeffGlobal f⟩

/-- A change of coordinate `θ ↦ ε θ + η` changes `f₀ + θ f₁` to `(f₀ + η f₁) + θ ε f₁`. -/
theorem reparam_onGlobal (g : SuperCommAlgebra.OddIsometry (S.functions ⊤))
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    ((P.reparam g).onGlobal f).const =
        (P.onGlobal f).const + g.translation * (P.onGlobal f).coeff ∧
      ((P.reparam g).onGlobal f).coeff = g.sign * (P.onGlobal f).coeff := by
  have hr : ∀ a : S.functions ⊤, S.restrict (TopHomClass.map_top (Opens.comap P.toContinuousMap)).ge
      (S.restrict le_top a) = a := fun a => by rw [S.restrict_restrict, S.restrict_refl]
  refine ⟨?_, ?_⟩
  · exact (map_add (S.restrict _).toAlgHom _ _).trans
      (congrArg₂ (· + ·) rfl ((map_mul (S.restrict _).toAlgHom _ _).trans
        (congrArg₂ (· * ·) (hr _) rfl)))
  · exact (map_mul (S.restrict _).toAlgHom _ _).trans (congrArg₂ (· * ·) (hr _) rfl)

/-- Base change pulls both coefficients back. -/
theorem comp_onGlobal (φ : Supermanifold.Hom T S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    ((P.comp φ).onGlobal f).const = φ.onGlobal (P.onGlobal f).const ∧
      ((P.comp φ).onGlobal f).coeff = φ.onGlobal (P.onGlobal f).coeff := by
  have hn : ∀ a,
      φ.onGlobal (S.restrict (TopHomClass.map_top (Opens.comap P.toContinuousMap)).ge a) =
      T.restrict (TopHomClass.map_top (Opens.comap (P.comp φ).toContinuousMap)).ge
        (φ.pullback (Opens.comap P.toContinuousMap ⊤) a) := fun a => by
    change T.restrict _ (φ.pullback ⊤ (S.restrict _ a)) = _
    rw [φ.pullback_restrict, T.restrict_restrict]
    rfl
  exact ⟨(hn _).symm, (hn _).symm⟩

/-- A function which is one on an open set pulls back to one over it. -/
theorem restrict_onGlobal_const_eq_one (V : Opens X) {f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯}
    (hf : ∀ x ∈ V, f x = 1) :
    S.restrict (le_top : Opens.comap P.toContinuousMap V ≤ ⊤) (P.onGlobal f).const = 1 := by
  have h := P.pullback_restrict (le_top : V ≤ ⊤) (toTop f)
  have e : restrictFunction I (le_top : V ≤ ⊤) (toTop f) = 1 :=
    ContMDiffMap.ext fun x => hf x.1 x.2
  rw [e, map_one] at h
  have h₀ := congrArg SuperCommAlgebra.ThetaPair.const h
  refine Eq.trans ?_ h₀.symm
  exact S.restrict_restrict _ _ _

/-- **Locality**: functions on `S` are equal when, around each point of `X`, they are equal
after multiplication by the pullback of a function which is one near the point. -/
theorem ext_of_const_mul {a b : S.functions ⊤}
    (h : ∀ x : X, ∃ f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, ⇑f =ᶠ[𝓝 x] 1 ∧
      (P.onGlobal f).const * a = (P.onGlobal f).const * b) : a = b := by
  refine eq_of_locally fun s => ?_
  obtain ⟨f, hf, hab⟩ := h (P.toContinuousMap s)
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 hf
  refine ⟨Opens.comap P.toContinuousMap ⟨V, hVo⟩, hsV, ?_⟩
  have key := congrArg (S.restrict (le_top : Opens.comap P.toContinuousMap ⟨V, hVo⟩ ≤ ⊤)).toAlgHom
    hab
  have h1 : (S.restrict (le_top : Opens.comap P.toContinuousMap ⟨V, hVo⟩ ≤ ⊤)).toAlgHom
      (P.onGlobal f).const = 1 := P.restrict_onGlobal_const_eq_one ⟨V, hVo⟩ fun x hx => hV x hx
  rwa [map_mul, map_mul, h1, one_mul, one_mul] at key

/-- The function `f₀ g₁₁ ⋯ g_{k1}` on `S`. -/
def monomial (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : S.functions ⊤ :=
  (P.onGlobal f).const * (List.ofFn fun i => (P.onGlobal (g i)).coeff).prod

/-- A monomial of the function zero is zero. -/
theorem monomial_zero (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : P.monomial 0 g = 0 := by
  rw [monomial, ← constGlobal_apply, map_zero]
  exact zero_mul _

/-- The parity of a monomial is that of its degree. -/
theorem parity_monomial (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (S.functions ⊤).parity (P.monomial f g) = ((-1 : ℝ) ^ k) • P.monomial f g := by
  have h : ∀ (j : ℕ) (g : Fin j → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      (S.functions ⊤).parity (List.ofFn fun i => (P.onGlobal (g i)).coeff).prod =
        ((-1 : ℝ) ^ j) • (List.ofFn fun i => (P.onGlobal (g i)).coeff).prod := by
    intro j
    induction j with
    | zero => intro g; simp
    | succ j ih =>
      intro g
      rw [List.ofFn_succ, List.prod_cons, map_mul, (P.parity_onGlobal _).2,
        ih fun i => g i.succ, mul_smul_comm, pow_succ, ← smul_smul, neg_one_smul, smul_neg,
        neg_mul, smul_neg]
  rw [monomial, map_mul, (P.parity_onGlobal f).1, h, mul_smul_comm]

/-- A monomial after a base change. -/
theorem onGlobal_monomial (φ : Supermanifold.Hom T S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    φ.onGlobal (P.monomial f g) = (P.comp φ).monomial f g := by
  simp only [monomial]
  rw [map_mul φ.onGlobal.toAlgHom, map_list_prod φ.onGlobal.toAlgHom, List.map_ofFn,
    (P.comp_onGlobal φ f).1]
  congr 2
  exact congrArg List.ofFn (funext fun i => ((P.comp_onGlobal φ (g i)).2).symm)

/-- A monomial of a composite with a map of manifolds. -/
theorem monomial_push (Q : OddPath J Y S) (h : C^∞⟮J, Y; I, X⟯) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (Q.push h).monomial f g = Q.monomial (f.comp h) fun i => (g i).comp h :=
  rfl

/-- **A monomial after a change of the odd coordinate** `θ ↦ ε θ + η`. -/
theorem monomial_reparam (h : SuperCommAlgebra.OddIsometry (S.functions ⊤))
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (P.reparam h).monomial f g =
      h.sign ^ k * (P.monomial f g + h.translation * P.monomial 1 (Fin.cons f g)) := by
  have hc : ∀ b, Commute h.sign b := fun b => (S.functions ⊤).even_comm _ b h.parity_sign
  have hp : ∀ (j : ℕ) (d : Fin j → S.functions ⊤),
      (List.ofFn fun i => h.sign * d i).prod = h.sign ^ j * (List.ofFn d).prod := by
    intro j
    induction j with
    | zero => intro d; simp
    | succ j ih =>
      intro d
      rw [List.ofFn_succ, List.prod_cons, ih fun i => d i.succ, List.ofFn_succ (f := d),
        List.prod_cons, mul_assoc, ← mul_assoc (d 0), ← ((hc (d 0)).pow_left j).eq, pow_succ']
      simp only [mul_assoc]
  simp only [monomial]
  rw [(P.reparam_onGlobal h f).1]
  simp only [fun i => (P.reparam_onGlobal h (g i)).2, hp]
  rw [← mul_assoc _ (h.sign ^ k), ← ((hc _).pow_left k).eq, mul_assoc, add_mul, mul_assoc]
  refine congrArg (fun z => h.sign ^ k * ((P.onGlobal f).const * _ + h.translation * z)) ?_
  rw [← constGlobal_apply P 1, map_one]
  simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
  exact (one_mul _).symm

end OddPath

end Supermanifold
