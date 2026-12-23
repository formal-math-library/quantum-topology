/-
The Roger–Yang map of the skein module from the values of links.
-/
import Canon.Skein.RogerYang
import Canon.Teichmuller.MondelloBracket
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# The map to functions from the values of links

At `q ^ (1/2) = 1` a value of links that is invariant under isotopy and satisfies the four
relations extends to the skein module, semilinearly over a character of the coefficients, for
instance the one that sends each puncture variable to the length of its horocycle.  The extension
is multiplicative when the value is multiplicative on stacks, smooth when the values are, and
determined by its values on any spanning set of links.

## Main results

* `Skein.RogerYang.exists_ringHom_horocycle`: the character of the coefficients.
* `Skein.RogerYang.exists_addMonoidHom_of_linkValue`: the extension to the skein module.
* `Skein.RogerYang.map_mul_of_stack`, `Skein.RogerYang.isSmooth_of_linkValue`: its properties.
* `Skein.RogerYang.addMonoidHom_eq_of_span`: uniqueness from a spanning set of links.
-/

open scoped Manifold ContDiff
open Teichmuller

noncomputable section

namespace Skein.RogerYang

section Horocycle

variable {Sbar U : Type*} [TopologicalSpace Sbar] [TopologicalSpace U] {ι : U → Sbar}
  {k : Type*} [CommRing k]

omit [TopologicalSpace Sbar] in
/-- For coefficients `k` with a character `ε` there is a character of the coefficients with
puncture variables into the functions on decorated space, with the horocycle lengths as the values
of the variables. -/
theorem exists_ringHom_horocycle (ι : U → Sbar) (ε : k →+* ℂ) :
    ∃ χ : AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ) →+* (DecoratedSpace ι → ℂ),
      (∀ c x, χ (AddMonoidAlgebra.single 0 c) x = ε c) ∧
      ∀ (v : ↥(Set.range ι)ᶜ) x, χ (AddMonoidAlgebra.single (Finsupp.single v 1) 1) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) := by
  have hne : ∀ (x : DecoratedSpace ι) (v : ↥(Set.range ι)ᶜ),
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ≠ 0 := fun x v =>
    Complex.ofReal_ne_zero.2 (x.horocycleLength ⟨v.1, v.2⟩).2.ne'
  let g : Multiplicative (↥(Set.range ι)ᶜ →₀ ℤ) →* (DecoratedSpace ι → ℂ) :=
    { toFun := fun m x =>
        m.toAdd.prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z
      map_one' := funext fun x => Finsupp.prod_zero_index
      map_mul' := fun m m' => funext fun x =>
        Finsupp.prod_add_index' (fun v => zpow_zero _) fun v a b => zpow_add₀ (hne x v) a b }
  let f : k →+* (DecoratedSpace ι → ℂ) := (Pi.constRingHom _ ℂ).comp ε
  refine ⟨AddMonoidAlgebra.liftNCRingHom f g fun _ _ => Commute.all _ _, fun c x => ?_,
    fun v x => ?_⟩ <;>
    simp [AddMonoidAlgebra.liftNCRingHom, f, g]

omit [TopologicalSpace Sbar] in
/-- An additive map into the functions on decorated space that respects the coefficients `k`
through `ε` and each puncture variable through its horocycle length is semilinear over every
character with these values. -/
theorem map_smul_of_smul {M : Type*} [AddCommGroup M]
    [Module (AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ)) M]
    {χ : AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ) →+* (DecoratedSpace ι → ℂ)} {ε : k → ℂ}
    (hχ : ∀ c x, χ (AddMonoidAlgebra.single 0 c) x = ε c)
    (hχv : ∀ (v : ↥(Set.range ι)ᶜ) x, χ (AddMonoidAlgebra.single (Finsupp.single v 1) 1) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ))
    (Φ : M →+ DecoratedSpace ι → ℂ)
    (hc : ∀ (c : k) (a : M) x,
      Φ ((AddMonoidAlgebra.single 0 c : AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ)) • a) x =
        ε c * Φ a x)
    (hv : ∀ (v : ↥(Set.range ι)ᶜ) (a : M) x,
      Φ ((AddMonoidAlgebra.single (Finsupp.single v 1) 1 :
        AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ)) • a) x =
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x)
    (r : AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ)) (a : M) : Φ (r • a) = χ r * Φ a := by
  let S : Subring (AddMonoidAlgebra k (↥(Set.range ι)ᶜ →₀ ℤ)) :=
    { carrier := {r | ∀ a, Φ (r • a) = χ r * Φ a}
      zero_mem' := fun a => by simp
      one_mem' := fun a => by simp
      add_mem' := fun hr hr' a => by rw [add_smul, map_add, hr, hr', map_add, add_mul]
      neg_mem' := fun hr a => by rw [neg_smul, map_neg, hr, map_neg, neg_mul]
      mul_mem' := fun hr hr' a => by rw [mul_smul, hr, hr', map_mul, mul_assoc] }
  suffices r ∈ S from this a
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add p q hp hq => exact S.add_mem hp hq
  | single m c =>
    rw [show AddMonoidAlgebra.single m c =
      AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m 1 by simp]
    refine S.mul_mem (fun a => funext fun x => by rw [Pi.mul_apply, hc, hχ]) ?_
    have hgen : ∀ (v : ↥(Set.range ι)ᶜ) (z : ℤ),
        AddMonoidAlgebra.single (Finsupp.single v z) (1 : k) ∈ S := fun v z => by
      have hone : AddMonoidAlgebra.single (Finsupp.single v 1) (1 : k) ∈ S := fun a =>
        funext fun x => by rw [Pi.mul_apply, hv, hχv]
      have hinv : AddMonoidAlgebra.single (Finsupp.single v (-1)) (1 : k) ∈ S := fun a =>
        funext fun x => by
          have e : AddMonoidAlgebra.single (Finsupp.single v 1) (1 : k) *
              AddMonoidAlgebra.single (Finsupp.single v (-1)) 1 = 1 := by
            simp [AddMonoidAlgebra.one_def]
          have h1 := congr_fun (hone
            ((AddMonoidAlgebra.single (Finsupp.single v (-1)) (1 : k)) • a)) x
          rw [← mul_smul, e, one_smul, Pi.mul_apply] at h1
          have h2 : χ (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : k)) x *
              χ (AddMonoidAlgebra.single (Finsupp.single v (-1)) (1 : k)) x = 1 := by
            rw [← Pi.mul_apply, ← map_mul, e, map_one, Pi.one_apply]
          rw [Pi.mul_apply]
          linear_combination (-(χ (AddMonoidAlgebra.single (Finsupp.single v (-1)) 1) x)) * h1 -
            (Φ ((AddMonoidAlgebra.single (Finsupp.single v (-1)) (1 : k)) • a) x) * h2
      induction z using Int.induction_on with
      | zero => simp [← AddMonoidAlgebra.one_def]
      | succ n hn =>
        simpa [Finsupp.single_add] using S.mul_mem hn hone
      | pred n hn =>
        simpa [Finsupp.single_add, sub_eq_add_neg] using S.mul_mem hn hinv
    induction m using Finsupp.induction with
    | zero => simp [← AddMonoidAlgebra.one_def]
    | single_add v z m _ _ hm => simpa using S.mul_mem (hgen v z) hm

end Horocycle

section Extension

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar}
  {R : Type*} [CommRing R] {s : Rˣ} {u : V → Rˣ} {F : Type*} [CommRing F]

variable (o) in
/-- A value of links that is invariant under isotopy and satisfies the four relations at
`q ^ (1/2) = 1`, read through a character `χ` of the coefficients, extends to the skein module. -/
theorem exists_addMonoidHom_of_linkValue (χ : R →+* F) (hs : χ s = 1) (W : Link V → F)
    (hiso : ∀ L L' : Link V, L.IsotopicB L' → W L = W L')
    (hcross : ∀ Lp LA LB : Link V, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB)
    (hpunct : ∀ (v : V) (Lp Ll Lr : Link V), IsPunctureTriple o v.1 Lp Ll Lr →
      χ (u v) * W Lp = W Ll + W Lr)
    (htriv : ∀ L L' : Link V, IsTrivialLoopUnion o L L' → W L' = -2 * W L)
    (hloop : ∀ (v : V) (L L' : Link V), IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) :
    ∃ Φ : SkeinModule o R s u →+ F, (∀ r a, Φ (r • a) = χ r * Φ a) ∧
      ∀ L, Φ (SkeinModule.mk o R s u L) = W L := by
  let : Module R F := Module.compHom F χ
  have hsmul : ∀ (r : R) (f : F), r • f = χ r * f := fun r f => rfl
  let W' : LinkClass V → F := Quot.lift W hiso
  have hW' : ∀ L, W' (LinkClass.mk L) = W L := fun L => rfl
  let P := Finsupp.linearCombination R W'
  have hsi : χ ((s⁻¹ : Rˣ) : R) = 1 := by
    rw [← one_mul (χ ((s⁻¹ : Rˣ) : R)), ← hs, ← map_mul, Units.mul_inv, map_one, hs]
  have hker : Submodule.span R (relators o R s u) ≤ LinearMap.ker P := by
    refine Submodule.span_le.2 ?_
    rintro x (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, P,
        Finsupp.linearCombination_single, hsmul, hW', Units.val_pow_eq_pow_val, map_pow,
        map_one, hs, hsi, one_pow, one_mul]
    · rw [hcross _ _ _ h]; ring
    · rw [hpunct _ _ _ _ h]; ring
    · rw [htriv _ _ h]; ring
    · rw [hloop _ _ _ h]; ring
  refine ⟨((Submodule.span R (relators o R s u)).liftQ P hker).toAddMonoidHom,
    fun r a => ?_, fun L => ?_⟩
  · exact (((Submodule.span R (relators o R s u)).liftQ P hker).map_smul r a).trans (hsmul _ _)
  · change P (Finsupp.single (LinkClass.mk L) 1) = W L
    simp [P, hW', hsmul]

/-- The classes of links span the skein module. -/
theorem span_range_mk : Submodule.span R (Set.range (SkeinModule.mk o R s u)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    clear * -
    induction y using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add p q hp hq =>
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hp hq
    | single a r =>
      induction a using Quot.ind with
      | _ L =>
        have e : r • SkeinModule.mk o R s u L =
            Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r) := by
          refine Eq.trans ?_ (congrArg Submodule.Quotient.mk (Finsupp.smul_single_one _ r))
          rfl
        exact e ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨L, rfl⟩)

variable {χ : R →+* F} {Φ : SkeinModule o R s u →+ F}

/-- A semilinear map that turns stacking into multiplication on links does so everywhere. -/
theorem map_mul_of_stack (hΦ : ∀ r a, Φ (r • a) = χ r * Φ a)
    (hstack : ∀ α β : Link V, Φ (SkeinModule.mk o R s u (α.stack β)) =
      Φ (SkeinModule.mk o R s u α) * Φ (SkeinModule.mk o R s u β))
    (mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
    (hmul : ∀ α β : Link V, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
      SkeinModule.mk o R s u (α.stack β)) (a b : SkeinModule o R s u) :
    Φ (mul a b) = Φ a * Φ b := by
  have ha : a ∈ Submodule.span R (Set.range (SkeinModule.mk o R s u)) := by
    rw [span_range_mk]; exact Submodule.mem_top
  have hb : b ∈ Submodule.span R (Set.range (SkeinModule.mk o R s u)) := by
    rw [span_range_mk]; exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨α, rfl⟩ := h
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨β, rfl⟩ := h
      rw [hmul, hstack]
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, map_add, h, h', map_add, mul_add]
    | smul r _ _ h => rw [map_smul, hΦ, h, hΦ, mul_left_comm]
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, LinearMap.add_apply, map_add, h, h', map_add, add_mul]
  | smul r _ _ h => rw [map_smul, LinearMap.smul_apply, hΦ, h, hΦ, mul_assoc]

/-- Semilinear maps that agree on a spanning set of links are equal. -/
theorem addMonoidHom_eq_of_span (hΦ : ∀ r a, Φ (r • a) = χ r * Φ a) {S : Set (Link V)}
    (hS : Submodule.span R (SkeinModule.mk o R s u '' S) = ⊤) (Ψ : SkeinModule o R s u →+ F)
    (hΨ : ∀ r a, Ψ (r • a) = χ r * Ψ a)
    (h : ∀ L ∈ S, Ψ (SkeinModule.mk o R s u L) = Φ (SkeinModule.mk o R s u L)) : Ψ = Φ := by
  refine AddMonoidHom.ext fun a => ?_
  have ha : a ∈ Submodule.span R (SkeinModule.mk o R s u '' S) := by
    rw [hS]; exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ hx => obtain ⟨L, hL, rfl⟩ := hx; exact h L hL
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, map_add, h, h']
  | smul r _ _ h => rw [hΦ, hΨ, h]

end Extension

section Smooth

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {V : Set Sbar}
  {R : Type*} [CommRing R] {s : Rˣ} {u : V → Rˣ}

/-- A semilinear map into the functions on decorated space with smooth values on a spanning set
of links and a character with smooth values has smooth values. -/
theorem isSmooth_of_linkValue {χ : R →+* (DecoratedSpace ι → ℂ)}
    {Φ : SkeinModule o R s u →+ DecoratedSpace ι → ℂ} (hΦ : ∀ r a, Φ (r • a) = χ r * Φ a)
    (hχ : ∀ r, DecoratedSpace.IsSmooth (χ r)) {S : Set (Link V)}
    (hS : Submodule.span R (SkeinModule.mk o R s u '' S) = ⊤)
    (hW : ∀ L ∈ S, DecoratedSpace.IsSmooth (Φ (SkeinModule.mk o R s u L)))
    (a : SkeinModule o R s u) : DecoratedSpace.IsSmooth (Φ a) := by
  intro F E hE T
  have ha : a ∈ Submodule.span R (SkeinModule.mk o R s u '' S) := by
    rw [hS]; exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨L, hL, rfl⟩ := h; exact hW L hL F E T
  | zero => exact ⟨0, contDiffOn_const, fun x => by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨G, hG, eG⟩ := h
    obtain ⟨H, hH, eH⟩ := h'
    exact ⟨G + H, hG.add hH, fun x => by simp [eG x, eH x]⟩
  | smul r _ _ h =>
    obtain ⟨G, hG, eG⟩ := hχ r F E T
    obtain ⟨H, hH, eH⟩ := h
    exact ⟨G * H, hG.mul hH, fun x => by simp [hΦ, eG x, eH x]⟩

end Smooth

end Skein.RogerYang
