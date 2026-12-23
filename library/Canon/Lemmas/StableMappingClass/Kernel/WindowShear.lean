/-
Elements on three handles as commutators with a shear of two of them.
-/
import Canon.Lemmas.StableMappingClass.Kernel.Windows
import Canon.Lemmas.StableMappingClass.Torelli.LevelVectors

/-!
# Shears

In genus two some element of the stabiliser adds `y ∧ z` to the plane `a 0 ∧ b 0`, for `y` a class
of the first handle and `z` one of the second.  So modulo `K` an element of three handles with
value a wedge over all three is a product of commutators of such a shear of two of the handles
with elements of value `x ∧ a ∧ b`.

## Main results

* `StableMappingClass.Kernel.exists_shear`
* `StableMappingClass.Kernel.WindowData.mem_closure_shear`
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson (wordTorelli tau homAction)
open StableMappingClass.Torelli (handleA handleB halfTurn levelD HandleFree)
open StableMappingClass.Handles (stabExt)

noncomputable section

namespace StableMappingClass.Kernel

variable {g : ℕ}

/-- The half turn on the classes. -/
theorem homAction_halfTurn_expo {k i : ℕ} (hk : k < g) (hi : i < g) :
    homAction g (halfTurn g k : MulAut (HandleFree g)) (expo (handleA g i)) =
        (if i = k then expo (handleB g i) else expo (handleA g i)) ∧
      homAction g (halfTurn g k : MulAut (HandleFree g)) (expo (handleB g i)) =
        (if i = k then -expo (handleA g i) else expo (handleB g i)) := by
  rw [Johnson.homAction_expo, Johnson.homAction_expo]
  rcases eq_or_ne i k with rfl | h
  · rw [(Torelli.halfTurn_apply hk).1, (Torelli.halfTurn_apply hk).2, if_pos rfl, if_pos rfl]
    simp only [expo_mul, expo_inv]
    exact ⟨by abel, trivial⟩
  · rw [(Torelli.halfTurn_out hk hi h).1, (Torelli.halfTurn_out hk hi h).2, if_neg h, if_neg h]
    exact ⟨rfl, rfl⟩

/-- **Shears in genus two.** -/
theorem exists_shear (y z : Fin 2 ⊕ Fin 2) (hy : Sum.elim id id y = 0)
    (hz : Sum.elim id id z = 1) :
    ∃ γ : wordStabilizer 2,
      (homAction 2 γ (Finsupp.single (.inl 0) 1) = Finsupp.single (.inl 0) 1 ∧
        homAction 2 γ (Finsupp.single (.inr 0) 1) =
          Finsupp.single (.inr 0) 1 + Finsupp.single z 1 - Finsupp.single y 1 ∧ y = .inl 0) ∨
      (homAction 2 γ (Finsupp.single (.inr 0) 1) = Finsupp.single (.inr 0) 1 ∧
        homAction 2 γ (Finsupp.single (.inl 0) 1) =
          Finsupp.single (.inl 0) 1 - Finsupp.single z 1 + Finsupp.single y 1 ∧ y = .inr 0) := by
  have h0 : (0 : ℕ) < 2 := by omega
  have h1 : (1 : ℕ) < 2 := by omega
  have hd : 0 + 1 < 2 := by omega
  have eA : ∀ i : Fin 2, Finsupp.single (Sum.inl i) 1 = expo (handleA 2 i) := fun i =>
    (Torelli.expo_handleA i.isLt).symm
  have eB : ∀ i : Fin 2, Finsupp.single (Sum.inr i) 1 = expo (handleB 2 i) := fun i =>
    (Torelli.expo_handleB i.isLt).symm
  have hR : ∀ (R : wordStabilizer 2) (v v' : Homology 2), homAction 2 (R : MulAut _) v = v' →
      homAction 2 ((R * levelD 2 0 * R⁻¹ : wordStabilizer 2) : MulAut _) v' =
        homAction 2 (R : MulAut _) (homAction 2 (levelD 2 0 : MulAut (HandleFree 2)) v) := by
    rintro R v _ rfl
    simp [map_mul, LinearEquiv.mul_apply]
  have dA := (Torelli.homAction_levelD_expo hd h0).1
  have dB := (Torelli.homAction_levelD_expo hd h0).2
  rw [if_pos rfl, Nat.zero_add] at dB
  obtain ⟨a00, b00⟩ := homAction_halfTurn_expo (g := 2) (k := 0) h0 h0
  obtain ⟨a01, b01⟩ := homAction_halfTurn_expo (g := 2) (k := 0) h0 h1
  obtain ⟨a10, b10⟩ := homAction_halfTurn_expo (g := 2) (k := 1) h1 h0
  obtain ⟨a11, b11⟩ := homAction_halfTurn_expo (g := 2) (k := 1) h1 h1
  simp only [if_pos, if_neg Nat.one_ne_zero, if_neg Nat.zero_ne_one]
    at a00 b00 a01 b01 a10 b10 a11 b11
  rcases y with i | i <;> rcases z with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq]
    at hy hz <;> subst hy <;> subst hz <;>
    simp only [eA, eB, Fin.val_zero, Fin.val_one]
  · exact ⟨levelD 2 0, Or.inl ⟨dA, by rw [dB], trivial⟩⟩
  · refine ⟨halfTurn 2 1 * levelD 2 0 * (halfTurn 2 1)⁻¹, Or.inl ⟨?_, ?_, trivial⟩⟩
    · rw [hR _ _ _ a10, dA, a10]
    · rw [hR _ _ _ b10, dB, map_sub, map_add, b10, a11, a10]
  · refine ⟨halfTurn 2 0 * levelD 2 0 * (halfTurn 2 0)⁻¹, Or.inr ⟨?_, ?_, trivial⟩⟩
    · rw [hR _ _ _ a00, dA, a00]
    · rw [hR (halfTurn 2 0) (-expo (handleB 2 0)) _ (by rw [map_neg, b00, neg_neg]), map_neg, dB,
        map_neg, map_sub, map_add, b00, a01, a00]
      abel
  · refine ⟨halfTurn 2 0 * halfTurn 2 1 * levelD 2 0 * (halfTurn 2 0 * halfTurn 2 1)⁻¹,
      Or.inr ⟨?_, ?_, trivial⟩⟩
    · rw [hR (halfTurn 2 0 * halfTurn 2 1) (expo (handleA 2 0)) _
        (by rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, a10, a00]), dA,
        Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, a10, a00]
    · rw [hR (halfTurn 2 0 * halfTurn 2 1) (-expo (handleB 2 0)) _
        (by rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, map_neg, b10, map_neg, b00,
          neg_neg]), map_neg, dB, map_neg, map_sub, map_add, Subgroup.coe_mul, map_mul,
        LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.mul_apply, b10, a11, a10, b00,
        b01, a00]
      abel

/-- The wedge of three vectors in genus `g`. -/
abbrev wedge (u v w : Homology g) : ⋀[ℤ]^3 (Homology g) := exteriorPower.ιMulti ℤ 3 ![u, v, w]

/-- The wedge is additive in the last two vectors and vanishes on repeated ones. -/
theorem wedge_rules (u v v' w w' : Homology g) :
    wedge u (v + v') w = wedge u v w + wedge u v' w ∧
      wedge u v (w + w') = wedge u v w + wedge u v w' ∧
      wedge u (-v) w = -wedge u v w ∧ wedge u v (-w) = -wedge u v w ∧
      wedge u w w = 0 ∧ wedge u v w = -wedge u w v := by
  have h1 : ∀ x : Homology g, Function.update ![u, v, w] 1 x = ![u, x, w] := fun x => by
    funext i; fin_cases i <;> rfl
  have h2 : ∀ x : Homology g, Function.update ![u, v, w] 2 x = ![u, v, x] := fun x => by
    funext i; fin_cases i <;> rfl
  have hswap : ![u, v, w] ∘ Equiv.swap 1 2 = ![u, w, v] := by
    funext i; fin_cases i <;> rfl
  set f := exteriorPower.ιMulti ℤ 3 (M := Homology g)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h1] using f.map_update_add ![u, v, w] 1 v v'
  · simpa only [h2] using f.map_update_add ![u, v, w] 2 w w'
  · simpa only [h1] using f.map_update_neg ![u, v, w] 1 v
  · simpa only [h2] using f.map_update_neg ![u, v, w] 2 w
  · exact f.map_eq_zero_of_eq ![u, w, w] (show ![u, w, w] 1 = ![u, w, w] 2 from rfl) (by decide)
  · rw [wedge, wedge, ← hswap, f.map_swap _ (by decide), neg_neg]

/-- The class of a vector of the basis. -/
theorem wedgeBasis_eq_wedge (p : Fin 3 → Fin g ⊕ Fin g) :
    wedgeBasis p = wedge (Finsupp.single (p 0) 1) (Finsupp.single (p 1) 1)
      (Finsupp.single (p 2) 1) := by
  rw [wedgeBasis, wedge]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {K : Subgroup (wordStabilizer g)} [K.Normal]

/-- The value of a conjugate in a window. -/
theorem tau_conj_stabExt {k l : ℕ} (W : Fin l ↪o Fin k) (γ : wordStabilizer l) (z : wordTorelli k) :
    (tau k (Johnson.conjTorelli (stabExt W γ) z)).toAdd =
      exteriorPower.map 3 (homAction k (Handles.ext W γ)).toLinearMap (tau k z).toAdd := by
  rw [Johnson.tau_conj]
  rfl

namespace WindowData

variable (D : WindowData K)
include D

/-- **Elements over three handles are products of commutators with shears.** -/
theorem mem_closure_shear (T : Fin 3 ↪o Fin g) (i₀ : Fin 3) {p : Fin 3 → Fin 3 ⊕ Fin 3}
    (hp : Function.Injective (Sum.elim id id ∘ p)) {y : wordTorelli 3}
    (hy : (tau 3 y).toAdd = wedgeBasis p) :
    windowHom K T y ∈ Subgroup.closure {q | ∃ (γ : wordStabilizer 2) (x : Fin 3 ⊕ Fin 3)
      (z : wordTorelli 3), Sum.elim id id x = i₀ ∧
      (tau 3 z).toAdd = wedgeBasis ![x, .inl (i₀.succAbove 0), .inr (i₀.succAbove 0)] ∧
      q = ⁅(stabExt ((Fin.succAboveOrderEmb i₀).trans T) γ : wordStabilizer g ⧸ K),
        windowHom K T z⁆} := by
  set W := Fin.succAboveOrderEmb i₀
  set P : Set (Fin 3 → Fin 3 ⊕ Fin 3) := {r | Sum.elim id id (r 0) = i₀ ∧
    Sum.elim id id (r 1) = W 0 ∧ Sum.elim id id (r 2) = W 1}
  have hspan : (tau 3 y).toAdd ∈ Submodule.span ℤ (wedgeBasis '' P) := by
    have hf : Function.Bijective ![i₀, W 0, W 1] := by
      rw [← Finite.injective_iff_bijective]
      intro a b
      have h01 : W 0 ≠ W 1 := W.injective.ne (by decide)
      fin_cases a <;> fin_cases b <;>
        simp_all [W, (Fin.succAbove_ne _ _).symm, eq_comm]
    set σ : Equiv.Perm (Fin 3) := (Equiv.ofBijective _ hf).trans
      (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hp)).symm
    have hσ : ∀ j, Sum.elim id id (p (σ j)) = ![i₀, W 0, W 1] j := fun j =>
      Equiv.ofBijective_apply_symm_apply (Sum.elim id id ∘ p)
        (Finite.injective_iff_bijective.1 hp) _
    have hsign : wedgeBasis (p ∘ σ) = (Equiv.Perm.sign σ : ℤ) • wedgeBasis p :=
      ((exteriorPower.ιMulti ℤ 3).map_perm (fun j => Finsupp.single (p j) (1 : ℤ)) σ).trans
        (Units.smul_def _ _)
    rw [hy, show wedgeBasis p = (Equiv.Perm.sign σ : ℤ) • wedgeBasis (p ∘ σ) by
      rw [hsign, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hσ 0, hσ 1, hσ 2⟩, rfl⟩)
  refine (Subgroup.closure_le _).2 ?_ (D.mem_closure_of_tau_mem_span T hspan)
  rintro _ ⟨r, ⟨h₀, h₁, h₂⟩, z, hz, rfl⟩
  -- pull the two classes back to genus two
  obtain ⟨y₂, hy₂, e₁⟩ : ∃ y₂ : Fin 2 ⊕ Fin 2, Sum.elim id id y₂ = 0 ∧
      Sum.map W W y₂ = r 1 := by
    rcases hr : r 1 with j | j <;> rw [hr] at h₁
    exacts [⟨.inl 0, rfl, congrArg Sum.inl h₁.symm⟩, ⟨.inr 0, rfl, congrArg Sum.inr h₁.symm⟩]
  obtain ⟨z₂, hz₂, e₂⟩ : ∃ z₂ : Fin 2 ⊕ Fin 2, Sum.elim id id z₂ = 1 ∧
      Sum.map W W z₂ = r 2 := by
    rcases hr : r 2 with j | j <;> rw [hr] at h₂
    exacts [⟨.inl 1, rfl, congrArg Sum.inl h₂.symm⟩, ⟨.inr 1, rfl, congrArg Sum.inr h₂.symm⟩]
  obtain ⟨γ, hγ⟩ := exists_shear y₂ z₂ hy₂ hz₂
  obtain ⟨z', hz'⟩ := Johnson.tau_surjective (g := 3)
    (Multiplicative.ofAdd (wedgeBasis ![r 0, .inl (W 0), .inr (W 0)]))
  refine Subgroup.subset_closure ⟨γ, r 0, z', h₀, by rw [hz']; rfl, ?_⟩
  rw [commutatorElement_def, conj_windowHom, ← map_inv, ← map_mul]
  refine D.windowHom_congr T (Multiplicative.toAdd.injective ?_)
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, tau_conj_stabExt, hz', hz, toAdd_ofAdd,
    wedgeBasis_eq_wedge ![_, _, _], wedgeBasis_eq_wedge r, wedge,
    exteriorPower.map_apply_ιMulti]
  have hx : homAction 3 (Handles.ext W γ) (Finsupp.single (r 0) 1) = Finsupp.single (r 0) 1 :=
    Unimodular.homAction_ext_single W _ (by
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne i₀ j (hj.trans h₀)) 1
  have hin : ∀ c : Fin 2 ⊕ Fin 2, homAction 3 (Handles.ext W γ) (Finsupp.single (Sum.map W W c) 1) =
      Unimodular.inclVec W (homAction 2 γ (Finsupp.single c 1)) := fun c => by
    rw [← Unimodular.inclVec_single, Unimodular.homAction_ext_inclVec]
  have hcomp : (homAction 3 (Handles.ext W γ)).toLinearMap ∘
      ![Finsupp.single (r 0) (1 : ℤ), Finsupp.single (.inl (W 0)) 1,
        Finsupp.single (.inr (W 0)) 1] =
      ![Finsupp.single (r 0) 1, Unimodular.inclVec W (homAction 2 γ (Finsupp.single (.inl 0) 1)),
        Unimodular.inclVec W (homAction 2 γ (Finsupp.single (.inr 0) 1))] := by
    funext j
    fin_cases j
    · exact hx
    · exact hin (.inl 0)
    · exact hin (.inr 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at *
  rw [hcomp]
  rcases hγ with ⟨ga, gb, hy'⟩ | ⟨gb, ga, hy'⟩ <;> rw [ga, gb, ← e₁, ← e₂, hy'] <;>
    simp only [map_add, map_neg, Unimodular.inclVec_single, Sum.map_inl, Sum.map_inr,
      sub_eq_add_neg, ← wedge.eq_def]
  · set u := Finsupp.single (r 0) (1 : ℤ)
    set a := Finsupp.single (Sum.inl (W 0) : Fin 3 ⊕ Fin 3) (1 : ℤ)
    set b := Finsupp.single (Sum.inr (W 0) : Fin 3 ⊕ Fin 3) (1 : ℤ)
    set c := Finsupp.single (Sum.map W W z₂) (1 : ℤ)
    obtain ⟨-, r₁, -, r₂, r₃, -⟩ := wedge_rules u a a (b + c) (-a)
    obtain ⟨-, r₄, -, -, -, -⟩ := wedge_rules u a a b c
    obtain ⟨-, -, -, r₅, r₆, -⟩ := wedge_rules u a a a a
    rw [r₁, r₄, r₅, r₆]
    abel
  · set u := Finsupp.single (r 0) (1 : ℤ)
    set a := Finsupp.single (Sum.inl (W 0) : Fin 3 ⊕ Fin 3) (1 : ℤ)
    set b := Finsupp.single (Sum.inr (W 0) : Fin 3 ⊕ Fin 3) (1 : ℤ)
    set c := Finsupp.single (Sum.map W W z₂) (1 : ℤ)
    obtain ⟨r₁, -, -, -, r₂, -⟩ := wedge_rules u (a + -c) b b b
    obtain ⟨r₃, -, -, -, -, -⟩ := wedge_rules u a (-c) b b
    obtain ⟨-, -, r₄, -, -, r₅⟩ := wedge_rules u c c b b
    rw [r₁, r₃, r₄, r₂, r₅]
    abel

end WindowData

end StableMappingClass.Kernel
