/-
The theorem of Lie and Kolchin for abstract groups with a domain of functions.
-/
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The theorem of Lie and Kolchin

Let `ρ` be a finite-dimensional representation of a group `G` over an algebraically closed field
whose matrix coefficients, and those of the inverse, lie in an algebra `A` of functions on `G`
without zero divisors, as happens for the points of a connected algebraic group.  A function in
`A` with finitely many values is then constant, and this is all that connectedness is used for.
If `G` is solvable it has a common eigenvector.  The iterated commutators of `n` steps are
handled from the deepest up: an eigenspace of those of step `n + 1` is stable under `G`, as the
eigenvalue at a conjugate takes finitely many values, and on it the iterated commutators of step
`n` commute, as the determinant leaves finitely many values to a commutator.

## Main results

* `Subalgebra.eq_of_finite_range`: finitely valued functions of a domain are constant.
* `Representation.exists_common_eigenvector_of_isSolvable`: the theorem.
* `Representation.exists_eigenvector_mod_of_isSolvable`: an eigenvector modulo a stable subspace.
-/

noncomputable section

open Module
open scoped commutatorElement

variable {k G : Type*} [Field k]

/-- A function with finitely many values in a domain of functions is constant. -/
theorem Subalgebra.eq_of_finite_range (A : Subalgebra k (G → k)) [NoZeroDivisors A]
    {f : G → k} (hf : f ∈ A) (hfin : (Set.range f).Finite) (g h : G) : f g = f h := by
  classical
  have : Nontrivial A := ⟨⟨0, 1, fun e => zero_ne_one (congrFun (congrArg Subtype.val e) g)⟩⟩
  have h0 : ∏ c ∈ hfin.toFinset, ((⟨f, hf⟩ : A) - algebraMap k A c) = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    rw [← A.coe_val, map_prod, Finset.prod_apply, map_zero, Pi.zero_apply]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.2 ⟨x, rfl⟩) (by simp)
  obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.1 h0
  have hfc : ∀ x, f x = c := fun x => by
    simpa [sub_eq_zero] using congrFun (congrArg Subtype.val hc) x
  rw [hfc, hfc]

namespace Representation

variable [Group G] {V : Type*} [AddCommGroup V] [Module k V]

/-- A map of the group into itself along which the matrix coefficients and those of the inverse
lie in the algebra of functions. -/
private def IsRegularCurve (ρ : Representation k G V) (A : Subalgebra k (G → k))
    (F : G → G) : Prop :=
  ∀ (φ : Dual k V) (v : V), (fun g => φ (ρ (F g) v)) ∈ A ∧ (fun g => φ (ρ (F g)⁻¹ v)) ∈ A

variable {ρ : Representation k G V} {A : Subalgebra k (G → k)}

private theorem IsRegularCurve.const (a : G) : IsRegularCurve ρ A fun _ => a :=
  fun _ _ => ⟨A.algebraMap_mem _, A.algebraMap_mem _⟩

private theorem IsRegularCurve.inv {F : G → G} (hF : IsRegularCurve ρ A F) :
    IsRegularCurve ρ A fun g => (F g)⁻¹ :=
  fun φ v => ⟨(hF φ v).2, by simpa using (hF φ v).1⟩

variable [FiniteDimensional k V]

private theorem IsRegularCurve.mul {F F' : G → G} (hF : IsRegularCurve ρ A F)
    (hF' : IsRegularCurve ρ A F') : IsRegularCurve ρ A fun g => F g * F' g := by
  have key : ∀ (P Q : G → G), (∀ (φ : Dual k V) v, (fun g => φ (ρ (P g) v)) ∈ A) →
      (∀ (φ : Dual k V) v, (fun g => φ (ρ (Q g) v)) ∈ A) → ∀ (φ : Dual k V) (v : V),
      (fun g => φ (ρ (P g * Q g) v)) ∈ A := by
    intro P Q hP hQ φ v
    let b := Module.finBasis k V
    have h : (fun g => φ (ρ (P g * Q g) v)) =
        ∑ i, (fun g => b.coord i (ρ (Q g) v)) * fun g => φ (ρ (P g) (b i)) := by
      funext g
      rw [Finset.sum_apply, map_mul, Module.End.mul_apply]
      conv_lhs => rw [← b.sum_repr (ρ (Q g) v), map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [h]
    exact sum_mem fun i _ => mul_mem (hQ _ _) (hP _ _)
  refine fun φ v => ⟨key F F' (fun a b => (hF a b).1) (fun a b => (hF' a b).1) φ v, ?_⟩
  simp only [mul_inv_rev]
  exact key _ _ (fun a b => (hF' a b).2) (fun a b => (hF a b).2) φ v

variable [IsAlgClosed k]

private theorem exists_eigenvector_of_commute [Nontrivial V]
    (S : Set (Module.End k V)) (hS : ∀ f ∈ S, ∀ f' ∈ S, Commute f f') :
    ∃ v : V, v ≠ 0 ∧ ∀ f ∈ S, ∃ c : k, f v = c • v := by
  obtain ⟨U, ⟨hU0, hU⟩, hmin⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {U | U ≠ ⊥ ∧ ∀ f ∈ S, ∀ v ∈ U, f v ∈ U} ⟨⊤, top_ne_bot, fun _ _ _ _ => Submodule.mem_top⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff U).1 hU0
  refine ⟨v, hv0, fun f hf => ?_⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict (hU f hf))
  obtain ⟨w, hw, hw0⟩ := hc.exists_hasEigenvector
  have hw' : (w : V) ∈ f.eigenspace c := Module.End.mem_eigenspace_iff.2
    (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hw))
  have hle : U ≤ U ⊓ f.eigenspace c := (eq_of_le_of_not_lt inf_le_left fun hlt => hmin _
    ⟨(Submodule.ne_bot_iff _).2 ⟨w, Submodule.mem_inf.2 ⟨w.2, hw'⟩, fun h => hw0 (Subtype.ext h)⟩,
      fun f' hf' u hu => Submodule.mem_inf.2 ⟨hU f' hf' u hu.1, Module.End.mem_eigenspace_iff.2 (by
        rw [← Module.End.mul_apply, (hS f hf f' hf').eq, Module.End.mul_apply,
          Module.End.mem_eigenspace_iff.1 hu.2, map_smul])⟩⟩ hlt).ge
  exact ⟨c, Module.End.mem_eigenspace_iff.1 (hle hv).2⟩

/-- **The theorem of Lie and Kolchin.** A solvable group whose matrix coefficients lie in a
domain of functions has a common eigenvector in every non-zero representation of finite
dimension. -/
theorem exists_common_eigenvector_of_isSolvable [Nontrivial V] [Group.IsSolvable G]
    (ρ : Representation k G V) (A : Subalgebra k (G → k)) [NoZeroDivisors A]
    (hA : ∀ (φ : Dual k V) (v : V), (fun g => φ (ρ g v)) ∈ A ∧ (fun g => φ (ρ g⁻¹ v)) ∈ A) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ∃ c : k, ρ g v = c • v := by
  classical
  have hid : IsRegularCurve ρ A fun g => g := hA
  let K : ℕ → Set G := fun n =>
    Nat.rec Set.univ (fun _ S => Set.image2 (fun a b => ⁅a, b⁆) S S) n
  have hder : ∀ n, K n ⊆ derivedSeries G n := by
    intro n
    induction n with
    | zero => exact fun g _ => Subgroup.mem_top g
    | succ n ih =>
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.commutator_mem_commutator (ih ha) (ih hb)
  have hconj : ∀ n, ∀ a ∈ K n, ∀ g : G, g * a * g⁻¹ ∈ K n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => Set.mem_univ _
    | succ n ih =>
      rintro _ ⟨a, ha, b, hb, rfl⟩ g
      exact ⟨_, ih a ha g, _, ih b hb g, (conjugate_commutatorElement a b g).symm⟩
  have hcurve : ∀ n, ∀ a ∈ K n, ∃ F, IsRegularCurve ρ A F ∧ (∀ g, F g ∈ K n) ∧ F 1 = 1 ∧
      ∃ g, F g = a := by
    intro n
    induction n with
    | zero => exact fun a _ => ⟨_, hid, fun _ => Set.mem_univ _, rfl, a, rfl⟩
    | succ n ih =>
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨F, hF, hFK, hF1, g₀, hg₀⟩ := ih a ha
      refine ⟨fun g => ⁅F g, b⁆, ?_, fun g => ⟨_, hFK g, b, hb, rfl⟩, by simp [hF1], g₀,
        by simp [hg₀]⟩
      exact (((hF.mul (.const b)).mul hF.inv).mul (IsRegularCurve.const b).inv)
  let P : ℕ → Prop := fun n => ∃ v : V, v ≠ 0 ∧ ∀ a ∈ K n, ∃ c : k, ρ a v = c • v
  suffices hstep : ∀ n, P (n + 1) → P n by
    obtain ⟨N, hN⟩ := (Group.isSolvable_def G).1 ‹_›
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hPN : P N := ⟨v₀, hv₀, fun a ha => ⟨1, by
      have ha' : a ∈ derivedSeries G N := hder N ha
      rw [hN, Subgroup.mem_bot] at ha'
      rw [ha', map_one, Module.End.one_apply, one_smul]⟩⟩
    obtain ⟨v, hv0, hv⟩ := Nat.decreasingInduction (motive := fun n _ => P n)
      (fun n _ h => hstep n h) hPN (Nat.zero_le N)
    exact ⟨v, hv0, fun g => hv g (Set.mem_univ g)⟩
  rintro n ⟨v, hv0, hv⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual k V, φ v = 1 := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv0
    exact ⟨(φ v)⁻¹ • φ, by simp [hφ]⟩
  let χ : G → k := fun a => φ (ρ a v)
  have hχ : ∀ a ∈ K (n + 1), ρ a v = χ a • v := fun a ha => by
    obtain ⟨c, hc⟩ := hv a ha
    simp [χ, hc, hφ]
  -- the eigenspace is stable
  let E : Submodule k V := ⨅ a ∈ K (n + 1), Module.End.eigenspace (ρ a) (χ a)
  have hE : ∀ {w}, w ∈ E ↔ ∀ a ∈ K (n + 1), ρ a w = χ a • w := by
    intro w
    simp [E]
  have hconst : ∀ a ∈ K (n + 1), ∀ g, χ (g⁻¹ * a * g) = χ a := fun a ha g => by
    have hfin : (Set.range fun g => χ (g⁻¹ * a * g)).Finite := by
      refine (Module.End.finite_hasEigenvalue (ρ a)).subset ?_
      rintro _ ⟨g, rfl⟩
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := ρ g v)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => hv0 ?_⟩
      · have hmem : g⁻¹ * a * g ∈ K (n + 1) := by simpa using hconj (n + 1) a ha g⁻¹
        have he := congrArg (ρ g) (hχ _ hmem)
        rw [map_smul, ← Module.End.mul_apply, ← map_mul] at he
        simpa [mul_assoc] using he
      · simpa [← Module.End.mul_apply, ← map_mul] using congrArg (ρ g⁻¹) h
    have hmem : (fun g => χ (g⁻¹ * a * g)) ∈ A := ((hid.inv.mul (.const a)).mul hid φ v).1
    simpa using A.eq_of_finite_range hmem hfin g 1
  have hstable : ∀ g, ∀ w ∈ E, ρ g w ∈ E := fun g w hw => hE.2 fun a ha => by
    have hmem : g⁻¹ * a * g ∈ K (n + 1) := by simpa using hconj (n + 1) a ha g⁻¹
    have he := congrArg (ρ g) (hE.1 hw _ hmem)
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, hconst a ha g] at he
    rwa [show g * (g⁻¹ * a * g) = a * g by group, map_mul, Module.End.mul_apply] at he
  have : Nontrivial E :=
    Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff E).2 ⟨v, hE.2 hχ, hv0⟩)
  let ρE : Representation k G E :=
    { toFun := fun g => (ρ g).restrict (hstable g)
      map_one' := by ext w; simp
      map_mul' := fun g h => by ext w; simp }
  have hcomm : ∀ a ∈ K n, ∀ b ∈ K n, Commute (ρE a) (ρE b) := fun a ha b hb => by
    obtain ⟨F, hF, hFK, hF1, g₀, hg₀⟩ := hcurve n a ha
    have hmem : (fun g => χ ⁅F g, b⁆) ∈ A :=
      (((hF.mul (.const b)).mul hF.inv).mul (IsRegularCurve.const b).inv φ v).1
    have hscal : ∀ g, ρE ⁅F g, b⁆ = χ ⁅F g, b⁆ • (1 : Module.End k E) := fun g =>
      LinearMap.ext fun w => Subtype.ext (hE.1 w.2 _ ⟨_, hFK g, b, hb, rfl⟩)
    have hdet : ∀ g, χ ⁅F g, b⁆ ^ Module.finrank k E = 1 := fun g => by
      let δ : G →* k := LinearMap.det.comp ρE
      have h1 : δ ⁅F g, b⁆ = 1 := by
        rw [commutatorElement_def, map_mul, map_mul, map_mul,
          mul_right_comm (δ (F g)) (δ b) (δ (F g)⁻¹), ← map_mul, mul_inv_cancel, map_one, one_mul,
          ← map_mul, mul_inv_cancel, map_one]
      rw [MonoidHom.comp_apply, hscal, LinearMap.det_smul, map_one, mul_one] at h1
      exact h1
    have hfin : (Set.range fun g => χ ⁅F g, b⁆).Finite :=
      (Polynomial.nthRootsFinset (Module.finrank k E) (1 : k)).finite_toSet.subset (by
        rintro _ ⟨g, rfl⟩
        exact (Polynomial.mem_nthRootsFinset Module.finrank_pos 1).2 (hdet g))
    have h1 : χ ⁅a, b⁆ = 1 := by
      simpa [hF1, hg₀, χ, hφ] using A.eq_of_finite_range hmem hfin g₀ 1
    have h2 := hscal g₀
    rw [hg₀, h1, one_smul] at h2
    change ρE a * ρE b = ρE b * ρE a
    rw [← map_mul, ← map_mul, show a * b = ⁅a, b⁆ * (b * a) by
      rw [commutatorElement_def]; group, map_mul, h2, one_mul]
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_of_commute (ρE '' K n) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hcomm a ha b hb)
  refine ⟨w, fun h => hw0 (Subtype.ext h), fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := hw _ ⟨a, ha, rfl⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- An eigenvector modulo a proper stable subspace. -/
theorem exists_eigenvector_mod_of_isSolvable [Group.IsSolvable G]
    (ρ : Representation k G V) (A : Subalgebra k (G → k)) [NoZeroDivisors A]
    (hA : ∀ (φ : Dual k V) (v : V), (fun g => φ (ρ g v)) ∈ A ∧ (fun g => φ (ρ g⁻¹ v)) ∈ A)
    {W : Submodule k V} (hW : W ≠ ⊤) (hstable : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ v ∉ W, ∀ g, ∃ c : k, ρ g v - c • v ∈ W := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hW
  let ρW : Representation k G (V ⧸ W) :=
    { toFun := fun g => W.mapQ W (ρ g) (hstable g)
      map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
      map_mul' := fun g h => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }
  obtain ⟨q, hq0, hq⟩ := exists_common_eigenvector_of_isSolvable ρW A fun φ q => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    exact hA (φ.comp W.mkQ) v
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
  refine ⟨v, fun hv => hq0 ((Submodule.Quotient.mk_eq_zero W).2 hv), fun g => ?_⟩
  obtain ⟨c, hc⟩ := hq g
  exact ⟨c, (Submodule.Quotient.eq W).1 hc⟩

end Representation

end
