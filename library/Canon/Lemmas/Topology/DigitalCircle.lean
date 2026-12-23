/-
The digital circle: a four-point space that the circle maps to injectively on fundamental groups.
-/
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product

/-!
# The digital circle

The digital line is the set of integers with the topology in which the odd integers are open
points and the smallest neighbourhood of an even integer `n` is `{n - 1, n, n + 1}`.  Its quotient
by the translations by multiples of four, the digital circle, has four points; the line is a
covering of it, so that the circle maps to it injectively on fundamental groups.  The product of
two digital circles is hence a finite space with a singular incompressible torus.

## Main results

* `DigitalCircle.injective_map_torusMap`: the torus maps to the product of two digital circles
  injectively on fundamental groups.
* `DigitalCircle.boundary_prod_eq_empty`: that product has no boundary points.
-/

open Topology

/-- The digital line. -/
structure DigitalLine where
  /-- The integer. -/
  val : ℤ

namespace DigitalLine

instance : TopologicalSpace DigitalLine where
  IsOpen U := ∀ n : ℤ, ⟨2 * n⟩ ∈ U → ⟨2 * n - 1⟩ ∈ U ∧ ⟨2 * n + 1⟩ ∈ U
  isOpen_univ _ _ := ⟨trivial, trivial⟩
  isOpen_inter _ _ hU hV n h := ⟨⟨(hU n h.1).1, (hV n h.2).1⟩, ⟨(hU n h.1).2, (hV n h.2).2⟩⟩
  isOpen_sUnion S hS n := by
    rintro ⟨U, hU, h⟩
    exact ⟨⟨U, hU, (hS U hU n h).1⟩, ⟨U, hU, (hS U hU n h).2⟩⟩

theorem isOpen_iff {U : Set DigitalLine} :
    IsOpen U ↔ ∀ n : ℤ, ⟨2 * n⟩ ∈ U → ⟨2 * n - 1⟩ ∈ U ∧ ⟨2 * n + 1⟩ ∈ U :=
  Iff.rfl

/-- Translations by multiples of four. -/
instance : AddAction ℤ DigitalLine where
  vadd k x := ⟨x.val + 4 * k⟩
  zero_vadd x := by
    change (⟨x.val + 4 * 0⟩ : DigitalLine) = x
    simp
  add_vadd k l x := by
    change (⟨x.val + 4 * (k + l)⟩ : DigitalLine) = ⟨x.val + 4 * l + 4 * k⟩
    congr 1
    ring

theorem vadd_val (k : ℤ) (x : DigitalLine) : (k +ᵥ x).val = x.val + 4 * k :=
  rfl

instance : ContinuousConstVAdd ℤ DigitalLine where
  continuous_const_vadd k := continuous_def.2 fun U hU => isOpen_iff.2 fun n h => by
    have h' := isOpen_iff.1 hU (n + 2 * k)
    have e : ∀ j : ℤ, (k +ᵥ (⟨2 * n + j⟩ : DigitalLine)) = ⟨2 * (n + 2 * k) + j⟩ := fun j => by
      change (⟨2 * n + j + 4 * k⟩ : DigitalLine) = _
      congr 1
      ring
    simp only [Set.mem_preimage] at h ⊢
    have h₀ := e 0
    simp only [add_zero] at h₀
    rw [h₀] at h
    refine ⟨?_, ?_⟩
    · rw [sub_eq_add_neg, e]
      exact sub_eq_add_neg (2 * (n + 2 * k)) 1 ▸ (h' h).1
    · rw [e]
      exact (h' h).2

/-- The path `t ↦ ⌊t⌋ + ⌈t⌉` along the digital line. -/
noncomputable def ofReal (t : ℝ) : DigitalLine :=
  ⟨⌊t⌋ + ⌈t⌉⟩

theorem continuous_ofReal : Continuous ofReal := by
  refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun t ht => ?_
  by_cases h : (⌊t⌋ : ℝ) = t
  · have hc : ⌈t⌉ = ⌊t⌋ := by rw [← h]; simp
    have hmem : (⟨2 * ⌊t⌋⟩ : DigitalLine) ∈ U := by
      have : ofReal t = ⟨2 * ⌊t⌋⟩ := by rw [ofReal, hc, two_mul]
      exact this ▸ ht
    obtain ⟨h₁, h₂⟩ := isOpen_iff.1 hU _ hmem
    refine Filter.mem_of_superset
      (Ioo_mem_nhds (show (⌊t⌋ : ℝ) - 1 < t by linarith) (show t < ⌊t⌋ + 1 by linarith))
      fun s ⟨hs₁, hs₂⟩ => ?_
    simp only [Set.mem_preimage, ofReal]
    rcases lt_trichotomy s ⌊t⌋ with hs | hs | hs
    · have hf : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hcs : ⌈s⌉ = ⌊t⌋ := Int.ceil_eq_iff.2 ⟨by linarith, hs.le⟩
      rw [hf, hcs, show ⌊t⌋ - 1 + ⌊t⌋ = 2 * ⌊t⌋ - 1 by ring]
      exact h₁
    · rw [hs, Int.floor_intCast, Int.ceil_intCast, ← two_mul]
      exact hmem
    · have hf : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hs.le, hs₂⟩
      have hcs : ⌈s⌉ = ⌊t⌋ + 1 :=
        Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hf, hcs, show ⌊t⌋ + (⌊t⌋ + 1) = 2 * ⌊t⌋ + 1 by ring]
      exact h₂
  · have h₁ : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) h
    refine Filter.mem_of_superset (Ioo_mem_nhds h₁ (Int.lt_floor_add_one t))
      fun s ⟨hs₁, hs₂⟩ => ?_
    have hf : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hs₁.le, hs₂⟩
    have hcs : ∀ r : ℝ, (⌊t⌋ : ℝ) < r → r < ⌊t⌋ + 1 → ⌈r⌉ = ⌊t⌋ + 1 := fun r a b =>
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [Set.mem_preimage, ofReal] at ht ⊢
    rw [hf, hcs s hs₁ hs₂, ← hcs t h₁ (Int.lt_floor_add_one t)]
    exact ht

theorem ofReal_add_intCast (t : ℝ) (m : ℤ) :
    (ofReal (t + m)).val = (ofReal t).val + 2 * m := by
  simp only [ofReal, Int.floor_add_intCast, Int.ceil_add_intCast]
  ring

end DigitalLine

/-- The digital circle: the four classes of the digital line modulo translations. -/
abbrev DigitalCircle : Type :=
  Quotient (AddAction.orbitRel ℤ DigitalLine)

namespace DigitalCircle

/-- The covering of the digital circle by the digital line. -/
abbrev proj : DigitalLine → DigitalCircle :=
  Quotient.mk _

instance finite : Finite DigitalCircle :=
  Finite.of_surjective (fun i : Fin 4 => proj ⟨(i : ℕ)⟩) fun y => by
    induction y using Quotient.inductionOn with
    | _ x =>
      refine ⟨⟨(x.val % 4).toNat, by omega⟩, Quotient.sound ⟨-(x.val / 4), ?_⟩⟩
      change (⟨x.val + 4 * -(x.val / 4)⟩ : DigitalLine) = _
      congr 1
      simp only [Int.toNat_of_nonneg (Int.emod_nonneg x.val (by norm_num : (4 : ℤ) ≠ 0))]
      omega

/-- The digital line covers the digital circle. -/
theorem isCoveringMap_proj : IsCoveringMap proj := by
  suffices h : ∀ x : DigitalLine, ∃ U ∈ 𝓝 x, ∀ g : ℤ, ((g +ᵥ ·) '' U ∩ U).Nonempty → g = 0 from
    (IsAddQuotientCoveringMap.mk (G := ℤ) (f := proj) isQuotientMap_quotient_mk' inferInstance
      (fun {_ _} => Quotient.eq.trans AddAction.orbitRel_apply) h).isCoveringMap
  intro x
  let U : Set DigitalLine := {y | y.val = x.val ∨ Even x.val ∧ (y.val = x.val - 1 ∨ y.val = x.val + 1)}
  refine ⟨U, IsOpen.mem_nhds (DigitalLine.isOpen_iff.2 fun n hn => ?_) (Or.inl rfl), ?_⟩
  · rcases hn with h | ⟨⟨j, hj⟩, h | h⟩ <;> simp only at h
    · exact ⟨Or.inr ⟨⟨n, by omega⟩, Or.inl (by simp only; omega)⟩,
        Or.inr ⟨⟨n, by omega⟩, Or.inr (by simp only; omega)⟩⟩
    · omega
    · omega
  · rintro g ⟨_, ⟨z, hz, rfl⟩, hg⟩
    simp only [U, Set.mem_ofPred_eq, DigitalLine.vadd_val] at hz hg
    omega

/-- The map of the circle to the digital circle. -/
noncomputable def circleMap : C(Circle, DigitalCircle) where
  toFun z := proj (DigitalLine.ofReal (Complex.arg z / Real.pi))
  continuous_toFun := by
    have h : (fun t : ℝ => proj (DigitalLine.ofReal (t / Real.pi))) =
        (fun z : Circle => proj (DigitalLine.ofReal (Complex.arg z / Real.pi))) ∘ Circle.exp := by
      funext t
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      refine Quotient.sound ⟨-m, ?_⟩
      have e : Complex.arg (Circle.exp t : ℂ) / Real.pi = t / Real.pi + ((2 * m : ℤ) : ℝ) := by
        rw [hm]
        push_cast
        field_simp
      change (⟨(DigitalLine.ofReal _).val + 4 * -m⟩ : DigitalLine) = DigitalLine.ofReal (t / Real.pi)
      rw [e, DigitalLine.ofReal_add_intCast]
      congr 1
      simp only [DigitalLine.ofReal]
      ring
    exact (Circle.isCoveringMap_exp.isQuotientMap
      fun z => ⟨_, Circle.exp_arg z⟩).continuous_iff.2
        (h ▸ continuous_quot_mk.comp (DigitalLine.continuous_ofReal.comp (by fun_prop)))

theorem circleMap_exp (t : ℝ) :
    circleMap (Circle.exp t) = proj (DigitalLine.ofReal (t / Real.pi)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  refine Quotient.sound ⟨m, ?_⟩
  have e : Complex.arg (Circle.exp t : ℂ) / Real.pi = t / Real.pi + ((2 * m : ℤ) : ℝ) := by
    rw [hm]
    push_cast
    field_simp
  change (⟨(DigitalLine.ofReal (t / Real.pi)).val + 4 * m⟩ : DigitalLine) =
    DigitalLine.ofReal (Complex.arg (Circle.exp t : ℂ) / Real.pi)
  rw [e]
  apply congrArg DigitalLine.mk
  rw [Int.floor_add_intCast, Int.ceil_add_intCast]
  simp only [DigitalLine.ofReal]
  ring

/-- A loop of the circle whose image in the digital circle is null is null. -/
theorem homotopic_refl_of_map {z : Circle} (p : Path z z)
    (h : (p.map circleMap.continuous).Homotopic (Path.refl (circleMap z))) :
    p.Homotopic (Path.refl z) := by
  let t₀ : ℝ := Complex.arg z
  have h₀ : p.toContinuousMap 0 = Circle.exp t₀ := p.source.trans (Circle.exp_arg z).symm
  let L := Circle.isCoveringMap_exp.liftPath p.toContinuousMap t₀ h₀
  have hL : ∀ s, Circle.exp (L s) = p s :=
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts _ _ h₀)
  have hL0 : L 0 = t₀ := Circle.isCoveringMap_exp.liftPath_zero ..
  let a : C(unitInterval, DigitalLine) :=
    ⟨fun s => DigitalLine.ofReal (L s / Real.pi),
      DigitalLine.continuous_ofReal.comp (L.continuous.div_const _)⟩
  have hcomp : (ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩ a).HomotopicRel
      (ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩ (ContinuousMap.const _ (a 0)))
      {0, 1} := by
    have e₁ : ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩ a =
        (p.map circleMap.continuous).toContinuousMap :=
      ContinuousMap.ext fun s => ((circleMap_exp (L s)).symm.trans (congrArg circleMap (hL s)))
    have e₂ : ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩
        (ContinuousMap.const _ (a 0)) = (Path.refl (circleMap z)).toContinuousMap :=
      ContinuousMap.ext fun _ => ((circleMap_exp (L 0)).symm.trans
        (congrArg circleMap ((hL 0).trans p.source)))
    rw [e₁, e₂]
    exact h
  obtain ⟨H⟩ := (isCoveringMap_proj.homotopicRel_iff_comp (f₀ := a) (f₁ := ContinuousMap.const _ (a 0))
    ⟨(0 : unitInterval), show (0 : unitInterval) ∈ ({0, 1} : Set unitInterval) from Or.inl rfl,
      rfl⟩).2 hcomp
  have hend : DigitalLine.ofReal (L 1 / Real.pi) = DigitalLine.ofReal (L 0 / Real.pi) := by
    have h₁ := H.eq_fst 0 (show (1 : unitInterval) ∈ ({0, 1} : Set _) from .inr rfl)
    have h₂ := H.eq_snd 0 (show (1 : unitInterval) ∈ ({0, 1} : Set _) from .inr rfl)
    exact h₁.symm.trans h₂
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (((hL 1).trans p.target).trans (((hL 0).trans p.source).symm))
  have hm0 : m = 0 := by
    have e : L 1 / Real.pi = L 0 / Real.pi + ((2 * m : ℤ) : ℝ) := by
      rw [hm]
      push_cast
      field_simp
    have h' := congrArg DigitalLine.val hend
    rw [e, DigitalLine.ofReal_add_intCast] at h'
    omega
  have hL1 : L 1 = t₀ := by rw [hm, hm0, hL0]; simp
  let l : Path t₀ t₀ := ⟨L, hL0, hL1⟩
  have hl := (SimplyConnectedSpace.paths_homotopic l (Path.refl t₀)).map Circle.exp
  obtain ⟨F⟩ := hl
  have e₁ : p = (l.map Circle.exp.continuous).cast (Circle.exp_arg z).symm
      (Circle.exp_arg z).symm := Path.ext (funext fun s => (hL s).symm)
  have e₂ : Path.refl z = ((Path.refl t₀).map Circle.exp.continuous).cast
      (Circle.exp_arg z).symm (Circle.exp_arg z).symm :=
    Path.ext (funext fun _ => (Circle.exp_arg z).symm)
  rw [e₁, e₂]
  exact ⟨F.cast rfl rfl⟩

/-- The map of the torus to the product of two digital circles. -/
noncomputable def torusMap : C(Circle × Circle, DigitalCircle × DigitalCircle) :=
  circleMap.prodMap circleMap

/-- The torus maps injectively on fundamental groups. -/
theorem injective_map_torusMap (x : Circle × Circle) :
    Function.Injective (FundamentalGroup.map torusMap x) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  induction c using Quotient.inductionOn with
  | _ p =>
    have h : (p.map torusMap.continuous).Homotopic (Path.refl (torusMap x)) := Quotient.exact hc
    have h₁ : (p.map continuous_fst).Homotopic (Path.refl x.1) :=
      homotopic_refl_of_map _ (h.map ⟨Prod.fst, continuous_fst⟩)
    have h₂ : (p.map continuous_snd).Homotopic (Path.refl x.2) :=
      homotopic_refl_of_map _ (h.map ⟨Prod.snd, continuous_snd⟩)
    obtain ⟨F⟩ := h₁
    obtain ⟨G⟩ := h₂
    exact Quotient.sound ⟨Path.Homotopic.prodHomotopy F G⟩

/-- A finite space has no boundary points as a manifold of dimension three. -/
theorem boundary_eq_empty_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    TopManifold.boundary 3 X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx' => ?_
  obtain ⟨Φ, hx, -⟩ := hx'
  have hfin : Φ.target.Finite :=
    Φ.image_source_eq_target ▸ (Set.toFinite Φ.source).image Φ
  have : T1Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T1Space { x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0 })
  have hclopen : IsClopen Φ.target := ⟨hfin.isClosed, Φ.open_target⟩
  have : PreconnectedSpace (EuclideanHalfSpace 3) := inferInstance
  have huniv := hclopen.eq_univ ⟨_, Φ.map_source hx⟩
  have : Finite (EuclideanHalfSpace 3) := Set.finite_univ_iff.1 (huniv ▸ hfin)
  have : Infinite (EuclideanHalfSpace 3) :=
    Infinite.of_injective (fun n : ℕ => ⟨EuclideanSpace.single 0 (n : ℝ), by simp⟩)
      fun m n h => by
        have h' := congrArg (fun y : EuclideanHalfSpace 3 => y.1 0) h
        simpa using h'
  exact not_finite (EuclideanHalfSpace 3)

/-- The product of two digital circles has no boundary points. -/
theorem boundary_prod_eq_empty :
    TopManifold.boundary 3 (DigitalCircle × DigitalCircle) = ∅ :=
  boundary_eq_empty_of_finite _

/-- No injective map from the torus to the product of two digital circles exists. -/
theorem not_injective_torus (f : Circle × Circle → DigitalCircle × DigitalCircle) :
    ¬ Function.Injective f := fun hf => by
  have := Finite.of_injective f hf
  have : Finite Circle := Finite.of_injective (fun z => (z, z)) fun _ _ h => congrArg Prod.fst h
  have : Infinite Circle :=
    Infinite.of_injective (fun n : ℕ => Circle.exp (Real.pi / (n + 1))) fun m n h => by
      have bound : ∀ k : ℕ, -Real.pi < Real.pi / (k + 1) ∧ Real.pi / (k + 1) ≤ Real.pi := fun k =>
        ⟨lt_trans (neg_lt_zero.2 Real.pi_pos) (by positivity),
          div_le_self Real.pi_pos.le (le_add_of_nonneg_left k.cast_nonneg)⟩
      have h' := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
      simp only [Circle.arg_exp (bound m).1 (bound m).2, Circle.arg_exp (bound n).1 (bound n).2] at h'
      rw [div_eq_div_iff (by positivity) (by positivity)] at h'
      exact_mod_cast add_right_cancel (mul_left_cancel₀ Real.pi_ne_zero h').symm
  exact not_finite Circle

end DigitalCircle
