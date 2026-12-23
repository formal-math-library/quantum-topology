import Canon.Lemmas.Supergeometry.Line.CliffordAlgebra
import Canon.Lemmas.Supergeometry.Line.NoClosedSpinors
import Canon.Supergeometry.EuclideanLine.Twist.FockModule

/-!
# Fock modules of bordisms of dimension `1|1`

## Main results

* `Supermanifold.LineBordism.isFockModule_refl`: the Fock module of the identity bordism of an
  object is the Clifford algebra of the object.
* `Supermanifold.LineBordism.isFockModule_iff_bijective`: the Fock module of a closed bordism
  is the line of vacua.
* `Supermanifold.isBoundaryValue_pointInterval_iff`: the boundary values of the harmonic spinors on
  an interval.
-/

open TopologicalSpace Set Topology Module
open CliffordAlgebra (ι)

noncomputable section

universe u

namespace Supermanifold

/-- The top exterior power of a vector space has dimension one. -/
theorem finrank_alternatingMap {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ}
    (h : finrank ℝ M = k) : finrank ℝ (M [⋀^Fin k]→ₗ[ℝ] ℝ) = 1 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [← AlternatingMap.constLinearEquivOfIsEmpty.finrank_eq, finrank_self]
  · have := Module.finite_of_finrank_pos (hk.trans_eq h.symm)
    let b := finBasisOfFinrankEq ℝ M h
    exact (finrank_eq_one_iff_of_nonzero' b.det b.det_ne_zero).2 fun f =>
      ⟨f b, (f.eq_smul_basis_det b).symm⟩

namespace LineBordism

/-- Let the closed components of a bordism have harmonic spinors of dimension `k` and let the
boundary values of harmonic spinors be the pairs `(σ a, a)`.  Then the Fock module is the Clifford
algebra of the outgoing end, which acts by multiplication from the left, while that of the incoming
end acts from the right, after the homomorphism `f` with `f a = (-1)ᵏ σ a`. -/
theorem isFockModule_of_algHom {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} {k : ℕ} (hk : Module.rank ℝ B.closedSpinors = k)
    (e : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] ℝ) {Q₀ : QuadraticForm ℝ Y₀.Spinor}
    {Q₁ : QuadraticForm ℝ Y₁.Spinor} (h₀ : Y₀.IsGreenForm Q₀) (h₁ : Y₁.IsGreenForm Q₁)
    {σ : Y₀.Spinor → Y₁.Spinor} (hσ : ∀ a₁ a₀, B.IsBoundaryValue a₁ a₀ ↔ a₁ = σ a₀)
    (f : CliffordAlgebra Q₀ →ₐ[ℝ] CliffordAlgebra Q₁)
    (hf : ∀ a, f (ι Q₀ a) = (-1 : ℤ) ^ k • ι Q₁ (σ a)) :
    B.IsFockModule (.mul ℝ (CliffordAlgebra Q₀)) 1 (ι Q₀) (.mul ℝ (CliffordAlgebra Q₁)) 1 (ι Q₁)
      (.mul ℝ _) ((LinearMap.mul ℝ (CliffordAlgebra Q₁)).compl₂ f.toLinearMap)
        (e.toLinearMap.smulRight 1) := by
  have hb : IsBimodule (.mul ℝ (CliffordAlgebra Q₀)) 1 (.mul ℝ (CliffordAlgebra Q₁)) 1 (.mul ℝ _)
      ((LinearMap.mul ℝ (CliffordAlgebra Q₁)).compl₂ f.toLinearMap) :=
    ⟨fun x => ⟨one_mul x, (congrArg (x * ·) (map_one f)).trans (mul_one x)⟩, mul_assoc,
      fun x a b => (congrArg (x * ·) (map_mul f a b)).trans (mul_assoc x _ _).symm,
      fun a x _ => (mul_assoc a x _).symm⟩
  refine ⟨h₀.isCliffordAlgebra, h₁.isCliffordAlgebra, hk, hb, fun d a₁ a₀ h => ?_,
    fun {W} _ _ l r hb v hv => ?_⟩
  · obtain rfl := (hσ _ _).1 h
    rcases neg_one_pow_eq_or ℤ k with hk | hk <;> simp [hf, hk]
  · let w := v (e.symm 1)
    have hm (a b x) : l (a * b) x = l a (l b x) := hb.2.1 a b x
    have hw (y : CliffordAlgebra Q₀) : l (f y) w = r w y := by
      induction y using CliffordAlgebra.left_induction with
      | algebraMap t =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_smul,
          LinearMap.smul_apply, (hb.1 w).1, (hb.1 w).2]
      | add x y hx hy => rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hy]
      | ι_mul x a hx =>
        have h : l (f (ι Q₀ a)) w = r w (ι Q₀ a) := by
          have h := hv (e.symm 1) _ _ ((hσ _ a).2 rfl)
          rw [hf]
          rcases neg_one_pow_eq_or ℤ k with hk | hk <;> simp [hk, h, w]
        rw [map_mul, hm, hx]
        exact (hb.2.2.2 _ _ _).trans ((congrArg (r · x) h).trans (hb.2.2.1 _ _ _).symm)
    refine ⟨l.flip w, ⟨fun a x => hm a x w, fun x a => ?_, fun d => ?_⟩, fun L hL => ?_⟩
    · exact (hm x _ w).trans ((congrArg (l x) (hw a)).trans (hb.2.2.2 x w a))
    · obtain ⟨t, rfl⟩ := e.symm.surjective d
      simp [(hb.1 w).1, w, ← map_smul]
    · refine LinearMap.ext fun x => ?_
      have h : (e.toLinearMap.smulRight (1 : CliffordAlgebra Q₁)) (e.symm 1) = 1 := by simp
      exact (congrArg L (mul_one x)).symm.trans ((hL.1 x 1).trans
        (congrArg (l x) ((congrArg L h).symm.trans (hL.2.2 (e.symm 1)))))

/-- If the boundary values of harmonic spinors are the pairs `(σ a, a)`, with an isometry `σ`, the
Fock module is the Clifford algebra, on which the Clifford algebra of the outgoing end acts by
multiplication from the left and that of the incoming end, after `σ`, from the right. -/
theorem isFockModule_of_isometry {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} (hB : B.closedSpinors = ⊥) {Q₀ : QuadraticForm ℝ Y₀.Spinor}
    {Q₁ : QuadraticForm ℝ Y₁.Spinor} (h₀ : Y₀.IsGreenForm Q₀) (h₁ : Y₁.IsGreenForm Q₁)
    (σ : Q₀.IsometryEquiv Q₁) (hσ : ∀ a₁ a₀, B.IsBoundaryValue a₁ a₀ ↔ a₁ = σ a₀) :
    B.IsFockModule (.mul ℝ (CliffordAlgebra Q₀)) 1 (ι Q₀) (.mul ℝ (CliffordAlgebra Q₁)) 1 (ι Q₁)
      (.mul ℝ _) ((LinearMap.mul ℝ (CliffordAlgebra Q₁)).compl₂
        (CliffordAlgebra.map σ.toIsometry).toLinearMap) (multiples _ 1) :=
  isFockModule_of_algHom (k := 0) (by rw [hB, rank_bot, Nat.cast_zero])
    AlternatingMap.constLinearEquivOfIsEmpty.symm h₀ h₁ hσ _ fun a =>
      (CliffordAlgebra.map_apply_ι _ a).trans (one_smul ℤ _).symm

/-- The boundary values of harmonic spinors on an identity bordism are the pairs of equal
spinors. -/
theorem isBoundaryValue_refl_iff {S : Supermanifold.{u}} (hS : S.IsPoint) {Y : LineObject S}
    {a₁ a₀ : Y.Spinor} : Y.refl.IsBoundaryValue a₁ a₀ ↔ a₁ = a₀ := by
  have key {U : Opens Y.total.space} {b : Y.total.functions U} {a : Y.core.functions ⊤} :
      (Y.refl.outgoing.comp Y.inclGerm).IsPullback b a ↔ Y.inclGerm.IsPullback b a :=
    Germ.isPullback_ofSubset_comp (core_refl Y).superset
  constructor
  · rintro ⟨U, -, b, -, h₁, h₀⟩
    exact Subtype.ext ((key.1 h₁).unique (key.1 h₀))
  · rintro rfl
    obtain ⟨U, hU, b, hb, e⟩ := Y.exists_mem_harmonicSpinors hS a₁
    exact ⟨U, (core_refl Y).subset.trans hU, b, hb, key.2 e, key.2 e⟩

/-- The Fock module of the identity bordism of an object is its Clifford algebra. -/
theorem isFockModule_refl {S : Supermanifold.{0}} {Y : LineObject S} {Q : QuadraticForm ℝ Y.Spinor}
    (hQ : Y.IsGreenForm Q) :
    Y.refl.IsFockModule (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q) (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q)
      (.mul ℝ _) (.mul ℝ _) (multiples _ 1) := by
  have h := isFockModule_of_isometry (closedSpinors_refl hQ.1 Y) hQ hQ (.refl Q) fun _ _ =>
    isBoundaryValue_refl_iff hQ.1
  have e : CliffordAlgebra.map (QuadraticMap.IsometryEquiv.refl Q).toIsometry = .id ℝ _ :=
    CliffordAlgebra.map_id Q
  rwa [e] at h

variable {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {A₀ A₁ V : Type u} [AddCommGroup A₀]
  [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup V] [Module ℝ V]

/-- The Fock module of a bordism between objects without cores is the line of vacua. -/
theorem isFockModule_iff_bijective [IsEmpty Y₀.core.space] [IsEmpty Y₁.core.space]
    {B : LineBordism Y₀ Y₁} {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
    {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁} {l : A₁ →ₗ[ℝ] V →ₗ[ℝ] V}
    {r : V →ₗ[ℝ] A₀ →ₗ[ℝ] V} {k : ℕ} {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
    (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀) (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁)
    (hk : Module.rank ℝ B.closedSpinors = k) (hb : IsBimodule m₀ e₀ m₁ e₁ l r) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v ↔ Function.Bijective v := by
  obtain ⟨f₀, hf₀, hf₀', he₀⟩ := h₀.exists_eq_smul
  obtain ⟨f₁, hf₁, hf₁', he₁⟩ := h₁.exists_eq_smul
  have hv {W : Type u} [AddCommGroup W] [Module ℝ W] (l : A₁ →ₗ[ℝ] W →ₗ[ℝ] W)
      (r : W →ₗ[ℝ] A₀ →ₗ[ℝ] W) (x : W) : B.IsVacuum j₀ j₁ l r k x := fun a₁ a₀ _ => by
    rw [Subsingleton.elim a₁ 0, Subsingleton.elim a₀ 0, map_zero, map_zero, map_zero, map_zero,
      LinearMap.zero_apply, smul_zero]
  have hs {W : Type u} [AddCommGroup W] [Module ℝ W] {l : A₁ →ₗ[ℝ] W →ₗ[ℝ] W}
      {r : W →ₗ[ℝ] A₀ →ₗ[ℝ] W} (hb : IsBimodule m₀ e₀ m₁ e₁ l r) :
      (∀ a x, l a x = f₁ a • x) ∧ ∀ x a, r x a = f₀ a • x := by
    refine ⟨fun a x => ?_, fun x a => ?_⟩
    · rw [he₁ a, map_smul, LinearMap.smul_apply, (hb.1 x).1, map_smul, hf₁, smul_eq_mul, mul_one]
    · rw [he₀ a, map_smul, (hb.1 x).2, map_smul, hf₀, smul_eq_mul, mul_one]
  have hb' (W : Type u) [AddCommGroup W] [Module ℝ W] :
      IsBimodule m₀ e₀ m₁ e₁ (f₁.smulRight (.id : W →ₗ[ℝ] W)) (f₀.smulRight .id).flip :=
    ⟨fun x => by simp [hf₀, hf₁], fun a b x => by simp [hf₁', mul_smul, smul_comm (f₁ a) (f₁ b)],
      fun x a b => by simp [hf₀', mul_smul], fun a x b => by simp [smul_comm (f₁ a) (f₀ b)]⟩
  refine ⟨fun ⟨_, _, _, _, _, h⟩ => ⟨?_, ?_⟩, fun h => ⟨h₀, h₁, hk, hb, fun d => hv _ _ _,
    fun {W} _ _ l' r' hb' v' _ => ?_⟩⟩
  · obtain ⟨L, hL, -⟩ := h _ _ (hb' _) .id fun d => hv _ _ _
    exact Function.LeftInverse.injective hL.2.2
  · have e := (h _ _ (hb' _) 0 fun d => hv _ _ _).unique (y₁ := (LinearMap.range v).mkQ) (y₂ := 0)
      ⟨fun a x => (congrArg _ ((hs hb).1 a x)).trans (map_smul _ _ _),
        fun x a => (congrArg _ ((hs hb).2 x a)).trans (map_smul _ _ _),
        fun d => (Submodule.Quotient.mk_eq_zero _).2 ⟨d, rfl⟩⟩ ⟨fun _ _ => (map_zero _).symm,
        fun _ _ => by simp, fun _ => rfl⟩
    exact fun x => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun e x)
  · let e := LinearEquiv.ofBijective v h
    refine ⟨v' ∘ₗ e.symm.toLinearMap, ⟨fun a x => ?_, fun x a => ?_, fun d => ?_⟩, fun L hL => ?_⟩
    · rw [(hs hb).1, (hs hb').1, map_smul]
    · rw [(hs hb).2, (hs hb').2, map_smul]
    · exact congrArg v' (e.symm_apply_apply d)
    · refine LinearMap.ext fun x => ?_
      obtain ⟨d, rfl⟩ := e.surjective x
      exact (hL.2.2 d).trans (congrArg v' (e.symm_apply_apply d)).symm

/-- So it is a line. -/
theorem IsFockModule.finrank_eq_one [IsEmpty Y₀.core.space] [IsEmpty Y₁.core.space]
    {B : LineBordism Y₀ Y₁} {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
    {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁} {l : A₁ →ₗ[ℝ] V →ₗ[ℝ] V}
    {r : V →ₗ[ℝ] A₀ →ₗ[ℝ] V} {k : ℕ} {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) : finrank ℝ V = 1 := by
  have hv := (isFockModule_iff_bijective h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h
  exact (LinearEquiv.ofBijective v hv).finrank_eq.symm.trans
    (finrank_alternatingMap (finrank_eq_of_rank_eq h.2.2.1))

/-- There is exactly one isomorphism between two Fock modules over the same Clifford algebras. -/
theorem IsFockModule.existsUnique_linearEquiv {V' : Type u} [AddCommGroup V'] [Module ℝ V']
    {B : LineBordism Y₀ Y₁} {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
    {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁} {l : A₁ →ₗ[ℝ] V →ₗ[ℝ] V}
    {r : V →ₗ[ℝ] A₀ →ₗ[ℝ] V} {l' : A₁ →ₗ[ℝ] V' →ₗ[ℝ] V'} {r' : V' →ₗ[ℝ] A₀ →ₗ[ℝ] V'} {k : ℕ}
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
    {v' : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V'}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) (h' : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l' r' v') :
    ∃! e : V ≃ₗ[ℝ] V', (∀ a x, e (l a x) = l' a (e x)) ∧ (∀ x a, e (r x a) = r' (e x) a) ∧
      ∀ d, e (v d) = v' d := by
  obtain ⟨-, -, -, hb, hv, h⟩ := h
  obtain ⟨-, -, -, hb', hv', h'⟩ := h'
  obtain ⟨L, hL, hu⟩ := h _ _ hb' _ hv'
  obtain ⟨L', hL', -⟩ := h' _ _ hb _ hv
  have e₁ : L' ∘ₗ L = .id := (h _ _ hb _ hv).unique
    ⟨fun a x => (congrArg L' (hL.1 a x)).trans (hL'.1 a (L x)), fun x a =>
      (congrArg L' (hL.2.1 x a)).trans (hL'.2.1 (L x) a), fun d =>
      (congrArg L' (hL.2.2 d)).trans (hL'.2.2 d)⟩ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have e₂ : L ∘ₗ L' = .id := (h' _ _ hb' _ hv').unique
    ⟨fun a x => (congrArg L (hL'.1 a x)).trans (hL.1 a (L' x)), fun x a =>
      (congrArg L (hL'.2.1 x a)).trans (hL.2.1 (L' x) a), fun d =>
      (congrArg L (hL'.2.2 d)).trans (hL.2.2 d)⟩ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  exact ⟨.ofLinearMap L L' e₂ e₁, hL, fun e he => LinearEquiv.toLinearMap_injective (hu e he)⟩

end LineBordism

/-- The boundary values of harmonic spinors on an interval are equal up to the sign by which the odd
coordinate changes. -/
theorem isBoundaryValue_pointInterval_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : ℤˣ)
    {a₁ a₀ : pointObject.Spinor} :
    (pointInterval hℓ ε).IsBoundaryValue a₁ a₀ ↔ a₁ = ((ε : ℤ) : ℝ) • a₀ := by
  have hε : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  constructor
  · rintro ⟨U, hU, b, hb, k₁, k₀⟩
    obtain ⟨r, hr⟩ := exists_coefficient hℓ (fun t ht => hU (timePoint_mem_core hℓ ε ht)) hb
    obtain rfl : a₁ = pointSpinor r := Subtype.ext (k₁.unique
      (isPullback_outgoing_pointInterval hℓ ε (hr 0 ⟨le_rfl, hℓ⟩)))
    obtain rfl : a₀ = pointSpinor (r * (ε : ℤ)) := Subtype.ext (k₀.unique
      (isPullback_incoming_pointInterval hℓ ε (hr ℓ ⟨hℓ, le_rfl⟩)))
    have h : r = ((ε : ℤ) : ℝ) • (r * (ε : ℤ)) := by
      rw [smul_eq_mul, mul_left_comm, hε, mul_one]
    exact (congrArg pointSpinor h).trans (pointSpinor.map_smul _ _)
  · rintro rfl
    obtain ⟨s, rfl⟩ := pointSpinor.surjective a₀
    obtain ⟨b, hb, l₁, l₀⟩ := exists_mem_harmonicSpinors_pointInterval hℓ ε (((ε : ℤ) : ℝ) * s)
    have h : ((ε : ℤ) : ℝ) * s * (ε : ℤ) = s := by rw [mul_right_comm, hε, one_mul]
    exact ⟨⊤, fun _ _ => trivial, b, hb, congrArg Subtype.val (pointSpinor.map_smul _ s) ▸ l₁,
      h ▸ l₀⟩

end Supermanifold

end
