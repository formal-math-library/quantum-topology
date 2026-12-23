import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace

/-!
# Infinitesimal changes of resolutions

Let `ε ^ 2 = 0` in `S` and let `u` and `v = u + ε u χ` be two base changes along `R → S` of a
complex with an endomorphism `χ`. If `F` lifts `χ` to a free resolution, the images of the
resolution differ by the determinant `1 + ε (tr F₀ - tr F₁)`.

## Main results

* `SatakeTheory.CoarseFunctor.Bundles.det_oneAdd`: the determinant of `1 + ε F`.
* `SatakeTheory.CoarseFunctor.Bundles.transition_infinitesimal`: the change of resolutions.
* `SatakeTheory.CoarseFunctor.Bundles.exists_value_infinitesimal`: the change of elements of the
  determinant line for a complex over a field.
-/

open Matrix DetCohomology

namespace SatakeTheory.CoarseFunctor.Bundles

universe u

section Det

variable {R : Type u} [CommRing R] {C : TwoTerm R} {ε : R}

/-- The map `1 + ε F` of a two-term complex. -/
def oneAdd (ε : R) (F : TwoTerm.Hom C C) : TwoTerm.Hom C C :=
  ⟨1 + ε • F.f₀, 1 + ε • F.f₁, by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, F.comm, Matrix.mul_one,
      Matrix.one_mul]⟩

/-- The determinant of `1 + ε M` for a matrix. -/
theorem det_one_add_smul_of_sq (hε : ε * ε = 0) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (1 + ε • M).det = 1 + ε * M.trace := by
  rw [Matrix.det_one_add_smul, pow_two, hε, mul_zero, add_zero, mul_comm]

/-- The inverse of `1 + ε M` is `1 - ε M`. -/
theorem one_add_smul_mul (hε : ε * ε = 0) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (1 + ε • M) * (1 + ε • -M) = 1 := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hε, zero_smul, add_zero, smul_neg, add_neg_cancel_right]

/-- **The determinant of `1 + ε F` is `1 + ε (tr F₀ - tr F₁)`.** -/
theorem det_oneAdd (hε : ε * ε = 0) (F : TwoTerm.Hom C C) :
    (oneAdd ε F).det = 1 + ε * (F.f₀.trace - F.f₁.trace) := by
  have h {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : (1 + ε • -M) * (1 + ε • M) = 1 := by
    simpa using one_add_smul_mul hε (-M)
  let s : (oneAdd ε F).Splitting :=
    { u := 0
      v := 1 + ε • -F.f₁
      inv := fromBlocks (1 + ε • -F.f₀) 0 (-((1 + ε • F.f₁) * C.d * (1 + ε • -F.f₀))) (1 + ε • F.f₁)
      section_eq := by
        rw [Matrix.mul_zero, sub_zero]
        exact one_add_smul_mul hε _
      block_mul_inv := by
        simp only [oneAdd, TwoTerm.Hom.block, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add, one_add_smul_mul hε, h, Matrix.mul_neg, ← Matrix.mul_assoc,
          Matrix.one_mul, add_neg_cancel, neg_zero, fromBlocks_one]
      inv_mul_block := by
        simp only [oneAdd, TwoTerm.Hom.block, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add, one_add_smul_mul hε, h, Matrix.neg_mul, Matrix.mul_assoc,
          Matrix.mul_one, neg_add_cancel, fromBlocks_one] }
  rw [TwoTerm.Hom.det_eq s, TwoTerm.Hom.blockDet, dif_pos rfl, numberedDet_self]
  show TwoTerm.Hom.sign R C.rk₁ C.rk₁ * (fromBlocks (1 + ε • F.f₀) 0 C.d (1 + ε • -F.f₁)).det = _
  rw [det_fromBlocks_zero₁₂, det_one_add_smul_of_sq hε, det_one_add_smul_of_sq hε,
    TwoTerm.Hom.sign, (Nat.even_mul_succ_self C.rk₁).neg_one_pow, trace_neg]
  linear_combination (-F.f₀.trace * F.f₁.trace) * hε

end Det

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
  {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module S N₀] [Module S N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[S] N₁} {u₀ v₀ : M₀ →+ N₀} {u₁ v₁ : M₁ →+ N₁}

/-- The semilinear extension of a map out of a free module. -/
theorem ofColumns_comp {u : M₀ →+ N₀} (hu : φ.IsBaseChangeMap u) {n : ℕ}
    (ψ : (Fin n → R) →ₗ[R] M₀) (w : Fin n → R) :
    ofColumns (R := S) (fun i ↦ u (ψ (Pi.single i 1))) (φ ∘ w) = u (ψ w) := by
  have hw : w = ∑ i, w i • Pi.single i (1 : R) := by
    simpa using (Pi.basisFun R (Fin n)).sum_repr w |>.symm
  conv_rhs => rw [hw]
  rw [ofColumns, Module.Basis.constr_apply_fintype]
  simp [hu.map_smul]

/-- **Infinitesimal changes of resolutions**: the images of a resolution under `u` and `u + ε u χ`
differ by the determinant of `1 + ε χ` on the resolution. -/
theorem transition_infinitesimal [Module.Projective R M₁] (hu₀ : φ.IsBaseChangeMap u₀)
    (hu₁ : φ.IsBaseChangeMap u₁) (hu : ∀ m, d' (u₀ m) = u₁ (d m)) (hv₀ : φ.IsBaseChangeMap v₀)
    (hv₁ : φ.IsBaseChangeMap v₁) (hv : ∀ m, d' (v₀ m) = v₁ (d m)) {ε : S} (hε : ε * ε = 0)
    (χ : Square d d) (h₀ : ∀ m, v₀ m = u₀ m + ε • u₀ (χ.φ₀ m))
    (h₁ : ∀ m, v₁ m = u₁ m + ε • u₁ (χ.φ₁ m)) (a : Res d) {F : TwoTerm.Hom a.1.cx a.1.cx}
    {h : (Fin a.1.cx.rk₁ → R) →ₗ[R] M₀} (hF : Approx.IsLift (a.1.push χ) a.1 F h) :
    transition (d := d') ⟨_, Approx.isQuis_mapAlong hv₀ hv₁ hv a.2⟩
        ⟨_, Approx.isQuis_mapAlong hu₀ hu₁ hu a.2⟩ =
      1 + ε * φ (F.f₀.trace - F.f₁.trace) := by
  have hs {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (i : Fin n) :
      M.map φ *ᵥ Pi.single i 1 = φ ∘ (M *ᵥ Pi.single i 1) := by
    ext j
    simp
  let A := a.1.mapAlong φ hv₀ hv₁ hv
  let B := a.1.mapAlong φ hu₀ hu₁ hu
  let K : (Fin a.1.cx.rk₁ → S) →ₗ[S] N₀ := ε • ofColumns fun i ↦ u₀ (h (Pi.single i 1))
  have hl : Approx.IsLift A B (oneAdd ε (F.map φ)) K := by
    refine ⟨fun x ↦ LinearMap.congr_fun (ext_single (f := B.ψ₀ ∘ₗ toLin' (oneAdd ε (F.map φ)).f₀)
        (g := A.ψ₀ + K ∘ₗ toLin' (a.1.cx.d.map φ)) fun i ↦ ?_) x,
      fun y ↦ LinearMap.congr_fun (ext_single (f := B.ψ₁ ∘ₗ toLin' (oneAdd ε (F.map φ)).f₁)
        (g := A.ψ₁ + d' ∘ₗ K) fun i ↦ ?_) y⟩
    · have e : a.1.ψ₀ (F.f₀ *ᵥ Pi.single i 1) = χ.φ₀ (a.1.ψ₀ (Pi.single i 1)) +
        h (a.1.cx.d *ᵥ Pi.single i 1) := hF.1 (Pi.single i 1)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, toLin'_apply,
        oneAdd, TwoTerm.Hom.map, map_add, map_smul, ofColumns_single, hs, ofColumns_comp hu₀, A, B,
        K, toLin'_one, LinearMap.id_apply, e, h₀, smul_add, add_assoc]
    · have e : a.1.ψ₁ (F.f₁ *ᵥ Pi.single i 1) = χ.φ₁ (a.1.ψ₁ (Pi.single i 1)) +
        d (h (Pi.single i 1)) := hF.2 (Pi.single i 1)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, toLin'_apply,
        oneAdd, TwoTerm.Hom.map, map_add, map_smul, ofColumns_single, hs, ofColumns_comp hu₁, A, B,
        K, toLin'_one, LinearMap.id_apply, e, h₁, hu, smul_add, add_assoc]
  rw [← det_eq_transition hl, det_oneAdd hε]
  simp [TwoTerm.Hom.map, Matrix.trace]

/-- Images of approximations compose. -/
theorem mapAlong_mapAlong {T P₀ P₁ : Type u} [CommRing T] [AddCommGroup P₀] [AddCommGroup P₁]
    [Module T P₀] [Module T P₁] {d'' : P₀ →ₗ[T] P₁} {θ : S →+* T} {w₀ : N₀ →+ P₀} {w₁ : N₁ →+ P₁}
    (hu₀ : φ.IsBaseChangeMap u₀) (hu₁ : φ.IsBaseChangeMap u₁) (hu : ∀ m, d' (u₀ m) = u₁ (d m))
    (hw₀ : θ.IsBaseChangeMap w₀) (hw₁ : θ.IsBaseChangeMap w₁) (hw : ∀ m, d'' (w₀ m) = w₁ (d' m))
    (a : Approx d) : (a.mapAlong φ hu₀ hu₁ hu).mapAlong θ hw₀ hw₁ hw =
      a.mapAlong (θ.comp φ) (hu₀.comp hw₀) (hu₁.comp hw₁)
        fun m ↦ (hw (u₀ m)).trans (congrArg w₁ (hu m)) := by
  have key : ∀ (C : TwoTerm T) (p p' : (Fin C.rk₀ → T) →ₗ[T] P₀) (q q' : (Fin C.rk₁ → T) →ₗ[T] P₁)
      (h h'), p = p' → q = q' → (⟨C, p, q, h⟩ : Approx d'') = ⟨C, p', q', h'⟩ := by
    rintro C p _ q _ h h' rfl rfl
    rfl
  exact key (a.cx.map (θ.comp φ)) _ _ _ _ _ _
    (congrArg _ (funext fun i ↦ congrArg w₀ (ofColumns_single _ i)))
    (congrArg _ (funext fun i ↦ congrArg w₁ (ofColumns_single _ i)))

section Trace

variable {k : Type u} [Field k] {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [Module k M₀]
  [Module k M₁] {d : M₀ →ₗ[k] M₁}

/-- The trace of a map with a given matrix. -/
theorem trace_eq_of_forall_mulVec {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) (f : V →ₗ[k] V) (F : Matrix (Fin n) (Fin n) k)
    (h : ∀ x, b.equivFun.symm (F *ᵥ x) = f (b.equivFun.symm x)) :
    F.trace = LinearMap.trace k V f := by
  rw [LinearMap.trace_eq_matrix_trace k b]
  refine congrArg Matrix.trace (Matrix.ext fun i j ↦ ?_)
  have h' := congrArg (fun v ↦ b.equivFun v i) (h (Pi.single j 1))
  simp only [LinearEquiv.apply_symm_apply, mulVec_single_one, col_apply] at h'
  simpa [LinearMap.toMatrix_apply] using h'

/-- **Over a field an endomorphism of a complex with finite cohomology lifts to a resolution** on
which the difference of the traces is that on cohomology. -/
theorem exists_lift_trace_eq [FiniteDimensional k (LinearMap.ker d)]
    [FiniteDimensional k (M₁ ⧸ LinearMap.range d)] (χ : Square d d)
    (f₀ : Module.End k (LinearMap.ker d)) (h₀ : ∀ m, (f₀ m : M₀) = χ.φ₀ m)
    (f₁ : Module.End k (M₁ ⧸ LinearMap.range d))
    (h₁ : ∀ m, f₁ ((LinearMap.range d).mkQ m) = (LinearMap.range d).mkQ (χ.φ₁ m)) :
    ∃ (a : Res d) (F : TwoTerm.Hom a.1.cx a.1.cx) (h : (Fin a.1.cx.rk₁ → k) →ₗ[k] M₀),
      Approx.IsLift (a.1.push χ) a.1 F h ∧
        F.f₀.trace - F.f₁.trace = LinearMap.trace k _ f₀ - LinearMap.trace k _ f₁ := by
  obtain ⟨n₀, b₀⟩ : ∃ n, Nonempty (Module.Basis (Fin n) k (LinearMap.ker d)) :=
    ⟨_, ⟨Module.finBasis k _⟩⟩
  obtain ⟨n₁, b₁⟩ : ∃ n, Nonempty (Module.Basis (Fin n) k (M₁ ⧸ LinearMap.range d)) :=
    ⟨_, ⟨Module.finBasis k _⟩⟩
  obtain ⟨b₀⟩ := b₀
  obtain ⟨b₁⟩ := b₁
  choose m hm using fun i ↦ (LinearMap.range d).mkQ_surjective (b₁ i)
  let ψ₀ : (Fin n₀ → k) →ₗ[k] M₀ := (LinearMap.ker d).subtype ∘ₗ b₀.equivFun.symm.toLinearMap
  let ψ₁ : (Fin n₁ → k) →ₗ[k] M₁ := ofColumns m
  have hψ : ∀ y, (LinearMap.range d).mkQ (ψ₁ y) = b₁.equivFun.symm y :=
    LinearMap.congr_fun (ext_single (f := (LinearMap.range d).mkQ ∘ₗ ψ₁)
      (g := b₁.equivFun.symm.toLinearMap) fun i ↦ by simp [ψ₁, ofColumns_single, hm])
  have hd : ∀ m, (LinearMap.range d).mkQ (d m) = 0 := fun m ↦
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self d m)
  let a : Approx d := ⟨⟨n₀, n₁, 0⟩, ψ₀, ψ₁, fun x ↦ (b₀.equivFun.symm x).2.trans
    ((congrArg ψ₁ (Matrix.zero_mulVec x)).trans (map_zero ψ₁)).symm⟩
  have ha : a.IsQuis := by
    refine ⟨fun x _ hx ↦ ?_, fun m hm ↦ ?_, fun y m hy ↦ ?_, fun m ↦ ?_⟩
    · exact b₀.equivFun.symm.injective ((Subtype.ext hx).trans (map_zero _).symm)
    · exact ⟨b₀.equivFun ⟨m, hm⟩, Matrix.zero_mulVec _,
        congrArg Subtype.val (b₀.equivFun.symm_apply_apply ⟨m, hm⟩)⟩
    · have h := (hψ y).symm.trans ((congrArg _ hy).trans (hd m))
      exact ⟨0, (Matrix.mulVec_zero _).trans (b₁.equivFun.symm.map_eq_zero_iff.1 h).symm⟩
    · obtain ⟨n, hn⟩ := (Submodule.Quotient.eq (LinearMap.range d)).1
        ((hψ (b₁.equivFun ((LinearMap.range d).mkQ m))).trans (b₁.equivFun.symm_apply_apply _)).symm
      exact ⟨_, n, by rw [hn]; exact (add_sub_cancel _ _).symm⟩
  obtain ⟨F, h, hF⟩ := Approx.exists_lift (a.push χ) a ha
  refine ⟨⟨a, ha⟩, F, h, hF, congrArg₂ (· - ·) (trace_eq_of_forall_mulVec b₀ _ _ fun x ↦ ?_)
    (trace_eq_of_forall_mulVec b₁ _ _ fun x ↦ ?_)⟩
  · refine Subtype.ext ((hF.1 x).trans (Eq.trans ?_ (h₀ _).symm))
    exact (congrArg (fun z ↦ χ.φ₀ (ψ₀ x) + h z) (Matrix.zero_mulVec x)).trans
      ((congrArg _ (map_zero h)).trans (add_zero _))
  · refine (hψ _).symm.trans ((congrArg _ (hF.2 x)).trans ?_)
    rw [map_add, hd, add_zero, ← hψ]
    exact (h₁ _).symm

/-- **The weight of a determinant line**: elements with the same values at the images under
`w + ε w χ` and `w` of the resolutions of a complex over a field differ by `1 + ε t`, where `t` is
the difference of the traces of `χ` on the cohomology. -/
theorem exists_value_infinitesimal {R S N₀ N₁ P₀ P₁ : Type u} [CommRing R] [CommRing S]
    [AddCommGroup N₀] [AddCommGroup N₁] [Module R N₀] [Module R N₁] [AddCommGroup P₀]
    [AddCommGroup P₁] [Module S P₀] [Module S P₁] [Module.Projective R N₁] {c : N₀ →ₗ[R] N₁}
    {d' : P₀ →ₗ[S] P₁} {g : k →+* R} {θ θ' : R →+* S} {u₀ : M₀ →+ N₀} {u₁ : M₁ →+ N₁}
    {v₀ w₀ : N₀ →+ P₀} {v₁ w₁ : N₁ →+ P₁} [FiniteDimensional k (LinearMap.ker d)]
    [FiniteDimensional k (M₁ ⧸ LinearMap.range d)] (hu₀ : g.IsBaseChangeMap u₀)
    (hu₁ : g.IsBaseChangeMap u₁) (hu : ∀ m, c (u₀ m) = u₁ (d m)) (hv₀ : θ'.IsBaseChangeMap v₀)
    (hv₁ : θ'.IsBaseChangeMap v₁) (hv : ∀ m, d' (v₀ m) = v₁ (c m)) (hw₀ : θ.IsBaseChangeMap w₀)
    (hw₁ : θ.IsBaseChangeMap w₁) (hw : ∀ m, d' (w₀ m) = w₁ (c m)) (hθ : θ' = θ) {ε : S}
    (hε : ε * ε = 0) (χ : Square d d) (h₀ : ∀ m, v₀ (u₀ m) = w₀ (u₀ m) + ε • w₀ (u₀ (χ.φ₀ m)))
    (h₁ : ∀ m, v₁ (u₁ m) = w₁ (u₁ m) + ε • w₁ (u₁ (χ.φ₁ m)))
    (f₀ : Module.End k (LinearMap.ker d)) (hf₀ : ∀ m, (f₀ m : M₀) = χ.φ₀ m)
    (f₁ : Module.End k (M₁ ⧸ LinearMap.range d))
    (hf₁ : ∀ m, f₁ ((LinearMap.range d).mkQ m) = (LinearMap.range d).mkQ (χ.φ₁ m))
    (ω η : detLine d') (z : Res c → R)
    (hω : ∀ r : Res c, ω.1 ⟨_, Approx.isQuis_mapAlong hv₀ hv₁ hv r.2⟩ = θ' (z r))
    (hη : ∀ r : Res c, η.1 ⟨_, Approx.isQuis_mapAlong hw₀ hw₁ hw r.2⟩ = θ (z r)) :
    ∃ r : Res d', ω.1 r =
      (1 + ε * θ (g (LinearMap.trace k _ f₀ - LinearMap.trace k _ f₁))) * η.1 r := by
  subst hθ
  obtain ⟨a, F, h, hF, ht⟩ := exists_lift_trace_eq χ f₀ hf₀ f₁ hf₁
  let b : Res c := ⟨_, Approx.isQuis_mapAlong hu₀ hu₁ hu a.2⟩
  have key := transition_infinitesimal (hu₀.comp hw₀) (hu₁.comp hw₁)
    (fun m ↦ (hw (u₀ m)).trans (congrArg w₁ (hu m))) (hu₀.comp hv₀) (hu₁.comp hv₁)
    (fun m ↦ (hv (u₀ m)).trans (congrArg v₁ (hu m))) hε χ h₀ h₁ a hF
  refine ⟨⟨_, Approx.isQuis_mapAlong hv₀ hv₁ hv b.2⟩, (hω b).trans ((hη b).symm.trans
    ((detLine_apply η ⟨_, Approx.isQuis_mapAlong hv₀ hv₁ hv b.2⟩ _).trans (congrArg (· * _) ?_)))⟩
  rw [← ht]
  refine Eq.trans (congrArg₂ transition (Subtype.ext ?_) (Subtype.ext ?_)) key
  · exact mapAlong_mapAlong hu₀ hu₁ hu hv₀ hv₁ hv a.1
  · exact mapAlong_mapAlong hu₀ hu₁ hu hw₀ hw₁ hw a.1

end Trace

end SatakeTheory.CoarseFunctor.Bundles
