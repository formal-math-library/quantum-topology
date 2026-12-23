import Canon.NumberTheory.PAdicHodge.Breuil.Module
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.AdicCompletion.RingHom

noncomputable section

open CategoryTheory

universe u

namespace BreuilRing

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {E : Polynomial (WittVector p k)}
  {K₀ : Type u} [CommRing K₀] [Algebra (WittVector p k) K₀]

local notation "𝐒" => BreuilRing p k E K₀
local notation "𝐏" => Ideal.span {((p : ℕ) : BreuilRing p k E K₀)}
local notation "𝐔" => Ideal.span {u p k E K₀}

/-- For `p = 2` and the unit `E = 1`, Breuil's ring is zero: `1/2! ∈ W(k)[u]⟨1/i!⟩` makes `2` a
unit, so the `2`-adic completion is along the unit ideal. -/
theorem subsingleton_two_one (k : Type u) [CommRing k] (K₀ : Type u) [CommRing K₀]
    [Algebra (WittVector 2 k) K₀] [IsLocalization.Away ((2 : ℕ) : WittVector 2 k) K₀] :
    Subsingleton (BreuilRing 2 k 1 K₀) := by
  have hu : IsUnit (2 : K₀) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := K₀) ((2 : ℕ) : WittVector 2 k)
    rwa [map_natCast, Nat.cast_ofNat] at this
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hC : ((2 : ℕ) : Polynomial K₀) * Polynomial.C c = 1 := by
    rw [← map_natCast (Polynomial.C (R := K₀)) 2, ← map_mul, Nat.cast_ofNat, hc, map_one]
  have hy : Polynomial.C c ∈ envelope 2 k 1 K₀ := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ ⟨2, by norm_num, by rw [Nat.factorial_two, hC, map_one, one_pow]⟩)
  have h2 : ((2 : ℕ) : envelope 2 k 1 K₀) * ⟨Polynomial.C c, hy⟩ = 1 := Subtype.ext hC
  have htop : Ideal.span {((2 : ℕ) : envelope 2 k 1 K₀)} = ⊤ :=
    Ideal.span_singleton_eq_top.2 ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  refine ⟨fun a b => AdicCompletion.ext_evalₐ fun n => ?_⟩
  have : Subsingleton (envelope 2 k 1 K₀ ⧸ Ideal.span {((2 : ℕ) : envelope 2 k 1 K₀)} ^ n) :=
    Ideal.Quotient.subsingleton_iff.2 (by rw [htop, Ideal.top_pow])
  exact Subsingleton.elim _ _

/-- Each divided power `E(u)^i/i!` (`i ≥ 1`) of `K₀[u]` lies in `S`, in `Fil¹ S`, and
`i! · (E^i/i!) = E(u)^i` there. -/
theorem dividedPower_mem_filOne (i : ℕ) (hi : 1 ≤ i) (y : Polynomial K₀)
    (hy : (i.factorial : Polynomial K₀) * y = Polynomial.aeval Polynomial.X E ^ i) :
    ∃ γ ∈ filOne p k E K₀, (i.factorial : 𝐒) * γ = eisenstein p k E K₀ ^ i := by
  have hmem : y ∈ envelope p k E K₀ := Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, hi, hy⟩)
  have hE : Polynomial.aeval Polynomial.X E ∈ envelope p k E K₀ := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ ⟨1, le_rfl, by rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]⟩)
  have h1 : ((i.factorial : ℕ) : envelope p k E K₀) * ⟨y, hmem⟩ =
      ⟨Polynomial.aeval Polynomial.X E, hE⟩ ^ i := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact (congrArg (· * y) (map_natCast (envelope p k E K₀).val _)).trans hy)
  refine ⟨algebraMap (envelope p k E K₀) 𝐒 ⟨y, hmem⟩, Submodule.mem_iInf _ |>.2 fun _ =>
    Ideal.mem_sup_left (Ideal.subset_span ⟨⟨y, hmem⟩, i, hi, hy, rfl⟩), ?_⟩
  rw [← map_natCast (algebraMap (envelope p k E K₀) 𝐒), ← map_mul, h1, map_pow]
  rfl

/-- `Fil¹ S` is closed for the `p`-adic topology: `⋂ₙ (Fil¹ S + pⁿ S) = Fil¹ S`. -/
theorem mem_filOne_of_forall_mem_sup (x : 𝐒) (hx : ∀ n : ℕ, x ∈ filOne p k E K₀ ⊔ 𝐏 ^ n) :
    x ∈ filOne p k E K₀ := by
  refine Submodule.mem_iInf _ |>.2 fun n => ?_
  have hle : filOne p k E K₀ ⊔ 𝐏 ^ n ≤ _ :=
    sup_le (fun z hz => (Submodule.mem_iInf _).1 hz n) le_sup_right
  exact hle (hx n)

/-- `E(u) = E` evaluated at `u` in `S`. -/
theorem eisenstein_eq_aeval : eisenstein p k E K₀ = Polynomial.aeval (u p k E K₀) E := by
  have : IsScalarTower (WittVector p k) (envelope p k E K₀) 𝐒 :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom (WittVector p k) (envelope p k E K₀) 𝐒)
    (⟨Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : envelope p k E K₀) E
  refine Eq.trans ?_ h.symm
  exact congrArg (algebraMap (envelope p k E K₀) 𝐒)
    (Subtype.ext (Polynomial.aeval_algHom_apply (envelope p k E K₀).val
      (⟨Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : envelope p k E K₀) E))

/-- `φ_S(E(u)) = E^F(u^p)`, `E^F` the polynomial with Frobenius-twisted coefficients. -/
theorem Frobenius.map_eisenstein (φ : Frobenius p k E K₀) :
    φ.toRingHom (eisenstein p k E K₀) =
      Polynomial.aeval (u p k E K₀ ^ p) (E.map WittVector.frobenius) := by
  rw [eisenstein_eq_aeval, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Polynomial.hom_eval₂, φ.map_u]
  congr 1
  exact RingHom.ext φ.map_algebraMap

/-- Unramified case `E = u - p`: `φ_S(u - p) = u^p - p`. -/
theorem Frobenius.map_eisenstein_X_sub
    (φ : Frobenius p k (Polynomial.X - Polynomial.C (p : WittVector p k)) K₀) :
    φ.toRingHom (eisenstein p k _ K₀) = u p k _ K₀ ^ p -
      ((p : ℕ) : BreuilRing p k (Polynomial.X - Polynomial.C (p : WittVector p k)) K₀) := by
  rw [eisenstein_eq_aeval]
  simp only [map_sub, Polynomial.aeval_X, map_natCast, φ.map_u]

/-- `𝔖 → S` sends `E ∈ W(k)[u] ⊆ 𝔖` to `E(u)`. -/
theorem OfBreuilKisinRing.map_eisenstein (ι : OfBreuilKisinRing p k E K₀) :
    ι.toRingHom (E : BreuilKisinRing p k) = eisenstein p k E K₀ := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, ι.map_X, eisenstein_eq_aeval,
    Polynomial.aeval_def]
  congr 1
  exact RingHom.ext ι.map_C

/-- `M(μ_{p^∞})`: `S` with `Fil¹ = S` and `φ_M = φ_S`. Example 12.2.3's criterion
makes it connected, so it is `M(μ_{p^∞})`; Example 12.2.2 as printed labels it `M(ℚ_p/ℤ_p)`. -/
abbrev muModule (φ : Frobenius p k E K₀) : BreuilModule φ where
  carrier := 𝐒
  fil := ⊤
  phi := { toFun := fun x => φ.toRingHom x.1, map_add' := fun x y => map_add _ x.1 y.1,
           map_smul' := fun a x => map_mul _ a x.1 }
  filOne_smul := fun _ _ => by
    have : Subsingleton (𝐒 ⧸ (⊤ : Submodule 𝐒 𝐒)) := Submodule.Quotient.subsingleton_iff.2 rfl
    exact Subsingleton.elim _ _
  free_quotient := by
    have : Subsingleton (𝐒 ⧸ (⊤ : Submodule 𝐒 𝐒)) := Submodule.Quotient.subsingleton_iff.2 rfl
    exact @Module.Free.of_subsingleton _ _ _ _
      (Module.IsTorsionBySet.module fun _ _ => Subsingleton.elim _ _) this
  span_phi := (Ideal.eq_top_iff_one _).2
    (Submodule.subset_span ⟨⟨1, trivial⟩, map_one φ.toRingHom⟩)

/-- Test (Example 12.2.2): `M(μ_{p^∞}) = (S, Fil¹ = S, φ_M = φ_S)` is an object of `BT^φ_{/S}`
(printed there as `M(ℚ_p/ℤ_p)`). -/
theorem exists_breuilModule_mu (φ : Frobenius p k E K₀) :
    ∃ M : BreuilModule φ, ∃ e : M.carrier ≃ₗ[𝐒] 𝐒,
      M.fil = ⊤ ∧ ∀ x : M.fil, e (M.phi x) = φ.toRingHom (e x) :=
  ⟨muModule φ, LinearEquiv.refl 𝐒 𝐒, rfl, fun _ => rfl⟩

/-- Axiom (3): a Breuil module with `φ_M = 0` is zero. -/
theorem subsingleton_of_phi_eq_zero {φ : Frobenius p k E K₀} (M : BreuilModule φ)
    (h : M.phi = 0) : Subsingleton M.carrier := by
  have hle : Submodule.span 𝐒 (Set.range M.phi) ≤ ⊥ :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; simp [h])
  rw [M.span_phi, top_le_iff] at hle
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Submodule 𝐒 M.carrier) := hle ▸ Submodule.mem_top
  have hb : b ∈ (⊥ : Submodule 𝐒 M.carrier) := hle ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at ha hb
  rw [ha, hb]

/-- Morphisms commute with `φ`: an endomorphism `f` of `M(μ_{p^∞})` has `φ_S(f(1)) = f(1)`. -/
theorem muModule_hom_apply_one {φ : Frobenius p k E K₀} (f : muModule φ ⟶ muModule φ) :
    φ.toRingHom (f.toLinearMap (1 : 𝐒)) = f.toLinearMap (1 : 𝐒) := by
  have h := f.map_phi ⟨1, trivial⟩
  change f.toLinearMap (φ.toRingHom 1) = φ.toRingHom (f.toLinearMap 1) at h
  rw [map_one] at h
  exact h.symm

/-- Short exact sequences are strict: `Fil¹ P` is the image of `Fil¹ N`. -/
theorem map_fil_of_shortExact {φ : Frobenius p k E K₀} {M N P : BreuilModule φ} {f : M ⟶ N}
    {g : N ⟶ P} (h : BreuilModule.ShortExact f g) : N.fil.map g.toLinearMap = P.fil := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => g.map_fil x hx) fun y hy => ?_
  obtain ⟨x, hx⟩ := h.2.2.2.2.2 ⟨y, hy⟩
  exact Submodule.mem_map.2 ⟨x, x.2, congrArg Subtype.val hx⟩

/-- Connectedness is tested modulo `u`: if `φ_M(E(u) m) ∈ uM` for all `m`, `M` is connected. -/
theorem isConnected_of_eisensteinPhi_mem {φ : Frobenius p k E K₀} (M : BreuilModule φ)
    (h : ∀ m, M.eisensteinPhi m ∈ 𝐔 • (⊤ : Submodule 𝐒 M.carrier)) : M.IsConnected :=
  fun _ => ⟨1, fun m => Submodule.smul_mono_left le_sup_right (h m)⟩

/-- Test (Example 12.2.3): `M(μ_{p^∞}) = (S, S, φ_S)` is connected when `p ∣ E(0)` (`E`
Eisenstein): `φ_S(E(u)) ∈ (p, u)`. -/
theorem muModule_isConnected (φ : Frobenius p k E K₀) (hE : (p : WittVector p k) ∣ E.coeff 0) :
    (muModule φ).IsConnected := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hψ : ∀ m : 𝐒, (muModule φ).eisensteinPhi m =
      φ.toRingHom (eisenstein p k E K₀) * φ.toRingHom m := fun m => by
    show φ.toRingHom (eisenstein p k E K₀ * m) = _; exact map_mul _ _ _
  have hφE : φ.toRingHom (eisenstein p k E K₀) ∈ 𝐏 ⊔ 𝐔 := by
    obtain ⟨w, hw⟩ := hE
    have h0 := congrArg (Polynomial.aeval (u p k E K₀)) E.X_mul_divX_add
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    rw [eisenstein_eq_aeval, ← h0]
    simp only [map_add, map_mul, φ.map_u, φ.map_algebraMap, hw, map_natCast]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ hp)))
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  have hmap : Ideal.map φ.toRingHom (𝐏 ⊔ 𝐔) ≤ 𝐏 ⊔ 𝐔 := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      map_natCast φ.toRingHom, φ.map_u]
    exact sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ hp.ne'))
  have hit : ∀ (N : ℕ) (m : 𝐒), (muModule φ).eisensteinPhi^[N] m ∈ (𝐏 ⊔ 𝐔) ^ N := by
    intro N
    induction N with
    | zero => intro m; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ N ih =>
      intro m
      rw [Function.iterate_succ_apply', hψ, pow_succ']
      have h3 := Ideal.mem_map_of_mem φ.toRingHom (ih m)
      rw [Ideal.map_pow] at h3
      exact Ideal.mul_mem_mul hφE (Ideal.pow_right_mono hmap N h3)
  have hpow : ∀ n : ℕ, (𝐏 ⊔ 𝐔) ^ n ≤ 𝐏 ^ n ⊔ 𝐔 := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact le_sup_left
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      exact sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right))
        (sup_le (Ideal.mul_le_right.trans le_sup_right) (Ideal.mul_le_right.trans le_sup_right))
  intro n
  refine ⟨n, fun m => ?_⟩
  show _ ∈ (𝐏 ^ n ⊔ 𝐔) • (⊤ : Submodule 𝐒 𝐒)
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact hpow n (hit n m)

/-- `m ↦ φ_M(E(u) m)` is `φ_S`-semilinear. -/
theorem eisensteinPhi_smul {φ : Frobenius p k E K₀} (M : BreuilModule φ) (r : 𝐒)
    (m : M.carrier) : M.eisensteinPhi (r • m) = φ.toRingHom r • M.eisensteinPhi m := by
  rw [BreuilModule.eisensteinPhi, BreuilModule.eisensteinPhi, ← M.phi.map_smulₛₗ]
  exact congrArg M.phi (Subtype.ext (smul_comm _ _ _))

/-- `m ↦ φ_M(E(u) m)` is additive. -/
theorem eisensteinPhi_add {φ : Frobenius p k E K₀} (M : BreuilModule φ) (m m' : M.carrier) :
    M.eisensteinPhi (m + m') = M.eisensteinPhi m + M.eisensteinPhi m' := by
  rw [BreuilModule.eisensteinPhi, BreuilModule.eisensteinPhi, BreuilModule.eisensteinPhi,
    ← map_add]
  exact congrArg M.phi (Subtype.ext (smul_add _ _ _))

/-- Degenerate case (Example 12.2.3): if `m ↦ φ_M(E(u) m)` is onto modulo `(p, u)M` and
`(p, u)M ≠ M`, then `M` is not connected. -/
theorem not_isConnected_of_surjective_mod {φ : Frobenius p k E K₀} (M : BreuilModule φ)
    (hs : ∀ m, ∃ m', m - M.eisensteinPhi m' ∈ (𝐏 ⊔ 𝐔) • (⊤ : Submodule 𝐒 M.carrier))
    (hne : (𝐏 ⊔ 𝐔) • (⊤ : Submodule 𝐒 M.carrier) ≠ ⊤) : ¬ M.IsConnected := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set I := (𝐏 ⊔ 𝐔) • (⊤ : Submodule 𝐒 M.carrier)
  have hmap : Ideal.map φ.toRingHom (𝐏 ⊔ 𝐔) ≤ 𝐏 ⊔ 𝐔 := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      map_natCast φ.toRingHom, φ.map_u]
    exact sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ hp.ne'))
  have hI : ∀ x ∈ I, M.eisensteinPhi x ∈ I := fun x hx => by
    refine Submodule.smul_induction_on hx (fun r hr n _ => ?_) fun x y hx hy => ?_
    · rw [eisensteinPhi_smul]
      exact Submodule.smul_mem_smul (hmap (Ideal.mem_map_of_mem _ hr)) Submodule.mem_top
    · rw [eisensteinPhi_add]; exact add_mem hx hy
  have hsub : ∀ x y, M.eisensteinPhi x - M.eisensteinPhi y = M.eisensteinPhi (x - y) :=
    fun x y => by rw [sub_eq_iff_eq_add, ← eisensteinPhi_add, sub_add_cancel]
  have hIt : ∀ (N : ℕ) (x y : M.carrier), x - y ∈ I →
      M.eisensteinPhi^[N] x - M.eisensteinPhi^[N] y ∈ I := by
    intro N
    induction N with
    | zero => exact fun _ _ h => h
    | succ N ih =>
      intro x y h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsub]
      exact hI _ (ih x y h)
  have hsN : ∀ (N : ℕ) (m : M.carrier), ∃ m', m - M.eisensteinPhi^[N] m' ∈ I := by
    intro N
    induction N with
    | zero => exact fun m => ⟨m, by rw [Function.iterate_zero_apply, sub_self]; exact zero_mem _⟩
    | succ N ih =>
      intro m
      obtain ⟨m₁, h₁⟩ := ih m
      obtain ⟨m₂, h₂⟩ := hs m₁
      refine ⟨m₂, ?_⟩
      rw [Function.iterate_succ_apply, ← sub_add_sub_cancel m (M.eisensteinPhi^[N] m₁)]
      exact add_mem h₁ (hIt N _ _ h₂)
  intro hc
  obtain ⟨N, hN⟩ := hc 1
  refine hne (eq_top_iff.2 fun m _ => ?_)
  obtain ⟨m', hm'⟩ := hsN N m
  have h1 : M.eisensteinPhi^[N] m' ∈ I := by simpa only [pow_one] using hN m'
  simpa only [sub_add_cancel] using add_mem hm' h1

open ChangeOfRings in
/-- In `S ⊗_{φ,𝔖} M` the scalar `u ∈ 𝔖` acts through `φ(u) = u^p`: `1 ⊗ u m = u^p ⊗ m`. -/
theorem breuilBaseChange_tmul_X_smul (φ : Frobenius p k E K₀) (ι : OfBreuilKisinRing p k E K₀)
    (M : BreuilKisinModule p k E) (m : M.carrier) :
    ((1 : 𝐒) ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom]
        ((PowerSeries.X : BreuilKisinRing p k) • m) :
        BreuilKisinModule.breuilTensor φ ι M) =
      ((u p k E K₀ ^ p) ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] m :
        BreuilKisinModule.breuilTensor φ ι M) := by
  let : Module (BreuilKisinRing p k) 𝐒 := Module.compHom 𝐒 (φ.toRingHom.comp ι.toRingHom)
  change ((1 : 𝐒) ⊗ₜ[BreuilKisinRing p k] ((PowerSeries.X : BreuilKisinRing p k) • m) :
    TensorProduct (BreuilKisinRing p k) 𝐒 M.carrier) = (u p k E K₀ ^ p) ⊗ₜ[BreuilKisinRing p k] m
  rw [← TensorProduct.smul_tmul]
  congr 1
  change (φ.toRingHom.comp ι.toRingHom) PowerSeries.X • (1 : 𝐒) = _
  rw [smul_eq_mul, mul_one, RingHom.comp_apply, ι.map_X, φ.map_u]

open ChangeOfRings in
/-- The Frobenius of `S ⊗_{φ,𝔖} M` is `φ_S ⊗ φ_M`: `φ(s ⊗ m) = φ_S(s) ⊗ φ_M(m)`. -/
theorem breuilTensorPhi_tmul {φ : Frobenius p k E K₀} {ι : OfBreuilKisinRing p k E K₀}
    (hφ : ∀ a, φ.toRingHom (ι.toRingHom a) = ι.toRingHom (BreuilKisinRing.frobenius p k a))
    (M : BreuilKisinModule p k E) (s : 𝐒) (m : M.carrier) :
    BreuilKisinModule.breuilTensorPhi hφ M
        (s ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] m) =
      φ.toRingHom s ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] M.phi m :=
  rfl

/-- Axiom (1) for `S ⊗_{φ,𝔖} M`: `(Fil¹ S)(S ⊗_{φ,𝔖} M) ⊆ Fil¹(S ⊗_{φ,𝔖} M)`. -/
theorem filOne_smul_le_breuilTensorFil {φ : Frobenius p k E K₀} {ι : OfBreuilKisinRing p k E K₀}
    (hφ : ∀ a, φ.toRingHom (ι.toRingHom a) = ι.toRingHom (BreuilKisinRing.frobenius p k a))
    (M : BreuilKisinModule p k E) :
    (filOne p k E K₀ • ⊤ : Submodule 𝐒 (BreuilKisinModule.breuilTensor φ ι M)) ≤
      BreuilKisinModule.breuilTensorFil hφ M :=
  Submodule.smul_le.2 fun r hr x _ => Submodule.mem_comap.2 <| by
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- The unit object `(𝔖, φ_𝔖)` of `Mod^φ_{/𝔖}`, of `E`-height `0`. -/
abbrev breuilKisinUnit : BreuilKisinModule p k E where
  carrier := BreuilKisinRing p k
  phi := (BreuilKisinRing.frobenius p k).toSemilinearMap
  exists_pow_smul_mem := ⟨0, fun m => by
    rw [pow_zero, one_smul, ← mul_one m, ← smul_eq_mul]
    exact Submodule.smul_mem _ m
      (Submodule.subset_span ⟨1, map_one (BreuilKisinRing.frobenius p k)⟩)⟩

open ChangeOfRings in
/-- The unit object (§12.3): `S ⊗_{φ,𝔖} 𝔖 ≅ S` via `s ⊗ 1 ↦ s` carries `Fil¹` to `Fil¹ S`:
`s ⊗ 1 ∈ Fil¹(S ⊗_{φ,𝔖} 𝔖)` iff `s ∈ Fil¹ S`. -/
theorem tmul_one_mem_breuilTensorFil_unit_iff {φ : Frobenius p k E K₀}
    {ι : OfBreuilKisinRing p k E K₀}
    (hφ : ∀ a, φ.toRingHom (ι.toRingHom a) = ι.toRingHom (BreuilKisinRing.frobenius p k a))
    (s : 𝐒) :
    (s ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] (1 : BreuilKisinRing p k) :
        BreuilKisinModule.breuilTensor φ ι (breuilKisinUnit (E := E))) ∈
      BreuilKisinModule.breuilTensorFil hφ breuilKisinUnit ↔ s ∈ filOne p k E K₀ := by
  let one : BreuilKisinModule.breuilTensorUntwisted ι (breuilKisinUnit (E := E)) :=
    (1 : 𝐒) ⊗ₜ[BreuilKisinRing p k, ι.toRingHom] (1 : BreuilKisinRing p k)
  have hlin : BreuilKisinModule.breuilTensorLin hφ breuilKisinUnit
      (s ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] (1 : BreuilKisinRing p k)) =
      s • one := by
    have e1 : BreuilKisinModule.breuilTensorLin hφ breuilKisinUnit
        (s ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] (1 : BreuilKisinRing p k)) =
        (s ⊗ₜ[BreuilKisinRing p k, ι.toRingHom] (1 : BreuilKisinRing p k) :
          BreuilKisinModule.breuilTensorUntwisted ι (breuilKisinUnit (E := E))) :=
      congrArg (fun n => (s ⊗ₜ[BreuilKisinRing p k, ι.toRingHom] n :
        BreuilKisinModule.breuilTensorUntwisted ι (breuilKisinUnit (E := E))))
        (map_one (BreuilKisinRing.frobenius p k))
    refine e1.trans ?_
    have e2 := ModuleCat.ExtendScalars.smul_tmul ι.toRingHom
      (M := ModuleCat.of (BreuilKisinRing p k) (BreuilKisinRing p k)) s 1 1
    rw [mul_one] at e2
    exact e2.symm
  constructor
  · intro h
    have h' : s • one ∈ (filOne p k E K₀ • ⊤ :
        Submodule 𝐒 (BreuilKisinModule.breuilTensorUntwisted ι (breuilKisinUnit (E := E)))) :=
      hlin ▸ h
    let g : BreuilKisinRing p k →ₗ[BreuilKisinRing p k]
        (ModuleCat.restrictScalars ι.toRingHom).obj (ModuleCat.of 𝐒 𝐒) :=
      { toFun := fun a => (show 𝐒 from ι.toRingHom a)
        map_add' := map_add ι.toRingHom
        map_smul' := fun a b => map_mul ι.toRingHom a b }
    let G := (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars ι.toRingHom
      (ConcreteCategory.ofHom (C := ModuleCat (BreuilKisinRing p k))
        (X := ModuleCat.of _ (BreuilKisinRing p k))
        (Y := (ModuleCat.restrictScalars ι.toRingHom).obj (ModuleCat.of 𝐒 𝐒)) g)).hom
    have hG := Submodule.mem_map_of_mem (f := G) h'
    rw [Submodule.map_smul'', map_smul] at hG
    have h1 : G one = 1 := by
      change (1 : 𝐒) * ι.toRingHom 1 = 1
      rw [map_one, mul_one]
    have hs1 : s • (1 : 𝐒) = s := (smul_eq_mul s 1).trans (mul_one s)
    rw [h1, hs1] at hG
    have := Submodule.smul_mono (le_refl (filOne p k E K₀)) le_top hG
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at this
  · intro h
    have h' : s • one ∈ (filOne p k E K₀ • ⊤ :
        Submodule 𝐒 (BreuilKisinModule.breuilTensorUntwisted ι (breuilKisinUnit (E := E)))) :=
      Submodule.smul_mem_smul h Submodule.mem_top
    have h'' : BreuilKisinModule.breuilTensorLin hφ breuilKisinUnit
        (s ⊗ₜ[BreuilKisinRing p k, φ.toRingHom.comp ι.toRingHom] (1 : BreuilKisinRing p k)) ∈
        (filOne p k E K₀ • ⊤ :
          Submodule 𝐒 (BreuilKisinModule.breuilTensorUntwisted ι (breuilKisinUnit (E := E)))) :=
      hlin ▸ h'
    exact h''

end BreuilRing

namespace BreuilRing.PrepWitness

variable (p : ℕ) [hp : Fact p.Prime]

/-- `W(𝔽_p) = ℤ_p ⊆ ℚ_p`. -/
instance wittAlgebra : Algebra (WittVector p (ZMod p)) ℚ_[p] :=
  (PadicInt.Coe.ringHom.comp (WittVector.equiv p).toRingHom).toAlgebra

/-- The unramified Eisenstein polynomial `E = u - p` (`K = K₀ = ℚ_p`). -/
abbrev eis : Polynomial (WittVector p (ZMod p)) :=
  Polynomial.X - Polynomial.C ((p : ℕ) : WittVector p (ZMod p))

/-- `i! ∣ pⁱ` in `W(𝔽_p) = ℤ_p` (`v_p(i!) ≤ i`). -/
theorem exists_factorial_mul_eq_pow (i : ℕ) :
    ∃ a : WittVector p (ZMod p), (i.factorial : WittVector p (ZMod p)) * a = (p : _) ^ i := by
  obtain ⟨v, m, hm, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero i) p
    hp.out.ne_one
  have hv : v ≤ i := by
    have h1 := sub_one_mul_padicValNat_factorial (p := p) i
    have h2 : padicValNat p i.factorial = v := by
      rw [hfac, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) (by rintro rfl; simp at hm),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]
    have h3 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.out.two_le
    calc v = 1 * v := (one_mul v).symm
      _ ≤ (p - 1) * v := Nat.mul_le_mul_right _ h3
      _ = i - (p.digits i).sum := h2 ▸ h1
      _ ≤ i := Nat.sub_le _ _
  have hu : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hm
  refine ⟨(WittVector.equiv p).symm (↑hu.unit⁻¹ * (p : ℤ_[p]) ^ (i - v)), ?_⟩
  apply (WittVector.equiv p).injective
  rw [map_mul, map_pow, map_natCast, map_natCast, RingEquiv.apply_symm_apply, hfac, Nat.cast_mul,
    Nat.cast_pow]
  calc ((p : ℤ_[p]) ^ v * m) * (↑hu.unit⁻¹ * (p : ℤ_[p]) ^ (i - v))
      = (p : ℤ_[p]) ^ v * (p : ℤ_[p]) ^ (i - v) * (m * ↑hu.unit⁻¹) := by ring
    _ = (p : ℤ_[p]) ^ i := by
      rw [IsUnit.mul_val_inv, mul_one, ← pow_add, Nat.add_sub_cancel' hv]

/-- `E(u) = u - p` in `ℚ_p[u]`. -/
theorem aeval_eis :
    Polynomial.aeval (Polynomial.X : Polynomial ℚ_[p]) (eis p) =
      Polynomial.X - (p : Polynomial ℚ_[p]) := by
  simp [eis]

/-- `u ↦ u^p` on `ℚ_p[u]`, the identity on `ℚ_p ⊇ ℤ_p = W(𝔽_p)`. -/
abbrev expandHom : Polynomial ℚ_[p] →ₐ[WittVector p (ZMod p)] Polynomial ℚ_[p] :=
  (Polynomial.expand ℚ_[p] p).restrictScalars (WittVector p (ZMod p))

/-- The stages of an adic completion are compatible. -/
theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hle c

local notation "W" => WittVector p (ZMod p)
local notation "K[X]" => Polynomial ℚ_[p]

/-- The envelope `ℤ_p[u]⟨(u - p)^i/i!⟩ ⊆ ℚ_p[u]`. -/
abbrev env : Subalgebra W K[X] := envelope p (ZMod p) (eis p) ℚ_[p]

/-- `(p z)^i/i!` lies in the envelope with `z`. -/
theorem mem_env_of_factorial_mul {z : K[X]} (hz : z ∈ env p) {i : ℕ} {y : K[X]}
    (hy : (i.factorial : K[X]) * y = ((p : K[X]) * z) ^ i) : y ∈ env p := by
  obtain ⟨a, ha⟩ := exists_factorial_mul_eq_pow p i
  have : y = algebraMap W K[X] a * z ^ i := by
    apply mul_left_cancel₀
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i) : (i.factorial : K[X]) ≠ 0)
    rw [hy, ← mul_assoc, ← map_natCast (algebraMap W K[X]) i.factorial, ← map_mul, ha,
      map_pow, map_natCast, mul_pow]
  exact this ▸ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hz i)

/-- `u` lies in the envelope. -/
theorem X_mem_env : (Polynomial.X : K[X]) ∈ env p := Algebra.subset_adjoin (Set.mem_insert _ _)

/-- The divided powers `(u - p)^i/i!` lie in the envelope. -/
theorem mem_env_of_factorial_mul_eq {i : ℕ} (hi : 1 ≤ i) {y : K[X]}
    (hy : (i.factorial : K[X]) * y = (Polynomial.X - (p : K[X])) ^ i) : y ∈ env p :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, hi, by rw [aeval_eis]; exact hy⟩)

/-- `φ(E) = u^p - p = p w` with `w` in the envelope. -/
theorem exists_p_mul_eq : ∃ w ∈ env p, (p : K[X]) * w = Polynomial.X ^ p - (p : K[X]) := by
  have hY : Polynomial.X - (p : K[X]) ∈ env p :=
    mem_env_of_factorial_mul_eq p le_rfl (by rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one])
  have hg : (p.factorial : K[X]) * (Polynomial.C ((p.factorial : ℚ_[p])⁻¹) *
      (Polynomial.X - (p : K[X])) ^ p) = (Polynomial.X - (p : K[X])) ^ p := by
    rw [← mul_assoc, ← map_natCast Polynomial.C, ← Polynomial.C_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)), Polynomial.C_1, one_mul]
  have hgm := mem_env_of_factorial_mul_eq p hp.out.one_lt.le hg
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨_, hY⟩ : env p) (p : env p)
  have hr' := congrArg Subtype.val hr
  push_cast at hr'
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
  refine ⟨(q.factorial : K[X]) * (Polynomial.C ((p.factorial : ℚ_[p])⁻¹) *
      (Polynomial.X - (p : K[X])) ^ p) + (p : K[X]) ^ q - 1 +
    (Polynomial.X - (p : K[X])) * (p : K[X]) * (r : K[X]), ?_, ?_⟩
  · have := r.2
    apply_rules [Subalgebra.add_mem, Subalgebra.sub_mem, Subalgebra.mul_mem, Subalgebra.pow_mem,
      Subalgebra.natCast_mem, Subalgebra.one_mem, Subalgebra.neg_mem]
  · have hfac : (p : K[X]) * (q.factorial : K[X]) = (p.factorial : K[X]) := by
      have h : p * q.factorial = p.factorial := by rw [hq, Nat.factorial_succ]
      exact_mod_cast h
    have hpow : (p : K[X]) * (p : K[X]) ^ q = (p : K[X]) ^ p := by
      rw [← pow_succ', ← hq]
    linear_combination (Polynomial.C ((p.factorial : ℚ_[p])⁻¹) *
      (Polynomial.X - (p : K[X])) ^ p) * hfac + hg + hpow - hr'

/-- `u ↦ u^p` preserves the envelope. -/
theorem env_le_comap : env p ≤ (env p).comap (expandHom p) := by
  refine Algebra.adjoin_le ?_
  rintro y (rfl | ⟨i, hi, hy⟩)
  · show Polynomial.expand ℚ_[p] p Polynomial.X ∈ env p
    rw [Polynomial.expand_X]
    exact Subalgebra.pow_mem _ (X_mem_env p) p
  · obtain ⟨w, hw, hpw⟩ := exists_p_mul_eq p
    refine mem_env_of_factorial_mul p hw (i := i) ?_
    have h := congrArg (Polynomial.expand ℚ_[p] p) hy
    rw [aeval_eis, map_mul, map_natCast, map_pow, map_sub, map_natCast, Polynomial.expand_X,
      ← hpw] at h
    exact h

/-- `φ` on the envelope. -/
def envFrob : env p →ₐ[W] env p :=
  ((expandHom p).comp (env p).val).codRestrict (env p) fun x => env_le_comap p x.2

/-- The ideal `(p)` of the envelope. -/
abbrev ideal : Ideal (env p) := Ideal.span {((p : ℕ) : env p)}

/-- `φ` preserves `(p)ⁿ`. -/
theorem ideal_pow_le_comap (n : ℕ) :
    ideal p ^ n ≤ (ideal p ^ n).comap (envFrob p).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    map_natCast]

local notation "SS" => BreuilRing p (ZMod p) (eis p) ℚ_[p]

/-- The family `S → env/(p)ⁿ → env/(p)ⁿ` inducing `φ_S`. -/
def frobStage (n : ℕ) : SS →+* env p ⧸ ideal p ^ n :=
  (Ideal.quotientMap (ideal p ^ n) (envFrob p).toRingHom (ideal_pow_le_comap p n)).comp
    (AdicCompletion.evalₐ (ideal p) n).toRingHom

/-- Unfolding `frobStage`. -/
theorem frobStage_apply (n : ℕ) (x : SS) :
    frobStage p n x = Ideal.quotientMap (ideal p ^ n) (envFrob p).toRingHom
      (ideal_pow_le_comap p n) (AdicCompletion.evalₐ (ideal p) n x) := rfl

/-- The stages of `φ_S` are compatible. -/
theorem frobStage_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (ideal p) hle).comp (frobStage p n) = frobStage p m := by
  ext x
  rw [RingHom.comp_apply, frobStage_apply, frobStage_apply, ← factorPow_evalₐ _ hle x]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (ideal p) n x)
  rw [← hy]
  rfl

/-- Breuil's Frobenius `φ_S` on `S` for `k = 𝔽_p`, `E = u - p`. -/
def frobS : SS →+* SS :=
  AdicCompletion.liftRingHom (ideal p) (frobStage p) (frobStage_compat p)

/-- The stages of `env → S`. -/
theorem evalₐ_algebraMap (n : ℕ) (y : env p) :
    AdicCompletion.evalₐ (ideal p) n (algebraMap (env p) SS y) = Ideal.Quotient.mk _ y :=
  AdicCompletion.evalₐ_of _ n y

/-- Breuil's Frobenius `φ_S` for `k = 𝔽_p`, `K₀ = ℚ_p`, `E = u - p`: `F = id` on
`W(𝔽_p) = ℤ_p`, `u ↦ u^p`. -/
def frobeniusS : Frobenius p (ZMod p) (eis p) ℚ_[p] where
  toRingHom := frobS p
  map_algebraMap w := by
    rw [WittVector.frobenius_zmodp]
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [frobS, AdicCompletion.evalₐ_liftRingHom]
    show frobStage p n (algebraMap (env p) SS (algebraMap W (env p) w)) =
      AdicCompletion.evalₐ (ideal p) n (algebraMap (env p) SS (algebraMap W (env p) w))
    rw [frobStage_apply, evalₐ_algebraMap, Ideal.quotientMap_mk]
    exact congrArg _ ((envFrob p).commutes w)
  map_u := by
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [frobS, AdicCompletion.evalₐ_liftRingHom, frobStage_apply, BreuilRing.u,
      evalₐ_algebraMap, Ideal.quotientMap_mk, map_pow, evalₐ_algebraMap, ← map_pow]
    exact congrArg _ (Subtype.ext (Polynomial.expand_X (R := ℚ_[p]) p))

/-- Elements of the envelope are integral at `u = p`. -/
theorem norm_eval_le_one {e : K[X]} (he : e ∈ env p) : ‖e.eval (p : ℚ_[p])‖ ≤ 1 := by
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, hi, hy⟩
    · rw [Polynomial.eval_X]; exact Padic.norm_p_lt_one.le
    · have h := congrArg (Polynomial.eval (p : ℚ_[p])) hy
      rw [aeval_eis, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_natCast, sub_self,
        zero_pow (by omega), mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i))
      · rw [h, norm_zero]; exact zero_le_one
  | algebraMap w =>
    rw [Polynomial.algebraMap_apply, Polynomial.eval_C]
    exact PadicInt.norm_le_one ((WittVector.equiv p) w)
  | add x y _ _ hx hy =>
    rw [Polynomial.eval_add]; exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [Polynomial.eval_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

/-- `p` is not a unit of the envelope. -/
theorem not_isUnit_p : ¬ IsUnit ((p : ℕ) : env p) := by
  rintro ⟨u, hu⟩
  have h := congrArg (fun e : env p => Polynomial.eval (p : ℚ_[p]) (e : K[X])) u.mul_inv
  simp only [hu, Subalgebra.coe_mul, Subalgebra.coe_one, Polynomial.eval_mul,
    Polynomial.eval_one] at h
  have h2 := congrArg norm h
  push_cast at h2
  rw [Polynomial.eval_natCast, norm_mul, norm_one] at h2
  have h3 := norm_eval_le_one p (↑u⁻¹ : env p).2
  have h4 : ‖((p : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  nlinarith [norm_nonneg ((p : ℕ) : ℚ_[p]),
    norm_nonneg (Polynomial.eval (p : ℚ_[p]) (↑↑u⁻¹ : K[X]))]

/-- `S ≠ 0`: `p` is not a unit of `W(k)[u]⟨E^i/i!⟩` (evaluate at `u = p`). -/
theorem nontrivial_breuilRing : Nontrivial SS := by
  refine ⟨⟨0, 1, fun h => not_isUnit_p p ?_⟩⟩
  have h1 := congrArg (AdicCompletion.evalₐ (ideal p) 1) h
  rw [map_zero, map_one] at h1
  have h2 := Ideal.Quotient.zero_eq_one_iff.1 h1
  rw [pow_one, Ideal.span_singleton_eq_top] at h2
  exact h2

/-- `u` in the envelope. -/
abbrev uEnv : env p := ⟨Polynomial.X, X_mem_env p⟩

/-- `u^{pn} ∈ pⁿ env`. -/
theorem uEnv_pow_mem (n : ℕ) : uEnv p ^ (p * n) ∈ ideal p ^ n := by
  obtain ⟨w, hw, hpw⟩ := exists_p_mul_eq p
  have h : uEnv p ^ p =
      ((p : ℕ) : env p) * ⟨w + 1, Subalgebra.add_mem _ hw (Subalgebra.one_mem _)⟩ :=
    Subtype.ext (by push_cast; linear_combination -hpw)
  rw [pow_mul, h, mul_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)

/-- `u` is nilpotent modulo `pⁿ`. -/
theorem isNilpotent_mk_uEnv (n : ℕ) : IsNilpotent (Ideal.Quotient.mk (ideal p ^ n) (uEnv p)) :=
  ⟨p * n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact uEnv_pow_mem p n⟩

/-- `𝔖 → env/(p)ⁿ`, `Σ aⱼ uʲ ↦ Σ aⱼ uʲ` (a finite sum: `u^{pn} ∈ pⁿ env`). -/
def kisinStage (n : ℕ) : BreuilKisinRing p (ZMod p) →+* env p ⧸ ideal p ^ n :=
  letI : UniformSpace W := ⊥
  haveI : DiscreteTopology W := inferInstance
  letI : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  haveI : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  haveI : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  haveI h : PowerSeries.HasEval (Ideal.Quotient.mk (ideal p ^ n) (uEnv p)) := by
    have := isNilpotent_mk_uEnv p n
    exact this.isTopologicallyNilpotent
  PowerSeries.eval₂Hom (φ := (Ideal.Quotient.mk _).comp (algebraMap W (env p)))
    continuous_of_discreteTopology h

/-- `𝔖 → env/pⁿ` on constants. -/
theorem kisinStage_C (n : ℕ) (w : W) :
    kisinStage p n (PowerSeries.C w) = Ideal.Quotient.mk _ (algebraMap W (env p) w) := by
  let : UniformSpace W := ⊥
  have : DiscreteTopology W := inferInstance
  let : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  rw [kisinStage, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  rfl

/-- `𝔖 → env/pⁿ` on `u`. -/
theorem kisinStage_X (n : ℕ) :
    kisinStage p n PowerSeries.X = Ideal.Quotient.mk _ (uEnv p) := by
  let : UniformSpace W := ⊥
  have : DiscreteTopology W := inferInstance
  let : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  rw [kisinStage, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-- The stages of `𝔖 → S` are compatible. -/
theorem kisinStage_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (ideal p) hle).comp (kisinStage p n) = kisinStage p m := by
  let : UniformSpace W := ⊥
  have : DiscreteTopology W := inferInstance
  let : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  let : UniformSpace (env p ⧸ ideal p ^ m) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ m) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ m) := DiscreteTopology.topologicalRing
  refine RingHom.coe_inj ?_
  have hE : PowerSeries.HasEval (Ideal.Quotient.mk (ideal p ^ n) (uEnv p)) :=
    (isNilpotent_mk_uEnv p n).isTopologicallyNilpotent
  have key := PowerSeries.comp_eval₂ (φ := (Ideal.Quotient.mk _).comp (algebraMap W (env p)))
    continuous_of_discreteTopology hE (T := env p ⧸ ideal p ^ m)
    (ε := Ideal.Quotient.factorPow (ideal p) hle)
    continuous_of_discreteTopology
  rw [RingHom.coe_comp, kisinStage, kisinStage, PowerSeries.coe_eval₂Hom,
    PowerSeries.coe_eval₂Hom, key]
  rfl

/-- `𝔖 = W(𝔽_p)[[u]] → S`, `u ↦ u`. -/
def kisinToS : BreuilKisinRing p (ZMod p) →+* SS :=
  AdicCompletion.liftRingHom (ideal p) (kisinStage p) (kisinStage_compat p)

/-- The map `𝔖 → S` of §12.3 for `k = 𝔽_p`, `E = u - p`: the identity on `ℤ_p`, `u ↦ u`. -/
def ofBreuilKisinRing : OfBreuilKisinRing p (ZMod p) (eis p) ℚ_[p] where
  toRingHom := kisinToS p
  map_C w := AdicCompletion.ext_evalₐ fun n => by
    rw [kisinToS, AdicCompletion.evalₐ_liftRingHom, kisinStage_C]
    exact (evalₐ_algebraMap p n _).symm
  map_X := AdicCompletion.ext_evalₐ fun n => by
    rw [kisinToS, AdicCompletion.evalₐ_liftRingHom, kisinStage_X, BreuilRing.u,
      evalₐ_algebraMap]

/-- Multiplication by `a ∈ ℤ_p = End(ℚ_p/ℤ_p)` on `M(μ_{p^∞}) = (S, S, φ_S)`. -/
def scalarHom (a : W) :
    BreuilModule.Hom (frobeniusS p) (muModule (frobeniusS p)) (muModule (frobeniusS p)) where
  toLinearMap := LinearMap.mulLeft SS (algebraMap W SS a)
  map_fil _ _ := Submodule.mem_top
  map_phi m := by
    change algebraMap W SS a * frobS p m.1 = frobS p (algebraMap W SS a * m.1)
    rw [map_mul]
    congr 1
    exact (((frobeniusS p).map_algebraMap a).trans (by rw [WittVector.frobenius_zmodp])).symm

/-- `S ⊗_{φ,𝔖} 𝔖 = (S, Fil¹ S, φ_S)`: the unit object of §12.3's `S`-modules with `Fil¹`
and `φ`. -/
abbrev filPhiUnit : FilPhiModule (frobeniusS p) where
  carrier := ModuleCat.of SS SS
  fil := filOne p (ZMod p) (eis p) ℚ_[p]
  phi := { toFun := fun x => frobS p x, map_add' := map_add (frobS p),
           map_smul' := map_mul (frobS p) }

/-- Multiplication by `p` on `(S, Fil¹ S, φ_S)`: preserves the ideal `Fil¹ S`, commutes with
`φ_S` (`φ_S(p) = p`). -/
def filPhiHomMulP : FilPhiModule.Hom (frobeniusS p) (filPhiUnit p) (filPhiUnit p) where
  toLinearMap := (LinearMap.mulLeft SS ((p : ℕ) : SS) : SS →ₗ[SS] SS)
  map_fil m hm := Ideal.mul_mem_left (filOne p (ZMod p) (eis p) ℚ_[p])
    ((p : ℕ) : SS) (show (m : SS) ∈ filOne p (ZMod p) (eis p) ℚ_[p] from hm)
  map_phi m := by
    change ((p : ℕ) : SS) * frobS p (m : SS) = frobS p (((p : ℕ) : SS) * (m : SS))
    rw [map_mul, map_natCast]

end BreuilRing.PrepWitness

namespace BreuilRing

open PrepWitness

/-- Breuil's Frobenius `φ_S` on `S` for `p = 3`, `k = 𝔽_3`, `K₀ = ℚ_3`, `E = u - 3`: `F = id` on
`W(𝔽_3) = ℤ_3`, `φ_S(u) = u³`, on the nonzero ring `S` (`nontrivial_breuilRing`).
Catalogue: nt-con-breuil-s-ring-s-divided-power-envelope-of-w-k-u-along-the-ei. -/
def frobeniusThree_prepWitness : Frobenius 3 (ZMod 3) (eis 3) ℚ_[3] := frobeniusS 3

/-- The map `𝔖 = ℤ_3[[u]] → S` for `p = 3`, `E = u - 3`: `a ↦ a` on `ℤ_3`, `u ↦ u`.
Catalogue: nt-con-the-base-change-functor-m-m-from-mod-s-to-mod. -/
def ofBreuilKisinRingThree_prepWitness : OfBreuilKisinRing 3 (ZMod 3) (eis 3) ℚ_[3] :=
  ofBreuilKisinRing 3

/-- `M([3])`: multiplication by `3` on `M(μ_{3^∞}) = (S, S, φ_S)`, a morphism of `BT^φ_{/S}`.
Catalogue: nt-def-breuil-s-category-bt-s-category-of-breuil-modules. -/
def homMulThree_prepWitness :
    BreuilModule.Hom (frobeniusS 3) (muModule (frobeniusS 3)) (muModule (frobeniusS 3)) :=
  scalarHom 3 ((3 : ℕ) : WittVector 3 (ZMod 3))

/-- `(S, Fil¹ S, φ_S) = S ⊗_{φ,𝔖} 𝔖` over the nonzero `S` of `p = 3`, `E = u - 3`.
Catalogue: nt-con-the-base-change-functor-m-m-from-mod-s-to-mod. -/
def filPhiModuleThree_prepWitness : FilPhiModule (frobeniusS 3) := filPhiUnit 3

/-- Multiplication by `3` on `(S, Fil¹ S, φ_S)` for `p = 3`, `E = u - 3`.
Catalogue: nt-con-the-base-change-functor-m-m-from-mod-s-to-mod. -/
def filPhiHomMulThree_prepWitness :
    FilPhiModule.Hom (frobeniusS 3) (filPhiUnit 3) (filPhiUnit 3) :=
  filPhiHomMulP 3

end BreuilRing

