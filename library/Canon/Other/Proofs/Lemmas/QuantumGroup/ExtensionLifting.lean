import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Classification
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationOrder
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensorHom

/-!
# Lifting extensions of Weyl modules

Every extension of a Weyl module receives, compatibly with the maps to the Weyl module, a tensor
product of two Weyl modules large enough for its weights, and the kernel of the map from that to
the Weyl module has a Weyl filtration. So along a surjection whose kernel has a dual Weyl filtration
extensions of Weyl modules lift: the second extension group of a Weyl module by a dual Weyl module
vanishes.

## Main statements

* `Canon.LusztigSpecialisation.exists_weylCover`
* `Canon.LusztigSpecialisation.SplitsExtensions.of_surjective`
-/

noncomputable section

open Finsupp Module CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} (D : CartanDatum I) {k : Type u} [Field k] [CharZero k] (ζ : kˣ)

/-- Every finite-dimensional extension of type 1 of the Weyl module of `n` by `V` splits. -/
def SplitsExtensions (n : I → ℕ) (V : Type u) [AddCommGroup V]
    [Module (LusztigSpecialisation D ζ) V] : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module k E] [Module (LusztigSpecialisation D ζ) E]
    [IsScalarTower k (LusztigSpecialisation D ζ) E] [FiniteDimensional k E],
    IsTypeOne D ζ E → ∀ g : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n,
      Function.Surjective g → Nonempty (LinearMap.ker g ≃ₗ[LusztigSpecialisation D ζ] V) →
        ∃ s : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] E, g ∘ₗ s = LinearMap.id

variable {D ζ} (hD : D.IsFiniteType)
include hD

/-- A finite-dimensional module has only finitely many weights on the strings downwards from a
weight. -/
lemma exists_bound_string {V : Type u} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [FiniteDimensional k V] (μ : I → ℤ) :
    ∃ R : ℕ, ∀ i (r : ℕ), R < r → weightSpace D ζ V (fun j => μ j - r * D.a j i) = ⊥ := by
  cases @nonempty_fintype I hD.1
  have hfin : ∀ i, {r : ℕ | weightSpace D ζ V (fun j => μ j - r * D.a j i) ≠ ⊥}.Finite := fun i =>
    (finite_weights (D := D) (ζ := ζ) (V := V)).preimage fun a _ b _ h => by
      have := congrFun h i
      simp [D.a_self] at this
      exact this
  obtain ⟨R, hR⟩ := (Set.finite_iUnion hfin).bddAbove
  exact ⟨R, fun i r hr => by
    by_contra h
    exact absurd (hR (Set.mem_iUnion.2 ⟨i, h⟩)) (not_le.2 hr)⟩

/-- For each bound there is a module `M` of type 1 mapping onto `W(n)` with a Weyl filtration on
the kernel, and a vector `z` of `M` that is sent to any vector of weight `n` killed by the
`F_i^(r)` with `r` above `n_i` and the bound, and which determines the maps out of `M`. -/
theorem exists_weylCover (n : I → ℕ) (R : ℕ) :
    ∃ (M : FinDimModule k (LusztigSpecialisation D ζ))
      (π : M →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) (z : M),
      IsTypeOne D ζ M ∧ π z = weylVector D ζ n ∧ Function.Surjective π ∧
        HasWeylFiltration D ζ (LinearMap.ker π) ∧
        (∀ (E : Type u) [AddCommGroup E] [Module k E] [Module (LusztigSpecialisation D ζ) E]
          [IsScalarTower k (LusztigSpecialisation D ζ) E] [FiniteDimensional k E] (v : E),
          v ∈ weightSpace D ζ E (fun i => (n i : ℤ)) →
          (∀ i r, n i < r → R < r → ofForm D ζ (dividedF D i r) • v = 0) →
          ∃ g : M →ₗ[LusztigSpecialisation D ζ] E, g z = v) ∧
        ∀ (E : Type u) [AddCommGroup E] [Module k E] [Module (LusztigSpecialisation D ζ) E]
          [IsScalarTower k (LusztigSpecialisation D ζ) E]
          (f f' : M →ₗ[LusztigSpecialisation D ζ] E), f z = f' z → f = f' := by
  cases @nonempty_fintype I hD.1
  let b : I → ℕ := fun _ => R
  let a : I → ℕ := fun i => n i + R
  obtain ⟨m, ⟨w, hw, hwm⟩, η, hη, hηw, hηspan, hηF⟩ := exists_lowest_weight (ζ := ζ) hD b
  have := finiteDimensional_weylModule (ζ := ζ) (n := a) hD
  have := finiteDimensional_weylModule (ζ := ζ) (n := m) hD
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  let M : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ a) ⊗
      FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ m)
  have hνab : (fun i => (n i : ℤ)) = (fun i => (a i : ℤ)) - fun i => (b i : ℤ) := by
    funext i; simp [a, b]
  let z : M := (weylVector D ζ a : WeylModule D ζ a) ⊗ₜ[k] η
  have hext : ∀ (E : Type u) [AddCommGroup E] [Module k E] [Module (LusztigSpecialisation D ζ) E]
      [IsScalarTower k (LusztigSpecialisation D ζ) E]
      (f f' : M →ₗ[LusztigSpecialisation D ζ] E), f z = f' z → f = f' :=
    fun E _ _ _ _ f f' h => weylTensorHom_ext hD hw hwm hηspan hη hηF h
  have hlift : ∀ (E : Type u) [AddCommGroup E] [Module k E] [Module (LusztigSpecialisation D ζ) E]
      [IsScalarTower k (LusztigSpecialisation D ζ) E] [FiniteDimensional k E] (v : E),
      v ∈ weightSpace D ζ E (fun i => (n i : ℤ)) →
      (∀ i r, n i < r → R < r → ofForm D ζ (dividedF D i r) • v = 0) →
      ∃ g : M →ₗ[LusztigSpecialisation D ζ] E, g z = v := fun E _ _ _ _ _ v hv hF => by
    obtain ⟨g, hg⟩ := exists_weylTensorHom hD hw hwm hηspan
      (FinDimModule.of k (LusztigSpecialisation D ζ) E) (v := v) (hνab ▸ hv)
      (fun i r hr => hF i r (by simp [a] at hr; omega) (by simp [a] at hr; omega))
    exact ⟨g, hg⟩
  obtain ⟨π, hπ⟩ := hlift _ (weylVector D ζ n) weylVector_mem_weightSpace
    fun i r hr _ => dividedF_smul_weylVector i hr
  have hMtype : IsTypeOne D ζ M :=
    isTypeOne_tensor (isTypeOne_weylModule D ζ a) (isTypeOne_weylModule D ζ m)
  have hMW : HasWeylFiltration D ζ M := hasWeylFiltration_weylTensorObject hD
  have hsurj : Function.Surjective π := fun x => by
    obtain ⟨u, rfl⟩ := WeylModule.mk_surjective x
    exact ⟨u • z, by rw [map_smul, hπ, WeylModule.mk_eq_smul]⟩
  refine ⟨M, π, z, hMtype, hπ, hsurj, ?_, hlift, hext⟩
  -- the kernel is that of the last step of some filtration
  have hzw : z ∈ weightSpace D ζ M fun i => (n i : ℤ) := by
    rw [hνab, sub_eq_add_neg]
    exact tmul_mem_weightSpace (X := FinDimModule.of k _ (WeylModule D ζ a))
      (Y := FinDimModule.of k _ (WeylModule D ζ m)) weylVector_mem_weightSpace hηw
  have hπ0 : π ≠ 0 := fun h => weylVector_ne_zero D ζ n (by rw [← hπ, h, LinearMap.zero_apply])
  obtain ⟨τ, π', ⟨e, he, hτ⟩, hπ', hker⟩ := hMW.exists_quotient_below hD hMtype hπ0
  have hπz : π' z ≠ 0 := fun h => by
    have h0 := hext _ π' 0 (by rw [h, LinearMap.zero_apply])
    obtain ⟨x, hx⟩ := hπ' (weylVector D ζ τ)
    exact weylVector_ne_zero D ζ τ (by rw [← hx, h0, LinearMap.zero_apply])
  obtain ⟨e', he', hn⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := τ) hD).2.2 _
    ((Submodule.ne_bot_iff _).2 ⟨_, map_mem_weightSpace π' hzw, hπz⟩)
  have he0 : e = 0 := by
    rw [hn, add_assoc, left_eq_add, ← map_add] at hτ
    exact ((add_eq_zero_iff_of_nonneg he' he).1
      (hD.rootHom_injective (hτ.trans (map_zero _).symm))).2
  rw [he0, map_zero, add_zero] at hτ
  obtain rfl : τ = n := funext fun i => by
    have := congrFun hτ i; simpa using this.symm
  have htop := map_mem_weightSpace π' hzw
  rw [weightSpace_weylModule_top ζ hD] at htop
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 htop
  have hc0 : c ≠ 0 := fun h => hπz (by rw [← hc, h, zero_smul])
  have : SMulCommClass (LusztigSpecialisation D ζ) k (WeylModule D ζ τ) :=
    IsScalarTower.to_smulCommClass'
  have e1 : π' = c • π := hext _ _ _ (by rw [LinearMap.smul_apply, hπ, hc])
  have e2 : LinearMap.ker π' = LinearMap.ker π := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, e1, LinearMap.smul_apply, smul_eq_zero_iff_right hc0]
  exact e2 ▸ hker

/-- Extensions of a Weyl module split by a module split by its quotients by submodules with dual
Weyl filtrations. -/
theorem SplitsExtensions.of_surjective {n : I → ℕ} {B C : Type u} [AddCommGroup B] [Module k B]
    [Module (LusztigSpecialisation D ζ) B] [IsScalarTower k (LusztigSpecialisation D ζ) B]
    [FiniteDimensional k B] [AddCommGroup C] [Module k C] [Module (LusztigSpecialisation D ζ) C]
    [IsScalarTower k (LusztigSpecialisation D ζ) C] (hB : IsTypeOne D ζ B)
    {p : B →ₗ[LusztigSpecialisation D ζ] C} (hp : Function.Surjective p)
    (hker : HasDualWeylFiltration D ζ (LinearMap.ker p)) (h : SplitsExtensions D ζ n B) :
    SplitsExtensions D ζ n C := by
  intro E _ _ _ _ _ hE q hq he
  obtain ⟨e⟩ := he
  obtain ⟨v, hv, hqv⟩ := hE.exists_preimage q hq (weylVector_mem_weightSpace (n := n))
  obtain ⟨R, hR⟩ := exists_bound_string hD (ζ := ζ) (V := E) fun i => (n i : ℤ)
  obtain ⟨M, π, z, hM, hπz, hπ, hN, hlift, hext⟩ := exists_weylCover hD (ζ := ζ) n R
  obtain ⟨g, hgz⟩ := hlift E v hv fun i r _ hr => (Submodule.mem_bot k).1
    (hR i r hr ▸ dividedF_smul_mem_weightSpace_sub i hv r)
  obtain rfl : π = q ∘ₗ g := hext _ _ _ (by rw [hπz, LinearMap.comp_apply, hgz, hqv])
  set N := LinearMap.ker (q ∘ₗ g)
  have hqg : Function.Surjective (q ∘ₗ g) := hπ
  let i : C →ₗ[LusztigSpecialisation D ζ] E := (LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap
  let h₀ : N →ₗ[LusztigSpecialisation D ζ] C :=
    e.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.ker q) (g ∘ₗ N.subtype) fun x => x.2
  have hih : ∀ x : N, i (h₀ x) = g x.1 := fun x => by
    show ((e.symm (e _) : LinearMap.ker q) : E) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  -- the pullback, and a lift to `B`
  let P := LinearMap.ker (p ∘ₗ LinearMap.fst _ B N - h₀ ∘ₗ LinearMap.snd _ B N)
  have hPmem : ∀ x : B × N, x ∈ P ↔ p x.1 = h₀ x.2 := fun x => by
    simp [P, LinearMap.mem_ker, sub_eq_zero]
  let g₁ : P →ₗ[LusztigSpecialisation D ζ] N := LinearMap.snd _ B N ∘ₗ P.subtype
  have hg₁ : Function.Surjective g₁ := fun x => by
    obtain ⟨b, hb⟩ := hp (h₀ x)
    exact ⟨⟨(b, x), (hPmem _).2 hb⟩, rfl⟩
  have : FiniteDimensional k N :=
    Module.Finite.of_injective (N.subtype.restrictScalars k) N.injective_subtype
  have : FiniteDimensional k P :=
    Module.Finite.of_injective (P.subtype.restrictScalars k) P.injective_subtype
  let κ : LinearMap.ker g₁ →ₗ[LusztigSpecialisation D ζ] LinearMap.ker p :=
    LinearMap.codRestrict _ (LinearMap.fst _ B N ∘ₗ P.subtype ∘ₗ (LinearMap.ker g₁).subtype)
      fun x => by
        rw [LinearMap.mem_ker]
        refine ((hPmem _).1 x.1.2).trans ?_
        rw [show x.1.1.2 = 0 from x.2, map_zero]
  have hκ : Function.Bijective κ := by
    refine ⟨fun x y hxy => Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hxy)
      ((show x.1.1.2 = 0 from x.2).trans (show y.1.1.2 = 0 from y.2).symm))), fun y => ?_⟩
    exact ⟨⟨⟨(y.1, 0), (hPmem _).2 (y.2.trans (map_zero h₀).symm)⟩, rfl⟩, rfl⟩
  obtain ⟨s, hs⟩ := exists_section hD ((hB.prod (hM.submodule N)).submodule P) hg₁ hN
    (hker.of_linearEquiv (LinearEquiv.ofBijective κ hκ).symm)
  let l : N →ₗ[LusztigSpecialisation D ζ] B := LinearMap.fst _ B N ∘ₗ P.subtype ∘ₗ s
  have hpl : ∀ x, p (l x) = h₀ x := fun x => by
    have := (hPmem _).1 (s x).2
    rwa [show (s x).1.2 = x from LinearMap.congr_fun hs x] at this
  -- the extension by `B`
  let R := LinearMap.range (l.prod (-N.subtype))
  let q' : ((B × M) ⧸ R) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n :=
    R.liftQ ((q ∘ₗ g) ∘ₗ LinearMap.snd _ B M) (by
      rintro _ ⟨x, rfl⟩
      show (q ∘ₗ g) (-x.1) = 0
      rw [map_neg, show (q ∘ₗ g) x.1 = 0 from x.2, neg_zero])
  have hq' : Function.Surjective q' := fun y => by
    obtain ⟨x, rfl⟩ := hqg y
    exact ⟨R.mkQ (0, x), rfl⟩
  let ι : B →ₗ[LusztigSpecialisation D ζ] LinearMap.ker q' :=
    LinearMap.codRestrict _ (R.mkQ ∘ₗ LinearMap.inl _ B M) fun b => by
      show (q ∘ₗ g) (0 : M) = 0
      rw [map_zero]
  have hι : Function.Bijective ι := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun y => ?_⟩
    · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero R).1 (congrArg Subtype.val hb)
      obtain ⟨h1, h2⟩ := Prod.mk.inj (show (l x, -x.1) = (b, (0 : M)) from hx)
      rw [neg_eq_zero] at h2
      rw [← h1, show x = 0 from Subtype.ext h2, map_zero]
    · obtain ⟨⟨b, x⟩, hbx⟩ := R.mkQ_surjective y.1
      have hx : x ∈ N := by
        have := y.2
        rw [LinearMap.mem_ker, ← hbx] at this
        exact this
      refine ⟨b + l ⟨x, hx⟩, Subtype.ext ?_⟩
      show R.mkQ (b + l ⟨x, hx⟩, 0) = y.1
      rw [← hbx]
      exact (Submodule.Quotient.eq R).2 ⟨⟨x, hx⟩, by simp⟩
  have : FiniteDimensional k ((B × M) ⧸ R) :=
    Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
  obtain ⟨s', hs'⟩ := h _ ((hB.prod hM).of_surjective R.mkQ_surjective) q' hq'
    ⟨(LinearEquiv.ofBijective ι hι).symm⟩
  -- it maps to the given one
  let Ψ : ((B × M) ⧸ R) →ₗ[LusztigSpecialisation D ζ] E :=
    R.liftQ ((i ∘ₗ p).coprod g) (by
      rintro _ ⟨x, rfl⟩
      show i (p (l x)) + g (-x.1) = 0
      rw [hpl, hih, map_neg, add_neg_cancel])
  refine ⟨Ψ ∘ₗ s', LinearMap.ext fun y => ?_⟩
  have key : ∀ z, q (Ψ z) = q' z := fun z => by
    obtain ⟨⟨b, x⟩, rfl⟩ := R.mkQ_surjective z
    show q (i (p b) + g x) = q (g x)
    rw [map_add, show q (i (p b)) = 0 from (e.symm (p b)).2, zero_add]
  exact (key _).trans (LinearMap.congr_fun hs' y)

end Canon.LusztigSpecialisation
