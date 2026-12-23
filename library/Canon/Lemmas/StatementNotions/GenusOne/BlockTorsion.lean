/-
Torsion in the twisted cocentre of a block of a quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlagCoordinates
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.OrderTorsion
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Canon.Lemmas.StatementNotions.GenusOne.TorusTrace

/-!
# No torsion on a block that the twist fixes

The blocks of a quantum group over a point `s` of a torus act on vector bundles on the scheme of the
flags near `s`.  The twist by a commuting pair acts on the functions on the torus by an element `v`
of the Weyl group.  By comparison with a regular block at another root of unity, the twisted
cocentre of a block that the twist fixes has no torsion.

## Main definition

* `StatementNotions.GenusOne.HasFlagBundle`: the bundle of a block.

## Main result

* `StatementNotions.GenusOne.mem_twistedCommutators_of_fixed_block`
-/

open CategoryTheory Module Multiplicative TensorProduct QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum
open scoped Matrix

noncomputable section

namespace StatementNotions.GenusOne

attribute [local instance] TensorProduct.Algebra.module

/-- **The bundle of a block** on the scheme of the flags.  The order `A` over `R` acts on a vector
bundle on the scheme with the coordinates `h`, given by a lattice `Q` in its generic fibre `V`; the
endomorphisms of the bundle are the combinations of elements of `A` with germs on the torus; and the
twist `θ` of `S ⊗[R] A` lifts to the bundle. -/
def HasFlagBundle {M : Type} [AddCommGroup M] (W : Subgroup (M ≃ₗ[ℤ] M))
    (c : Multiplicative M →* ℂˣ) {R : Type} [CommRing R] (L : Type) [Field L] [Algebra R L]
    [Algebra (torusGerm ℂ M) L] {H : Type} [CommRing H] [Algebra R H] [Algebra H L] {N : ℕ}
    (h : Fin N → H) {S : Type} [CommRing S] [Algebra R S] (κ : S ⊗[R] H ≃+* S ⊗[R] H)
    {A : Type} [Ring A] [Algebra R A] [Algebra (stableGerms W c) A] (θ : S ⊗[R] A ≃+* S ⊗[R] A) :
    Prop :=
  ∃ (V Q : Type) (_ : AddCommGroup V) (_ : Module R V) (_ : Module L V) (_ : IsScalarTower R L V)
    (_ : Module A V) (_ : IsScalarTower R A V) (_ : SMulCommClass L A V) (_ : AddCommGroup Q)
    (_ : Module R Q) (_ : Module A Q) (_ : IsScalarTower R A Q) (_ : Module H Q)
    (_ : IsScalarTower R H Q) (_ : SMulCommClass A H Q) (i : Q →ₗ[R] V)
    (σ : Extend R S Q ≃+ Extend R S Q), Nontrivial V ∧ Module.Finite R Q ∧
    Function.Injective i ∧ Submodule.span L (Set.range i) = ⊤ ∧
    (∀ (a : A) q, i (a • q) = a • i q) ∧ (∀ (a : H) q, i (a • q) = algebraMap _ L a • i q) ∧
    (∀ l, Projective (chartRing R (fun i => algebraMap _ L (h i)) l)
      (Submodule.span (chartRing R (fun i => algebraMap _ L (h i)) l) (Set.range i))) ∧
    (∀ (x : stableGerms W c) (w : V),
      algebraMap _ A x • w = algebraMap (torusGerm ℂ M) L x • w) ∧
    (∀ {n : ℕ} (e : Basis (Fin n) (stableGerms W c) (torusGerm ℂ M)) (g : End L V),
      (∀ l, ∀ v ∈ Submodule.span (chartRing R (fun i => algebraMap _ L (h i)) l) (Set.range i),
        g v ∈ Submodule.span (chartRing R (fun i => algebraMap _ L (h i)) l) (Set.range i)) →
      ∃! a : Fin n → A, ∀ v, g v = ∑ l, algebraMap (torusGerm ℂ M) L (e l) • a l • v) ∧
    (∀ (a : S ⊗[R] A) q, σ (a • q) = θ a • σ q) ∧ ∀ (a : S ⊗[R] H) q, σ (a • q) = κ a • σ q

variable {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {G : ReductiveDatum I M}

/-- **No torsion on a block** that the twist fixes. -/
theorem mem_twistedCommutators_of_fixed_block
    -- the torus with the weights `M`, a point `s` of it, an element `v` of the Weyl group
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i) {W : Subgroup (M ≃ₗ[ℤ] M)} [Finite W]
    (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection)) {s : Multiplicative M →* ℂˣ}
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W)
    -- the highest weight of the flags, which `v` fixes
    {μ₀ : M} (hμ₀ : v μ₀ = μ₀)
    (hμs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β μ₀ ≠ 0)
    -- the base ring
    {R : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R] [Algebra.EssFiniteType ℂ R]
    -- the field of the flags, and the functions on the pairs of a point and an eigenvalue
    {L : Type} [Field L] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [FaithfulSMul R L]
    [Algebra (torusGerm ℂ M) L] [IsScalarTower ℂ (torusGerm ℂ M) L]
    {H : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Module.Finite R H]
    [Algebra (torusGerm ℂ M) H] [IsScalarTower ℂ (torusGerm ℂ M) H] [Algebra H L]
    [IsScalarTower R H L] [IsScalarTower (torusGerm ℂ M) H L] [IsFractionRing H L]
    -- the scheme of the flags
    {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {j : Λ →+ M}
    (hjv : ∀ μ, v (j μ) = j μ)
    [Algebra (AddMonoidAlgebra ℂ Λ) L] [IsScalarTower ℂ (AddMonoidAlgebra ℂ Λ) L]
    (hu : ∀ μ, algebraMap (AddMonoidAlgebra ℂ Λ) L (.single μ 1) =
      algebraMap _ L (torusGerm.char ℂ M (ofAdd (j μ))))
    {N : ℕ} [NeZero N] {h : Fin N → H} (h0 : ∀ i, h i ≠ 0)
    (hsmall : HasSmallFibres R fun i => algebraMap _ L (h i))
    (hO : ∀ i, IsRegularRing (chartRing R (fun i => algebraMap _ L (h i)) i) ∧
      IsIntegrallyClosedIn (chartRing R (fun i => algebraMap _ L (h i)) i) L ∧
      ∃ (_ : Algebra (AddMonoidAlgebra ℂ Λ) (chartRing R (fun i => algebraMap _ L (h i)) i))
        (_ : IsScalarTower (AddMonoidAlgebra ℂ Λ)
          (chartRing R (fun i => algebraMap _ L (h i)) i) L),
        Algebra.FormallySmooth (AddMonoidAlgebra ℂ Λ)
          (chartRing R (fun i => algebraMap _ L (h i)) i))
    {C : Matrix (Fin N) (Fin N) R} {t : Multiplicative M →* ℂˣ} {m : ℕ}
    (hC : C.map (algebraMap R H) *ᵥ h =
      algebraMap (torusGerm ℂ M) H (torusGerm.point t m (ofAdd μ₀)) • h)
    (hC' : ∀ l, C.map (algebraMap R H) *ᵥ l =
      algebraMap (torusGerm ℂ M) H (torusGerm.point t m (ofAdd μ₀)) • l →
        ∀ i j, l i * h j = l j * h i)
    -- the flat extension and the twist
    {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Module.Flat R S]
    (hS : ∀ q : Ideal S, ∀ [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q)) {ψ : S ≃+* S}
    (hψ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun r => ψ (algebraMap R S r) - algebraMap R S r))
    {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hκ : ∀ a, κ (a ⊗ₜ 1) = ψ a ⊗ₜ 1)
    (hκK : ∀ y : torusGerm ℂ M,
      κ (1 ⊗ₜ algebraMap _ H y) = 1 ⊗ₜ algebraMap (torusGerm ℂ M) H (v • y))
    {g g' : Matrix (Fin N) (Fin N) S} (hg : g' * g = 1)
    (hgC : C.map (algebraMap R S) * g = g * C.map fun r => ψ (algebraMap R S r))
    -- the block
    {c : Multiplicative M →* ℂˣ} (hcs : ∀ β, c (ofAdd ((rootDatum G).root β)) = 1 →
      s (ofAdd ((rootDatum G).root β)) = 1)
    (hcv : ∀ β, c (ofAdd (v ((rootDatum G).root β))) = c (ofAdd ((rootDatum G).root β)))
    {A : Type} [Ring A] [Algebra R A] [Algebra (stableGerms W c) A] [Module.Finite R A]
    [Projective R A] {α : A →ₗ[R] R} (hα : ∀ f : A →ₗ[R] R, ∃! d, ∀ b, f b = α (b * d)) {a : ℕ}
    (hA : ∀ X : ModuleCat.{0} A, HasProjectiveDimensionLT X (a + 1))
    {θ : S ⊗[R] A ≃+* S ⊗[R] A} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hAθ : HasFlagBundle W c L h κ θ)
    -- a regular block at another root of unity
    {c' : Multiplicative M →* ℂˣ} (hc' : pointStabiliser W c' = ⊥) {B : Type} [Ring B]
    [Algebra ℂ B] [Algebra R B] [IsScalarTower ℂ R B] [Algebra (stableGerms W c') B]
    [IsScalarTower ℂ (stableGerms W c') B] [Module.Finite R B] [Projective R B] {β : B →ₗ[R] R}
    (hβ : ∀ f : B →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d)) {b b' d : ℕ}
    (hB : ∀ X : ModuleCat.{0} B, HasProjectiveDimensionLT X (b + 1))
    (hB' : ∀ X : ModuleCat.{0} (B ⊗[ℂ] Bᵐᵒᵖ), HasProjectiveDimensionLT X (b' + 1))
    (hd : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[ℂ] Bᵐᵒᵖ) B) (d + 1))
    {η : S ⊗[R] B ≃+* S ⊗[R] B} (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hηK : ∀ x y : stableGerms W c', (y : torusGerm ℂ M) = v • (x : torusGerm ℂ M) →
      η (1 ⊗ₜ algebraMap _ B x) = 1 ⊗ₜ algebraMap _ B y)
    (hBη : HasFlagBundle W c' L h κ η)
    -- the function
    {n : ℕ} (hdn : d ≤ n + finrank ℤ Λ) {f : S}
    (hf : ∀ q : Ideal S, q.IsPrime → (∀ r, ψ (algebraMap R S r) - algebraMap R S r ∈ q) →
      n ≤ q.height ∧ (f ∈ q → (n + 1 : ℕ) ≤ q.height)) {w : S ⊗[R] A}
    (hw : f • w ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)) :
    w ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) := by
  obtain ⟨V, Q, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, σ, -, _, hi, hiV, hiA, hiH, hQ, -, hAV,
    hσA, hσH⟩ := hAθ
  obtain ⟨V', Q', _, _, _, _, _, _, _, _, _, _, _, _, _, _, i', τ, _, _, hi', hiV', hiB, hiH', hQ',
    hBK, hBV, hτB, hτH⟩ := hBη
  -- the germs over those of the small block
  have key (P : Subgroup (M ≃ₗ[ℤ] M)) (hP : P = pointWeylGroup G c) :
      ∃ (r : ℕ) (e : Basis (Fin r) (FixedPoints.subalgebra ℂ (torusGerm ℂ M) P) (torusGerm ℂ M))
        (T : Matrix (Fin r) (Fin r) ℂ), (∀ j, v • e j = ∑ i, T i j • e i) ∧ T.trace ≠ 0 := by
    subst hP
    exact exists_basis_torusGerm_trace_ne_zero (hW ▸ hv) (fun β hβ => (hcv β).trans hβ) hμ₀
      fun β hβ => hμs β (hcs β hβ)
  obtain ⟨r, e, T, hT, htr⟩ := key (pointStabiliser W c)
    (hW ▸ pointStabiliser_eq_pointWeylGroup hG c)
  have hM (l) : κ (1 ⊗ₜ algebraMap _ H (e l)) =
      ∑ l', algebraMap ℂ S (T l' l) ⊗ₜ algebraMap _ H (e l') := by
    rw [hκK, hT, map_sum, tmul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (torusGerm ℂ M) H,
      IsScalarTower.algebraMap_apply ℂ R H, ← Algebra.smul_def, tmul_smul, smul_tmul',
      Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
  -- the coordinates of the flags
  obtain ⟨h', -, hs, hκ'⟩ := exists_mul_eq_of_eigenvector (κ := κ) (ψ := ψ) hC' hC hκ (by
    rw [hκK]
    congr 2
    change v • torusGerm.expand t m (AddMonoidAlgebra.single μ₀ 1) =
      torusGerm.expand t m (AddMonoidAlgebra.single μ₀ 1)
    rw [torusGerm.expand_single, smul_mul', smul_pow', torusGerm.smul_char, hμ₀,
      torusGerm.smul_algebraMap_self]) hg hgC
  -- the characters of the torus on the large order
  let E : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] torusGerm ℂ M :=
    (IsScalarTower.toAlgHom ℂ (AddMonoidAlgebra ℂ M) (torusGerm ℂ M)).comp
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ j)
  have hE (x : torusGerm ℂ M) : x ∈ stableGerms W c' := by
    rintro ⟨w, hw⟩
    rw [hc', Subgroup.mem_bot] at hw
    subst hw
    exact one_smul _ x
  let E' : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] stableGerms W c' := E.codRestrict _ fun x => hE _
  let _ : Algebra (AddMonoidAlgebra ℂ Λ) B :=
    ((algebraMap (stableGerms W c') B).comp E'.toRingHom).toAlgebra' fun x => Algebra.commutes _
  have : IsScalarTower ℂ (AddMonoidAlgebra ℂ Λ) B := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℂ (stableGerms W c') B x).trans
      (congrArg _ (E'.commutes x).symm)
  have hEs (μ : Λ) : E (.single μ 1) = torusGerm.char ℂ M (ofAdd (j μ)) := by
    simp [E, torusGerm.char_apply]
  have hEL (x : AddMonoidAlgebra ℂ Λ) : algebraMap _ L x = algebraMap (torusGerm ℂ M) L (E x) := by
    refine AlgHom.congr_fun (φ₁ := IsScalarTower.toAlgHom ℂ (AddMonoidAlgebra ℂ Λ) L)
      (φ₂ := (IsScalarTower.toAlgHom ℂ (torusGerm ℂ M) L).comp E)
      (AddMonoidAlgebra.algHom_ext (fun μ => ?_) (Subsingleton.elim _ _)) x
    exact (hu μ).trans (congrArg _ (hEs μ).symm)
  have hEv (x : AddMonoidAlgebra ℂ Λ) : v • E x = E x := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, smul_add, hx, hy]
    | single μ z =>
      have h1 : AddMonoidAlgebra.single μ z = z • AddMonoidAlgebra.single μ (1 : ℂ) := by simp
      rw [h1, map_smul, hEs, Algebra.smul_def, smul_mul', torusGerm.smul_char, hjv,
        torusGerm.smul_algebraMap_self]
  -- the large order on its bundle
  have hb : Function.Bijective (Algebra.linearMap (stableGerms W c') (torusGerm ℂ M)) :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, hE x⟩, rfl⟩⟩
  let e₁ : Basis (Fin 1) (stableGerms W c') (torusGerm ℂ M) :=
    (Basis.singleton (Fin 1) _).map (LinearEquiv.ofBijective _ hb)
  have he₁ : e₁ 0 = 1 := by simp [e₁]
  have hBV' {g : End L V'} {a : Fin 1 → B} :
      (∀ w, g w = ∑ l, algebraMap (torusGerm ℂ M) L (e₁ l) • a l • w) ↔ ∀ w, g w = a 0 • w := by
    simp [he₁]
  have : FaithfulSMul B V' := ⟨fun {x y} hxy => by
    have h1 := (hBV e₁ 0 fun l w _ => zero_mem _).unique
      ((hBV' (g := 0) (a := fun _ => x - y)).2 fun w => by rw [sub_smul, hxy, sub_self]; rfl)
      ((hBV' (g := 0) (a := 0)).2 fun w => (zero_smul B w).symm)
    exact sub_eq_zero.1 (congrFun h1 0)⟩
  exact mem_twistedCommutators_of_bundles (H := H) (x := fun i => algebraMap _ L (h i))
    (fun i => (map_ne_zero_iff _ (IsFractionRing.injective H L)).2 (h0 i)) hsmall
    (fun i => (hO i).1) (fun i => (hO i).2.1) one_ne_zero (fun i => (one_mul _).symm)
    (fun i => (hO i).2.2) α hα hA i hi hiV hiA hiH hQ (e := fun l => algebraMap _ H (e l))
    (fun g hg => by
      simpa only [← IsScalarTower.algebraMap_apply (torusGerm ℂ M) H L] using hAV e g hg)
    β hβ hB hB' hd hdn i' hi' hiV' hiB hiH' hQ'
    (fun g hg => (hBV e₁ g hg).exists.imp' (· 0) fun a ha => hBV'.1 ha)
    (fun x w => by rw [hEL]; exact hBK (E' x) w) hS ψ hψ θ hθ η hη
    (fun x => hηK (E' x) (E' x) (hEv x).symm) κ σ hσA hσH τ hτB hτH hs hκ' hM
    (map_sum (algebraMap ℂ S) _ _ ▸ (isUnit_iff_ne_zero.2 htr).map _) hf hw

end StatementNotions.GenusOne
