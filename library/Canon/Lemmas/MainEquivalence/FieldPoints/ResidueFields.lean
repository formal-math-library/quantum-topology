import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Residue fields generate modules

A property of modules over a noetherian ring that is closed under extensions, kernels of
surjections, direct sums and resolutions holds at all modules if it holds at the residue fields.
The proof is noetherian induction on an ideal that kills the module: for a prime ideal the module
is, up to modules killed by larger ideals, a sum of copies of the residue field.

## Main results

* `SatakeTheory.MainEquivalence.exists_residueField_equiv`: localisation at a prime ideal.
* `SatakeTheory.MainEquivalence.forall_of_residueField`: the induction principle.
-/

universe u

open CategoryTheory Limits DirectSum

namespace SatakeTheory.MainEquivalence

open ModuleCat

variable {A : Type u} [CommRing A]

/-- The short exact sequence of a surjective linear map. -/
theorem shortExact_of_surjective {V W : Type u} [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] (f : V →ₗ[A] W) (hf : Function.Surjective f) :
    (ShortComplex.mk (ofHom (LinearMap.ker f).subtype) (ofHom f)
      (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ⟨⟨x, hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 (LinearMap.ker f).injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).2 hf

/-- A module killed by a prime ideal is, after localisation there, a sum of residue fields. -/
theorem exists_residueField_equiv {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
    (V : Type u) [AddCommGroup V] [Module A V] (hV : ∀ a ∈ p, ∀ v : V, a • v = 0) :
    ∃ J : Type u, Nonempty ((⨁ _ : J, p.ResidueField) ≃ₗ[A] LocalizedModule p.primeCompl V) := by
  classical
  have h : Module.IsTorsionBySet (Localization.AtPrime p) (LocalizedModule p.primeCompl V)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map,
      ← Module.isTorsionBySet_iff_is_torsion_by_span]
    rintro v ⟨_, a, ha, rfl⟩
    induction v using LocalizedModule.induction_on with
    | h v s =>
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hV a ha, LocalizedModule.zero_mk]
  let _ : Module p.ResidueField (LocalizedModule p.primeCompl V) := h.module
  have : IsScalarTower A p.ResidueField (LocalizedModule p.primeCompl V) := h.isScalarTower
  let b := Module.Basis.ofVectorSpace p.ResidueField (LocalizedModule p.primeCompl V)
  exact ⟨_, ⟨(finsuppLEquivDirectSum A p.ResidueField _).symm.trans
    (b.repr.symm.restrictScalars A)⟩⟩

/-- A module killed by a prime ideal on which the other elements act invertibly is a sum of residue
fields. -/
theorem exists_residueField_equiv_of_bijective (p : Ideal A) [p.IsPrime] (V : Type u)
    [AddCommGroup V] [Module A V] (hV : ∀ a ∈ p, ∀ v : V, a • v = 0)
    (h : ∀ a ∉ p, Function.Bijective fun v : V => a • v) :
    ∃ J : Type u, Nonempty ((⨁ _ : J, p.ResidueField) ≃ₗ[A] V) := by
  obtain ⟨J, ⟨e⟩⟩ := exists_residueField_equiv p V hV
  refine ⟨J, ⟨e.trans (LinearEquiv.ofBijective (LocalizedModule.mkLinearMap p.primeCompl V)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩).symm⟩⟩
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl _).1 hv
    exact (h s s.2).1 (hs.trans (smul_zero (s : A)).symm)
  · induction v using LocalizedModule.induction_on with
    | h v s =>
      obtain ⟨w, rfl⟩ := (h s s.2).2 v
      exact ⟨w, (LocalizedModule.mk_cancel s w).symm⟩

/-- The modules over `A ⧸ p` with torsion elements alone, for a prime ideal `p`. -/
def IsTorsionAt (p : Ideal A) (V : Type u) [AddCommGroup V] [Module A V] : Prop :=
  ∀ v : V, (∀ a ∈ p, a • v = 0) ∧ ∃ s ∉ p, s • v = 0

variable (P : ObjectProperty (ModuleCat.{u} A))

/-- A property of modules which is closed under kernels of surjections, extensions, direct sums and
resolutions and holds at the residue fields holds at all modules. -/
theorem forall_of_residueField [IsNoetherianRing A] [P.IsClosedUnderIsomorphisms]
    (h₁ : ∀ S : ShortComplex (ModuleCat.{u} A), S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    (h₂ : ∀ S : ShortComplex (ModuleCat.{u} A), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (hsum : ∀ {J : Type u} (V : J → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module A (V j)],
      (∀ j, P (of A (V j))) → P (of A (⨁ j, V j)))
    (hres : ∀ R : ObjectProperty (ModuleCat.{u} A),
      (∀ V, R V → ∃ (K W : ModuleCat.{u} A) (i : K ⟶ W) (q : W ⟶ V) (h : i ≫ q = 0),
        (ShortComplex.mk i q h).ShortExact ∧ P W ∧ R K) → R ≤ P)
    (hκ : ∀ (p : Ideal A) [p.IsPrime], P (of A p.ResidueField)) (V : ModuleCat.{u} A) : P V := by
  classical
  -- zero modules
  have hzero : ∀ (V : Type u) [AddCommGroup V] [Module A V], Subsingleton V → P (of A V) := by
    intro V _ _ hV
    have := hsum (J := PEmpty) (fun _ => V) (fun j => j.elim)
    refine P.prop_of_iso (LinearEquiv.toModuleIso ?_) this
    exact
      { toFun := fun _ => 0
        map_add' := by simp
        map_smul' := by simp
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  -- a module between a kernel and a range
  have hmap : ∀ {V W : Type u} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
      (f : V →ₗ[A] W), P (of A (LinearMap.ker f)) → P (of A (LinearMap.range f)) →
        P (of A V) := by
    intro V W _ _ _ _ f hk hr
    refine h₂ _ (shortExact_of_surjective f.rangeRestrict f.surjective_rangeRestrict) ?_ hr
    exact P.prop_of_iso (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict f).symm).toModuleIso hk
  have hsub : ∀ {V : Type u} [AddCommGroup V] [Module A V] (N : Submodule A V), P (of A V) →
      P (of A (V ⧸ N)) → P (of A N) := by
    intro V _ _ N hV hq
    have := h₁ _ (shortExact_of_surjective N.mkQ N.mkQ_surjective) hV hq
    exact P.prop_of_iso (LinearEquiv.ofEq _ _ N.ker_mkQ).toModuleIso this
  suffices key : ∀ (I : Ideal A) (V : Type u) [AddCommGroup V] [Module A V],
      (∀ a ∈ I, ∀ v : V, a • v = 0) → P (of A V) from
    key ⊥ V fun a ha v => by rw [Ideal.mem_bot.1 ha, zero_smul]
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
  intro V _ _ hV
  by_cases hI : I.IsPrime
  · -- torsion modules
    have htors : ∀ (W : Type u) [AddCommGroup W] [Module A W], IsTorsionAt I W → P (of A W) := by
      intro W _ _ hW
      refine hres (fun M => IsTorsionAt I M) (fun M hM => ?_) (of A W) hW
      let J : M → Ideal A := fun x => LinearMap.ker (LinearMap.toSpanSingleton A M x)
      let q : ∀ x : M, (A ⧸ J x) →ₗ[A] M := fun x =>
        (J x).liftQ (LinearMap.toSpanSingleton A M x) le_rfl
      let f : (⨁ x : M, A ⧸ J x) →ₗ[A] M := DirectSum.toModule A M M q
      have hf : ∀ x : M, f (DirectSum.lof A M (fun x => A ⧸ J x) x (Submodule.Quotient.mk 1)) = x :=
        fun x => (DirectSum.toModule_lof ..).trans (one_smul A x)
      have hJ : ∀ x : M, I < J x := fun x => by
        refine lt_of_le_of_ne (fun a ha => ?_) fun e => ?_
        · exact (hM x).1 a ha
        · obtain ⟨s, hs, hsx⟩ := (hM x).2
          exact hs (e ▸ (show s ∈ J x from hsx))
      refine ⟨_, _, _, _, _, shortExact_of_surjective f fun x => ⟨_, hf x⟩, ?_, ?_⟩
      · refine hsum _ fun x => ih (J x) (hJ x) _ fun a ha v => ?_
        induction v using Submodule.Quotient.induction_on with
        | H v => exact (Submodule.Quotient.mk_eq_zero _).2 ((J x).mul_mem_right v ha)
      · suffices h : IsTorsionAt I (⨁ x : M, A ⧸ J x) from fun ⟨v, _⟩ =>
          ⟨fun a ha => Subtype.ext ((h v).1 a ha),
            (h v).2.imp fun s hs => ⟨hs.1, Subtype.ext hs.2⟩⟩
        intro v
        induction v using DirectSum.induction_on with
        | zero => exact ⟨fun a _ => smul_zero a, 1,
            fun h => hI.ne_top ((Ideal.eq_top_iff_one _).2 h), smul_zero _⟩
        | of x v =>
          have hv : ∀ a ∈ J x, a • DirectSum.of (fun x => A ⧸ J x) x v = 0 := fun a ha => by
            refine ((DirectSum.lof A M (fun x => A ⧸ J x) x).map_smul a v).symm.trans
              ((congrArg _ ?_).trans (map_zero _))
            induction v using Submodule.Quotient.induction_on with
            | H v => exact (Submodule.Quotient.mk_eq_zero _).2 ((J x).mul_mem_right v ha)
          obtain ⟨s, hs, hsI⟩ := Set.exists_of_ssubset (hJ x)
          exact ⟨fun a ha => hv a ((hJ x).le ha), s, hsI, hv s hs⟩
        | add x y hx hy =>
          obtain ⟨s, hs, hsx⟩ := hx.2
          obtain ⟨t, ht, hty⟩ := hy.2
          refine ⟨fun a ha => by rw [smul_add, hx.1 a ha, hy.1 a ha, add_zero], s * t,
            fun h => (hI.mem_or_mem h).elim hs ht, ?_⟩
          rw [smul_add, mul_comm, mul_smul, hsx, smul_zero, mul_comm, mul_smul, hty, smul_zero,
            add_zero]
    -- localisation at the prime ideal
    let L := LocalizedModule I.primeCompl V
    let ℓ : V →ₗ[A] L := LocalizedModule.mkLinearMap I.primeCompl V
    have hL : P (of A L) := by
      obtain ⟨J, ⟨e⟩⟩ := exists_residueField_equiv I V hV
      exact P.prop_of_iso e.toModuleIso (hsum _ fun _ => hκ I)
    refine hmap ℓ (htors _ fun ⟨v, hv⟩ => ?_) (hsub _ hL (htors _ fun v => ?_))
    · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff I.primeCompl ℓ).1 hv
      exact ⟨fun a ha => Subtype.ext (hV a ha v), s, s.2, Subtype.ext hs⟩
    · induction v using Submodule.Quotient.induction_on with
      | H v =>
        induction v using LocalizedModule.induction_on with
        | h v s =>
          refine ⟨fun a ha => ?_, s, s.2, (Submodule.Quotient.mk_eq_zero _).2 ⟨v, ?_⟩⟩
          · refine (Submodule.Quotient.mk_eq_zero _).2 ⟨0, ?_⟩
            exact (map_zero ℓ).trans ((LocalizedModule.zero_mk s).symm.trans
              ((congrArg (LocalizedModule.mk · s) (hV a ha v).symm).trans
                (LocalizedModule.smul'_mk a v s).symm))
          · exact (LocalizedModule.mk_cancel s v).symm.trans
              (LocalizedModule.smul'_mk (s : A) v s).symm
  · rcases Ideal.not_isPrime_iff.1 hI with rfl | ⟨a, ha, b, hb, hab⟩
    · exact hzero V ⟨fun v w => by
        rw [← one_smul A v, ← one_smul A w, hV 1 trivial, hV 1 trivial]⟩
    · have hlt : ∀ {c : A}, c ∉ I → I < I ⊔ Ideal.span {c} := fun {c} hc =>
        lt_of_le_of_ne le_sup_left fun e => hc (e ▸ Ideal.mem_sup_right
          (Ideal.mem_span_singleton_self c))
      have hkill : ∀ {c : A} {W : Type u} [AddCommGroup W] [Module A W],
          (∀ a ∈ I, ∀ w : W, a • w = 0) → (∀ w : W, c • w = 0) →
            ∀ a ∈ I ⊔ Ideal.span {c}, ∀ w : W, a • w = 0 := by
        intro c W _ _ h₁ h₂ a ha w
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hy
        rw [add_smul, h₁ x hx, mul_smul, h₂, smul_zero, add_zero]
      refine hmap (LinearMap.lsmul A V b) (ih _ (hlt hb) _ (hkill ?_ ?_))
        (ih _ (hlt ha) _ (hkill ?_ ?_))
      · exact fun a ha v => Subtype.ext (hV a ha v)
      · exact fun v => Subtype.ext v.2
      · exact fun a ha v => Subtype.ext (hV a ha v)
      · rintro ⟨_, v, rfl⟩
        exact Subtype.ext ((mul_smul a b v).symm.trans (hV _ hab v))

end SatakeTheory.MainEquivalence
