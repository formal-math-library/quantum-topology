import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Supports of modules along maps of rings

Let `f : A → B` be a ring map, `S` an `A`-algebra, `S'` a `B`-algebra and `σ : S → S'` a ring map,
and let `β : T → T'` be a semilinear map with `β (s • t) = σ s • β t`.  If `β` generates `T'` over
`B`, the support of `T'` lies over that of `T`.  If moreover `f` is flat, `β` is a base change and
`σ` generates `S'` over `B`, every point of the support of `T` whose image in the spectrum of `A`
comes from one of `B` has a point of the support of `T'` over it.

## Main results

* `Algebra.TensorProduct.exists_isPrime_comap_includeRight`: points of a fibre product.
* `Module.comap_mem_support`: the support of `T'` lies over that of `T`.
* `Module.exists_mem_support_comap_eq`: flat base change lifts the support.
-/

open TensorProduct

namespace Algebra.TensorProduct

/-- Two maps into a field that agree on `A` give a prime of the tensor product. -/
theorem exists_isPrime_of_field {A B S L : Type*} [CommRing A] [CommRing B] [CommRing S]
    [Field L] [Algebra A B] [Algebra A S] (φB : B →+* L) (φS : S →+* L)
    (h : ∀ a, φB (algebraMap A B a) = φS (algebraMap A S a)) :
    ∃ Q : Ideal (B ⊗[A] S), Q.IsPrime ∧
      ∀ s, (includeRight : S →ₐ[A] B ⊗[A] S) s ∈ Q ↔ φS s = 0 := by
  let : Algebra A L := (φS.comp (algebraMap A S)).toAlgebra
  let Φ : B ⊗[A] S →ₐ[A] L := lift { φB with commutes' := h }
    { φS with commutes' := fun _ => rfl } fun _ _ => Commute.all _ _
  refine ⟨RingHom.ker Φ.toRingHom, RingHom.ker_isPrime _, fun s => ?_⟩
  have h' : Φ ((includeRight : S →ₐ[A] B ⊗[A] S) s) = φS s := by
    simp [Φ]
  exact iff_of_eq (congrArg (· = 0) h')

/-- A prime of `S` and a prime of `B` with the same image in the spectrum of `A` come from a prime
of the tensor product: here only the one of `S` is kept. -/
theorem exists_isPrime_comap_includeRight {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [Algebra A B] [Algebra A S] (p : PrimeSpectrum S)
    (hp : PrimeSpectrum.comap (algebraMap A S) p ∈
      Set.range (PrimeSpectrum.comap (algebraMap A B))) :
    ∃ Q : Ideal (B ⊗[A] S), Q.IsPrime ∧
      ∀ s, (includeRight : S →ₐ[A] B ⊗[A] S) s ∈ Q ↔ s ∈ p.asIdeal := by
  obtain ⟨r, hr⟩ := hp
  have hr' : p.asIdeal.comap (algebraMap A S) = r.asIdeal.comap (algebraMap A B) :=
    congrArg PrimeSpectrum.asIdeal hr.symm
  let P₀ : Ideal A := p.asIdeal.comap (algebraMap A S)
  let k₀ := P₀.ResidueField
  let := (Ideal.ResidueField.map P₀ p.asIdeal (algebraMap A S) rfl).toAlgebra
  let := (Ideal.ResidueField.map P₀ r.asIdeal (algebraMap A B) hr').toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (r.asIdeal.ResidueField ⊗[k₀] p.asIdeal.ResidueField)
  let L := (r.asIdeal.ResidueField ⊗[k₀] p.asIdeal.ResidueField) ⧸ m
  let _ : Field L := Ideal.Quotient.field m
  let jS : p.asIdeal.ResidueField →+* L :=
    (Ideal.Quotient.mk m).comp (includeRight (R := k₀)).toRingHom
  let φS : S →+* L := jS.comp (algebraMap S _)
  let φB : B →+* L :=
    ((Ideal.Quotient.mk m).comp includeLeftRingHom).comp (algebraMap B r.asIdeal.ResidueField)
  have hA : ∀ a, φB (algebraMap A B a) = φS (algebraMap A S a) := fun a => by
    have h1 : algebraMap B r.asIdeal.ResidueField (algebraMap A B a) =
        algebraMap k₀ r.asIdeal.ResidueField (algebraMap A k₀ a) :=
      (Ideal.ResidueField.map_algebraMap P₀ r.asIdeal (algebraMap A B) hr' a).symm
    have h2 : algebraMap S p.asIdeal.ResidueField (algebraMap A S a) =
        algebraMap k₀ p.asIdeal.ResidueField (algebraMap A k₀ a) :=
      (Ideal.ResidueField.map_algebraMap P₀ p.asIdeal (algebraMap A S) rfl a).symm
    simp only [φS, φB, jS, RingHom.comp_apply, h1, h2]
    exact congrArg _ (((includeLeft : r.asIdeal.ResidueField →ₐ[k₀] _).commutes _).trans
      ((includeRight : p.asIdeal.ResidueField →ₐ[k₀] r.asIdeal.ResidueField ⊗[k₀] _).commutes
        _).symm)
  obtain ⟨Q, hQ, h⟩ := exists_isPrime_of_field φB φS hA
  refine ⟨Q, hQ, fun s => (h s).trans ?_⟩
  rw [← Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal)]
  exact map_eq_zero_iff jS jS.injective

end Algebra.TensorProduct

namespace Module

variable {A B S S' T T' : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing S']
  [AddCommGroup T] [AddCommGroup T'] [Module S T] [Module S' T'] [Module A T] [Module B T']
  [Algebra B S'] [IsScalarTower B S' T'] {f : A →+* B} {σ : S →+* S'} {β : T →ₛₗ[f] T'}
  (hβσ : ∀ s t, β (s • t) = σ s • β t)

include hβσ in
/-- If the image of `β` generates `T'`, the support of `T'` lies over that of `T`. -/
theorem comap_mem_support (hgen : Submodule.span B (Set.range β) = ⊤) {q : PrimeSpectrum S'}
    (hq : q ∈ Module.support S' T') : PrimeSpectrum.comap σ q ∈ Module.support S T := by
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.1 hq
  by_contra hn
  obtain ⟨r, hr, e⟩ : ∃ r ∉ q.asIdeal, r • m = 0 := by
    refine Submodule.span_induction (p := fun y _ => ∃ r ∉ q.asIdeal, r • y = 0) ?_
      ⟨1, (Ideal.ne_top_iff_one _).1 q.2.ne_top, smul_zero _⟩ ?_ ?_
      (hgen ▸ Submodule.mem_top : m ∈ _)
    · rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs, e⟩ := Module.notMem_support_iff'.1 hn t
      exact ⟨σ s, hs, by rw [← hβσ, e, map_zero]⟩
    · rintro y z - - ⟨r, hr, hy⟩ ⟨r', hr', hz⟩
      refine ⟨r * r', q.2.mul_notMem hr hr', ?_⟩
      rw [smul_add, mul_smul r r' z, hz, smul_zero, add_zero, mul_comm, mul_smul, hy, smul_zero]
    · rintro b y - ⟨r, hr, hy⟩
      exact ⟨r, hr, by rw [smul_comm, hy, smul_zero]⟩
  exact hm r hr e

variable [Algebra A S] [IsScalarTower A S T]

include hβσ in
/-- If `f` is flat, `β` is a base change and `σ` lies over `f` and generates `S'`, every point of
the support of `T` whose image in the spectrum of `A` comes from the spectrum of `B` has a point of
the support of `T'` over it. -/
theorem exists_mem_support_comap_eq (hf : f.Flat)
    (hσ : ∀ a, σ (algebraMap A S a) = algebraMap B S' (f a))
    (hspan : Submodule.span B (Set.range σ) = ⊤) (hβ : β.IsSemilinearBaseChange)
    {p : PrimeSpectrum S} (hp : p ∈ Module.support S T)
    (hA : PrimeSpectrum.comap (algebraMap A S) p ∈ Set.range (PrimeSpectrum.comap f)) :
    ∃ q ∈ Module.support S' T', PrimeSpectrum.comap σ q = p := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Module A T' := Module.compHom T' f
  have : IsScalarTower A B T' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat A B := hf
  let g : T →ₗ[A] T' :=
    { toFun := β, map_add' := map_add β, map_smul' := fun a t => β.map_smulₛₗ a t }
  have hg : IsBaseChange B g := hβ
  obtain ⟨t, ht⟩ := Module.mem_support_iff'.1 hp
  obtain ⟨Q, hQ, hQp⟩ := Algebra.TensorProduct.exists_isPrime_comap_includeRight (B := B) p hA
  let μ : S →ₗ[A] T := (LinearMap.toSpanSingleton S T t).restrictScalars A
  have hψ : ∀ z, hg.equiv (μ.lTensor B z) = 0 → z ∈ Q := fun z hz => by
    obtain ⟨w, rfl⟩ := (Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map μ) z).1
      (hg.equiv.map_eq_zero_iff.1 hz)
    clear hz
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
    | tmul b s =>
      have hs : (s : S) ∈ p.asIdeal := by_contra fun hn => ht _ hn s.2
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← mul_one b, ← one_mul (s : S),
        ← Algebra.TensorProduct.tmul_mul_tmul]
      exact Q.mul_mem_left _ ((hQp _).2 hs)
  let _ : Algebra A S' := ((algebraMap B S').comp f).toAlgebra
  have : IsScalarTower A B S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let θ : B ⊗[A] S →ₐ[A] S' := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A B S')
    { σ with commutes' := hσ } fun _ _ => Commute.all _ _
  have hθ_tmul : ∀ b s, θ (b ⊗ₜ[A] s) = b • σ s := fun b s => by
    rw [Algebra.smul_def]
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hid : ∀ z, hg.equiv (μ.lTensor B z) = θ z • β t := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz', add_smul]
    | tmul b s =>
      rw [hθ_tmul, smul_assoc, ← hβσ]
      exact hg.equiv_tmul b _
  have hθs : Function.Surjective θ := fun s => by
    refine Submodule.span_induction (p := fun s _ => ∃ z, θ z = s) ?_ ⟨0, map_zero _⟩ ?_ ?_
      (hspan ▸ Submodule.mem_top : s ∈ _)
    · rintro _ ⟨s, rfl⟩
      exact ⟨1 ⊗ₜ[A] s, (hθ_tmul _ _).trans (one_smul _ _)⟩
    · rintro _ _ - - ⟨z, rfl⟩ ⟨z', rfl⟩
      exact ⟨z + z', map_add _ _ _⟩
    · rintro b _ - ⟨z, rfl⟩
      refine ⟨(b ⊗ₜ[A] 1) * z, ?_⟩
      rw [map_mul, hθ_tmul, smul_mul_assoc, map_one, one_mul]
  have hker : RingHom.ker θ.toRingHom ≤ Q := fun z hz =>
    hψ _ ((hid z).trans (by rw [show θ z = 0 from hz, zero_smul]))
  let q : PrimeSpectrum S' := ⟨Q.map θ.toRingHom, Ideal.map_isPrime_of_surjective hθs hker⟩
  have hq : ∀ z, θ z ∈ q.asIdeal ↔ z ∈ Q := SetLike.ext_iff.1
    ((Ideal.comap_map_of_surjective θ.toRingHom hθs _).trans (sup_eq_left.2 hker))
  refine ⟨q, Module.mem_support_iff'.2 ⟨β t, fun r hr e => ?_⟩,
    PrimeSpectrum.ext (Ideal.ext fun s => ?_)⟩
  · obtain ⟨z, rfl⟩ := hθs r
    exact hr ((hq z).2 (hψ _ ((hid z).trans e)))
  · have h := hq (1 ⊗ₜ s)
    rw [hθ_tmul, one_smul] at h
    exact h.trans (hQp s)

end Module
