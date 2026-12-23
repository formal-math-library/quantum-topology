import Canon.Models.AdditiveGroupFunctor
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.RingHom

universe u

open CategoryTheory Opposite TensorProduct

namespace AdditiveGroupSheaf

open AdditiveGroupFunctor

section Covers

variable {A : Type u} [CommRing A] {n : ℕ} (B : Fin n → Type u) [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)]

/-- A finite family of flat `A`-algebras `Bᵢ`, jointly surjective on prime spectra, has a
faithfully flat product `∏ Bᵢ`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10 (a quotient stack, whose points are torsors that are fpqc sheaves).
-/
theorem faithfullyFlat_pi [∀ i, Module.Flat A (B i)]
    (hsurj : ∀ p : PrimeSpectrum A, ∃ (i : Fin n) (q : PrimeSpectrum (B i)),
      PrimeSpectrum.comap (algebraMap A (B i)) q = p) :
    Module.FaithfullyFlat A (∀ i, B i) := by
  have : Module.Flat A (∀ i, B i) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := A)).symm
  refine Module.FaithfullyFlat.of_comap_surjective ?_
  intro p
  obtain ⟨i, q, hq⟩ := hsurj p
  refine ⟨⟨q.asIdeal.comap (Pi.evalRingHom B i), inferInstance⟩, ?_⟩
  rw [← hq]
  rfl

/-- Joint surjectivity on prime spectra survives base change: if the flat `A`-algebras `Bᵢ` are
jointly surjective on spectra, so are the `C`-algebras `C ⊗_A Bᵢ`, for every `A`-algebra `C`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem exists_comap_baseChange (C : Type u) [CommRing C] [Algebra A C]
    [∀ i, Module.Flat A (B i)]
    (hsurj : ∀ p : PrimeSpectrum A, ∃ (i : Fin n) (q : PrimeSpectrum (B i)),
      PrimeSpectrum.comap (algebraMap A (B i)) q = p) (P : PrimeSpectrum C) :
    ∃ (i : Fin n) (q : PrimeSpectrum (C ⊗[A] B i)),
      PrimeSpectrum.comap (algebraMap C (C ⊗[A] B i)) q = P := by
  have := faithfullyFlat_pi B hsurj
  obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := C) (B := C ⊗[A] (∀ i, B i)) P
  let e : C ⊗[A] (∀ i, B i) ≃ₐ[C] ∀ i, C ⊗[A] B i := Algebra.TensorProduct.piRight A C C B
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    (PrimeSpectrum.comap e.symm.toAlgHom.toRingHom Q)
  refine ⟨i, q, ?_⟩
  have h1 : algebraMap C (C ⊗[A] B i) =
      ((Pi.evalRingHom (fun i => C ⊗[A] B i) i).comp e.toAlgHom.toRingHom).comp
        (algebraMap C (C ⊗[A] (∀ i, B i))) := by
    ext c
    simp [e, Algebra.TensorProduct.algebraMap_apply]
  rw [h1, PrimeSpectrum.comap_comp, PrimeSpectrum.comap_comp, Function.comp_apply,
    Function.comp_apply, hq, ← hQ]
  congr 1
  rw [← Function.comp_apply (f := PrimeSpectrum.comap _), ← PrimeSpectrum.comap_comp]
  convert congrFun (PrimeSpectrum.comap_id (R := C ⊗[A] (∀ i, B i))) Q using 2
  exact RingHom.ext fun x => e.symm_apply_apply x

end Covers

section Pushout

variable {k : Type u} [CommRing k]

/-- For a `k`-algebra map `g : A → C`, the scalar actions of `A` (through `g`) and of `k` on `C`
commute; this makes `C ⊗_A B` a `k`-algebra.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem smulCommClass_of {A C : CommAlgCat.{u} k} (g : A ⟶ C) :
    letI := g.hom.toRingHom.toAlgebra
    SMulCommClass A k C := by
  let _ := g.hom.toRingHom.toAlgebra
  exact ⟨fun a r c => by
    simp only [Algebra.smul_def]
    ring⟩

/-- The pushout `C ⊗_A B` of two `k`-algebra maps `g : A → C` and `f : A → B`, as a `k`-algebra
(in affine schemes: the fibre product `Spec C ×_{Spec A} Spec B`).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
noncomputable def pushout {A B C : CommAlgCat.{u} k} (g : A ⟶ C) (f : A ⟶ B) :
    CommAlgCat.{u} k :=
  letI := g.hom.toRingHom.toAlgebra
  letI := f.hom.toRingHom.toAlgebra
  letI := smulCommClass_of g
  CommAlgCat.of k (C ⊗[A] B)

/-- The first map `C → C ⊗_A B`, `c ↦ c ⊗ 1`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
noncomputable def pushoutInl {A B C : CommAlgCat.{u} k} (g : A ⟶ C) (f : A ⟶ B) :
    C ⟶ pushout g f :=
  letI := g.hom.toRingHom.toAlgebra
  letI := f.hom.toRingHom.toAlgebra
  letI := smulCommClass_of g
  CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := A) (S := k) (A := C) (B := B))

/-- The second map `B → C ⊗_A B`, `b ↦ 1 ⊗ b`; it is `k`-linear since `g` and `f` are.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
noncomputable def pushoutInr {A B C : CommAlgCat.{u} k} (g : A ⟶ C) (f : A ⟶ B) :
    B ⟶ pushout g f :=
  letI := g.hom.toRingHom.toAlgebra
  letI := f.hom.toRingHom.toAlgebra
  letI := smulCommClass_of g
  CommAlgCat.ofHom
    { toRingHom := (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B)).toRingHom
      commutes' := fun r => by
        show (1 : C) ⊗ₜ[A] algebraMap k B r = algebraMap k C r ⊗ₜ[A] (1 : B)
        rw [← f.hom.commutes r, ← g.hom.commutes r]
        show (1 : C) ⊗ₜ[A] algebraMap A B (algebraMap k A r) =
          algebraMap A C (algebraMap k A r) ⊗ₜ[A] (1 : B)
        generalize algebraMap k A r = a
        rw [Algebra.algebraMap_eq_smul_one (A := B) a, Algebra.algebraMap_eq_smul_one (A := C) a,
          TensorProduct.smul_tmul] }

/-- The pushout square commutes: `g ≫ inl = f ≫ inr`, i.e. `g a ⊗ 1 = 1 ⊗ f a` in `C ⊗_A B`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem pushout_condition {A B C : CommAlgCat.{u} k} (g : A ⟶ C) (f : A ⟶ B) :
    g ≫ pushoutInl g f = f ≫ pushoutInr g f := by
  let _ := g.hom.toRingHom.toAlgebra
  let _ := f.hom.toRingHom.toAlgebra
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
  show algebraMap A C a ⊗ₜ[A] (1 : B) = (1 : C) ⊗ₜ[A] algebraMap A B a
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- The base change of an fpqc covering family: if the arrows `A → Tᵢ` form a finite flat family,
jointly surjective on spectra, then for every `g : A → C` the arrows `C → C ⊗_A Tᵢ` form a
covering presieve of `Spec C` in `CommAlgCat.fpqcPrecoverage`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem ofArrows_pushoutInl_mem {A C : CommAlgCat.{u} k} (g : A ⟶ C) {n : ℕ}
    {T : Fin n → (CommAlgCat.{u} k)ᵒᵖ} (f : ∀ i, T i ⟶ op A)
    (hflat : ∀ i, (f i).unop.hom.toRingHom.Flat)
    (hsurj : ∀ p : PrimeSpectrum A, ∃ (i : Fin n) (q : PrimeSpectrum (T i).unop),
      PrimeSpectrum.comap (f i).unop.hom.toRingHom q = p) :
    Presieve.ofArrows (fun i => op (pushout g (f i).unop))
      (fun i => (pushoutInl g (f i).unop).op) ∈
      (CommAlgCat.fpqcPrecoverage k).coverings (op C) := by
  let _ := g.hom.toRingHom.toAlgebra
  let _ : ∀ i, Algebra A (T i).unop := fun i => (f i).unop.hom.toRingHom.toAlgebra
  have hB : ∀ i, Module.Flat A (T i).unop := fun i => hflat i
  refine ⟨?_, n, _, _, fun i => Presieve.ofArrows.mk i, fun P => ?_⟩
  · rintro W φ ⟨i⟩
    show (algebraMap C (C ⊗[A] (T i).unop)).Flat
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  · exact exists_comap_baseChange (fun i => (T i).unop) C hsurj P

end Pushout

/-- `𝔾_a` is a sheaf for every sieve on `Spec A` that contains an fpqc covering family: the values
`bᵢ` on the family descend to one `t ∈ A` (`bᵢ ⊗ 1 = 1 ⊗ bⱼ` in `Bᵢ ⊗_A Bⱼ`, faithfully flat
descent), and `t` restricts to the given value along every arrow of the sieve.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem isSheafFor_Ga_of_le (k : CommRingCat.{u}) {A : CommAlgCat.{u} k} (S : Sieve (op A))
    {R : Presieve (op A)} (hR : R ∈ (CommAlgCat.fpqcPrecoverage k).coverings (op A))
    (hRS : R ≤ S.arrows) :
    Presieve.IsSheafFor (unopUnop _ ⋙ Ga k ⋙ forget GrpCat) S.arrows := by
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨fun x t₁ t₂ h₁ h₂ => ?_, fun x hx => ?_⟩
  · have key : Multiplicative.toAdd t₁ = Multiplicative.toAdd t₂ :=
      eq_of_mem_fpqcPrecoverage hR fun Y f hf =>
        congrArg Multiplicative.toAdd ((h₁ f (hRS _ _ hf)).trans (h₂ f (hRS _ _ hf)).symm)
    exact key
  · obtain ⟨hflat, n, Y, f, hf, hsurj⟩ := hR
    let _ : ∀ i, Algebra A (Y i).unop := fun i => (f i).unop.hom.toRingHom.toAlgebra
    have _ : ∀ i, Module.Flat A (Y i).unop := fun i => hflat (f i) (hf i)
    have _ := faithfullyFlat_pi (fun i => (Y i).unop) hsurj
    let b : ∀ i, (Y i).unop := fun i => Multiplicative.toAdd (x (f i) (hRS _ _ (hf i)))
    obtain ⟨t, ht⟩ := exists_algebraMap_eq (S := A) (fun i => (Y i).unop) b (fun i j => by
      have hc : (pushoutInl (f i).unop (f j).unop).op ≫ f i =
          (pushoutInr (f i).unop (f j).unop).op ≫ f j :=
        Quiver.Hom.unop_inj (pushout_condition (f i).unop (f j).unop)
      exact congrArg Multiplicative.toAdd (hx _ _ (hRS _ _ (hf i)) (hRS _ _ (hf j)) hc))
    refine ⟨Multiplicative.ofAdd t, fun Z g hg => ?_⟩
    refine congrArg Multiplicative.ofAdd (eq_of_mem_fpqcPrecoverage
      (ofArrows_pushoutInl_mem g.unop f (fun i => hflat _ (hf i)) hsurj) ?_)
    rintro _ _ ⟨i⟩
    have hc : (pushoutInl g.unop (f i).unop).op ≫ g =
        (pushoutInr g.unop (f i).unop).op ≫ f i :=
      Quiver.Hom.unop_inj (pushout_condition g.unop (f i).unop)
    have h2 := congrArg Multiplicative.toAdd (hx _ _ hg (hRS _ _ (hf i)) hc)
    have h3 : (f i).unop.hom t = b i := congrFun ht i
    have h4 := congrArg (fun φ => φ.hom t) (pushout_condition g.unop (f i).unop)
    exact h4.trans ((congrArg (pushoutInr g.unop (f i).unop).hom h3).trans h2.symm)

/-- The additive group `𝔾_a` over any `k`, as a functor to sets, is an fpqc sheaf
(`CommAlgCat.IsFpqcSheaf`): both halves of the sheaf condition, for every covering sieve of the
fpqc topology `CommAlgCat.fpqcTopology`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10 (an algebraic group `G`; its trivial torsor is a point of the quotient stack).
-/
theorem isFpqcSheaf_Ga (k : CommRingCat.{u}) :
    CommAlgCat.IsFpqcSheaf (Ga k ⋙ forget GrpCat) := by
  rw [CommAlgCat.IsFpqcSheaf, isSheaf_iff_isSheaf_of_type, CommAlgCat.fpqcTopology,
    Precoverage.isSheaf_toGrothendieck_iff]
  intro X Y f R hR
  obtain ⟨hflat, n, Z, g, hg, hsurj⟩ := hR
  refine isSheafFor_Ga_of_le k (A := Y.unop) _
    (ofArrows_pushoutInl_mem f.unop g (fun i => hflat _ (hg i)) hsurj) ?_
  rintro _ _ ⟨i⟩
  exact ⟨_, (pushoutInr f.unop (g i).unop).op, g i, hg i,
    (Quiver.Hom.unop_inj (pushout_condition f.unop (g i).unop)).symm⟩

end AdditiveGroupSheaf
