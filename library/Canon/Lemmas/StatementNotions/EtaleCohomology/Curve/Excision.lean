/-
Excision for flasque complexes of functors on algebras.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Descent
import Canon.Lemmas.StatementNotions.EtaleCohomology.EtaleProduct
import Canon.Lemmas.StatementNotions.EtaleCohomology.Products
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Excision

Let `B` be an étale neighbourhood of the zeros of `f ∈ A`: an étale algebra with `A / f = B / f`.
For a flasque functor `J` the sequence `0 → J(A) → J(B) × J(A_f) → J(B_f) → 0` is exact.

## Main results

* `EtaleCohomology.FlasqueComplex.eq_of_map_eq_of_away`: exactness at `J(A)`.
* `EtaleCohomology.FlasqueComplex.exists_map_eq_of_away`: exactness at `J(B) × J(A_f)`.
* `EtaleCohomology.FlasqueComplex.exists_map_sub_map_eq_of_away`: exactness at `J(B_f)`.
* `EtaleCohomology.FlasqueComplex.exists_d_eq_of_away`: vanishing of classes by Mayer–Vietoris.
-/

universe u

open TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology

/-- An étale neighbourhood of the zeros of `f` and the localisation at `f` cover. -/
lemma faithfullyFlat_prod_away {A B : Type u} (C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.Etale A B] {f : A} [IsLocalization.Away f C]
    (s : B →ₐ[A] A ⧸ Ideal.span {f}) : Module.FaithfullyFlat A (B × C) := by
  have : Algebra.Etale A C := .of_isLocalizationAway f
  have := etale_prod A B C
  refine .of_comap_surjective fun p ↦ ?_
  by_cases hp : f ∈ p.asIdeal
  · let g : B × C →ₐ[A] A ⧸ p.asIdeal := ((Ideal.Quotient.factorₐ A
      ((Ideal.span_singleton_le_iff_mem _).2 hp)).comp s).comp (AlgHom.fst A B C)
    refine ⟨PrimeSpectrum.comap (g : B × C →+* A ⧸ p.asIdeal) ⊥, ?_⟩
    ext a
    have h : g (algebraMap A (B × C) a) = Ideal.Quotient.mk p.asIdeal a := g.commutes a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.coe_coe, h]
    exact Ideal.Quotient.eq_zero_iff_mem
  · have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A C)) := by
      rw [PrimeSpectrum.localization_away_comap_range C f]
      exact hp
    obtain ⟨q, rfl⟩ := this
    exact ⟨PrimeSpectrum.comap (RingHom.snd B C) q, rfl⟩

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {f : A}

/-- If `B / f` is a quotient of `A`, so is `(B ⊗[A] B) / f`. -/
lemma exists_dvd_sub_tensor (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
    (t : B ⊗[A] B) : ∃ (a : A) (y : B ⊗[A] B), t = a • 1 + f • y := by
  induction t with
  | zero => exact ⟨0, 0, by simp⟩
  | add s t hs ht =>
    obtain ⟨a, x, rfl⟩ := hs
    obtain ⟨b, y, rfl⟩ := ht
    exact ⟨a + b, x + y, by simp only [add_smul, smul_add]; abel⟩
  | tmul b c =>
    obtain ⟨a, d, hd⟩ := hB b
    obtain ⟨a', d', hd'⟩ := hB c
    rw [sub_eq_iff_eq_add', ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at hd hd'
    refine ⟨a * a', d ⊗ₜ c + a • 1 ⊗ₜ d', ?_⟩
    rw [hd, add_tmul, ← smul_tmul', ← smul_tmul', hd', tmul_add, tmul_smul, tmul_smul,
      one_def]
    simp only [smul_add, smul_smul, tmul_add, tmul_smul, mul_comm]
    abel

/-- The diagonal of an étale algebra `B` over `A` is open and closed, and if `B / f` is a quotient
of `A` then `f` is invertible on the complement. -/
lemma exists_isIdempotentElem_tensor [Algebra.Etale A B]
    (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a) :
    ∃ e : B ⊗[A] B, IsIdempotentElem e ∧ (∀ b : B, e ∣ b ⊗ₜ 1 - 1 ⊗ₜ b) ∧
      IsUnit (algebraMap A (B ⊗[A] B ⧸ Ideal.span {1 - e}) f) := by
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧ KaehlerDifferential.ideal A B = B ⊗[A] B ∙ e :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg A B)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <| Subsingleton Ω[B⁄A]
  refine ⟨e, he, fun b ↦ ?_, ?_⟩
  · rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hsp, ← neg_mem_iff, neg_sub]
    exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal A b
  · obtain ⟨a, y, hy⟩ := exists_dvd_sub_tensor hB e
    have hmul : lmul' A (S := B) e = 0 := by
      have : e ∈ KaehlerDifferential.ideal A B := by
        rw [hsp]
        exact Ideal.mem_span_singleton_self e
      exact this
    rw [hy, map_add, map_smul, map_smul, map_one] at hmul
    have h : f • (y - lmul' A (S := B) y ⊗ₜ 1) = e := by
      rw [smul_sub, smul_tmul', eq_neg_of_add_eq_zero_right hmul, neg_tmul, ← smul_tmul',
        ← one_def, sub_neg_eq_add, hy, add_comm]
    refine .of_mul_eq_one (Ideal.Quotient.mk _ (y - lmul' A (S := B) y ⊗ₜ 1)) ?_
    rw [← Algebra.smul_def, ← Ideal.Quotient.mkₐ_eq_mk A, ← map_smul, h, ← sub_eq_zero,
      ← neg_eq_zero, neg_sub, ← map_one (Ideal.Quotient.mkₐ A _), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

end Algebra

section Localization

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] [Algebra A B] [Algebra B D]
  [Algebra A D] [IsScalarTower A B D] {f : A} [IsLocalization.Away (algebraMap A B f) D]

include f in
/-- Maps from the localisation are determined by their restrictions. -/
lemma algHom_ext_away {S : Type u} [CommRing S] [Algebra A S] {ψ ψ' : D →ₐ[A] S}
    (h : ∀ b, ψ (algebraMap B D b) = ψ' (algebraMap B D b)) : ψ = ψ' :=
  IsLocalization.algHom_ext (.powers (algebraMap A B f)) (AlgHom.ext h)

/-- A map extends to the localisation at `f` if `f` becomes invertible. -/
lemma exists_algHom_away {S : Type u} [CommRing S] [Algebra A S] (φ : B →ₐ[A] S)
    (hS : IsUnit (algebraMap A S f)) : ∃ ψ : D →ₐ[A] S, ∀ b, ψ (algebraMap B D b) = φ b :=
  ⟨IsLocalization.liftAlgHom (M := .powers (algebraMap A B f)) (f := φ) (by
    rintro ⟨_, n, rfl⟩
    simpa using hS.pow n), fun b ↦ by simp⟩

end Localization

namespace FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex k) (n : ℕ)

/-- Values at an algebra that is the product of two others. -/
lemma bijective_map_prod {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (p : T →ₐ[k] R) (q : T →ₐ[k] S)
    (h : Function.Bijective (p.prod q)) :
    Function.Bijective fun x : J.obj n T ↦ (J.map n p x, J.map n q x) := by
  let e : T ≃ₐ[k] R × S := .ofBijective (p.prod q) h
  have hp : p = (AlgHom.fst k R S).comp (e : T →ₐ[k] R × S) := rfl
  have hq : q = (AlgHom.snd k R S).comp (e : T →ₐ[k] R × S) := rfl
  convert ((J.isFlasque n).bijective_prod R S).comp (J.bijective_map_algEquiv n e) using 2 with x
  simp only [Function.comp_apply, hp, hq, map_comp]
  rfl

section Idempotent

variable {S : Type u} [CommRing S] [Algebra k S] {e : S} (he : IsIdempotentElem e)

include he

/-- Values at an algebra with an idempotent. -/
lemma bijective_map_idempotent : Function.Bijective fun x : J.obj n S ↦
    (J.map n (Ideal.Quotient.mkₐ k (Ideal.span {e})) x,
      J.map n (Ideal.Quotient.mkₐ k (Ideal.span {1 - e})) x) :=
  J.bijective_map_prod n _ _
    (AlgEquiv.prodQuotientOfIsIdempotentElem k he he.one_sub (by simp) (by simp [he])).bijective

end Idempotent

section Excision

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] [Algebra k A] [Algebra k B]
  [Algebra k D] [Algebra A B] [IsScalarTower k A B] [Algebra B D] [Algebra A D]
  [IsScalarTower A B D] [IsScalarTower k A D] {f : A} [IsLocalization.Away (algebraMap A B f) D]
  [Algebra.Etale A B]

include f in
/-- The difference of the two pull-backs of a section over the localisation extends by zero over the
diagonal. -/
lemma exists_map_tensor_eq (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
    (u : J.obj n D) : ∃ y : J.obj n (B ⊗[A] B), ∀ (S : Type u) [CommRing S] [Algebra k S]
      [Algebra A S] [IsScalarTower k A S] (g : B ⊗[A] B →ₐ[A] S) (ψ₁ ψ₂ : D →ₐ[A] S),
      (∀ b, ψ₁ (algebraMap B D b) = g (b ⊗ₜ 1)) → (∀ b, ψ₂ (algebraMap B D b) = g (1 ⊗ₜ b)) →
      J.map n (g.restrictScalars k) y =
        J.map n (ψ₂.restrictScalars k) u - J.map n (ψ₁.restrictScalars k) u := by
  obtain ⟨e, he, hdiag, hR⟩ := exists_isIdempotentElem_tensor hB
  let R := (B ⊗[A] B) ⧸ Ideal.span {1 - e}
  let π : B ⊗[A] B →ₐ[A] R := Ideal.Quotient.mkₐ A _
  obtain ⟨r₁, hr₁⟩ := exists_algHom_away (D := D) (π.comp includeLeft) hR
  obtain ⟨r₂, hr₂⟩ := exists_algHom_away (D := D) (π.comp includeRight) hR
  obtain ⟨y, hy⟩ := (J.bijective_map_idempotent n he).2
    (0, J.map n (r₂.restrictScalars k) u - J.map n (r₁.restrictScalars k) u)
  have hy₁ : J.map n (Ideal.Quotient.mkₐ k (Ideal.span {e})) y = 0 := congr_arg Prod.fst hy
  have hy₂ : J.map n (Ideal.Quotient.mkₐ k (Ideal.span {1 - e})) y =
    J.map n (r₂.restrictScalars k) u - J.map n (r₁.restrictScalars k) u := congr_arg Prod.snd hy
  refine ⟨y, fun S _ _ _ _ g ψ₁ ψ₂ h₁ h₂ ↦ ?_⟩
  refine (J.bijective_map_idempotent n (he.map g)).1 (Prod.ext ?_ ?_)
  · let g' := Ideal.quotientMapₐ (Ideal.span {g e}) (g.restrictScalars k)
      (I := Ideal.span {e}) (by simp [Ideal.span_le])
    have h : (Ideal.Quotient.mkₐ A (Ideal.span {g e})).comp ψ₂ =
        (Ideal.Quotient.mkₐ A (Ideal.span {g e})).comp ψ₁ := algHom_ext_away (f := f) fun b ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h₁, h₂]
      refine (Ideal.Quotient.eq.2 ?_).symm
      rw [← map_sub, Ideal.mem_span_singleton]
      exact map_dvd g (hdiag b)
    have hg : (Ideal.Quotient.mkₐ k (Ideal.span {g e})).comp (g.restrictScalars k) =
        g'.comp (Ideal.Quotient.mkₐ k (Ideal.span {e})) := rfl
    have h' := congr_arg (AlgHom.restrictScalars k) h
    simp only [map_sub, ← map_comp]
    rw [hg, map_comp, hy₁, map_zero, eq_comm, sub_eq_zero]
    exact congr_arg (fun φ ↦ J.map n φ u) h'
  · have hle : Ideal.span {1 - e} ≤ (Ideal.span {1 - g e}).comap g := by
      simp [Ideal.span_le]
    let g' := Ideal.quotientMapₐ (Ideal.span {1 - g e}) g hle
    have h (i : B →ₐ[A] B ⊗[A] B) (r : D →ₐ[A] R) (hr : ∀ b, r (algebraMap B D b) = π (i b))
        (ψ : D →ₐ[A] S) (hψ : ∀ b, ψ (algebraMap B D b) = g (i b)) :
        (Ideal.Quotient.mkₐ A (Ideal.span {1 - g e})).comp ψ = g'.comp r :=
      algHom_ext_away (f := f) fun b ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hr, hψ]
        rfl
    have e₁ := congr_arg (AlgHom.restrictScalars k)
      (h includeLeft r₁ hr₁ ψ₁ h₁)
    have e₂ := congr_arg (AlgHom.restrictScalars k)
      (h includeRight r₂ hr₂ ψ₂ h₂)
    have hg : (Ideal.Quotient.mkₐ k (Ideal.span {1 - g e})).comp (g.restrictScalars k) =
        (g'.restrictScalars k).comp (Ideal.Quotient.mkₐ k (Ideal.span {1 - e})) := rfl
    simp only [map_sub, ← map_comp]
    rw [hg, map_comp, hy₂, map_sub, ← map_comp, ← map_comp]
    exact congr_arg₂ (· - ·) (congr_arg (fun φ ↦ J.map n φ u) e₂.symm)
      (congr_arg (fun φ ↦ J.map n φ u) e₁.symm)

end Excision

/-- The retraction of a cover by two algebras. -/
lemma exists_retraction_prod (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
    [Algebra A B] [Algebra A C] [Algebra.Etale A B] [Algebra.Etale A C]
    [Module.FaithfullyFlat A (B × C)] :
    ∃ κ : ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S],
        J.obj n (S ⊗[A] B) × J.obj n (S ⊗[A] C) →+ J.obj n S,
      (∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
        (x : J.obj n S), κ S (J.map n (includeLeft (S := k)) x,
          J.map n (includeLeft (S := k)) x) = x) ∧
      ∀ (S S' : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
        [CommRing S'] [Algebra k S'] [Algebra A S'] [IsScalarTower k A S'] (g : S →ₐ[A] S')
        (x : J.obj n (S ⊗[A] B)) (y : J.obj n (S ⊗[A] C)),
        J.map n (g.restrictScalars k) (κ S (x, y)) = κ S'
          (J.map n ((Algebra.TensorProduct.map g (AlgHom.id A B)).restrictScalars k) x,
          J.map n ((Algebra.TensorProduct.map g (AlgHom.id A C)).restrictScalars k) y) := by
  have := etale_prod A B C
  obtain ⟨ρ, hρ, hρ'⟩ := (J.isFlasque n).exists_retraction A (B × C)
  let p (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] :
      S ⊗[A] (B × C) →ₐ[k] S ⊗[A] B :=
    (Algebra.TensorProduct.map (AlgHom.id A S) (AlgHom.fst A B C)).restrictScalars k
  let q (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] :
      S ⊗[A] (B × C) →ₐ[k] S ⊗[A] C :=
    (Algebra.TensorProduct.map (AlgHom.id A S) (AlgHom.snd A B C)).restrictScalars k
  have hpq (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] :
      Function.Bijective ((J.map n (p S)).prod (J.map n (q S))) := by
    refine J.bijective_map_prod n (p S) (q S) ?_
    convert (Algebra.TensorProduct.prodRight A S S B C).bijective using 1
    funext t
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | tmul s b => rfl
  let e (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] :=
    AddEquiv.ofBijective _ (hpq S)
  refine ⟨fun S _ _ _ _ ↦ (ρ S).comp (e S).symm.toAddMonoidHom, fun S _ _ _ _ x ↦ ?_,
    fun S S' _ _ _ _ _ _ _ _ g x y ↦ ?_⟩
  · have : (e S).symm (J.map n (includeLeft (S := k)) x,
        J.map n (includeLeft (S := k)) x) =
          J.map n (includeLeft (S := k)) x := by
      rw [AddEquiv.symm_apply_eq]
      exact Prod.ext (J.map_comp n (p S) includeLeft x)
        (J.map_comp n (q S) includeLeft x)
    exact (congr_arg (ρ S) this).trans (hρ S x)
  · have : J.map n ((Algebra.TensorProduct.map g (AlgHom.id A (B × C))).restrictScalars k)
        ((e S).symm (x, y)) = (e S').symm
          (J.map n ((Algebra.TensorProduct.map g (AlgHom.id A B)).restrictScalars k) x,
          J.map n ((Algebra.TensorProduct.map g (AlgHom.id A C)).restrictScalars k) y) := by
      obtain ⟨z, hz⟩ := (e S).surjective (x, y)
      obtain ⟨rfl, rfl⟩ : J.map n (p S) z = x ∧ J.map n (q S) z = y := Prod.ext_iff.1 hz
      rw [AddEquiv.eq_symm_apply, ← hz, AddEquiv.symm_apply_apply]
      have h₁ : (p S').comp
          ((Algebra.TensorProduct.map g (AlgHom.id A (B × C))).restrictScalars k) =
          ((Algebra.TensorProduct.map g (AlgHom.id A B)).restrictScalars k).comp (p S) :=
        AlgHom.ext fun t ↦ by
          induction t with
          | zero => simp only [map_zero]
          | add s t hs ht => rw [map_add, map_add, hs, ht]
          | tmul s b => rfl
      have h₂ : (q S').comp
          ((Algebra.TensorProduct.map g (AlgHom.id A (B × C))).restrictScalars k) =
          ((Algebra.TensorProduct.map g (AlgHom.id A C)).restrictScalars k).comp (q S) :=
        AlgHom.ext fun t ↦ by
          induction t with
          | zero => simp only [map_zero]
          | add s t hs ht => rw [map_add, map_add, hs, ht]
          | tmul s b => rfl
      refine Prod.ext ?_ ?_
      · exact (J.map_comp n _ _ z).symm.trans
          ((congr_arg (fun φ ↦ J.map n φ z) h₁).trans (J.map_comp n _ _ z))
      · exact (J.map_comp n _ _ z).symm.trans
          ((congr_arg (fun φ ↦ J.map n φ z) h₂).trans (J.map_comp n _ _ z))
    exact (hρ' S S' g _).trans (congr_arg (ρ S') this)

section Square

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra k A]
  [Algebra k B] [Algebra k C] [Algebra k D] [Algebra A B] [IsScalarTower k A B] [Algebra A C]
  [IsScalarTower k A C] [Algebra B D] [IsScalarTower k B D] [Algebra A D] [IsScalarTower k A D]
  [IsScalarTower A B D] {f : A} [IsLocalization.Away f C]
  [IsLocalization.Away (algebraMap A B f) D] [Algebra.Etale A B]

/-- A section over the localisation of an étale neighbourhood of the zeros of `f` is the difference
of a section over the localisation of the base and a section over the neighbourhood. -/
theorem exists_map_sub_map_eq_of_away
    (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
    (s : B →ₐ[A] A ⧸ Ideal.span {f}) (α : C →ₐ[A] D) (u : J.obj n D) :
    ∃ (c : J.obj n C) (b : J.obj n B), J.map n (α.restrictScalars k) c -
      J.map n (IsScalarTower.toAlgHom k B D) b = u := by
  have := faithfullyFlat_prod_away C s
  have : Algebra.Etale A C := .of_isLocalizationAway f
  obtain ⟨κ, hκ, hκ'⟩ := J.exists_retraction_prod n A B C
  obtain ⟨y, hy⟩ := J.exists_map_tensor_eq n hB u
  have hf {S : Type u} [CommRing S] [Algebra A S] (φ : C →ₐ[A] S) : IsUnit (algebraMap A S f) :=
    φ.commutes f ▸ (IsLocalization.Away.algebraMap_isUnit f).map φ
  obtain ⟨r, hr⟩ := exists_algHom_away (D := D)
    (includeRight : B →ₐ[A] C ⊗[A] B) (hf includeLeft)
  obtain ⟨t, ht⟩ := exists_algHom_away (D := D)
    (includeLeft : B →ₐ[A] B ⊗[A] C) (hf includeRight)
  refine ⟨κ C (J.map n (r.restrictScalars k) u, 0), κ B (y, - J.map n (t.restrictScalars k) u), ?_⟩
  have h₁ := hκ' C D α (J.map n (r.restrictScalars k) u) 0
  have h₂ := hκ' B D (IsScalarTower.toAlgHom A B D) y (- J.map n (t.restrictScalars k) u)
  let ψ := (Algebra.TensorProduct.map α (AlgHom.id A B)).comp r
  have h₃ := hy (D ⊗[A] B)
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B D) (AlgHom.id A B)) includeLeft ψ
    (fun b ↦ by simp) (fun b ↦ by simp [ψ, hr])
  have h₄ : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B D) (AlgHom.id A C)).comp t =
      includeLeft :=
    algHom_ext_away (B := B) (f := f) fun b ↦ by simp [ht]
  have h₅ : J.map n ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B D)
      (AlgHom.id A C)).restrictScalars k) (J.map n (t.restrictScalars k) u) =
      J.map n (includeLeft (S := k)) u := by
    rw [← map_comp]
    exact congr_arg (fun φ ↦ J.map n φ u) (congr_arg (AlgHom.restrictScalars k) h₄)
  refine (congr_arg₂ (· - ·) h₁ h₂).trans ?_
  rw [← map_comp, map_zero, map_neg, h₃, h₅]
  refine (map_sub (κ D) _ _).symm.trans ((congr_arg (κ D) ?_).trans (hκ D u))
  exact Prod.ext (sub_sub_cancel _ _) ((sub_neg_eq_add _ _).trans (zero_add _))

include f in
omit [Algebra.Etale A B] in
/-- A section over an étale neighbourhood of the zeros of `f` that comes from the base where `f` is
invertible has the same pull-backs as that section. -/
lemma map_eq_map_of_away (α : C →ₐ[A] D) {b : J.obj n B} {c : J.obj n C}
    (h : J.map n (IsScalarTower.toAlgHom k B D) b = J.map n (α.restrictScalars k) c)
    {S : Type u} [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] (φ : B →ₐ[A] S)
    (γ : C →ₐ[A] S) :
    J.map n (φ.restrictScalars k) b = J.map n (γ.restrictScalars k) c := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_away (D := D) φ
    (γ.commutes f ▸ (IsLocalization.Away.algebraMap_isUnit f).map γ)
  have h₁ : φ.restrictScalars k = (ψ.restrictScalars k).comp (IsScalarTower.toAlgHom k B D) :=
    AlgHom.ext fun b ↦ (hψ b).symm
  have h₂ : ψ.comp α = γ := (IsLocalization.algHom_subsingleton (.powers f)).elim _ _
  rw [h₁, map_comp, h, ← map_comp, ← h₂]
  rfl

/-- Gluing over an étale neighbourhood of the zeros of `f` and the localisation. -/
theorem exists_map_eq_of_away (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
    (s : B →ₐ[A] A ⧸ Ideal.span {f}) (α : C →ₐ[A] D) {b : J.obj n B} {c : J.obj n C}
    (h : J.map n (IsScalarTower.toAlgHom k B D) b = J.map n (α.restrictScalars k) c) :
    ∃ a : J.obj n A, J.map n (IsScalarTower.toAlgHom k A B) a = b ∧
      J.map n (IsScalarTower.toAlgHom k A C) a = c := by
  have := faithfullyFlat_prod_away C s
  have : Algebra.Etale A C := .of_isLocalizationAway f
  obtain ⟨κ, hκ, hκ'⟩ := J.exists_retraction_prod n A B C
  have hBB : J.map n ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) b =
      J.map n (includeLeft (S := k)) b := by
    obtain ⟨e, he, hdiag, hR⟩ := exists_isIdempotentElem_tensor hB
    let γ : C →ₐ[A] B ⊗[A] B ⧸ Ideal.span {1 - e} := IsLocalization.liftAlgHom (M := .powers f)
      (f := Algebra.ofId A _) (by
        rintro ⟨_, m, rfl⟩
        simpa [Algebra.ofId_apply] using hR.pow m)
    have h₁ : (Ideal.Quotient.mkₐ k (Ideal.span {e})).comp
        ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) =
        (Ideal.Quotient.mkₐ k (Ideal.span {e})).comp includeLeft :=
      AlgHom.ext fun b ↦ (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hdiag b))).symm
    refine (J.bijective_map_idempotent n he).1 (Prod.ext ?_ ?_)
    · simp only [← map_comp, h₁]
    · simp only [← map_comp]
      exact (J.map_eq_map_of_away (f := f) n α h
        ((Ideal.Quotient.mkₐ A _).comp includeRight) γ).trans
        (J.map_eq_map_of_away (f := f) n α h
          ((Ideal.Quotient.mkₐ A _).comp includeLeft) γ).symm
  have hr (S T : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] [CommRing T]
      [Algebra k T] [Algebra A T] [IsScalarTower k A T] :
      ((Algebra.TensorProduct.map (Algebra.ofId A S) (AlgHom.id A T)).restrictScalars k).comp
        ((includeRight : T →ₐ[A] A ⊗[A] T).restrictScalars k) =
      (includeRight : T →ₐ[A] S ⊗[A] T).restrictScalars k :=
    AlgHom.ext fun t ↦ by simp
  have hS (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] :
      J.map n ((Algebra.ofId A S).restrictScalars k) (κ A
        (J.map n ((includeRight : B →ₐ[A] A ⊗[A] B).restrictScalars k) b,
        J.map n ((includeRight : C →ₐ[A] A ⊗[A] C).restrictScalars k) c)) =
      κ S (J.map n ((includeRight : B →ₐ[A] S ⊗[A] B).restrictScalars k) b,
        J.map n ((includeRight : C →ₐ[A] S ⊗[A] C).restrictScalars k) c) := by
    rw [hκ', ← map_comp, ← map_comp, hr, hr]
  refine ⟨_, (hS B).trans ?_, (hS C).trans ?_⟩
  · have h₁ := J.map_eq_map_of_away (f := f) n α h
      (includeLeft : B →ₐ[A] B ⊗[A] C)
      (includeRight : C →ₐ[A] B ⊗[A] C)
    exact (congr_arg (κ B) (Prod.ext hBB h₁.symm)).trans (hκ B b)
  · have h₁ := J.map_eq_map_of_away (f := f) n α h
      (includeRight : B →ₐ[A] C ⊗[A] B)
      (includeLeft : C →ₐ[A] C ⊗[A] B)
    have h₂ : (includeRight : C →ₐ[A] C ⊗[A] C) =
        includeLeft :=
      (IsLocalization.algHom_subsingleton (.powers f)).elim _ _
    have h₃ := congr_arg (fun φ : C →ₐ[A] C ⊗[A] C ↦ J.map n (φ.restrictScalars k) c) h₂
    exact (congr_arg (κ C) (Prod.ext h₁ h₃)).trans (hκ C c)

/-- A section is determined over an étale neighbourhood of the zeros of `f` and the localisation. -/
theorem eq_of_map_eq_of_away (s : B →ₐ[A] A ⧸ Ideal.span {f}) {a a' : J.obj n A}
    (hb : J.map n (IsScalarTower.toAlgHom k A B) a = J.map n (IsScalarTower.toAlgHom k A B) a')
    (hc : J.map n (IsScalarTower.toAlgHom k A C) a = J.map n (IsScalarTower.toAlgHom k A C) a') :
    a = a' := by
  have := faithfullyFlat_prod_away C s
  have : Algebra.Etale A C := .of_isLocalizationAway f
  have := etale_prod A B C
  refine J.map_algebraMap_injective n (S := B × C)
    (((J.isFlasque n).bijective_prod B C).1 (Prod.ext ?_ ?_))
  · have h (x : J.obj n A) := J.map_comp n (AlgHom.fst k B C) (IsScalarTower.toAlgHom k A (B × C)) x
    exact (h a).symm.trans (hb.trans (h a'))
  · have h (x : J.obj n A) := J.map_comp n (AlgHom.snd k B C) (IsScalarTower.toAlgHom k A (B × C)) x
    exact (h a).symm.trans (hc.trans (h a'))

/-- Mayer–Vietoris: a class that vanishes over an étale neighbourhood of the zeros of `f` and over
the localisation vanishes if the difference of the reasons is a boundary. -/
theorem exists_d_eq_of_away (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
    (s : B →ₐ[A] A ⧸ Ideal.span {f}) (α : C →ₐ[A] D) {x : J.obj (n + 2) A} {b : J.obj (n + 1) B}
    {c : J.obj (n + 1) C} (hb : J.d (n + 1) B b = J.map (n + 2) (IsScalarTower.toAlgHom k A B) x)
    (hc : J.d (n + 1) C c = J.map (n + 2) (IsScalarTower.toAlgHom k A C) x) {u : J.obj n D}
    (hu : J.d n D u = J.map (n + 1) (α.restrictScalars k) c -
      J.map (n + 1) (IsScalarTower.toAlgHom k B D) b) : ∃ a, J.d (n + 1) A a = x := by
  obtain ⟨c', b', rfl⟩ := J.exists_map_sub_map_eq_of_away n hB s α u
  obtain ⟨a, hab, hac⟩ := J.exists_map_eq_of_away (n + 1) hB s α (b := b - J.d n B b')
    (c := c - J.d n C c') (by
      rw [map_sub, J.d_map, J.d_map, ← sub_eq_zero] at hu
      rw [map_sub, map_sub, ← sub_eq_zero, ← hu]
      abel)
  refine ⟨a, J.eq_of_map_eq_of_away (n + 2) (C := C) s ?_ ?_⟩
  · rw [← J.d_map, hab, map_sub, J.d_d, sub_zero, hb]
  · rw [← J.d_map, hac, map_sub, J.d_d, sub_zero, hc]

end Square

end FlasqueComplex

end StatementNotions.EtaleCohomology
