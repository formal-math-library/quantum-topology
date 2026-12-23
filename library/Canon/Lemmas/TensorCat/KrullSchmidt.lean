/-
The Krull–Schmidt theorem for objects of finite length in an abelian category.
-/
import Canon.Lemmas.TensorCat.JordanHolder
import Canon.Lemmas.TensorCat.SimpleBicone
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The Krull–Schmidt theorem for abelian categories

An object of finite length of an abelian category is a finite direct sum of indecomposable
objects, and the summands are unique up to order and isomorphism. Finite length is taken in
the form of `TensorCat.CompositionValue` with the constant weight `1`, and direct sums as
bilimit bicones over families indexed by `Fin n`; everything is in Mathlib's terms.

## Main results

* `TensorCat.exists_pow_eq_comp_retraction`, Fitting's lemma: for an endomorphism `f` of an
  object of finite length, the image of some positive power of `f` is a direct summand.
* `TensorCat.isIso_or_isNilpotent_of_indecomposable`: an endomorphism of an indecomposable
  object of finite length is an isomorphism or nilpotent.
* `TensorCat.isIso_or_isIso_of_isIso_add`, `TensorCat.exists_isIso_of_isIso_sum`: the
  endomorphism ring of such an object is local.
* `TensorCat.nonempty_iso_of_isIso_component`: cancellation of a common direct summand.
* `TensorCat.exists_bicone_indecomposable_of_length`: existence of a decomposition into
  indecomposable objects.
* `TensorCat.exists_equiv_of_bicone_indecomposable`,
  `TensorCat.exists_equiv_of_bicone_indecomposable_of_length`: its uniqueness.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

omit [Preadditive C] in
/-- Powers of an endomorphism compose: `f ^ (a + b) = f ^ a ≫ f ^ b`. -/
theorem end_pow_add_comp {X : C} (f : End X) (a b : ℕ) :
    (f ^ (a + b) : End X) = (f ^ a : End X) ≫ (f ^ b : End X) := by
  rw [add_comm, pow_add]
  rfl

/-- **Cancellation.** Let an object `X` be a direct sum of `A` and `A'` and also of `B` and
`B'`, both given by inclusions and projections. If the component `A ⟶ B` of the identity of
`X` is an isomorphism, then `A'` and `B'` are isomorphic. -/
theorem nonempty_iso_of_isIso_component {X A A' B B' : C}
    (iA : A ⟶ X) (pA : X ⟶ A) (iA' : A' ⟶ X) (pA' : X ⟶ A')
    (iB : B ⟶ X) (pB : X ⟶ B) (iB' : B' ⟶ X) (pB' : X ⟶ B')
    (hA' : iA' ≫ pA' = 𝟙 A') (hAA' : iA ≫ pA' = 0) (totA : pA ≫ iA + pA' ≫ iA' = 𝟙 X)
    (hB' : iB' ≫ pB' = 𝟙 B') (hB'B : iB' ≫ pB = 0) (totB : pB ≫ iB + pB' ≫ iB' = 𝟙 X)
    (hu : IsIso (iA ≫ pB)) : Nonempty (A' ≅ B') := by
  have e1 : pB' ≫ iB' = 𝟙 X - pB ≫ iB := eq_sub_of_add_eq' totB
  have e2 : pA' ≫ iA' = 𝟙 X - pA ≫ iA := eq_sub_of_add_eq' totA
  have e3 : inv (iA ≫ pB) ≫ iA ≫ pB = 𝟙 B := IsIso.inv_hom_id (iA ≫ pB)
  have e4 : iA ≫ pB ≫ inv (iA ≫ pB) = 𝟙 A := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  refine ⟨⟨(iA' - iA' ≫ pB ≫ inv (iA ≫ pB) ≫ iA) ≫ pB', iB' ≫ pA', ?_, ?_⟩⟩
  · calc ((iA' - iA' ≫ pB ≫ inv (iA ≫ pB) ≫ iA) ≫ pB') ≫ iB' ≫ pA'
        = (iA' - iA' ≫ pB ≫ inv (iA ≫ pB) ≫ iA) ≫ (pB' ≫ iB') ≫ pA' := by
          simp only [Category.assoc]
      _ = (iA' - iA' ≫ pB ≫ inv (iA ≫ pB) ≫ iA) ≫ (𝟙 X - pB ≫ iB) ≫ pA' := by rw [e1]
      _ = 𝟙 A' := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
            Category.id_comp, hA', hAA', comp_zero, reassoc_of% e3]
          abel
  · calc (iB' ≫ pA') ≫ (iA' - iA' ≫ pB ≫ inv (iA ≫ pB) ≫ iA) ≫ pB'
        = iB' ≫ (pA' ≫ iA') ≫ (𝟙 X - pB ≫ inv (iA ≫ pB) ≫ iA) ≫ pB' := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
            Category.id_comp]
      _ = iB' ≫ (𝟙 X - pA ≫ iA) ≫ (𝟙 X - pB ≫ inv (iA ≫ pB) ≫ iA) ≫ pB' := by rw [e2]
      _ = 𝟙 B' := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
            Category.id_comp, hB', reassoc_of% hB'B, zero_comp, reassoc_of% e4]
          abel

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A monomorphism between two objects of the same finite length is an isomorphism. -/
theorem isIso_of_mono_of_length_eq {X Y : C} {n : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X n)
    (hY : CompositionValue (fun _ : C => (1 : ℕ)) Y n) (f : X ⟶ Y) [Mono f] : IsIso f := by
  obtain ⟨a, ha, -, h⟩ := hY.exists_length_le_of_mono f
  have : a = n := CompositionValue.length_unique ha hX
  by_contra hf
  have := h hf
  omega

/-- An epimorphism from an object of finite length to itself is an isomorphism. -/
theorem isIso_of_epi_of_length {X : C} {n : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X n) (f : X ⟶ X) [Epi f] : IsIso f := by
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  obtain ⟨a, c, ha, hc, hac⟩ := CompositionValue.exists_of_shortExact (fun _ _ _ => rfl) hS hX
  have hc' : c = n := CompositionValue.length_unique hc hX
  have ha0 : a = 0 := by omega
  subst ha0
  have hz : IsZero (kernel f) := CompositionValue.length_zero_iff.1 ha
  have : Mono f := Abelian.mono_of_kernel_ι_eq_zero _ (hz.eq_of_src _ _)
  exact isIso_of_mono_of_epi f

/-- **Stable kernels.** For an endomorphism `f` of an object of finite length, the kernels of
the powers of `f` become stationary: some positive power `g = fⁿ` satisfies
`ker (g ≫ g) = ker g`, in the form that a morphism killed by `g ≫ g` is killed by `g`. -/
theorem exists_pow_comp_pow_eq_zero_imp {X : C} {N : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X N) (f : End X) :
    ∃ n : ℕ, 0 < n ∧ ∀ {T : C} (x : T ⟶ X),
      x ≫ (f ^ n : End X) ≫ (f ^ n : End X) = 0 → x ≫ (f ^ n : End X) = 0 := by
  -- some step of the chain of kernels is an equality
  have hstep : ∃ m : ℕ, ∀ {T : C} (x : T ⟶ X),
      x ≫ (f ^ (m + 1) : End X) = 0 → x ≫ (f ^ m : End X) = 0 := by
    by_contra hcon
    have hlen : ∀ m : ℕ, ∃ a : ℕ,
        CompositionValue (fun _ : C => (1 : ℕ)) (kernel (f ^ m : End X)) a ∧ m ≤ a := by
      intro m
      induction m with
      | zero =>
        obtain ⟨a, ha⟩ := hX.exists_of_mono (kernel.ι (f ^ 0 : End X))
        exact ⟨a, ha, Nat.zero_le a⟩
      | succ m ih =>
        obtain ⟨a, ha, hma⟩ := ih
        have hw : kernel.ι (f ^ m : End X) ≫ (f ^ (m + 1) : End X) = 0 := by
          rw [end_pow_add_comp, ← Category.assoc, kernel.condition, zero_comp]
        let j : kernel (f ^ m : End X) ⟶ kernel (f ^ (m + 1) : End X) :=
          kernel.lift _ (kernel.ι (f ^ m : End X)) hw
        have hj : j ≫ kernel.ι (f ^ (m + 1) : End X) = kernel.ι (f ^ m : End X) :=
          kernel.lift_ι _ _ _
        have : Mono j := mono_of_mono_fac hj
        obtain ⟨b, hb⟩ := hX.exists_of_mono (kernel.ι (f ^ (m + 1) : End X))
        obtain ⟨a', ha', -, hlt⟩ := hb.exists_length_le_of_mono j
        have haa : a' = a := CompositionValue.length_unique ha' ha
        subst haa
        refine ⟨b, hb, ?_⟩
        have hnot : ¬ IsIso j := by
          intro hiso
          apply hcon
          refine ⟨m, fun {T} x hx => ?_⟩
          have h1 : x = (kernel.lift _ x hx ≫ inv j) ≫ kernel.ι (f ^ m : End X) := by
            rw [← hj, Category.assoc, IsIso.inv_hom_id_assoc, kernel.lift_ι]
          rw [h1, Category.assoc, kernel.condition, comp_zero]
        have := hlt hnot
        omega
    obtain ⟨a, ha, hNa⟩ := hlen (N + 1)
    obtain ⟨a', ha', hle, -⟩ := hX.exists_length_le_of_mono (kernel.ι (f ^ (N + 1) : End X))
    have : a' = a := CompositionValue.length_unique ha' ha
    omega
  obtain ⟨m, hm⟩ := hstep
  -- the chain is stationary from `m` on
  have hm' : ∀ j : ℕ, ∀ {T : C} (x : T ⟶ X),
      x ≫ (f ^ (m + j + 1) : End X) = 0 → x ≫ (f ^ (m + j) : End X) = 0 := by
    intro j T x hx
    have e1 : (f ^ (m + j + 1) : End X) = (f ^ j : End X) ≫ (f ^ (m + 1) : End X) := by
      rw [← end_pow_add_comp]
      congr 1
      omega
    have e2 : (f ^ (m + j) : End X) = (f ^ j : End X) ≫ (f ^ m : End X) := by
      rw [← end_pow_add_comp]
      congr 1
      omega
    rw [e1, ← Category.assoc] at hx
    rw [e2, ← Category.assoc]
    exact hm _ hx
  have hm'' : ∀ j : ℕ, ∀ {T : C} (x : T ⟶ X),
      x ≫ (f ^ (m + 1 + j) : End X) = 0 → x ≫ (f ^ (m + 1) : End X) = 0 := by
    intro j
    induction j with
    | zero => intro T x hx; exact hx
    | succ j ih =>
      intro T x hx
      apply ih
      have := hm' (1 + j) x (by
        have e : m + (1 + j) + 1 = m + 1 + (j + 1) := by omega
        rw [e]
        exact hx)
      have e : m + (1 + j) = m + 1 + j := by omega
      rw [e] at this
      exact this
  refine ⟨m + 1, Nat.succ_pos m, fun {T} x hx => ?_⟩
  apply hm'' (m + 1)
  rw [end_pow_add_comp]
  exact hx

/-- **Fitting's lemma.** For an endomorphism `f` of an object `X` of finite length, the image
of some positive power of `f` is a direct summand of `X`: the power factors as an
epimorphism `e` followed by a monomorphism `i` that has a retraction. -/
theorem exists_pow_eq_comp_retraction {X : C} {N : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X N) (f : End X) :
    ∃ (n : ℕ) (I : C) (e : X ⟶ I) (i : I ⟶ X) (r : X ⟶ I),
      0 < n ∧ Epi e ∧ Mono i ∧ e ≫ i = (f ^ n : End X) ∧ i ≫ r = 𝟙 I := by
  obtain ⟨n, hn, hker⟩ := exists_pow_comp_pow_eq_zero_imp hX f
  set g : X ⟶ X := (f ^ n : End X)
  have hfac : factorThruImage g ≫ image.ι g = g := image.fac g
  -- the restriction of `g` to its image is a monomorphism
  have hmono : Mono (image.ι g ≫ factorThruImage g) := by
    refine Preadditive.mono_of_cancel_zero _ (fun {T} t ht => ?_)
    have h1 : pullback.snd t (factorThruImage g) ≫ g ≫ g = 0 := by
      calc pullback.snd t (factorThruImage g) ≫ g ≫ g
          = (pullback.snd t (factorThruImage g) ≫ factorThruImage g) ≫
              (image.ι g ≫ factorThruImage g) ≫ image.ι g := by
            simp only [Category.assoc, hfac, reassoc_of% hfac]
        _ = 0 := by
            rw [← pullback.condition]
            simp only [Category.assoc]
            rw [reassoc_of% ht, zero_comp, comp_zero]
    have h2 : pullback.snd t (factorThruImage g) ≫ g = 0 := hker _ h1
    have h3 : pullback.snd t (factorThruImage g) ≫ factorThruImage g = 0 := by
      rw [← cancel_mono (image.ι g), Category.assoc, hfac, h2, zero_comp]
    rw [← pullback.condition] at h3
    exact zero_of_epi_comp _ h3
  obtain ⟨a, ha⟩ := hX.exists_of_mono (image.ι g)
  have hiso : IsIso (image.ι g ≫ factorThruImage g) := isIso_of_mono_of_length_eq ha ha _
  refine ⟨n, image g, factorThruImage g, image.ι g,
    factorThruImage g ≫ inv (image.ι g ≫ factorThruImage g), hn, inferInstance, inferInstance,
    hfac, ?_⟩
  rw [← Category.assoc, IsIso.hom_inv_id]

/-- **Endomorphisms of an indecomposable object of finite length.** Each of them is an
isomorphism or is nilpotent. -/
theorem isIso_or_isNilpotent_of_indecomposable {X : C} {N : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X N) (hind : Indecomposable X) (f : End X) :
    IsIso (show X ⟶ X from f) ∨ IsNilpotent f := by
  obtain ⟨n, I, e, i, r, hn, he, hi, hfac, hr⟩ := exists_pow_eq_comp_retraction hX f
  let S : ShortComplex C := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.Exact := ShortComplex.exact_cokernel i
  have hepi : Epi S.g := by dsimp [S]; infer_instance
  let σ : S.Splitting := ShortComplex.Splitting.ofExactOfRetraction S hS r hr hepi
  rcases hind.2 I (cokernel i) σ.isoBinaryBiproduct with h | h
  · right
    refine ⟨n, ?_⟩
    rw [← hfac, h.eq_of_tgt e 0, zero_comp]
  · left
    have : Epi i := Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt _ _)
    have hepi' : Epi (f ^ n : End X) := by
      rw [← hfac]
      exact epi_comp e i
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hpow : (f ^ (n' + 1) : End X) = (f ^ n' : End X) ≫ (show X ⟶ X from f) := by
      rw [end_pow_add_comp, pow_one]
    rw [hpow] at hepi'
    have : Epi (show X ⟶ X from f) := epi_of_epi (f ^ n' : End X) _
    exact isIso_of_epi_of_length hX _

/-- **The endomorphism ring of an indecomposable object of finite length is local.** If a sum
of two endomorphisms is an isomorphism, one of the two is. -/
theorem isIso_or_isIso_of_isIso_add {X : C} {N : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X N) (hind : Indecomposable X)
    (f g : X ⟶ X) (h : IsIso (f + g)) : IsIso f ∨ IsIso g := by
  let a : End X := f ≫ inv (f + g)
  let b : End X := g ≫ inv (f + g)
  have hab : a + b = 1 := by
    change f ≫ inv (f + g) + g ≫ inv (f + g) = 𝟙 X
    rw [← Preadditive.add_comp, IsIso.hom_inv_id]
  have hf : f = (show X ⟶ X from a) ≫ (f + g) := by
    change f = (f ≫ inv (f + g)) ≫ (f + g)
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hg : g = (show X ⟶ X from b) ≫ (f + g) := by
    change g = (g ≫ inv (f + g)) ≫ (f + g)
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rcases isIso_or_isNilpotent_of_indecomposable hX hind a with h1 | h1
  · left
    rw [hf]
    infer_instance
  · right
    have hu : IsUnit (1 - a) := h1.isUnit_one_sub
    have he : 1 - a = b := by rw [← hab]; abel
    rw [he] at hu
    have h2 : IsIso (show X ⟶ X from b) := (isUnit_iff_isIso b).1 hu
    rw [hg]
    infer_instance

/-- If a finite sum of endomorphisms of an indecomposable object of finite length is an
isomorphism, one of the summands is. -/
theorem exists_isIso_of_isIso_sum {X : C} {N : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X N) (hind : Indecomposable X)
    {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) (h : IsIso (∑ i ∈ s, f i)) :
    ∃ i ∈ s, IsIso (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    rw [Finset.sum_empty] at h
    refine hind.1 ((IsZero.iff_id_eq_zero X).2 ?_)
    rw [← IsIso.hom_inv_id (0 : X ⟶ X), zero_comp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases isIso_or_isIso_of_isIso_add hX hind _ _ h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hi'⟩ := ih h1
      exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩


/-- A split monomorphism from a non-zero object to an indecomposable object is an
isomorphism. -/
theorem isIso_of_comp_eq_id_of_indecomposable {A Y : C} (hY : Indecomposable Y)
    (hA : ¬ IsZero A) (a : A ⟶ Y) (r : Y ⟶ A) (h : a ≫ r = 𝟙 A) : IsIso a := by
  let S : ShortComplex C := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hS : S.Exact := ShortComplex.exact_cokernel a
  have hepi : Epi S.g := by dsimp [S]; infer_instance
  let σ : S.Splitting := ShortComplex.Splitting.ofExactOfRetraction S hS r h hepi
  rcases hY.2 A (cokernel a) σ.isoBinaryBiproduct with h0 | h0
  · exact absurd h0 hA
  · have : Epi a := Abelian.epi_of_cokernel_π_eq_zero _ (h0.eq_of_tgt _ _)
    have : Mono (a ≫ r) := by rw [h]; infer_instance
    have : Mono a := mono_of_mono a r
    exact isIso_of_mono_of_epi a

/-- **Uniqueness in the Krull–Schmidt theorem.** In an abelian category, if two finite
families of indecomposable objects of finite length have isomorphic direct sums, the
families agree up to a bijection of the indices and isomorphism of the members. -/
theorem exists_equiv_of_bicone_indecomposable :
    ∀ (m : ℕ) {n : ℕ} {S : Fin m → C} {T : Fin n → C} (b : Bicone S) (c : Bicone T),
      b.IsBilimit → c.IsBilimit → (b.pt ≅ c.pt) → (∀ i, Indecomposable (S i)) →
      (∀ i, ∃ a : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) (S i) a) →
      (∀ j, Indecomposable (T j)) → ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (S i ≅ T (e i)) := by
  intro m
  induction m with
  | zero =>
    intro n S T b c hb hc φ hS hlen hT
    have hb0 : IsZero b.pt := by
      rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb]
      simp
    have hc0 : IsZero c.pt := hb0.of_iso φ.symm
    rcases n with _ | n
    · exact ⟨Equiv.refl _, fun i => i.elim0⟩
    · exfalso
      refine (hT 0).1 ((IsZero.iff_id_eq_zero _).2 ?_)
      rw [← bicone_ι_π_self c 0, hc0.eq_of_tgt (c.ι 0) 0, zero_comp]
  | succ m ih =>
    intro n S T b c hb hc φ hS hlen hT
    classical
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    have hsum : ∑ j : Fin n, (b.ι 0 ≫ φ.hom ≫ c.π j) ≫ (c.ι j ≫ φ.inv ≫ b.π 0) =
        𝟙 (S 0) := by
      calc ∑ j : Fin n, (b.ι 0 ≫ φ.hom ≫ c.π j) ≫ (c.ι j ≫ φ.inv ≫ b.π 0)
          = b.ι 0 ≫ φ.hom ≫ (∑ j : Fin n, c.π j ≫ c.ι j) ≫ φ.inv ≫ b.π 0 := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = 𝟙 (S 0) := by rw [IsBilimit.total hc]; simp
    obtain ⟨N, hN⟩ := hlen 0
    obtain ⟨j₀, -, hj₀⟩ := exists_isIso_of_isIso_sum hN (hS 0) Finset.univ
      (fun j => (b.ι 0 ≫ φ.hom ≫ c.π j) ≫ (c.ι j ≫ φ.inv ≫ b.π 0))
      (by rw [hsum]; infer_instance)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := j₀.pos; omega⟩
    -- the component `S 0 ⟶ T j₀` is a split monomorphism, hence an isomorphism
    have ha : IsIso (b.ι 0 ≫ φ.hom ≫ c.π j₀) :=
      isIso_of_comp_eq_id_of_indecomposable (hT j₀) (hS 0).1 _
        ((c.ι j₀ ≫ φ.inv ≫ b.π 0) ≫ inv ((b.ι 0 ≫ φ.hom ≫ c.π j₀) ≫ (c.ι j₀ ≫ φ.inv ≫ b.π 0)))
        (by rw [← Category.assoc, IsIso.hom_inv_id])
    -- the remaining summands have isomorphic direct sums
    have hA' : biproduct.desc (fun i : Fin m => b.ι i.succ ≫ φ.hom) ≫
        biproduct.lift (fun i : Fin m => φ.inv ≫ b.π i.succ) =
        𝟙 (⨁ fun i : Fin m => S i.succ) := by
      ext i j
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
        Iso.hom_inv_id_assoc, Category.id_comp]
      by_cases h : j = i
      · subst h
        rw [bicone_ι_π_self, biproduct.ι_π_self]
      · rw [bicone_ι_π_ne b (fun h' => h (Fin.succ_injective _ h')), biproduct.ι_π_ne _ h]
    have hAA' : (b.ι 0 ≫ φ.hom) ≫ biproduct.lift (fun i : Fin m => φ.inv ≫ b.π i.succ) = 0 := by
      ext j
      simp only [Category.assoc, biproduct.lift_π, Iso.hom_inv_id_assoc, zero_comp]
      exact bicone_ι_π_ne b (Fin.succ_ne_zero j).symm
    have totA : (φ.inv ≫ b.π 0) ≫ (b.ι 0 ≫ φ.hom) +
        biproduct.lift (fun i : Fin m => φ.inv ≫ b.π i.succ) ≫
          biproduct.desc (fun i : Fin m => b.ι i.succ ≫ φ.hom) = 𝟙 c.pt := by
      rw [biproduct.lift_desc]
      calc (φ.inv ≫ b.π 0) ≫ (b.ι 0 ≫ φ.hom) +
            ∑ i : Fin m, (φ.inv ≫ b.π i.succ) ≫ (b.ι i.succ ≫ φ.hom)
          = φ.inv ≫ (∑ i : Fin (m + 1), b.π i ≫ b.ι i) ≫ φ.hom := by
            rw [Fin.sum_univ_succ]
            simp [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.add_comp,
              Preadditive.comp_add]
        _ = 𝟙 c.pt := by rw [IsBilimit.total hb]; simp
    have hB' : biproduct.desc (fun j : Fin n' => c.ι (j₀.succAbove j)) ≫
        biproduct.lift (fun j : Fin n' => c.π (j₀.succAbove j)) =
        𝟙 (⨁ fun j : Fin n' => T (j₀.succAbove j)) := by
      ext i j
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      by_cases h : j = i
      · subst h
        rw [bicone_ι_π_self, biproduct.ι_π_self]
      · rw [bicone_ι_π_ne c (fun h' => h (Fin.succAbove_right_injective h')),
          biproduct.ι_π_ne _ h]
    have hB'B : biproduct.desc (fun j : Fin n' => c.ι (j₀.succAbove j)) ≫ c.π j₀ = 0 := by
      ext j
      simp only [biproduct.ι_desc_assoc, comp_zero]
      exact bicone_ι_π_ne c (Fin.succAbove_ne j₀ j)
    have totB : c.π j₀ ≫ c.ι j₀ +
        biproduct.lift (fun j : Fin n' => c.π (j₀.succAbove j)) ≫
          biproduct.desc (fun j : Fin n' => c.ι (j₀.succAbove j)) = 𝟙 c.pt := by
      rw [biproduct.lift_desc, ← IsBilimit.total hc, Fin.sum_univ_succAbove _ j₀]
    have ha' : IsIso ((b.ι 0 ≫ φ.hom) ≫ c.π j₀) := by
      rw [Category.assoc]
      exact ha
    obtain ⟨ψ⟩ := nonempty_iso_of_isIso_component (b.ι 0 ≫ φ.hom) (φ.inv ≫ b.π 0) _ _
      (c.ι j₀) (c.π j₀) _ _ hA' hAA' totA hB' hB'B totB ha'
    obtain ⟨e', he'⟩ := ih (biproduct.bicone fun i : Fin m => S i.succ)
      (biproduct.bicone fun j : Fin n' => T (j₀.succAbove j)) (biproduct.isBilimit _)
      (biproduct.isBilimit _) ψ (fun i => hS i.succ) (fun i => hlen i.succ)
      (fun j => hT (j₀.succAbove j))
    refine ⟨(finSuccEquiv' 0).trans ((Equiv.optionCongr e').trans (finSuccEquiv' j₀).symm), ?_⟩
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa using ⟨asIso (b.ι 0 ≫ φ.hom ≫ c.π j₀)⟩
    · simpa [finSuccEquiv'_zero] using he' i'

/-- **Existence in the Krull–Schmidt theorem.** In an abelian category, an object of finite
length is a direct sum of finitely many indecomposable objects. -/
theorem exists_bicone_indecomposable_of_length :
    ∀ (N : ℕ) {X : C}, CompositionValue (fun _ : C => (1 : ℕ)) X N →
      ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
        (∀ i, Indecomposable (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X hX
    by_cases h0 : IsZero X
    · exact exists_bicone_of_isZero _ h0
    by_cases hind : Indecomposable X
    · exact ⟨1, fun _ => X, oneSummandBicone X, fun _ => hind, ⟨oneSummandBiconeIsBilimit X⟩,
        ⟨Iso.refl _⟩⟩
    -- `X` is a direct sum of two non-zero objects, each of smaller length
    obtain ⟨Y, Z, ⟨e⟩, hY, hZ⟩ : ∃ Y Z : C, Nonempty (X ≅ Y ⊞ Z) ∧ ¬ IsZero Y ∧ ¬ IsZero Z := by
      by_contra hcon
      refine hind ⟨h0, fun Y Z e => ?_⟩
      by_contra h
      rw [not_or] at h
      exact hcon ⟨Y, Z, ⟨e⟩, h.1, h.2⟩
    obtain ⟨a, ha, -, halt⟩ := hX.exists_length_le_of_mono (biprod.inl ≫ e.inv : Y ⟶ X)
    obtain ⟨c, hc, -, hclt⟩ := hX.exists_length_le_of_mono (biprod.inr ≫ e.inv : Z ⟶ X)
    have haN : a < N := by
      refine halt (fun hiso => hZ ((IsZero.iff_id_eq_zero Z).2 ?_))
      have : IsIso (biprod.inl : Y ⟶ Y ⊞ Z) := IsIso.of_isIso_comp_right biprod.inl e.inv
      calc 𝟙 Z = biprod.inr ≫ (inv (biprod.inl : Y ⟶ Y ⊞ Z) ≫ biprod.inl) ≫ biprod.snd := by
            rw [IsIso.inv_hom_id, Category.id_comp, biprod.inr_snd]
        _ = 0 := by rw [Category.assoc, biprod.inl_snd, comp_zero, comp_zero]
    have hcN : c < N := by
      refine hclt (fun hiso => hY ((IsZero.iff_id_eq_zero Y).2 ?_))
      have : IsIso (biprod.inr : Z ⟶ Y ⊞ Z) := IsIso.of_isIso_comp_right biprod.inr e.inv
      calc 𝟙 Y = biprod.inl ≫ (inv (biprod.inr : Z ⟶ Y ⊞ Z) ≫ biprod.inr) ≫ biprod.fst := by
            rw [IsIso.inv_hom_id, Category.id_comp, biprod.inl_fst]
        _ = 0 := by rw [Category.assoc, biprod.inr_fst, comp_zero, comp_zero]
    obtain ⟨n, S, b, hS, hb, ⟨f⟩⟩ := exists_bicone_of_binaryBicone _
      (BinaryBiproduct.bicone Y Z) (BinaryBiproduct.isBilimit Y Z) (ih a haN ha) (ih c hcN hc)
    exact ⟨n, S, b, hS, hb, ⟨e ≪≫ f⟩⟩

/-- **The Krull–Schmidt theorem, uniqueness for one object.** In an abelian category, two
decompositions of an object of finite length into finitely many indecomposable objects
agree up to a bijection of the indices and isomorphism of the summands. -/
theorem exists_equiv_of_bicone_indecomposable_of_length {X : C} {N : ℕ}
    (hX : CompositionValue (fun _ : C => (1 : ℕ)) X N) {m n : ℕ} {S : Fin m → C}
    {T : Fin n → C} (b : Bicone S) (c : Bicone T) (hb : b.IsBilimit) (hc : c.IsBilimit)
    (eb : X ≅ b.pt) (ec : X ≅ c.pt) (hS : ∀ i, Indecomposable (S i))
    (hT : ∀ j, Indecomposable (T j)) : ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (S i ≅ T (e i)) := by
  refine exists_equiv_of_bicone_indecomposable m b c hb hc (eb.symm ≪≫ ec) hS (fun i => ?_) hT
  have : Mono (b.ι i ≫ b.π i) := by rw [bicone_ι_π_self]; infer_instance
  have : Mono (b.ι i) := mono_of_mono (b.ι i) (b.π i)
  exact hX.exists_of_mono (b.ι i ≫ eb.inv)

end Abelian

end TensorCat
