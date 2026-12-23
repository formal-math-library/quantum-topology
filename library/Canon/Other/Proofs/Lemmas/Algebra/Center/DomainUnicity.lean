import Canon.Other.Proofs.Algebra.ClassicalShadow
import Canon.Other.Proofs.Lemmas.Algebra.Azumaya.AlmostUnicity
import Canon.Other.Proofs.Lemmas.Algebra.Azumaya.Open

/-!
# Unicity for affine domains finite over their centres

The unicity theorem read on classical shadows, and the Azumaya locus of a prime algebra over its
centre.
-/

namespace Canon

/-- A domain is a prime ring. -/
theorem isPrimeRing_of_isDomain (A : Type*) [Ring A] [IsDomain A] : IsPrimeRing A :=
  ⟨fun {x y} h => mul_eq_zero.1 (by simpa using h 1)⟩

/-- For an affine domain finite over its centre, over an algebraically closed field, the centre
is an affine domain, and some dense open set of classical shadows and some bound `r` are such
that a shadow in the set belongs to exactly one class, all of these classes having dimension `N`
with `N ^ 2` the rank over the centre, and a shadow outside belongs to at most `r` classes, all
of dimension at most `N`. -/
theorem unicity_classicalShadow_of_isDomain (k A : Type*) [Field k] [IsAlgClosed k] [Ring A]
    [Algebra k A] [IsDomain A] [Algebra.FiniteType k A]
    [Module.Finite (Subalgebra.center k A) A] :
    (IsDomain (Subalgebra.center k A) ∧ Algebra.FiniteType k (Subalgebra.center k A)) ∧
      ∃ (U : Set (classicalShadowVariety k A)) (r N : ℕ),
        IsOpen U ∧ Dense U ∧ rankOverCenter A = ((N ^ 2 : ℕ) : Cardinal) ∧
          (∀ y ∈ U, ∃ x : Irrep k A, x.classicalShadow = y ∧
            ∀ z : Irrep k A, z.classicalShadow = y → z = x) ∧
          (∀ x : Irrep k A, x.classicalShadow ∈ U → x.dim = N) ∧
          ∀ y ∉ U, {x : Irrep k A | x.classicalShadow = y}.encard ≤ (r : ℕ∞) ∧
            ∀ x : Irrep k A, x.classicalShadow = y → x.dim ≤ N := by
  have hA : IsAffineAlmostAzumaya k A := ⟨inferInstance, isPrimeRing_of_isDomain A, inferInstance⟩
  have := finiteType_center k A
  obtain ⟨r, hr⟩ := hA.exists_encard_classicalShadow_le
  obtain ⟨hsurj, N, -, hrank, hle, U, hU, hU', hdim, huniq, -⟩ :=
    IsAffineAlmostAzumaya.exists_unicity.{_, _, 0} hA
  refine ⟨⟨hA.isDomain_center, inferInstance⟩, U, r, N, hU, hU', hrank, fun y hy => ?_, hdim,
    fun y _ => ⟨hr y, fun x _ => hle x⟩⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, rfl, fun z hz => huniq z x hz (hz ▸ hy)⟩

/-- For a prime algebra finite over its centre, a Jacobson ring `B` mapped isomorphically onto
the centre, the Azumaya locus over `B` is open, dense and nonempty. -/
theorem isOpen_dense_nonempty_azumayaLocus {B A : Type*} [CommRing B] [IsJacobsonRing B]
    [Ring A] [IsPrimeRing A] [Algebra B A] [Module.Finite B A]
    (hinj : Function.Injective (algebraMap B A))
    (hrange : Set.range (algebraMap B A) = Set.center A) :
    IsOpen (azumayaLocus B A) ∧ Dense (azumayaLocus B A) ∧ (azumayaLocus B A).Nonempty := by
  classical
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hinj
  let φ : B →+* Subring.center A :=
    (algebraMap B A).codRestrict _ fun x => (Set.ext_iff.1 hrange _).1 (Set.mem_range_self x)
  have hφ : ∀ (x : B) (a : A), φ x • a = x • a := fun x a => (Algebra.smul_def x a).symm
  have hφs : Function.Surjective φ := fun z => by
    obtain ⟨x, hx⟩ := (Set.ext_iff.1 hrange z).2 z.2
    exact ⟨x, Subtype.ext hx⟩
  have : IsDomain B := Function.Injective.isDomain φ fun x y h => hinj (congrArg Subtype.val h)
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := B) (M := A)
  have : Module.Finite (Subring.center A) A := by
    refine ⟨⟨G, Submodule.eq_top_iff'.2 fun a => ?_⟩⟩
    have ha : a ∈ Submodule.span B (G : Set A) := hG ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => simp
    | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
    | smul x y _ h => rw [← hφ]; exact Submodule.smul_mem _ _ h
  obtain ⟨d, c, b, -, -, hc0, hb, hsep⟩ := exists_generic_basis (A := A)
  obtain ⟨c', rfl⟩ := hφs c
  have hmem : ∀ m : MaximalSpectrum B, c' ∉ m.asIdeal → m ∈ azumayaLocus B A := fun m hm => by
    refine mem_azumayaLocus_of_separated hm b (fun a => ?_) fun i j => ?_
    · have key : ∀ y ∈ Submodule.span (Subring.center A) (Set.range b),
          y ∈ Submodule.span B (Set.range b) := fun y hy => by
        induction hy using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span hy
        | zero => simp
        | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
        | smul z y _ h =>
          obtain ⟨x, rfl⟩ := hφs z
          rw [hφ]; exact Submodule.smul_mem _ _ h
      rw [← hφ]
      exact key _ (hb a)
    · obtain ⟨L, hL⟩ := hsep i j
      exact ⟨L, fun p => by rw [hL, hφ]⟩
  have hc' : c' ≠ 0 := fun h => hc0 (by rw [h, map_zero])
  have hex : ∀ f : B, f ≠ 0 → ∃ m : MaximalSpectrum B, f ∉ m.asIdeal := fun f hf => by
    by_contra! h
    refine hf (Ideal.mem_bot.1 ?_)
    rw [← Ideal.radical_bot_of_isReduced (R := B), Ideal.radical_eq_jacobson]
    exact (Submodule.mem_sInf).2 fun J hJ => h ⟨J, hJ.2⟩
  refine ⟨isOpen_azumayaLocus, dense_iff_inter_open.2 fun O hO ⟨m, hmO⟩ => ?_, ?_⟩
  · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨_, ⟨f, rfl⟩, hfm, hfW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmO hW
    have hf : f ≠ 0 := fun h => hfm (by rw [h]; exact Ideal.zero_mem _)
    obtain ⟨m', hm'⟩ := hex _ (mul_ne_zero hf hc')
    exact ⟨m', hfW fun h => hm' (Ideal.mul_mem_right _ _ h),
      hmem m' fun h => hm' (Ideal.mul_mem_left _ _ h)⟩
  · obtain ⟨m, hm⟩ := hex c' hc'
    exact ⟨m, hmem m hm⟩

end Canon
