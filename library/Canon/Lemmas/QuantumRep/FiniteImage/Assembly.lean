/-
Finite image of the quantum representations at the levels 2, 3, 4 and 6: assembly.
-/
import Canon.Lemmas.QuantumRep.FiniteImage.BracketValues
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.LevelTwo

/-!
# Diffeomorphisms act through finitely many operators modulo the radical

Let `M` be an oriented manifold whose Kauffman bracket skein module at a root of unity `A`,
divided by `QuantumRep.radical`, is a finite-dimensional space `V`.  The classes of the framed
links span `V`, and the linear forms `[L] ↦ ⟨j(L) ∪ L'⟩`, the Kauffman bracket of the image of
the link under an embedding `j` of `M` into `ℝ³` together with a framed link `L'` outside the
range of `j`, separate the points of `V` (`QuantumRep.closings`).  An orientation-preserving
diffeomorphism `g` of `M` acts on `V` by `[L] ↦ [g(L)]`, and the values of the forms on the
images of the classes of links are Kauffman brackets of framed links of `ℝ³`.  When these
brackets are bounded, or have a power of a fixed integer as square of their absolute value, the
finiteness criteria of `Canon/Lemmas/QuantumRep/FiniteImage/Criterion.lean` show that the
diffeomorphisms act on `V` through finitely many operators
(`QuantumRep.finite_setOf_linearEquiv_radicalClass_of_le`,
`QuantumRep.finite_setOf_linearEquiv_radicalClass_of_pow`).

For a thickened punctured surface the operator space is a quotient of `V` and the quantum
representation of a mapping class is induced by the action on `V` of a representative
(`QuantumRep.finite_setOf_rep_of_finite`).  With the values of the Kauffman bracket at the
primitive roots of unity of order `12`, `16` and `24`, this gives the finiteness of the image
of the quantum representations at the levels `2`, `3`, `4` and `6` once `V` is
finite-dimensional (`QuantumRep.finite_setOf_rep_of_level`).
-/

open Set Function Polynomial
open scoped Manifold ContDiff

namespace QuantumRep

/-! ### The skein module modulo the radical -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : Manifold.Orientation I M) (A : ℂˣ)

/-- The class of a framed link in the skein module divided by the radical. -/
noncomputable def radicalClass (L : Skein.FramedLink I M) :
    Skein.SkeinModule o ℂ A ⧸ radical o A :=
  (radical o A).mkQ (Skein.SkeinModule.mk o ℂ A L)

/-- The classes of framed links span the skein module divided by the radical. -/
theorem span_range_radicalClass : Submodule.span ℂ (range (radicalClass o A)) = ⊤ := by
  have h2 : range (radicalClass o A) =
      (radical o A).mkQ '' range (Skein.SkeinModule.mk o ℂ A) := by
    rw [← range_comp]
    rfl
  rw [h2, ← Submodule.map_span, Skein.SkeinModule.span_range_mk, Submodule.map_top,
    Submodule.range_mkQ]

/-- The closings: the linear forms on the skein module divided by the radical that send the
class of every framed link `L` to the Kauffman bracket of the framed link `j(L) ∪ L'` of `ℝ³`,
for a smooth injective orientation-preserving map `j` of `M` into `ℝ³` and a framed link `L'` of
`ℝ³` outside the range of `j`. -/
def closings : Set ((Skein.SkeinModule o ℂ A ⧸ radical o A) →ₗ[ℂ] ℂ) :=
  {ℓ | ∃ (j : M → EuclideanSpace ℝ (Fin 3))
      (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
    ContMDiff I (𝓡 3) ∞ j ∧ Injective j ∧ o.Preserves (Manifold.Orientation.euclidean 3) j ∧
    Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ∀ L : Skein.FramedLink I M, ℓ (radicalClass o A L) = ((L.map j).union L').bracket A}

/-- **The closings separate the points** of the skein module divided by the radical: a skein
whose image in `ℝ³` has Kauffman bracket zero for every embedding and every framed link outside
its range lies in the radical. -/
theorem eq_zero_of_forall_mem_closings (v : Skein.SkeinModule o ℂ A ⧸ radical o A)
    (hv : ∀ ℓ ∈ closings o A, ℓ v = 0) : v = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_radical_iff]
  intro j L' hj hinj ho hdisj
  have hle : radical o A ≤ LinearMap.ker ((Skein.SkeinModule.bracket A).comp
      (Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j L')) :=
    fun y hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mem_radical_iff.1 hy j L' hj hinj ho hdisj,
        map_zero]
  have h1 : Skein.SkeinModule.bracket A
      (Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j L' x) = 0 :=
    hv ((radical o A).liftQ _ hle) ⟨j, L', hj, hinj, ho, hdisj, fun L => by
      change Skein.SkeinModule.bracket A (Skein.SkeinModule.unionRight o
        (Manifold.Orientation.euclidean 3) ℂ A j L' (Skein.SkeinModule.mk o ℂ A L)) = _
      rw [Skein.SkeinModule.unionRight_mk hj hinj ho hdisj, Skein.SkeinModule.bracket_mk]⟩
  exact (Skein.SkeinModule.bracketEquiv A).injective (h1.trans (map_zero _).symm)

variable [T2Space M]

/-- **The action of a diffeomorphism modulo the radical.**  An orientation-preserving
diffeomorphism `g` of `M` induces a linear automorphism of the skein module divided by the
radical which sends the class of every framed link to the class of its image. -/
theorem exists_linearEquiv_radicalClass (g : M ≃ₜ M) (hg : ContMDiff I I ∞ g)
    (hg' : ContMDiff I I ∞ g.symm) (ho : o.Preserves o g) (ho' : o.Preserves o g.symm) :
    ∃ T : (Skein.SkeinModule o ℂ A ⧸ radical o A) ≃ₗ[ℂ] (Skein.SkeinModule o ℂ A ⧸ radical o A),
      ∀ L : Skein.FramedLink I M, T (radicalClass o A L) = radicalClass o A (L.map g) := by
  let T₀ : Skein.SkeinModule o ℂ A ≃ₗ[ℂ] Skein.SkeinModule o ℂ A :=
    LinearEquiv.ofLinearMap (Skein.SkeinModule.map o o ℂ A g)
      (Skein.SkeinModule.map o o ℂ A g.symm)
      (Skein.SkeinModule.map_comp_map_of_leftInverse hg g.injective ho hg' g.symm.injective ho'
        g.apply_symm_apply)
      (Skein.SkeinModule.map_comp_map_of_leftInverse hg' g.symm.injective ho' hg g.injective ho
        g.symm_apply_apply)
  have h1 : (radical o A).map (T₀ : Skein.SkeinModule o ℂ A →ₗ[ℂ] Skein.SkeinModule o ℂ A) ≤
      radical o A :=
    map_radical_le g hg ho _ (fun L => ⟨L.map g, Skein.FramedLink.coe_map hg g.injective ho L⟩)
      fun L L' hL' => Skein.SkeinModule.map_mk_of_coe_eq hg g.injective ho hL'
  have h2 : (radical o A).map
      (T₀.symm : Skein.SkeinModule o ℂ A →ₗ[ℂ] Skein.SkeinModule o ℂ A) ≤ radical o A :=
    map_radical_le g.symm hg' ho' _
      (fun L => ⟨L.map g.symm, Skein.FramedLink.coe_map hg' g.symm.injective ho' L⟩)
      fun L L' hL' => Skein.SkeinModule.map_mk_of_coe_eq hg' g.symm.injective ho' hL'
  have hmap : (radical o A).map
      (T₀ : Skein.SkeinModule o ℂ A →ₗ[ℂ] Skein.SkeinModule o ℂ A) = radical o A :=
    le_antisymm h1 fun x hx => ⟨T₀.symm x, h2 ⟨x, hx, rfl⟩, T₀.apply_symm_apply x⟩
  refine ⟨Submodule.Quotient.equiv (radical o A) (radical o A) T₀ hmap, fun L => ?_⟩
  change Submodule.Quotient.mk (Skein.SkeinModule.map o o ℂ A g (Skein.SkeinModule.mk o ℂ A L)) =
    Submodule.Quotient.mk (Skein.SkeinModule.mk o ℂ A (L.map g))
  rw [Skein.SkeinModule.map_mk hg g.injective ho]

variable {o A}

/-- The Kauffman bracket of a framed link of `ℝ³` at a complex root of unity `A` is the value at
`A` of a polynomial with integer coefficients. -/
theorem exists_bracket_eq_aeval {N : ℕ} [NeZero N] (hA : IsPrimitiveRoot (A : ℂ) N)
    (K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ q : ℤ[X], (K.bracket A : ℂ) = aeval (A : ℂ) q := by
  obtain ⟨q, hq⟩ := exists_polynomial_bracket_eq K (NeZero.pos N)
  exact ⟨q, hq A hA.pow_eq_one⟩

/-- **Finitely many operators, bounded brackets.**  Let `A` be a primitive `N`-th root of unity
such that the Kauffman bracket at `A` of every framed link `K` of `ℝ³` has an integer at most
`2 ^ c` as the square of its absolute value, `c` the number of components of `K`.  If the skein
module of `M` divided by the radical is finite-dimensional, the orientation-preserving
diffeomorphisms of `M` act on it through finitely many operators. -/
theorem finite_setOf_linearEquiv_radicalClass_of_le {N : ℕ} [NeZero N]
    (hA : IsPrimitiveRoot (A : ℂ) N)
    [Module.Finite ℂ (Skein.SkeinModule o ℂ A ⧸ radical o A)]
    (hval : ∀ K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      ∃ z : ℤ, ‖(K.bracket A : ℂ)‖ ^ 2 = z ∧ z ≤ 2 ^ K.numComponentsB) :
    {T : (Skein.SkeinModule o ℂ A ⧸ radical o A) ≃ₗ[ℂ] (Skein.SkeinModule o ℂ A ⧸ radical o A) |
      ∃ g : M ≃ₜ M, ContMDiff I I ∞ g ∧ ContMDiff I I ∞ g.symm ∧ o.Preserves o g ∧
        o.Preserves o g.symm ∧
        ∀ L : Skein.FramedLink I M,
          T (radicalClass o A L) = radicalClass o A (L.map g)}.Finite := by
  refine finite_of_forall_exists_norm_sq_le hA (span_range_radicalClass o A)
    (eq_zero_of_forall_mem_closings o A) _ ?_
  rintro _ ⟨L, rfl⟩ ℓ ⟨j, L', hj, hinj, hjo, hdisj, hℓ⟩
  obtain ⟨nb, b, hb, hLb⟩ := L.exists_bands
  obtain ⟨mb, c, hc, hLc⟩ := L'.exists_bands
  have hLb' : (L : Set M) = Skein.bandSet b := hLb
  have hLc' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet c := hLc
  refine ⟨2 ^ (nb + mb), ?_⟩
  rintro T ⟨g, hg, -, ho, -, hT⟩
  have hcoe : ((L.map g : Skein.FramedLink I M) : Set M) = g '' (L : Set M) :=
    Skein.FramedLink.coe_map hg g.injective ho L
  obtain ⟨K, hK⟩ : ∃ K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      K = ((L.map g : Skein.FramedLink I M).map j).union L' := ⟨_, rfl⟩
  have hvalue : ℓ (T (radicalClass o A L)) = K.bracket A := by rw [hT, hℓ, hK]
  -- the link `K` is the union of the images of the bands of `L` and of the bands of `L'`
  have hcount : K.numComponentsB ≤ nb + mb := by
    have h := Skein.FramedLink.numComponentsB_le_card (ι := Fin nb ⊕ Fin mb) (L := K)
      (C := Sum.elim (fun i => (j ∘ g) '' Skein.band b i) (Skein.band c)) ?_ ?_
    · rwa [Nat.card_sum, Nat.card_fin, Nat.card_fin] at h
    · rintro (i | k)
      · exact ((hb.isConnected_band i).image _
          (hj.continuous.comp g.continuous).continuousOn).isPreconnected
      · exact (hc.isConnected_band k).isPreconnected
    · rw [hK, Skein.FramedLink.coe_map_union hj hinj hjo _ hdisj, hcoe, hLb', hLc', iUnion_sum,
        Skein.bandSet_eq_iUnion, Skein.bandSet_eq_iUnion, ← image_comp, image_iUnion]
      rfl
  rw [hvalue]
  obtain ⟨z, hz, hzle⟩ := hval K
  exact ⟨exists_bracket_eq_aeval hA K, z, hz,
    hzle.trans (pow_le_pow_right₀ (by norm_num) hcount)⟩

/-- **Finitely many operators, brackets of absolute value a power of `p`.**  Let `A` be a
primitive `N`-th root of unity and `p ≥ 2` an integer such that the Kauffman bracket at `A` of
every framed link of `ℝ³` has a power of `p` as the square of its absolute value.  If the skein
module of `M` divided by the radical is finite-dimensional, the orientation-preserving
diffeomorphisms of `M` act on it through finitely many operators. -/
theorem finite_setOf_linearEquiv_radicalClass_of_pow {N : ℕ} [NeZero N]
    (hA : IsPrimitiveRoot (A : ℂ) N) {p : ℤ} (hp : 2 ≤ p)
    [Module.Finite ℂ (Skein.SkeinModule o ℂ A ⧸ radical o A)]
    (hval : ∀ K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      ∃ a : ℕ, ‖(K.bracket A : ℂ)‖ ^ 2 = (p : ℝ) ^ a) :
    {T : (Skein.SkeinModule o ℂ A ⧸ radical o A) ≃ₗ[ℂ] (Skein.SkeinModule o ℂ A ⧸ radical o A) |
      ∃ g : M ≃ₜ M, ContMDiff I I ∞ g ∧ ContMDiff I I ∞ g.symm ∧ o.Preserves o g ∧
        o.Preserves o g.symm ∧
        ∀ L : Skein.FramedLink I M,
          T (radicalClass o A L) = radicalClass o A (L.map g)}.Finite := by
  -- the automorphisms that preserve the set of classes of framed links
  let G : Subgroup ((Skein.SkeinModule o ℂ A ⧸ radical o A) ≃ₗ[ℂ]
      (Skein.SkeinModule o ℂ A ⧸ radical o A)) :=
    { carrier := {T | ∀ v, T v ∈ range (radicalClass o A) ↔ v ∈ range (radicalClass o A)}
      one_mem' := fun v => Iff.rfl
      mul_mem' := fun {a b} ha hb v => (ha (b v)).trans (hb v)
      inv_mem' := fun {a} ha v => by
        have h := ha (a⁻¹ v)
        rw [show a (a⁻¹ v) = v from a.apply_symm_apply v] at h
        exact h.symm }
  have hG : (G : Set ((Skein.SkeinModule o ℂ A ⧸ radical o A) ≃ₗ[ℂ]
      (Skein.SkeinModule o ℂ A ⧸ radical o A))).Finite := by
    refine finite_of_forall_mem_norm_sq_eq_pow hA hp (span_range_radicalClass o A)
      (eq_zero_of_forall_mem_closings o A) G (fun T hT v hv => (hT v).2 hv) ?_
    rintro _ ⟨L, rfl⟩ ℓ ⟨j, L', -, -, -, -, hℓ⟩
    rw [hℓ]
    exact ⟨exists_bracket_eq_aeval hA _, hval _⟩
  refine hG.subset ?_
  rintro T ⟨g, hg, hg', ho, ho', hT⟩ v
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.map g.symm, T.injective ?_⟩
    rw [hT, ← hL]
    refine congrArg (radicalClass o A) (Skein.FramedLink.ext ?_)
    rw [Skein.FramedLink.coe_map hg g.injective ho,
      Skein.FramedLink.coe_map hg' g.symm.injective ho', image_image]
    simp
  · rintro ⟨L, rfl⟩
    exact ⟨L.map g, (hT L).symm⟩

end Manifold

/-! ### The quantum representation -/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S]
  (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- **From the skein module modulo the radical to the operator space.**  If the
orientation-preserving diffeomorphisms of the thickened punctured surface act through finitely
many operators on its skein module divided by the radical, then the quantum representation of
the mapping classes that preserve the colours has finite image: the operator space is a
quotient of the skein module divided by the radical, and the action of a mapping class is
induced by the action of the diffeomorphism `f × id`, for a representative `f`. -/
theorem finite_setOf_rep_of_finite
    (h : {T : (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
          radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) ≃ₗ[ℂ]
        (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
          radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) |
      ∃ g : punctured P × ℝ ≃ₜ punctured P × ℝ,
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ g ∧
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ g.symm ∧
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
          (Skein.thickenedOrientation (o.restrictOpens (punctured P))) g ∧
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
          (Skein.thickenedOrientation (o.restrictOpens (punctured P))) g.symm ∧
        ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          T (radicalClass (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A L) =
            radicalClass (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A
              (L.map g)}.Finite) :
    {T | ∃ (φ : Surface.Mod o P) (hφ : PreservesColours d φ),
      rep o P A c d φ hφ = T}.Finite := by
  classical
  -- the projection of the skein module modulo the radical onto the operator space
  let π : (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) →ₗ[ℂ]
      OperatorSpace o P A c d :=
    (radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A).liftQ
      (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d).mkQ
      fun x hx => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left hx)
  have hπ : ∀ L, π (radicalClass (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
      A L) = OperatorSpace.mk o P A c d L := fun L => rfl
  have hπs : Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨(radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A).mkQ x, rfl⟩
  refine (h.image fun T => if hT : ∃ U : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
    ∀ v, U (π v) = π (T v) then hT.choose else LinearEquiv.refl ℂ _).subset ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have hf := f.2
  have h1 := contMDiff_thickenedHomeo (f : S ≃ₜ S) hf.2 hf.1.1.1
  have h3 := preserves_thickenedHomeo o (f : S ≃ₜ S) hf.2 hf.1.1.1 hf.1.1.2.2
  obtain ⟨T, hT⟩ := exists_linearEquiv_radicalClass
    (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A
    (thickenedHomeo (f : S ≃ₜ S) hf.2) h1
    (contMDiff_thickenedHomeo_symm (f : S ≃ₜ S) hf.2 hf.1.1.2.1) h3
    (preserves_thickenedHomeo_symm hf)
  have hU : ∀ v, rep o P A c d _ hφ (π v) = π (T v) := by
    have hcomp : (rep o P A c d _ hφ).toLinearMap ∘ₗ π = π ∘ₗ T.toLinearMap := by
      refine LinearMap.ext_on_range (span_range_radicalClass _ A) fun L => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hT, hπ, hπ]
      exact rep_mk_of_shadow hφ f rfl ((shadow_eq_image_iff (f : S ≃ₜ S) hf.2 L _).2
        (Skein.FramedLink.coe_map h1 (thickenedHomeo (f : S ≃ₜ S) hf.2).injective h3 L))
    exact fun v => LinearMap.congr_fun hcomp v
  have hex : ∃ U : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
      ∀ v, U (π v) = π (T v) := ⟨_, hU⟩
  refine ⟨T, ⟨thickenedHomeo (f : S ≃ₜ S) hf.2, h1,
    contMDiff_thickenedHomeo_symm (f : S ≃ₜ S) hf.2 hf.1.1.2.1, h3,
    preserves_thickenedHomeo_symm hf, hT⟩, ?_⟩
  dsimp only
  rw [dif_pos hex]
  refine LinearEquiv.ext fun y => ?_
  obtain ⟨v, rfl⟩ := hπs y
  rw [hex.choose_spec v, hU v]

/-- When `A ^ 4 = -1` the quantum representation of every mapping class that preserves the
colours is the identity: the operator space is spanned by the class of the empty link. -/
theorem setOf_rep_subset_singleton_of_pow_four (hA : (A : ℂ) ^ 4 = -1) :
    {T | ∃ (φ : Surface.Mod o P) (hφ : PreservesColours d φ), rep o P A c d φ hφ = T} ⊆
      {LinearEquiv.refl ℂ (OperatorSpace o P A c d)} := by
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have h1 : rep o P A c d _ hφ (OperatorSpace.mk o P A c d ∅) = OperatorSpace.mk o P A c d ∅ :=
    rep_mk_of_shadow hφ f rfl (by simp [shadow])
  exact LinearEquiv.toLinearMap_injective
    (OperatorSpace.eq_id_of_apply_mk_empty_of_pow_four o P c d hA
      (rep o P A c d _ hφ).toLinearMap h1)

/-- **Finite image at the levels 2, 3, 4 and 6, from the finite dimension.**  Let `r` be one
of `2`, `3`, `4`, `6` and `A` a primitive `4r`-th root of unity.  If the skein module of the
thickened punctured surface divided by the radical is finite-dimensional, then the quantum
representation of the mapping classes that preserve the colours has finite image: the Kauffman
bracket of a framed link of `ℝ³` has absolute value `1` at the primitive `12`-th roots of unity,
square absolute value `0` or `2 ^ c` at the primitive `16`-th roots, `c` the number of
components, and a power of `3` as square absolute value at the primitive `24`-th roots; at the
primitive `8`-th roots every mapping class acts by the identity. -/
theorem finite_setOf_rep_of_level {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    [Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A)] :
    {T | ∃ (φ : Surface.Mod o P) (hφ : PreservesColours d φ),
      rep o P A c d φ hφ = T}.Finite := by
  rcases hr with rfl | rfl | rfl | rfl
  · -- level 2: `A ^ 4 = -1`
    refine (finite_singleton _).subset (setOf_rep_subset_singleton_of_pow_four o P A c d ?_)
    have h8 : ((A : ℂ) ^ 4) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hA.pow_eq_one
    have hne : (A : ℂ) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    rcases sq_eq_one_iff.1 h8 with h | h
    · exact absurd h hne
    · exact h
  · -- level 3: the brackets have absolute value `1`
    have : NeZero (4 * 3) := ⟨by norm_num⟩
    refine finite_setOf_rep_of_finite o P A c d
      (finite_setOf_linearEquiv_radicalClass_of_le hA fun K => ⟨1, ?_, ?_⟩)
    · rw [norm_bracket_of_isPrimitiveRoot_twelve A hA K]
      norm_num
    · exact one_le_pow₀ (by norm_num)
  · -- level 4: the brackets have square absolute value `0` or `2 ^ c`
    have : NeZero (4 * 4) := ⟨by norm_num⟩
    refine finite_setOf_rep_of_finite o P A c d
      (finite_setOf_linearEquiv_radicalClass_of_le hA fun K => ?_)
    rcases normSq_bracket_of_isPrimitiveRoot_sixteen A hA K with h | h
    · refine ⟨0, ?_, by positivity⟩
      rw [← Complex.normSq_eq_norm_sq, h]
      norm_num
    · refine ⟨2 ^ K.numComponentsB, ?_, le_rfl⟩
      rw [← Complex.normSq_eq_norm_sq, h]
      norm_num
  · -- level 6: the brackets have a power of `3` as square absolute value
    have : NeZero (4 * 6) := ⟨by norm_num⟩
    refine finite_setOf_rep_of_finite o P A c d
      (finite_setOf_linearEquiv_radicalClass_of_pow hA (p := 3) (by norm_num) fun K => ?_)
    obtain ⟨a, ha⟩ := exists_normSq_bracket_eq_three_pow A hA K
    refine ⟨a, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, ha]
    norm_num

end Surface

end QuantumRep
