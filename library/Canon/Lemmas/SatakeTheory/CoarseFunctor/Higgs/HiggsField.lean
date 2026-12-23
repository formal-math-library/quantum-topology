import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Expansion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointFormRules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Residue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Shift

/-!
# The Higgs field of a covector of the stack of bundles

The residue forms of a covector at the points of an open set of the curve over which the bundle has
a section are the residues of one function on the open set with values in the Lie algebra.

## Main result

* `SatakeTheory.CoarseFunctor.exists_higgsField`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement.PuncturedDiscData
open scoped PowerSeries LaurentSeries TensorProduct

namespace SatakeTheory.CoarseFunctor

/-- Powers of the pole under a map that keeps it. -/
private theorem map_single_neg {k R R' : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {ψ : R⸨X⸩ →ₐ[k] R'⸨X⸩}
    (h : ψ (HahnSeries.single (-1) 1) = HahnSeries.single (-1) 1) (i : ℕ) :
    ψ (HahnSeries.single (-(i + 1 : ℤ)) 1) = HahnSeries.single (-(i + 1 : ℤ)) 1 := by
  have h1 (S : Type u) [CommRing S] : (HahnSeries.single (-(i + 1 : ℤ)) 1 : S⸨X⸩) =
      HahnSeries.single (-1) 1 ^ (i + 1) := by
    rw [HahnSeries.single_pow, one_pow]
    congr 1
    simp
  rw [h1, map_pow, h, h1]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {A B : CommAlgCat.{u} k} {f : A ⟶ B} {x : testScheme B ⟶ X}

/-- Expansions are compatible with maps of the discs. -/
theorem IsDiscExpansion.comp {R R' : CommAlgCat.{u} k} {q : B ⟶ R}
    {hq : ⊤ ≤ (testHom q ≫ x).left ⁻¹ᵁ V} {τ : B ⟶ CommAlgCat.of k (R : Type u)⟦X⟧}
    (h : IsDiscExpansion hV hs f q hq τ) {q' : B ⟶ R'} (hq' : ⊤ ≤ (testHom q' ≫ x).left ⁻¹ᵁ V)
    {φ : R ⟶ R'} (hφ : f ≫ q ≫ φ = f ≫ q') {ψ : (R : Type u)⟦X⟧ →ₐ[k] (R' : Type u)⟦X⟧}
    (hψ : algHomEquivSpec ψ ≫ (pointCover hq hV hs).discι =
      (pointCover hq' hV hs).discι ≫ X ◁ testHom φ) :
    IsDiscExpansion hV hs f q' hq' (τ ≫ CommAlgCat.ofHom ψ) := by
  refine (congrArg (· ≫ lift x (testHom f)) (testHom_comp τ (CommAlgCat.ofHom ψ))).trans
    ((Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec ψ ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X ◁ testHom (f ≫ q)) hψ).trans
        ((Category.assoc _ _ _).trans (congrArg ((pointCover hq' hV hs).discι ≫ ·) ?_))))))
  rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, Category.assoc, hφ]

variable [Algebra.FinitePresentation k H] [IsOpenImmersion (lift x (testHom f)).left]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme A)}
  {t : testScheme B ⟶ E.tot}

/-- Residue forms, in the frames given by a section, at points that differ by a nilpotent
function. -/
theorem exists_pointForm_map (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {R R' : CommAlgCat.{u} k} {q : B ⟶ R}
    {q' : B ⟶ R'} {hq : ⊤ ≤ (testHom q ≫ x).left ⁻¹ᵁ V} {hq' : ⊤ ≤ (testHom q' ≫ x).left ⁻¹ᵁ V}
    {τ : B ⟶ CommAlgCat.of k (R : Type u)⟦X⟧} {τ' : B ⟶ CommAlgCat.of k (R' : Type u)⟦X⟧}
    (h : IsDiscExpansion hV hs f q hq τ) (h' : IsDiscExpansion hV hs f q' hq' τ') {φ : R ⟶ R'}
    (hφ : f ≫ q ≫ φ = f ≫ q') {c : R'} (hc : IsNilpotent c)
    (hqc : ∀ b, c ∣ q'.hom b - φ.hom (q.hom b))
    (hqs : φ.hom (q.hom (curveValue x hx s)) + c = q'.hom (curveValue x hx s))
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R')}
    (e : MapOver (X ◁ testHom (f ≫ q)) P E) (e' : MapOver (X ◁ testHom (f ≫ q')) P' E)
    (g : MapOver (X ◁ testHom φ) P' P) (hg : g.hom ≫ e.hom = e'.hom) {σ : discOver k R ⟶ P.tot}
    {σ' : discOver k R' ⟶ P'.tot} (hσ : σ ≫ P.proj = (pointCover hq hV hs).discι)
    (hσ' : σ' ≫ P'.proj = (pointCover hq' hV hs).discι) (hσt : σ ≫ e.hom = testHom τ ≫ t)
    (hσt' : σ' ≫ e'.hom = testHom τ' ≫ t)
    {ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R P)}
    {ξ' : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R' P')}
    (hξ : ξ.IsExtension (bunHom φ g) ξ') :
    ∃ ψ : (R : Type u)⸨X⸩ →ₐ[k] (R' : Type u)⸨X⸩,
      (∀ n, c ^ (n + 1) = 0 → ψ (HahnSeries.single (-1) 1) =
        ∑ i ∈ Finset.range (n + 1), HahnSeries.single (-(i + 1 : ℤ)) ((-c) ^ i)) ∧
      ∀ v, pointForm hV hs hq' hσ' ξ' (tangentBaseChange ψ v) =
        φ.hom (pointForm hV hs hq hσ ξ v) := by
  obtain ⟨ψ, ψ', h1, h2, h3, h4⟩ := exists_shift φ.hom hc
  have hJ : IsNilpotent (Ideal.span {c}) := by
    obtain ⟨n, hn⟩ := hc
    exact ⟨n, by rw [Ideal.span_singleton_pow, hn]; simp⟩
  have hv (a) : curveValue _ hq a = q.hom (curveValue x hx a) := (map_curveValue rfl hx hq a).symm
  have hv' (a) : curveValue _ hq' a = q'.hom (curveValue x hx a) :=
    (map_curveValue rfl hx hq' a).symm
  have h5 (a) : curveValue _ hq' a - φ.hom (curveValue _ hq a) ∈ Ideal.span {c} := by
    rw [hv, hv', Ideal.mem_span_singleton]
    exact hqc _
  have h6 : PowerSeries.C (φ.hom (curveValue _ hq s)) + ψ PowerSeries.X =
      PowerSeries.C (curveValue _ hq' s) + PowerSeries.X := by
    rw [h3, hv, hv', ← hqs, map_add]
    ring
  obtain ⟨m, hm, -⟩ := exists_pointCover_hom hV hs hq hq' φ hJ h5 ψ ψ' h1 h2 h6
  have h7 : algHomEquivSpec ψ ≫ (pointCover hq hV hs).discι =
      (pointCover hq' hV hs).discι ≫ X ◁ testHom φ :=
    (congrArg (· ≫ (pointCover hq hV hs).discι) hm).symm.trans m.disc_comp
  refine ⟨ψ', h4, pointForm_map hV hs hq hσ ξ hq' φ hJ h5 ψ ψ' h1 h2 h6 g hσ' ?_ hξ⟩
  refine e.isPullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (σ' ≫ ·) hg).trans (hσt'.trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (algHomEquivSpec ψ ≫ ·) hσt)).symm)))
    rw [h'.unique (h.comp hq' hφ h7)]
    exact (congrArg (· ≫ t) (testHom_comp τ (CommAlgCat.ofHom ψ))).trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (σ' ≫ ·) g.isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X ◁ testHom φ) hσ').trans
        (h7.symm.trans ((Category.assoc _ _ _).trans
          (congrArg (algHomEquivSpec ψ ≫ ·) hσ)).symm))))

/-- **The residue forms at the points of an open set** over which the bundle has a section are the
coefficients of the expansions of that at the universal point. -/
theorem pointForm_single (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    {ζ : ∀ ⦃y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj⦄, (bunPoint A E ⟶ y) →
      Covector y}
    (hζ : ∀ ⦃y z⦄ (m : bunPoint A E ⟶ y) (n : y ⟶ z), (ζ m).IsExtension n (ζ (m ≫ n)))
    (ht : t ≫ E.proj = lift x (testHom f)) {q : B ⟶ B} (hq : q = 𝟙 B)
    {hx₀ : ⊤ ≤ (testHom q ≫ x).left ⁻¹ᵁ V} {τ₀ : B ⟶ CommAlgCat.of k (B : Type u)⟦X⟧}
    (h₀ : IsDiscExpansion hV hs f q hx₀ τ₀)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme B)}
    (e : MapOver (X ◁ testHom (f ≫ q)) P E) {σ₀ : discOver k B ⟶ P.tot}
    (hσ₀ : σ₀ ≫ P.proj = (pointCover hx₀ hV hs).discι) (hσt₀ : σ₀ ≫ e.hom = testHom τ₀ ≫ t)
    {y : B ⟶ A} (hfy : f ≫ y = 𝟙 A) {hy : ⊤ ≤ (testHom y ≫ x).left ⁻¹ᵁ V}
    {τ : B ⟶ CommAlgCat.of k (A : Type u)⟦X⟧} (h : IsDiscExpansion hV hs f y hy τ)
    {σ : discOver k A ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hy hV hs).discι)
    (hσt : σ = testHom τ ≫ t) (ξ : tangentSpace k H k) (n : ℕ) :
    pointForm hV hs hy hσ (ζ (𝟙 _)) ((HahnSeries.single (-(n + 1 : ℤ)) 1 : (A : Type u)⸨X⸩) •
      tangentBaseChange (Algebra.ofId k _) ξ) = PowerSeries.coeff n (τ.hom (pointForm hV hs hx₀ hσ₀
        (ζ (bunHom _ e)) ((HahnSeries.single (-1) 1 : (B : Type u)⸨X⸩) •
          tangentBaseChange (Algebra.ofId k _) ξ))) := by
  subst hq
  let I : Ideal (A : Type u)⟦X⟧ := Ideal.span {PowerSeries.X ^ (n + 1)}
  let R : CommAlgCat.{u} k := CommAlgCat.of k ((A : Type u)⟦X⟧ ⧸ I)
  let mk : CommAlgCat.of k (A : Type u)⟦X⟧ ⟶ R := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let φ : B ⟶ R := τ ≫ mk
  let q' : B ⟶ R := y ≫ f ≫ φ
  have hq' : ⊤ ≤ (testHom q' ≫ x).left ⁻¹ᵁ V := fun p _ => hx
    (trivial : (testHom q').left p ∈ (⊤ : (testScheme B).left.Opens))
  obtain ⟨τ', h'⟩ := exists_isDiscExpansion hV hs f q' hq'
  let g := MapOver.ofPullback P (X ◁ testHom φ)
  have hyf : f ≫ q' = f ≫ φ := by rw [← Category.assoc f y, hfy, Category.id_comp]
  let e' : MapOver (X ◁ testHom (f ≫ q')) (P.pullback (X ◁ testHom φ)) E := g.compOver e (by
    rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, Category.assoc, Category.id_comp, hyf])
  let g' : MapOver (X ◁ testHom (f ≫ φ)) (P.pullback (X ◁ testHom φ)) E := g.compOver e (by
    rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, Category.assoc, Category.id_comp])
  let e₀ : MapOver (X ◁ testHom (f ≫ y)) E E := MapOver.idMap E (by
    rw [hfy, testHom_id, MonoidalCategory.whiskerLeft_id])
  let σ' : discOver k R ⟶ (P.pullback (X ◁ testHom φ)).tot := e'.isPullback.lift (testHom τ' ≫ t)
    (pointCover hq' hV hs).discι ((Category.assoc _ _ _).trans ((congrArg (testHom τ' ≫ ·) ht).trans
      h'))
  have hσ' : σ' ≫ (P.pullback (X ◁ testHom φ)).proj = (pointCover hq' hV hs).discι :=
    e'.isPullback.lift_snd _ _ _
  have hσt' : σ' ≫ e'.hom = testHom τ' ≫ t := e'.isPullback.lift_fst _ _ _
  have hm : 𝟙 (bunPoint A E) ≫ bunHom (f ≫ φ) g' = bunHom (f ≫ 𝟙 B) e ≫ bunHom φ g :=
    (Category.id_comp _).trans (BunPoint.Hom.ext
      ((congrArg (· ≫ φ) (Category.comp_id f)).symm) rfl)
  let δ : R := mk.hom PowerSeries.X
  have hδ : δ ^ (n + 1) = 0 := (map_pow mk.hom _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have hC (b : B) : q'.hom b = mk.hom (PowerSeries.C (y.hom b)) := by
    refine congrArg mk.hom ((h.apply_parameter (y.hom b)).trans (congrArg PowerSeries.C ?_))
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hfy) (y.hom b)
  have hd (b : B) : -δ ∣ q'.hom b - φ.hom ((𝟙 B : B ⟶ B).hom b) := by
    have h1 : (PowerSeries.X : (A : Type u)⟦X⟧) ∣ PowerSeries.C (y.hom b) - τ.hom b := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, h.constantCoeff, sub_self]
    rw [hC]
    exact (neg_dvd (a := δ)).2 ((map_dvd mk.hom h1).trans (map_sub mk.hom _ _).dvd)
  have hX : φ.hom ((𝟙 B : B ⟶ B).hom (curveValue x hx s)) + -δ = q'.hom (curveValue x hx s) := by
    rw [hC]
    exact (congrArg (· + -δ) ((congrArg mk.hom (h.apply_coordinate hx)).trans
      (map_add mk.hom _ _))).trans (add_neg_cancel_right _ _)
  obtain ⟨ψ, h1, h2⟩ := exists_pointForm_map hx h₀ h' (φ := φ) (by rw [Category.id_comp, hyf])
    ⟨n + 1, (neg_pow δ (n + 1)).trans (by rw [hδ, mul_zero])⟩ hd hX e e' g rfl hσ₀ hσ' hσt₀ hσt'
    (hζ (bunHom _ e) (bunHom φ g))
  obtain ⟨ψ', h3, h4⟩ := exists_pointForm_map hx h h' (c := 0) (φ := f ≫ φ) rfl IsNilpotent.zero
    (fun b => zero_dvd_iff.2 (sub_self _)) (add_zero _) e₀ e' g' (Category.comp_id _) hσ hσ'
    ((Category.comp_id _).trans hσt) hσt' (hm ▸ hζ (𝟙 _) (bunHom (f ≫ φ) g'))
  have h5 : ψ' (HahnSeries.single (-1) 1) = HahnSeries.single (-1) 1 := by
    rw [h3 0 (by simp)]
    simp
  let a (i : ℕ) : A := pointForm hV hs hy hσ (ζ (𝟙 _))
    ((HahnSeries.single (-(i + 1 : ℤ)) 1 : (A : Type u)⸨X⸩) •
      tangentBaseChange (Algebra.ofId k _) ξ)
  have h6 := h2 ((HahnSeries.single (-1) 1 : (B : Type u)⸨X⸩) •
    tangentBaseChange (Algebra.ofId k _) ξ)
  set b : B := pointForm hV hs hx₀ hσ₀ (ζ (bunHom _ e)) ((HahnSeries.single (-1) 1 :
    (B : Type u)⸨X⸩) • tangentBaseChange (Algebra.ofId k _) ξ)
  have h7 : mk.hom (τ.hom b) =
      mk.hom (∑ i ∈ Finset.range (n + 1), PowerSeries.X ^ i * PowerSeries.C (a i)) := by
    have h8 (i : ℕ) : (HahnSeries.single (-(i + 1 : ℤ)) ((- -δ) ^ i) : (R : Type u)⸨X⸩) =
        (laurentConst R).hom (δ ^ i) * HahnSeries.single (-(i + 1 : ℤ)) 1 := by
      have h9 : (laurentConst R).hom (δ ^ i) = HahnSeries.single 0 (δ ^ i) :=
        HahnSeries.ofPowerSeries_C _
      rw [h9, HahnSeries.single_mul_single, zero_add, mul_one, neg_neg]
    refine h6.symm.trans ?_
    rw [tangentBaseChange_smul, h1 n ((neg_pow δ (n + 1)).trans (by rw [hδ, mul_zero])),
      tangentBaseChange_comp, Algebra.comp_ofId, Finset.sum_smul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h8, mul_smul, pointForm_smul]
    have h9 := h4 ((HahnSeries.single (-(i + 1 : ℤ)) 1 : (A : Type u)⸨X⸩) •
      tangentBaseChange (Algebra.ofId k _) ξ)
    rw [tangentBaseChange_smul, map_single_neg h5, tangentBaseChange_comp, Algebra.comp_ofId] at h9
    rw [h9]
    refine Eq.trans (congrArg₂ (· * ·) (map_pow mk.hom _ _).symm (congrArg mk.hom
      ((h.apply_parameter (a i)).trans (congrArg PowerSeries.C ?_)))) (map_mul mk.hom _ _).symm
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hfy) (a i)
  have h8 := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 h7)) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero, map_sum, Finset.sum_eq_single n] at h8
  · rw [h8]
    simp [a]
  · exact fun i _ hi => by simp [hi.symm]
  · simp

variable (hV hs f) in
omit [IsOpenImmersion (lift x (testHom f)).left] in
/-- **The Higgs field of a covector** of the stack of bundles on an open of the curve over which the
bundle has a section: its residues are the residue forms of the covector. -/
theorem exists_higgsField [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {ι Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']
    {D : CellDatum k H ι Y Y'} {n : ℕ} {M : WeightRep D.torus n} [Finite ι] [Module.Finite ℤ Y]
    (hG : IsReductive k H)
    (hM : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => M.c p.1 p.2) = ⊤)
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) [IsOpenImmersion (lift x (testHom f)).left]
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme A)}
    (ζ : ∀ ⦃y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj⦄, (bunPoint A E ⟶ y) →
      Covector y)
    (hζ : ∀ ⦃y z⦄ (m : bunPoint A E ⟶ y) (n : y ⟶ z), (ζ m).IsExtension n (ζ (m ≫ n)))
    {t : testScheme B ⟶ E.tot} (ht : t ≫ E.proj = lift x (testHom f)) :
    ∃ v : tangentSpace k H B, ∀ (y : B ⟶ A) (_ : f ≫ y = 𝟙 A)
      (hy : ⊤ ≤ (testHom y ≫ x).left ⁻¹ᵁ V) (τ : B ⟶ CommAlgCat.of k (A : Type u)⟦X⟧)
      (_ : IsDiscExpansion hV hs f y hy τ) (σ : discOver k A ⟶ E.tot)
      (hσ : σ ≫ E.proj = (pointCover hy hV hs).discι) (_ : σ = testHom τ ≫ t)
      (w : tangentSpace k H (A : Type u)⸨X⸩), pointForm hV hs hy hσ (ζ (𝟙 _)) w =
        (M.tangentMat (integral (tangentBaseChange τ.hom v)) * M.tangentMat w).trace.coeff
          (-1) := by
  have hx₀ : ⊤ ≤ (testHom (𝟙 B) ≫ x).left ⁻¹ᵁ V := fun p _ => hx
    (trivial : (testHom (𝟙 B)).left p ∈ (⊤ : (testScheme B).left.Opens))
  obtain ⟨τ₀, h₀⟩ := exists_isDiscExpansion hV hs f (𝟙 B) hx₀
  let e := MapOver.ofPullback E (X ◁ testHom (f ≫ 𝟙 B))
  let σ₀ : discOver k B ⟶ (E.pullback (X ◁ testHom (f ≫ 𝟙 B))).tot := e.isPullback.lift
    (testHom τ₀ ≫ t) (pointCover hx₀ hV hs).discι ((Category.assoc _ _ _).trans
      ((congrArg (testHom τ₀ ≫ ·) ht).trans h₀))
  have hσ₀ : σ₀ ≫ (E.pullback (X ◁ testHom (f ≫ 𝟙 B))).proj = (pointCover hx₀ hV hs).discι :=
    e.isPullback.lift_snd _ _ _
  have hσt₀ : σ₀ ≫ e.hom = testHom τ₀ ≫ t := e.isPullback.lift_fst _ _ _
  let θ : tangentSpace k H k →ₗ[k] B :=
    { toFun := fun ξ => pointForm hV hs hx₀ hσ₀ (ζ (bunHom _ e))
        ((HahnSeries.single (-1) 1 : (B : Type u)⸨X⸩) • tangentBaseChange (Algebra.ofId k _) ξ)
      map_add' := fun v w => by rw [tangentBaseChange_add, smul_add, map_add]
      map_smul' := fun a v => by
        have h1 : Algebra.ofId k (B : Type u)⸨X⸩ a = (laurentConst B).hom (algebraMap k B a) :=
          ((laurentConst B).hom.commutes a).symm
        rw [tangentBaseChange_smul, smul_comm, h1, pointForm_smul, Algebra.smul_def,
          RingHom.id_apply] }
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace hM θ
  refine ⟨v, fun y hfy hy τ h σ hσ hσt w => ?_⟩
  refine DFunLike.congr_fun (tangentSpace_addMonoidHom_ext (D := D)
    (F := pointForm hV hs hy hσ (ζ (𝟙 _))) (G := AddMonoidHom.mk' (fun w =>
      (M.tangentMat (integral (tangentBaseChange τ.hom v)) * M.tangentMat w).trace.coeff (-1))
        fun v w => by rw [map_add, mul_add, Matrix.trace_add, HahnSeries.coeff_add]) (fun w => ?_)
          fun m a ξ => ?_) w
  · refine (pointForm_integral hV hs hy hσ _ w).trans ?_
    rw [AddMonoidHom.mk'_apply, integral, integral, M.trace_tangentBaseChange]
    exact ((PowerSeries.coeff_coe _ _).trans (if_pos (by omega))).symm
  · have h1 : (HahnSeries.single (-(m + 1 : ℤ)) a : (A : Type u)⸨X⸩) =
        (laurentConst A).hom a * HahnSeries.single (-(m + 1 : ℤ)) 1 := by
      have h2 : (laurentConst A).hom a = HahnSeries.single 0 a := HahnSeries.ofPowerSeries_C _
      rw [h2, HahnSeries.single_mul_single, zero_add, mul_one]
    have h2 : tangentBaseChange (Algebra.ofId k (A : Type u)⸨X⸩) ξ =
        integral (tangentBaseChange (Algebra.ofId k (A : Type u)⟦X⟧) ξ) := by
      rw [integral, tangentBaseChange_comp, Algebra.comp_ofId]
    have h3 : (M.tangentMat (tangentBaseChange τ.hom v) *
        M.tangentMat (tangentBaseChange (Algebra.ofId k (A : Type u)⟦X⟧) ξ)).trace =
          τ.hom (θ ξ) := by
      have h3 : Algebra.ofId k (A : Type u)⟦X⟧ = τ.hom.comp (Algebra.ofId k B) :=
        AlgHom.ext fun a => (τ.hom.commutes a).symm
      rw [hv, h3, ← tangentBaseChange_comp, M.trace_tangentBaseChange]
      rfl
    have h4 : (-1 : ℤ) = m + -(m + 1) := by ring
    refine Eq.trans (b := a * PowerSeries.coeff m (τ.hom (θ ξ))) ?_ ?_
    · rw [h1, mul_smul, pointForm_smul]
      exact congrArg (a * ·) (pointForm_single hx hζ ht rfl h₀ e hσ₀ hσt₀ hfy h hσ hσt ξ m)
    · rw [AddMonoidHom.mk'_apply, h2, map_smul, Matrix.mul_smul, Matrix.trace_smul, integral,
        integral, M.trace_tangentBaseChange, smul_eq_mul, h4, HahnSeries.coeff_single_mul_add, h3]
      exact congrArg (a * ·) (HahnSeries.ofPowerSeries_apply_coeff _ _).symm

end SatakeTheory.CoarseFunctor

end
