import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Transversal.ChartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Transversal.SlicePresentation
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.SliceBound

/-!
# One degree beyond the strict bound on a product chart of an orbit and a slice

Let the functions of an affine open be the polynomials in coordinates along an orbit of dimension
`d` and along a slice, with triangular nilpotent fields along the orbit on the sections of a
coherent D-module. Let the module have no maps to modules on a closed set containing the zero
section of the slice, and let the modules over the slice spanned by generators killed along the
orbit have only split surjections onto them with kernel torsion along the slice. Then on a subset
of the zero section of dimension at most `e` in the part of dimension `n` the extensions by `O`
with supports vanish below `n + d - 2 e + 2`.

## Main results

* `LanglandsSatake.vanishBelow_of_slice_succ`: the bound.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

universe u

open CategoryTheory Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement Monodromic Semipurity
  SatakePackage.Semipurity

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {d p : ℕ}
  (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M)
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (hlat : IsLatticeModule (functionOperators X U) (fun a => (sliceField e hU (Sum.inl a)).1)
    ((sectionsAt U).obj M))
  {r : ℕ} {s : Fin r → sectionsModule X M U}
  (hgen : Submodule.span (differentialOperatorsOn X U) (Set.range s) = ⊤)
  (hkill : ∀ a i, (sliceField e hU (Sum.inl a)).1 • s i = 0)
  {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀] {m₀ : Fin r → M₀}
  (hm₀ : Submodule.span (WeylAlgebra k (Fin p)) (Set.range m₀) = ⊤)
  (hrel : ∀ P : Fin r → WeylAlgebra k (Fin p), ∑ a, P a • m₀ a = 0 ↔
    ∑ a, sliceWeylHom e hU (P a) • s a = 0)
  (hM₀ : ∀ (N : Type u) [AddCommGroup N] [Module (WeylAlgebra k (Fin p)) N],
    (∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
      ∀ g : M₀ →ₗ[WeylAlgebra k (Fin p)] N, g = 0)
  (hsplit : ∀ (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
    (q : E →ₗ[WeylAlgebra k (Fin p)] M₀), Function.Surjective q →
      (∀ l, ∀ y ∈ LinearMap.ker q,
        ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
      ∃ t : M₀ →ₗ[WeylAlgebra k (Fin p)] E, q ∘ₗ t = LinearMap.id)

include hM hlat hgen hkill hm₀ hrel hM₀ hsplit in
/-- The bound on a coordinate subspace inside `σ = 0` of a basic open on which some of the
coordinates show the derivatives along the orbit to be independent. -/
theorem subsingleton_ext_of_slice_minor_succ {W : X.left.Opens} {g : Γ(X.left, U)}
    (hg : W = X.left.basicOpen g) (hWU : W ≤ U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (S : Fin d ↪ Fin n)
    (hdet : IsUnit (Matrix.of fun a i =>
      vectorFieldDerivation (restrictVectorField hWU (sliceField e hU (Sum.inl a)))
        (c.coord (S i))).det)
    {m : ℕ} (emb : Fin m ↪ Fin n) {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (W : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (emb j))))
    (hσY : ∀ l, restrictSections X hWU (e (MvPolynomial.X (Sum.inr l))) ∈
      Ideal.span (Set.range fun j => c.coord (emb j)))
    {q : ℕ} (hq : q + n ≤ 2 * m + d + 1) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q) := zeta% clean% by
  subst hg
  have hW : IsAffineOpen (X.left.basicOpen g) := hU.basicOpen g
  have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (k := k) hW
  have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) :=
    Algebra.FiniteType.isNoetherianRing k _
  let v' : Fin d → vectorFields X (X.left.basicOpen g) := fun a =>
    restrictVectorField hWU (sliceField e hU (Sum.inl a))
  let ρ' : WeylAlgebra k (Fin p) →ₐ[k] differentialOperatorsOn X (X.left.basicOpen g) :=
    (restrictOperators X hWU).comp (sliceWeylHom e hU)
  refine Transversal.subsingleton_ext_of_transversal_vectorFields_succ hW c (v := fun a => (v' a).1)
    (θ := fun a => (vectorFieldDerivation (v' a)).restrictScalars ℤ)
    (fun a x => (vectorField_mul_mulOn (v' a) x).trans (add_comm _ _))
    (fun a => vectorField_mem_orderLT hW c (v' a))
    (fun a b => bracket_mem_range_restrict hWU (fun a => sliceField e hU (Sum.inl a))
      (sliceField_bracket_mem_range hU e a b))
    S hdet ρ' (σ := fun l => restrictSections X hWU (e (MvPolynomial.X (Sum.inr l))))
    (fun l => ?_)
    (ε := fun l =>
      ⇑(vectorFieldDerivation (restrictVectorField hWU (sliceField e hU (Sum.inr l)))))
    (fun l a => ?_) (fun l b => ?_) (fun a l => ?_) (hM.basicOpen hU g)
    (isLatticeModule_basicOpen hM hU hlat g rfl hWU) emb hY hYeq hσY
    (fun i => restrictModule X M hWU (s i))
    (span_range_restrictModule_eq_top hU hM.1 hgen g) (fun a i => ?_) hm₀ (fun P hP => ?_)
    (fun y hy => ?_) hM₀ (fun E _ _ q' hq' hN => hsplit E q' hq' fun l y hy => hN l y hy) hq
  · exact (congrArg (restrictOperators X hWU) (sliceWeylHom_X e hU l)).trans
      (restrictOperators_mulOn hWU _)
  · have hD : ρ' (WeylAlgebra.D l) = (restrictVectorField hWU (sliceField e hU (Sum.inr l))).1 :=
      congrArg (restrictOperators X hWU) (sliceWeylHom_D e hU l)
    exact ((congrArg (· * mulOn X _ a) hD).trans
      ((vectorField_mul_mulOn _ a).trans (add_comm _ _))).trans
        (congrArg (fun P => mulOn X _ a * P + _) hD.symm)
  · have h : ρ' (WeylAlgebra.D l) * (v' b).1 - (v' b).1 * ρ' (WeylAlgebra.D l) = 0 :=
      sub_eq_zero.2 ((commute_sliceWeylHom e hU _ b).map (restrictOperators X hWU)).eq
    exact h.symm ▸ zero_mem _
  · refine (vectorFieldDerivation_restrict hWU (sliceField e hU (Sum.inl a)) _).trans ?_
    rw [vectorFieldDerivation_sliceField_coord, if_neg (by simp), map_zero]
  · exact (restrictModule_smul X M hWU _ _).symm.trans
      ((congrArg (restrictModule X M hWU) (hkill a i)).trans (map_zero _))
  · exact (Finset.sum_congr rfl fun a _ => (restrictModule_smul X M hWU _ _).symm).trans
      ((map_sum (restrictModule X M hWU) _ _).symm.trans
        ((congrArg _ ((hrel P).1 hP)).trans (map_zero _)))
  · exact Transversal.mem_span_relations_restrict hU e hkill hrel hM.1 g y hy

include hM hlat hgen hkill hm₀ hrel hM₀ hsplit in
/-- The bound on a coordinate subspace inside `σ = 0` of a basic open. -/
theorem vanishBelow_coordinateSubspace_of_slice_succ {V : X.left.Opens} {g : Γ(X.left, U)}
    (hg : V = X.left.basicOpen g) {n : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {m : ℕ}
    (emb : Fin m ↪ Fin n) {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (V : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (emb j))))
    (hσY : ∀ (h : V ≤ U) l, restrictSections X h (e (MvPolynomial.X (Sum.inr l))) ∈
      Ideal.span (Set.range fun j => c.coord (emb j)))
    {b : ℕ} (hb : b + n ≤ 2 * m + d + 2) : VanishBelow M (structureModule X) b Y := by
  classical
  subst hg
  have hV : IsAffineOpen (X.left.basicOpen g) := hU.basicOpen g
  have hVU := X.left.basicOpen_le g
  let θ : Matrix (Fin d) (Fin n) Γ(X.left, X.left.basicOpen g) := Matrix.of fun a l =>
    vectorFieldDerivation (restrictVectorField hVU (sliceField e hU (Sum.inl a))) (c.coord l)
  let J : Matrix (Fin n) (Fin d) Γ(X.left, X.left.basicOpen g) := Matrix.of fun l b =>
    c.deriv l (restrictSections X hVU (e (MvPolynomial.X (Sum.inl b))))
  have hθJ : θ * J = 1 := by
    ext a b
    have h := vectorFieldDerivation_restrict hVU (sliceField e hU (Sum.inl a))
      (e (MvPolynomial.X (Sum.inl b)))
    rw [vectorFieldDerivation_sliceField_coord, apply_ite (restrictSections X hVU), map_one,
      map_zero] at h
    rw [Matrix.one_apply]
    refine Eq.trans ?_ (h.trans (if_congr Sum.inl_injective.eq_iff rfl rfl))
    conv_rhs => rw [c.derivation_eq_sum (vectorFieldDerivation
      (restrictVectorField hVU (sliceField e hU (Sum.inl a))))]
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hspan := span_minors_eq_top θ J (hθJ ▸ by rw [Matrix.det_one]; exact isUnit_one)
  let O : (Fin d ↪ Fin n) → X.left.Opens := fun S => X.left.basicOpen (θ.submatrix id S).det
  refine subsingleton_ext_of_openCover O hY (fun y hy => ?_) fun t ht => ?_
  · have hyV : y ∈ X.left.basicOpen g := (hYeq ▸ hy).1
    have := (hV.iSup_basicOpen_eq_self_iff).2 hspan
    obtain ⟨f, hf⟩ := Opens.mem_iSup.1 (this.ge hyV)
    obtain ⟨_, S, rfl⟩ := f
    exact Set.mem_iUnion.2 ⟨S, hf⟩
  let f := ∏ S ∈ t, (θ.submatrix id S).det
  have hfle : ∀ S ∈ t, X.left.basicOpen f ≤ O S := fun S hS => by
    obtain ⟨u, hu⟩ :=
      Finset.dvd_prod_of_mem (fun S : Fin d ↪ Fin n => (θ.submatrix id S).det) hS
    rw [show f = (θ.submatrix id S).det * u from hu, Scheme.basicOpen_mul]
    exact inf_le_left
  let W := X.left.basicOpen f
  have hWV : W ≤ X.left.basicOpen g := X.left.basicOpen_le f
  have hinf : ∀ s : Finset (Fin d ↪ Fin n),
      X.left.basicOpen (∏ S ∈ s, (θ.submatrix id S).det) = X.left.basicOpen g ⊓ s.inf O := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.inf_empty, inf_top_eq]
      exact Scheme.basicOpen_of_isUnit _ isUnit_one
    | insert S s hS ih =>
      rw [Finset.prod_insert hS, Scheme.basicOpen_mul, ih, Finset.inf_insert]
      exact inf_left_comm _ _ _
  let := restrictionAlgebra X hWV
  have := isScalarTower_restriction X hWV
  have : IsLocalization.Away f Γ(X.left, W) := hV.isLocalization_basicOpen f
  let c' := c.localization (Submonoid.powers f) Γ(X.left, W)
  have hYW : (↑(t.inf O) : Set X.left) ∩ Y =
      (W : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c'.coord (emb j))) := by
    have hW' : (W : Set X.left) = (X.left.basicOpen g : Set X.left) ∩ ↑(t.inf O) :=
      (congrArg (fun V : X.left.Opens => (V : Set X.left)) (hinf t)).trans (Opens.coe_inf _ _)
    have hres : ∀ j, X.left.basicOpen (c'.coord (emb j)) =
        W ⊓ X.left.basicOpen (c.coord (emb j)) := fun j => Scheme.basicOpen_res _ _ _
    ext y
    simp only [hres, hW', Opens.coe_inf, hYeq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, hU', hn⟩
      exact ⟨⟨hU', ht⟩, fun ⟨j, hj⟩ => hn ⟨j, hj.2⟩⟩
    · rintro ⟨⟨hU', ht⟩, hn⟩
      exact ⟨ht, hU', fun ⟨j, hj⟩ => hn ⟨j, ⟨hU', ht⟩, hj⟩⟩
  intro hZ q hq
  obtain ⟨S, hS⟩ := ht
  have hminor : IsUnit (restrictSections X hWV (θ.submatrix id S).det) := by
    have h1 : IsUnit (restrictSections X (X.left.basicOpen_le (θ.submatrix id S).det)
        (θ.submatrix id S).det) := X.left.toRingedSpace.isUnit_res_basicOpen _
    rw [← restrictSections_restrictSections X (X.left.basicOpen_le (θ.submatrix id S).det)
      (hfle S hS)]
    exact h1.map _
  obtain ⟨g', hg'⟩ := hU.basicOpen_basicOpen_is_basicOpen g f
  refine subsingleton_ext_of_slice_minor_succ hU e hM hlat hgen hkill hm₀ hrel hM₀ hsplit hg'.symm
    (hWV.trans hVU) c' S ?_ emb hZ hYW (fun l => ?_) ?_
  · rw [AlgHom.map_det] at hminor
    convert hminor using 2
    ext a i
    exact vectorFieldDerivation_restrict hWV
      (restrictVectorField hVU (sliceField e hU (Sum.inl a))) (c.coord (S i))
  · rw [← restrictSections_restrictSections X hVU hWV]
    have h := Ideal.mem_map_of_mem (restrictSections X hWV) (hσY hVU l)
    rwa [Ideal.map_span, ← Set.range_comp] at h
  · omega

omit hlat hgen hm₀ hrel hM₀ hsplit hM [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hkill in
/-- The derivatives along the orbit kill the span over the slice of sections they kill. -/
theorem sliceField_smul_span_eq_zero
    (a : Fin d) {x : sectionsModule X M U}
    (hx : x ∈ letI : Module (WeylAlgebra k (Fin p)) (sectionsModule X M U) :=
        Module.compHom (sectionsModule X M U) (sliceWeylHom e hU).toRingHom
      Submodule.span (WeylAlgebra k (Fin p)) (Set.range s)) :
    (sliceField e hU (Sum.inl a)).1 • x = 0 := by
  let : Module (WeylAlgebra k (Fin p)) (sectionsModule X M U) :=
    Module.compHom (sectionsModule X M U) (sliceWeylHom e hU).toRingHom
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hkill a i
  | zero => exact smul_zero _
  | add y z _ _ h h' =>
    exact (smul_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (add_zero _))
  | smul P y _ h =>
    change (sliceField e hU (Sum.inl a)).1 • sliceWeylHom e hU P • y = 0
    exact (smul_smul _ _ _).trans ((congrArg (· • y) (commute_sliceWeylHom e hU P a).eq.symm).trans
      ((mul_smul _ _ _).trans ((congrArg _ h).trans (smul_zero _))))

omit hlat hgen hkill hm₀ hrel hM₀ hsplit hM [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
variable (M) in
/-- The modules along the slice spanned by generators killed along the orbit have only split
surjections onto them with kernel torsion along the slice. -/
def SliceSplits : Prop :=
  ∀ (r : ℕ) (s : Fin r → sectionsModule X M U),
    Submodule.span (differentialOperatorsOn X U) (Set.range s) = ⊤ →
    (∀ a i, (sliceField e hU (Sum.inl a)).1 • s i = 0) →
    letI : Module (WeylAlgebra k (Fin p)) (sectionsModule X M U) :=
      Module.compHom (sectionsModule X M U) (sliceWeylHom e hU).toRingHom
    ∀ (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
      (q : E →ₗ[WeylAlgebra k (Fin p)] ↥(Submodule.span (WeylAlgebra k (Fin p)) (Set.range s))),
      Function.Surjective q →
        (∀ l, ∀ y ∈ LinearMap.ker q,
          ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∃ t, q ∘ₗ t = LinearMap.id

omit hlat hgen hkill hm₀ hrel hM₀ hsplit in
include hU in
/-- **One degree beyond the strict bound on a product chart.** -/
theorem vanishBelow_of_slice_succ [NoetherianSpace X.left] (hM : IsCoherentDModule M)
    (hUc : ∀ A : X.left.Opens, IsAffineOpen A → IsCompact ((A ⊓ U : X.left.Opens) : Set X.left))
    {v : Fin d → vectorFields X U}
    (hvσ : ∀ a l, vectorFieldDerivation (v a) (e (MvPolynomial.X (Sum.inr l))) = 0)
    (hvz : ∀ a, vectorFieldDerivation (v a) (e (MvPolynomial.X (Sum.inl a))) = 1)
    (hvz' : ∀ a b, b < a → vectorFieldDerivation (v a) (e (MvPolynomial.X (Sum.inl b))) = 0)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (hnil : ∀ a, ∀ m : sectionsModule X M U, ∃ N : ℕ, (v a).1 ^ N • m = 0)
    {C : Set X.left} (hC : IsClosed C)
    (hσC : ∀ x ∈ U, (∀ l, x ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l)))) → x ∈ C)
    (hfree : ∀ Q, isQuasicoherentDModule X Q → IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ →
      ∀ φ : M ⟶ Q, φ = 0)
    (hsplit : SliceSplits hU e M)
    {Z : Set X.left} (hZ : IsLocallyClosed Z) (hZU : Z ⊆ U)
    (hZσ : ∀ x ∈ Z, ∀ l, x ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l))))
    {n e' : ℕ} (hn : Z ⊆ dimensionLocus X n) (hdim : topologicalKrullDim Z ≤ (e' : ℕ))
    {b : ℕ} (hb : b + 2 * e' ≤ n + d + 2) : VanishBelow M (structureModule X) b Z := by
  classical
  have hMU : IsChartModule U M := isChartModule_of_isCoherentDModule U hU hM
  have hfin : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) :=
    (isCoherentDModule_iff_forall_finite.1 hM).2 U hU
  obtain ⟨r, s, hgen, hkill⟩ := exists_orbit_killed_generators e hU hvσ hvz hvz' hbr hnil
  have hlat := (isLatticeModule_operators (fun a => (sliceField e hU (Sum.inl a)).1)
    (exists_pow_sliceField_smul_eq_zero hU e hgen hkill)
    (fun a b _ => by rw [(sliceField_commute e hU _ _).eq, sub_self]; exact zero_mem _)).1
  let : Module (WeylAlgebra k (Fin p)) (sectionsModule X M U) :=
    Module.compHom (sectionsModule X M U) (sliceWeylHom e hU).toRingHom
  let M₀ := Submodule.span (WeylAlgebra k (Fin p)) (Set.range s)
  let m₀ : Fin r → M₀ := fun i => ⟨s i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hm₀ : Submodule.span (WeylAlgebra k (Fin p)) (Set.range m₀) = ⊤ := by
    refine Submodule.map_injective_of_injective M₀.injective_subtype ?_
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have hrel : ∀ P : Fin r → WeylAlgebra k (Fin p), ∑ a, P a • m₀ a = 0 ↔
      ∑ a, sliceWeylHom e hU (P a) • s a = 0 := fun P => by
    rw [← map_eq_zero_iff M₀.subtype M₀.injective_subtype, map_sum]
    exact iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun a _ => rfl))
  have hM₀ : ∀ (N : Type u) [AddCommGroup N] [Module (WeylAlgebra k (Fin p)) N],
      (∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∀ g : M₀ →ₗ[WeylAlgebra k (Fin p)] N, g = 0 := fun N _ _ hT g => by
    refine eq_zero_of_hom_slice e hU hM.isQuasicoherent hUc hC hσC hfree hgen
        M₀.subtype.toAddMonoidHom
      M₀.injective_subtype (fun _ _ => rfl)
      (fun a x => sliceField_smul_span_eq_zero hU e hkill a x.2)
      (fun i => ⟨m₀ i, rfl⟩) hT g
  intro hZ' q hq
  refine subsingleton_ext_of_pieces (k := k) (Q := fun V => ∃ g : Γ(X.left, U),
      V = X.left.basicOpen g)
    (fun x hx _ W hxW => ?_) (fun V hV ⟨g, hg⟩ f => ?_) M (structureModule X) hZ
    (fun V hV n' c m emb Y hY hQ hYeq hYZ hI hkrull q' hq' => ?_) hq
  · obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ (hZU hx)
    exact ⟨_, hU.basicOpen g, hxg, hgW, g, rfl⟩
  · subst hg
    obtain ⟨g', hg'⟩ := hU.basicOpen_basicOpen_is_basicOpen g f
    exact ⟨g', hg'.symm⟩
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact vanishBelow_empty hY q' hq'
  have hn' : n' = n := coordinateSystem_card_eq hV c (hYeq ▸ hy).1 (hn (hYZ hy))
  have hle : n' - m ≤ e' := by
    have h := hkrull.trans hdim
    exact_mod_cast h
  have hmn : m ≤ n' := by simpa using Fintype.card_le_of_embedding emb
  obtain ⟨g, hg⟩ := hQ
  refine vanishBelow_coordinateSubspace_of_slice_succ hU e hMU hlat hgen hkill (M₀ := M₀) hm₀
    hrel hM₀ (hsplit r s hgen hkill) hg c emb
    hY hYeq (fun h l => mem_of_isPrime_of_forall_notMem hV hI fun x hx hxj hxl => ?_)
    (b := b) (by omega) hY q' hq'
  refine hZσ x (hYZ (hYeq ▸ ⟨hx, fun hmem => ?_⟩)) l ((Scheme.basicOpen_res _ _ _).le hxl).2
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
  exact hxj j hj

end SatakePackage.LanglandsSatake

end
