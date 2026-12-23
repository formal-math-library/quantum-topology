/-
Torsion in the tensor product with a module of small projective dimension.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DerivedTransfer
import Canon.Lemmas.RingTheory.CohenMacaulay.Grade
import Canon.Lemmas.StatementNotions.GenusOne.Acyclicity
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Torsion in the tensor product with a module of small projective dimension

Lemmas only.  Let `R` be a ring, not necessarily commutative, and let `N` be a right `R`-module that
is flat over a regular ring `S`.  Let central elements of `R` kill a left module `L`, and let them
act on `N` as elements of `S` whose zeros have codimension at least the projective dimension `n` of
`L`.  Then an element of `S` that vanishes on no component of codimension `n` is no zero divisor on
the tensor product of `N` and `L`.  For the quotient by a left ideal `I` this tensor product is
`N / N I`.

## Main results

* `StatementNotions.GenusOne.subsingleton_ext_leftTensor`: the depth of the tensor product.
* `StatementNotions.GenusOne.mem_of_smul_mem`: **no torsion** in `N / N I`.
-/

universe u

open CategoryTheory Abelian MulOpposite BalancedTensorProduct RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R S : Type u} [Ring R] [CommRing S] {N : Type u} [AddCommGroup N] [Module S N]
  [Module Rᵐᵒᵖ N] [SMulCommClass S Rᵐᵒᵖ N]

/-- The tensor product of a flat bimodule with a projective module is flat. -/
theorem flat_leftTensor [Module.Flat S N] (P : ModuleCat.{u} R) [Projective P] :
    Module.Flat S ((leftTensor S R N).obj P) := by
  have hP : Module.Projective R P := (IsProjective.iff_projective P).2 inferInstance
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hP
  have : Module.Flat S (P →₀ N) := by
    classical exact .of_linearEquiv (finsuppLEquivDirectSum S N P)
  let r : (P →₀ N) →ₗ[S] (leftTensor S R N).obj P := Finsupp.lsum S fun p =>
    { toFun := fun v => leftTmul v p
      map_add' := fun v w => DFunLike.congr_fun (map_add (tmulHom R N P) v w) p
      map_smul' := fun a v => (smul_leftTmul a v p).symm }
  let i₀ : BalancedTensorProduct R N P →+ (P →₀ N) := lift
    (AddMonoidHom.mk' (fun v => AddMonoidHom.mk'
      (fun p => (s p).mapRange (fun a => op a • v) (by simp))
      fun p q => by ext; simp [add_smul]) fun v w => by ext; simp)
    fun v a p => by ext; simp [mul_smul]
  let i : (leftTensor S R N).obj P →ₗ[S] (P →₀ N) :=
    { i₀ with
      map_smul' := fun a z => DFunLike.congr_fun (addHom_ext
        (φ := i₀.comp (leftAction S R N P a)) (ψ := (DistribSMul.toAddMonoidHom _ a).comp i₀)
        fun t p => Finsupp.ext fun q => (smul_comm a (op (s p q)) t).symm) z }
  have h : ModuleCat.ofHom (r.comp i) = 𝟙 ((leftTensor S R N).obj P) :=
    leftTensor_hom_ext fun t p => by
      change ((s p).mapRange (fun a => op a • t) (by simp)).sum (fun q v => leftTmul v q) = _
      rw [Finsupp.sum_mapRange_index fun q =>
        DFunLike.congr_fun (map_zero (tmulHom R N P)) q]
      refine (Finset.sum_congr rfl fun q _ => leftTmul_smul (s p q) t q).trans ?_
      exact (map_sum (tmulHom R N P t) (fun q => s p q • q) (s p).support).symm.trans
        (congrArg (tmulHom R N P t) (LinearMap.congr_fun hs p))
  exact .of_retract i r (congrArg ModuleCat.Hom.hom h)

variable [Module.Flat S N]

/-- Below the length of a regular sequence in an ideal, its quotient has no extensions by the tensor
product with a projective module. -/
theorem subsingleton_ext_leftTensor_of_projective {I : Ideal S} {m k : ℕ}
    (hI : ∃ rs : List S, (∀ r ∈ rs, r ∈ I) ∧ rs.length = m ∧ IsWeaklyRegular S rs)
    (P : ModuleCat.{u} R) [Projective P] (hk : k < m) :
    Subsingleton (Ext (ModuleCat.of S (S ⧸ I)) ((leftTensor S R N).obj P) k) := by
  obtain ⟨rs, hrs, rfl, h⟩ := hI
  have := flat_leftTensor (S := S) (N := N) P
  exact subsingleton_ext_of_isWeaklyRegular _ rs (fun r hr x => Module.mem_annihilator.1
    (by rw [Ideal.annihilator_quotient]; exact hrs r hr) x) _
    (((TensorProduct.lid S _).isWeaklyRegular_congr rs).1 h.isWeaklyRegular_rTensor) hk

variable [SMulCommClass Rᵐᵒᵖ S N] {ι : Type*} {c : ι → R} {s : ι → S}
  (hc : ∀ i r, c i * r = r * c i) (hs : ∀ i (v : N), op (c i) • v = s i • v)

include hc hs

/-- **The depth of a tensor product**: let central elements `c i` of `R` act on `N` as elements
`s i` of `S` that contain a regular sequence of length `n`, and on a module of projective dimension
`d ≤ n` through projective modules. Then the tensor product with this module has at least the depth
of `S`, less `d`. -/
theorem subsingleton_ext_leftTensor {n d : ℕ} (hJ : ∃ rs : List S,
      (∀ r ∈ rs, r ∈ Ideal.span (Set.range s)) ∧ rs.length = n ∧ IsWeaklyRegular S rs) (hd : d ≤ n)
    (X : ModuleCat.{u} R) (hX : HasProjectiveDimensionLT X (d + 1))
    (hcX : ∀ i, ∃ (Q : ModuleCat.{u} R) (_ : Projective Q) (f : X ⟶ Q) (g : Q ⟶ X),
      ∀ x, g (f x) = c i • x) {I : Ideal S} {m k : ℕ}
    (hI : ∃ rs : List S, (∀ r ∈ rs, r ∈ I) ∧ rs.length = m ∧ IsWeaklyRegular S rs)
    (hk : k + d < m) :
    Subsingleton (Ext (ModuleCat.of S (S ⧸ I)) ((leftTensor S R N).obj X) k) := by
  induction d generalizing X I m k with
  | zero =>
    have : Projective X := projective_iff_hasProjectiveDimensionLT_one.2 hX
    exact subsingleton_ext_leftTensor_of_projective hI X hk
  | succ d ih =>
    let T := leftTensor S R N
    let E := X.projectiveShortComplex
    have hE : E.ShortExact := X.shortExact_projectiveShortComplex
    have hE₂ : Projective E.X₂ := inferInstance
    have hE₁ : HasProjectiveDimensionLT E.X₁ (d + 1) :=
      (hE.hasProjectiveDimensionLT_X₃_iff d hE₂).1 hX
    have := hE.mono_f
    have := hE.epi_g
    -- the central elements act on the kernel through the projective module
    have hc₁ : ∀ i, ∃ g : E.X₂ ⟶ E.X₁, ∀ x, g (E.f x) = c i • x := fun i => by
      obtain ⟨Q, hQ, f, g, hfg⟩ := hcX i
      let m : E.X₂ ⟶ E.X₂ := ModuleCat.ofHom
        { toFun := fun x => c i • x
          map_add' := smul_add _
          map_smul' := fun r x => by simp only [RingHom.id_apply, smul_smul, hc i r] }
      let l := Projective.factorThru g E.g
      have hl : l ≫ E.g = g := Projective.factorThru_comp g E.g
      have hm : (m - E.g ≫ f ≫ l) ≫ E.g = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hl, sub_eq_zero]
        exact ModuleCat.hom_ext <| LinearMap.ext fun x =>
          (map_smul E.g.hom (c i) x).trans (hfg (E.g x)).symm
      refine ⟨hE.exact.lift _ hm, fun x => (ModuleCat.mono_iff_injective E.f).1 hE.mono_f ?_⟩
      have h1 := ConcreteCategory.congr_hom (hE.exact.lift_f _ hm) (E.f x)
      have h2 : E.g (E.f x) = 0 := ConcreteCategory.congr_hom E.zero x
      refine h1.trans ?_
      change c i • E.f x - l (f (E.g (E.f x))) = E.f (c i • x)
      rw [h2, map_zero, map_zero, sub_zero]
      exact (map_smul E.f.hom (c i) x).symm
    have hcE : ∀ i, ∃ (Q : ModuleCat.{u} R) (_ : Projective Q) (f : E.X₁ ⟶ Q) (g : Q ⟶ E.X₁),
        ∀ x, g (f x) = c i • x := fun i => ⟨E.X₂, hE₂, E.f, hc₁ i⟩
    -- so the tensor product keeps the presentation exact
    have hadj := leftTensorAdjunction S R N
    have := hadj.leftAdjoint_preservesColimits
    have := Functor.preservesEpimorphisms_of_adjunction hadj
    have hmono : Mono (T.map E.f) := by
      refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun t ht => ?_)
      have h0 : Subsingleton (Ext (ModuleCat.of S (S ⧸ Ideal.span (Set.range s)))
        (ModuleCat.of S (T.obj E.X₁)) 0) := ih (by omega) E.X₁ hE₁ hcE hJ (by omega)
      refine (Submodule.mem_bot S).1 (mem_of_subsingleton_ext (M := T.obj E.X₁) ⊥ _ h0
        (subsingleton_ext_of_subsingleton _ _ _) fun r hr => (Submodule.mem_bot S).2 ?_)
      refine (Ideal.span_le (I := LinearMap.ker (LinearMap.toSpanSingleton S (T.obj E.X₁) t))).2
        (Set.range_subset_iff.2 fun i => ?_) hr
      obtain ⟨g, hg⟩ := hc₁ i
      have h1 : T.map E.f ≫ T.map g = ModuleCat.ofHom (LinearMap.lsmul S (T.obj E.X₁) (s i)) :=
        (T.map_comp _ _).symm.trans <| leftTensor_hom_ext fun v x => by
          change leftTmul v (g (E.f x)) = leftTmul (s i • v) x
          rw [hg, ← leftTmul_smul, hs]
      refine (ConcreteCategory.congr_hom h1 t).symm.trans ?_
      exact (congrArg (T.map g) ht).trans (map_zero (T.map g).hom)
    have hTE : (E.map T).ShortExact :=
      { exact := hE.exact.map_of_epi_of_preservesCokernel T hE.epi_g inferInstance
        mono_f := hmono
        epi_g := inferInstanceAs (Epi (T.map E.g)) }
    exact subsingleton_ext_of_shortExact hTE _ (ih (by omega) E.X₁ hE₁ hcE hI (by omega))
      (subsingleton_ext_leftTensor_of_projective hI E.X₂ (by omega))

/-- **No torsion**: let `I` be a left ideal such that `R / I` has projective dimension at most `n`,
and let central elements of `R` in `I` act on `N` as elements `s i` of `S` whose zeros have
codimension at least `n`. Then an element of `S` that vanishes on none of their components of
codimension `n` is no zero divisor on `N / N I`. -/
theorem mem_of_smul_mem [IsNoetherianRing S]
    (hS : ∀ q : Ideal S, ∀ [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q)) {n : ℕ}
    {I : Ideal R} (hI : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ I)) (n + 1))
    (hcI : ∀ i, c i ∈ I) {a : S}
    (ha : ∀ q : Ideal S, q.IsPrime → (∀ i, s i ∈ q) →
      n ≤ q.height ∧ (a ∈ q → (n + 1 : ℕ) ≤ q.height)) {v : N}
    (hv : a • v ∈ Submodule.span S {w : N | ∃ r ∈ I, ∃ u : N, op r • u = w}) :
    v ∈ Submodule.span S {w : N | ∃ r ∈ I, ∃ u : N, op r • u = w} := by
  let T := leftTensor S R N
  let L := ModuleCat.of R (R ⧸ I)
  let V := Submodule.span S {w : N | ∃ r ∈ I, ∃ u : N, op r • u = w}
  have hq {q : Ideal S} (h : Ideal.span (Set.range s) ≤ q) (i : ι) : s i ∈ q :=
    h (Ideal.subset_span ⟨i, rfl⟩)
  have h0 : Subsingleton (Ext (ModuleCat.of S (S ⧸ (Ideal.span (Set.range s) ⊔ Ideal.span {a})))
      (ModuleCat.of S (T.obj L)) 0) :=
    subsingleton_ext_leftTensor hc hs (IsRegularLocalRing.exists_isWeaklyRegular_of_le_height hS
      fun q hp h => (ha q hp (hq h)).1) le_rfl L hI (fun i => ⟨ModuleCat.of R PUnit,
      (ModuleCat.isZero_of_subsingleton _).projective, 0, 0, fun x => by
        obtain ⟨y, rfl⟩ := I.mkQ_surjective x
        have h : c i * y ∈ I := hc i y ▸ I.mul_mem_left y (hcI i)
        exact ((Submodule.Quotient.mk_eq_zero I).2 h).symm⟩)
      (IsRegularLocalRing.exists_isWeaklyRegular_of_le_height hS fun q hp h =>
        (ha q hp (hq (le_sup_left.trans h))).2
          (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))) (by omega)
  -- the elements of `N` with vanishing class in the tensor product
  let E := I.mkQ.shortComplexKer
  have hE : E.ShortExact := LinearMap.shortExact_shortComplexKer I.mkQ_surjective
  have hker (u : N) : (leftTmul u (I.mkQ 1) : T.obj L) = 0 ↔ u ∈ V := by
    have hadj := leftTensorAdjunction S R N
    have := hadj.leftAdjoint_preservesColimits
    have hTE : (E.map T).Exact :=
      hE.exact.map_of_epi_of_preservesCokernel T hE.epi_g inferInstance
    let e := leftTensorFreeIso S R N
    constructor
    · intro hu
      obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hTE (leftTmul u (1 : R)) hu
      have h1 : T.map E.f ≫ e.hom ≫ ModuleCat.ofHom V.mkQ = 0 := leftTensor_hom_ext fun w r =>
        (Submodule.Quotient.mk_eq_zero V).2 (Submodule.subset_span
          ⟨r.1, (Submodule.Quotient.mk_eq_zero I).1 r.2, w, rfl⟩)
      have h2 : V.mkQ (e.hom (T.map E.f z)) = 0 := ConcreteCategory.congr_hom h1 z
      have h3 : T.map E.f z = leftTmul u (1 : R) := hz
      rw [h3] at h2
      exact one_smul Rᵐᵒᵖ u ▸ (Submodule.Quotient.mk_eq_zero V).1 h2
    · intro hu
      refine (Submodule.span_le (p := LinearMap.ker (e.inv ≫ T.map E.g).hom)).2 ?_ hu
      rintro _ ⟨r, hr, w, rfl⟩
      refine (leftTmul_smul (N := L) r w (I.mkQ 1)).trans ?_
      have h1 : r • I.mkQ 1 = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact (Submodule.Quotient.mk_eq_zero I).2 hr
      rw [h1]
      exact map_zero (tmulHom R N L w)
  refine (hker v).1 ((Submodule.mem_bot S).1 (mem_of_subsingleton_ext (M := T.obj L) ⊥ _ h0
    (subsingleton_ext_of_subsingleton _ _ _) fun r hr => (Submodule.mem_bot S).2 ?_))
  refine (hker (r • v)).2 ?_
  obtain ⟨r₁, h₁, r₂, h₂, rfl⟩ := Submodule.mem_sup.1 hr
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 h₂
  rw [add_smul, mul_smul]
  refine V.add_mem ((Ideal.span_le (I := V.comap (LinearMap.toSpanSingleton S N v))).2
    (Set.range_subset_iff.2 fun i => ?_) h₁) (V.smul_mem b hv)
  exact Submodule.subset_span ⟨c i, hcI i, v, hs i v⟩

end StatementNotions.GenusOne
