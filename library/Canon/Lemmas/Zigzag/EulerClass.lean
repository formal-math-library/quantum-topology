/-
The Euler class on the bounded derived category of the zigzag algebra.
-/
import Canon.Lemmas.Zigzag.DerivedGeneration
import Canon.Lemmas.Zigzag.Faithful.HomologySequence
import Mathlib.Data.Int.Interval

/-!
# The Grothendieck group of the bounded derived category of the zigzag algebra

The alternating sum over the cohomological degrees of the dimensions of the parts of internal
degree `a` of `e_i H^n X` is additive on distinguished triangles.  It identifies the Grothendieck
group of `D_m` with the free abelian group on the shifted simple modules, the Grothendieck group
of the category of modules.

## Main results

* `ZigzagAlgebra.exists_eulerClass`: additivity and universality of the Euler class.
-/

universe u v w

open CategoryTheory Limits Pretriangulated Function Module ZeroObject

noncomputable section

namespace ZigzagAlgebra

attribute [local instance] scalarModule

variable {k : Type u} [Field k] {m : ℕ}

local instance (M : GradedModuleCatB (grading k m)) : IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The part of degree `a` of `e_i M` is finite-dimensional. -/
theorem finite_idemDeg (i : Fin m) (a : ℤ) (M : ModuleCat k m) :
    Module.Finite k (idemDeg i M.obj a) := by
  have := finite_moduleCat_obj M
  infer_instance

/-- A morphism on the part of degree `a` of `e_i`. -/
def idemDegMap (i : Fin m) (a : ℤ) {M N : ModuleCat k m} (f : M ⟶ N) :
    idemDeg i M.obj a →ₗ[k] idemDeg i N.obj a :=
  (idemPartMap i f.hom).restrict fun x hx => f.hom.2 a (x : M.obj) hx

/-- Exact sequences stay exact on the part of degree `a` of `e_i`. -/
theorem exact_idemDegMap (i : Fin m) (a : ℤ) {S : ShortComplex (ModuleCat k m)} (hS : S.Exact) :
    Exact (idemDegMap i a S.f) (idemDegMap i a S.g) := fun y => by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := exists_eq_of_exact hS
      (congrArg (fun z : idemDeg i S.X₃.obj a => ((z : idemPart i S.X₃.obj) : S.X₃.obj)) hy)
    let P := Soergel.Internal.proj (degSubmodule S.X₁.obj) S.X₁.obj.isInternal a
    have hm : ∀ b, Soergel.Internal.proj (degSubmodule S.X₁.obj) S.X₁.obj.isInternal b x ∈
        S.X₁.obj.deg b := fun b =>
      Soergel.Internal.proj_mem (degSubmodule S.X₁.obj) S.X₁.obj.isInternal b x
    have he : (e i : ZigzagAlgebra k m) * e i = e i := by
      ext <;> simp [e, arrowAt, Pi.single_apply]
    have hP : S.f.hom.1 (P x) = ((y : idemPart i S.X₂.obj) : S.X₂.obj) := by
      obtain ⟨F, hF⟩ :=
        Soergel.Internal.exists_finset_sum_proj (degSubmodule S.X₁.obj) S.X₁.obj.isInternal x
      let Q := Soergel.Internal.proj (degSubmodule S.X₂.obj) S.X₂.obj.isInternal a
      have h2 : Q (S.f.hom.1 x) = S.f.hom.1 (P x) := by
        conv_lhs => rw [hF, map_sum, map_sum]
        refine (Finset.sum_eq_single a (fun b _ hb => ?_) fun ha => ?_).trans
          (Soergel.Internal.proj_of_mem _ _
            (S.f.hom.2 a _ (hm a)))
        · exact Soergel.Internal.proj_of_mem_ne _ _ hb.symm
            (S.f.hom.2 b _ (hm b))
        · have hz : P x = 0 := by
            conv_lhs => rw [hF, map_sum]
            exact Finset.sum_eq_zero fun b hb => Soergel.Internal.proj_of_mem_ne _ _
              (by rintro rfl; exact ha hb) (hm b)
          show Q (S.f.hom.1 (P x)) = _
          rw [hz, map_zero, map_zero]
      rw [← h2, hx]
      exact Soergel.Internal.proj_of_mem _ _ y.2
    refine ⟨⟨⟨(e i : ZigzagAlgebra k m) • P x, ?_⟩, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · show (e i : ZigzagAlgebra k m) • (e i : ZigzagAlgebra k m) • P x = _
      rw [← mul_smul, he]
    · exact zero_add a ▸ S.X₁.obj.smul_mem (e_mem_grading i) (hm a)
    · show S.f.hom.1 ((e i : ZigzagAlgebra k m) • P x) = _
      rw [map_smul, hP]
      exact (y : idemPart i S.X₂.obj).2
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (Subtype.ext
      (congrArg (fun j : S.X₁ ⟶ S.X₃ => j.hom.1 ((x : idemPart i S.X₁.obj) : S.X₁.obj)) S.zero))

/-- In an exact sequence the middle dimension is the sum of the two ranks. -/
theorem finrank_idemDeg_of_exact (i : Fin m) (a : ℤ) {S : ShortComplex (ModuleCat k m)}
    (hS : S.Exact) : finrank k (idemDeg i S.X₂.obj a) =
      finrank k (LinearMap.range (idemDegMap i a S.f)) +
        finrank k (LinearMap.range (idemDegMap i a S.g)) := by
  have := finite_idemDeg i a S.X₂
  rw [← (idemDegMap i a S.g).finrank_range_add_finrank_ker,
    LinearMap.exact_iff.1 (exact_idemDegMap i a hS), add_comm]

/-- A one-dimensional module spanned in degree `b` at the vertex `j` has one nonzero component. -/
theorem finrank_idemDeg_of_finrank_eq_one {M : ModuleCat k m} (h : finrank k M.obj = 1) {j : Fin m}
    {b : ℤ} {x : M.obj} (hx : x ≠ 0) (hd : x ∈ M.obj.deg b)
    (he : (e j : ZigzagAlgebra k m) • x = x) (i : Fin m) (a : ℤ) :
    finrank k (idemDeg i M.obj a) = if (i, a) = (j, b) then 1 else 0 := by
  split_ifs with hp
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    refine (finrank_eq_one_iff_of_nonzero' (⟨⟨x, he⟩, hd⟩ : idemDeg i M.obj a) fun h0 => hx
      (congrArg (fun z : idemDeg i M.obj a => ((z : idemPart i M.obj) : M.obj)) h0)).2 fun z => ?_
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' x hx).1 h ((z : idemPart i M.obj) : M.obj)
    exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
  · have : Subsingleton (idemDeg i M.obj a) := ⟨fun z z' => by
      suffices ∀ z : idemDeg i M.obj a, z = 0 by rw [this z, this z']
      intro z
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' x hx).1 h ((z : idemPart i M.obj) : M.obj)
      refine Subtype.ext (Subtype.ext ?_)
      show ((z : idemPart i M.obj) : M.obj) = 0
      by_cases ha : a = b
      · have hij : i ≠ j := fun hij => hp (Prod.ext hij ha)
        have hz : (e i : ZigzagAlgebra k m) • ((z : idemPart i M.obj) : M.obj) =
            ((z : idemPart i M.obj) : M.obj) := (z : idemPart i M.obj).2
        have hee : (e i : ZigzagAlgebra k m) * e j = 0 := by
          ext <;> simp [e, arrowAt, Pi.single_apply]
          grind
        rw [← hz, ← hc, smul_comm (e i : ZigzagAlgebra k m) c x, ← he, ← mul_smul, hee, zero_smul,
          smul_zero]
      · refine GradedModuleCatB.eq_zero_of_mem_deg_of_mem_deg M.obj ha z.2 ?_
        rw [← hc]
        exact (degSubmodule M.obj b).smul_mem c hd⟩
    exact finrank_zero_of_subsingleton

section Derived

variable [HasDerivedCategory.{v} (ModuleCat k m)]

open DerivedCategory.TStructure

/-- An invariant of bounded objects that is additive on triangles changes sign under the shift. -/
theorem apply_shift_of_additive {A : Type w} [AddCommGroup A]
    (ψ : DerivedCategory (ModuleCat k m) → A)
    (hψ : ∀ T ∈ distTriang (DerivedCategory (ModuleCat k m)),
      t.bounded T.obj₁ → t.bounded T.obj₂ → t.bounded T.obj₃ → ψ T.obj₂ = ψ T.obj₁ + ψ T.obj₃)
    {X : DerivedCategory (ModuleCat k m)} (hX : t.bounded X) :
    (∀ Y : DerivedCategory (ModuleCat k m), IsZero Y → ψ Y = 0) ∧
      (∀ n : ℤ, ψ X = 0 → ψ (X⟦n⟧) = 0) ∧
      ∀ {Y : DerivedCategory (ModuleCat k m)}, (X ≅ Y) → ψ Y = ψ X := by
  have hz : ∀ Y : DerivedCategory (ModuleCat k m), IsZero Y → ψ Y = 0 := fun Y hY => by
    have hb := t.bounded.prop_of_isZero hY
    have h := hψ _ (isomorphic_distinguished _ (contractible_distinguished Y)
      (Triangle.mk (𝟙 Y) (0 : Y ⟶ Y) (0 : Y ⟶ Y⟦(1 : ℤ)⟧))
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hY.iso (isZero_zero _))
        (hY.eq_of_src _ _) (hY.eq_of_src _ _) (hY.eq_of_src _ _))) hb hb hb
    exact left_eq_add.1 h
  have h1 : ∀ Y : DerivedCategory (ModuleCat k m), t.bounded Y →
      ψ (Y⟦(1 : ℤ)⟧) = -ψ Y := fun Y hY => by
    have h := hψ _ (rot_of_distTriang _ (contractible_distinguished Y)) hY
      (t.bounded.prop_of_isZero (isZero_zero _)) (t.bounded.le_shift 1 _ hY)
    exact eq_neg_of_add_eq_zero_right (h.symm.trans (hz _ (isZero_zero _)))
  have hiso : ∀ {Y Z : DerivedCategory (ModuleCat k m)}, t.bounded Y → (Y ≅ Z) →
      ψ Z = ψ Y := fun {Y Z} hY f => by
    have h := hψ _ (isomorphic_distinguished _ (contractible_distinguished Y)
      (Triangle.mk f.hom (0 : Z ⟶ 0) 0)
      (Triangle.isoMk _ _ (Iso.refl _) f.symm (Iso.refl _)
        (f.hom_inv_id.trans (Category.id_comp _).symm) (zero_comp.trans comp_zero.symm)
        (zero_comp.trans comp_zero.symm)))
      hY (t.bounded.prop_of_iso f hY) (t.bounded.prop_of_isZero (isZero_zero _))
    exact h.trans (by
      show ψ Y + ψ (0 : DerivedCategory (ModuleCat k m)) = ψ Y
      rw [hz _ (isZero_zero _), add_zero])
  refine ⟨hz, fun n h0 => ?_, fun f => hiso hX f⟩
  have step : ∀ n : ℤ, ψ (X⟦n + 1⟧) = -ψ (X⟦n⟧) := fun n => by
    rw [← h1 _ (t.bounded.le_shift n _ hX)]
    exact hiso (t.bounded.le_shift _ _ (t.bounded.le_shift n _ hX))
      ((shiftFunctorAdd' (DerivedCategory (ModuleCat k m)) n 1 (n + 1) rfl).app X).symm
  induction n using Int.induction_on with
  | zero => rw [hiso hX ((shiftFunctorZero (DerivedCategory (ModuleCat k m)) ℤ).app X).symm, h0]
  | succ n ih => rw [step, ih, neg_zero]
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    exact neg_eq_zero.1 this.symm

/-- **The Euler class.** For a family `S` of representatives of the one-dimensional modules, the
alternating sum of the graded dimensions of the cohomology is the universal invariant of bounded
objects that is additive on distinguished triangles: the Grothendieck group of the bounded
derived category is free on the classes of `S`, as that of the category of modules is. -/
theorem exists_eulerClass (S : Fin m × ℤ → ModuleCat k m) (hS₁ : ∀ p, finrank k (S p).obj = 1)
    (hS₂ : ∀ p : Fin m × ℤ, ∃ x : (S p).obj,
      x ≠ 0 ∧ x ∈ (S p).obj.deg p.2 ∧ (e p.1 : ZigzagAlgebra k m) • x = x)
    (hS₃ : ∀ M : ModuleCat k m, finrank k M.obj = 1 → ∃ p, Nonempty (S p ≅ M)) :
    ∃ χ : (DerivedCategory (ModuleCat k m)) → (Fin m × ℤ →₀ ℤ),
      (∀ T ∈ distTriang (DerivedCategory (ModuleCat k m)),
        t.bounded T.obj₁ → t.bounded T.obj₂ → t.bounded T.obj₃ →
        χ T.obj₂ = χ T.obj₁ + χ T.obj₃) ∧
      (∀ X, t.bounded X → ∀ i a, χ X (i, a) = ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        finrank k (idemDeg i ((DerivedCategory.homologyFunctor _ n).obj X).obj a)) ∧
      (∀ p, χ ((DerivedCategory.singleFunctor _ 0).obj (S p)) = Finsupp.single p 1) ∧
      ∀ {A : Type w} [AddCommGroup A] (φ : (DerivedCategory (ModuleCat k m)) → A),
        (∀ T ∈ distTriang (DerivedCategory (ModuleCat k m)), t.bounded T.obj₁ → t.bounded T.obj₂ →
          t.bounded T.obj₃ → φ T.obj₂ = φ T.obj₁ + φ T.obj₃) →
        ∃! h : (Fin m × ℤ →₀ ℤ) →+ A, ∀ X, t.bounded X → φ X = h (χ X) := by
  classical
  let H := fun n => DerivedCategory.homologyFunctor (ModuleCat k m) n
  let d : (DerivedCategory (ModuleCat k m)) → Fin m × ℤ → ℤ → ℤ := fun X p n =>
    (n.negOnePow : ℤ) * finrank k (idemDeg p.1 ((H n).obj X).obj p.2)
  let F : (DerivedCategory (ModuleCat k m)) → Fin m × ℤ → ℤ := fun X p => ∑ᶠ n, d X p n
  have hzero : ∀ (M : ModuleCat k m) (p : Fin m × ℤ),
      IsZero M → finrank k (idemDeg p.1 M.obj p.2) = 0 :=
    fun M (p : Fin m × ℤ) hM => by
      have : Subsingleton M.obj := ⟨fun x y => by
        have h := fun z : M.obj =>
          congrArg (fun f : M ⟶ M => f.hom.1 z) ((IsZero.iff_id_eq_zero M).1 hM)
        exact (h x).trans (h y).symm⟩
      exact finrank_zero_of_subsingleton
  have hrange : ∀ X, t.bounded X → {n : ℤ | ¬ IsZero ((H n).obj X)}.Finite := by
    rintro X ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine (Set.finite_Icc a b).subset fun n hn => ⟨?_, ?_⟩
    · exact not_lt.1 fun h => hn ((DerivedCategory.isGE_iff _ _).1 ha n h)
    · exact not_lt.1 fun h => hn ((DerivedCategory.isLE_iff _ _).1 hb n h)
  have hd : ∀ X, t.bounded X → ∀ p, (support (d X p)).Finite := fun X hX p =>
    (hrange X hX).subset fun n hn h => hn (by simp [d, hzero _ p h])
  have hF : ∀ X, t.bounded X → (support (F X)).Finite := fun X hX => by
    refine ((hrange X hX).biUnion fun n _ => ((Set.finite_univ (α := Fin m)).prod
      (finite_deg_ne_bot ((H n).obj X)))).subset fun p hp => ?_
    by_contra hcon
    refine hp (finsum_eq_zero_of_forall_eq_zero fun n => ?_)
    by_cases hn : IsZero ((H n).obj X)
    · simp [d, hzero _ p hn]
    · have hbot : degSubmodule ((H n).obj X).obj p.2 = ⊥ := not_not.1 fun h =>
        hcon (Set.mem_biUnion hn ⟨trivial, h⟩)
      have : idemDeg p.1 ((H n).obj X).obj p.2 = ⊥ := by
        rw [idemDeg, hbot, Submodule.comap_bot, Submodule.ker_subtype]
      have h0 : finrank k (idemDeg p.1 ((H n).obj X).obj p.2) = 0 := by
        rw [this]
        exact finrank_bot k _
      simp [d, h0]
  let χ : (DerivedCategory (ModuleCat k m)) → (Fin m × ℤ →₀ ℤ) := fun X =>
    if h : (support (F X)).Finite then Finsupp.ofSupportFinite (F X) h else 0
  have hχ : ∀ X, t.bounded X → ∀ p, χ X p = F X p := fun X hX p => by
    simp only [χ, dif_pos (hF X hX)]
    rfl
  have hadd : ∀ T ∈ distTriang (DerivedCategory (ModuleCat k m)),
        t.bounded T.obj₁ → t.bounded T.obj₂ → t.bounded T.obj₃ →
      χ T.obj₂ = χ T.obj₁ + χ T.obj₃ := by
    intro T hT h1 h2 h3
    ext p
    rw [Finsupp.add_apply, hχ _ h1, hχ _ h2, hχ _ h3]
    let r : ∀ {M N : ModuleCat k m}, (M ⟶ N) → ℤ :=
      fun f => finrank k (LinearMap.range (idemDegMap p.1 p.2 f))
    let δ : ℤ → ℤ := fun n =>
      r (DerivedCategory.HomologySequence.δ T n (n + 1) rfl)
    let c : ℤ → ℤ := fun n => (n.negOnePow : ℤ) * δ n
    have e2 : ∀ n, d T.obj₂ p n =
        (n.negOnePow : ℤ) * (r ((H n).map T.mor₁) + r ((H n).map T.mor₂)) := fun n =>
      congrArg ((n.negOnePow : ℤ) * ·)
        ((congrArg (Nat.cast : ℕ → ℤ) (finrank_idemDeg_of_exact p.1 p.2
          (DerivedCategory.HomologySequence.exact₂ T hT n))).trans (Nat.cast_add _ _))
    have e3 : ∀ n, d T.obj₃ p n =
        (n.negOnePow : ℤ) * (r ((H n).map T.mor₂) + δ n) := fun n =>
      congrArg ((n.negOnePow : ℤ) * ·)
        ((congrArg (Nat.cast : ℕ → ℤ) (finrank_idemDeg_of_exact p.1 p.2
          (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) rfl))).trans (Nat.cast_add _ _))
    have e1 : ∀ n, d T.obj₁ p (n + 1) =
        ((n + 1).negOnePow : ℤ) * (δ n + r ((H (n + 1)).map T.mor₁)) := fun n =>
      congrArg (((n + 1).negOnePow : ℤ) * ·)
        ((congrArg (Nat.cast : ℕ → ℤ) (finrank_idemDeg_of_exact p.1 p.2
          (DerivedCategory.HomologySequence.exact₁ T hT n (n + 1) rfl))).trans (Nat.cast_add _ _))
    have key : ∀ n, d T.obj₂ p n = d T.obj₁ p n + d T.obj₃ p n + (c (n - 1) - c n) := fun n => by
      have h := e1 (n - 1)
      rw [sub_add_cancel] at h
      have hs : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
        simp [Int.negOnePow_sub, Int.negOnePow_one]
      rw [e2, e3, h]
      simp only [c, hs]
      ring
    have hc : (support c).Finite := (hrange _ h3).subset fun n hn h => hn (by
      have h0 : d T.obj₃ p n = 0 := by simp [d, hzero _ p h]
      have hle : 0 ≤ r ((H n).map T.mor₂) ∧ 0 ≤ δ n := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
      have hu : (n.negOnePow : ℤ) ≠ 0 := Units.ne_zero _
      have := (mul_eq_zero.1 ((e3 n).symm.trans h0)).resolve_left hu
      simp [c, show δ n = 0 by omega])
    have hc' : (support fun n => c (n - 1)).Finite :=
      hc.preimage (sub_left_injective (b := (1 : ℤ))).injOn
    show ∑ᶠ n, d T.obj₂ p n = ∑ᶠ n, d T.obj₁ p n + ∑ᶠ n, d T.obj₃ p n
    rw [finsum_congr key, finsum_add_distrib, finsum_add_distrib (hd _ h1 p) (hd _ h3 p),
      finsum_sub_distrib hc' hc,
      show ∑ᶠ i, c (i - 1) = ∑ᶠ i, c i from finsum_comp_equiv (Equiv.subRight (1 : ℤ)), sub_self,
      add_zero]
    · exact ((hd _ h1 p).union (hd _ h3 p)).subset (support_add _ _)
    · exact (hc'.union hc).subset (support_sub _ _)
  have hsingle : ∀ M : ModuleCat k m, t.bounded ((DerivedCategory.singleFunctor _ 0).obj M) :=
    fun M =>
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
  have hval : ∀ p, χ ((DerivedCategory.singleFunctor _ 0).obj (S p)) = Finsupp.single p 1 := by
    rintro ⟨j, b⟩
    obtain ⟨x, hx, hd', he⟩ := hS₂ (j, b)
    ext ⟨i, a⟩
    rw [hχ _ (hsingle _)]
    show ∑ᶠ n, d _ (i, a) n = _
    rw [finsum_eq_single _ 0 fun n hn => ?_]
    · have h0 : finrank k (idemDeg i ((H 0).obj ((DerivedCategory.singleFunctor _ 0).obj
          (S (j, b)))).obj a) = finrank k (idemDeg i (S (j, b)).obj a) := by
        let f := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat k m) 0).app
          (S (j, b))
        have l : ∀ x, idemDegMap i a f.inv (idemDegMap i a f.hom x) = x := fun x =>
          Subtype.ext (Subtype.ext
            (congrArg (fun g : (_ : ModuleCat k m) ⟶ _ => g.hom.1 x.1.1) f.hom_inv_id))
        have r : ∀ x, idemDegMap i a f.hom (idemDegMap i a f.inv x) = x := fun x =>
          Subtype.ext (Subtype.ext
            (congrArg (fun g : (_ : ModuleCat k m) ⟶ _ => g.hom.1 x.1.1) f.inv_hom_id))
        exact (LinearEquiv.ofLinearMap (idemDegMap i a f.hom) (idemDegMap i a f.inv)
          (LinearMap.ext r) (LinearMap.ext l)).finrank_eq
      simp only [d, h0, finrank_idemDeg_of_finrank_eq_one (hS₁ (j, b)) hx hd' he i a,
        Finsupp.single_apply, eq_comm (a := (j, b))]
      split_ifs <;> simp
    · have hz : IsZero ((H n).obj ((DerivedCategory.singleFunctor _ 0).obj (S (j, b)))) := by
        rcases lt_or_gt_of_ne hn with h | h
        · exact (DerivedCategory.isGE_iff _ 0).1 inferInstance n h
        · exact (DerivedCategory.isLE_iff _ 0).1 inferInstance n h
      simp [d, hzero _ (i, a) hz]
  refine ⟨χ, hadd, fun X hX i a => hχ X hX (i, a), hval, fun {A} _ φ hφ => ?_⟩
  let h : (Fin m × ℤ →₀ ℤ) →+ A := Finsupp.liftAddHom fun p =>
    zmultiplesHom A (φ ((DerivedCategory.singleFunctor _ 0).obj (S p)))
  refine ⟨h, fun X hX => ?_, fun h' hh' => Finsupp.addHom_ext fun p z => ?_⟩
  · let ψ : (DerivedCategory (ModuleCat k m)) → A := fun Y => φ Y - h (χ Y)
    have hψ : ∀ T ∈ distTriang (DerivedCategory (ModuleCat k m)),
        t.bounded T.obj₁ → t.bounded T.obj₂ → t.bounded T.obj₃ →
        ψ T.obj₂ = ψ T.obj₁ + ψ T.obj₃ := fun T hT a b c => by
      simp only [ψ, hφ T hT a b c, hadd T hT a b c, map_add]
      abel
    let P : ObjectProperty (DerivedCategory (ModuleCat k m)) := fun Y => t.bounded Y ∧ ψ Y = 0
    have : P.IsClosedUnderIsomorphisms := ⟨fun f hY =>
      ⟨t.bounded.prop_of_iso f hY.1, ((apply_shift_of_additive ψ hψ hY.1).2.2 f).trans hY.2⟩⟩
    have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun Y hY =>
      ⟨t.bounded.le_shift n _ hY.1, (apply_shift_of_additive ψ hψ hY.1).2.1 n hY.2⟩⟩⟩
    have : P.ContainsZero := ⟨⟨0, isZero_zero _, t.bounded.prop_of_isZero (isZero_zero _),
      (apply_shift_of_additive ψ hψ hX).1 _ (isZero_zero _)⟩⟩
    have : P.IsTriangulatedClosed₂ := .mk' fun T hT h1 h3 =>
      have h2 := t.bounded.ext_of_isTriangulatedClosed₂ T hT h1.1 h3.1
      ⟨h2, by rw [hψ T hT h1.1 h2 h3.1, h1.2, h3.2, add_zero]⟩
    refine sub_eq_zero.1 (prop_of_bounded P (fun M hM => ?_) X hX).2
    obtain ⟨p, ⟨f⟩⟩ := hS₃ M hM
    refine P.prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso f) ⟨hsingle _, ?_⟩
    simp [ψ, h, hval p]
  · have hp := hh' _ (hsingle (S p))
    rw [hval] at hp
    rw [show Finsupp.single p z = z • Finsupp.single p 1 by simp, map_zsmul, map_zsmul, ← hp]
    simp [h]

end Derived

end ZigzagAlgebra
