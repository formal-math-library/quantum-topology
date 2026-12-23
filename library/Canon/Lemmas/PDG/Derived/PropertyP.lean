import Canon.Lemmas.Checks.PDG.DerivedTensor
import Canon.Lemmas.PDG.Derived.SurjectiveQuasiIso

/-!
# Property (P) modules

A p-DG module has property (P) (`PDG.Mod.HasPropertyP`) when it is the union of a chain of p-DG
submodules whose steps are direct sums of shifts of the algebra. Such a module is cofibrant
(`PDG.Mod.HasPropertyP.isCofibrant`).
-/

noncomputable section

open CategoryTheory Finset DirectSum

namespace PDG

universe u

section Ring

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {I : Type u}

variable (A) in
/-- The direct sum of the shifts `A{s i}` of the algebra. -/
abbrev shiftSum (s : I → ℤ) : Mod A :=
  Mod.sum fun i => (regular A).shift (s i)

variable {s : I → ℤ}

open scoped Classical in
/-- The generator of the summand `A{s i}`. -/
def gen (i : I) : (shiftSum A s).carrier :=
  lof A.carrier I (fun _ => A.carrier) i 1

open scoped Classical in
/-- An element of a summand is a multiple of the generator. -/
theorem lof_eq_smul_gen (i : I) (a : A.carrier) :
    lof A.carrier I (fun _ => A.carrier) i a = a • gen (A := A) (s := s) i :=
  (congrArg (lof A.carrier I (fun _ => A.carrier) i) (mul_one a).symm).trans
    (map_smul (lof A.carrier I (fun _ => A.carrier) i) a 1)

/-- The generators span. -/
theorem span_range_gen : Submodule.span A.carrier (Set.range (gen (A := A) (s := s))) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of i a =>
    exact (congrArg (· ∈ Submodule.span A.carrier (Set.range (gen (A := A) (s := s))))
      (lof_eq_smul_gen (A := A) (s := s) i a)).mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  | add x y hx hy => exact add_mem hx hy

/-- The generator of `A{s i}` has degree `s i`. -/
theorem gen_mem (i : I) : gen (A := A) i ∈ (shiftSum A s).grading (s i) := by
  classical
  refine lof_mem_sumGrading (fun i => (regular A).shift (s i)) ?_
  change (1 : A.carrier) ∈ A.grading (s i - s i)
  rw [sub_self]
  exact A.isPDGAlgebra.graded.one_mem

/-- The differential kills the generators. -/
theorem d_gen (i : I) : (shiftSum A s).d (gen i) = 0 := by
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  exact ((sumι (fun i => (regular A).shift (s i)) i).map_d (1 : A.carrier)).symm.trans
    ((congrArg _ h1).trans (map_zero _))

variable {X : Mod A}

open scoped Classical in
/-- The linear map out of a sum of shifts of the algebra with given values on the generators. -/
def genDesc (s : I → ℤ) (x : I → X.carrier) : (shiftSum A s).carrier →ₗ[A.carrier] X.carrier :=
  toModule A.carrier I X.carrier fun i => LinearMap.toSpanSingleton A.carrier X.carrier (x i)

open scoped Classical in
/-- The value on an element of a summand. -/
theorem genDesc_lof (x : I → X.carrier) (i : I) (a : A.carrier) :
    genDesc s x (lof A.carrier I (fun _ => A.carrier) i a) = a • x i :=
  toModule_lof _ _ _

/-- The value on a generator. -/
@[simp]
theorem genDesc_gen (x : I → X.carrier) (i : I) : genDesc s x (gen i) = x i :=
  (genDesc_lof x i 1).trans (one_smul _ _)

/-- Linear maps that agree on the generators are equal. -/
theorem gen_ext {f g : (shiftSum A s).carrier →ₗ[A.carrier] X.carrier}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  classical
  exact DirectSum.linearMap_ext A.carrier fun i => LinearMap.ext_ring (h i)

/-- A map that raises the degrees of the generators by `c` has degree `c`. -/
theorem genDesc_mem {x : I → X.carrier} {c : ℤ} (hx : ∀ i, x i ∈ X.grading (s i + c)) {e : ℤ}
    {m : (shiftSum A s).carrier} (hm : m ∈ (shiftSum A s).grading e) :
    genDesc s x m ∈ X.grading (e + c) := by
  classical
  rw [← DirectSum.sum_support_of m, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := X.smul_mem ((mem_sumGrading _).1 hm i) (hx i)
  rw [← add_assoc, sub_add_cancel] at this
  exact (congrArg (· ∈ X.grading (e + c)) (genDesc_lof x i (m i))).mpr this

/-- A map that keeps the degrees of the generators has degree zero. -/
theorem genDesc_mem_zero {x : I → X.carrier} (hx : ∀ i, x i ∈ X.grading (s i)) {e : ℤ}
    {m : (shiftSum A s).carrier} (hm : m ∈ (shiftSum A s).grading e) :
    genDesc s x m ∈ X.grading e := by
  rw [← add_zero e]
  exact genDesc_mem (fun i => (add_zero (s i)).symm ▸ hx i) hm

end Mod

/-- A p-DG module `P` has property (P) when it has an exhaustive filtration `F 0 = 0`, `F 1`, … by
p-DG submodules whose associated graded modules `F (r + 1) / F r` are direct sums of shifts `A{s}`
of the algebra. The inclusions are `ι r : F r ⟶ P` and `j r : F r ⟶ F (r + 1)`, and `q` is the
projection of `F (r + 1)` onto its quotient by `F r`. -/
def Mod.HasPropertyP (P : Mod A) : Prop :=
  ∃ (F : ℕ → Mod A) (j : ∀ r, F r ⟶ F (r + 1)) (ι : ∀ r, F r ⟶ P), Subsingleton (F 0).carrier ∧
    (∀ r, Function.Injective (ι r).toLinearMap) ∧ (∀ r, j r ≫ ι (r + 1) = ι r) ∧
    (∀ x, ∃ r y, (ι r).toLinearMap y = x) ∧
    ∀ r, ∃ (I : Type u) (s : I → ℤ) (q : F (r + 1) ⟶ Mod.shiftSum A s),
      Function.Surjective q.toLinearMap ∧
        ∀ y, q.toLinearMap y = 0 ↔ ∃ x, (j r).toLinearMap x = y

end Ring

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ} {A : Alg k p δ}

/-- If `F' / F` is a direct sum of shifts of the algebra, a lift on `F` of a morphism on `F'`
through a surjective quasi-isomorphism extends to a lift on `F'`. -/
theorem IsQuasiIso.exists_extension {F F' : Mod A} {I : Type u} {s : I → ℤ} {j : F ⟶ F'}
    {q : F' ⟶ Mod.shiftSum A s} (hj : Function.Injective j.toLinearMap)
    (hq : Function.Surjective q.toLinearMap)
    (hex : ∀ y, q.toLinearMap y = 0 ↔ ∃ x, j.toLinearMap x = y) {Y W : Mod A} {v : Y ⟶ W}
    (hv' : IsQuasiIso v) (hv : Function.Surjective v.toLinearMap) (g : F ⟶ Y) (f : F' ⟶ W)
    (h : g ≫ v = j ≫ f) : ∃ g' : F' ⟶ Y, j ≫ g' = g ∧ g' ≫ v = f := by
  have hgf : ∀ m, v.toLinearMap (g.toLinearMap m) = f.toLinearMap (j.toLinearMap m) := fun m =>
    congrArg (fun φ : F ⟶ W => φ.toLinearMap m) h
  choose x hx hqx using fun i =>
    Mod.exists_mem_grading_of_surjective hq (Mod.gen_mem (A := A) (s := s) i)
  choose z hz using fun i => (hex (F'.d (x i))).1 (by rw [q.map_d, hqx, Mod.d_gen])
  have hzm : ∀ i, z i ∈ F.grading (s i + δ) := fun i =>
    Mod.mem_grading_of_map_mem hj (by rw [hz]; exact F'.map_mem _ _ (hx i))
  have hzp : ∀ i, (F.d ^ (p - 1)) (z i) = 0 := fun i => hj (by
    rw [j.map_pow, hz, ← Module.End.mul_apply _ F'.d, ← pow_succ,
      Nat.sub_add_cancel (Fact.out : p.Prime).pos, F'.pow_eq_zero, map_zero, LinearMap.zero_apply])
  choose y hy hvy hdy using fun i => hv'.exists_d_eq hv (f.map_mem _ _ (hx i))
    (g.map_mem _ _ (hzm i)) (by rw [hgf, hz, f.map_d]) (by rw [← g.map_pow, hzp, map_zero])
  let σ := Mod.genDesc s x
  have hqσ : ∀ m, q.toLinearMap (σ m) = m := LinearMap.congr_fun
    (Mod.gen_ext (f := q.toLinearMap.comp σ) (g := LinearMap.id) fun i =>
      (congrArg q.toLinearMap (Mod.genDesc_gen x i)).trans (hqx i))
  have hker : ∀ m, m - σ (q.toLinearMap m) ∈ LinearMap.range j.toLinearMap := fun m =>
    (hex _).1 (by rw [map_sub, hqσ, sub_self])
  let r : F'.carrier →ₗ[A.carrier] F.carrier :=
    (LinearEquiv.ofInjective j.toLinearMap hj).symm.toLinearMap.comp
      ((LinearMap.id - σ.comp q.toLinearMap).codRestrict _ hker)
  have hjr : ∀ m, j.toLinearMap (r m) = m - σ (q.toLinearMap m) := fun m =>
    congrArg Subtype.val ((LinearEquiv.ofInjective j.toLinearMap hj).apply_symm_apply _)
  let g₁ : F'.carrier →ₗ[A.carrier] Y.carrier :=
    g.toLinearMap.comp r + (Mod.genDesc s y).comp q.toLinearMap
  have hqj : ∀ m, q.toLinearMap (j.toLinearMap m) = 0 := fun m => (hex _).2 ⟨m, rfl⟩
  have hrj : ∀ m, r (j.toLinearMap m) = m := fun m => hj (by rw [hjr, hqj, map_zero, sub_zero])
  have hσx : ∀ i, σ (q.toLinearMap (x i)) = x i := fun i =>
    (congrArg σ (hqx i)).trans (Mod.genDesc_gen x i)
  have hrx : ∀ i, r (x i) = 0 := fun i => hj (by rw [hjr, hσx, sub_self, map_zero])
  have hg₁j : ∀ m, g₁ (j.toLinearMap m) = g.toLinearMap m := fun m => by
    simp only [g₁, LinearMap.add_apply, LinearMap.comp_apply, hrj, hqj, map_zero, add_zero]
  have hg₁x : ∀ i, g₁ (x i) = y i := fun i => by
    simp only [g₁, LinearMap.add_apply, LinearMap.comp_apply, hrx, map_zero, zero_add]
    exact (congrArg _ (hqx i)).trans (Mod.genDesc_gen y i)
  have ext : ∀ {X : Mod A} (a b : F'.carrier →ₗ[A.carrier] X.carrier),
      (∀ m, a (j.toLinearMap m) = b (j.toLinearMap m)) → (∀ i, a (x i) = b (x i)) →
        ∀ m, a m = b m := fun {X} a b h₁ h₂ m => by
    have hσ : a.comp σ = b.comp σ := Mod.gen_ext fun i => (congrArg a (Mod.genDesc_gen x i)).trans
      ((h₂ i).trans (congrArg b (Mod.genDesc_gen x i)).symm)
    rw [← sub_add_cancel m (σ (q.toLinearMap m)), ← hjr, map_add, map_add, h₁]
    exact congrArg (_ + ·) (LinearMap.congr_fun hσ _)
  refine ⟨⟨g₁, fun e m hm => ?_, fun m => ?_⟩, Mod.hom_ext hg₁j, Mod.hom_ext fun m => ?_⟩
  · have hqm := q.map_mem e m hm
    refine add_mem (g.map_mem e _ (Mod.mem_grading_of_map_mem hj ?_)) (Mod.genDesc_mem_zero hy hqm)
    rw [hjr]
    exact sub_mem hm (Mod.genDesc_mem_zero hx hqm)
  · refine (sub_eq_zero.1 (ext (Mod.commA g₁) 0 (fun m => ?_) (fun i => ?_) m)).symm
    · exact sub_eq_zero.2 (by rw [← j.map_d, hg₁j, hg₁j, g.map_d])
    · exact sub_eq_zero.2 (by rw [← hz, hg₁j, hg₁x, hdy])
  · exact ext (v.toLinearMap.comp g₁) f.toLinearMap
      (fun m => (congrArg v.toLinearMap (hg₁j m)).trans (hgf m))
      (fun i => (congrArg v.toLinearMap (hg₁x i)).trans (hvy i)) m

/-- **A module with property (P) is cofibrant**, over a field. -/
theorem Mod.HasPropertyP.isCofibrant [CharP k p] {P : Mod A} (hP : P.HasPropertyP) :
    Checks.PDGDerivedTensor.IsCofibrant P := by
  intro Y W v hv hv' f
  obtain ⟨F, j, ι, h0, hι, hjι, hF, hq⟩ := hP
  have hjι' : ∀ r x, (ι (r + 1)).toLinearMap ((j r).toLinearMap x) = (ι r).toLinearMap x :=
    fun r x => congrArg (fun φ : F r ⟶ P => φ.toLinearMap x) (hjι r)
  have hj : ∀ r, Function.Injective (j r).toLinearMap := fun r x y h =>
    hι r ((hjι' r x).symm.trans ((congrArg _ h).trans (hjι' r y)))
  have step : ∀ r (g : {g : F r ⟶ Y // g ≫ v = ι r ≫ f}),
      ∃ g' : {g : F (r + 1) ⟶ Y // g ≫ v = ι (r + 1) ≫ f}, j r ≫ g'.1 = g.1 := fun r g => by
    obtain ⟨I, s, q, hqs, hqk⟩ := hq r
    obtain ⟨g', h1, h2⟩ := hv'.exists_extension (hj r) hqs hqk hv g.1 (ι (r + 1) ≫ f) (by
      rw [g.2, ← Category.assoc, hjι])
    exact ⟨⟨g', h2⟩, h1⟩
  choose next hnext using step
  let G : ∀ r, {g : F r ⟶ Y // g ≫ v = ι r ≫ f} := fun r => Nat.rec
    ⟨0, hom_ext fun m => by rw [Subsingleton.elim m 0, map_zero, map_zero]⟩ next r
  have hG : ∀ r x, (G (r + 1)).1.toLinearMap ((j r).toLinearMap x) = (G r).1.toLinearMap x :=
    fun r x => congrArg (fun φ : F r ⟶ Y => φ.toLinearMap x) (hnext r (G r))
  have lift : ∀ (r t : ℕ), r ≤ t → ∀ x : (F r).carrier, ∃ y : (F t).carrier,
      (ι t).toLinearMap y = (ι r).toLinearMap x ∧
        (G t).1.toLinearMap y = (G r).1.toLinearMap x := fun r t h x => by
    induction t, h using Nat.le_induction with
    | base => exact ⟨x, rfl, rfl⟩
    | succ t _ ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      exact ⟨(j t).toLinearMap y, (hjι' _ _).trans hy, (hG _ _).trans hy'⟩
  choose l y hy using hF
  let g₀ : P.carrier → Y.carrier := fun x => (G (l x)).1.toLinearMap (y x)
  have hg₀ : ∀ r a, g₀ ((ι r).toLinearMap a) = (G r).1.toLinearMap a := fun r a => by
    obtain ⟨b, hb, hb'⟩ := lift r (max r (l ((ι r).toLinearMap a))) (le_max_left _ _) a
    obtain ⟨c, hc, hc'⟩ := lift _ (max r (l ((ι r).toLinearMap a))) (le_max_right _ _)
      (y ((ι r).toLinearMap a))
    rw [← hb', hι _ (hb.trans ((hy _).symm.trans hc.symm))]
    exact hc'.symm
  have hF : ∀ x, ∃ r a, (ι r).toLinearMap a = x := fun x => ⟨l x, y x, hy x⟩
  have hadd : ∀ x x', g₀ (x + x') = g₀ x + g₀ x' := fun x x' => by
    obtain ⟨a, ha, -⟩ := lift (l x) (max (l x) (l x')) (le_max_left _ _) (y x)
    obtain ⟨b, hb, -⟩ := lift (l x') (max (l x) (l x')) (le_max_right _ _) (y x')
    rw [← hy x, ← hy x', ← ha, ← hb, ← map_add, hg₀, hg₀, hg₀, map_add]
  have hsmul : ∀ (c : A.carrier) x, g₀ (c • x) = c • g₀ x := fun c x => by
    obtain ⟨r, a, rfl⟩ := hF x
    rw [← map_smul, hg₀, hg₀, map_smul]
  refine ⟨⟨⟨⟨g₀, hadd⟩, hsmul⟩, fun e x hx => ?_, fun x => ?_⟩, hom_ext fun x => ?_⟩
  · obtain ⟨r, a, rfl⟩ := hF x
    exact (congrArg (· ∈ Y.grading e) (hg₀ r a)).mpr
      ((G r).1.map_mem e a (mem_grading_of_map_mem (hι r) hx))
  · obtain ⟨r, a, rfl⟩ := hF x
    change g₀ (P.d ((ι r).toLinearMap a)) = Y.d (g₀ ((ι r).toLinearMap a))
    rw [← (ι r).map_d, hg₀, hg₀, (G r).1.map_d]
  · obtain ⟨r, a, rfl⟩ := hF x
    exact (congrArg v.toLinearMap (hg₀ r a)).trans
      (congrArg (fun φ : F r ⟶ W => φ.toLinearMap a) (G r).2)

end Field

end PDG
