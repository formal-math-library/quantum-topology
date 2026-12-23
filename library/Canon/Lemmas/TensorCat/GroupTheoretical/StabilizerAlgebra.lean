/-
The stabiliser of a simple object, its cochain and the algebra acting on it.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.HomComponents
import Canon.Lemmas.TensorCat.GroupTheoretical.StabilizerCochain
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraModules
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The algebra of a simple object in a right module category over `Vec_G^ω`

Let `m` be a simple object with scalar endomorphisms in a right module category over
`Vec_G^ω`. The elements `g` with `m ⊙ᵣ δ_g ≅ m` form a subgroup `S`
(`TensorCat.RightAction.stabilizer`); there is a function `ψ` on `S` with coboundary `ω`
(`TensorCat.RightAction.exists_cochain_stabilizer`); and an algebra with one basis vector in
each degree of `S`, multiplied by `ψ`, acts on `m` by a universal evaluation
(`TensorCat.RightAction.exists_universal_action`): it is the internal End of `m`.
-/

universe u w w'

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction
open scoped MonObj

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The product of two lines of a subgroup picks the generator. -/
theorem subgroupTensorIso_hom_eq_pick {S : Subgroup G} (a b : S) :
    (subgroupTensorIso (k := k) (ω := ω) a b).hom =
      pick (single k ω (a : G) ⊗ single k ω (b : G)) (single k ω ((a * b : S) : G)) default
        rfl := by
  apply hom_ext
  intro i j
  rw [mat_pick]
  change (if Equiv.prodPUnit PUnit i = j then ((1 : kˣ) : k) else 0) = _
  rw [if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _), Units.val_one]

/-- Picking generators composes through a right whiskering. -/
theorem pick_whiskerRight_comp_pick {X Y Z W : VecG k ω} [Unique X.ι] [Unique Y.ι] [Unique Z.ι]
    [Unique W.ι] (h : X.deg default = Y.deg default)
    (h' : (Y ⊗ Z).deg default = W.deg default) :
    pick X Y default h ▷ Z ≫ pick (Y ⊗ Z) W default h' =
      pick (X ⊗ Z) W default (by rw [← h']; exact congrArg (· * Z.deg default) h) := by
  apply hom_ext
  intro i j
  rw [mat_comp_apply, Fintype.sum_unique, mat_whiskerRight, if_pos (Subsingleton.elim _ _),
    mat_pick, mat_pick, mat_pick, if_pos (Subsingleton.elim _ _),
    if_pos (Subsingleton.elim _ _), one_mul]

/-- Picking generators composes through a left whiskering. -/
theorem whiskerLeft_pick_comp_pick {X Y Z W : VecG k ω} [Unique X.ι] [Unique Y.ι] [Unique Z.ι]
    [Unique W.ι] (h : X.deg default = Y.deg default)
    (h' : (Z ⊗ Y).deg default = W.deg default) :
    Z ◁ pick X Y default h ≫ pick (Z ⊗ Y) W default h' =
      pick (Z ⊗ X) W default (by rw [← h']; exact congrArg (Z.deg default * ·) h) := by
  apply hom_ext
  intro i j
  rw [mat_comp_apply, Fintype.sum_unique, mat_whiskerLeft, if_pos (Subsingleton.elim _ _),
    mat_pick, mat_pick, mat_pick, if_pos (Subsingleton.elim _ _),
    if_pos (Subsingleton.elim _ _), one_mul]

/-- Picking generators composes. -/
theorem pick_comp_pick {X Y W : VecG k ω} [Unique X.ι] [Unique Y.ι] [Unique W.ι]
    (h : X.deg default = Y.deg default) (h' : Y.deg default = W.deg default) :
    pick X Y default h ≫ pick Y W default h' = pick X W default (h.trans h') := by
  apply hom_ext
  intro i j
  rw [mat_pick_comp, mat_pick, mat_pick]

/-- The associator on lines is the value of `ω` times picking the generator. -/
theorem associator_hom_comp_pick {X Y Z W : VecG k ω} [Unique X.ι] [Unique Y.ι] [Unique Z.ι]
    [Unique W.ι] (h : (X ⊗ Y ⊗ Z).deg default = W.deg default) :
    (α_ X Y Z).hom ≫ pick (X ⊗ Y ⊗ Z) W default h =
      (ω.1 (X.deg default) (Y.deg default) (Z.deg default) : k) •
        pick ((X ⊗ Y) ⊗ Z) W default (by rw [← h]; exact mul_assoc _ _ _) := by
  apply hom_ext
  intro i j
  obtain rfl := Subsingleton.elim i default
  rw [mat_associator_hom_comp, mat_smul_apply, mat_pick, mat_pick]
  rfl

end VecG

namespace RightAction

section Isos

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalRightAction C D]

/-- An isomorphism of acting objects, acting on an object. -/
@[simps]
def homRightIso (m : D) {x y : C} (e : x ≅ y) : m ⊙ᵣ x ≅ m ⊙ᵣ y where
  hom := m ⊴ᵣ e.hom
  inv := m ⊴ᵣ e.inv

/-- An isomorphism of objects, acted on by an object. -/
@[simps]
def homLeftIso {m n : D} (e : m ≅ n) (x : C) : m ⊙ᵣ x ≅ n ⊙ᵣ x where
  hom := e.hom ⊵ᵣ x
  inv := e.inv ⊵ᵣ x

end Isos

open VecG

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {D : Type w} [Category.{w'} D] [Preadditive D] [Linear k D]
  [MonoidalRightAction (VecG k ω) D]

variable (k ω) in
omit [Preadditive D] [Linear k D] in
/-- Acting on the right by `δ_g` is an equivalence. -/
theorem isEquivalence_actionRight_single (g : G) :
    (actionRight D (single k ω g)).IsEquivalence := by
  let e : ∀ a b : G, a * b = 1 → (single k ω a ⊗ single k ω b ≅ 𝟙_ (VecG k ω)) := fun a b h =>
    singleTensorIso a b ≪≫ eqToIso (show single k ω (a * b) = single k ω 1 by rw [h])
  let unitIso : ∀ a b : G, a * b = 1 → (𝟭 D ≅ actionRight D (single k ω a) ⋙
      actionRight D (single k ω b)) := fun a b h =>
    NatIso.ofComponents (fun n => (ρᵣ n).symm ≪≫ homRightIso n (e a b h).symm ≪≫
      αᵣ n (single k ω a) (single k ω b)) fun {x y} f => by
        change f ≫ (ρᵣ y).inv ≫ y ⊴ᵣ (e a b h).inv ≫ (αᵣ y _ _).hom =
          ((ρᵣ x).inv ≫ x ⊴ᵣ (e a b h).inv ≫ (αᵣ x _ _).hom) ≫ (f ⊵ᵣ single k ω a) ⊵ᵣ single k ω b
        rw [← actionUnitIso_inv_naturality_assoc, ← action_exchange_assoc]
        simp [actionHomLeft_tensor]
  exact (CategoryTheory.Equivalence.mk (actionRight D (single k ω g))
    (actionRight D (single k ω g⁻¹)) (unitIso g g⁻¹ (mul_inv_cancel g))
    (unitIso g⁻¹ g (inv_mul_cancel g)).symm).isEquivalence_functor

variable (k ω) in
omit [Linear k D] in
/-- The translates of a simple object are simple. -/
theorem simple_action_single (m : D) [Simple m] (g : G) : Simple (m ⊙ᵣ single k ω g) :=
  haveI := isEquivalence_actionRight_single k ω (D := D) g
  simple_obj (actionRight D (single k ω g)) m

/-- The elements `g` with `m ⊙ᵣ δ_g ≅ m`. -/
def stabilizer (k : Type u) [Field k] {G : Type} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) {D : Type w} [Category.{w'} D]
    [MonoidalRightAction (VecG k ω) D] (m : D) : Subgroup G where
  carrier := {g | Nonempty (m ⊙ᵣ single k ω g ≅ m)}
  one_mem' := ⟨ρᵣ m⟩
  mul_mem' := by
    rintro a b ⟨x⟩ ⟨y⟩
    exact ⟨homRightIso m (singleTensorIso a b).symm ≪≫ αᵣ m _ _ ≪≫
      homLeftIso x (single k ω b) ≪≫ y⟩
  inv_mem' := by
    rintro a ⟨x⟩
    exact ⟨(homLeftIso x (single k ω a⁻¹)).symm ≪≫ (αᵣ m _ _).symm ≪≫
      homRightIso m (singleTensorIso a a⁻¹ ≪≫
        eqToIso (show single k ω (a * a⁻¹) = single k ω 1 by rw [mul_inv_cancel])) ≪≫ ρᵣ m⟩

/-- No morphism but zero goes from `m ⊙ᵣ δ_g` to the simple object `m` outside the
stabiliser. -/
theorem eq_zero_of_not_mem_stabilizer [HasKernels D] (m : D) [Simple m] {g : G}
    (hg : g ∉ stabilizer k ω m) (x : m ⊙ᵣ single k ω g ⟶ m) : x = 0 := by
  have := simple_action_single k ω m g
  by_contra hx
  have := isIso_of_hom_simple hx
  exact hg ⟨asIso x⟩

/-- A morphism into an object with scalar endomorphisms is a multiple of an isomorphism. -/
theorem exists_eq_smul_iso {m X : D} (hend : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m) (i : X ≅ m)
    (x : X ⟶ m) : ∃ c : k, x = c • i.hom := by
  obtain ⟨c, hc⟩ := hend (i.inv ≫ x)
  refine ⟨c, ?_⟩
  have := congrArg (i.hom ≫ ·) hc
  simpa using this

variable [IsLinearRightAction k (VecG k ω) D]

/-- The stabiliser of a simple object with scalar endomorphisms carries a cochain, and the
coboundary of this cochain is `ω`. -/
theorem exists_cochain_stabilizer (m : D) [Simple m]
    (hend : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m) :
    ∃ ψ : stabilizer k ω m → stabilizer k ω m → kˣ,
      IsStableCochain (ω := ω) m (stabilizer k ω m) ψ ∧
        ∀ a b c : stabilizer k ω m,
          ψ a b * ψ (a * b) c = ω.1 (a : G) (b : G) (c : G) * (ψ b c * ψ a (b * c)) := by
  let u : ∀ a : stabilizer k ω m, m ⊙ᵣ single k ω (a : G) ≅ m := fun a => Classical.choice a.2
  let P : ∀ a b : stabilizer k ω m, m ⊙ᵣ (single k ω (a : G) ⊗ single k ω (b : G)) ≅ m :=
    fun a b => homRightIso m (subgroupTensorIso a b) ≪≫ u (a * b)
  have hnz : ∀ a b, stableComp (fun c => (u c).hom) a b ≠ 0 := fun a b h0 => id_nonzero m (by
    have h1 := congrArg (fun f => ((αᵣ m (single k ω (a : G)) (single k ω (b : G))) ≪≫
      homLeftIso (u a) (single k ω (b : G)) ≪≫ u b).inv ≫ f) h0
    simpa [stableComp] using h1)
  have hψ : ∀ a b, ∃ c : kˣ, stableComp (fun c => (u c).hom) a b = (c : k) • (P a b).hom := by
    intro a b
    obtain ⟨c, hc⟩ := exists_eq_smul_iso hend (P a b) (stableComp (fun c => (u c).hom) a b)
    exact ⟨Units.mk0 c fun h => hnz a b (by rw [hc, h, zero_smul]), hc⟩
  choose ψ hψ using hψ
  refine ⟨ψ, ⟨u, fun a b => hψ a b⟩, fun a b c => ?_⟩
  -- the triple composite, bracketed in two ways
  let K : m ⊙ᵣ ((single k ω (a : G) ⊗ single k ω (b : G)) ⊗ single k ω (c : G)) ⟶ m :=
    (αᵣ m _ _).hom ≫ (αᵣ m (single k ω (a : G)) (single k ω (b : G))).hom ⊵ᵣ _ ≫
      ((u a).hom ⊵ᵣ single k ω (b : G)) ⊵ᵣ single k ω (c : G) ≫
        (u b).hom ⊵ᵣ single k ω (c : G) ≫ (u c).hom
  let Q : m ⊙ᵣ ((single k ω (a : G) ⊗ single k ω (b : G)) ⊗ single k ω (c : G)) ⟶ m :=
    m ⊴ᵣ pick ((single k ω (a : G) ⊗ single k ω (b : G)) ⊗ single k ω (c : G))
      (single k ω ((a * b * c : stabilizer k ω m) : G)) default rfl ≫ (u (a * b * c)).hom
  have hQ : Q ≠ 0 := fun h0 => by
    have h1 := congrArg (fun f => m ⊴ᵣ pick (single k ω ((a * b * c : stabilizer k ω m) : G))
      ((single k ω (a : G) ⊗ single k ω (b : G)) ⊗ single k ω (c : G)) default rfl ≫ f) h0
    simp only [Q, ← Category.assoc, ← actionHomRight_comp, pick_comp_pick, comp_zero] at h1
    have h2 : pick (single k ω ((a * b * c : stabilizer k ω m) : G))
        (single k ω ((a * b * c : stabilizer k ω m) : G)) default rfl = 𝟙 _ := by
      apply hom_ext
      intro i j
      rw [mat_pick, mat_id_apply, if_pos (Subsingleton.elim _ _)]
    rw [h2, actionHomRight_id, Category.id_comp] at h1
    exact id_nonzero m (by simpa using congrArg ((u (a * b * c)).inv ≫ ·) h1)
  have h1 : K = ((ψ a b : k) * (ψ (a * b) c : k)) • Q := by
    calc K = (αᵣ m _ _).hom ≫
          stableComp (fun c => (u c).hom) a b ⊵ᵣ single k ω (c : G) ≫ (u c).hom := by
          simp [K, stableComp]
      _ = (ψ a b : k) • (m ⊴ᵣ ((subgroupTensorIso a b).hom ▷ single k ω (c : G)) ≫
            stableComp (fun c => (u c).hom) (a * b) c) := by
          rw [hψ, IsLinearRightAction.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul]
          simp [P, stableComp]
      _ = _ := by
          rw [hψ, Linear.comp_smul, smul_smul]
          simp only [P, Iso.trans_hom, homRightIso_hom, ← Category.assoc,
            ← actionHomRight_comp, subgroupTensorIso_hom_eq_pick, pick_whiskerRight_comp_pick]
          rfl
  have h2 : K = ((ω.1 (a : G) (b : G) (c : G) : k) * ((ψ b c : k) * (ψ a (b * c) : k))) • Q := by
    have hR : ∀ (d : stabilizer k ω m) (hd : d = a * b * c)
        (hp : ((single k ω (a : G) ⊗ single k ω (b : G)) ⊗ single k ω (c : G)).deg default =
          (single k ω (d : G)).deg default),
        m ⊴ᵣ pick _ (single k ω (d : G)) default hp ≫ (u d).hom = Q := by
      rintro d rfl hp
      rfl
    calc K = m ⊴ᵣ (α_ _ _ _).hom ≫ (αᵣ m (single k ω (a : G))
          (single k ω (b : G) ⊗ single k ω (c : G))).hom ≫
          (u a).hom ⊵ᵣ (single k ω (b : G) ⊗ single k ω (c : G)) ≫
            stableComp (fun c => (u c).hom) b c := by
          simp [K, stableComp, actionHomLeft_tensor]
      _ = (ψ b c : k) • (m ⊴ᵣ ((α_ _ _ _).hom ≫
            single k ω (a : G) ◁ (subgroupTensorIso b c).hom) ≫
            stableComp (fun c => (u c).hom) a (b * c)) := by
          rw [hψ]
          simp only [Linear.comp_smul, P, Iso.trans_hom, homRightIso_hom, stableComp,
            actionHomRight_comp, Category.assoc]
          erw [← action_exchange_assoc, action_actionHomRight_assoc]
          simp only [Iso.hom_inv_id_assoc]
      _ = _ := by
          rw [hψ, Linear.comp_smul, smul_smul]
          simp only [P, Iso.trans_hom, homRightIso_hom]
          rw [← Category.assoc, ← actionHomRight_comp, Category.assoc,
            subgroupTensorIso_hom_eq_pick, subgroupTensorIso_hom_eq_pick,
            whiskerLeft_pick_comp_pick, associator_hom_comp_pick,
            IsLinearRightAction.actionHomRight_smul, Linear.smul_comp, smul_smul,
            hR _ (mul_assoc a b c).symm]
          congr 1
          change (ψ b c : k) * (ψ a (b * c) : k) * (ω.1 (a : G) (b : G) (c : G) : k) = _
          ring
  have h3 := h1.symm.trans h2
  rw [← sub_eq_zero, ← sub_smul] at h3
  apply Units.ext
  simp only [Units.val_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hQ)

/-- An algebra with one basis vector in each degree of the stabiliser, multiplied by a cochain
of `m`, acts on `m` by a universal evaluation: it is the internal End of `m`. -/
theorem exists_universal_action [HasKernels D] {m : D} [Simple m]
    (hend : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m)
    {ψ : stabilizer k ω m → stabilizer k ω m → kˣ}
    (hψ : IsStableCochain (ω := ω) m (stabilizer k ω m) ψ)
    [Fintype (stabilizer k ω m)] [DecidableEq (stabilizer k ω m)]
    [MonObj (Obj.of k ω (stabilizer k ω m) Subtype.val : VecG k ω)]
    (hμ : ∀ a b : stabilizer k ω m,
      mat (μ[(Obj.of k ω (stabilizer k ω m) Subtype.val : VecG k ω)]) (a, b) (a * b) = ψ a b) :
    ∃ u : m ⊙ᵣ (Obj.of k ω (stabilizer k ω m) Subtype.val : VecG k ω) ⟶ m,
      IsUniversalEvaluation u ∧
      m ⊴ᵣ η[(Obj.of k ω (stabilizer k ω m) Subtype.val : VecG k ω)] ≫ u = (ρᵣ m).hom ∧
      m ⊴ᵣ μ[(Obj.of k ω (stabilizer k ω m) Subtype.val : VecG k ω)] ≫ u =
        (αᵣ m _ _).hom ≫ u ⊵ᵣ _ ≫ u := by
  obtain ⟨w, hw⟩ := hψ
  let A : VecG k ω := Obj.of k ω (stabilizer k ω m) Subtype.val
  let u : m ⊙ᵣ A ⟶ m := sumEval (h := A) fun a => (w a).hom
  have hu : ∀ a : stabilizer k ω m, m ⊴ᵣ incl A a ≫ u = (w a).hom :=
    fun a => incl_sumEval (h := A) (fun a => (w a).hom) a
  have hdeg : Function.Injective A.deg := Subtype.val_injective
  have huniv : IsUniversalEvaluation u := by
    refine isUniversalEvaluation_of_single u fun g => ?_
    by_cases hg : g ∈ stabilizer k ω m
    · obtain ⟨a, rfl⟩ : ∃ a : stabilizer k ω m, (a : G) = g := ⟨⟨g, hg⟩, rfl⟩
      have hval : ∀ c : k, evalLinear (k := k) u (single k ω (a : G)) (c • incl A a) =
          c • (w a).hom := by
        intro c
        rw [map_smul, evalLinear_apply]
        exact congrArg (c • ·) (hu a)
      have hall : ∀ f : single k ω (a : G) ⟶ A, ∃ c : k, f = c • incl A a := by
        intro f
        refine ⟨mat f PUnit.unit a, hom_ext fun i q => ?_⟩
        rw [mat_smul_apply, mat_incl]
        by_cases hq : a = q
        · subst hq
          rw [if_pos rfl, mul_one]
        · rw [if_neg hq, mul_zero]
          exact mat_eq_zero f fun hd => hq (hdeg hd)
      refine ⟨fun f f' hf => ?_, fun x => ?_⟩
      · obtain ⟨c, rfl⟩ := hall f
        obtain ⟨c', rfl⟩ := hall f'
        have h1 : c • (w a).hom = c' • (w a).hom :=
          (hval c).symm.trans ((show _ = _ from hf).trans (hval c'))
        rw [← sub_eq_zero, ← sub_smul] at h1
        rcases smul_eq_zero.1 h1 with h | h
        · rw [sub_eq_zero.1 h]
        · exact absurd (by simpa using congrArg ((w a).inv ≫ ·) h) (id_nonzero m)
      · obtain ⟨c, hc⟩ := exists_eq_smul_iso hend (w a) x
        exact ⟨c • incl A a, (hval c).trans hc.symm⟩
    · refine ⟨fun f f' _ => hom_ext fun i q => ?_, fun x => ⟨0, ?_⟩⟩
      · have hne : g ≠ (q : G) := fun h => hg (h ▸ q.2)
        rw [mat_eq_zero f hne, mat_eq_zero f' hne]
      · rw [eq_zero_of_not_mem_stabilizer m hg x]
        exact map_zero (evalLinear (k := k) u (single k ω g))
  have hcomp : ∀ a b : stabilizer k ω m, (incl A a ⊗ₘ incl A b) ≫ μ[A] =
      (ψ a b : k) • ((subgroupTensorIso a b).hom ≫ incl A (a * b)) := by
    intro a b
    apply hom_ext
    rintro ⟨i, j⟩ q
    rw [mat_smul_apply, subgroupTensorIso_hom_eq_pick, mat_pick_comp, mat_comp_apply]
    erw [Finset.sum_eq_single ((a, b) : A.ι × A.ι)]
    rw [mat_tensorHom, mat_incl, mat_incl, if_pos rfl, if_pos rfl, one_mul, one_mul, mat_incl]
    · by_cases hq : a * b = q
      · subst hq
        rw [if_pos rfl, mul_one]
        exact hμ a b
      · rw [if_neg hq, mul_zero]
        exact mat_eq_zero (X := A ⊗ A) μ[A] fun hd => hq (hdeg hd)
    · rintro ⟨a', b'⟩ - hne
      rw [mat_tensorHom, mat_incl, mat_incl]
      by_cases h1 : a = a'
      · subst h1
        rw [if_pos rfl, if_neg fun h2 => hne (by rw [h2]), mul_zero, zero_mul]
      · rw [if_neg h1, zero_mul, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hmul : m ⊴ᵣ μ[A] ≫ u = (αᵣ m A A).hom ≫ u ⊵ᵣ A ≫ u := by
    refine hom_ext_components fun p => ?_
    obtain ⟨a, b⟩ := p
    have hincl : incl (A ⊗ A) ((a, b) : A.ι × A.ι) =
        pick (single k ω ((a : G) * b)) (single k ω (a : G) ⊗ single k ω (b : G)) default rfl ≫
          (incl A a ⊗ₘ incl A b) := by
      apply hom_ext
      rintro i ⟨a', b'⟩
      erw [mat_pick_comp, mat_tensorHom, mat_incl, mat_incl, mat_incl]
      by_cases h : (a, b) = (a', b')
      · cases h
        rw [if_pos rfl, if_pos rfl, if_pos rfl, one_mul]
      · rw [if_neg h]
        refine (mul_eq_zero.2 ?_).symm
        by_cases h1 : a = a'
        · exact Or.inr (if_neg fun h2 : b = b' => h (Prod.ext h1 h2))
        · exact Or.inl (if_neg h1)
    have key : m ⊴ᵣ (incl A a ⊗ₘ incl A b) ≫ m ⊴ᵣ μ[A] ≫ u =
        m ⊴ᵣ (incl A a ⊗ₘ incl A b) ≫ (αᵣ m A A).hom ≫ u ⊵ᵣ A ≫ u := by
      rw [← Category.assoc, ← actionHomRight_comp, hcomp,
        IsLinearRightAction.actionHomRight_smul, Linear.smul_comp, actionHomRight_comp,
        Category.assoc, hu, ← hw a b, stableComp, MonoidalCategory.tensorHom_def,
        actionHomRight_comp, actionHomRight_whiskerRight, whiskerRight_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [action_exchange_assoc, ← comp_actionHomLeft_assoc, hu, hu]
    refine Eq.trans ?_ ((congrArg (m ⊴ᵣ pick (single k ω ((a : G) * b))
      (single k ω (a : G) ⊗ single k ω (b : G)) default rfl ≫ ·) key).trans ?_)
    · rw [hincl, actionHomRight_comp, Category.assoc]
    · rw [hincl, actionHomRight_comp, Category.assoc]
  refine ⟨u, huniv, ?_, hmul⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_iso hend (ρᵣ m) (m ⊴ᵣ η[A] ≫ u)
  have h1 : (αᵣ m (𝟙_ (VecG k ω)) A).hom ≫ (ρᵣ m).hom ⊵ᵣ A ≫ u =
      c • ((αᵣ m (𝟙_ (VecG k ω)) A).hom ≫ (ρᵣ m).hom ⊵ᵣ A ≫ u) :=
    calc (αᵣ m (𝟙_ (VecG k ω)) A).hom ≫ (ρᵣ m).hom ⊵ᵣ A ≫ u
        = m ⊴ᵣ (η[A] ▷ A ≫ μ[A]) ≫ u := by
          rw [MonObj.one_mul, actionHom_leftUnitor, Category.assoc]
      _ = (αᵣ m (𝟙_ (VecG k ω)) A).hom ≫ (m ⊴ᵣ η[A] ≫ u) ⊵ᵣ A ≫ u := by
          rw [actionHomRight_comp, Category.assoc, hmul, actionHomRight_whiskerRight]
          simp
      _ = _ := by
          rw [hc, IsLinearRightAction.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul]
  have h2 : u = c • u := by
    have := congrArg (fun f => (αᵣ m (𝟙_ (VecG k ω)) A).inv ≫ f) h1
    simp only [Iso.inv_hom_id_assoc, Linear.comp_smul] at this
    have := congrArg (fun f => (ρᵣ m).inv ⊵ᵣ A ≫ f) this
    simpa using this
  have hc1 : c = 1 := by
    let o : stabilizer k ω m := 1
    have h3 := congrArg (fun f => (w o).inv ≫ m ⊴ᵣ incl A o ≫ f) h2
    simp only [Linear.comp_smul] at h3
    rw [hu, Iso.inv_hom_id] at h3
    have h4 : (1 - c) • 𝟙 m = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right (id_nonzero m))).symm
  rw [hc, hc1, one_smul]

end RightAction

end TensorCat
