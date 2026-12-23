/-
Modules over twisted group algebras in Vec_G^ω are free.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraModules
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Mathlib.GroupTheory.Coset.Basic

/-!
# Modules over a twisted group algebra in `Vec_G^ω`

Let `A` be a twisted group algebra of a subgroup `H` in `Vec_G^ω`
(`TensorCat.RightAction.IsTwistedGroupAlgebra`). Choose a representative in every right coset
`Hg`. Over a field, every left `A`-module `M` is the free module on the span of its basis
vectors of representative degree: the extension of the inclusion of that span is an
isomorphism (`isIso_coreMap`).
-/

universe u v

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

namespace VecG

open RightAction FreeLeftModule

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The entries of a composite out of a tensor product of morphisms, as a double sum. -/
theorem mat_tensorHom_comp {X₁ Y₁ X₂ Y₂ W : VecG k ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : Y₁ ⊗ Y₂ ⟶ W) (p : X₁.ι × X₂.ι) (w : W.ι) :
    mat ((f ⊗ₘ g) ≫ h) p w =
      ∑ x : Y₁.ι, ∑ y : Y₂.ι, mat f p.1 x * mat g p.2 y * mat h (x, y) w :=
  (mat_comp_apply (f ⊗ₘ g) h p w).trans (Fintype.sum_prod_type _)

/-- The entries of a composite through a tensor product, as a double sum. -/
theorem mat_comp_apply_prod {X Y₁ Y₂ W : VecG k ω} (f : X ⟶ Y₁ ⊗ Y₂) (h : Y₁ ⊗ Y₂ ⟶ W)
    (i : X.ι) (w : W.ι) :
    mat (f ≫ h) i w = ∑ x : Y₁.ι, ∑ y : Y₂.ι, mat f i (x, y) * mat h (x, y) w :=
  (mat_comp_apply f h i w).trans (Fintype.sum_prod_type _)

/-- The entries of a composite after a left whiskering. -/
theorem mat_id_tensorHom_comp {X X₂ Y₂ W : VecG k ω} (g : X₂ ⟶ Y₂) (h : X ⊗ Y₂ ⟶ W)
    (x : X.ι) (y : X₂.ι) (w : W.ι) :
    mat ((𝟙 X ⊗ₘ g) ≫ h) (x, y) w = ∑ y' : Y₂.ι, mat g y y' * mat h (x, y') w := by
  rw [mat_tensorHom_comp, Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [mat_id_apply_ne X (Ne.symm hb)]
  · simp

/-- The entries of a composite after a right whiskering. -/
theorem mat_tensorHom_id_comp {X X₁ Y₁ W : VecG k ω} (f : X₁ ⟶ Y₁) (h : Y₁ ⊗ X ⟶ W)
    (x : X₁.ι) (y : X.ι) (w : W.ι) :
    mat ((f ⊗ₘ 𝟙 X) ≫ h) (x, y) w = ∑ x' : Y₁.ι, mat f x x' * mat h (x', y) w := by
  rw [mat_tensorHom_comp]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb
    simp [mat_id_apply_ne X (Ne.symm hb)]
  · simp

/-- The representative of the right coset of `H` through `g`. -/
noncomputable def cosetRep (H : Subgroup G) (g : G) : G :=
  (Quotient.mk (QuotientGroup.rightRel H) g).out

/-- An element differs from its representative by an element of `H`. -/
theorem mul_inv_cosetRep_mem (H : Subgroup G) (g : G) : g * (cosetRep H g)⁻¹ ∈ H := by
  have h := Quotient.mk_out (s := QuotientGroup.rightRel H) g
  exact QuotientGroup.rightRel_apply.1 h

/-- The representative is constant on a right coset. -/
theorem cosetRep_mul (H : Subgroup G) {a : G} (ha : a ∈ H) (g : G) :
    cosetRep H (a * g) = cosetRep H g := by
  unfold cosetRep
  congr 1
  refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
  simpa using H.inv_mem ha

/-- The representative of a representative is itself. -/
theorem cosetRep_idem (H : Subgroup G) (g : G) : cosetRep H (cosetRep H g) = cosetRep H g := by
  have h := cosetRep_mul H (mul_inv_cosetRep_mem H g) (cosetRep H g)
  rw [inv_mul_cancel_right] at h
  exact h.symm

/-- The action of an algebra on one of its modules, as a morphism out of the tensor product. -/
abbrev act (A M : VecG k ω) [MonObj A] [ModObj A M] : A ⊗ M ⟶ M :=
  ModObj.smul (M := A) (X := M)

variable {A M : VecG k ω} [MonObj A] [ModObj A M] {H : Subgroup G}

/-- An entry of the action vanishes unless degrees multiply. -/
theorem act_eq_zero {a : A.ι} {i j : M.ι} (h : A.deg a * M.deg i ≠ M.deg j) :
    mat (act A M) (a, i) j = 0 :=
  mat_eq_zero (X := A ⊗ M) (act A M) h

section TwistedGroupAlgebra

variable {ψ : H → H → kˣ} {e₀ : H ≃ A.ι}

variable (hA : IsTwistedGroupAlgebra A H ψ e₀)
include hA

/-- The degrees of a twisted group algebra of `H` lie in `H`. -/
theorem deg_mem (a : A.ι) : A.deg a ∈ H := by
  obtain ⟨x, rfl⟩ := e₀.surjective a
  rw [hA.deg_eq]
  exact x.2

/-- Every element of `H` is the degree of a basis vector. -/
theorem exists_deg_eq (g : G) (hg : g ∈ H) : ∃ a, A.deg a = g :=
  ⟨e₀ ⟨g, hg⟩, hA.deg_eq _⟩

/-- Some basis vector has degree `1`. -/
theorem exists_deg_one : ∃ e, A.deg e = 1 :=
  exists_deg_eq hA 1 H.one_mem

/-- The basis vector of inverse degree. -/
theorem exists_deg_inv (a : A.ι) : ∃ b, A.deg b = (A.deg a)⁻¹ :=
  exists_deg_eq hA _ (H.inv_mem (deg_mem hA a))

/-- The product of two degrees is a degree. -/
theorem exists_deg_mul (a b : A.ι) : ∃ c, A.deg c = A.deg a * A.deg b :=
  exists_deg_eq hA _ (H.mul_mem (deg_mem hA a) (deg_mem hA b))

/-- No product of two basis vectors vanishes. -/
theorem mat_mul_ne_zero {a b c : A.ι} (hc : A.deg c = A.deg a * A.deg b) :
    mat μ[A] (a, b) c ≠ 0 := by
  obtain ⟨x, rfl⟩ := e₀.surjective a
  obtain ⟨y, rfl⟩ := e₀.surjective b
  obtain rfl : c = e₀ (x * y) := hA.deg_injective (by
    rw [hc, hA.deg_eq, hA.deg_eq, hA.deg_eq, Subgroup.coe_mul])
  exact (hA.mat_mul x y).symm ▸ Units.ne_zero _

/-- The composite of two actions is a nonzero multiple of the action of the product. -/
theorem sum_act_act {a b c : A.ι} (hc : A.deg c = A.deg a * A.deg b) (i j : M.ι) :
    (ω.1 (A.deg a) (A.deg b) (M.deg i) : k) *
        ∑ m : M.ι, mat (act A M) (b, i) m * mat (act A M) (a, m) j =
      mat μ[A] (a, b) c * mat (act A M) (c, i) j := by
  have h := congrArg (fun f => mat f ((a, b), i) j) (ModObj.mul_smul_self A M)
  change mat ((μ[A] ⊗ₘ 𝟙 M) ≫ act A M) ((a, b), i) j =
    mat ((α_ A A M).hom ≫ (𝟙 A ⊗ₘ act A M) ≫ act A M) ((a, b), i) j at h
  rw [mat_associator_hom_comp] at h
  have hl := mat_tensorHom_id_comp μ[A] (act A M) (a, b) i j
  have hr := mat_id_tensorHom_comp (act A M) (act A M) a (b, i) j
  refine (congrArg (_ * ·) hr.symm).trans (h.symm.trans (hl.trans ?_))
  refine Finset.sum_eq_single c (fun x _ hx => ?_) (by simp)
  have h0 : mat μ[A] (a, b) x = 0 :=
    mat_eq_zero (X := A ⊗ A) μ[A] fun he => hx (hA.deg_injective (by
      change A.deg a * A.deg b = A.deg x at he
      rw [← he, ← hc]))
  exact (congrArg (· * _) h0).trans (zero_mul _)

/-- The unit acts by the identity. -/
theorem unit_mul_act {e : A.ι} (he : A.deg e = 1) (i j : M.ι) :
    mat η[A] PUnit.unit e * mat (act A M) (e, i) j =
      if i = j then (((ω.1 1 1 (M.deg i))⁻¹ : kˣ) : k) else 0 := by
  have h := congrArg (fun f => mat f (PUnit.unit, i) j) (ModObj.one_smul_self A M)
  change mat ((η[A] ⊗ₘ 𝟙 M) ≫ act A M) (PUnit.unit, i) j = _ at h
  refine Eq.trans ?_ ((mat_tensorHom_id_comp η[A] (act A M) PUnit.unit i j).symm.trans
    (h.trans (mat_leftUnitor_hom M (PUnit.unit, i) j)))
  symm
  refine Finset.sum_eq_single e (fun x _ hx => ?_) fun h => absurd (Finset.mem_univ _) h
  have h0 : mat η[A] PUnit.unit x = 0 :=
    mat_eq_zero (X := 𝟙_ (VecG k ω)) η[A] fun he' => hx (hA.deg_injective (by
      change (1 : G) = A.deg x at he'
      rw [← he', he]))
  exact (congrArg (· * _) h0).trans (zero_mul _)

/-- The action of the basis vector of degree `1` is diagonal with nonzero entries. -/
theorem act_one {e : A.ι} (he : A.deg e = 1) :
    (∀ i : M.ι, mat (act A M) (e, i) i ≠ 0) ∧
      ∀ i j : M.ι, i ≠ j → mat (act A M) (e, i) j = 0 := by
  have h1 : ∀ i : M.ι, mat η[A] PUnit.unit e * mat (act A M) (e, i) i ≠ 0 := fun i => by
    rw [(unit_mul_act hA) he, if_pos rfl]
    exact Units.ne_zero _
  refine ⟨fun i => right_ne_zero_of_mul (h1 i), fun i j hij => ?_⟩
  have h2 := unit_mul_act (M := M) hA he i j
  rw [if_neg hij] at h2
  exact (mul_eq_zero.1 h2).resolve_left (left_ne_zero_of_mul (h1 i))

/-- The action of `b` followed by that of the inverse `a` is diagonal with nonzero entries. -/
theorem sum_act_inv {a b : A.ι} (h : A.deg a * A.deg b = 1) :
    (∀ i : M.ι, ∑ m : M.ι, mat (act A M) (b, i) m * mat (act A M) (a, m) i ≠ 0) ∧
      ∀ i j : M.ι, i ≠ j →
        ∑ m : M.ι, mat (act A M) (b, i) m * mat (act A M) (a, m) j = 0 := by
  obtain ⟨e, he⟩ := (exists_deg_one hA)
  have hc : A.deg e = A.deg a * A.deg b := he.trans h.symm
  refine ⟨fun i h0 => ?_, fun i j hij => ?_⟩
  · have h1 := (sum_act_act hA) hc i i
    rw [h0, mul_zero] at h1
    exact _root_.mul_ne_zero (mat_mul_ne_zero hA hc) (((act_one hA) he).1 i) h1.symm
  · have h1 := (sum_act_act hA) hc i j
    rw [((act_one hA) he).2 i j hij, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Units.ne_zero _)

end TwistedGroupAlgebra

/-- The span of the basis vectors whose degree is a coset representative. -/
noncomputable abbrev core (H : Subgroup G) (M : VecG k ω) : VecG k ω :=
  haveI : DecidablePred fun i : M.ι => cosetRep H (M.deg i) = M.deg i :=
    Classical.decPred _
  Obj.of k ω {i : M.ι // cosetRep H (M.deg i) = M.deg i} fun i => M.deg i.1

/-- The inclusion of the span of the basis vectors of representative degree. -/
noncomputable def coreIncl (H : Subgroup G) (M : VecG k ω) : core H M ⟶ M :=
  ofMat (Matrix.of fun v m => if v.1 = m then 1 else 0) fun v m h => by
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl

/-- The extension of the inclusion to the free module on the span. -/
noncomputable def coreMap (H : Subgroup G) (M : VecG k ω) [ModObj A M] : A ⊗ core H M ⟶ M :=
  (𝟙 A ⊗ₘ coreIncl H M) ≫ act A M

/-- The entries of the extension of the inclusion to the free module. -/
theorem mat_coreMap (a : A.ι) (v : (core H M).ι) (j : M.ι) :
    mat ((coreMap (A := A) H M)) (a, v) j = mat (act A M) (a, v.1) j := by
  refine (mat_id_tensorHom_comp (coreIncl H M) (act A M) a v j).trans ?_
  have hv : ∀ m : M.ι, mat (coreIncl H M) v m = if v.1 = m then 1 else 0 := fun m => rfl
  simp only [hv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact one_mul _

/-- **Structure of modules over a twisted group algebra**: a module is free on the span of
its basis vectors of representative degree. -/
theorem isIso_coreMap {ψ : H → H → kˣ} {e₀ : H ≃ A.ι}
    (hA : IsTwistedGroupAlgebra A H ψ e₀) :
    IsIso ((coreMap (A := A) H M)) := by
  classical
  set Φ := (coreMap (A := A) H M) with hΦ
  choose bar hbar using (exists_deg_inv hA)
  -- the diagonal scalars of the two composites
  set d : A.ι → M.ι → k := fun a i =>
    ∑ m : M.ι, mat (act A M) (a, i) m * mat (act A M) (bar a, m) i with hd
  have hd0 : ∀ a i, d a i ≠ 0 := fun a i => by
    exact ((sum_act_inv hA) (by rw [hbar, inv_mul_cancel])).1 i
  let Ψ : M ⟶ A ⊗ core H M :=
    ofMat (Matrix.of fun j p => (d p.1 p.2.1)⁻¹ * mat (act A M) (bar p.1, j) p.2.1)
      fun j p h => by
        simp only [Matrix.of_apply]
        rw [act_eq_zero, mul_zero]
        rw [hbar]
        exact fun he => h ((inv_mul_eq_iff_eq_mul.1 he))
  have hΨ : ∀ (j : M.ι) (p : A.ι × (core H M).ι), mat Ψ j p =
      (d p.1 p.2.1)⁻¹ * mat (act A M) (bar p.1, j) p.2.1 := fun j p => rfl
  have h1 : Φ ≫ Ψ = 𝟙 _ := by
    apply hom_ext
    rintro ⟨a, v⟩ ⟨b, w⟩
    rw [mat_comp_apply]
    simp only [hΨ, hΦ, mat_coreMap, mat_id_apply]
    have hs : ∀ m : M.ι, mat (act A M) (a, v.1) m *
        ((d b w.1)⁻¹ * mat (act A M) (bar b, m) w.1) =
        (d b w.1)⁻¹ * (mat (act A M) (a, v.1) m * mat (act A M) (bar b, m) w.1) :=
      fun m => by ring
    rw [Finset.sum_congr rfl fun m _ => hs m, ← Finset.mul_sum]
    by_cases hab : a = b
    · subst hab
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte]
        exact inv_mul_cancel₀ (hd0 a v.1)
      · rw [if_neg (fun h => hvw (congrArg Prod.snd h)), ((sum_act_inv hA) (by rw [hbar, inv_mul_cancel])).2 v.1 w.1
          (fun h => hvw (Subtype.ext h)), mul_zero]
    · rw [if_neg (fun h => hab (congrArg Prod.fst h))]
      obtain ⟨c, hc⟩ := (exists_deg_mul hA) (bar b) a
      have hzero : mat (act A M) (c, v.1) w.1 = 0 := act_eq_zero fun h => hab (by
        have hmem : A.deg c ∈ H := (deg_mem hA) c
        have hrep := cosetRep_mul H hmem (M.deg v.1)
        rw [h, w.2, v.2] at hrep
        rw [hrep] at h
        have hone : A.deg c = 1 := mul_eq_right.1 h
        rw [hc, hbar, inv_mul_eq_one] at hone
        exact hA.deg_injective hone.symm)
      have hsum := sum_act_act (M := M) hA hc v.1 w.1
      rw [hzero, mul_zero] at hsum
      rw [(mul_eq_zero.1 hsum).resolve_left (Units.ne_zero _), mul_zero]
  -- the other composite is diagonal with nonzero entries
  have hkey : ∀ i : M.ι, ∃ s : k, s ≠ 0 ∧
      ∀ l, mat (Ψ ≫ Φ) i l = if i = l then s else 0 := by
    intro i
    obtain ⟨a, ha⟩ := exists_deg_eq hA _ (mul_inv_cosetRep_mem H (M.deg i))
    have hrep : A.deg (bar a) * M.deg i = cosetRep H (M.deg i) := by
      rw [hbar, ha]
      group
    -- the basis vectors reached from `i` have representative degree
    have hm : ∀ m : M.ι, mat (act A M) (bar a, i) m ≠ 0 →
        cosetRep H (M.deg m) = M.deg m ∧ M.deg m = cosetRep H (M.deg i) := by
      intro m hm
      have h : M.deg m = cosetRep H (M.deg i) := by
        rw [← hrep]
        by_contra hne
        exact hm (act_eq_zero (Ne.symm hne))
      exact ⟨by rw [h, cosetRep_idem], h⟩
    have hb : ∀ b, b ≠ a → ∀ w : (core H M).ι, mat (act A M) (bar b, i) w.1 = 0 := by
      intro b hb w
      refine act_eq_zero fun h => hb ?_
      have hrep' := cosetRep_mul H ((deg_mem hA) (bar b)) (M.deg i)
      rw [h, w.2] at hrep'
      rw [hrep', ← hrep] at h
      have hbb : A.deg (bar b) = A.deg (bar a) := mul_right_cancel h
      rw [hbar, hbar, inv_inj] at hbb
      exact hA.deg_injective hbb
    have hd' : ∃ s, s ≠ 0 ∧ ∀ m, mat (act A M) (bar a, i) m ≠ 0 → d a m = s := by
      by_cases hex : ∃ m, mat (act A M) (bar a, i) m ≠ 0
      · obtain ⟨m₀, hm₀⟩ := hex
        refine ⟨d a m₀, hd0 a m₀, fun m hm' => ?_⟩
        -- the scalar depends on the degree alone
        obtain ⟨e, he⟩ := (exists_deg_one hA)
        have hc : A.deg e = A.deg (bar a) * A.deg a := by rw [he, hbar, inv_mul_cancel]
        have hdeg : M.deg m = M.deg m₀ := ((hm m hm').2).trans ((hm m₀ hm₀).2).symm
        have e1 := sum_act_act (M := M) hA hc m m
        have e2 := sum_act_act (M := M) hA hc m₀ m₀
        have hu : ∀ i, mat η[A] PUnit.unit e * mat (act A M) (e, i) i =
            (((ω.1 1 1 (M.deg i))⁻¹ : kˣ) : k) := fun i => by
          rw [(unit_mul_act hA) he, if_pos rfl]
        have hee : mat (act A M) (e, m) m = mat (act A M) (e, m₀) m₀ :=
          mul_left_cancel₀ (left_ne_zero_of_mul
            ((hu m₀).symm ▸ Units.ne_zero _ : mat η[A] PUnit.unit e *
              mat (act A M) (e, m₀) m₀ ≠ 0)) (by rw [hu, hu, hdeg])
        rw [hee, ← e2, hdeg] at e1
        exact mul_left_cancel₀ (Units.ne_zero _) e1
      · exact ⟨1, one_ne_zero, fun m hm' => absurd ⟨m, hm'⟩ hex⟩
    obtain ⟨s, hs0, hs⟩ := hd'
    have hcalc : ∀ l, mat (Ψ ≫ Φ) i l = s⁻¹ *
        ∑ m : M.ι, mat (act A M) (bar a, i) m * mat (act A M) (a, m) l := by
      intro l
      rw [mat_comp_apply_prod, Finset.sum_eq_single a, Finset.mul_sum]
      · simp only [hΨ, hΦ, mat_coreMap]
        refine Finset.sum_of_injOn (fun w => w.1) (fun x _ y _ h => Subtype.ext h)
          (fun w _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
        · intro m _ hm'
          by_cases h0 : mat (act A M) (bar a, i) m = 0
          · rw [h0]; ring
          · exact absurd ⟨⟨m, (hm m h0).1⟩, by simp, rfl⟩ hm'
        · intro w _
          by_cases h0 : mat (act A M) (bar a, i) w.1 = 0
          · rw [h0]; ring
          · rw [hs _ h0]; ring
      · intro b _ hb'
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hΨ, hb b hb' w]
        ring
      · simp
    have hinv : A.deg a * A.deg (bar a) = 1 := by rw [hbar, mul_inv_cancel]
    refine ⟨s⁻¹ * ∑ m : M.ι, mat (act A M) (bar a, i) m * mat (act A M) (a, m) i,
      _root_.mul_ne_zero (inv_ne_zero hs0) (((sum_act_inv hA) hinv).1 i), fun l => ?_⟩
    rw [hcalc]
    by_cases h : i = l
    · subst h
      rw [if_pos rfl]
    · rw [if_neg h, ((sum_act_inv hA) hinv).2 i l h, mul_zero]
  choose s hs0 hs using hkey
  have h2 : Ψ ≫ Φ = 𝟙 M := by
    have hidem : (Ψ ≫ Φ) ≫ (Ψ ≫ Φ) = Ψ ≫ Φ := by
      rw [Category.assoc, ← Category.assoc Φ, h1, Category.id_comp]
    apply hom_ext
    intro i l
    rw [hs, mat_id_apply]
    by_cases h : i = l
    · subst h
      simp only [↓reduceIte]
      have := congrArg (fun f => mat f i i) hidem
      rw [mat_comp_apply, Finset.sum_eq_single i, hs, if_pos rfl] at this
      · exact mul_left_cancel₀ (hs0 i) (this.trans (_root_.mul_one _).symm)
      · intro x _ hx
        rw [hs i x, if_neg (Ne.symm hx), zero_mul]
      · simp
    · rw [if_neg h, if_neg h]
  exact ⟨Ψ, h1, h2⟩

end VecG

end TensorCat
