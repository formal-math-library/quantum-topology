/-
Fusion of the weight and the splitting of the colours that occur.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Contraction
import Canon.Lemmas.RelativeModular.StateSum.Basic.Data
import Mathlib.CategoryTheory.Retract

/-!
# Fusion of the weight and good colours

The multiplicative law of a weight `b` holds over complete systems. An end is good when its object
is a retract of `(P ⊗ l) ⊗ Q` for homogeneous `P`, `Q` and an end `l` of non-zero weight; these
are the colours that occur in states with a non-zero contribution, and by smallness a good end
splits into any two generic degrees with the sum of its degree.

## Main results

* `RelativeModular.triangleRank_fusion`: the multiplicative law.
* `RelativeModular.IsGoodEnd.flip`, `RelativeModular.IsGoodEnd.of_triangleRank_ne_zero`,
  `RelativeModular.IsGoodEnd.exists_triangleRank_ne_zero`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram
open scoped Pointwise

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat

/-- A small symmetric set misses a difference with each of finitely many degrees. -/
theorem IsSmallSymmetric.exists_sub_notMem {G : Type*} [AddCommGroup G] {X : Set G}
    (hX : IsSmallSymmetric X) (F : Finset G) : ∃ g, ∀ t ∈ F, g - t ∉ X := by
  obtain ⟨g, hg⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hX.2 F)
  exact ⟨g, fun t ht h => hg (Set.mem_biUnion ht ⟨g - t, h, add_sub_cancel t g⟩)⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

attribute [local instance] leftDualPairing

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)

include hb in
omit hC in
/-- The weight of the object of an end is that of its colour. -/
theorem GenericEnd.weight_obj (x : GenericEnd k 𝒞 X) : b x.obj = b x.1.1 := by
  obtain ⟨⟨V, _ | _⟩, hV⟩ := x
  · exact hb.rightDual V hV
  · rfl

/-- The number of dual vectors is the dimension of the maps into the product. -/
theorem triangleRank_eq_finrank_hom (x l m : GenericEnd k 𝒞 X) :
    triangleRank hC l m x.flip = Module.finrank k (x.obj ⟶ m.obj ⊗ l.obj) := by
  rw [← triangleRank_turn hC l m x.flip]
  exact (basesAt hC m x.flip l m.flip x l.flip rfl x.flip_flip rfl).card_eq_finrank

include hb in
/-- The multiplicative law of the weight over complete systems. -/
theorem triangleRank_fusion {g₁ g₂ : G} {S₁ S₂ : Finset (GenericEnd k 𝒞 X)}
    (hS₁ : IsCompleteSystem k 𝒞 X g₁ S₁) (hS₂ : IsCompleteSystem k 𝒞 X g₂ S₂) (h₁ : g₁ ∉ X)
    (h₂ : g₂ ∉ X) (x : GenericEnd k 𝒞 X) (hx : x.deg = g₁ + g₂) :
    ∑ l ∈ S₁, ∑ m ∈ S₂, b l.1.1 * b m.1.1 * (triangleRank hC l m x.flip : k) = b x.1.1 := by
  classical
  obtain ⟨A⟩ := hC.nonempty_representativeSystem
  have hx' : g₂ + g₁ = x.deg := (add_comm _ _).trans hx.symm
  have hxs := x.isGenericSimple_obj hC
  have hxd : g₂ + g₁ ∉ X := hx' ▸ x.deg_notMem hC
  obtain ⟨V, hV, ⟨eV⟩⟩ := A.exists_iso (g₂ + g₁) hxd x.obj (hx' ▸ x.mem_deg hC) hxs.1
  have hsum : ∀ {g : G} {S : Finset (GenericEnd k 𝒞 X)}, IsCompleteSystem k 𝒞 X g S →
      ∀ (hg : g ∉ X) (φ : C → k), (∀ U W, (U ≅ W) → IsGenericSimple k 𝒞 X U → φ U = φ W) →
        ∑ W ∈ (A.finite g hg).toFinset, φ W = ∑ m ∈ S, φ m.obj := by
    intro g S hS hg φ hφ
    have hm : ∀ m ∈ S, ∃ W ∈ A.reps g, Nonempty (m.obj ≅ W) := fun m hm =>
      A.exists_iso g hg m.obj (hS.1 m hm ▸ m.mem_deg hC) (m.isGenericSimple_obj hC).1
    choose W hW e using hm
    refine (Finset.sum_bij (fun m hm => W m hm) (fun m hm => (A.finite g hg).mem_toFinset.2
      (hW m hm)) (fun m hm m' hm' h => hS.2.1 m hm m' hm' ?_) (fun U hU => ?_) fun m hm => ?_).symm
    · exact (e m hm).some ≪≫ eqToIso h ≪≫ (e m' hm').some.symm
    · obtain ⟨hUg, hUs⟩ := A.mem g U ((A.finite g hg).mem_toFinset.1 hU)
      obtain ⟨m, hm, ⟨f⟩⟩ := hS.2.2 U hUg hUs
      exact ⟨m, hm, A.eq_of_iso g _ (hW m hm) _ ((A.finite g hg).mem_toFinset.1 hU)
        ((e m hm).some.symm ≪≫ f.symm)⟩
    · exact hφ _ _ (e m hm).some (m.isGenericSimple_obj hC)
  calc ∑ l ∈ S₁, ∑ m ∈ S₂, b l.1.1 * b m.1.1 * (triangleRank hC l m x.flip : k)
      = ∑ m ∈ S₂, ∑ l ∈ S₁, b m.obj * b l.obj *
          (Module.finrank k (x.obj ⟶ m.obj ⊗ l.obj) : k) := by
        rw [Finset.sum_comm]
        simp only [triangleRank_eq_finrank_hom, GenericEnd.weight_obj hb, mul_comm (b _) (b _)]
    _ = ∑ U ∈ (A.finite g₂ h₂).toFinset, ∑ W ∈ (A.finite g₁ h₁).toFinset,
          b U * b W * (Module.finrank k (V ⟶ U ⊗ W) : k) := by
        refine (Finset.sum_congr rfl fun m hm => ?_).trans (hsum hS₂ h₂ _ fun U U' e hU => ?_).symm
        · refine Eq.trans ?_ (hsum hS₁ h₁ (fun W => b m.obj * b W *
            (Module.finrank k (V ⟶ m.obj ⊗ W) : k)) fun W W' e hW => ?_).symm
          · exact Finset.sum_congr rfl fun l _ => by
              rw [(Linear.homCongr k eV (Iso.refl (m.obj ⊗ l.obj))).finrank_eq]
          · rw [hb.eq_of_iso _ _ hW e, (Linear.homCongr k (Iso.refl V)
              (whiskerLeftIso m.obj e)).finrank_eq]
        · exact Finset.sum_congr rfl fun W _ => by
            rw [hb.eq_of_iso _ _ hU e, (Linear.homCongr k (Iso.refl V)
              (whiskerRightIso e W)).finrank_eq]
    _ = b V := (hb.fusion A g₂ g₁ h₂ h₁ hxd V hV).symm
    _ = b x.1.1 := by
        rw [← hb.eq_of_iso _ _ hxs eV]
        exact GenericEnd.weight_obj hb x

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [AddCommGroup G] [Preadditive C] in
/-- A retract of one factor gives one of a product. -/
def retractTensor {A A' B B' : C} (r : Retract A A') (s : Retract B B') :
    Retract (A ⊗ B) (A' ⊗ B') where
  i := r.i ⊗ₘ s.i
  r := r.r ⊗ₘ s.r
  retract := by simp [tensorHom_comp_tensorHom]

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] in
/-- The dual of a retract. -/
def retractDual {A B : C} (r : Retract A B) : Retract (Aᘁ : C) (Bᘁ : C) where
  i := r.rᘁ
  r := r.iᘁ
  retract := by rw [← comp_rightAdjointMate, r.retract, rightAdjointMate_id]

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Preadditive C] in
/-- Isomorphic objects in the places of a retract. -/
def retractCongr {A A' B B' : C} (e : A ≅ A') (f : B ≅ B') (r : Retract A B) :
    Retract A' B' where
  i := e.inv ≫ r.i ≫ f.hom
  r := f.inv ≫ r.r ≫ e.hom
  retract := by simp

/-- An end is good when its object is a retract of `(P ⊗ l) ⊗ Q` for homogeneous objects `P`, `Q`
and an end `l` of non-zero weight. -/
def IsGoodEnd (b : C → k) (x : GenericEnd k 𝒞 X) : Prop :=
  ∃ (P Q : C) (g g' : G) (l : GenericEnd k 𝒞 X), 𝒞 g P ∧ 𝒞 g' Q ∧ b l.obj ≠ 0 ∧
    Nonempty (Retract x.obj ((P ⊗ l.obj) ⊗ Q))

include hC hb in
/-- An end of non-zero weight is good. -/
theorem IsGoodEnd.of_weight_ne_zero {x : GenericEnd k 𝒞 X} (h : b x.1.1 ≠ 0) :
    IsGoodEnd b x :=
  ⟨𝟙_ C, 𝟙_ C, 0, 0, x, hC.unit_mem, hC.unit_mem, by rwa [GenericEnd.weight_obj hb],
    ⟨retractCongr (Iso.refl _) ((λ_ x.obj).symm ≪≫ (ρ_ _).symm) (Retract.refl _)⟩⟩

include hC hb in
/-- The direction does not matter. -/
theorem IsGoodEnd.flip {x : GenericEnd k 𝒞 X} (h : IsGoodEnd b x) : IsGoodEnd b x.flip := by
  obtain ⟨P, Q, g, g', l, hP, hQ, hl, ⟨r⟩⟩ := h
  refine ⟨(Qᘁ : C), (Pᘁ : C), -g', -g, l.flip, hC.grading.rightDual_mem hQ,
    hC.grading.rightDual_mem hP, ?_, ⟨retractCongr x.flipObjIso.symm ?_ (retractDual r)⟩⟩
  · rwa [GenericEnd.weight_obj hb, show l.flip.1.1 = l.1.1 from rfl,
      ← GenericEnd.weight_obj hb]
  · exact rightDualTensorIso (P ⊗ l.obj) Q ≪≫
      whiskerLeftIso _ (rightDualTensorIso P l.obj) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ l.flipObjIso.symm) _

include hC in
/-- A non-zero morphism from the object of an end to an object of its degree splits. -/
theorem exists_retract_of_ne_zero {x : GenericEnd k 𝒞 X} {M : C} (hM : 𝒞 x.deg M)
    (f : x.obj ⟶ M) (hf : f ≠ 0) : Nonempty (Retract x.obj M) := by
  obtain ⟨n, T, a, c, hT, hac⟩ := hC.splitsThrough (x.deg_notMem hC) hM
  obtain ⟨i, hi⟩ : ∃ i, f ≫ a i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    refine hf ?_
    rw [← Category.comp_id f, ← hac]
    simp [Preadditive.comp_sum, reassoc_of% hc]
  have := hC.isIso_of_ne_zero (x.isGenericSimple_obj hC) (hT i) _ hi
  exact ⟨⟨f, a i ≫ inv (f ≫ a i), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩

include hC in
/-- The dual vectors of a triangle give a retract into the product of the two next edges. -/
theorem exists_retract_of_triangleRank_ne_zero {x l m : GenericEnd k 𝒞 X}
    (h : triangleRank hC l m x.flip ≠ 0) : Nonempty (Retract x.obj (m.obj ⊗ l.obj)) := by
  have hdeg : m.deg + l.deg = x.deg := by
    have := deg_add_eq_zero_of_triangleRank_ne_zero hC h
    rw [GenericEnd.deg_flip, ← sub_eq_add_neg, sub_eq_zero] at this
    rw [← this, add_comm]
  obtain ⟨f, hf⟩ : ∃ f : x.obj ⟶ m.obj ⊗ l.obj, f ≠ 0 := by
    by_contra hc
    push Not at hc
    have : Subsingleton (x.obj ⟶ m.obj ⊗ l.obj) := ⟨fun a c => (hc a).trans (hc c).symm⟩
    exact h ((triangleRank_eq_finrank_hom hC x l m).trans Module.finrank_zero_of_subsingleton)
  exact exists_retract_of_ne_zero hC (hdeg ▸ hC.grading.tensor_mem (m.mem_deg hC) (l.mem_deg hC))
    f hf

include hb in
/-- An end next to a good one in a triangle with non-zero space is good. -/
theorem IsGoodEnd.of_triangleRank_ne_zero {x y z : GenericEnd k 𝒞 X} (h : IsGoodEnd b x)
    (hr : triangleRank hC x y z ≠ 0) : IsGoodEnd b y := by
  obtain ⟨P, Q, g, g', l, hP, hQ, hl, ⟨r⟩⟩ := h
  rw [← triangleRank_turn hC x y z, ← triangleRank_turn hC y z x] at hr
  rw [← y.flip_flip] at hr
  obtain ⟨s⟩ := exists_retract_of_triangleRank_ne_zero hC hr
  have hy : IsGoodEnd b y.flip :=
    ⟨P, Q ⊗ z.obj, g, g' + z.deg, l, hP, hC.grading.tensor_mem hQ (z.mem_deg hC), hl,
      ⟨retractCongr (Iso.refl _) (α_ _ _ _) (s.trans (retractTensor r (Retract.refl _)))⟩⟩
  exact y.flip_flip ▸ hy.flip hC hb

include hC hb in
/-- An end of non-zero weight splits into two of non-zero weight of any generic degrees. -/
theorem exists_retract_of_weight_ne_zero {x : GenericEnd k 𝒞 X} (hx : b x.obj ≠ 0) {g : G}
    (hg : g ∉ X) (hg' : x.deg - g ∉ X) :
    ∃ p q : GenericEnd k 𝒞 X, p.deg = g ∧ q.deg = x.deg - g ∧ b p.obj ≠ 0 ∧ b q.obj ≠ 0 ∧
      Nonempty (Retract x.obj (p.obj ⊗ q.obj)) := by
  obtain ⟨S₁, hS₁⟩ := hC.exists_isCompleteSystem hg'
  obtain ⟨S₂, hS₂⟩ := hC.exists_isCompleteSystem hg
  rw [GenericEnd.weight_obj hb,
    ← triangleRank_fusion hC hb hS₁ hS₂ hg' hg x (sub_add_cancel _ _).symm] at hx
  obtain ⟨l, hl, hlm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨m, hm, hlm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlm
  simp only [ne_eq, mul_eq_zero, not_or] at hlm
  refine ⟨m, l, hS₂.1 m hm, hS₁.1 l hl, ?_, ?_,
    exists_retract_of_triangleRank_ne_zero hC fun h => hlm.2 (by rw [h]; simp)⟩
  · rw [GenericEnd.weight_obj hb]; exact hlm.1.2
  · rw [GenericEnd.weight_obj hb]; exact hlm.1.1

include hb in
/-- A good end splits into any two generic degrees with the sum of its degree. -/
theorem IsGoodEnd.exists_triangleRank_ne_zero {x : GenericEnd k 𝒞 X} (h : IsGoodEnd b x)
    {g₁ g₂ : G} {S₁ S₂ : Finset (GenericEnd k 𝒞 X)} (hS₁ : IsCompleteSystem k 𝒞 X g₁ S₁)
    (hS₂ : IsCompleteSystem k 𝒞 X g₂ S₂) (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X) (hx : x.deg = g₁ + g₂) :
    ∃ l ∈ S₁, ∃ m ∈ S₂, triangleRank hC l m x.flip ≠ 0 := by
  classical
  obtain ⟨P, Q, g, g', l₀, hP, hQ, hl₀, ⟨r⟩⟩ := h
  have hsym : ∀ {a c : G}, a - c ∉ X → c - a ∉ X := fun {a c} h => by
    simpa using hC.small.neg_notMem h
  obtain ⟨u, hu⟩ := hC.small.exists_sub_notMem {0, l₀.deg, g₂ - g}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, sub_zero] at hu
  obtain ⟨a, ha⟩ := hC.small.exists_sub_notMem {0, g₂ - g, u}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, sub_zero] at ha
  obtain ⟨p₀, q₀, hp₀, hq₀, bp₀, -, ⟨e₀⟩⟩ :=
    exists_retract_of_weight_ne_zero hC hb hl₀ hu.1 (hsym hu.2.1)
  obtain ⟨p₁, r₁, hp₁, hr₁, -, br₁, ⟨e₁⟩⟩ :=
    exists_retract_of_weight_ne_zero hC hb bp₀ ha.1 (hp₀ ▸ hsym ha.2.2)
  obtain ⟨p₂, r₂, hp₂, hr₂, -, -, ⟨e₂⟩⟩ :=
    exists_retract_of_weight_ne_zero hC hb br₁ (g := g₂ - g - a) (hsym ha.2.1)
      (by rw [hr₁, hp₀, show u - a - (g₂ - g - a) = u - (g₂ - g) by abel]; exact hu.2.2)
  let M := (P ⊗ p₁.obj) ⊗ p₂.obj
  let R := (r₂.obj ⊗ q₀.obj) ⊗ Q
  have hM : 𝒞 g₂ M := by
    have := hC.grading.tensor_mem (hC.grading.tensor_mem hP (p₁.mem_deg hC)) (p₂.mem_deg hC)
    rwa [hp₁, hp₂, show g + a + (g₂ - g - a) = g₂ by abel] at this
  have rl : Retract l₀.obj ((p₁.obj ⊗ (p₂.obj ⊗ r₂.obj)) ⊗ q₀.obj) :=
    e₀.trans (retractTensor (e₁.trans (retractTensor (Retract.refl _) e₂)) (Retract.refl _))
  have i₀ : (P ⊗ ((p₁.obj ⊗ (p₂.obj ⊗ r₂.obj)) ⊗ q₀.obj)) ⊗ Q ≅ M ⊗ R :=
    (⟨𝟙 _ ⊗≫ 𝟙 _, 𝟙 _ ⊗≫ 𝟙 _, by simp [monoidalComp], by simp [monoidalComp]⟩ : _ ≅ M ⊗ R)
  have rt : Retract x.obj (M ⊗ R) := retractCongr (Iso.refl _) i₀
    (r.trans (retractTensor (retractTensor (Retract.refl _) rl) (Retract.refl _)))
  have hne : rt.i ≠ 0 := fun h0 => (x.isGenericSimple_obj hC).1.id_ne_zero
    (by rw [← rt.retract, h0, zero_comp])
  have hR : 𝒞 g₁ R := by
    have hR' := hC.grading.tensor_mem
      (hC.grading.tensor_mem (r₂.mem_deg hC) (q₀.mem_deg hC)) hQ
    have h0 := hC.grading.eq_of_ne_zero (x.mem_deg hC) (hC.grading.tensor_mem hM hR') rt.i hne
    rw [hx, add_comm g₁, add_right_inj] at h0
    exact h0 ▸ hR'
  obtain ⟨n, V, β, hβ, ⟨hl⟩, hV⟩ := hC.generic_semisimple g₂ h₂ M hM
  obtain ⟨n', W, γ, hγ, ⟨hl'⟩, hW⟩ := hC.generic_semisimple g₁ h₁ R hR
  obtain ⟨i, j, hij⟩ : ∃ i j,
      rt.i ≫ ((eqToHom hβ.symm ≫ β.π i) ⊗ₘ (eqToHom hγ.symm ≫ γ.π j)) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    refine hne ?_
    have hid : ∀ {N : C} {m : ℕ} {U : Fin m → C} (β : Bicone U) (hβ : β.pt = N),
        β.IsBilimit → ∑ i, (eqToHom hβ.symm ≫ β.π i) ≫ β.ι i ≫ eqToHom hβ = 𝟙 N := by
      intro N m U β hβ hl
      subst hβ
      simpa using IsBilimit.total hl
    rw [← Category.comp_id rt.i, ← id_tensorHom_id, ← hid β hβ hl, ← hid γ hγ hl', sum_tensor,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tensor_sum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← tensorHom_comp_tensorHom, ← Category.assoc, hc i j, zero_comp]
  obtain ⟨m, hm, ⟨em⟩⟩ := hS₂.2.2 (V i) (hV i).1 (hV i).2
  obtain ⟨l, hl, ⟨el⟩⟩ := hS₁.2.2 (W j) (hW j).1 (hW j).2
  refine ⟨l, hl, m, hm, fun h0 => hij ?_⟩
  rw [← triangleRank_turn] at h0
  have hcard := basesAt hC m x.flip l m.flip x l.flip rfl x.flip_flip rfl
  have he := (basesAt hC m x.flip l m.flip x l.flip rfl x.flip_flip rfl).expand_into
    ((rt.i ≫ ((eqToHom hβ.symm ≫ β.π i) ⊗ₘ (eqToHom hγ.symm ≫ γ.π j))) ≫ (em.hom ⊗ₘ el.hom))
  have : IsEmpty (Fin (basesAt hC m x.flip l m.flip x l.flip rfl x.flip_flip rfl).card) :=
    ⟨fun r => (show Fin 0 from h0 ▸ r).elim0⟩
  rw [Fintype.sum_empty] at he
  exact (cancel_mono (em.hom ⊗ₘ el.hom)).1 (he.trans zero_comp.symm)

end RelativeModular
