import Canon.Lemmas.ModularExtension.ChargedTruncation.NaturalUnit
import Canon.Lemmas.TensorCat.DoubleBraidingScalar

/-!
# The charged component of a simple object

Let `P` be a thick monoidal class of objects of a braided fusion category `Z` that holds a
fermion `f` centralizing it, and let `w` be a simple object whose double braiding with `f` is
`-1` and which is isomorphic to its dual. The simple objects that receive a non-zero morphism
from a product `c ⊗ w` with `c` in `P` form a charged component next to `P`.

* `HigherFusion.exists_natTrans_of_simple`: a natural idempotent cutting out a class of simple
  objects.
* `HigherFusion.exists_isCharged`: the truncation onto `P` and the component of `w`, which is
  charged for `f`.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [IsFusion ℂ Z]

omit [Linear ℂ Z] [MonoidalCategory Z] [IsFusion ℂ Z] in
/-- A natural endomorphism of the identity functor is the sum of its values on the summands. -/
theorem app_eq_sum (e : 𝟭 Z ⟶ 𝟭 Z) {a : Z}
    (D : CategoryTheory.Semisimple.Decomposition (fun q : SimpleClass Z => q.out) a) :
    e.app a = ∑ j, (D.π j ≫ e.app (D.idx j).out) ≫ D.ι j := by
  calc e.app a = e.app a ≫ ∑ j, D.π j ≫ D.ι j := by
        rw [D.total]; exact (Category.comp_id _).symm
    _ = _ := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Truncation.app_comp, Category.assoc]

/-- Two natural endomorphisms of the identity functor that agree on the simple objects agree. -/
theorem natTrans_id_ext {φ ψ : 𝟭 Z ⟶ 𝟭 Z} (h : ∀ r : Z, Simple r → φ.app r = ψ.app r) :
    φ = ψ := by
  ext a
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
  rw [app_eq_sum φ D, app_eq_sum ψ D]
  exact Finset.sum_congr rfl fun j _ => by rw [h _ inferInstance]

/-- For a class of objects closed under isomorphisms there is a natural endomorphism of the
identity functor that is the identity on the simple objects of the class and zero on the other
simple objects. -/
theorem exists_natTrans_of_simple (S : ObjectProperty Z)
    (hS : ∀ {a b : Z}, (a ≅ b) → S a → S b) :
    ∃ e : 𝟭 Z ⟶ 𝟭 Z, (∀ r : Z, Simple r → S r → e.app r = 𝟙 r) ∧
      ∀ r : Z, Simple r → ¬ S r → e.app r = 0 := by
  classical
  let _ := IsLocallyFinite.toAbelian ℂ Z
  let D (a : Z) := (nonempty_decomposition_out ℂ a).some
  let E (a : Z) : a ⟶ a :=
    ∑ j, if S ((D a).idx j).out then (D a).π j ≫ (D a).ι j else 0
  have hcomp {a b : Z} (g : a ⟶ b) : E a ≫ g = g ≫ E b := by
    have l : E a ≫ g = ∑ j, ∑ k, if S ((D a).idx j).out then
        (D a).π j ≫ ((D a).ι j ≫ g ≫ (D b).π k) ≫ (D b).ι k else 0 := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · conv_lhs => rw [← Category.comp_id g, ← (D b).total]
        simp only [Preadditive.comp_sum, Category.assoc]
      · simp
    have r : g ≫ E b = ∑ j, ∑ k, if S ((D b).idx k).out then
        (D a).π j ≫ ((D a).ι j ≫ g ≫ (D b).π k) ≫ (D b).ι k else 0 := by
      rw [Finset.sum_comm, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · conv_lhs => rw [← Category.id_comp g, ← (D a).total]
        simp only [Preadditive.sum_comp, Category.assoc]
      · simp
    rw [l, r]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hz : (D a).ι j ≫ g ≫ (D b).π k = 0
    · simp [hz]
    · have := isIso_of_hom_simple hz
      let i : ((D a).idx j).out ≅ ((D b).idx k).out := asIso ((D a).ι j ≫ g ≫ (D b).π k)
      have hjk : S ((D a).idx j).out ↔ S ((D b).idx k).out := ⟨hS i, hS i.symm⟩
      simp only [hjk]
  refine ⟨⟨fun a => E a, fun a b g => (hcomp g).symm⟩, fun r hr hSr => ?_, fun r hr hSr => ?_⟩
  · change E r = 𝟙 r
    rw [← (D r).total]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (D r).ι j ≠ 0 := fun h0 => id_nonzero ((D r).idx j).out
      (by rw [← (D r).ι_π j, h0, zero_comp])
    have := isIso_of_hom_simple hne
    rw [if_pos (hS (asIso ((D r).ι j)).symm hSr)]
  · change E r = 0
    refine Finset.sum_eq_zero fun j _ => if_neg fun hj => hSr ?_
    have hne : (D r).ι j ≠ 0 := fun h0 => id_nonzero ((D r).idx j).out
      (by rw [← (D r).ι_π j, h0, zero_comp])
    have := isIso_of_hom_simple hne
    exact hS (asIso ((D r).ι j)) hj

/-- A natural endomorphism of the identity functor is the identity on an object when it is so
on every simple object receiving a non-zero morphism from it. -/
theorem app_eq_id_of_simple (e : 𝟭 Z ⟶ 𝟭 Z) {a : Z}
    (h : ∀ (r : Z) (g : a ⟶ r), Simple r → g ≠ 0 → e.app r = 𝟙 r) : e.app a = 𝟙 a := by
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
  calc e.app a = ∑ j, (D.π j ≫ e.app (D.idx j).out) ≫ D.ι j := app_eq_sum e D
    _ = ∑ j, D.π j ≫ D.ι j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h _ (D.π j) inferInstance fun h0 => id_nonzero (D.idx j).out
          (by rw [← D.ι_π j, h0, comp_zero]), Category.comp_id]
    _ = 𝟙 a := D.total

/-- A natural endomorphism of the identity functor vanishes on an object when it does so on
every simple object receiving a non-zero morphism from it. -/
theorem app_eq_zero_of_simple (e : 𝟭 Z ⟶ 𝟭 Z) {a : Z}
    (h : ∀ (r : Z) (g : a ⟶ r), Simple r → g ≠ 0 → e.app r = 0) : e.app a = 0 := by
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
  calc e.app a = ∑ j, (D.π j ≫ e.app (D.idx j).out) ≫ D.ι j := app_eq_sum e D
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [h _ (D.π j) inferInstance fun h0 => id_nonzero (D.idx j).out
          (by rw [← D.ι_π j, h0, comp_zero]), comp_zero, zero_comp]

omit [Linear ℂ Z] [MonoidalCategory Z] [IsFusion ℂ Z] in
/-- A morphism from `a` to `b` that is left fixed by a natural endomorphism of the identity
functor is zero when this endomorphism vanishes on `b`. -/
theorem eq_zero_of_app (e : 𝟭 Z ⟶ 𝟭 Z) {a b : Z} (ha : e.app a = 𝟙 a) (hb : e.app b = 0)
    (g : a ⟶ b) : g = 0 := by
  rw [← Category.id_comp g]
  rw [← ha, ← Truncation.app_comp, hb, comp_zero]

variable [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z]

omit [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z] in
/-- A family of endomorphisms of the products of two objects that is natural in both is
determined by its values on the simple objects. -/
theorem natural_tensor_ext {φ ψ : ∀ a b : Z, a ⊗ b ⟶ a ⊗ b}
    (hφ : ∀ {a a' b b' : Z} (g : a ⟶ a') (k : b ⟶ b'),
      (g ⊗ₘ k) ≫ φ a' b' = φ a b ≫ (g ⊗ₘ k))
    (hψ : ∀ {a a' b b' : Z} (g : a ⟶ a') (k : b ⟶ b'),
      (g ⊗ₘ k) ≫ ψ a' b' = ψ a b ≫ (g ⊗ₘ k))
    (h : ∀ a b : Z, Simple a → Simple b → φ a b = ψ a b) (a b : Z) : φ a b = ψ a b := by
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
  obtain ⟨E⟩ := nonempty_decomposition_out ℂ b
  have ht : 𝟙 (a ⊗ b) = ∑ j, ∑ l, (D.π j ⊗ₘ E.π l) ≫ (D.ι j ⊗ₘ E.ι l) := by
    rw [← id_tensorHom_id, ← D.total, ← E.total]
    simp only [sum_tensor, tensor_sum, tensorHom_comp_tensorHom]
    exact Finset.sum_comm
  rw [← Category.id_comp (φ a b), ← Category.id_comp (ψ a b), ht]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hφ, hψ, h _ _ inferInstance inferInstance]

omit [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [RightRigidCategory Z] in
/-- The double braiding with `f` is the same scalar on a simple object receiving a non-zero
morphism. -/
theorem doubleBraiding_of_hom_ne_zero {f a r : Z} [Simple r] {g : a ⟶ r} (hg : g ≠ 0) {s : ℂ}
    (ha : (β_ f a).hom ≫ (β_ a f).hom = s • 𝟙 (f ⊗ a)) :
    (β_ f r).hom ≫ (β_ r f).hom = s • 𝟙 (f ⊗ r) := by
  obtain ⟨t, ht⟩ := exists_section_of_hom_ne_zero hg
  exact doubleBraiding_of_retract_of_smul ⟨t, g, ht⟩ ha

omit [Linear ℂ Z] [IsFusion ℂ Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z]
in
/-- Tensoring with an invertible object loses no non-zero object. -/
theorem id_tensor_ne_zero {f a : Z} (e : f ⊗ f ≅ 𝟙_ Z) [Simple a] : 𝟙 (f ⊗ a) ≠ 0 := by
  intro h
  apply id_nonzero a
  calc 𝟙 a = ((λ_ a).inv ≫ e.inv ▷ a ≫ (α_ f f a).hom) ≫ f ◁ 𝟙 (f ⊗ a) ≫
        (α_ f f a).inv ≫ e.hom ▷ a ≫ (λ_ a).hom := by simp
    _ = 0 := by rw [h, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

/-- **The component of a charged simple object.** For a thick monoidal class `P` holding a
fermion `f` that centralizes it and is its only non-trivial simple object centralizing it, and
a simple self-dual object `w` with double braiding `-1` with `f`, there is a truncation that is
charged for `f` and has `P` as its first part. -/
theorem exists_isCharged (P : ObjectProperty Z) [IsThickMonoidal P] {f w : Z} (hf : P f)
    [Simple f] (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) (hff : Nonempty (f ⊗ f ≅ 𝟙_ Z))
    (hcent : ∀ c : Z, Simple c → P c → (∀ e, P e → Centralize c e) →
      Nonempty (c ≅ 𝟙_ Z) ∨ Nonempty (c ≅ f))
    (hfP : ∀ e, P e → Centralize f e) [Simple w]
    (hw : (β_ f w).hom ≫ (β_ w f).hom = -𝟙 (f ⊗ w)) (hdual : Nonempty ((wᘁ : Z) ≅ w)) :
    ∃ T : Truncation Z, T.IsCharged f ∧ ∀ a, T.inD a ↔ P a := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨ef⟩ := hff
  -- the component of `w`
  let S : ObjectProperty Z := fun r => ∃ c, P c ∧ ∃ g : c ⊗ w ⟶ r, g ≠ 0
  have hS : ∀ {a b : Z}, (a ≅ b) → S a → S b := fun i ⟨c, hc, g, hg⟩ =>
    ⟨c, hc, g ≫ i.hom, fun h => hg ((cancel_mono i.hom).1 (by rw [h, zero_comp]))⟩
  obtain ⟨d, hd₁, hd₀⟩ := exists_natTrans_of_simple P (IsThickMonoidal.prop_of_iso P)
  obtain ⟨x, hx₁, hx₀⟩ := exists_natTrans_of_simple S hS
  -- the double braiding with `f`
  have hMP {e : Z} (he : P e) : (β_ f e).hom ≫ (β_ e f).hom = (1 : ℂ) • 𝟙 (f ⊗ e) := by
    rw [one_smul]; exact hfP e he
  have hMS {r : Z} (_ : Simple r) (hr : S r) :
      (β_ f r).hom ≫ (β_ r f).hom = (-1 : ℂ) • 𝟙 (f ⊗ r) := by
    obtain ⟨c, hc, g, hg⟩ := hr
    refine doubleBraiding_of_hom_ne_zero hg ?_
    rw [doubleBraiding_tensor_right_of_smul (hMP hc) (b := (-1 : ℂ)) (by simpa using hw)]
    simp
  have hdisj {r : Z} (_ : Simple r) {s : ℂ}
      (h₁ : (β_ f r).hom ≫ (β_ r f).hom = s • 𝟙 (f ⊗ r))
      (h₂ : (β_ f r).hom ≫ (β_ r f).hom = (-s) • 𝟙 (f ⊗ r)) : s = 0 := by
    rw [h₁, neg_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul, smul_eq_zero] at h₂
    exact (mul_eq_zero.1 (h₂.resolve_right (id_tensor_ne_zero ef))).resolve_left two_ne_zero
  have hPS {r : Z} (hr : Simple r) (hP : P r) : ¬ S r := fun hs =>
    one_ne_zero (hdisj hr (hMP hP) (by simpa using hMS hr hs))
  -- constituents
  have hPc {a r : Z} (_ : Simple r) {g : a ⟶ r} (hg : g ≠ 0) (ha : P a) : P r := by
    obtain ⟨t, ht⟩ := exists_section_of_hom_ne_zero hg
    exact P.prop_of_retract ⟨t, g, ht⟩ ha
  have hinD (a : Z) : d.app a = 𝟙 a ↔ P a := by
    refine ⟨fun ha => IsThickMonoidal.prop_of_forall_out ℂ P fun q hq => ?_, fun ha =>
      app_eq_id_of_simple d fun r g hr hg => hd₁ r hr (hPc hr hg ha)⟩
    have := IsLocallyFinite.finite_hom (k := ℂ) q.out a
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hq)
    by_contra hP
    apply hg
    rw [← Category.comp_id g]
    change g ≫ 𝟙 a = 0
    rw [← ha, Truncation.app_comp, hd₀ _ inferInstance hP, zero_comp]
  have hdual' {e : Z} (he : P e) : P (eᘁ : Z) := IsThickMonoidal.prop_rightDual ℂ P he
  -- a non-zero morphism `e ⊗ t ⟶ r` gives one `t ⟶ eᘁ ⊗ r`
  have hflip {e t r : Z} (g : e ⊗ t ⟶ r) (hg : g ≠ 0) : ∃ g' : t ⟶ (eᘁ : Z) ⊗ r, g' ≠ 0 := by
    let _ : ExactPairing (eᘁ : Z) e := BraidedCategory.exactPairing_swap e (eᘁ : Z)
    refine ⟨tensorLeftHomEquiv t (eᘁ : Z) e r g, fun h => hg ?_⟩
    rw [← (tensorLeftHomEquiv t (eᘁ : Z) e r).symm_apply_apply g, h]
    simp [tensorLeftHomEquiv]
  -- `P` acts on the component
  have hSact {e t r : Z} (he : P e) (_ : Simple t) (ht : S t) (g : e ⊗ t ⟶ r) (hg : g ≠ 0) :
      S r := by
    obtain ⟨c, hc, k, hk⟩ := ht
    obtain ⟨u, hu⟩ := exists_section_of_hom_ne_zero hk
    refine ⟨e ⊗ c, P.prop_tensor he hc, (α_ e c w).hom ≫ e ◁ k ≫ g, fun h => hg ?_⟩
    calc g = e ◁ u ≫ e ◁ k ≫ g := by rw [← whiskerLeft_comp_assoc, hu]; simp
      _ = e ◁ u ≫ (α_ e c w).inv ≫ (α_ e c w).hom ≫ e ◁ k ≫ g := by simp
      _ = 0 := by rw [h, comp_zero, comp_zero]
  -- the action of `P` on the simple objects
  have hd_tensor {e t : Z} (he : P e) (ht : Simple t) (hP : ¬ P t) : d.app (e ⊗ t) = 0 :=
    app_eq_zero_of_simple d fun r g hr hg => hd₀ r hr fun hrP => hP (by
      obtain ⟨g', hg'⟩ := hflip g hg
      obtain ⟨u, hu⟩ := exists_retraction_of_hom_ne_zero hg'
      exact P.prop_of_retract ⟨g', u, hu⟩ (P.prop_tensor (hdual' he) hrP))
  have hx_tensor {e t : Z} (he : P e) (ht : Simple t) : x.app (e ⊗ t) = e ◁ x.app t := by
    by_cases hs : S t
    · rw [hx₁ t ht hs]
      exact (app_eq_id_of_simple x fun r g hr hg => hx₁ r hr (hSact he ht hs g hg)).trans
        (whiskerLeft_id e t).symm
    · rw [hx₀ t ht hs, MonoidalPreadditive.whiskerLeft_zero]
      refine app_eq_zero_of_simple x fun r g hr hg => hx₀ r hr fun hrS => hs ?_
      obtain ⟨g', hg'⟩ := hflip g hg
      obtain ⟨u, hu⟩ := exists_retraction_of_hom_ne_zero hg'
      exact hSact (hdual' he) hr hrS u fun h0 => id_nonzero t (by rw [← hu, h0, comp_zero])
  let T : Truncation Z :=
    { d, x
      d_comp_d := fun a => congrArg (fun φ : 𝟭 Z ⟶ 𝟭 Z => φ.app a)
        (natTrans_id_ext (φ := d ≫ d) (ψ := d) fun r hr => by
          by_cases h : P r
          · simp [hd₁ r hr h]
          · simp [hd₀ r hr h])
      x_comp_x := fun a => congrArg (fun φ : 𝟭 Z ⟶ 𝟭 Z => φ.app a)
        (natTrans_id_ext (φ := x ≫ x) (ψ := x) fun r hr => by
          by_cases h : S r
          · simp [hx₁ r hr h]
          · simp [hx₀ r hr h])
      d_comp_x := fun a => by
        have h0 := congrArg (fun φ : 𝟭 Z ⟶ 𝟭 Z => φ.app a)
          (natTrans_id_ext (φ := d ≫ x) (ψ := 0) fun r hr => by
            by_cases h : P r
            · simp [hx₀ r hr (hPS hr h)]
            · simp [hd₀ r hr h])
        simpa using h0
      d_unit := (hinD _).2 P.prop_unit
      whiskerRight_d_comp_d := natural_tensor_ext
        (φ := fun a b => d.app a ▷ b ≫ d.app (a ⊗ b)) (ψ := fun a b => d.app a ⊗ₘ d.app b)
        (fun {a a' b b'} g k => by
          rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.assoc, ← Truncation.app_comp, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, Truncation.app_comp d g])
        (fun g k => by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Truncation.app_comp,
            Truncation.app_comp d k])
        fun a b ha hb => by
          by_cases hPa : P a
          · rw [hd₁ a ha hPa]
            dsimp only [Functor.id_obj]
            simp only [id_whiskerRight, Category.id_comp, id_tensorHom]
            by_cases hPb : P b
            · rw [hd₁ b hb hPb, whiskerLeft_id]
              exact (hinD _).2 (P.prop_tensor hPa hPb)
            · rw [hd₀ b hb hPb, MonoidalPreadditive.whiskerLeft_zero, hd_tensor hPa hb hPb]
          · simp [hd₀ a ha hPa]
      whiskerRight_d_comp_x := natural_tensor_ext
        (φ := fun a b => d.app a ▷ b ≫ x.app (a ⊗ b)) (ψ := fun a b => d.app a ⊗ₘ x.app b)
        (fun {a a' b b'} g k => by
          rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.assoc, ← Truncation.app_comp, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, Truncation.app_comp d g])
        (fun g k => by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Truncation.app_comp,
            Truncation.app_comp x k])
        fun a b ha hb => by
          by_cases hPa : P a
          · rw [hd₁ a ha hPa]
            dsimp only [Functor.id_obj]
            simp only [id_whiskerRight, Category.id_comp, id_tensorHom]
            exact hx_tensor hPa hb
          · simp [hd₀ a ha hPa]
      x_tensor_comp_x := natural_tensor_ext
        (φ := fun a b => (x.app a ⊗ₘ x.app b) ≫ x.app (a ⊗ b)) (ψ := fun _ _ => 0)
        (fun g k => by
          rw [tensorHom_comp_tensorHom_assoc, Category.assoc, ← Truncation.app_comp,
            tensorHom_comp_tensorHom_assoc, Truncation.app_comp x g, Truncation.app_comp x k])
        (fun g k => by simp)
        fun a b ha hb => by
          by_cases hSa : S a
          · by_cases hSb : S b
            · rw [app_eq_zero_of_simple x (a := a ⊗ b) fun r g hr hg => hx₀ r hr fun hrS => ?_,
                comp_zero]
              have h := doubleBraiding_of_hom_ne_zero hg
                (doubleBraiding_tensor_right_of_smul (hMS ha hSa) (hMS hb hSb))
              exact one_ne_zero (hdisj hr (s := (1 : ℂ)) (by simpa using h) (hMS hr hrS))
            · simp [hx₀ b hb hSb]
          · simp [hx₀ a ha hSa] }
  have hTX {a : Z} (ha : T.inX a) {r : Z} (hr : Simple r) {g : a ⟶ r} (hg : g ≠ 0) : S r := by
    by_contra h
    exact hg (eq_zero_of_app x ha (hx₀ r hr h) g)
  refine ⟨T, ⟨(hinD f).2 hf, ‹_›, hβ, ⟨ef⟩,
    fun c hc hcD h => hcent c hc ((hinD c).1 hcD) fun e he => h e ((hinD e).2 he),
    fun a ha => ?_, fun a b ha hb haX hbX => ?_, fun a ha => ?_, w, ‹_›, ?_⟩, hinD⟩
  · -- the double braiding with `f`
    obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
    have hj (j) : S (D.idx j).out := hTX ha inferInstance (g := D.π j) fun h0 =>
      id_nonzero (D.idx j).out (by rw [← D.ι_π j, h0, comp_zero])
    calc (β_ f a).hom ≫ (β_ a f).hom
        = ∑ j, f ◁ D.π j ≫ f ◁ D.ι j ≫ (β_ f a).hom ≫ (β_ a f).hom := by
          conv_lhs =>
            rw [← Category.id_comp ((β_ f a).hom ≫ (β_ a f).hom), ← whiskerLeft_id, ← D.total,
              whiskerLeft_sum, Preadditive.sum_comp]
          simp
      _ = ∑ j, (-1 : ℂ) • f ◁ (D.π j ≫ D.ι j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [doubleBraiding_naturality_right, reassoc_of% hMS inferInstance (hj j)]
          simp
      _ = -𝟙 (f ⊗ a) := by
          rw [← Finset.smul_sum, ← whiskerLeft_sum, D.total]
          simp
  · -- connectedness
    obtain ⟨c, hc, g, hg⟩ := hTX haX ha (id_nonzero a)
    obtain ⟨c', hc', g', hg'⟩ := hTX hbX hb (id_nonzero b)
    obtain ⟨k, hk⟩ := hflip g hg
    obtain ⟨u, hu⟩ := exists_retraction_of_hom_ne_zero hk
    refine ⟨c' ⊗ (cᘁ : Z), (hinD _).2 (P.prop_tensor hc' (hdual' hc)),
      (α_ c' _ a).hom ≫ c' ◁ u ≫ g', fun h => hg' ?_⟩
    calc g' = c' ◁ k ≫ c' ◁ u ≫ g' := by rw [← whiskerLeft_comp_assoc, hu]; simp
      _ = c' ◁ k ≫ (α_ c' _ a).inv ≫ (α_ c' _ a).hom ≫ c' ◁ u ≫ g' := by simp
      _ = 0 := by rw [h, comp_zero, comp_zero]
  · -- duals
    refine app_eq_id_of_simple x fun r g hr hg => hx₁ r hr ?_
    obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
    have hg₀ : tensorLeftHomEquiv (𝟙_ Z) a (aᘁ : Z) r ((ρ_ _).hom ≫ g) ≠ 0 := fun h => hg (by
      have := (tensorLeftHomEquiv (𝟙_ Z) a (aᘁ : Z) r).injective
        (h.trans (show 0 = tensorLeftHomEquiv (𝟙_ Z) a (aᘁ : Z) r 0 by
          simp [tensorLeftHomEquiv]))
      exact (cancel_epi (ρ_ (aᘁ : Z)).hom).1 (this.trans comp_zero.symm))
    obtain ⟨j, hj⟩ : ∃ j, tensorLeftHomEquiv (𝟙_ Z) a (aᘁ : Z) r ((ρ_ _).hom ≫ g) ≫
        D.π j ▷ r ≠ 0 := by
      by_contra h
      push Not at h
      apply hg₀
      rw [← Category.comp_id (tensorLeftHomEquiv _ _ _ _ _), ← id_whiskerRight, ← D.total,
        sum_whiskerRight, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [comp_whiskerRight, reassoc_of% h j, zero_comp]
    generalize tensorLeftHomEquiv (𝟙_ Z) a (aᘁ : Z) r ((ρ_ _).hom ≫ g) ≫ D.π j ▷ r = q at hj
    obtain ⟨c, hc, k, hk⟩ := hTX ha (r := (D.idx j).out) inferInstance (g := D.π j) fun h0 =>
      id_nonzero (D.idx j).out (by rw [← D.ι_π j, h0, comp_zero])
    obtain ⟨u, hu⟩ := exists_section_of_hom_ne_zero hk
    -- through a section, the dual of the constituent is covered by a dual of `c ⊗ w`
    have hq₁ : q ≫ u ▷ r ≫ (α_ c w r).hom ≠ 0 := fun h => hj (by
      calc q = (q ≫ u ▷ r ≫ (α_ c w r).hom) ≫ (α_ c w r).inv ≫ k ▷ r := by
            simp [← comp_whiskerRight, hu]
        _ = 0 := by rw [h, zero_comp])
    have hq₂ : (ρ_ (cᘁ : Z)).inv ≫ (tensorLeftHomEquiv (𝟙_ Z) c (cᘁ : Z) (w ⊗ r)).symm
        (q ≫ u ▷ r ≫ (α_ c w r).hom) ≠ 0 := fun h => hq₁ (by
      rw [← (tensorLeftHomEquiv (𝟙_ Z) c (cᘁ : Z) (w ⊗ r)).apply_symm_apply (q ≫ _),
        (cancel_epi (ρ_ (cᘁ : Z)).inv).1 (h.trans comp_zero.symm)]
      simp [tensorLeftHomEquiv])
    generalize (ρ_ (cᘁ : Z)).inv ≫ (tensorLeftHomEquiv (𝟙_ Z) c (cᘁ : Z) (w ⊗ r)).symm
        (q ≫ u ▷ r ≫ (α_ c w r).hom) = q' at hq₂
    have hq₃ : (tensorLeftHomEquiv (cᘁ : Z) w (wᘁ : Z) r).symm q' ≠ 0 := fun h => hq₂ (by
      rw [← (tensorLeftHomEquiv (cᘁ : Z) w (wᘁ : Z) r).apply_symm_apply q', h]
      simp [tensorLeftHomEquiv])
    obtain ⟨i⟩ := hdual
    let e : (wᘁ : Z) ⊗ (cᘁ : Z) ≅ (cᘁ : Z) ⊗ w := β_ _ _ ≪≫ whiskerLeftIso (cᘁ : Z) i
    exact ⟨(cᘁ : Z), hdual' hc, e.inv ≫ _, fun h => hq₃ ((cancel_epi e.inv).1 (by
      rw [h, comp_zero]))⟩
  · -- `w` lies in the component
    exact hx₁ w ‹_› ⟨𝟙_ Z, P.prop_unit, (λ_ w).hom, fun h => id_nonzero w (by
      rw [← (λ_ w).inv_hom_id, h, comp_zero])⟩

end HigherFusion
