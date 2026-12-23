/-
Simple objects of the 2-category of 2-vector spaces: the objects with one coordinate.
-/
import Canon.Lemmas.Bicategory.DirectSum.FullyFaithful
import Canon.Lemmas.Bicategory.DirectSum.TwoVectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 1-morphisms out of a 2-vector space with one coordinate

In the 2-category of 2-vector spaces of Kapranov and Voevodsky an object `E` with one coordinate
is the category of finite-dimensional modules over `k¹`, and every such module is a finite sum
of copies of the regular module.  So a 2-morphism between two 1-morphisms out of `E` is
determined by its component at the regular module, and every map between the values at the
regular module is the component of a 2-morphism.  It follows that an object with one coordinate
is a simple object of the 2-category.
-/

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k] {E : KV2Vect k} {e : Fin E.rank}

/-- An element of `k¹` is the image of its coordinate. -/
theorem eq_algebraMap_of_forall_eq (he : ∀ j : Fin E.rank, j = e) (a : Fin E.rank → k) :
    a = algebraMap k (Fin E.rank → k) (a e) := by
  funext j
  rw [he j]
  rfl

open ModuleCat in
/-- On a module over `k¹` an element of `k¹` acts through its coordinate. -/
theorem smul_eq_coord_smul (he : ∀ j : Fin E.rank, j = e) (V : E.Carrier) (a : Fin E.rank → k)
    (v : V) : a • v = a e • v := by
  conv_lhs => rw [eq_algebraMap_of_forall_eq he a]
  exact algebraMap_smul (Fin E.rank → k) (a e) v

/-- The map from the regular module to a module `V` taking `1` to `v`. -/
def ofRegular (V : E.Carrier) (v : V) : E.regular ⟶ V :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton (Fin E.rank → k) V v)

open ModuleCat in
/-- The map from a module `V` over `k¹` to the regular module given by a linear form on `V`. -/
def toRegular (he : ∀ j : Fin E.rank, j = e) (V : E.Carrier) (φ : V →ₗ[k] k) :
    V ⟶ E.regular :=
  FGModuleCat.ofHom
    { toFun := fun v => algebraMap k (Fin E.rank → k) (φ v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' := fun a v => by
        rw [smul_eq_coord_smul he V a v, map_smul, RingHom.id_apply, smul_eq_mul, map_mul]
        conv_rhs => rw [eq_algebraMap_of_forall_eq he a]
        rfl }

open ModuleCat in
/-- Evaluation of a finite sum of maps of modules. -/
theorem sum_hom_apply {X : KV2Vect k} {V W : X.Carrier} {ι : Type*} (s : Finset ι)
    (f : ι → (V ⟶ W)) (v : V) : (∑ i ∈ s, f i).hom.hom v = ∑ i ∈ s, (f i).hom.hom v :=
  map_sum (AddMonoidHom.mk' (fun g : V ⟶ W => g.hom.hom v) fun _ _ => rfl) f s

open ModuleCat in
/-- A module over `k¹` is a finite sum of copies of the regular module: its identity is a finite
sum of maps that factor through the regular module. -/
theorem exists_sum_comp_eq_id (he : ∀ j : Fin E.rank, j = e) (V : E.Carrier) :
    ∃ (d : ℕ) (p : Fin d → (V ⟶ E.regular)) (q : Fin d → (E.regular ⟶ V)),
      ∑ i, p i ≫ q i = 𝟙 V := by
  have := finite_carrier E V
  let b := Module.finBasis k V
  refine ⟨Module.finrank k V, fun i => toRegular he V (b.coord i), fun i => ofRegular V (b i),
    ?_⟩
  ext v
  rw [sum_hom_apply]
  have h : ∀ i, (toRegular he V (b.coord i) ≫ ofRegular V (b i)).hom.hom v =
      b.coord i v • b i := fun i =>
    algebraMap_smul (Fin E.rank → k) (b.coord i v) (b i)
  simp only [h]
  exact b.sum_repr v

open ModuleCat in
/-- Every endomorphism of the regular module over `k¹` is a scalar. -/
theorem exists_eq_smul_id_regular (he : ∀ j : Fin E.rank, j = e)
    (s : E.regular ⟶ E.regular) : ∃ c : k, s = c • 𝟙 E.regular := by
  refine ⟨s.hom.hom (1 : Fin E.rank → k) e, ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have h1 : s.hom.hom r = r • s.hom.hom (1 : Fin E.rank → k) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have h2 : (s.hom.hom (1 : Fin E.rank → k) e • 𝟙 E.regular : E.regular ⟶ E.regular).hom.hom r =
      s.hom.hom (1 : Fin E.rank → k) e • r := rfl
  rw [h1, h2]
  funext j
  rw [he j]
  exact mul_comm _ _

section Extension

variable {Y : KV2Vect k} {H H' : E ⟶ Y}

/-- A map between the values of two 1-morphisms at the regular module over `k¹` commutes with
the endomorphisms of the regular module. -/
theorem map_comp_eq_comp_map (he : ∀ j : Fin E.rank, j = e)
    (t : H.functor.obj E.regular ⟶ H'.functor.obj E.regular) (s : E.regular ⟶ E.regular) :
    H.functor.map s ≫ t = t ≫ H'.functor.map s := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_regular he s
  rw [Functor.map_smul, Functor.map_smul, H.functor.map_id, H'.functor.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The sum `∑ᵢ H(pᵢ) ≫ t ≫ H'(qᵢ)` over a presentation of a module as a sum of copies of the
regular module is natural in the module, whatever the presentations. -/
theorem map_comp_sum_eq_sum_comp_map (he : ∀ j : Fin E.rank, j = e)
    (t : H.functor.obj E.regular ⟶ H'.functor.obj E.regular) {V V' : E.Carrier} (φ : V ⟶ V')
    {d : ℕ} (p : Fin d → (V ⟶ E.regular)) (q : Fin d → (E.regular ⟶ V))
    (hpq : ∑ i, p i ≫ q i = 𝟙 V) {d' : ℕ} (p' : Fin d' → (V' ⟶ E.regular))
    (q' : Fin d' → (E.regular ⟶ V')) (hpq' : ∑ j, p' j ≫ q' j = 𝟙 V') :
    H.functor.map φ ≫ ∑ j, H.functor.map (p' j) ≫ t ≫ H'.functor.map (q' j) =
      (∑ i, H.functor.map (p i) ≫ t ≫ H'.functor.map (q i)) ≫ H'.functor.map φ := by
  have hL : ∀ j, H.functor.map φ ≫ H.functor.map (p' j) ≫ t ≫ H'.functor.map (q' j) =
      ∑ i, H.functor.map (p i) ≫ t ≫ H'.functor.map (q i ≫ φ ≫ p' j) ≫
        H'.functor.map (q' j) := by
    intro j
    have h1 : φ ≫ p' j = ∑ i, p i ≫ (q i ≫ φ ≫ p' j) := by
      calc φ ≫ p' j = (∑ i, p i ≫ q i) ≫ φ ≫ p' j := by rw [hpq, Category.id_comp]
        _ = ∑ i, p i ≫ (q i ≫ φ ≫ p' j) := by
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
    calc H.functor.map φ ≫ H.functor.map (p' j) ≫ t ≫ H'.functor.map (q' j)
        = H.functor.map (∑ i, p i ≫ (q i ≫ φ ≫ p' j)) ≫ t ≫ H'.functor.map (q' j) := by
          rw [← h1, H.functor.map_comp, Category.assoc]
      _ = ∑ i, H.functor.map (p i) ≫ t ≫ H'.functor.map (q i ≫ φ ≫ p' j) ≫
            H'.functor.map (q' j) := by
          rw [Functor.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [H.functor.map_comp, Category.assoc,
            ← Category.assoc (H.functor.map (q i ≫ φ ≫ p' j)), map_comp_eq_comp_map he,
            Category.assoc]
  have hR : ∀ i, (H.functor.map (p i) ≫ t ≫ H'.functor.map (q i)) ≫ H'.functor.map φ =
      ∑ j, H.functor.map (p i) ≫ t ≫ H'.functor.map (q i ≫ φ ≫ p' j) ≫
        H'.functor.map (q' j) := by
    intro i
    have h2 : q i ≫ φ = ∑ j, (q i ≫ φ ≫ p' j) ≫ q' j := by
      calc q i ≫ φ = (q i ≫ φ) ≫ ∑ j, p' j ≫ q' j := by rw [hpq', Category.comp_id]
        _ = ∑ j, (q i ≫ φ ≫ p' j) ≫ q' j := by
          rw [Preadditive.comp_sum]
          simp only [Category.assoc]
    rw [Category.assoc, Category.assoc, ← H'.functor.map_comp, h2, Functor.map_sum,
      Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H'.functor.map_comp]
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [hL, hR]
  exact Finset.sum_comm

/-- A 2-morphism between 1-morphisms out of an object with one coordinate is determined by its
component at the regular module. -/
theorem hom_ext_regular (he : ∀ j : Fin E.rank, j = e) {τ τ' : H ⟶ H'}
    (h : NatTrans.app (F := H.functor) (G := H'.functor) τ E.regular =
      NatTrans.app (F := H.functor) (G := H'.functor) τ' E.regular) : τ = τ' := by
  have key : ∀ (σ : H.functor ⟶ H'.functor) (V : E.Carrier) (d : ℕ)
      (p : Fin d → (V ⟶ E.regular)) (q : Fin d → (E.regular ⟶ V)), ∑ i, p i ≫ q i = 𝟙 V →
      σ.app V = ∑ i, H.functor.map (p i) ≫ σ.app E.regular ≫ H'.functor.map (q i) := by
    intro σ V d p q hpq
    calc σ.app V = H.functor.map (𝟙 V) ≫ σ.app V := by
          rw [H.functor.map_id, Category.id_comp]
      _ = ∑ i, H.functor.map (p i) ≫ σ.app E.regular ≫ H'.functor.map (q i) := by
          rw [← hpq, Functor.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [H.functor.map_comp, Category.assoc, σ.naturality]
  refine NatTrans.ext (F := H.functor) (G := H'.functor) (funext fun V => ?_)
  obtain ⟨d, p, q, hpq⟩ := exists_sum_comp_eq_id he V
  exact (key τ V d p q hpq).trans ((congrArg (fun x => ∑ i, H.functor.map (p i) ≫ x ≫
    H'.functor.map (q i)) h).trans (key τ' V d p q hpq).symm)

/-- The 2-morphism between two 1-morphisms out of an object with one coordinate whose component
at the regular module is a given map. -/
noncomputable def extend (he : ∀ j : Fin E.rank, j = e)
    (t : H.functor.obj E.regular ⟶ H'.functor.obj E.regular) : H ⟶ H' :=
  show H.functor ⟶ H'.functor from
    { app := fun V =>
        ∑ i, H.functor.map ((exists_sum_comp_eq_id he V).choose_spec.choose i) ≫ t ≫
          H'.functor.map ((exists_sum_comp_eq_id he V).choose_spec.choose_spec.choose i)
      naturality := fun V V' φ =>
        map_comp_sum_eq_sum_comp_map he t φ _ _
          (exists_sum_comp_eq_id he V).choose_spec.choose_spec.choose_spec _ _
          (exists_sum_comp_eq_id he V').choose_spec.choose_spec.choose_spec }

/-- The component at the regular module of the 2-morphism extending a map is that map. -/
theorem extend_app_regular (he : ∀ j : Fin E.rank, j = e)
    (t : H.functor.obj E.regular ⟶ H'.functor.obj E.regular) :
    NatTrans.app (F := H.functor) (G := H'.functor) (extend he t) E.regular = t := by
  have h := map_comp_sum_eq_sum_comp_map he t (𝟙 E.regular)
    (fun _ : Fin 1 => 𝟙 E.regular) (fun _ : Fin 1 => 𝟙 E.regular)
    (by rw [Fin.sum_univ_one, Category.comp_id])
    _ _ (exists_sum_comp_eq_id he E.regular).choose_spec.choose_spec.choose_spec
  rw [H.functor.map_id, Category.id_comp, H'.functor.map_id, Category.comp_id,
    Fin.sum_univ_one, Category.id_comp, Category.comp_id] at h
  exact h

end Extension

section Zero

open Limits Bicategory

/-- A module all of whose elements are zero is a zero object. -/
theorem isZero_of_forall_eq_zero {X : KV2Vect k} (W : X.Carrier) (hz : ∀ w : W, w = 0) :
    IsZero W := by
  have hsub : Subsingleton W := ⟨fun x y => by rw [hz x, hz y]⟩
  refine ⟨fun N => ⟨⟨0⟩, fun f => ?_⟩, fun N => ⟨⟨0⟩, fun f => ?_⟩⟩
  · ext x; simp [Subsingleton.elim x 0]
  · ext x; exact Subsingleton.elim (α := W) _ _

/-- The regular module of an object with a coordinate is not zero. -/
theorem not_isZero_regular (X : KV2Vect k) (i : Fin X.rank) : ¬IsZero X.regular := fun h => by
  have h0 : (𝟙 X.regular : X.regular ⟶ X.regular) = 0 := (IsZero.iff_id_eq_zero _).1 h
  have h1 := congrArg (fun f : X.regular ⟶ X.regular => f.hom.hom (1 : Fin X.rank → k) i) h0
  exact one_ne_zero (α := k) h1

/-- The identity 1-morphism of an object with a coordinate is not a zero 1-morphism. -/
theorem not_isZero_id (X : KV2Vect k) (i : Fin X.rank) : ¬IsZero (𝟙 X : X ⟶ X) := fun h => by
  have h0 : (𝟙 (𝟙 X : X ⟶ X)) = 0 := (IsZero.iff_id_eq_zero _).1 h
  have h1 : 𝟙 X.regular = 0 := congrArg (fun η : (𝟙 X : X ⟶ X) ⟶ 𝟙 X =>
    NatTrans.app (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) η X.regular) h0
  exact not_isZero_regular X i ((IsZero.iff_id_eq_zero _).2 h1)

/-- An object with a coordinate is not a zero object of the 2-category. -/
theorem not_isZeroObject (X : KV2Vect k) (i : Fin X.rank) : ¬IsZeroObject X := fun h =>
  not_isZero_id X i (h.isZero _)

/-- The object without coordinates is a zero object of the 2-category. -/
theorem isZeroObject_of_rank_eq_zero (X : KV2Vect k) (h : X.rank = 0) : IsZeroObject X :=
  isZeroObject_of_forall_isZero fun f => isZero_of_forall_isZero_obj f fun _ =>
    isZero_of_finrank_component_eq_zero X _ fun j => (Fin.cast h j).elim0

/-- Composition with a 1-morphism on the right is additive on 2-morphisms. -/
theorem add_whiskerRight {X Y Z : KV2Vect k} {f g : X ⟶ Y} (η θ : f ⟶ g) (h : Y ⟶ Z) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  NatTrans.ext (F := (f ≫ h).functor) (G := (g ≫ h).functor)
    (funext fun _ => h.functor.map_add)

/-- Composition with a 1-morphism on the left is additive on 2-morphisms. -/
theorem whiskerLeft_add {X Y Z : KV2Vect k} (f : X ⟶ Y) {g h : Y ⟶ Z} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  rfl

open ModuleCat in
/-- A map between vector spaces placed in different coordinates is zero. -/
theorem hom_inclusion_eq_zero (X : KV2Vect k) {i j : Fin X.rank} (h : i ≠ j)
    (V V' : FGModuleCat.{u} k) (m : (inclusion X i).obj V ⟶ (inclusion X j).obj V') : m = 0 := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h1 : m.hom.hom ((Pi.single i (1 : k) : Fin X.rank → k) • x) =
      (Pi.single i (1 : k) : Fin X.rank → k) • m.hom.hom x := map_smul m.hom.hom _ x
  have h2 : (Pi.single i (1 : k) : Fin X.rank → k) • x = x :=
    (single_smul_coordModule X.rank i i V x).trans (if_pos rfl)
  have h3 : (Pi.single i (1 : k) : Fin X.rank → k) • m.hom.hom x = 0 :=
    (single_smul_coordModule X.rank j i V' (m.hom.hom x)).trans (if_neg fun h' => h h'.symm)
  rw [h2, h3] at h1
  exact h1

end Zero

section Simple

open Limits Bicategory

open ModuleCat in
/-- Between two non-zero modules over `k¹` there is a non-zero map. -/
theorem exists_hom_ne_zero (he : ∀ j : Fin E.rank, j = e) {V V' : E.Carrier} (hV : ¬IsZero V)
    (hV' : ¬IsZero V') : ∃ t : V ⟶ V', t ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra hne
    exact hV (isZero_of_forall_eq_zero V fun w => by_contra fun hw => hne ⟨w, hw⟩)
  obtain ⟨w, hw⟩ : ∃ w : V', w ≠ 0 := by
    by_contra hne
    exact hV' (isZero_of_forall_eq_zero V' fun w => by_contra fun hw => hne ⟨w, hw⟩)
  have := finite_carrier E V
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  refine ⟨toRegular he V φ ≫ ofRegular V' w, fun h0 => ?_⟩
  have h1 : (toRegular he V φ ≫ ofRegular V' w).hom.hom v = φ v • w :=
    algebraMap_smul (Fin E.rank → k) (φ v) w
  rw [h0] at h1
  exact smul_ne_zero hφ hw h1.symm

/-- A non-zero module over `k¹` all of whose endomorphisms are scalars is isomorphic to the
regular module. -/
theorem nonempty_iso_regular (he : ∀ j : Fin E.rank, j = e) {W : E.Carrier} (hW : ¬IsZero W)
    (hend : ∀ s : W ⟶ W, ∃ c : k, s = c • 𝟙 W) : Nonempty (W ≅ E.regular) := by
  obtain ⟨d, p, q, hpq⟩ := exists_sum_comp_eq_id he W
  choose c hc using fun i => hend (p i ≫ q i)
  have hsum : (∑ i, c i) • 𝟙 W = 𝟙 W :=
    Finset.sum_smul.trans ((Finset.sum_congr rfl fun i _ => (hc i).symm).trans hpq)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra hne
    have h0 : ∀ i, c i = 0 := fun i => by_contra fun h => hne ⟨i, h⟩
    rw [Finset.sum_eq_zero fun i _ => h0 i, zero_smul] at hsum
    exact hW ((IsZero.iff_id_eq_zero _).2 hsum.symm)
  have h1 : p i ≫ ((c i)⁻¹ • q i) = 𝟙 W := by
    rw [Linear.comp_smul, hc i, smul_smul, inv_mul_cancel₀ hi, one_smul]
  obtain ⟨c', hc'⟩ := exists_eq_smul_id_regular he (((c i)⁻¹ • q i) ≫ p i)
  have hidem : (((c i)⁻¹ • q i) ≫ p i) ≫ ((c i)⁻¹ • q i) ≫ p i = ((c i)⁻¹ • q i) ≫ p i := by
    rw [Category.assoc, ← Category.assoc (p i), h1, Category.id_comp]
  have hR : (𝟙 E.regular : E.regular ⟶ E.regular) ≠ 0 := fun h =>
    not_isZero_regular E e ((IsZero.iff_id_eq_zero _).2 h)
  have hc1 : c' = 1 := by
    rw [hc', Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at hidem
    have h2 : (c' * c' - c') • (𝟙 E.regular : E.regular ⟶ E.regular) = 0 := by
      rw [sub_smul, hidem, sub_self]
    have h3 : c' * c' - c' = 0 := (smul_eq_zero.1 h2).resolve_right hR
    have h4 : c' * (c' - 1) = 0 := by rw [mul_sub, mul_one, h3]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exfalso
      rw [h5, zero_smul] at hc'
      refine hW ((IsZero.iff_id_eq_zero _).2 ?_)
      calc 𝟙 W = (p i ≫ ((c i)⁻¹ • q i)) ≫ p i ≫ ((c i)⁻¹ • q i) := by
            rw [h1, Category.comp_id]
        _ = p i ≫ (((c i)⁻¹ • q i) ≫ p i) ≫ ((c i)⁻¹ • q i) := by
            simp only [Category.assoc]
        _ = 0 := by rw [hc', zero_comp, comp_zero]
    · exact sub_eq_zero.1 h5
  rw [hc1, one_smul] at hc'
  exact ⟨⟨p i, (c i)⁻¹ • q i, h1, hc'⟩⟩

/-- Composition with a 1-morphism on the right takes the zero 2-morphism to zero. -/
theorem zero_whiskerRight {X Y Z : KV2Vect k} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (0 : f ⟶ g) ▷ h = 0 :=
  NatTrans.ext (F := (f ≫ h).functor) (G := (g ≫ h).functor)
    (funext fun _ => h.functor.map_zero _ _)

/-- A 1-morphism out of an object with one coordinate whose value at the regular module is zero
has a zero identity 2-morphism. -/
theorem id_eq_zero_of_isZero_obj_regular (he : ∀ j : Fin E.rank, j = e) {Y : KV2Vect k}
    (G : E ⟶ Y) (h : IsZero (G.functor.obj E.regular)) : 𝟙 G = 0 :=
  hom_ext_regular he (h.eq_of_src _ _)

/-- A fully faithful 1-endomorphism of an object with one coordinate is isomorphic to the
identity 1-morphism. -/
theorem nonempty_id_iso_of_isFullyFaithful (he : ∀ j : Fin E.rank, j = e) (F : E ⟶ E)
    (hF : IsFullyFaithful F) : Nonempty (𝟙 E ≅ F) := by
  have hfull := (hF E).1
  have hfaith := (hF E).2
  -- the value at the regular module is not zero
  have hW : ¬IsZero (F.functor.obj E.regular) := fun h => by
    have h0 : (𝟙 (𝟙 E : E ⟶ E)) ▷ F = (0 : (𝟙 E : E ⟶ E) ⟶ 𝟙 E) ▷ F := by
      rw [id_whiskerRight, zero_whiskerRight]
      exact id_eq_zero_of_isZero_obj_regular he (𝟙 E ≫ F) h
    exact not_isZero_id E e ((IsZero.iff_id_eq_zero _).2
      ((postcomp E F).map_injective h0))
  -- every 2-endomorphism of `F` is a scalar
  have hscal : ∀ β : F ⟶ F, ∃ c : k, β = c • 𝟙 F := fun β => by
    obtain ⟨α, hα⟩ := (postcomp E F).map_surjective
      (show (𝟙 E ≫ F : E ⟶ E) ⟶ 𝟙 E ≫ F from β)
    obtain ⟨c, hc⟩ := exists_eq_smul_id_regular he
      (NatTrans.app (F := 𝟭 E.Carrier) (G := 𝟭 E.Carrier) α E.regular)
    have hα' : α = c • 𝟙 (𝟙 E : E ⟶ E) := hom_ext_regular he hc
    refine ⟨c, ?_⟩
    rw [← hα, hα']
    exact NatTrans.ext (F := F.functor) (G := F.functor)
      (funext fun V => (F.functor.map_smul _ _).trans (by
        show c • F.functor.map (𝟙 V) = c • 𝟙 (F.functor.obj V)
        rw [F.functor.map_id]))
  -- so the value at the regular module is the regular module
  obtain ⟨u⟩ := nonempty_iso_regular he hW fun s => by
    obtain ⟨c, hc⟩ := hscal (extend he s)
    refine ⟨c, ?_⟩
    rw [← extend_app_regular he s, hc]
    rfl
  exact ⟨{  hom := extend he (H := 𝟙 E) (H' := F) u.inv
            inv := extend he (H := F) (H' := 𝟙 E) u.hom
            hom_inv_id := hom_ext_regular he (by
              show NatTrans.app (F := 𝟭 E.Carrier) (G := F.functor)
                  (extend he (H := 𝟙 E) (H' := F) u.inv) E.regular ≫
                NatTrans.app (F := F.functor) (G := 𝟭 E.Carrier)
                  (extend he (H := F) (H' := 𝟙 E) u.hom) E.regular = _
              rw [extend_app_regular, extend_app_regular, u.inv_hom_id]
              rfl)
            inv_hom_id := hom_ext_regular he (by
              show NatTrans.app (F := F.functor) (G := 𝟭 E.Carrier)
                  (extend he (H := F) (H' := 𝟙 E) u.hom) E.regular ≫
                NatTrans.app (F := 𝟭 E.Carrier) (G := F.functor)
                  (extend he (H := 𝟙 E) (H' := F) u.inv) E.regular = _
              rw [extend_app_regular, extend_app_regular, u.hom_inv_id]
              rfl) }⟩

/-- The source of a fully faithful 1-morphism into an object with one coordinate has at most
one coordinate. -/
theorem eq_of_isFullyFaithful (he : ∀ j : Fin E.rank, j = e) {A : KV2Vect k} (F : A ⟶ E)
    (hF : IsFullyFaithful F) (i j : Fin A.rank) : i = j := by
  by_contra hij
  have hfull := (hF E).1
  have hfaith := (hF E).2
  -- the composites of `F` with the coordinate inclusions are not zero at the regular module
  have hne : ∀ l : Fin A.rank,
      ¬IsZero ((coordInclusion E e A l ≫ F).functor.obj E.regular) := fun l h => by
    have h0 : (𝟙 (coordInclusion E e A l)) ▷ F = (0 : coordInclusion E e A l ⟶ _) ▷ F := by
      rw [id_whiskerRight, zero_whiskerRight]
      exact id_eq_zero_of_isZero_obj_regular he _ h
    have h1 : IsZero (coordInclusion E e A l) :=
      (IsZero.iff_id_eq_zero _).2 ((postcomp E F).map_injective h0)
    exact not_isZero_id E e
      ((isZero_comp_left_of_add (fun η θ h => add_whiskerRight η θ h) h1
        (coordProjection E e A l)).of_iso (coordInclusionProjectionIso A he l).symm)
  obtain ⟨t, ht⟩ := exists_hom_ne_zero he (hne i) (hne j)
  obtain ⟨α, hα⟩ := (postcomp E F).map_surjective
    (extend he (H := coordInclusion E e A i ≫ F) (H' := coordInclusion E e A j ≫ F) t)
  have hα0 : α = 0 := hom_ext_regular he (hom_inclusion_eq_zero A hij _ _ _)
  rw [hα0] at hα
  apply ht
  rw [← extend_app_regular he (H := coordInclusion E e A i ≫ F)
    (H' := coordInclusion E e A j ≫ F) t, ← hα]
  exact congrArg (fun η : coordInclusion E e A i ≫ F ⟶ coordInclusion E e A j ≫ F =>
    NatTrans.app (F := (coordInclusion E e A i ≫ F).functor)
      (G := (coordInclusion E e A j ≫ F).functor) η E.regular) (zero_whiskerRight _ _ F)

/-- An object with one coordinate is a simple object of the 2-category of 2-vector spaces. -/
theorem isSimple_of_forall_eq (he : ∀ j : Fin E.rank, j = e) : IsSimple E := by
  rw [isSimple_iff_isEquivalence]
  refine ⟨not_isZeroObject E e, fun A F hF => ?_⟩
  by_cases hA : A.rank = 0
  · exact Or.inl (isZeroObject_of_rank_eq_zero A hA)
  · right
    let a : Fin A.rank := ⟨0, Nat.pos_of_ne_zero hA⟩
    have ha : ∀ j : Fin A.rank, j = a := fun j => eq_of_isFullyFaithful he F hF j a
    have hJ : IsEquivalence (coordInclusion E e A a) :=
      ⟨coordProjection E e A a, ⟨(coordInclusionProjectionIso A he a).symm⟩,
        ⟨coordInclusionProjectionIso (E := A) (e := a) E ha e⟩⟩
    have hP : IsEquivalence (coordProjection E e A a) :=
      ⟨coordInclusion E e A a, ⟨(coordInclusionProjectionIso (E := A) (e := a) E ha e).symm⟩,
        ⟨coordInclusionProjectionIso A he a⟩⟩
    obtain ⟨φ⟩ := nonempty_id_iso_of_isFullyFaithful he (coordInclusion E e A a ≫ F)
      (hJ.isFullyFaithful.comp hF)
    exact hP.of_iso ((ρ_ _).symm ≪≫ whiskerLeftIso _ φ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (coordInclusionProjectionIso (E := A) (e := a) E ha e) F ≪≫ λ_ F)

/-- The object `1` is a simple object of the 2-category of 2-vector spaces. -/
theorem isSimple_one : IsSimple (⟨1⟩ : KV2Vect k) :=
  isSimple_of_forall_eq (e := (0 : Fin 1)) fun j => Subsingleton.elim j 0

/-- The object `2` is not a simple object of the 2-category of 2-vector spaces: it is a direct
sum of two copies of the object `1`, which is not a zero object. -/
theorem not_isSimple_two : ¬IsSimple (⟨2⟩ : KV2Vect k) :=
  directSumOneOne.not_isSimple_pt (fun f _ _ η θ => whiskerLeft_add f η θ)
    (fun η θ h => add_whiskerRight η θ h) (not_isZeroObject ⟨1⟩ (0 : Fin 1))
    (not_isZero_id ⟨1⟩ (0 : Fin 1))

end Simple

end KV2Vect
