/-
Real alternating cochains of a pair of complexes and their pullback along simplicial maps.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Alternating
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology of a pair of complexes

For complexes `L` and `K`, usually `L` a subcomplex of `K`, the cochains alternate and vanish off
`K` and on `L`.  A simplicial map pulls cocycles and coboundaries back, and contiguous maps agree
on classes.  Degrees are one less than the number of entries less one: `cohomology K L n` is the
cohomology in degree `n + 1`.

## Main definitions and results

* `SimplicialCochain.cocycles`, `SimplicialCochain.coboundaries`,
  `SimplicialCochain.cohomology`.
* `SimplicialCochain.pullback`, `SimplicialCochain.IsPairMap.map`: the induced maps.
* `SimplicialCochain.IsPairMap.map_eq_of_contiguous`: contiguous maps induce equal maps.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [AddCommGroup F]
  [Module ℝ F] [DecidableEq F] {K L : SimplicialComplex ℝ E} {K' L' : SimplicialComplex ℝ F}
  {n : ℕ}

/-- Being a listing of a face does not depend on the order. -/
theorem isOrderedFace_comp_perm (v : Fin (n + 1) → E) (π : Equiv.Perm (Fin (n + 1))) :
    K.IsOrderedFace (v ∘ π) ↔ K.IsOrderedFace v := by
  rw [IsOrderedFace, IsOrderedFace, π.injective_comp,
    ← image_image, image_univ_of_surjective π.surjective]

variable (K L) in
/-- The alternating cochains that vanish off `K` and on `L`. -/
def cochains (n : ℕ) : Submodule ℝ ((Fin (n + 1) → E) → ℝ) where
  carrier := {φ | IsAlternating φ ∧ (∀ v, ¬K.IsOrderedFace v → φ v = 0) ∧
    ∀ v, L.IsOrderedFace v → φ v = 0}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨a, b, c⟩ ⟨a', b', c'⟩
    exact ⟨fun v π => by simp [a v π, a' v π, mul_add], fun v h => by simp [b v h, b' v h],
      fun v h => by simp [c v h, c' v h]⟩
  smul_mem' := by
    rintro r φ ⟨a, b, c⟩
    exact ⟨fun v π => by simp [a v π, mul_left_comm], fun v h => by simp [b v h],
      fun v h => by simp [c v h]⟩

variable (K L) in
/-- The cochains with coboundary zero on the faces of `K`. -/
def cocycles (n : ℕ) : Submodule ℝ ((Fin (n + 1) → E) → ℝ) where
  carrier := {φ | φ ∈ cochains K L n ∧ ∀ u, K.IsOrderedFace u → coboundary E n φ u = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, fun u hu => by simp [h.2 u hu, h'.2 u hu]⟩
  smul_mem' := fun r _ h => ⟨Submodule.smul_mem _ r h.1, fun u hu => by simp [h.2 u hu]⟩

variable (K L) in
/-- The functions that agree on the faces of `K` with the coboundary of a cochain. -/
def coboundaries (n : ℕ) : Submodule ℝ ((Fin (n + 2) → E) → ℝ) where
  carrier := {φ | ∃ ψ ∈ cochains K L n, ∀ v, K.IsOrderedFace v → φ v = coboundary E n ψ v}
  zero_mem' := ⟨0, zero_mem _, fun _ _ => by simp⟩
  add_mem' := fun ⟨ψ, h, e⟩ ⟨ψ', h', e'⟩ =>
    ⟨ψ + ψ', add_mem h h', fun v hv => by simp [e v hv, e' v hv]⟩
  smul_mem' := fun r _ ⟨ψ, h, e⟩ =>
    ⟨r • ψ, Submodule.smul_mem _ r h, fun v hv => by simp [e v hv]⟩

variable (K L) in
/-- The cohomology of the pair in degree `n + 1`. -/
abbrev cohomology (n : ℕ) : Type _ :=
  cocycles K L (n + 1) ⧸ (coboundaries K L n).comap (cocycles K L (n + 1)).subtype

/-- Two cocycles have one class when their difference is a coboundary. -/
theorem mk_eq_mk {φ ψ : cocycles K L (n + 1)} :
    (Submodule.Quotient.mk φ : cohomology K L n) = Submodule.Quotient.mk ψ ↔
      (φ : (Fin (n + 2) → E) → ℝ) - ψ ∈ coboundaries K L n :=
  Submodule.Quotient.eq _

variable (K L K' L') in
/-- The map `f` is simplicial from the pair `K, L` to the pair `K', L'`. -/
def IsPairMap (f : E → F) : Prop :=
  (∀ a ∈ K.faces, a.image f ∈ K'.faces) ∧ ∀ a ∈ L.faces, a.image f ∈ L'.faces

variable (K) in
open Classical in
/-- The pullback along `f` of a function of tuples to the faces of `K`. -/
def pullback (f : E → F) (n : ℕ) :
    ((Fin (n + 1) → F) → ℝ) →ₗ[ℝ] ((Fin (n + 1) → E) → ℝ) where
  toFun φ v := if K.IsOrderedFace v then φ (f ∘ v) else 0
  map_add' φ ψ := by ext v; by_cases h : K.IsOrderedFace v <;> simp [h]
  map_smul' r φ := by ext v; by_cases h : K.IsOrderedFace v <;> simp [h]

omit [AddCommGroup F] [Module ℝ F] [DecidableEq F] in
theorem pullback_apply {f : E → F} {φ : (Fin (n + 1) → F) → ℝ} {v : Fin (n + 1) → E}
    (hv : K.IsOrderedFace v) : pullback K f n φ v = φ (f ∘ v) :=
  if_pos hv

omit [AddCommGroup F] [Module ℝ F] [DecidableEq F] in
theorem pullback_of_not {f : E → F} {φ : (Fin (n + 1) → F) → ℝ} {v : Fin (n + 1) → E}
    (hv : ¬K.IsOrderedFace v) : pullback K f n φ v = 0 :=
  if_neg hv

omit [AddCommGroup F] [Module ℝ F] [DecidableEq F] in
/-- The pullback of an alternating function alternates. -/
theorem isAlternating_pullback {φ : (Fin (n + 1) → F) → ℝ} (hφ : IsAlternating φ) (f : E → F) :
    IsAlternating (pullback K f n φ) := by
  classical
  exact (hφ.comp f).indicator isOrderedFace_comp_perm

/-- An injective part of a listing of a face lists a face. -/
theorem isOrderedFace_comp {v : Fin (n + 1) → E} (hv : K.IsOrderedFace v) {m : ℕ}
    {e : Fin (m + 1) → Fin (n + 1)} (he : Function.Injective e) : K.IsOrderedFace (v ∘ e) :=
  ⟨hv.1.comp he, K.down_closed hv.2 (by
    rw [← image_image]
    exact image_subset_image (subset_univ _)) (univ_nonempty.image _)⟩

/-- The image of a listing of a face lists a face when it has no repetition. -/
theorem isOrderedFace_map {f : E → F} (hf : ∀ a ∈ K.faces, a.image f ∈ K'.faces)
    {v : Fin (n + 1) → E} (hv : K.IsOrderedFace v) (hinj : Function.Injective (f ∘ v)) :
    K'.IsOrderedFace (f ∘ v) :=
  ⟨hinj, by simpa [image_image] using hf _ hv.2⟩

/-- An alternating function that vanishes on the faces of a complex vanishes on their images. -/
theorem apply_map_eq_zero {f : E → F} (hf : ∀ a ∈ K.faces, a.image f ∈ K'.faces)
    {φ : (Fin (n + 1) → F) → ℝ} (hφ : IsAlternating φ)
    (h0 : ∀ w, K'.IsOrderedFace w → φ w = 0) {v : Fin (n + 1) → E} (hv : K.IsOrderedFace v) :
    φ (f ∘ v) = 0 := by
  by_cases hinj : Function.Injective (f ∘ v)
  · exact h0 _ (isOrderedFace_map hf hv hinj)
  · exact hφ.eq_zero hinj

namespace IsPairMap

variable {f g : E → F}

/-- Simplicial maps of pairs pull cochains back to cochains. -/
theorem pullback_mem_cochains (hf : IsPairMap K L K' L' f) {φ : (Fin (n + 1) → F) → ℝ}
    (hφ : φ ∈ cochains K' L' n) : pullback K f n φ ∈ cochains K L n :=
  ⟨isAlternating_pullback hφ.1 f, fun _ h => pullback_of_not h, fun v hv => by
    by_cases h : K.IsOrderedFace v
    · rw [pullback_apply h]
      exact apply_map_eq_zero hf.2 hφ.1 hφ.2.2 hv
    · exact pullback_of_not h⟩

omit [AddCommGroup F] [Module ℝ F] [DecidableEq F] in
/-- Pullback commutes with the coboundary on the faces. -/
theorem coboundary_pullback (φ : (Fin (n + 1) → F) → ℝ) {u : Fin (n + 2) → E}
    (hu : K.IsOrderedFace u) :
    coboundary E n (pullback K f n φ) u = coboundary F n φ (f ∘ u) := by
  simp only [coboundary_apply,
    pullback_apply (isOrderedFace_comp hu Fin.succAbove_right_injective), Function.comp_assoc]

/-- Simplicial maps of pairs pull cocycles back to cocycles. -/
theorem pullback_mem_cocycles (hf : IsPairMap K L K' L' f) {φ : (Fin (n + 1) → F) → ℝ}
    (hφ : φ ∈ cocycles K' L' n) : pullback K f n φ ∈ cocycles K L n :=
  ⟨hf.pullback_mem_cochains hφ.1, fun u hu => by
    rw [coboundary_pullback φ hu]
    exact apply_map_eq_zero hf.1 hφ.1.1.coboundary hφ.2 hu⟩

/-- Simplicial maps of pairs pull coboundaries of alternating functions back to coboundaries. -/
theorem pullback_mem_coboundaries (hf : IsPairMap K L K' L' f) {φ : (Fin (n + 2) → F) → ℝ}
    (ha : IsAlternating φ) (hφ : φ ∈ coboundaries K' L' n) :
    pullback K f (n + 1) φ ∈ coboundaries K L n := by
  obtain ⟨ψ, hψ, e⟩ := hφ
  refine ⟨pullback K f n ψ, hf.pullback_mem_cochains hψ, fun v hv => ?_⟩
  rw [pullback_apply hv, coboundary_pullback ψ hv]
  by_cases hinj : Function.Injective (f ∘ v)
  · exact e _ (isOrderedFace_map hf.1 hv hinj)
  · rw [ha.eq_zero hinj, hψ.1.coboundary.eq_zero hinj]

/-- The map induced on cohomology. -/
def map (hf : IsPairMap K L K' L' f) (n : ℕ) : cohomology K' L' n →ₗ[ℝ] cohomology K L n :=
  Submodule.mapQ _ _ ((pullback K f (n + 1)).restrict fun _ h => hf.pullback_mem_cocycles h)
    fun φ h => hf.pullback_mem_coboundaries φ.2.1.1 h

theorem map_mk (hf : IsPairMap K L K' L' f) (φ : cocycles K' L' (n + 1)) :
    hf.map n (Submodule.Quotient.mk φ) = Submodule.Quotient.mk
      ⟨pullback K f (n + 1) φ, hf.pullback_mem_cocycles φ.2⟩ :=
  rfl

omit [DecidableEq E] in
/-- Composites of maps of pairs. -/
theorem comp {G : Type*} [AddCommGroup G] [Module ℝ G] [DecidableEq G]
    {K'' L'' : SimplicialComplex ℝ G} {h : F → G} (hh : IsPairMap K' L' K'' L'' h)
    (hf : IsPairMap K L K' L' f) : IsPairMap K L K'' L'' (h ∘ f) :=
  ⟨fun a ha => by simpa [image_image] using hh.1 _ (hf.1 a ha),
    fun a ha => by simpa [image_image] using hh.2 _ (hf.2 a ha)⟩

/-- The induced maps compose. -/
theorem map_comp {G : Type*} [AddCommGroup G] [Module ℝ G] [DecidableEq G]
    {K'' L'' : SimplicialComplex ℝ G} {h : F → G} (hh : IsPairMap K' L' K'' L'' h)
    (hf : IsPairMap K L K' L' f) : (hh.comp hf).map n = (hf.map n).comp (hh.map n) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ => congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun v => ?_)))
  by_cases hv : K.IsOrderedFace v
  · show pullback K (h ∘ f) _ φ.1 v = pullback K f _ (pullback K' h _ φ.1) v
    rw [pullback_apply hv, pullback_apply hv]
    by_cases hi : Function.Injective (f ∘ v)
    · rw [pullback_apply (isOrderedFace_map hf.1 hv hi), Function.comp_assoc]
    · rw [pullback_of_not fun h' => hi h'.1, φ.2.1.1.eq_zero]
      exact fun h' => hi (Function.Injective.of_comp (f := h) h')
  · show pullback K _ _ _ v = pullback K _ _ _ v
    rw [pullback_of_not hv, pullback_of_not hv]

variable (K L) in
/-- The identity is a map of pairs and induces the identity. -/
theorem id_map : ∃ h : IsPairMap K L K L (id : E → E),
    h.map n = (LinearMap.id : cohomology K L n →ₗ[ℝ] cohomology K L n) := by
  refine ⟨⟨fun a ha => by simpa using ha, fun a ha => by simpa using ha⟩,
    Submodule.linearMap_qext _ (LinearMap.ext fun φ => congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun v => ?_)))⟩
  by_cases hv : K.IsOrderedFace v
  · exact pullback_apply hv
  · exact (pullback_of_not hv).trans (φ.2.1.2.1 v hv).symm

/-- Maps that differ at one vertex and are contiguous induce the same map. -/
theorem map_eq_of_eq_off (hf : IsPairMap K L K' L' f) (hg : IsPairMap K L K' L' g) {x : E}
    (hx : ∀ y, y ≠ x → f y = g y) (hK : ∀ a ∈ K.faces, a.image f ∪ a.image g ∈ K'.faces)
    (hL : ∀ a ∈ L.faces, a.image f ∪ a.image g ∈ L'.faces) : hf.map n = hg.map n := by
  classical
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ => ?_)
  show hf.map n (Submodule.Quotient.mk φ) = hg.map n (Submodule.Quotient.mk φ)
  rw [map_mk, map_mk, eq_comm, mk_eq_mk]
  let ψ : (Fin (n + 1) → E) → ℝ := fun y =>
    if K.IsOrderedFace y ∧ ∃ i, y i = x then φ.1 (Fin.cons (f x) (g ∘ y)) else 0
  have hψa : IsAlternating ψ := ((φ.2.1.1.cons (f x)).comp g).indicator fun y π => by
    rw [isOrderedFace_comp_perm]
    exact and_congr_right' ⟨fun ⟨i, h⟩ => ⟨π i, h⟩,
      fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩
  refine ⟨ψ, ⟨hψa, fun y hy => if_neg fun h => hy h.1, fun y hy => ?_⟩, fun v hv => ?_⟩
  · by_cases h : K.IsOrderedFace y ∧ ∃ i, y i = x
    · rw [show ψ y = φ.1 (Fin.cons (f x) (g ∘ y)) from if_pos h]
      obtain ⟨-, i, hi⟩ := h
      by_cases hinj : Function.Injective (Fin.cons (f x) (g ∘ y) : Fin (n + 2) → F)
      · refine φ.2.1.2.2 _ ⟨hinj, L'.down_closed (hL _ hy.2) ?_ (univ_nonempty.image _)⟩
        intro z hz
        obtain ⟨j, -, rfl⟩ := mem_image.1 hz
        refine Fin.cases (mem_union_left _ (mem_image.2 ⟨y i, by simp, by simp [hi]⟩))
          (fun k => mem_union_right _ (mem_image.2 ⟨y k, by simp, by simp⟩)) j
      · exact φ.2.1.1.eq_zero hinj
    · exact if_neg h
  · show pullback K g _ φ.1 v - pullback K f _ φ.1 v = _
    rw [pullback_apply hv, pullback_apply hv]
    by_cases hxv : ∃ p, v p = x
    · obtain ⟨p, hp⟩ := hxv
      have hz : coboundary F (n + 1) φ.1 (Fin.cons (f x) (g ∘ v)) = 0 := by
        by_cases hinj : Function.Injective (Fin.cons (f x) (g ∘ v) : Fin (n + 3) → F)
        · refine φ.2.2 _ ⟨hinj, K'.down_closed (hK _ hv.2) ?_ (univ_nonempty.image _)⟩
          intro z hz
          obtain ⟨j, -, rfl⟩ := mem_image.1 hz
          refine Fin.cases (mem_union_left _ (mem_image.2 ⟨v p, by simp, by simp [hp]⟩))
            (fun k => mem_union_right _ (mem_image.2 ⟨v k, by simp, by simp⟩)) j
        · exact φ.2.1.1.coboundary.eq_zero hinj
      rw [coboundary_cons, sub_eq_zero, coboundary_apply] at hz
      have hfv : f ∘ v = Function.update (g ∘ v) p (f x) := funext fun i => by
        rcases eq_or_ne i p with rfl | h
        · simp [hp]
        · simp [h, hx _ fun e => h (hv.1 (e.trans hp.symm))]
      rw [hfv, ← φ.2.1.1.apply_cons_succAbove, hz, coboundary_apply,
        ← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ (mem_univ p), add_sub_cancel_left]
      have h0 : ψ (v ∘ p.succAbove) = 0 := if_neg fun ⟨_, i, hi⟩ =>
        Fin.succAbove_ne p i (hv.1 (hi.trans hp.symm))
      rw [h0, mul_zero, zero_add]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase hi).symm
      rw [show ψ (v ∘ i.succAbove) = φ.1 (Fin.cons (f x) (g ∘ (v ∘ i.succAbove))) from
        if_pos ⟨isOrderedFace_comp hv Fin.succAbove_right_injective, k, by simp [hk, hp]⟩]
      rfl
    · push Not at hxv
      rw [show f ∘ v = g ∘ v from funext fun i => hx _ (hxv i), sub_self, coboundary_apply]
      refine (sum_eq_zero fun i _ => ?_).symm
      rw [show ψ (v ∘ i.succAbove) = 0 from if_neg fun ⟨_, j, hj⟩ => hxv _ hj, mul_zero]

/-- Contiguous maps of pairs induce the same map. -/
theorem map_eq_of_contiguous (hV : K.vertices.Finite) (hf : IsPairMap K L K' L' f)
    (hg : IsPairMap K L K' L' g)
    (hK : ∀ a ∈ K.faces, a.image f ∪ a.image g ∈ K'.faces)
    (hL : ∀ a ∈ L.faces, a.image f ∪ a.image g ∈ L'.faces) : hf.map n = hg.map n := by
  classical
  have hmem : ∀ (S : Finset E) (a : Finset E), a.image (S.piecewise g f) ⊆
      a.image f ∪ a.image g := fun S a => image_subset_iff.2 fun y hy => by
    by_cases h : y ∈ S
    · simp [h, mem_image_of_mem g hy]
    · simp [h, mem_image_of_mem f hy]
  have hS : ∀ S : Finset E, IsPairMap K L K' L' (S.piecewise g f) := fun S =>
    ⟨fun a ha => K'.down_closed (hK a ha) (hmem S a) ((K.nonempty_of_mem_faces ha).image _),
      fun a ha => L'.down_closed (hL a ha) (hmem S a) ((L.nonempty_of_mem_faces ha).image _)⟩
  have key : ∀ S : Finset E, (hS S).map n = hf.map n := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      congr 1
    | @insert x S _ ih =>
      refine ((hS _).map_eq_of_eq_off (hS S) (x := x) (fun y hy => ?_) (fun a ha => ?_)
        fun a ha => ?_).trans ih
      · by_cases h : y ∈ S <;> simp [h, hy]
      · exact K'.down_closed (hK a ha) (union_subset (hmem _ a) (hmem _ a))
          ((K.nonempty_of_mem_faces ha).image _ |>.mono subset_union_left)
      · exact L'.down_closed (hL a ha) (union_subset (hmem _ a) (hmem _ a))
          ((L.nonempty_of_mem_faces ha).image _ |>.mono subset_union_left)
  rw [← key hV.toFinset]
  have e : ∀ {m : ℕ} (v : Fin (m + 1) → E), K.IsOrderedFace v →
      hV.toFinset.piecewise g f ∘ v = g ∘ v := fun v hv => funext fun i => by
    have : v i ∈ hV.toFinset := hV.mem_toFinset.2
      (K.down_closed hv.2 (by simp) (singleton_nonempty _))
    simp [this]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ => congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun v => ?_)))
  by_cases hv : K.IsOrderedFace v
  · show pullback K _ _ φ.1 v = pullback K _ _ φ.1 v
    rw [pullback_apply hv, pullback_apply hv, e v hv]
  · show pullback K _ _ _ v = pullback K _ _ _ v
    rw [pullback_of_not hv, pullback_of_not hv]

end IsPairMap

end SimplicialCochain
