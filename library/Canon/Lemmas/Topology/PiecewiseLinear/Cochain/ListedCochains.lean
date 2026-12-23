/-
Alternating cochains with given values on the simplices of a triangulation.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Relative
import Canon.Lemmas.Triangulation.RelativeSimplicialCohomology

/-!
# Alternating cochains on a triangulation

Let `T` be a triangulation whose vertices are placed at points `Φ v`, so that they span the
simplices of a complex `K`.  An alternating function of tuples of points that vanishes off `K` is
given by its values on the increasing listings of the simplices.  So singular cochains restrict to
such functions, and this commutes with the coboundary.

## Main definitions

* `SimplicialCochain.listed`: the alternating function with given values.
* `SimplicialCochain.ofSingular`: the restriction of singular cochains.
* `SimplicialCochain.faceValue`: the value of a function on the chains on a set `F` of faces.
-/

open Geometry SimplicialComplex Equiv AlgebraicTopology
open Gauge.IsReidemeisterTorsion (Face)

noncomputable section

namespace SimplicialCochain

variable {E : Type*} {X : Type} [TopologicalSpace X] {T : TriangulationB X}
  (Φ : Fin T.numVertices ↪ E) {n : ℕ}

/-- The points of a simplex and of one of its reorderings determine the simplex and the order. -/
theorem eq_of_comp_vertex_eq {s t : T.Simplex n} {π : Perm (Fin (n + 1))}
    (h : Φ ∘ t.vertex = (Φ ∘ s.vertex) ∘ π) : t = s ∧ π = 1 := by
  have h' : ∀ i, t.vertex i = s.vertex (π i) := fun i => Φ.injective (congrFun h i)
  have e : t = s := Subtype.ext (Finset.coe_injective (by
    rw [← Finset.range_orderEmbOfFin t.1 t.2.2, ← Finset.range_orderEmbOfFin s.1 s.2.2]
    exact (congrArg Set.range (funext h')).trans (π.surjective.range_comp _)))
  subst e
  exact ⟨rfl, Equiv.ext fun i => (t.vertex.injective (h' i)).symm⟩

/-- A function on the simplices of a triangulation whose vertices are placed at points, as an
alternating function of tuples of points. -/
def listed (n : ℕ) : (T.Simplex n → ℝ) →ₗ[ℝ] ((Fin (n + 1) → E) → ℝ) :=
  LinearMap.pi fun v => ∑ π : Perm (Fin (n + 1)), ((Perm.sign π : ℤ) : ℝ) •
    LinearMap.proj (v ∘ π) ∘ₗ
      Function.ExtendByZero.linearMap ℝ (fun s : T.Simplex n => Φ ∘ s.vertex)

/-- The function as a sum over the reorderings. -/
theorem listed_apply (f : T.Simplex n → ℝ) (v : Fin (n + 1) → E) :
    listed Φ n f v = ∑ π : Perm (Fin (n + 1)), ((Perm.sign π : ℤ) : ℝ) *
      Function.extend (fun s : T.Simplex n => Φ ∘ s.vertex) f 0 (v ∘ π) := by
  simp [listed]

/-- The function alternates. -/
theorem isAlternating_listed (f : T.Simplex n → ℝ) : IsAlternating (listed Φ n f) := fun v σ => by
  rw [listed_apply, listed_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, Function.comp_assoc, Perm.coe_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [e]

/-- The function has the given values on the vertices of the simplices. -/
theorem listed_vertex (f : T.Simplex n → ℝ) (s : T.Simplex n) :
    listed Φ n f (Φ ∘ s.vertex) = f s := by
  rw [listed_apply]
  refine (Finset.sum_eq_single 1 (fun π _ hπ => mul_eq_zero_of_right _ ?_) (by simp)).trans ?_
  · exact Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => hπ (eq_of_comp_vertex_eq Φ ht).2
  · rw [Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    exact Function.Injective.extend_apply
      (fun s t h => (eq_of_comp_vertex_eq (π := 1) Φ h).1) _ _ s

variable [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K L : SimplicialComplex ℝ E}
  {Φ} (hΦ : ∀ s, s ∈ T.faces ↔ s.map Φ ∈ K.faces)

omit [AddCommGroup E] [Module ℝ E] in
/-- The points of a simplex. -/
theorem image_vertex (s : T.Simplex n) :
    Finset.univ.image (Φ ∘ s.vertex) = s.1.map Φ := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
    Finset.coe_map]
  exact congrArg _ (Finset.range_orderEmbOfFin s.1 s.2.2)

include hΦ in
/-- The simplices of the triangulation are listed. -/
theorem isOrderedFace_vertex (s : T.Simplex n) : K.IsOrderedFace (Φ ∘ s.vertex) :=
  ⟨Φ.injective.comp s.vertex.injective, by rw [image_vertex]; exact (hΦ _).1 s.2.1⟩

include hΦ in
/-- Every listing of a simplex of the complex is a reordering of the vertices of a simplex of the
triangulation. -/
theorem exists_comp_vertex_eq (hV : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ Set.range Φ)
    {v : Fin (n + 1) → E} (hv : K.IsOrderedFace v) :
    ∃ (s : T.Simplex n) (π : Perm (Fin (n + 1))), (Φ ∘ s.vertex) ∘ π = v := by
  choose g hg using fun i => hV _ hv.2 (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  obtain rfl : Φ ∘ g = v := funext hg
  have hgi : Function.Injective g := fun i j h => hv.1 (congrArg Φ h)
  have hm : (Finset.univ.map ⟨g, hgi⟩).map Φ ∈ K.faces := by
    rw [Finset.map_map, Finset.map_eq_image]
    exact hv.2
  let s : T.Simplex n := ⟨Finset.univ.map ⟨g, hgi⟩, (hΦ _).2 hm, by simp⟩
  have hs (i : Fin (n + 1)) : ∃ j, s.vertex j = g i := by
    have : g i ∈ Set.range s.vertex :=
      (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ Finset.mem_coe.2
        (Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)
    exact this
  choose p hp using hs
  have hpi : Function.Injective p := fun i j h => hgi (by rw [← hp, ← hp, h])
  exact ⟨s, Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpi),
    funext fun i => congrArg Φ (hp i)⟩

include hΦ in
/-- The function vanishes on the tuples that do not list a simplex. -/
theorem listed_of_not (f : T.Simplex n → ℝ) {v : Fin (n + 1) → E} (hv : ¬ K.IsOrderedFace v) :
    listed Φ n f v = 0 := by
  rw [listed_apply]
  refine Finset.sum_eq_zero fun π _ => mul_eq_zero_of_right _ ?_
  exact Function.extend_apply' _ _ _ fun ⟨s, hs⟩ =>
    hv ((isOrderedFace_comp_perm v π).1 (hs ▸ isOrderedFace_vertex hΦ s))

variable (hV : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ Set.range Φ)

include hΦ hV in
/-- Alternating functions that vanish off the complex agree when they do on the simplices. -/
theorem ext_vertex {a b : (Fin (n + 1) → E) → ℝ} (ha : IsAlternating a) (hb : IsAlternating b)
    (h : ∀ s : T.Simplex n, a (Φ ∘ s.vertex) = b (Φ ∘ s.vertex)) {v : Fin (n + 1) → E}
    (hv : K.IsOrderedFace v) : a v = b v := by
  obtain ⟨s, π, rfl⟩ := exists_comp_vertex_eq hΦ hV hv
  rw [ha, hb, h]

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The coboundary on the vertices of a simplex. -/
theorem coboundary_vertex (a : (Fin (n + 1) → E) → ℝ) (s : T.Simplex (n + 1)) :
    coboundary E n a (Φ ∘ s.vertex) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * a (Φ ∘ (s.face i).vertex) := by
  rw [coboundary_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℝ) ^ (i : ℕ) * a ·) (funext fun j => ?_)
  exact congrArg Φ (s.face_vertex i j).symm

variable {F : Finset (Finset (Fin T.numVertices))}
  (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)
  (hL : ∀ s ∈ T.faces, s ∈ F ↔ s.map Φ ∉ L.faces)

variable (Φ) in
omit [DecidableEq E] in
/-- The value of a cochain on the chains on the faces in `F`. -/
def faceValue (n : ℕ) (a : (Fin (n + 1) → E) → ℝ) : (Face F n →₀ ℤ) →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun s => a (Φ ∘ (T.faceSimplex hF n s).vertex)

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The value on a face. -/
theorem faceValue_single (a : (Fin (n + 1) → E) → ℝ) (s : Face F n) :
    faceValue Φ hF n a (Finsupp.single s 1) = a (Φ ∘ (T.faceSimplex hF n s).vertex) := by
  rw [faceValue, Finsupp.linearCombination_single, one_smul]

include hL in
/-- The value on a boundary is that of the coboundary. -/
theorem faceValue_faceBoundary {a : (Fin (n + 1) → E) → ℝ}
    (ha : ∀ v, L.IsOrderedFace v → a v = 0) (x : Face F (n + 1) →₀ ℤ) :
    faceValue Φ hF n a (T.faceBoundary hF n x) = faceValue Φ hF (n + 1) (coboundary E n a) x := by
  have key (t : T.Simplex n) : faceValue Φ hF n a (T.toFaces hF n (Finsupp.single t 1)) =
      a (Φ ∘ t.vertex) := by
    by_cases h : t.1 ∈ F
    · obtain ⟨s, rfl⟩ : ∃ s, T.faceSimplex hF n s = t := ⟨⟨t.1, h, t.2.2⟩, rfl⟩
      refine Eq.trans (congrArg _ ?_) (faceValue_single hF a s)
      exact Finsupp.comapDomain_single _ _ _ _
    · have h0 : T.toFaces hF n (Finsupp.single t 1) = 0 := Finsupp.ext fun s =>
        Finsupp.single_eq_of_ne fun e => h (show t.1 ∈ F from e ▸ s.2.1)
      rw [h0, map_zero, ha _ ⟨Φ.injective.comp t.vertex.injective, ?_⟩]
      rw [image_vertex]
      exact not_not.1 (mt (hL _ t.2.1).2 h)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, faceValue_single,
      coboundary_vertex, TriangulationB.faceBoundary, LinearMap.comp_apply, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, TriangulationB.simplicialBoundary,
      Finsupp.linearCombination_single, one_smul, map_sum, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, map_zsmul, key, zsmul_eq_mul]
    push_cast
    rfl

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The value of a relative cochain on a chain, by the simplices that do not lie in the subset. -/
theorem linearCombination_toOutside {S : Set X} {φ : singularCochain X ℝ n}
    (hφ : φ ∈ relativeCochains ℝ X ℝ S n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ (fun σ : OutsideSimplex S n => φ σ) (toOutside S n c) =
      Finsupp.linearCombination ℤ φ c := by
  have h : toOutside S n (c - Finsupp.mapDomain Subtype.val (toOutside S n c)) = 0 := by
    rw [map_sub, toOutside, Finsupp.leftInverse_lcomapDomain_mapDomain _ Subtype.val_injective,
      sub_self]
  have h' := linearCombination_eq_zero_of_mem_relativeCochains hφ ((toOutside_eq_zero_iff S).1 h)
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain] at h'
  exact h'.symm

variable (Φ) in
omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The restriction of singular cochains to the simplices, as alternating functions of tuples of
points. -/
def ofSingular (n : ℕ) : singularCochain X ℝ n →ₗ[ℝ] ((Fin (n + 1) → E) → ℝ) :=
  listed Φ n ∘ₗ LinearMap.funLeft ℝ ℝ fun s : T.Simplex n => s.toSSet

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The restriction alternates. -/
theorem isAlternating_ofSingular (φ : singularCochain X ℝ n) : IsAlternating (ofSingular Φ n φ) :=
  isAlternating_listed Φ _

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The restriction has on the vertices of a simplex the value of the cochain on the simplex. -/
theorem ofSingular_vertex (φ : singularCochain X ℝ n) (s : T.Simplex n) :
    ofSingular Φ n φ (Φ ∘ s.vertex) = φ s.toSSet :=
  listed_vertex Φ _ s

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- Restriction commutes with the coboundary on the simplices. -/
theorem coboundary_ofSingular (φ : singularCochain X ℝ n) (s : T.Simplex (n + 1)) :
    coboundary E n (ofSingular Φ n φ) (Φ ∘ s.vertex) = singularCoboundary ℝ X ℝ n φ s.toSSet := by
  rw [coboundary_vertex]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofSingular_vertex, TriangulationB.Simplex.toSSet_δ, zsmul_eq_mul]
  push_cast
  rfl

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- A face as a singular simplex. -/
theorem faceToOutside_single (s : Face F n) :
    T.faceToOutside hF n (Finsupp.single s 1) =
      toOutside (T.outsideUnion F) n (Finsupp.single (T.faceSimplex hF n s).toSSet 1) := by
  simp only [TriangulationB.faceToOutside, TriangulationB.toSingularChain, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end SimplicialCochain
