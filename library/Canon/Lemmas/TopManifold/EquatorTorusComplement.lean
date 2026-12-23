/-
The complement of the product of two equators in the product of two spheres.
-/
import Canon.Lemmas.SingularHomology.CircleProductBound
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.TopManifold.SphereProductHomology

/-!
# The complement of a torus in `S² × S²`

Let `W` be the complement in `S² × S²` of the product of the equators of the two factors.  It is
connected, and its second homology is free of rank four: it has for each hemisphere `D` of a factor
the class of the spheres `{p} × S²`, or `S² × {p}`, with `p` in `D`.

## Main results

* `SingularHomology.IsCoverSquare.nonempty_prod_linearEquiv`: the homology of a union.
* `SingularHomology.SphereProduct.isPathConnected_torusCompl`
* `SingularHomology.SphereProduct.rank_torusCompl`
-/

open CategoryTheory AlgebraicTopology Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SingularHomology

/-- If two open sets meet in a set without homology in two successive degrees, the homology of their
union in the upper degree is the sum of those of the two sets. -/
theorem IsCoverSquare.nonempty_prod_linearEquiv {X : Type} [TopologicalSpace X] {R : Type}
    [CommRing R] (M : ModuleCat.{0} R) {Q A B S : Set X} (h : IsCoverSquare Q A B S) (k : ℕ)
    [Subsingleton (subspaceHomology M Q k)] [Subsingleton (subspaceHomology M Q (k + 1))] :
    Nonempty ((subspaceHomology M A (k + 1) × subspaceHomology M B (k + 1)) ≃ₗ[R]
      subspaceHomology M S (k + 1)) := by
  refine ⟨LinearEquiv.ofBijective ((subspaceHomologyIncl M h.left_subset (k + 1)).coprod
    (-subspaceHomologyIncl M h.right_subset (k + 1))) ⟨?_, fun x => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hu
    obtain ⟨z, h1, h2⟩ := (h.incl_eq_incl_iff M (k + 1) u.1 u.2).1 hu
    rw [Subsingleton.elim z 0, map_zero] at h1 h2
    exact Prod.ext h1.symm h2.symm
  · obtain ⟨u, v, huv⟩ := (h.bd_eq_zero_iff M k x).1 (Subsingleton.elim _ _)
    exact ⟨(u, v), by rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, huv]⟩

namespace SphereProduct

/-- The open hemisphere about the point `v` of the sphere. -/
def hemisphere (v : Factor) : Set Factor :=
  {x | 0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), x⟫}

theorem isOpen_hemisphere (v : Factor) : IsOpen (hemisphere v) :=
  isOpen_lt continuous_const (by fun_prop)

theorem self_mem_hemisphere (v : Factor) : v ∈ hemisphere v :=
  real_inner_self_pos.2 (ne_zero_of_mem_unit_sphere v)

/-- An open hemisphere is contractible. -/
theorem contractibleSpace_hemisphere (v : Factor) : ContractibleSpace (hemisphere v) := by
  let w : unitInterval × hemisphere v → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - (q.1 : ℝ)) • (q.2.1 : EuclideanSpace ℝ (Fin 3)) + (q.1 : ℝ) • v
  have hpos : ∀ q, 0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), w q⟫ := fun q => by
    have h1 : ⟪(v : EuclideanSpace ℝ (Fin 3)), v⟫ = 1 := by simp
    have h2 : 0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), q.2.1⟫ := q.2.2
    have h3 := q.1.2.1
    have h4 := q.1.2.2
    simp only [w, inner_add_right, inner_smul_right, h1, mul_one]
    rcases h3.eq_or_lt with h | h
    · rw [← h]
      simpa using h2
    · have := mul_nonneg (sub_nonneg.2 h4) h2.le
      linarith
  have hw : ∀ q, w q ≠ 0 := fun q h => by simpa [h] using hpos q
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨v, self_mem_hemisphere v⟩, ⟨⟨⟨fun q =>
    ⟨⟨‖w q‖⁻¹ • w q, by simp [norm_smul, hw q]⟩, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · show 0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), ‖w q‖⁻¹ • w q⟫
    rw [inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hw q))) (hpos q)
  · have hc : Continuous w := by fun_prop
    exact ((hc.norm.inv₀ fun q => norm_ne_zero_iff.2 (hw q)).smul hc).subtype_mk _ |>.subtype_mk _
  · refine Subtype.ext (Subtype.ext ?_)
    simp [w]
  · refine Subtype.ext (Subtype.ext ?_)
    simp [w]

/-- Opposite hemispheres are disjoint. -/
theorem disjoint_hemisphere (v : Factor) : Disjoint (hemisphere v) (hemisphere (-v)) :=
  disjoint_left.2 fun x (h : 0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), x⟫)
      (h' : 0 < ⟪((-v : Factor) : EuclideanSpace ℝ (Fin 3)), x⟫) => by
    rw [coe_neg_sphere, inner_neg_left] at h'
    linarith

/-- The complement of the equator with the poles `v` and `-v`. -/
def equatorCompl (v : Factor) : Set Factor :=
  hemisphere v ∪ hemisphere (-v)

theorem isOpen_equatorCompl (v : Factor) : IsOpen (equatorCompl v) :=
  (isOpen_hemisphere v).union (isOpen_hemisphere (-v))

/-- The complement in `S² × S²` of the product of the equators of the two factors. -/
def torusCompl (v : Factor) : Set (Factor × Factor) :=
  equatorCompl v ×ˢ univ ∪ univ ×ˢ equatorCompl v

theorem isOpen_torusCompl (v : Factor) : IsOpen (torusCompl v) :=
  ((isOpen_equatorCompl v).prod isOpen_univ).union (isOpen_univ.prod (isOpen_equatorCompl v))

/-- The complement of the torus is connected. -/
theorem isPathConnected_torusCompl (v : Factor) : IsPathConnected (torusCompl v) := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have hv : v ∈ equatorCompl v := Or.inl (self_mem_hemisphere v)
  have h1 : ∀ x ∈ equatorCompl v, ∀ y y', JoinedIn (torusCompl v) (x, y) (x, y') :=
    fun x hx y y' => by
      obtain ⟨γ⟩ := PathConnectedSpace.joined y y'
      exact ⟨(Path.refl x).prod γ, fun t => Or.inl ⟨hx, mem_univ _⟩⟩
  have h2 : ∀ x ∈ equatorCompl v, ∀ y y', JoinedIn (torusCompl v) (y, x) (y', x) :=
    fun x hx y y' => by
      obtain ⟨γ⟩ := PathConnectedSpace.joined y y'
      exact ⟨γ.prod (Path.refl x), fun t => Or.inr ⟨mem_univ _, hx⟩⟩
  refine ⟨(v, v), Or.inl ⟨hv, mem_univ _⟩, ?_⟩
  rintro ⟨x, y⟩ (⟨hx, -⟩ | ⟨-, hy⟩)
  · exact (h2 v hv v x).trans (h1 x hx v y)
  · exact (h1 v hv v y).trans (h2 y hy v x)

/-- The product of two complements of equators has no homology in positive degrees. -/
theorem subsingleton_homology_prod_equatorCompl (M : ModuleCat.{0} ℤ) (v : Factor) {k : ℕ}
    (hk : k ≠ 0) : Subsingleton (subspaceHomology M (equatorCompl v ×ˢ equatorCompl v) k) := by
  have hc : ∀ b : Bool, ContractibleSpace ↥(cond b (hemisphere v) (hemisphere (-v))) := by
    rintro (_ | _)
    exacts [contractibleSpace_hemisphere _, contractibleSpace_hemisphere _]
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace
    (fun b => cond b (hemisphere v) (hemisphere (-v)))
    (by rintro (_ | _) <;> exact isOpen_hemisphere _) (by
      have h := disjoint_left.1 (disjoint_hemisphere v)
      rintro (_ | _) (_ | _) x hx hx'
      exacts [rfl, (h hx' hx).elim, (h hx hx').elim, rfl])
  rw [← union_eq_iUnion] at e
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace M hk (Bool × Bool)
  exact (singularHomologyLinearEquivOfHomotopyEquiv M k ((Homeomorph.Set.prod (equatorCompl v)
    (equatorCompl v)).toHomotopyEquiv.trans (e.prodCongr e))).toEquiv.subsingleton

/-- The product of a hemisphere and a sphere has the second homology of the sphere. -/
theorem nonempty_homology_hemisphere_prod (w : Factor) :
    Nonempty (subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
      (hemisphere w ×ˢ (univ : Set Factor)) 2 ≃ₗ[ℤ] ℤ) := by
  have := contractibleSpace_hemisphere w
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (hemisphere w)
  obtain ⟨l⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  exact ⟨((singularHomologyLinearEquivOfHomotopyEquiv _ 2
    (((Homeomorph.Set.prod (hemisphere w) univ).toHomotopyEquiv.trans
      (e.prodCongr (Homeomorph.Set.univ Factor).toHomotopyEquiv)).trans
        (Homeomorph.punitProd Factor).toHomotopyEquiv)).trans l).trans ULift.moduleEquiv⟩

/-- The product of the complement of an equator and a sphere has a second homology of rank two. -/
theorem nonempty_homology_equatorCompl_prod (v : Factor) :
    Nonempty (subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
      (equatorCompl v ×ˢ (univ : Set Factor)) 2 ≃ₗ[ℤ] ℤ × ℤ) := by
  have h : IsCoverSquare (∅ : Set (Factor × Factor)) (hemisphere v ×ˢ univ)
      (hemisphere (-v) ×ˢ univ) (equatorCompl v ×ˢ univ) :=
    ⟨(isOpen_hemisphere v).prod isOpen_univ, (isOpen_hemisphere (-v)).prod isOpen_univ,
      by rw [prod_inter_prod, (disjoint_hemisphere v).inter_eq, empty_prod], by
        rw [equatorCompl, union_prod]⟩
  have := fun n => subsingleton_subspaceHomology_empty (ModuleCat.of ℤ (ULift.{0} ℤ))
    (Y := Factor × Factor) n
  obtain ⟨e⟩ := h.nonempty_prod_linearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
  obtain ⟨e₁⟩ := nonempty_homology_hemisphere_prod v
  obtain ⟨e₂⟩ := nonempty_homology_hemisphere_prod (-v)
  exact ⟨e.symm.trans (e₁.prodCongr e₂)⟩

/-- **The second homology** of the complement of the torus has rank four. -/
theorem rank_torusCompl (v : Factor) : Module.rank ℤ (integralH2 (torusCompl v)) = 4 := by
  have h : IsCoverSquare (equatorCompl v ×ˢ equatorCompl v) (equatorCompl v ×ˢ univ)
      (univ ×ˢ equatorCompl v) (torusCompl v) :=
    ⟨(isOpen_equatorCompl v).prod isOpen_univ, isOpen_univ.prod (isOpen_equatorCompl v),
      by rw [prod_inter_prod, univ_inter, inter_univ], rfl⟩
  have := subsingleton_homology_prod_equatorCompl (ModuleCat.of ℤ (ULift.{0} ℤ)) v one_ne_zero
  have := subsingleton_homology_prod_equatorCompl (ModuleCat.of ℤ (ULift.{0} ℤ)) v two_ne_zero
  obtain ⟨e⟩ := h.nonempty_prod_linearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
  obtain ⟨e₁⟩ := nonempty_homology_equatorCompl_prod v
  let s : ↥((univ : Set Factor) ×ˢ equatorCompl v) ≃ₜ ↥(equatorCompl v ×ˢ (univ : Set Factor)) :=
    (Homeomorph.prodComm Factor Factor).subtype fun p => by simp
  let e₂ := (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
    s.toHomotopyEquiv).trans e₁
  refine (e.symm.trans (e₁.prodCongr e₂)).rank_eq.trans ?_
  rw [rank_prod', rank_prod', Module.rank_self]
  norm_num

end SphereProduct

end SingularHomology
