/-
The groups of a genus two splitting of a torus-knot-like exterior.
-/
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Genus two splittings and curves, read in fundamental groups

A splitting of the exterior of a knot into a compression body and a handlebody of genus two gives
surjections of the group `S` of the surface onto `ℤ² ∗ ℤ` and onto a free group of rank two, both
followed by maps to the group `G` of the exterior. An essential curve `b` of the surface comes
with two subgroups `A`, `B` that generate `S` and commute modulo `b`: the two once punctured tori,
or the torus and a dual loop. Curves off `b` are conjugate into one of the two.

If `G` is torsion free and not commutative and the lattice injects, no curve is null on both
sides and no curve null on one side misses one null on the other. A curve off a curve null in
the handlebody whose class in `G` is central and not trivial is a proper power of a primitive
element of the free group.

## Main results

* `Manifold3.SeifertIsotopy.false_of_null_both`
* `Manifold3.SeifertIsotopy.false_of_null_disjoint`
* `Manifold3.SeifertIsotopy.exists_proper_power_of_disjoint`
-/

open Monoid Subgroup
open scoped commutatorElement

namespace Manifold3.SeifertIsotopy

variable {S G : Type*} [Group S] [Group G]

/-- The two subgroups of a curve commute inside in every quotient in which the curve dies. -/
theorem mul_comm_of_commutator_le {H : Type*} [Group H] (f : S →* H) {A : Subgroup S} {b : S}
    (hA : ⁅A, A⁆ ≤ normalClosure {b}) (hb : f b = 1) :
    ∀ x ∈ A.map f, ∀ y ∈ A.map f, x * y = y * x := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hk : normalClosure {b} ≤ f.ker := normalClosure_le_normal (by simpa using hb)
  have h : f ⁅x, y⁆ = 1 := hk (hA (commutator_mem_commutator hx hy))
  rw [map_commutatorElement] at h
  exact commutatorElement_eq_one_iff_mul_comm.1 h

/-- The images in a free group of rank two of the subgroups of a null curve lie in the cyclic
groups of the elements of a basis. -/
theorem exists_basis_of_null (fF : S →* FreeGroup (Fin 2)) (hfF : Function.Surjective fF)
    {A B : Subgroup S} {b : S} (htop : A ⊔ B = ⊤) (hA : ⁅A, A⁆ ≤ normalClosure {b})
    (hB : ⁅B, B⁆ ≤ normalClosure {b}) (hb : fF b = 1) :
    ∃ φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2),
      A.map fF ≤ zpowers (φ (.of 0)) ∧ B.map fF ≤ zpowers (φ (.of 1)) := by
  obtain ⟨u, -, hu⟩ := IsFreeGroup.exists_le_zpowers_of_isMulCommutative _
    (mul_comm_of_commutator_le fF hA hb)
  obtain ⟨v, -, hv⟩ := IsFreeGroup.exists_le_zpowers_of_isMulCommutative _
    (mul_comm_of_commutator_le fF hB hb)
  let ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![u, v]
  have hψ : Function.Surjective ψ := by
    refine MonoidHom.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← Subgroup.map_top_of_surjective fF hfF, ← htop, Subgroup.map_sup]
    refine sup_le (hu.trans ?_) (hv.trans ?_)
    · exact zpowers_le.2 ⟨.of 0, by simp [ψ]⟩
    · exact zpowers_le.2 ⟨.of 1, by simp [ψ]⟩
  refine ⟨MulEquiv.ofBijective ψ ⟨FreeGroup.injective_of_surjective_endomorphism hψ, hψ⟩, ?_, ?_⟩
  · show A.map fF ≤ zpowers (ψ (.of 0))
    rwa [show ψ (.of 0) = u by simp [ψ]]
  · show B.map fF ≤ zpowers (ψ (.of 1))
    rwa [show ψ (.of 1) = v by simp [ψ]]

variable {fC : S →* CoprodI CoprodI.LatticeFactor} {fF : S →* FreeGroup (Fin 2)}
  {gC : CoprodI CoprodI.LatticeFactor →* G} {gF : FreeGroup (Fin 2) →* G}

/-- No curve is null on both sides. -/
theorem false_of_null_both (hfC : Function.Surjective fC) (hfF : Function.Surjective fF)
    (hcomm : gC.comp fC = gF.comp fF)
    (hlat : Function.Injective (gC.comp (CoprodI.of (i := true))))
    {A B : Subgroup S} {a : S} (htop : A ⊔ B = ⊤) (hA : ⁅A, A⁆ ≤ normalClosure {a})
    (hB : ⁅B, B⁆ ≤ normalClosure {a}) (haC : fC a = 1) (haF : fF a = 1) : False := by
  obtain ⟨K, hK, hnc, u, hu⟩ := CoprodI.exists_conj_le_range_lattice _ _
    (mul_comm_of_commutator_le fC hA haC) (mul_comm_of_commutator_le fC hB haC)
    (by rw [← Subgroup.map_sup, htop, Subgroup.map_top_of_surjective fC hfC])
  have hinj : Function.Injective (gC.comp K.subtype) := by
    intro x y hxy
    obtain ⟨p, hp⟩ := hu x x.2
    obtain ⟨q, hq⟩ := hu y y.2
    have : p = q := hlat (by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hxy
      simp [MonoidHom.comp_apply, hp, hq, hxy])
    subst this
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (hp.symm.trans hq)))
  obtain ⟨φ, hu', hv'⟩ := exists_basis_of_null fF hfF htop hA hB haF
  obtain ⟨z, hz⟩ : ∃ z, K.map gC ≤ zpowers z := by
    have key : ∀ (L : Subgroup S) (c : FreeGroup (Fin 2)), L.map fF ≤ zpowers c →
        (L.map fC).map gC ≤ zpowers (gF c) := fun L c h => by
      rw [Subgroup.map_map, hcomm, ← Subgroup.map_map, ← MonoidHom.map_zpowers]
      exact Subgroup.map_mono h
    rcases hK with rfl | rfl
    exacts [⟨_, key A _ hu'⟩, ⟨_, key B _ hv'⟩]
  let f : K →* zpowers z :=
    (gC.comp K.subtype).codRestrict _ fun x => hz (mem_map_of_mem _ x.2)
  have hf : Function.Injective f := fun x y h => hinj (congrArg Subtype.val h)
  obtain ⟨⟨g, hg⟩⟩ := isCyclic_of_injective f hf
  refine hnc g fun x hx => ?_
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (hg ⟨x, hx⟩)
  exact mem_zpowers_iff.2 ⟨m, by simpa using congrArg Subtype.val hm⟩

/-- A curve off the curve of a basis maps to a conjugate of a power of one of its elements. -/
theorem exists_conj_zpow {A B : Subgroup S} {φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)}
    (hu : A.map fF ≤ zpowers (φ (.of 0))) (hv : B.map fF ≤ zpowers (φ (.of 1))) {c w : S}
    (hc : w * c * w⁻¹ ∈ A ∨ w * c * w⁻¹ ∈ B) :
    ∃ (i : Fin 2) (k : ℤ), fF c = (fF w)⁻¹ * φ (.of i) ^ k * fF w := by
  rcases hc with h | h
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hu (mem_map_of_mem fF h))
    exact ⟨0, k, by rw [hk]; simp [mul_assoc]⟩
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hv (mem_map_of_mem fF h))
    exact ⟨1, k, by rw [hk]; simp [mul_assoc]⟩

/-- The exterior is generated by the images of the two elements of a basis. -/
theorem commute_all_of_apply_basis (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2))
    (hgF : Function.Surjective gF) {i : Fin 2} (hi : ∀ x, Commute (gF (φ (.of i))) x) :
    ∀ x y : G, Commute x y := by
  have hgen : ∀ x, x ∈ closure (Set.range fun j => gF (φ (.of j))) := by
    intro x
    obtain ⟨y, rfl⟩ := hgF x
    obtain ⟨y, rfl⟩ := φ.surjective y
    induction y using FreeGroup.induction_on with
    | C1 => simp
    | of j => exact subset_closure ⟨j, rfl⟩
    | inv_of j h => simpa using inv_mem h
    | mul p q hp hq => simpa using mul_mem hp hq
  have : IsMulCommutative (closure (Set.range fun j => gF (φ (.of j)))) :=
    isMulCommutative_closure (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      fin_cases i <;> fin_cases p <;> fin_cases q <;>
        first | rfl | exact (hi _).eq | exact (hi _).eq.symm)
  exact fun x y => congrArg Subtype.val
    (mul_comm' (⟨x, hgen x⟩ : closure (Set.range fun j => gF (φ (.of j)))) ⟨y, hgen y⟩)

/-- Strong irreducibility: curves null on opposite sides cross. -/
theorem false_of_null_disjoint (hfC : Function.Surjective fC) (hfF : Function.Surjective fF)
    (hgF : Function.Surjective gF) (hcomm : gC.comp fC = gF.comp fF)
    (hlat : Function.Injective (gC.comp (CoprodI.of (i := true))))
    (htf : ∀ (g : G) (n : ℤ), n ≠ 0 → g ^ n = 1 → g = 1) (hab : ∃ x y : G, ¬Commute x y)
    {A B A' B' : Subgroup S} {a b w : S} (htop' : A' ⊔ B' = ⊤)
    (hA' : ⁅A', A'⁆ ≤ normalClosure {a}) (hB' : ⁅B', B'⁆ ≤ normalClosure {a}) (haC : fC a = 1)
    (htop : A ⊔ B = ⊤) (hA : ⁅A, A⁆ ≤ normalClosure {b}) (hB : ⁅B, B⁆ ≤ normalClosure {b})
    (hbF : fF b = 1) (hab' : w * a * w⁻¹ ∈ A ∨ w * a * w⁻¹ ∈ B) : False := by
  obtain ⟨φ, hu, hv⟩ := exists_basis_of_null fF hfF htop hA hB hbF
  obtain ⟨i, k, hk⟩ := exists_conj_zpow hu hv hab'
  rcases eq_or_ne k 0 with rfl | hk0
  · exact false_of_null_both hfC hfF hcomm hlat htop' hA' hB' haC (by simpa using hk)
  have h1 : gF (fF a) = 1 := by
    rw [← MonoidHom.comp_apply, ← hcomm, MonoidHom.comp_apply, haC, map_one]
  rw [hk, map_mul, map_mul, map_inv, map_zpow] at h1
  have h2 : gF (φ (.of i)) ^ k = 1 := by
    have := congrArg (fun x => gF (fF w) * x * (gF (fF w))⁻¹) h1
    simpa [mul_assoc] using this
  obtain ⟨x, y, hxy⟩ := hab
  refine hxy (commute_all_of_apply_basis φ hgF (i := i) (fun z => ?_) x y)
  rw [htf _ k hk0 h2]
  exact Commute.one_left z

/-- A curve off a curve null in the handlebody, central and not trivial in the exterior, is a
proper power of a primitive element of the free group. -/
theorem exists_proper_power_of_disjoint (hfF : Function.Surjective fF)
    (hgF : Function.Surjective gF) (hab : ∃ x y : G, ¬Commute x y)
    {A B : Subgroup S} {b c w : S} (htop : A ⊔ B = ⊤) (hA : ⁅A, A⁆ ≤ normalClosure {b})
    (hB : ⁅B, B⁆ ≤ normalClosure {b}) (hbF : fF b = 1)
    (hcb : w * c * w⁻¹ ∈ A ∨ w * c * w⁻¹ ∈ B) (hc1 : gF (fF c) ≠ 1)
    (hcent : gF (fF c) ∈ center G) :
    ∃ (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) (i : Fin 2) (k : ℤ) (v : FreeGroup (Fin 2)),
      2 ≤ k.natAbs ∧ fF c = v⁻¹ * φ (.of i) ^ k * v := by
  obtain ⟨φ, hu, hv⟩ := exists_basis_of_null fF hfF htop hA hB hbF
  obtain ⟨i, k, hk⟩ := exists_conj_zpow hu hv hcb
  refine ⟨φ, i, k, fF w, ?_, hk⟩
  by_contra! hlt
  have h1 : gF (φ (.of i)) ^ k = gF (fF c) := by
    have e : gF (φ (.of i)) ^ k = gF (fF w) * gF (fF c) * (gF (fF w))⁻¹ := by
      rw [hk]; simp [mul_assoc]
    rw [e, (mem_center_iff.1 hcent) (gF (fF w)), mul_inv_cancel_right]
  obtain ⟨x, y, hxy⟩ := hab
  refine hxy (commute_all_of_apply_basis φ hgF (i := i) (fun z => ?_) x y)
  have hcz : Commute (gF (fF c)) z := ((mem_center_iff.1 hcent) z).symm
  have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact absurd (by simpa using h1.symm) hc1
  · rw [zpow_one] at h1
    rwa [h1]
  · rw [zpow_neg_one] at h1
    rw [← inv_inv (gF (φ (.of i))), h1]
    exact hcz.inv_left

end Manifold3.SeifertIsotopy
