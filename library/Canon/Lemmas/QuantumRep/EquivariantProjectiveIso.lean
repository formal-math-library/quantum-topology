/-
Equivariant isomorphisms of projective spaces in terms of one automorphism for each group element.
-/
import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.QuantumRep.SUn.WittenReshetikhinTuraev

/-!
# Equivariant isomorphisms of projective spaces by representatives

Automorphisms of one class in `PGL(V)` act alike on the lines of `V`.  So an isomorphism of
projective spaces is equivariant as soon as it intertwines one automorphism in the class of each
group element.

When the homogeneous coordinates of `P` come from a bijection of `P` with the projectivisation
`ℙ W`, an equivariant isomorphism is the projectivisation of a linear isomorphism `V ≃ W` that
carries the projective representation on `V` to the action on `ℙ W`.

## Main results

* `QuantumRep.SUn.isEquivariantProjectiveIso_iff`
* `QuantumRep.SUn.isEquivariantProjectiveIso_iff_exists_map`
-/

open scoped LinearAlgebra.Projectivization

namespace QuantumRep.SUn

variable {K V W P G : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Group G]

/-- Automorphisms of one class in `PGL(V)` act alike on the lines of `V`. -/
theorem smul_eq_smul_of_mk_eq_mk {A B : V ≃ₗ[K] V}
    (h : (QuotientGroup.mk A : LinearEquiv.ProjGenLinGroup K V) = QuotientGroup.mk B) (x : ℙ K V) :
    A • x = B • x := by
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 h
  induction x using Projectivization.ind with | h v hv => ?_
  exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, (hc v).symm⟩).symm

/-- One automorphism in the class of each group element decides whether `e` is equivariant. -/
theorem isEquivariantProjectiveIso_iff {coord : P → W → Prop}
    {a : G →* LinearEquiv.ProjGenLinGroup K V} {ρ : G →* Equiv.Perm P} {e : ℙ K V ≃ P} :
    IsEquivariantProjectiveIso coord a ρ e ↔
      (∃ L : V ≃ₗ[K] W, ∀ (v : V) (hv : v ≠ 0) (w : W),
        coord (e (Projectivization.mk K v hv)) w ↔ ∃ c : K, c ≠ 0 ∧ w = c • L v) ∧
      ∀ f : G, ∃ A : V ≃ₗ[K] V, a f = QuotientGroup.mk A ∧ ∀ x, e (A • x) = ρ f (e x) := by
  refine and_congr_right fun _ => forall_congr' fun f => ⟨fun h => ?_, fun ⟨A, hA, h⟩ B hB x => ?_⟩
  · obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (a f)
    exact ⟨A, hA.symm, h A hA.symm⟩
  · rw [smul_eq_smul_of_mk_eq_mk (hB.symm.trans hA), h]

/-- **Isomorphisms of projective spaces.**  Let `φ` identify `P` with the projectivisation of `W`,
and let this give the homogeneous coordinates.  The equivariant isomorphisms are the
projectivisations of the linear isomorphisms `L : V ≃ W` that carry the projective representation
`a` on `V` to the action on `P`. -/
theorem isEquivariantProjectiveIso_iff_exists_map (φ : P ≃ ℙ K W)
    {a : G →* LinearEquiv.ProjGenLinGroup K V} {ρ : G →* Equiv.Perm P} {e : ℙ K V ≃ P} :
    IsEquivariantProjectiveIso (fun y w => ∃ hw : w ≠ 0, φ y = Projectivization.mk K w hw) a ρ e ↔
      ∃ L : V ≃ₗ[K] W, (∀ x, φ (e x) = Projectivization.map L.toLinearMap L.injective x) ∧
        ∀ (f : G) (A : V ≃ₗ[K] V), a f = QuotientGroup.mk A →
          ∀ y, φ (ρ f y) = (L.symm ≪≫ₗ A ≪≫ₗ L) • φ y := by
  have hmap (L : V ≃ₗ[K] W) (A : V ≃ₗ[K] V) (x : ℙ K V) :
      Projectivization.map L.toLinearMap L.injective (A • x) =
        (L.symm ≪≫ₗ A ≪≫ₗ L) • Projectivization.map L.toLinearMap L.injective x := by
    induction x using Projectivization.ind with | h v hv => ?_
    simp [Projectivization.map_mk]
  have hcoord (L : V ≃ₗ[K] W) : (∀ (v : V) (hv : v ≠ 0) (w : W),
      (∃ hw : w ≠ 0, φ (e (Projectivization.mk K v hv)) = Projectivization.mk K w hw) ↔
        ∃ c : K, c ≠ 0 ∧ w = c • L v) ↔
      ∀ x, φ (e x) = Projectivization.map L.toLinearMap L.injective x := by
    refine ⟨fun h x => ?_, fun h v hv w => ?_⟩
    · induction x using Projectivization.ind with | h v hv => ?_
      exact ((h v hv (L v)).2 ⟨1, one_ne_zero, (one_smul K _).symm⟩).2
    · rw [h, Projectivization.map_mk]
      refine ⟨fun ⟨hw, he⟩ => ?_, fun ⟨c, hc, hw⟩ =>
        ⟨hw ▸ smul_ne_zero hc (L.map_ne_zero_iff.2 hv),
          ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hw.symm⟩).symm⟩⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 he.symm
      exact ⟨c, c.ne_zero, hc.symm⟩
  simp only [IsEquivariantProjectiveIso, hcoord, ← exists_and_right]
  refine exists_congr fun L => and_congr_right fun hL => forall_congr' fun f =>
    forall_congr' fun A => forall_congr' fun _ => (forall_congr' fun x => ?_).trans
      e.surjective.forall.symm
  rw [← φ.apply_eq_iff_eq, hL, hL, hmap, eq_comm]

end QuantumRep.SUn
