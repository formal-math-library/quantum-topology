import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves

/-!
# Cohomology in degree zero with an action of a ring

Let `V` be a sheaf on the point with an action of a commutative algebra `R`, and let `S` be the
affine prestack of `R`.  The cohomology of `V` in degree zero is the module of sections of a sheaf
on `S`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_moduleSheaf_of_action`: the sheaf.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **The cohomology in degree zero** of a sheaf on the point with an action of the functions on an
affine prestack, as a sheaf on this prestack. -/
theorem exists_moduleSheaf_of_action {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {R : Type u} [CommRing R] [Algebra k R]
    (φ : R ≃ₐ[k] End (unitObject S)) {V : StableHomotopy (isStableCategory_qcoh (point k))}
    (α : R →ₐ[k] End V) :
    ∃ (N₀ Q : StableHomotopy (isStableCategory_qcoh (point k)))
      (N : StableHomotopy (isStableCategory_qcoh S)) (α₀ : R →ₐ[k] End N₀) (α₁ : R →ₐ[k] End Q)
      (i : N₀ ⟶ Q) (π : V ⟶ Q) (ε : (hoPull (toPoint S)).obj N₀ ⟶ N),
      (∀ r, α r ≫ π = π ≫ α₁ r) ∧ (∀ r, α₀ r ≫ i = i ≫ α₁ r) ∧
      (Function.Bijective fun g : unitObject (point k) ⟶ V => g ≫ π) ∧
      (∀ Z, connectiveHo (point k) Z → Function.Bijective fun g : Z ⟶ N₀ => g ≫ i) ∧
      (∀ Z : StableHomotopy (isStableCategory_qcoh (point k)), connectiveHo (point k) Z →
        ∀ g : Z⟦(1 : ℤ)⟧ ⟶ Q, g = 0) ∧
      (∀ a, ∀ m : ℤ, m ≠ 0 →
        ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes m) ∧
      (∀ Z, Function.Bijective fun g : Z ⟶ N₀ => (hoPull (toPoint S)).map g ≫ ε) ∧
      ∀ (r : R) (g : unitObject (point k) ⟶ N₀),
        eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫
            (hoPull (toPoint S)).map (g ≫ α₀ r) ≫ ε =
          φ r ≫ eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫
            (hoPull (toPoint S)).map g ≫ ε := by
  have hp : IsStronglyInitial (groundPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)
  obtain ⟨t, ht⟩ := exists_tStructure_of_isStronglyInitial hp
  obtain ⟨-, hU, -⟩ := unitObject_projective hp fun n M => (ht n M).1
  have hle {Z : StableHomotopy (isStableCategory_qcoh (point k))} (hZ : connectiveHo (point k) Z) :
      t.IsLE Z 0 := ⟨(ht 0 Z).1.2 fun a m hm => hZ _ a m (by lia)⟩
  let Q := (t.truncGE 0).obj V
  let N₀ := (t.truncLE 0).obj Q
  let α₁ : R →ₐ[k] End Q := ((t.truncGE 0).mapEndAlgHom V).comp α
  let α₀ : R →ₐ[k] End N₀ := ((t.truncLE 0).mapEndAlgHom Q).comp α₁
  have hN₀ (n : ℤ) (hn : n ≠ 0) : Subsingleton ((unitObject (point k))⟦n⟧ ⟶ N₀) := by
    refine (subsingleton_hom_iff_homologyVanishes hp (isShift_unitObject n) (M := N₀.as.as)).2
      fun a => ?_
    obtain hn | hn := hn.lt_or_gt
    · exact (ht 0 N₀).1.1 (inferInstance : t.IsLE N₀ 0).le a n (by lia)
    · exact (ht 0 N₀).2.1 (inferInstance : t.IsGE N₀ 0).ge a n (by lia)
  obtain ⟨N, ε, hN, hε, h⟩ := exists_moduleSheaf hw (fun n hn f => (hN₀ n hn).elim f 0)
    (α₀.comp φ.symm.toAlgHom)
  refine ⟨N₀, Q, N, α₀, α₁, (t.truncLEι 0).app Q, (t.truncGEπ 0).app V, ε,
    fun r => (t.truncGEπ 0).naturality (α r), fun r => (t.truncLEι 0).naturality (α₁ r),
    t.bijective_comp_truncGEπ hU V, fun Z hZ => ?_, fun Z hZ g => ?_, hN, hε, fun r g => ?_⟩
  · have := hle hZ
    exact t.bijective_comp_truncLEι 0 Q Z
  · have := hle hZ
    exact t.zero_of_isLE_of_isGE g (-1) 0 (by lia) (t.isLE_shift Z 0 1 (-1)) inferInstance
  · have h' := h (φ r) g
    have hr : (α₀.comp φ.symm.toAlgHom) (φ r) = α₀ r := congrArg α₀ (φ.symm_apply_apply r)
    rw [hr, pullSection, pullSection, Category.assoc, Category.assoc] at h'
    exact h'.symm

end SatakeTheory.CoarseFunctor
