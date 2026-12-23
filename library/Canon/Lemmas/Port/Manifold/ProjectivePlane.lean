import Canon.Lemmas.Port.Manifold.ProjectivePlaneBasic
import Canon.Lemmas.Port.Manifold.Topological
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The projective plane is a closed surface covered by the sphere
-/

noncomputable section

open Set Metric Topology Function

namespace Port

namespace RealProjectivePlane

/-- The projection of the sphere onto the projective plane. -/
def mk (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : RealProjectivePlane := Quot.mk _ x

/-- Being equal or opposite is an equivalence relation on the sphere. -/
theorem equivalence_antipodal :
    Equivalence AntipodalRel := by
  unfold AntipodalRel
  refine ⟨fun x => Or.inl rfl, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
  · rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rcases h with h | h <;> rcases h' with h' | h' <;> subst h h' <;> simp

/-- Two points of the sphere have the same class iff they are equal or antipodal. -/
theorem mk_eq_mk_iff {x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    mk x = mk y ↔ x = y ∨ x = -y :=
  equivalence_antipodal.quot_mk_eq_iff x y

/-- Antipodal points have the same class. -/
theorem mk_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : mk (-x) = mk x :=
  Quot.sound (Or.inr rfl)

/-- The quotient map to the projective plane is continuous. -/
theorem continuous_mk : Continuous mk := continuous_quot_mk

/-- The quotient map to the projective plane is surjective. -/
theorem surjective_mk : Surjective mk := Quot.mk_surjective

instance : CompactSpace RealProjectivePlane :=
  Quot.compactSpace

/-- The quotient map to the projective plane is open. -/
theorem isOpenMap_mk : IsOpenMap mk := fun s hs => by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  change IsOpen (mk ⁻¹' (mk '' s))
  have : mk ⁻¹' (mk '' s) = s ∪ Neg.neg ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rcases mk_eq_mk_iff.1 he with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨-x, hx, mk_neg x⟩
  rw [this]
  exact hs.union (hs.preimage continuous_neg)

/-- The quotient map to the projective plane is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap mk :=
  ⟨surjective_mk, continuous_mk, isOpenMap_mk⟩

/-- The quotient map to the projective plane is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph mk := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  refine ⟨Subtype.val ⁻¹' ball (x : EuclideanSpace ℝ (Fin 3)) 1,
    (isOpen_ball.preimage continuous_subtype_val).mem_nhds (by simp), ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_mk.comp continuous_subtype_val) ?_
    (isOpenMap_mk.comp (isOpen_ball.preimage continuous_subtype_val).isOpenMap_subtype_val)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ he
  rcases mk_eq_mk_iff.1 he with h | h
  · exact Subtype.ext h
  · subst h
    exfalso
    simp only [mem_preimage, mem_ball, coe_neg_sphere, dist_eq_norm] at ha hb
    have h2 : ‖(b : EuclideanSpace ℝ (Fin 3)) - x - (-(b : EuclideanSpace ℝ (Fin 3)) - x)‖ = 2 := by
      rw [show (b : EuclideanSpace ℝ (Fin 3)) - x - (-(b : EuclideanSpace ℝ (Fin 3)) - x) =
        (2 : ℝ) • (b : EuclideanSpace ℝ (Fin 3)) by module, norm_smul]
      simp [norm_eq_of_mem_sphere]
    have := norm_sub_le ((b : EuclideanSpace ℝ (Fin 3)) - x) (-(b : EuclideanSpace ℝ (Fin 3)) - x)
    linarith

/-- The projective plane is Hausdorff. -/
theorem t2Space : T2Space RealProjectivePlane := by
  refine (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk).2 ?_
  have : {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      mk q.1 = mk q.2} = {q | q.1 = q.2} ∪ {q | q.1 = -q.2} := by
    ext q; simp [mk_eq_mk_iff]
  rw [this]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst continuous_snd.neg)

/-- The projection from the sphere is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap mk := by
  have := t2Space
  exact fun _ => IsEvenlyCovered.of_openPartialHomeomorph continuous_mk
    fun u _ => (isLocalHomeomorph_mk u).imp fun _ h => ⟨h.1, h.2.symm⟩

end RealProjectivePlane

end Port
