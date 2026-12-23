/-
Separation of the space glued from ideal tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.Lemmas.Topology.ClosedMapHausdorff
import Mathlib.Analysis.Convex.Topology

/-!
# Spaces glued from ideal tetrahedra are Hausdorff

Two identified points differ by a permutation of coordinates that identifies every pair of points
supported on the same face.  There are finitely many faces and permutations, so the identifications
form a closed relation on compact tetrahedra, and the quotient map is closed.

## Main results

* `TuraevViro.GluedSpace.exists_perm_of_mk_eq`: identified points differ by a permutation.
* `TuraevViro.GluedSpace.t2Space_of_forall_ideal`: the glued space is Hausdorff.
-/

noncomputable section

open Set Function

namespace TuraevViro.GluedSpace

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Equiv.Perm (Fin 4)}
  {ideal : Tet → Fin 4 → Prop}

/-- With every vertex ideal a permutation of coordinates keeps the truncated tetrahedron. -/
theorem comp_symm_mem (hI : ∀ t a, ideal t a) {t t' : Tet} {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron (ideal t)) (σ : Equiv.Perm (Fin 4)) :
    x ∘ σ.symm ∈ truncatedTetrahedron (ideal t') :=
  ⟨⟨fun a => hx.1.1 _, (Equiv.sum_comp σ.symm x).trans hx.1.2⟩, fun _ _ => hx.2 _ (hI _ _)⟩

variable (side perm) in
/-- The permutation `σ` identifies the points of `t` supported in `s` with points of `t'`. -/
def IsTransferOn (ideal : Tet → Fin 4 → Prop) (t t' : Tet) (σ : Equiv.Perm (Fin 4))
    (s : Set (Fin 4)) : Prop :=
  ∀ (z : truncatedTetrahedron (ideal t)) (z' : truncatedTetrahedron (ideal t')),
    support z.1 ⊆ s → z'.1 = z.1 ∘ σ.symm →
      Quot.mk (GlueStep side perm ideal) ⟨t, z⟩ = Quot.mk (GlueStep side perm ideal) ⟨t', z'⟩

/-- **Identified points differ by a permutation that identifies their faces.** -/
theorem exists_perm_of_mk_eq (hI : ∀ t a, ideal t a)
    {p q : Σ t : Tet, truncatedTetrahedron (ideal t)}
    (h : Quot.mk (GlueStep side perm ideal) p = Quot.mk (GlueStep side perm ideal) q) :
    ∃ σ : Equiv.Perm (Fin 4), q.2.1 = p.2.1 ∘ σ.symm ∧
      IsTransferOn side perm ideal p.1 q.1 σ (support p.2.1) := by
  induction Quot.eqvGen_exact h with
  | rel p q hpq =>
    obtain ⟨f, hp, hzero, hq, he⟩ := hpq
    refine ⟨perm f, he, fun z z' hz hz' => Quot.sound ⟨f, hp, ?_, hq, hz'⟩⟩
    exact by_contra fun hne => (hz hne) hzero
  | refl p =>
    exact ⟨1, rfl, fun z z' _ hz' =>
      congrArg _ (congrArg (Sigma.mk p.1) (Subtype.ext hz'.symm))⟩
  | symm p q hpq ih =>
    obtain ⟨σ, he, hσ⟩ := ih (Quot.eqvGen_sound hpq)
    refine ⟨σ.symm, ?_, fun z z' hz hz' => (hσ z' z (fun a ha => ?_) ?_).symm⟩
    · rw [he, comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self, comp_id]
    · have : σ a ∈ support q.2.1 := hz (by simpa [hz'] using ha)
      simpa [he] using this
    · rw [hz', comp_assoc, Equiv.symm_symm, Equiv.self_comp_symm, comp_id]
  | trans p q r hpq hqr ih ih' =>
    obtain ⟨σ, he, hσ⟩ := ih (Quot.eqvGen_sound hpq)
    obtain ⟨τ, he', hτ⟩ := ih' (Quot.eqvGen_sound hqr)
    refine ⟨σ.trans τ, ?_, fun z z' hz hz' =>
      (hσ z ⟨_, comp_symm_mem hI z.2 σ⟩ hz rfl).trans
        (hτ ⟨_, comp_symm_mem hI z.2 σ⟩ z' (fun a ha => ?_) ?_)⟩
    · rw [he', he]
      rfl
    · have : σ.symm a ∈ support p.2.1 := hz ha
      simpa [he] using this
    · rw [hz']
      rfl

/-- **The space glued from finitely many ideal tetrahedra is Hausdorff.** -/
theorem t2Space_of_forall_ideal [Finite Tet] (hI : ∀ t a, ideal t a) :
    T2Space (GluedSpace side perm ideal) := by
  have hcpt : ∀ t, CompactSpace (truncatedTetrahedron (ideal t)) := fun t => by
    refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_
      fun _ hx => hx.1)
    rw [show truncatedTetrahedron (ideal t) = stdSimplex ℝ (Fin 4) ∩ ⋂ a, {x | x a ≤ 2 / 3} by
      ext; simp [truncatedTetrahedron, hI t]]
    exact (isClosed_stdSimplex ℝ (Fin 4)).inter
      (isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const)
  let mk := Quot.mk (GlueStep side perm ideal)
  have hrel : ∀ t t', IsClosed {u : truncatedTetrahedron (ideal t) × truncatedTetrahedron (ideal t') |
      mk ⟨t, u.1⟩ = mk ⟨t', u.2⟩} := fun t t' => by
    have e : {u : truncatedTetrahedron (ideal t) × truncatedTetrahedron (ideal t') |
        mk ⟨t, u.1⟩ = mk ⟨t', u.2⟩} =
        ⋃ w ∈ {w : Equiv.Perm (Fin 4) × Set (Fin 4) | IsTransferOn side perm ideal t t' w.1 w.2},
          ({u | ∀ a, a ∉ w.2 → u.1.1 a = 0} ∩ {u | u.2.1 = u.1.1 ∘ w.1.symm}) := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop, Prod.exists]
      constructor
      · intro h
        obtain ⟨σ, he, hσ⟩ := exists_perm_of_mk_eq hI h
        exact ⟨σ, _, hσ, fun a ha => by simpa using ha, he⟩
      · rintro ⟨σ, s, hσ, hs, he⟩
        exact hσ x y (fun a ha => by_contra fun h => ha (hs a h)) he
    rw [e]
    refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun w _ => IsClosed.inter ?_
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) (continuous_pi fun a =>
        (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)))
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst))
        continuous_const
  have hclosed : IsClosedMap mk := by
    intro A hA
    refine (isQuotientMap_quot_mk.isClosed_preimage).1 (isClosed_sigma_iff.2 fun t' => ?_)
    have e : Sigma.mk t' ⁻¹' (mk ⁻¹' (mk '' A)) = ⋃ t : Tet, Prod.snd ''
        ({u : truncatedTetrahedron (ideal t) × truncatedTetrahedron (ideal t') |
          mk ⟨t, u.1⟩ = mk ⟨t', u.2⟩} ∩ {u | ⟨t, u.1⟩ ∈ A}) := by
      ext y
      constructor
      · rintro ⟨⟨t, x⟩, hx, he⟩
        exact mem_iUnion.2 ⟨t, (x, y), ⟨he, hx⟩, rfl⟩
      · intro hy
        obtain ⟨t, ⟨x, _⟩, ⟨he, hx⟩, rfl⟩ := mem_iUnion.1 hy
        exact ⟨⟨t, x⟩, hx, he⟩
    rw [e]
    refine isClosed_iUnion_of_finite fun t => (IsCompact.image ?_ continuous_snd).isClosed
    exact ((hrel t t').inter
      (hA.preimage (continuous_sigmaMk.comp continuous_fst))).isCompact
  refine Topology.t2Space_of_isClosedMap (f := mk) hclosed Quot.mk_surjective fun y => ?_
  obtain ⟨a, rfl⟩ := Quot.exists_rep y
  exact IsClosed.preimage continuous_quot_mk
    ((image_singleton (f := mk) (a := a)) ▸ hclosed _ isClosed_singleton)

end TuraevViro.GluedSpace

end
