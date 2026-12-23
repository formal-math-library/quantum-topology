import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Basic
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Basic

/-!
# The table of a gluing of ideal tetrahedra

A table with the neighbours and the correspondences of vertices of a gluing, all corners ideal,
has as its glued space the glued tetrahedra without their vertices.

## Main results

* `Canon.IdealGluing.nonempty_homeomorph_space`
-/

noncomputable section

open Set Topology

namespace Canon.IdealGluing

open GluedTetrahedra IdealTetrahedron

variable {T : Table}

/-- The points of a table at the corners. -/
def cornerPoints (T : Table) : Set (Point T) := {q | ∃ b, q.2.1 b = 1}

/-- With all corners ideal, the points over the ideal set are those at the corners. -/
theorem preimage_compl_idealSet (D : IdealGluing (Fin T.length))
    (hperm : ∀ (i : Fin T.length) a b, across T i a b = D.perm i a b)
    (hideal : ∀ (i : Fin T.length) a, isIdeal T i a) :
    Quot.mk (GluedTetrahedra.Glue T) ⁻¹' (idealSet T)ᶜ = (cornerPoints T)ᶜ := by
  have hinv : ∀ q q', GluedTetrahedra.Glue T q q' →
      (q ∈ cornerPoints T ↔ q' ∈ cornerPoints T) := by
    rintro q q' ⟨a, -, -, hw⟩
    refine ⟨fun ⟨b, hb⟩ => ⟨_, (hw b).trans hb⟩, fun ⟨c, hc⟩ => ⟨(D.perm q.1 a).symm c, ?_⟩⟩
    rw [← hw, hperm, Equiv.apply_symm_apply, hc]
  ext q
  refine not_congr ⟨fun ⟨i, a, _, he⟩ => ?_, fun ⟨b, hb⟩ => ⟨q.1, b, hideal _ _, ?_⟩⟩
  · refine (congrArg (Quot.lift (fun r => r ∈ cornerPoints T)
      fun r r' hr => propext (hinv r r' hr)) he).mpr ⟨a, ?_⟩
    simp [GluedTetrahedra.corner]
  · refine congrArg _ (Point.ext' rfl fun c => ?_)
    by_cases hc : c = b
    · simp [GluedTetrahedra.corner, hc, hb]
    · have := Finset.add_sum_erase Finset.univ q.2.1 (Finset.mem_univ b)
      rw [q.2.2.2, hb] at this
      simp only [GluedTetrahedra.corner, Pi.single_apply, if_neg hc]
      refine (Finset.sum_eq_zero_iff_of_nonneg fun d _ => q.2.2.1 d).1 (by linarith) c
        (by simp [hc])

/-- The glued space of a table that agrees with a gluing, all corners ideal, is homeomorphic to
the glued tetrahedra without their vertices. -/
theorem nonempty_homeomorph_space {n : ℕ} (D : IdealGluing (Fin n)) (hlen : T.length = n)
    (hneighbour : ∀ (i : Fin n) a, target T i a = D.neighbour i a)
    (hperm : ∀ (i : Fin n) a b, across T i a b = D.perm i a b)
    (hideal : ∀ (i : Fin n) a, isIdeal T i a) : Nonempty (Space T ≃ₜ Quot D.Glue) := by
  subst hlen
  have hpre := preimage_compl_idealSet D hperm hideal
  set X : Set (Point T) := Quot.mk (GluedTetrahedra.Glue T) ⁻¹' (idealSet T)ᶜ with hX
  let e : X ≃ₜ WeightedPoint (Fin T.length) :=
    { toFun := fun q => ⟨(q.1.1, q.1.2.1), q.1.2.2, fun k hk =>
        (Set.ext_iff.1 hpre q.1).1 q.2 ⟨k, hk⟩⟩
      invFun :=
        fun p => ⟨(p.1.1, ⟨p.1.2, p.2.1⟩), (Set.ext_iff.1 hpre _).2 fun ⟨k, hk⟩ => p.2.2 k hk⟩
      left_inv := fun q => rfl
      right_inv := fun p => rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.1)).subtype_mk _ }
  have hopen : IsOpen X := by
    rw [hpre, show (cornerPoints T)ᶜ = ⋂ b, {q | q.2.1 b ≠ 1} by ext; simp [cornerPoints]]
    exact isOpen_iInter_of_finite fun b => isClosed_singleton.isOpen_compl.preimage
      ((continuous_apply b).comp (continuous_subtype_val.comp continuous_snd))
  let f : C(X, Space T) :=
    ⟨(idealSet T)ᶜ.restrictPreimage (Quot.mk _), continuous_quot_mk.restrictPreimage⟩
  let g : C(X, Quot D.Glue) := ⟨Quot.mk _ ∘ e, continuous_quot_mk.comp e.continuous⟩
  have hf : IsQuotientMap f := isQuotientMap_quot_mk.restrictPreimage_isOpen
    (isQuotientMap_quot_mk.isOpen_preimage.1 hopen)
  have hg : IsQuotientMap g := isQuotientMap_quot_mk.comp e.isQuotientMap
  classical
  let ψ : Point T → Option (Quot D.Glue) := fun q =>
    if hq : q ∈ X then some (g ⟨q, hq⟩) else none
  have hψ : ∀ q q', GluedTetrahedra.Glue T q q' → ψ q = ψ q' := fun q q' hq => by
    have hiff : q ∈ X ↔ q' ∈ X := by simp only [hX, mem_preimage, Quot.sound hq]
    by_cases h : q ∈ X
    · simp only [ψ, dif_pos h, dif_pos (hiff.1 h)]
      obtain ⟨a, ha, hn, hw⟩ := hq
      refine congrArg some (Quot.sound ⟨a, ha, Prod.ext (Fin.ext ?_) (funext fun c => ?_)⟩)
      · exact hn.trans (hneighbour _ a)
      · change q'.2.1 c = q.2.1 ((D.perm q.1 a).symm c)
        rw [← hw, hperm, Equiv.apply_symm_apply]
    · simp only [ψ, dif_neg h, dif_neg (hiff.not.1 h)]
  let χ : WeightedPoint (Fin T.length) → Closed T := fun p => Quot.mk _ (e.symm p).1
  have hχ : ∀ p p', D.Glue p p' → χ p = χ p' := by
    rintro p p' ⟨a, ha, hp'⟩
    refine Quot.sound ⟨a, ha, ?_, fun b => ?_⟩
    · change (p'.1.1 : ℕ) = target T p.1.1 a
      rw [hp', hneighbour]
    · change p'.1.2 (across T p.1.1 a b) = p.1.2 b
      rw [hp', hperm]
      exact congrArg p.1.2 (Equiv.symm_apply_apply _ b)
  have hker : Setoid.ker f = Setoid.ker g := by
    refine Setoid.ext fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩
    · have := congrArg (Quot.lift ψ hψ) (congrArg Subtype.val hxy)
      change ψ x.1 = ψ y.1 at this
      change g x = g y
      simpa only [ψ, dif_pos x.2, dif_pos y.2, Option.some.injEq] using this
    · refine Subtype.ext ?_
      have := congrArg (Quot.lift χ hχ) hxy
      simpa [g, χ, f] using this
  have e₂ : Quotient (Setoid.ker f) ≃ₜ Quot D.Glue := hker ▸ hg.homeomorph
  exact ⟨hf.homeomorph.symm.trans e₂⟩

end Canon.IdealGluing

end
