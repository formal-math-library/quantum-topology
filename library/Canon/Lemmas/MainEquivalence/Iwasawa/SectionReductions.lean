import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction

/-!
# Reductions of torsors with integral sections

Let a torsor over a base `B` be reduced to a subgroup over a base over `B`, where the reduction has
a section.  If the section is one of the torsor over a ring in between, then the reduction is
defined over that ring.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_of_sections`: torsors with sections.
* `LanglandsSpectral.HomAlong.exists_comp_eq_of_section`: the reduction.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- A section of a torsor gives a trivialisation that it carries to the unit. -/
theorem exists_hom_unit_pointsMap_eq_one {T : AffineTorsor k H B} (s : T.A →ₐ[k] B)
    (hs : ∀ b, s (algebraMap B T.A b) = b) : ∃ φ : Hom (Algebra.ofId k B) (unit k H) T,
      T.act (T.baseMap.comp s) (homPoint φ) = AlgHom.id k T.A ∧
        pointsMap k H s (homPoint φ) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section T { s with commutes' := hs }
  refine ⟨φ, hφ, (T.existsUnique_act_eq s s fun _ => rfl).unique ?_ (T.act_one s)⟩
  have h := T.comp_act s (T.baseMap.comp s) (homPoint φ)
  rw [show T.act (T.baseMap.comp s) (homPoint φ) = AlgHom.id k T.A from hφ, AlgHom.comp_id,
    show s.comp (T.baseMap.comp s) = s from AlgHom.ext fun a => hs (s a)] at h
  exact h.symm

/-- **Torsors with sections** have a map that respects them. -/
theorem exists_hom_of_sections {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    (ψ : B →ₐ[k] B') (s : T.A →ₐ[k] B) (hs : ∀ b, s (algebraMap B T.A b) = b)
    (s' : T'.A →ₐ[k] B') (hs' : ∀ b, s' (algebraMap B' T'.A b) = b) :
    ∃ f : Hom ψ T T', s'.comp f.toAlgHom = ψ.comp s := by
  obtain ⟨φ, -, hφ⟩ := exists_hom_unit_pointsMap_eq_one s hs
  obtain ⟨φ', -, hφ'⟩ := exists_hom_unit_pointsMap_eq_one s' hs'
  obtain ⟨f, hf, -⟩ := φ.existsUnique_extend (χ := ψ) (fun c => (ψ.commutes c).symm) φ'
  refine ⟨f, algHom_ext_of_hom φ (fun b => ?_) ?_⟩
  · rw [AlgHom.comp_apply, f.map_algebraMap, hs', AlgHom.comp_apply, hs]
  · rw [AlgHom.comp_assoc, hf, AlgHom.comp_assoc]
    have h : pointsMap k H s' (homPoint φ') = pointsMap k H ψ (pointsMap k H s (homPoint φ)) := by
      rw [hφ, hφ', map_one]
    exact congrArg (fun g : Points k H B' => (g : WithConv (H →ₐ[k] B')).ofConv) h

end HopfAlgebra.AffineTorsor

namespace LanglandsSpectral.HomAlong

variable {k H L B B' F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing F]
  [Algebra k F] {π : H →ₐc[k] L} {χ : B →ₐ[k] F} {E : AffineTorsor k H B} {U : AffineTorsor k L F}

/-- Maps into a torsor with a section are determined by the image of the section. -/
theorem toAlgHom_eq_of_section {f g : HomAlong π χ E U} (u : U.A →ₐ[k] F)
    (hu : ∀ b, u (algebraMap F U.A b) = b) (h : u.comp f.toAlgHom = u.comp g.toAlgHom) :
    f.toAlgHom = g.toAlgHom := by
  obtain ⟨φ, hφ, -⟩ := AffineTorsor.exists_hom_unit_pointsMap_eq_one u hu
  have key (f : HomAlong π χ E U) : f.toAlgHom =
      E.act (U.baseMap.comp (u.comp f.toAlgHom)) (Points.comap π (AffineTorsor.homPoint φ)) := by
    rw [← AlgHom.comp_assoc, ← f.act_comp, hφ, AlgHom.id_comp]
  rw [key f, key g, h]

/-- **A reduction whose section is defined over a smaller ring** is defined over that ring. -/
theorem exists_comp_eq_of_section (f : HomAlong π χ E U) {ψ : B →ₐ[k] B'} {j : B' →ₐ[k] F}
    (hχ : ∀ b, χ b = j (ψ b)) (s : E.A →ₐ[k] B') (hs : ∀ b, s (algebraMap B E.A b) = ψ b)
    (u : U.A →ₐ[k] F) (hu : ∀ b, u (algebraMap F U.A b) = b)
    (h : u.comp f.toAlgHom = j.comp s) : ∃ (Q : AffineTorsor k L B') (p : HomAlong π ψ E Q)
      (q : AffineTorsor.Hom j Q U), q.toAlgHom.comp p.toAlgHom = f.toAlgHom := by
  obtain ⟨Q, p, v, hv, hvp⟩ := exists_homAlong_of_point π s hs
  obtain ⟨q, hq⟩ := AffineTorsor.exists_hom_of_sections j v hv u hu
  refine ⟨Q, p, q, toAlgHom_eq_of_section (f := p.homComp q hχ) (g := f) u hu ?_⟩
  rw [homComp_toAlgHom, ← AlgHom.comp_assoc, hq, AlgHom.comp_assoc, hvp, h]

end LanglandsSpectral.HomAlong
