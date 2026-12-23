/-
The action of automorphisms on determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Finiteness
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.OutgoingPart

/-!
# The action of automorphisms on determinant lines

An automorphism acts on a determinant line by its determinant.  The exchange of the two components
of a space has determinant `-1` on its cohomology in degree `0`.

## Main results

* `StatementNotions.OpenModuli.linePower.map_eq_smul`
* `StatementNotions.OpenModuli.det_map_eq_neg_one`
-/

open AlgebraicTopology ChainFactorization Function Module Set

universe u v w

namespace StatementNotions.OpenModuli

section Lines

variable {K : Type v} [CommRing K] {d : ℤ} {V W : Type w} [AddCommGroup V] [AddCommGroup W]

/-- Automorphisms of the groups in a line act by their determinants. -/
theorem linePower.map_eq_smul (e : V ≃ₗ[ℤ] V) (f : W ≃ₗ[ℤ] W) (s : linePower K d V W) :
    map e f s = (LinearEquiv.det e * LinearEquiv.det f) ^ d • s := by
  have h : ∀ {U : Type w} [AddCommGroup U] (g : U ≃ₗ[ℤ] U) {m : ℕ} (b : Basis (Fin m) ℤ U),
      (b.isUnit_det (b.map g)).unit = LinearEquiv.det g := fun g m b => Units.ext (by
    rw [IsUnit.unit_spec, LinearEquiv.coe_det]
    exact (congrArg b.det (funext fun i => b.map_apply g i)).trans
      ((b.det_comp_basis b g.toLinearMap).trans (by simp)))
  refine Subtype.ext (funext fun m => funext fun n => funext fun b => funext fun c => ?_)
  exact (s.2 m n b (b.map e) c (c.map f)).trans (by rw [h, h]; rfl)

end Lines

variable {S : Type u} [TopologicalSpace S]

/-- A map that exchanges the two components of a space has determinant `-1` on cohomology in degree
`0`. -/
theorem det_map_eq_neg_one {f : C(S, S)} (h : MapsTo f ∅ ∅) {p q : S} (hpq : ¬ Joined p q)
    (hS : ∀ x, Joined p x ∨ Joined q x) (hp : Joined q (f p)) (hq : Joined p (f q)) :
    LinearMap.det (relativeCohomology.map ℤ ℤ 0 f h) = -1 := by
  classical
  have key : ∀ (c : relativeCohomology ℤ S ℤ ∅ 0) {x y}, Joined x y →
      (relH0Equiv ∅ c).1.1 y = (relH0Equiv ∅ c).1.1 x := fun c x y hxy =>
    eq_of_relCoboundary_eq_zero (relH0Equiv ∅ c).2 hxy.somePath
  let E : relativeCohomology ℤ S ℤ ∅ 0 →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun c => ![(relH0Equiv ∅ c).1.1 p, (relH0Equiv ∅ c).1.1 q]
      map_add' := fun c c' => by rw [map_add]; ext i; fin_cases i <;> rfl
      map_smul' := fun r c => by rw [map_smul]; ext i; fin_cases i <;> rfl }
  have hE : Bijective E := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun v => ?_⟩
    · refine (relH0Equiv ∅).map_eq_zero_iff.1 (Subtype.ext (Subtype.ext (funext fun y => ?_)))
      exact (hS y).elim (fun h => (key c h).trans (congrFun hc 0))
        fun h => (key c h).trans (congrFun hc 1)
    · let g : relFunctions (∅ : Set S) :=
        ⟨fun y => if Joined p y then v 0 else v 1, fun _ hx => hx.elim⟩
      have hg : relCoboundary ∅ g = 0 := Subtype.ext (funext fun y => funext fun y' =>
        funext fun r => by
          have : Joined p y' ↔ Joined p y :=
            ⟨fun h => h.trans (Joined.symm ⟨r⟩), fun h => h.trans ⟨r⟩⟩
          exact sub_eq_zero.2 (if_congr this rfl rfl))
      have := (relH0Equiv ∅).apply_symm_apply ⟨g, hg⟩
      refine ⟨(relH0Equiv ∅).symm ⟨g, hg⟩, funext fun i => ?_⟩
      fin_cases i
      · exact (congrArg (fun c : LinearMap.ker (relCoboundary (∅ : Set S)) => c.1.1 p) this).trans
          (if_pos (.refl p))
      · exact (congrArg (fun c : LinearMap.ker (relCoboundary (∅ : Set S)) => c.1.1 q) this).trans
          (if_neg hpq)
  let e := LinearEquiv.ofBijective E hE
  rw [← LinearMap.det_conj _ e]
  have : e.toLinearMap ∘ₗ relativeCohomology.map ℤ ℤ 0 f h ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' !![0, 1; 1, 0] := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ := e.surjective v
    have hc : ∀ x, (relH0Equiv ∅ (relativeCohomology.map ℤ ℤ 0 f h c)).1.1 x =
        (relH0Equiv ∅ c).1.1 (f x) := fun x => by rw [relH0Equiv_map]; rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      e.symm_apply_apply, Matrix.toLin'_apply]
    refine funext fun i => ?_
    fin_cases i
    · exact ((hc p).trans (key c hp)).trans (by simp [e, E])
    · exact ((hc q).trans (key c hq)).trans (by simp [e, E])
  rw [this, LinearMap.det_toLin']
  simp

/-- The cohomology of a family of surfaces has a free resolution. -/
theorem OpenClosedFamily.nonempty_res_empty {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}
    (X : OpenClosedFamily α β n) :
    Nonempty (DetCohomology.Res (relCoboundary (∅ : Set (ExtendedSimplex n × X.carrier)))) := by
  have b : ExtendedSimplex n := Classical.arbitrary _
  obtain ⟨h0, h1⟩ := X.finite_cohomology
  have : IsAddTorsionFree (relFunctions (∅ : Set X.carrier)) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  obtain ⟨a⟩ := nonempty_res_of_finite (d := relCoboundary (∅ : Set X.carrier))
  exact ⟨(DetCohomology.exists_push_eq (isQuis_fibreMap_empty b (mapsTo_empty _ _)) a).choose⟩

end StatementNotions.OpenModuli
