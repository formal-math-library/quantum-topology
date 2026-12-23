import Canon.Lemmas.Soergel.OperatorAlgebra

/-!
# The homology of an operator

For an endomorphism `D` of a module, `ker D / (range D ∩ ker D)`, with the maps induced by linear
maps that intertwine two operators. Homotopic maps induce the same map.

## Main definitions

* `Soergel.OperatorHomology D`: the homology.
* `Soergel.OperatorHomology.map`: the induced maps.
* `Soergel.OperatorHomology.mapEquiv`: the isomorphism given by a pair of homotopy inverse maps.
-/

noncomputable section

namespace Soergel

variable {R V W U : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup U] [Module R U]

/-- The kernel of an operator modulo the part of its range in the kernel. -/
abbrev OperatorHomology (D : Module.End R V) : Type _ :=
  ↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)

namespace OperatorHomology

variable {D : Module.End R V} {E : Module.End R W} {G : Module.End R U}

/-- The map induced by a linear map that intertwines two operators. -/
def map (F : V →ₗ[R] W) (h : E ∘ₗ F = F ∘ₗ D) : OperatorHomology D →ₗ[R] OperatorHomology E :=
  Submodule.mapQ _ _
    (F.restrict fun v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, hv, map_zero])
    (by
      rintro ⟨_, _⟩ ⟨w, rfl⟩
      exact ⟨F w, LinearMap.congr_fun h w⟩)

theorem map_mk (F : V →ₗ[R] W) (h : E ∘ₗ F = F ∘ₗ D) (v : ↥(LinearMap.ker D)) :
    map F h (Submodule.Quotient.mk v) = Submodule.Quotient.mk
      ⟨F v.1, by rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h, LinearMap.comp_apply,
        LinearMap.mem_ker.mp v.2, map_zero]⟩ :=
  rfl

theorem map_comp (F : V →ₗ[R] W) (h : E ∘ₗ F = F ∘ₗ D) (F' : W →ₗ[R] U)
    (h' : G ∘ₗ F' = F' ∘ₗ E) (h'' : G ∘ₗ (F' ∘ₗ F) = (F' ∘ₗ F) ∘ₗ D) :
    map (F' ∘ₗ F) h'' = map F' h' ∘ₗ map F h :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem map_id (h : D ∘ₗ LinearMap.id = LinearMap.id ∘ₗ D) :
    map LinearMap.id h = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem map_eq_of_eq {F F' : V →ₗ[R] W} (h : E ∘ₗ F = F ∘ₗ D) (h' : E ∘ₗ F' = F' ∘ₗ D)
    (hF : F = F') : map F h = map F' h' := by
  subst hF
  rfl

/-- Maps that differ by `E H + K D` induce the same map. -/
theorem map_eq_of_homotopy {F F' : V →ₗ[R] W} (h : E ∘ₗ F = F ∘ₗ D)
    (h' : E ∘ₗ F' = F' ∘ₗ D) (H K : V →ₗ[R] W) (hH : F - F' = E ∘ₗ H + K ∘ₗ D) :
    map F h = map F' h' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, map_mk]
  rw [Submodule.Quotient.eq]
  refine ⟨H v.1, ?_⟩
  have := LinearMap.congr_fun hH v.1
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.mp v.2, map_zero, add_zero] at this
  exact this.symm

/-- A pair of maps that are homotopy inverse to each other gives an isomorphism. -/
def mapEquiv (F : V →ₗ[R] W) (F' : W →ₗ[R] V) (h : E ∘ₗ F = F ∘ₗ D) (h' : D ∘ₗ F' = F' ∘ₗ E)
    (H K : V →ₗ[R] V) (hH : F' ∘ₗ F - LinearMap.id = D ∘ₗ H + K ∘ₗ D)
    (H' K' : W →ₗ[R] W) (hH' : F ∘ₗ F' - LinearMap.id = E ∘ₗ H' + K' ∘ₗ E) :
    OperatorHomology D ≃ₗ[R] OperatorHomology E :=
  LinearEquiv.ofLinearMap (map F h) (map F' h')
    (by
      have hc : E ∘ₗ (F ∘ₗ F') = (F ∘ₗ F') ∘ₗ E := by
        rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, h', LinearMap.comp_assoc]
      rw [← map_comp F' h' F h hc, ← map_id (D := E) (LinearMap.comp_id E)]
      exact map_eq_of_homotopy hc (LinearMap.comp_id E) H' K' hH')
    (by
      have hc : D ∘ₗ (F' ∘ₗ F) = (F' ∘ₗ F) ∘ₗ D := by
        rw [← LinearMap.comp_assoc, h', LinearMap.comp_assoc, h, LinearMap.comp_assoc]
      rw [← map_comp F h F' h' hc, ← map_id (D := D) (LinearMap.comp_id D)]
      exact map_eq_of_homotopy hc (LinearMap.comp_id D) H K hH)

theorem mapEquiv_apply (F : V →ₗ[R] W) (F' : W →ₗ[R] V) (h : E ∘ₗ F = F ∘ₗ D)
    (h' : D ∘ₗ F' = F' ∘ₗ E) (H K : V →ₗ[R] V)
    (hH : F' ∘ₗ F - LinearMap.id = D ∘ₗ H + K ∘ₗ D) (H' K' : W →ₗ[R] W)
    (hH' : F ∘ₗ F' - LinearMap.id = E ∘ₗ H' + K' ∘ₗ E) (z : OperatorHomology D) :
    mapEquiv F F' h h' H K hH H' K' hH' z = map F h z :=
  rfl

/-- An operator that commutes with `D`, acting on the homology. -/
abbrev act (P : Module.End R V) (hP : Commute D P) : Module.End R (OperatorHomology D) :=
  map P hP.eq

theorem act_eq_zero_of_homotopy {P : Module.End R V} (hP : Commute D P) (H K : Module.End R V)
    (hH : P = D * H + K * D) : act P hP = 0 := by
  rw [show (0 : Module.End R (OperatorHomology D)) = map (0 : V →ₗ[R] V) (by simp) from
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))]
  exact map_eq_of_homotopy hP.eq (by simp) H K (by rw [sub_zero]; exact hH)

theorem act_eq_of_homotopy {P Q : Module.End R V} (hP : Commute D P) (hQ : Commute D Q)
    (H K : Module.End R V) (hH : P - Q = D * H + K * D) : act P hP = act Q hQ :=
  map_eq_of_homotopy hP.eq hQ.eq H K hH

theorem map_comp_act (F : V →ₗ[R] W) (h : E ∘ₗ F = F ∘ₗ D) {P : Module.End R V}
    {Q : Module.End R W} (hP : Commute D P) (hQ : Commute E Q) (hFP : Q ∘ₗ F = F ∘ₗ P) :
    act Q hQ ∘ₗ map F h = map F h ∘ₗ act P hP :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hFP v.1)))

end OperatorHomology

end Soergel
