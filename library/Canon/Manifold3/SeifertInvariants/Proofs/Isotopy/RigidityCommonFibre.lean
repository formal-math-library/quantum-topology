/-
A common fibre of two fibrations gives them a common tube.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RigidityCommonTube
import Canon.Manifold3.SeifertInvariants.Proofs
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityFibreExterior

/-!
# A common fibre

If a fibre of a fibration with a symbol that is not excluded is a fibre of a second fibration as
well, then after an isotopy of the second both have one tube about it, as the fibre alone
generates a normal subgroup on the torus of the tube.  A common regular fibre so gives a common
tube.  A common fibre of any multiplicity gives common regular fibres near it, hence the
fibrations are isotopic as soon as those with a common tube are.

## Main results

* `Manifold3.SeifertIsotopy.exists_sameTube_of_common_fibre`
* `Manifold3.SeifertIsotopy.exists_isCommonTube`
* `Manifold3.SeifertIsotopy.isotopicTo_of_image_core`
-/

open Set Function Topology
open Canon (SolidTorus)
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S S' : SeifertFibration M} {J : SeifertSymbol}

/-- A common fibre gets one tube of both fibrations after an isotopy of the second. -/
theorem exists_sameTube_of_common_fibre (hS : S.HasInvariants o J) (hJ : ¬J.IsIsotopyExcluded)
    {x : M} (hx : ∀ y, S.fibres x y ↔ S'.fibres x y) :
    ∃ (V : S.FibredTube) (S'' : SeifertFibration M) (V'' : S''.FibredTube),
      S.fibreMk V.centre = S.fibreMk x ∧ S''.IsotopicTo S' ∧
      V''.toFun = V.toFun ∧ V''.p = V.p ∧ V''.α = V.α := by
  obtain ⟨I, ⟨-, hI⟩, -⟩ := S'.existsUnique_normalised o
  obtain ⟨V, hV, hVx, hτ, -, -, hslope⟩ := S.exists_tube_slope hS x
  obtain ⟨V', hV', hV'x, hτ', hnormal, -, -⟩ := S'.exists_tube_slope hI x
  have hcore : V'.core = V.core := Set.ext fun y => by
    rw [V'.mem_core_iff, V.mem_core_iff, hV'x, hVx, eq_comm, S'.fibreMk_eq_iff, eq_comm,
      S.fibreMk_eq_iff, hx]
  obtain ⟨S'', V'', h, h1, h2, h3⟩ :=
    exists_isotopicTo_sameTube V V' hV hV' hτ hτ' hcore (hslope hJ) hnormal
  exact ⟨V, S'', V'', hVx, h, h1, h2, h3⟩

/-- **A common regular fibre gets a common tube.** -/
theorem exists_isCommonTube (hS : S.HasInvariants o J) (hJ : ¬J.IsIsotopyExcluded) {x : M}
    (hreg : S.fibreMk x ∈ S.regularPart) (hx : ∀ y, S.fibres x y ↔ S'.fibres x y) :
    ∃ (S'' : SeifertFibration M) (T : S.FibredTube) (T'' : S''.FibredTube),
      S''.IsotopicTo S' ∧ IsCommonTube T T'' := by
  obtain ⟨V, S'', V'', hVx, h, hfun, hp, hα⟩ := exists_sameTube_of_common_fibre hS hJ hx
  have h1 : V.α = 1 := by
    by_contra hne
    have := V.α_pos
    exact V.not_mem_regularPart (by omega) (hVx ▸ hreg)
  have hopen : V''.openTube = V.openTube := funext fun a => congrFun hfun _
  have hφ : S.IsTube V.p 1 V.openTube := h1 ▸ V.isTube_openTube
  have hφ'' : S''.IsTube V.p 1 V.openTube := by
    rw [← hp, ← h1, ← hα, ← hopen]
    exact V''.isTube_openTube
  exact ⟨S'', hφ.toFibredTube one_pos, hφ''.toFibredTube one_pos, h,
    ⟨rfl, rfl, rfl, rfl, V.openTube, hφ, hφ'', fun a =>
      congrArg (fun z => V.openTube (z, a.2)) (by simp)⟩⟩

/-- **Fibrations with one fibre after an isotopy are isotopic**, if those with a common tube
are. -/
theorem isotopicTo_of_image_core (hS : S.HasInvariants o J) (hJ : ¬J.IsIsotopyExcluded)
    (hbounded : ∀ {R : SeifertFibration M} {T : S.FibredTube} {T' : R.FibredTube},
      IsCommonTube T T' → R.IsotopicTo S)
    (V : S.FibredTube) (V' : S'.FibredTube) {h : M ≃ₜ M}
    (hh : Homeomorph.IsotopicThrough ⊤ h 1) (him : h '' V.core = V'.core) :
    S.IsotopicTo S' := by
  let S₁ := S'.map h.symm
  have h₁ : S₁.IsotopicTo S' :=
    SeifertFibration.isotopicTo_of_isotopicThrough hh fun _ _ => Iff.rfl
  have hx : ∀ y, S.fibres V.centre y ↔ S₁.fibres V.centre y := fun y => by
    show _ ↔ S'.fibres (h V.centre) (h y)
    have hc : h V.centre ∈ V'.core :=
      him ▸ mem_image_of_mem h (V.mem_core_iff.2 rfl)
    rw [← S.fibreMk_eq_iff, eq_comm, ← V.mem_core_iff, ← h.injective.mem_set_image, him,
      V'.mem_core_iff, ← V'.mem_core_iff.1 hc, eq_comm, S'.fibreMk_eq_iff]
  obtain ⟨W, S₂, W₂, -, h₂, hfun, hp, hα⟩ := exists_sameTube_of_common_fibre hS hJ hx
  have hopen : W₂.openTube = W.openTube := funext fun a => congrFun hfun _
  have hW := W₂.isTube_openTube
  rw [hp, hα, hopen] at hW
  obtain ⟨S₃, T, T₃, h₃, hc⟩ := exists_isCommonTube hS hJ
    (W.isTube_openTube.mem_regularPart_of_ne_zero (a := (1, 1)) one_ne_zero)
    (S' := S₂) fun y => (W.isTube_openTube.rel_iff _ y).trans (hW.rel_iff _ y).symm
  exact (hbounded hc).symm.trans (h₃.trans (h₂.trans h₁))

end Manifold3.SeifertIsotopy

end
