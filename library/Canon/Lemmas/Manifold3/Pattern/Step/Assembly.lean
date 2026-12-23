/-
The parent realisation from the parts of the gluing step.
-/
import Canon.Lemmas.Kleinian.Gluing.DomainArea
import Canon.Lemmas.Kleinian.Gluing.SolutionConical
import Canon.Lemmas.Manifold3.Pattern.Step.Atoroidal
import Canon.Lemmas.Manifold3.Pattern.Step.Conical
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeJordan
import Canon.Lemmas.Manifold3.Pattern.Step.Sheet
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles
import Canon.Lemmas.Manifold3.Pattern.Step.Transport
import Canon.Lemmas.Manifold3.Pattern.Step.Valid
import Canon.Lemmas.Manifold3.Pattern.Step.Walls
import Canon.Lemmas.Manifold3.Pattern.Transfer

/-!
# Assembling the gluing step

Let the children of an atoroidal tree of pieces be realised.  If maps pair the discs of the
representative edges as the tree pairs the edges and the gluing problem has a solution isotopic to
the identity, then the parent is realised.  A tree without edges is one child, isomorphic to the
parent.

## Main results

* `Manifold3.Pattern.TreeOfPieces.nonempty_realisation_of_forall_not_adj`: no edges.
* `Manifold3.Pattern.TreeOfPieces.Representatives.nonempty_realisation`: the assembly.
-/

open CoxeterExtension Set Hyperbolic Kleinian.Gluing
open scoped MatrixGroups

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- A tree of pieces without edges is one child, which is the parent. -/
theorem nonempty_realisation_of_forall_not_adj (h : ∀ x y, ¬ 𝒯.T.Adj x y)
    (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x)) :
    Nonempty (Realisation G D σ) := by
  have : Subsingleton V := ⟨fun x y => by
    obtain ⟨p⟩ := 𝒯.isTree.connected.preconnected x y
    cases p with
    | nil => rfl
    | cons h' _ => exact absurd h' (h _ _)⟩
  obtain ⟨x⟩ := 𝒯.isTree.connected.nonempty
  let old' : 𝒯.Child x → F := fun a => Sum.elim 𝒯.old (fun n => absurd (𝒯.adj_edge n) (h _ _)) a.1
  have hval : ∀ a : 𝒯.Child x, ∃ k, a.1 = Sum.inl k ∧ old' a = 𝒯.old k := fun a => by
    obtain ⟨k | n, _⟩ := a
    · exact ⟨k, rfl, rfl⟩
    · exact absurd (𝒯.adj_edge n) (h _ _)
  have hbij : Function.Bijective old' := by
    refine ⟨fun a b hab => ?_, fun u => ?_⟩
    · obtain ⟨k, hk, hka⟩ := hval a
      obtain ⟨l, hl, hlb⟩ := hval b
      refine Subtype.ext ?_
      rw [hk, hl, 𝒯.old_injective (Subsingleton.elim _ _) (hka.symm.trans (hab.trans hlb))]
    · obtain ⟨k, hk⟩ := 𝒯.old_surjective u
      exact ⟨⟨Sum.inl k, Subsingleton.elim (α := V) _ _⟩, hk⟩
  have htop : MulAction.stabilizer G x = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun g => Subsingleton.elim (g • x) x
  refine ⟨(R x).congr ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
    (Equiv.ofBijective old' hbij) (fun g a => ?_) (fun a b => ?_) fun a b c hab hbc hca => ?_⟩
  · obtain ⟨k, hk, hka⟩ := hval a
    show old' (g • a) = (g : G) • old' a
    show Sum.elim _ _ (Sum.map _ _ a.1) = _
    rw [hka, hk, ← 𝒯.old_smul]
    rfl
  · obtain ⟨k, hk, hka⟩ := hval a
    obtain ⟨l, hl, hlb⟩ := hval b
    show 𝒯.D'.Adj a.1 b.1 ↔ D.Adj (old' a) (old' b)
    rw [hk, hl, hka, hlb]
    exact 𝒯.adj_old (Subsingleton.elim _ _)
  · obtain ⟨k, hk, hka⟩ := hval a
    obtain ⟨l, hl, hlb⟩ := hval b
    obtain ⟨m, hm, hmc⟩ := hval c
    show 𝒯.sign a.1 b.1 c.1 = σ (old' a) (old' b) (old' c)
    have h₁ : 𝒯.D'.Adj a.1 b.1 := hab
    have h₂ : 𝒯.D'.Adj b.1 c.1 := hbc
    have h₃ : 𝒯.D'.Adj c.1 a.1 := hca
    rw [hk, hl] at h₁
    rw [hl, hm] at h₂
    rw [hm, hk] at h₃
    rw [hk, hl, hm, hka, hlb, hmc, 𝒯.sign_old h₁ h₂ h₃]

namespace Representatives

variable {I J : Type} [Finite J] (r : 𝒯.Representatives I J)
  (f : J → OnePoint ℂ → OnePoint ℂ)

/-- Discreteness of the orientation-preserving part from finite displacements. -/
private theorem discreteTopology_of_finite_dist
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (h : ∀ p d, {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace |
      g ∈ Γ ∧ dist (g p) p ≤ d}.Finite) :
    DiscreteTopology (Γ.comap moebius) := by
  refine (discreteTopology_iff_finite_closedBall_inter _).2 fun c d => (h c (d + d)).subset ?_
  rintro g ⟨⟨A, hA, rfl⟩, _, ⟨y, hy, rfl⟩, hgy⟩
  refine ⟨hA, ?_⟩
  rw [Metric.mem_closedBall] at hy hgy
  have := (moebius A).isometry.dist_eq c y
  linarith [dist_triangle (moebius A c) (moebius A y) c, dist_comm c y]

/-- **The assembly.** -/
theorem nonempty_realisation (hat : 𝒯.IsAtoroidal hD) (j₀ : J)
    (hmapsTo : ∀ j, MapsTo (f j) (r.discs R j) (r.discs R (r.τ j)))
    (hinv : ∀ j, ∀ x ∈ r.discs R j, f (r.τ j) (f j x) = x)
    (hcont : ∀ j, ContinuousOn (f j) (r.discs R j))
    (hqc : ∀ j, IsReversingQuasiconformalOn (f j) (r.discs R j))
    (hf : ∀ j (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
      (z' : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece (r.τ j))))),
      𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge j).2) =
          Development.cell 1 (r.edge j).2 →
        𝒯.keptToParent hD _ z' =
          (incl hD (r.move j))⁻¹ * 𝒯.keptToParent hD _ z * incl hD (r.move j) →
        (r.gluingData R (r.discs R) f).Carries j (𝒯.keptHom R _ z) (𝒯.keptHom R _ z'))
    (hfg : ∀ i, ((𝒯.keptGroup R (r.vert i)).comap moebius).FG)
    (hglue : (r.gluingData R (r.discs R) f).IsValid →
      (r.gluingData R (r.discs R) f).IsAtoroidal →
      (∀ i, (((r.gluingData R (r.discs R) f).G i).comap moebius).FG) →
      ∃ sol : (r.gluingData R (r.discs R) f).Solution, ∀ i,
        ∃ Ψ : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ x, Continuous fun t => Ψ t x) ∧
          Ψ 0 = Homeomorph.refl _ ∧ (∀ x, Ψ 1 x = sol.ψ i x) ∧
          ∀ t, ∀ g : (r.gluingData R (r.discs R) f).G i,
            (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ orientationPreserving →
              ∃ A : SL(2, ℂ), ∀ x, Ψ t (sphereMap g x) = moebiusAtInfinity A (Ψ t x)) :
    Nonempty (Realisation G D σ) := by
  let := 𝒯.developmentAction hD
  have hU := r.treeHom_eq_iff_image_discs hD R
  have hdisc : ∀ j, DiscreteTopology
      ((𝒯.keptGroup R (r.vert (r.piece j)) ⊓ setStabiliser (r.discs R j)).comap moebius) :=
    fun j => (R _).discreteTopology_comap (inf_le_left.trans (𝒯.keptGroup_le R _))
  have hjordan := r.isJordanDisc_discs hD R hat
  have hv : (r.gluingData R (r.discs R) f).IsValid := by
    refine r.isValid R (r.discs R) f _ _ _ (r.isTiledBy R f) j₀ hjordan (fun j => ?_) hmapsTo
      hinv hcont hqc (r.exists_carries hD R _ f hU hf)
    have := hdisc j
    exact hasFiniteArea_of_frontier (hjordan j) fun _ =>
      r.isRadialPoint_or_isBoundedParabolicPoint_discs hD R hat j
  have hat' := r.isAtoroidal_gluingData hD R (r.discs R) f hv hat hU hf
  obtain ⟨sol, hiso⟩ := hglue hv hat' hfg
  obtain ⟨φ, cj, Δ, hinj, hfin, hor, hcjo, hst, hmv, hP, hΔ, hcompl, Δ', hP', hΔ'⟩ :=
    r.exists_sheet hD R (r.discs R) f hU hf hv hat' sol
  have : DiscreteTopology (φ.range.comap moebius) := discreteTopology_of_finite_dist hfin
  obtain ⟨M, hM⟩ := r.exists_isTreeModel hD R (r.discs R) f hU hf hv
  obtain ⟨w, hw, hsign⟩ := r.exists_isHalfPlaces hD R hst hv hcjo
    (fun g => (hor _).2 (reflectionSign_incl hD g)) hΔ hcompl
    fun i => (hiso i).imp fun Ψ h => ⟨h.1, fun x => by rw [h.2.1]; rfl, h.2.2⟩
  refine hw.nonempty_realisation hinj hP hfin
    (fun g => (hor _).2 (reflectionSign_incl hD g)) hsign fun z => ?_
  refine GluingData.IsTreeModel.radial_or_boundedParabolic_of_isValid hM
    (r.isComplete hD R _ f hU) hv sol (cj := cj) (fun i g => ?_) (fun j => ?_) hP' hΔ'
    (r.radial_or_boundedParabolic R (r.discs R) f _ _ _ (r.isTiledBy R f) hv) z
  · obtain ⟨g, u, rfl⟩ := g
    rw [vertexHom, 𝒯.toParent_keptHom hD R _ u]
    exact hst i u
  · rw [crossing, map_inv (incl hD), inv_inv]
    exact hmv j

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
